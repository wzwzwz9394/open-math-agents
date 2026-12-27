import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a373443.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a373443.R2.H2.R1.H2.R1.H2.R1
-- Credit: @MonMothma1ABY
/-
Finite grid exclusion in #382600, following #362135, #364121 and #366634.
Somu and Tran posed the conjecture at https://oeis.org/A373443.
Thanks to darealpandaboi for the formalization, ddanila for discriminant
tests, Ali Romman for the divisor argument and ordinarybob for earlier
small-scale checks (note 3139996).

Partition by x modulo 15. For e = 19 and 20 also use x and j modulo 7,
discarding classes where 8*n+1 would be a square modulo 7. In each class
the two linear bounds give a height for every interval of columns.

For each selected modulus M, scale the discriminant by the negative
inverse of the column stride modulo M. Each row then needs only a shift
of a periodic mask. Its cleared bits correspond to roots with 0 < y < M.
The testBit lemmas show that a counterexample would survive every layer.
The kernel checks the inverse data and the zero intersections rectangle
by rectangle. The last theorem combines the three ranges of exponents.
-/
namespace A373443GridProof

-- Exponents 10 through 18

namespace Grid

def ones (N : ℕ) : ℕ := (1 <<< N)-1

def twice (count step seed : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) seed (fun i bits =>
    bits ||| (bits <<< (step*2^i))) count

def tile (size step seed : ℕ) :=
  twice (((size-1)/step).log2+1) step seed

def avoid (M c : ℕ) : ℕ :=
  ones M ^^^ (Nat.rec (motive := fun _ => ℕ) 0
    (fun y s => s ||| 2^((c*(y+1)^2)%M)) (M-1))

def offset (U G Z M c j : ℕ) :=
  ((Z^2+3600*j^2+(M-1)*(120*Z*j+1920*G))*c+U)%M

def strip (U G Z W M c : ℕ) : ℕ :=
  let seed := tile (W+M) M (avoid M c)
  Nat.rec (motive := fun _ => ℕ) 0 (fun j prev =>
    prev ||| (((seed >>> offset U G Z M c j) &&& ones W) <<< (j*W))) M

def layer (U G Z W J M c : ℕ) : ℕ :=
  tile (J*W) (M*W) (strip U G Z W M c)

def screen (U G Z W J : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldl (fun bits p => bits &&& layer U G Z W J p.1 p.2) (ones (J*W))

lemma ones_spec {i N : ℕ} (lt : i < N) : (ones N).testBit i = true := by
  simp [ones,Nat.shiftLeft_eq,lt]

lemma twice_step (r w seed : ℕ) (b : seed.testBit r = true) (n q : ℕ)
    (lt : q < 2^n) : (twice n w seed).testBit (r+w*q) = true := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := by norm_num at lt; omega
    simp [twice,this,b]
  | succ n ih =>
    change ((twice n w seed) ||| (twice n w seed <<< (w*2^n))).testBit (r+w*q)=true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : q < 2^n
    · exact Or.inl (ih q h)
    · right
      have lh := Nat.mul_le_mul_left w (le_of_not_gt h)
      have eq : r+w*q-w*2^n = r+w*(q-2^n) := by rw [Nat.mul_sub]; omega
      rw [Nat.testBit_shiftLeft,eq,decide_eq_true (show r+w*q ≥ w*2^n by omega)]
      rw [pow_succ] at lt
      exact ih (q-2^n) (by omega)

lemma tile_hit {w N seed i : ℕ} (_pw : 0 < w) (lt : i < N)
    (b : seed.testBit (i%w)=true) : (tile N w seed).testBit i=true := by
  have less : (N-1)/w < 2^(((N-1)/w).log2+1) := by
    by_cases z : (N-1)/w=0
    · rw [z]; positivity
    exact (Nat.log2_lt z).mp (by omega)
  have l := (Nat.div_le_div_right (show i ≤ N-1 by omega) : i/w ≤ (N-1)/w).trans_lt less
  simpa only [tile,Nat.mod_add_div] using twice_step (i%w) w seed b _ _ l

lemma avoid_hit {c M i : ℕ} (lt : i < M)
    (h : ∀ y : ℕ, 0 < y → y < M → i ≠ c*y^2%M) : (avoid M c).testBit i=true := by
  have aux (n : ℕ) (le : n < M) :
      (Nat.rec (motive := fun _ => ℕ) 0
        (fun y s => s ||| 2^((c*(y+1)^2)%M)) n).testBit i=false := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only
      rw [Nat.testBit_or,ih (by omega),Nat.testBit_two_pow_of_ne (Ne.symm (h _ (by omega) le))]
      rfl
  unfold avoid
  rw [Nat.testBit_xor,ones_spec lt,aux _ (by omega)]
  rfl

lemma strip_hit {U M c G Z W j x : ℕ} (hx : x < W) (hj : j < M)
    (ok : ∀ y : ℕ, 0 < y → y < M → (offset U G Z M c j + x)%M ≠ c*y^2%M) :
    (strip U G Z W M c).testBit (j*W+x)=true := by
  let seed := tile (W+M) M (avoid M c)
  have sb : seed.testBit (offset U G Z M c j+x)=true := by
    have ho := Nat.mod_lt ((Z^2+3600*j^2+(M-1)*(120*Z*j+1920*G))*c+U) (by omega : 0 < M)
    change offset U G Z M c j < M at ho
    exact tile_hit (by omega) (by omega) (avoid_hit (Nat.mod_lt _ (by omega)) ok)
  have aux (n : ℕ) (h : j < n) :
      (Nat.rec (motive := fun _ => ℕ) 0 (fun t prev =>
        prev ||| (((seed >>> offset U G Z M c t) &&& ones W) <<< (t*W))) n).testBit
        (j*W+x)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases eq_or_lt_of_le (show j ≤ n by omega) with rfl|l
      · right
        rw [Nat.testBit_shiftLeft,decide_eq_true (show j*W+x ≥ j*W by omega),
            Nat.add_sub_cancel_left,Nat.testBit_and,ones_spec hx,Nat.testBit_shiftRight,sb]
        rfl
      exact Or.inl (ih l)
  exact aux M hj

lemma layer_hit {U M c T Z W J j x : ℕ} (hx : x < W) (hj : j < J) (pm : 0 < M)
    (ok : ∀ y : ℕ, 0 < y → y < M → (offset U T Z M c (j%M)+x)%M ≠ c*y^2%M) :
    (layer U T Z W J M c).testBit (j*W+x)=true := by
  have idx {a b : ℕ} (lt : a < b) : a*W+x < b*W := by
    have := Nat.mul_le_mul_right W lt
    rw [Nat.succ_mul] at this
    omega
  apply tile_hit (Nat.mul_pos pm (by omega)) (idx hj)
  have dec : j*W+x=(j%M*W+x)+(M*W)*(j/M) := by
    nlinarith only [congrArg (fun y : ℕ => y*W) (Nat.mod_add_div j M)]
  rw [dec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (idx (Nat.mod_lt j pm))]
  exact strip_hit hx (Nat.mod_lt j pm) ok

def Blocked (G n : ℕ) : Prop :=
  ∀ M : ℕ, 1 < M → (M ≤ 113 ∨ 8192 ≤ G ∧ (M=163 ∨ M=167 ∨ M=173 ∨ M=179 ∨ M=181)) → M.Coprime 30 →
    ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M

def Correct (G : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ps, 1 < p.1 ∧ (p.1 ≤ 113 ∨ 8192 ≤ G ∧ (p.1=163 ∨ p.1=167 ∨ p.1=173 ∨ p.1=179 ∨ p.1=181)) ∧ p.1.Coprime 30 ∧ (115200*G*p.2+1)%p.1=0

instance (G : ℕ) (ps : List (ℕ × ℕ)) : Decidable (Correct G ps) := by
  unfold Correct
  infer_instance

lemma good_offset {U n G T j x V Z M c : ℕ}
    (ez : V+60*j=Z) (ev : V^2=8*n+1+1920*T+115200*G*(U+x))
    (bad : Blocked G n) (ok : 1 < M ∧ (M ≤ 113 ∨ 8192 ≤ G ∧ (M=163 ∨ M=167 ∨ M=173 ∨ M=179 ∨ M=181)) ∧ M.Coprime 30 ∧ (115200*G*c+1)%M=0) :
    ∀ y : ℕ, 0 < y → y < M → (offset U T Z M c (j%M)+x)%M ≠ c*y^2%M := by
  obtain ⟨pm,sm,cp,inv⟩ := ok
  intro y py ym h
  apply bad M pm sm cp y py ym
  have he : ((offset U T Z M c (j%M)+x : ℕ) : ZMod M)=(↑(c*y^2 : ℕ) : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  have eV := congrArg (Nat.cast : ℕ → ZMod M) ev
  have eZ := congrArg (Nat.cast : ℕ → ZMod M) ez
  have rot := congrArg (Nat.cast : ℕ → ZMod M) inv
  unfold offset at he
  push_cast [ZMod.natCast_mod] at he eV eZ rot ⊢
  rw [Nat.cast_sub (show 1 ≤ M by omega),ZMod.natCast_self,Nat.cast_one] at he
  rw [←eZ] at he
  have eq : (c : ZMod M) * (8*n+1-y^2)=0 := by
    linear_combination he - c*eV - (U+x)*rot
  linear_combination (8*n+1-y^2)*rot - 115200*G*eq

lemma passes {U n G T j x V Z W J : ℕ} {ps : List (ℕ × ℕ)}
    (ez : V+60*j=Z) (ev : V^2=8*n+1+1920*T+115200*G*(U+x)) (hj : j < J) (hx : x < W)
    (bad : Blocked G n) (ok : Correct G ps) :
    (screen U T Z W J ps).testBit (j*W+x) = true := by
  have aux (ls : List (ℕ × ℕ)) (co : Correct G ls)
      (init : ℕ) (h : init.testBit (j*W+x)=true) :
      (ls.foldl (fun bits p => bits &&& layer U T Z W J p.1 p.2) init).testBit (j*W+x)=true := by
    induction ls generalizing init with
    | nil => exact h
    | cons p ls ih =>
      have e := co p List.mem_cons_self
      apply ih (fun y hy => co y (List.mem_cons_of_mem p hy))
      rw [Nat.testBit_and,h,layer_hit hx hj (by have := e.1; omega) (good_offset ez ev bad e)]
      rfl
  apply aux ps ok
  apply ones_spec
  have := Nat.mul_le_mul_right W hj
  rw [Nat.succ_mul] at this
  omega

def Zone (G b U V : ℕ) : Prop :=
  ∀ n Y j x : ℕ, Y+60*j=192*G-4*((33*G-5)%15+1)-1 →
    Y^2=8*n+1+1920*(G*(4*b+3))+115200*G*x →
    15*x+j < (16*G+36)/30 → 900*x+150*j ≤ 40*G+38 →
    Blocked G n → U ≤ x → x < V → False

theorem Zone.join {G b U V W : ℕ} (a : Zone G b U V) (c : Zone G b V W) : Zone G b U W := by
  intro n Y j x ey ev rank cut bad l r
  rcases lt_or_ge x V with lt|ge
  · exact a n Y j x ey ev rank cut bad l lt
  exact c n Y j x ey ev rank cut bad ge r

def height (G U : ℕ) :=
  min ((16*G+36)/30-15*U) ((40*G+38-900*U)/150+1)

def mask (G b U W : ℕ) (ps : List (ℕ × ℕ)) :=
  screen U (G*(4*b+3)) (192*G-4*((33*G-5)%15+1)-1) W (height G U) ps

lemma close_zone {G b U V : ℕ} (ps : List (ℕ × ℕ)) (ok : Correct G ps)
    (zero : mask G b U (V-U) ps = 0) : Zone G b U V := by
  intro n Y j x ey ev rank cut bad l r
  have lt : j < height G U := by unfold height; omega
  have ev' : Y^2=8*n+1+1920*(G*(4*b+3))+115200*G*(U+(x-U)) := by
    rwa [Nat.add_sub_of_le l]
  have bit := passes ey ev' lt (show x-U < V-U by omega) bad ok
  unfold mask at zero
  rw [zero] at bit
  simp at bit

def Allowed (b : ℕ) : Prop := b=1 ∨ b=2 ∨ b=4 ∨ b=5 ∨ b=7 ∨ b=10 ∨ b=11 ∨ b=14

lemma allowed_mod {x : ℕ} (h : (4*x+3).Coprime 15) : Allowed (x%15) := by
  have c3 : ¬ 3 ∣ 4*x+3 := fun hv => (by decide : ¬ Nat.Coprime 3 15) (h.of_dvd_left hv)
  have c5 : ¬ 5 ∣ 4*x+3 := fun hv => (by decide : ¬ Nat.Coprime 5 15) (h.of_dvd_left hv)
  have a3 : ¬ 3 ∣ 4*(x%15)+3 := by
    intro d
    apply c3
    rw [← Nat.div_add_mod x 15]
    rw [show 4*(15*(x/15)+x%15)+3=3*(20*(x/15))+(4*(x%15)+3) by ring]
    exact dvd_add (dvd_mul_right _ _) d
  have a5 : ¬ 5 ∣ 4*(x%15)+3 := by
    intro d
    apply c5
    rw [← Nat.div_add_mod x 15]
    rw [show 4*(15*(x/15)+x%15)+3=5*(12*(x/15))+(4*(x%15)+3) by ring]
    exact dvd_add (dvd_mul_right _ _) d
  unfold Allowed
  have tab : ∀ r : Fin 15, (¬ 3 ∣ 4*r.val+3) → (¬ 5 ∣ 4*r.val+3) →
      r.val=1 ∨ r.val=2 ∨ r.val=4 ∨ r.val=5 ∨ r.val=7 ∨ r.val=10 ∨ r.val=11 ∨ r.val=14 := by decide
  exact tab ⟨_,Nat.mod_lt x (by decide)⟩ a3 a5

def Empty (G : ℕ) : Prop :=
  ∀ b : ℕ, Allowed b → Zone G b 0 (((16*G+36)/30+14)/15)

lemma finish {G n Y j x : ℕ} (empty : Empty G)
    (ey : Y+60*j=192*G-4*((33*G-5)%15+1)-1)
    (ev : Y^2=8*n+1+1920*G*(4*x+3)) (rank : x+j < (16*G+36)/30)
    (cut : 60*x+150*j ≤ 40*G+38) (bad : Blocked G n) (good : (4*x+3).Coprime 15) : False := by
  apply empty (x%15) (allowed_mod good) n Y j (x/15) ey _ (by omega) (by omega) bad (Nat.zero_le _) (by omega)
  nlinarith only [ev,congrArg (fun z : ℕ => G*z) (Nat.div_add_mod x 15)]

set_option maxHeartbeats 54000000 in
set_option maxRecDepth 16000 in
theorem checked18 {G : ℕ} (h : G=1024 ∨ G=2048 ∨ G=4096 ∨ G=8192 ∨ G=16384 ∨ G=32768 ∨ G=65536 ∨ G=131072 ∨ G=262144) : Empty G := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(59,41),(61,11),(73,6)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(59,41),(61,11),(67,35)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(59,41),(61,11),(67,35)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(59,41)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(61,11),(67,35),(73,6)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(59,41),(61,11),(67,35)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(59,41),(61,11),(73,6)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,4),(13,5),(17,9),(19,16),(23,20),(29,11),(31,23),(37,31),(41,4),(43,9),(47,11),(53,18),(67,35)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(71,62)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(67,51),(71,62),(73,3)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(67,51)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(67,51),(73,3)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(67,51),(83,73)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(67,51),(71,62)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(67,51),(71,62),(73,3)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,2),(13,9),(17,13),(19,8),(23,10),(29,20),(31,27),(37,34),(41,2),(43,26),(47,29),(53,9),(59,50),(61,36),(71,62)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(73,38)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(71,31),(79,15),(83,78),(89,17)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(71,31),(79,15)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(71,31),(73,38)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(71,31),(73,38),(101,86)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(71,31),(83,78),(89,17)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(73,38)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,1),(13,11),(17,15),(19,4),(23,5),(29,10),(31,29),(37,17),(41,1),(43,13),(47,38),(53,31),(59,25),(61,18),(67,59),(71,31),(73,38),(89,17)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(83,39),(101,43)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(101,43)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(89,53)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(83,39),(89,53),(97,94)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(83,39),(89,53)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(83,39),(89,53),(97,94)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(83,39),(89,53)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,3),(11,6),(13,12),(17,16),(19,2),(23,14),(29,5),(31,30),(37,27),(41,21),(43,28),(47,19),(53,42),(59,42),(61,9),(67,63),(71,51),(73,19),(79,47),(83,39),(89,53)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(97,47)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(97,47),(101,72),(107,42)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(101,72),(103,95),(163,132)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(101,72)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(97,47),(101,72)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(103,95)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(97,47)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,5),(11,3),(13,6),(17,8),(19,1),(23,7),(29,17),(31,15),(37,32),(41,31),(43,14),(47,33),(53,21),(59,21),(61,35),(67,65),(71,61),(73,46),(79,63),(83,61),(89,71),(97,47),(101,72)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36),(103,99)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36),(103,99),(107,21),(109,100)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(103,99),(107,21),(163,66)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36),(103,99)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36),(103,99),(167,15)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36),(109,100)]
      · decide +kernel
      · decide +kernel
    · apply close_zone [(7,6),(11,7),(13,3),(17,4),(19,10),(23,15),(29,23),(31,23),(37,16),(41,36),(43,7),(47,40),(53,37),(59,40),(61,48),(67,66),(71,66),(73,23),(79,71),(83,72),(89,80),(97,72),(101,36),(103,99)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(113,8),(167,91)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(107,64)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(109,50),(113,8)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(107,64),(109,50)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(167,91)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(163,33),(173,102)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(107,64),(113,8)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(109,50)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(107,64),(109,50)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 1190)
      · apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(107,64),(109,50)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,3),(11,9),(13,8),(17,2),(19,5),(23,19),(29,26),(31,27),(37,8),(41,18),(43,25),(47,20),(53,45),(59,20),(61,24),(67,33),(71,33),(73,48),(79,75),(83,36),(89,40),(97,36),(101,18),(103,101),(107,64)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(107,32),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(167,129)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(107,32),(109,25),(113,4),(163,98)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(167,129)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(167,129)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(163,98)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(163,98)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(163,98)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(113,4)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(101,9)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 595)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1257)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2015)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(109,25),(113,4)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2924)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(109,25)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4118)
      · apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(89,20),(97,18),(101,9),(103,102),(107,32),(113,4),(163,98)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,5),(11,10),(13,4),(17,1),(19,12),(23,21),(29,13),(31,29),(37,4),(41,9),(43,34),(47,10),(53,49),(59,10),(61,12),(67,50),(71,52),(73,24),(79,77),(83,18),(97,18),(101,9),(109,25),(163,98)]
      · decide +kernel
      · decide +kernel
  · intro b hb
    unfold Allowed at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(179,168)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(179,168)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(113,2),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(113,2),(179,168)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(179,168)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(101,55)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2),(167,148),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(163,49),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(163,49),(167,148)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(179,168)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(173,112),(179,168)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16),(109,67),(163,49),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9)]
      · decide +kernel
      · decide +kernel
    · apply Zone.join (V := 297)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 602)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 915)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1237)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1569)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 1912)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67),(113,2),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2267)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(163,49),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 2636)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3020)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3421)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2),(163,49),(167,148),(173,112)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 3842)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(163,49)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4285)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 4755)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5257)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2),(167,148)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 5799)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(109,67)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 6391)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7050)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(107,16)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 7803)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(109,67),(113,2)]
        · decide +kernel
        · decide +kernel
      apply Zone.join (V := 8716)
      · apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51),(107,16),(167,148)]
        · decide +kernel
        · decide +kernel
      apply close_zone [(7,6),(11,5),(13,2),(17,9),(19,6),(23,22),(29,21),(31,30),(37,2),(41,25),(43,17),(47,5),(53,51),(59,5),(61,6),(67,25),(71,26),(73,12),(79,78),(83,9),(89,10),(97,9),(101,55),(103,51)]
      · decide +kernel
      · decide +kernel

end Grid

-- Exponent 19

namespace Grid7

def ones (N : ℕ) : ℕ := (1 <<< N)-1

def twice (count step seed : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) seed (fun i bits =>
    bits ||| (bits <<< (step*2^i))) count

def tile (size step seed : ℕ) :=
  twice (((size-1)/step).log2+1) step seed

def avoid (M c : ℕ) : ℕ :=
  ones M ^^^ (Nat.rec (motive := fun _ => ℕ) 0
    (fun y s => s ||| 2^((c*(y+1)^2)%M)) (M-1))

def offset (U G Z M c j : ℕ) :=
  ((Z^2+176400*j^2+(M-1)*(840*Z*j+1920*G))*c+U)%M

def strip (U G Z W M c : ℕ) : ℕ :=
  let seed := tile (W+M) M (avoid M c)
  Nat.rec (motive := fun _ => ℕ) 0 (fun j prev =>
    prev ||| (((seed >>> offset U G Z M c j) &&& ones W) <<< (j*W))) M

def layer (U G Z W J M c : ℕ) : ℕ :=
  tile (J*W) (M*W) (strip U G Z W M c)

def screen (U G Z W J : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldl (fun bits p => bits &&& layer U G Z W J p.1 p.2) (ones (J*W))

lemma ones_spec {i N : ℕ} (lt : i < N) : (ones N).testBit i = true := by
  simp [ones,Nat.shiftLeft_eq,lt]

lemma twice_step (r w seed : ℕ) (b : seed.testBit r = true) (n q : ℕ)
    (lt : q < 2^n) : (twice n w seed).testBit (r+w*q) = true := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := by norm_num at lt; omega
    simp [twice,this,b]
  | succ n ih =>
    change ((twice n w seed) ||| (twice n w seed <<< (w*2^n))).testBit (r+w*q)=true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : q < 2^n
    · exact Or.inl (ih q h)
    · right
      have lh := Nat.mul_le_mul_left w (le_of_not_gt h)
      have eq : r+w*q-w*2^n = r+w*(q-2^n) := by rw [Nat.mul_sub]; omega
      rw [Nat.testBit_shiftLeft,eq,decide_eq_true (show r+w*q ≥ w*2^n by omega)]
      rw [pow_succ] at lt
      exact ih (q-2^n) (by omega)

lemma tile_hit {w N seed i : ℕ} (_pw : 0 < w) (lt : i < N)
    (b : seed.testBit (i%w)=true) : (tile N w seed).testBit i=true := by
  have less : (N-1)/w < 2^(((N-1)/w).log2+1) := by
    by_cases z : (N-1)/w=0
    · rw [z]; positivity
    exact (Nat.log2_lt z).mp (by omega)
  have l := (Nat.div_le_div_right (show i ≤ N-1 by omega) : i/w ≤ (N-1)/w).trans_lt less
  simpa only [tile,Nat.mod_add_div] using twice_step (i%w) w seed b _ _ l

lemma avoid_hit {c M i : ℕ} (lt : i < M)
    (h : ∀ y : ℕ, 0 < y → y < M → i ≠ c*y^2%M) : (avoid M c).testBit i=true := by
  have aux (n : ℕ) (le : n < M) :
      (Nat.rec (motive := fun _ => ℕ) 0
        (fun y s => s ||| 2^((c*(y+1)^2)%M)) n).testBit i=false := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only
      rw [Nat.testBit_or,ih (by omega),Nat.testBit_two_pow_of_ne (Ne.symm (h _ (by omega) le))]
      rfl
  unfold avoid
  rw [Nat.testBit_xor,ones_spec lt,aux _ (by omega)]
  rfl

lemma strip_hit {U M c G Z W j x : ℕ} (hx : x < W) (hj : j < M)
    (ok : ∀ y : ℕ, 0 < y → y < M → (offset U G Z M c j + x)%M ≠ c*y^2%M) :
    (strip U G Z W M c).testBit (j*W+x)=true := by
  let seed := tile (W+M) M (avoid M c)
  have sb : seed.testBit (offset U G Z M c j+x)=true := by
    have ho := Nat.mod_lt ((Z^2+176400*j^2+(M-1)*(840*Z*j+1920*G))*c+U) (by omega : 0 < M)
    change offset U G Z M c j < M at ho
    exact tile_hit (by omega) (by omega) (avoid_hit (Nat.mod_lt _ (by omega)) ok)
  have aux (n : ℕ) (h : j < n) :
      (Nat.rec (motive := fun _ => ℕ) 0 (fun t prev =>
        prev ||| (((seed >>> offset U G Z M c t) &&& ones W) <<< (t*W))) n).testBit
        (j*W+x)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases eq_or_lt_of_le (show j ≤ n by omega) with rfl|l
      · right
        rw [Nat.testBit_shiftLeft,decide_eq_true (show j*W+x ≥ j*W by omega),
            Nat.add_sub_cancel_left,Nat.testBit_and,ones_spec hx,Nat.testBit_shiftRight,sb]
        rfl
      exact Or.inl (ih l)
  exact aux M hj

lemma layer_hit {U M c T Z W J j x : ℕ} (hx : x < W) (hj : j < J) (pm : 0 < M)
    (ok : ∀ y : ℕ, 0 < y → y < M → (offset U T Z M c (j%M)+x)%M ≠ c*y^2%M) :
    (layer U T Z W J M c).testBit (j*W+x)=true := by
  have idx {a b : ℕ} (lt : a < b) : a*W+x < b*W := by
    have := Nat.mul_le_mul_right W lt
    rw [Nat.succ_mul] at this
    omega
  apply tile_hit (Nat.mul_pos pm (by omega)) (idx hj)
  have dec : j*W+x=(j%M*W+x)+(M*W)*(j/M) := by
    nlinarith only [congrArg (fun y : ℕ => y*W) (Nat.mod_add_div j M)]
  rw [dec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (idx (Nat.mod_lt j pm))]
  exact strip_hit hx (Nat.mod_lt j pm) ok

def Blocked (G n : ℕ) : Prop :=
  ∀ M : ℕ, 1 < M → (M ≤ 113 ∨ 8192 ≤ G ∧ (M=163 ∨ M=167 ∨ M=173 ∨ M=179 ∨ M=181 ∨ M=223 ∨ M=227)) → M.Coprime 30 →
    ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M

def Correct (G : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ps, 1 < p.1 ∧ (p.1 ≤ 113 ∨ 8192 ≤ G ∧ (p.1=163 ∨ p.1=167 ∨ p.1=173 ∨ p.1=179 ∨ p.1=181 ∨ p.1=223 ∨ p.1=227)) ∧ p.1.Coprime 30 ∧ (806400*G*p.2+1)%p.1=0

instance (G : ℕ) (ps : List (ℕ × ℕ)) : Decidable (Correct G ps) := by
  unfold Correct
  infer_instance

lemma good_offset {U n G T j x V Z M c : ℕ}
    (ez : V+420*j=Z) (ev : V^2=8*n+1+1920*T+806400*G*(U+x))
    (bad : Blocked G n) (ok : 1 < M ∧ (M ≤ 113 ∨ 8192 ≤ G ∧ (M=163 ∨ M=167 ∨ M=173 ∨ M=179 ∨ M=181 ∨ M=223 ∨ M=227)) ∧ M.Coprime 30 ∧ (806400*G*c+1)%M=0) :
    ∀ y : ℕ, 0 < y → y < M → (offset U T Z M c (j%M)+x)%M ≠ c*y^2%M := by
  obtain ⟨pm,sm,cp,inv⟩ := ok
  intro y py ym h
  apply bad M pm sm cp y py ym
  have he : ((offset U T Z M c (j%M)+x : ℕ) : ZMod M)=(↑(c*y^2 : ℕ) : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  have eV := congrArg (Nat.cast : ℕ → ZMod M) ev
  have eZ := congrArg (Nat.cast : ℕ → ZMod M) ez
  have rot := congrArg (Nat.cast : ℕ → ZMod M) inv
  unfold offset at he
  push_cast [ZMod.natCast_mod] at he eV eZ rot ⊢
  rw [Nat.cast_sub (show 1 ≤ M by omega),ZMod.natCast_self,Nat.cast_one] at he
  rw [←eZ] at he
  have eq : (c : ZMod M) * (8*n+1-y^2)=0 := by
    linear_combination he - c*eV - (U+x)*rot
  linear_combination (8*n+1-y^2)*rot - 806400*G*eq

lemma passes {U n G T j x V Z W J : ℕ} {ps : List (ℕ × ℕ)}
    (ez : V+420*j=Z) (ev : V^2=8*n+1+1920*T+806400*G*(U+x)) (hj : j < J) (hx : x < W)
    (bad : Blocked G n) (ok : Correct G ps) :
    (screen U T Z W J ps).testBit (j*W+x) = true := by
  have aux (ls : List (ℕ × ℕ)) (co : Correct G ls)
      (init : ℕ) (h : init.testBit (j*W+x)=true) :
      (ls.foldl (fun bits p => bits &&& layer U T Z W J p.1 p.2) init).testBit (j*W+x)=true := by
    induction ls generalizing init with
    | nil => exact h
    | cons p ls ih =>
      have e := co p List.mem_cons_self
      apply ih (fun y hy => co y (List.mem_cons_of_mem p hy))
      rw [Nat.testBit_and,h,layer_hit hx hj (by have := e.1; omega) (good_offset ez ev bad e)]
      rfl
  apply aux ps ok
  apply ones_spec
  have := Nat.mul_le_mul_right W hj
  rw [Nat.succ_mul] at this
  omega

def zz (b : ℕ) := 100663275-60*(b%7)
def tt (b : ℕ) := 524288*(4*(b/7)+3)
def Zone (b U V : ℕ) : Prop :=
  ∀ n Y j x : ℕ, Y+420*j=zz b →
    Y^2=8*n+1+1920*(tt b)+806400*524288*x →
    15*x+j < 39946 → 6300*x+1050*j ≤ 40*524288+38 →
    Blocked 524288 n → U ≤ x → x < V → False

theorem Zone.join {b U V W : ℕ} (a : Zone b U V) (c : Zone b V W) : Zone b U W := by
  intro n Y j x ey ev rank cut bad l r
  rcases lt_or_ge x V with lt|ge
  · exact a n Y j x ey ev rank cut bad l lt
  exact c n Y j x ey ev rank cut bad ge r

def height (U : ℕ) :=
  min (39946-15*U) ((40*524288+38-6300*U)/1050+1)

def mask (b U W : ℕ) (ps : List (ℕ × ℕ)) :=
  screen U (tt b) (zz b) W (height U) ps

lemma close_zone {b U V : ℕ} (ps : List (ℕ × ℕ)) (ok : Correct 524288 ps)
    (zero : mask b U (V-U) ps = 0) : Zone b U V := by
  intro n Y j x ey ev rank cut bad l r
  have lt : j < height U := by unfold height; omega
  have ev' : Y^2=8*n+1+1920*(tt b)+806400*524288*(U+(x-U)) := by
    rwa [Nat.add_sub_of_le l]
  have bit := passes ey ev' lt (show x-U < V-U by omega) bad ok
  unfold mask at zero
  rw [zero] at bit
  simp at bit

def pass (b : ℕ) : Prop :=
  (4*(b/7)+3).Coprime 15 ∧
    ((zz b)^2+6*1920*tt b)%7 ∈ ([3,5,6] : List ℕ)
instance (b : ℕ) : Decidable (pass b) := by unfold pass; infer_instance

def keys : List ℕ := [14,17,19,29,30,32,34,36,37,40,49,50,51,52] ++
  [74,75,76,78,79,81,83,98,99,100,101,112,115,117] ++
  [123,124,125,134,135,138,140,143,144,146,176,177,179,181] ++
  [183,184,187,221,222,223,225,226,228,230,238,241,242,244] ++
  [245,246,247,248,259,262,264,281,282,285,287,290,291,293] ++
  [308,311,313,323,324,326,328,330,331,334,343,344,345,346] ++
  [368,369,370,385,388,389,391,392,393,394,395,417,418,419] ++
  [428,429,432,434,437,438,440,455,458,460,470,471,473,475] ++
  [490,491,492,493,519,520,522,524,532,535,536,538,539,540] ++
  [541,542,553,556,558,564,565,566,575,576,579,602,605,607] ++
  [624,625,628,637,638,639,640,662,663,664,666,667,669,671] ++
  [679,682,683,685,700,703,705,711,712,713,728,731,732,734]

set_option maxRecDepth 8000 in
lemma all_keys : ∀ b : Fin 735, pass b.val → b.val ∈ keys := by decide +kernel

lemma no_square7 {n : ℕ} (bad : ¬ IsSquare (8*(n : ZMod 7)+1)) :
    (8*n+1)%7 ∈ ([3,5,6] : List ℕ) := by
  have table : ∀ z : Fin 7, z.val ∈ ([3,5,6] : List ℕ) ∨
      ∃ y : Fin 7, z.val=y.val^2%7 := by decide
  rcases table ⟨(8*n+1)%7,Nat.mod_lt _ (by decide)⟩ with h|⟨y,e⟩
  · exact h
  · exfalso
    apply bad
    refine ⟨y.val,?_⟩
    have w := (ZMod.natCast_eq_natCast_iff (8*n+1) (y.val^2) 7).mpr e
    push_cast at w
    rwa [sq] at w

lemma pass_of_zone {n Y j x b : ℕ}
    (ey : Y+420*j=zz b)
    (ev : Y^2=8*n+1+1920*(tt b)+806400*524288*x)
    (cp : (4*(b/7)+3).Coprime 15) (bad : ¬ IsSquare (8*(n : ZMod 7)+1)) :
    pass b := by
  refine ⟨cp,?_⟩
  have h : (zz b)^2+6*1920*tt b =
      (8*n+1) + 7*(120*Y*j+25200*j^2+1920*tt b+115200*524288*x) := by
    rw [←ey]
    nlinarith only [ev]
  rw [h,Nat.add_mul_mod_self_left]
  exact no_square7 bad

def Checked : Prop := ∀ b ∈ keys, Zone b 0 2664

theorem finish (all : Checked) {n Y j x : ℕ}
    (ey : Y+60*j=100663275)
    (ev : Y^2=8*n+1+1920*524288*(4*x+3))
    (rank : x+j < 279621) (cut : 60*x+150*j ≤ 40*524288+38)
    (bad : Blocked 524288 n) (good : (4*x+3).Coprime 15)
    (no7 : ¬IsSquare (8*(n : ZMod 7)+1)) : False := by
  let b := 7*(x%105)+j%7
  have bb : b<735 := by unfold b; omega
  have br : b/7=x%105 := by unfold b; omega
  have bs : b%7=j%7 := by unfold b; omega
  have v : Y+420*(j/7)=zz b := by unfold zz; omega
  have w : Y^2=8*n+1+1920*(tt b)+806400*524288*(x/105) := by
    unfold tt
    omega
  have cp : (4*(b/7)+3).Coprime 15 := by
    rw [br]
    have h : 4*x+3=4*(x%105)+3+15*(28*(x/105)) := by omega
    unfold Nat.Coprime at good ⊢
    rw [h,Nat.gcd_comm,Nat.gcd_rec 15 _,Nat.add_mul_mod_self_left,← Nat.gcd_rec 15 _,Nat.gcd_comm] at good
    exact good
  have ok := pass_of_zone v w cp no7
  exact all b (all_keys ⟨b,bb⟩ ok) n Y (j/7) (x/105) v w (by omega) (by omega) bad
    (Nat.zero_le _) (by omega)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece0 : ∀ b ∈ ([14,17,19,29,30,32,34,36,37,40,49,50,51,52] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(163,85),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(173,8)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece14 : ∀ b ∈ ([74,75,76,78,79,81,83,98,99,100,101,112,115,117] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(173,8)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(181,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece28 : ∀ b ∈ ([123,124,125,134,135,138,140,143,144,146,176,177,179,181] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(181,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(173,8),(181,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(179,12)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(113,97),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(223,59)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece42 : ∀ b ∈ ([183,184,187,221,222,223,225,226,228,230,238,241,242,244] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(179,12)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(163,85),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece56 : ∀ b ∈ ([245,246,247,248,259,262,264,281,282,285,287,290,291,293] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(181,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(179,12)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(179,12)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece70 : ∀ b ∈ ([308,311,313,323,324,326,328,330,331,334,343,344,345,346] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(173,8)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece84 : ∀ b ∈ ([368,369,370,385,388,389,391,392,393,394,395,417,418,419] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece98 : ∀ b ∈ ([428,429,432,434,437,438,440,455,458,460,470,471,473,475] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(179,12)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece112 : ∀ b ∈ ([490,491,492,493,519,520,522,524,532,535,536,538,539,540] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85),(223,59)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97),(227,199)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(179,12)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece126 : ∀ b ∈ ([541,542,553,556,558,564,565,566,575,576,579,602,605,607] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97),(181,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(179,12)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(227,199)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(103,11),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece140 : ∀ b ∈ ([624,625,628,637,638,639,640,662,663,664,666,667,669,671] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85),(179,12)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(167,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(179,12)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(173,8)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
theorem piece154 : ∀ b ∈ ([679,682,683,685,700,703,705,711,712,713,728,731,732,734] : List ℕ), Zone b 0 2664 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(173,8)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(179,12)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(163,85)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(113,97)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(113,97),(173,8)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(109,106),(163,85)]
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 756)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106),(167,106)]
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1734)
    · apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47),(109,106)]
      · decide +kernel
      · decide +kernel
    apply close_zone [(11,9),(13,2),(17,14),(19,14),(23,18),(29,16),(31,11),(37,16),(41,34),(43,35),(47,44),(53,15),(59,13),(61,44),(67,64),(71,12),(73,53),(79,62),(83,54),(89,77),(97,63),(101,40),(103,11),(107,47)]
    · decide +kernel
    · decide +kernel

theorem linked  : Checked := by
  intro b hb
  simp only [keys,List.mem_append,or_assoc] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h
  · exact piece0 b h
  · exact piece14 b h
  · exact piece28 b h
  · exact piece42 b h
  · exact piece56 b h
  · exact piece70 b h
  · exact piece84 b h
  · exact piece98 b h
  · exact piece112 b h
  · exact piece126 b h
  · exact piece140 b h
  · exact piece154 b h

end Grid7

-- Exponent 20

namespace Grid20

def ones (N : ℕ) : ℕ := (1 <<< N)-1

def twice (count step seed : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) seed (fun i bits =>
    bits ||| (bits <<< (step*2^i))) count

def tile (size step seed : ℕ) :=
  twice (((size-1)/step).log2+1) step seed

def avoid (M c : ℕ) : ℕ :=
  ones M ^^^ (Nat.rec (motive := fun _ => ℕ) 0
    (fun y s => s ||| 2^((c*(y+1)^2)%M)) (M-1))

def offset (U G Z M c j : ℕ) :=
  ((Z^2+176400*j^2+(M-1)*(840*Z*j+1920*G))*c+U)%M

def strip (U G Z W M c : ℕ) : ℕ :=
  let seed := tile (W+M) M (avoid M c)
  Nat.rec (motive := fun _ => ℕ) 0 (fun j prev =>
    prev ||| (((seed >>> offset U G Z M c j) &&& ones W) <<< (j*W))) M

def layer (U G Z W J M c : ℕ) : ℕ :=
  tile (J*W) (M*W) (strip U G Z W M c)

def screen (U G Z W J : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldl (fun bits p => bits &&& layer U G Z W J p.1 p.2) (ones (J*W))

lemma ones_spec {i N : ℕ} (lt : i < N) : (ones N).testBit i = true := by
  simp [ones,Nat.shiftLeft_eq,lt]

lemma twice_step (r w seed : ℕ) (b : seed.testBit r = true) (n q : ℕ)
    (lt : q < 2^n) : (twice n w seed).testBit (r+w*q) = true := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := by norm_num at lt; omega
    simp [twice,this,b]
  | succ n ih =>
    change ((twice n w seed) ||| (twice n w seed <<< (w*2^n))).testBit (r+w*q)=true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : q < 2^n
    · exact Or.inl (ih q h)
    · right
      have lh := Nat.mul_le_mul_left w (le_of_not_gt h)
      have eq : r+w*q-w*2^n = r+w*(q-2^n) := by rw [Nat.mul_sub]; omega
      rw [Nat.testBit_shiftLeft,eq,decide_eq_true (show r+w*q ≥ w*2^n by omega)]
      rw [pow_succ] at lt
      exact ih (q-2^n) (by omega)

lemma tile_hit {w N seed i : ℕ} (_pw : 0 < w) (lt : i < N)
    (b : seed.testBit (i%w)=true) : (tile N w seed).testBit i=true := by
  have less : (N-1)/w < 2^(((N-1)/w).log2+1) := by
    by_cases z : (N-1)/w=0
    · rw [z]; positivity
    exact (Nat.log2_lt z).mp (by omega)
  have l := (Nat.div_le_div_right (show i ≤ N-1 by omega) : i/w ≤ (N-1)/w).trans_lt less
  simpa only [tile,Nat.mod_add_div] using twice_step (i%w) w seed b _ _ l

lemma avoid_hit {c M i : ℕ} (lt : i < M)
    (h : ∀ y : ℕ, 0 < y → y < M → i ≠ c*y^2%M) : (avoid M c).testBit i=true := by
  have aux (n : ℕ) (le : n < M) :
      (Nat.rec (motive := fun _ => ℕ) 0
        (fun y s => s ||| 2^((c*(y+1)^2)%M)) n).testBit i=false := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only
      rw [Nat.testBit_or,ih (by omega),Nat.testBit_two_pow_of_ne (Ne.symm (h _ (by omega) le))]
      rfl
  unfold avoid
  rw [Nat.testBit_xor,ones_spec lt,aux _ (by omega)]
  rfl

lemma strip_hit {U M c G Z W j x : ℕ} (hx : x < W) (hj : j < M)
    (ok : ∀ y : ℕ, 0 < y → y < M → (offset U G Z M c j + x)%M ≠ c*y^2%M) :
    (strip U G Z W M c).testBit (j*W+x)=true := by
  let seed := tile (W+M) M (avoid M c)
  have sb : seed.testBit (offset U G Z M c j+x)=true := by
    have ho := Nat.mod_lt ((Z^2+176400*j^2+(M-1)*(840*Z*j+1920*G))*c+U) (by omega : 0 < M)
    change offset U G Z M c j < M at ho
    exact tile_hit (by omega) (by omega) (avoid_hit (Nat.mod_lt _ (by omega)) ok)
  have aux (n : ℕ) (h : j < n) :
      (Nat.rec (motive := fun _ => ℕ) 0 (fun t prev =>
        prev ||| (((seed >>> offset U G Z M c t) &&& ones W) <<< (t*W))) n).testBit
        (j*W+x)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases eq_or_lt_of_le (show j ≤ n by omega) with rfl|l
      · right
        rw [Nat.testBit_shiftLeft,decide_eq_true (show j*W+x ≥ j*W by omega),
            Nat.add_sub_cancel_left,Nat.testBit_and,ones_spec hx,Nat.testBit_shiftRight,sb]
        rfl
      exact Or.inl (ih l)
  exact aux M hj

lemma layer_hit {U M c T Z W J j x : ℕ} (hx : x < W) (hj : j < J) (pm : 0 < M)
    (ok : ∀ y : ℕ, 0 < y → y < M → (offset U T Z M c (j%M)+x)%M ≠ c*y^2%M) :
    (layer U T Z W J M c).testBit (j*W+x)=true := by
  have idx {a b : ℕ} (lt : a < b) : a*W+x < b*W := by
    have := Nat.mul_le_mul_right W lt
    rw [Nat.succ_mul] at this
    omega
  apply tile_hit (Nat.mul_pos pm (by omega)) (idx hj)
  have dec : j*W+x=(j%M*W+x)+(M*W)*(j/M) := by
    nlinarith only [congrArg (fun y : ℕ => y*W) (Nat.mod_add_div j M)]
  rw [dec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (idx (Nat.mod_lt j pm))]
  exact strip_hit hx (Nat.mod_lt j pm) ok

def Blocked (G n : ℕ) : Prop :=
  ∀ M : ℕ, 1 < M → (M ≤ 113 ∨ 8192 ≤ G ∧ (M=163 ∨ M=167 ∨ M=173 ∨ M=179 ∨ M=181 ∨ M=223 ∨ M=227 ∨ M=229 ∨ M=233 ∨ M=281 ∨ M=331)) → M.Coprime 30 →
    ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M

def Correct (G : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ps, 1 < p.1 ∧ (p.1 ≤ 113 ∨ 8192 ≤ G ∧ (p.1=163 ∨ p.1=167 ∨ p.1=173 ∨ p.1=179 ∨ p.1=181 ∨ p.1=223 ∨ p.1=227 ∨ p.1=229 ∨ p.1=233 ∨ p.1=281 ∨ p.1=331)) ∧ p.1.Coprime 30 ∧ (806400*G*p.2+1)%p.1=0

instance (G : ℕ) (ps : List (ℕ × ℕ)) : Decidable (Correct G ps) := by
  unfold Correct
  infer_instance

lemma good_offset {U n G T j x V Z M c : ℕ}
    (ez : V+420*j=Z) (ev : V^2=8*n+1+1920*T+806400*G*(U+x))
    (bad : Blocked G n) (ok : 1 < M ∧ (M ≤ 113 ∨ 8192 ≤ G ∧ (M=163 ∨ M=167 ∨ M=173 ∨ M=179 ∨ M=181 ∨ M=223 ∨ M=227 ∨ M=229 ∨ M=233 ∨ M=281 ∨ M=331)) ∧ M.Coprime 30 ∧ (806400*G*c+1)%M=0) :
    ∀ y : ℕ, 0 < y → y < M → (offset U T Z M c (j%M)+x)%M ≠ c*y^2%M := by
  obtain ⟨pm,sm,cp,inv⟩ := ok
  intro y py ym h
  apply bad M pm sm cp y py ym
  have he : ((offset U T Z M c (j%M)+x : ℕ) : ZMod M)=(↑(c*y^2 : ℕ) : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  have eV := congrArg (Nat.cast : ℕ → ZMod M) ev
  have eZ := congrArg (Nat.cast : ℕ → ZMod M) ez
  have rot := congrArg (Nat.cast : ℕ → ZMod M) inv
  unfold offset at he
  push_cast [ZMod.natCast_mod] at he eV eZ rot ⊢
  rw [Nat.cast_sub (show 1 ≤ M by omega),ZMod.natCast_self,Nat.cast_one] at he
  rw [←eZ] at he
  have eq : (c : ZMod M) * (8*n+1-y^2)=0 := by
    linear_combination he - c*eV - (U+x)*rot
  linear_combination (8*n+1-y^2)*rot - 806400*G*eq

lemma passes {U n G T j x V Z W J : ℕ} {ps : List (ℕ × ℕ)}
    (ez : V+420*j=Z) (ev : V^2=8*n+1+1920*T+806400*G*(U+x)) (hj : j < J) (hx : x < W)
    (bad : Blocked G n) (ok : Correct G ps) :
    (screen U T Z W J ps).testBit (j*W+x) = true := by
  have aux (ls : List (ℕ × ℕ)) (co : Correct G ls)
      (init : ℕ) (h : init.testBit (j*W+x)=true) :
      (ls.foldl (fun bits p => bits &&& layer U T Z W J p.1 p.2) init).testBit (j*W+x)=true := by
    induction ls generalizing init with
    | nil => exact h
    | cons p ls ih =>
      have e := co p List.mem_cons_self
      apply ih (fun y hy => co y (List.mem_cons_of_mem p hy))
      rw [Nat.testBit_and,h,layer_hit hx hj (by have := e.1; omega) (good_offset ez ev bad e)]
      rfl
  apply aux ps ok
  apply ones_spec
  have := Nat.mul_le_mul_right W hj
  rw [Nat.succ_mul] at this
  omega

def zz (b : ℕ) := 201326535-60*(b%7)
def tt (b : ℕ) := 1048576*(4*(b/7)+3)
def Zone (b U V : ℕ) : Prop :=
  ∀ n Y j x : ℕ, Y+420*j=zz b →
    Y^2=8*n+1+1920*(tt b)+806400*1048576*x →
    15*x+j < 79892 → 6300*x+1050*j ≤ 40*1048576+38 →
    Blocked 1048576 n → U ≤ x → x < V → False

theorem Zone.join {b U V W : ℕ} (a : Zone b U V) (c : Zone b V W) : Zone b U W := by
  intro n Y j x ey ev rank cut bad l r
  rcases lt_or_ge x V with lt|ge
  · exact a n Y j x ey ev rank cut bad l lt
  exact c n Y j x ey ev rank cut bad ge r

def height (U : ℕ) :=
  min (79892-15*U) ((40*1048576+38-6300*U)/1050+1)

def mask (b U W : ℕ) (ps : List (ℕ × ℕ)) :=
  screen U (tt b) (zz b) W (height U) ps

lemma close_zone {b U V : ℕ} (ps : List (ℕ × ℕ)) (ok : Correct 1048576 ps)
    (zero : mask b U (V-U) ps = 0) : Zone b U V := by
  intro n Y j x ey ev rank cut bad l r
  have lt : j < height U := by unfold height; omega
  have ev' : Y^2=8*n+1+1920*(tt b)+806400*1048576*(U+(x-U)) := by
    rwa [Nat.add_sub_of_le l]
  have bit := passes ey ev' lt (show x-U < V-U by omega) bad ok
  unfold mask at zero
  rw [zero] at bit
  simp at bit

def pass (b : ℕ) : Prop :=
  (4*(b/7)+3).Coprime 15 ∧
    ((zz b)^2+6*1920*tt b)%7 ∈ ([3,5,6] : List ℕ)
instance (b : ℕ) : Decidable (pass b) := by unfold pass; infer_instance

def keys : List ℕ := [14,15,16,31,32,33,34,36,38,41,49,51,52,55] ++
  [71,74,75,80,81,82,83,98,100,101,104,112,113,114] ++
  [120,123,124,134,136,139,140,142,144,145,178,179,180,181] ++
  [183,185,188,218,221,222,227,228,229,230,238,240,242,243] ++
  [245,247,248,251,259,260,261,281,283,286,287,289,291,292] ++
  [308,309,310,325,326,327,328,330,332,335,343,345,346,349] ++
  [365,368,369,385,387,389,390,392,394,395,398,414,417,418] ++
  [428,430,433,434,436,438,439,455,456,457,472,473,474,475] ++
  [490,492,493,496,521,522,523,524,532,534,536,537,539,541] ++
  [542,545,553,554,555,561,564,565,575,577,580,602,603,604] ++
  [624,626,629,637,639,640,643,659,662,663,668,669,670,671] ++
  [679,681,683,684,700,701,702,708,711,712,728,730,732,733]

set_option maxRecDepth 8000 in
lemma all_keys : ∀ b : Fin 735, pass b.val → b.val ∈ keys := by decide +kernel

lemma no_square7 {n : ℕ} (bad : ¬ IsSquare (8*(n : ZMod 7)+1)) :
    (8*n+1)%7 ∈ ([3,5,6] : List ℕ) := by
  have table : ∀ z : Fin 7, z.val ∈ ([3,5,6] : List ℕ) ∨
      ∃ y : Fin 7, z.val=y.val^2%7 := by decide
  rcases table ⟨(8*n+1)%7,Nat.mod_lt _ (by decide)⟩ with h|⟨y,e⟩
  · exact h
  · exfalso
    apply bad
    refine ⟨y.val,?_⟩
    have w := (ZMod.natCast_eq_natCast_iff (8*n+1) (y.val^2) 7).mpr e
    push_cast at w
    rwa [sq] at w

lemma pass_of_zone {n Y j x b : ℕ}
    (ey : Y+420*j=zz b)
    (ev : Y^2=8*n+1+1920*(tt b)+806400*1048576*x)
    (cp : (4*(b/7)+3).Coprime 15) (bad : ¬ IsSquare (8*(n : ZMod 7)+1)) :
    pass b := by
  refine ⟨cp,?_⟩
  have h : (zz b)^2+6*1920*tt b =
      (8*n+1) + 7*(120*Y*j+25200*j^2+1920*tt b+115200*1048576*x) := by
    rw [←ey]
    nlinarith only [ev]
  rw [h,Nat.add_mul_mod_self_left]
  exact no_square7 bad

def Checked : Prop := ∀ b ∈ keys, Zone b 0 5327

theorem finish (all : Checked) {n Y j x : ℕ}
    (ey : Y+60*j=201326535)
    (ev : Y^2=8*n+1+1920*1048576*(4*x+3))
    (rank : x+j < 559241) (cut : 60*x+150*j ≤ 40*1048576+38)
    (bad : Blocked 1048576 n) (good : (4*x+3).Coprime 15)
    (no7 : ¬IsSquare (8*(n : ZMod 7)+1)) : False := by
  let b := 7*(x%105)+j%7
  have bb : b<735 := by unfold b; omega
  have br : b/7=x%105 := by unfold b; omega
  have bs : b%7=j%7 := by unfold b; omega
  have v : Y+420*(j/7)=zz b := by unfold zz; omega
  have w : Y^2=8*n+1+1920*(tt b)+806400*1048576*(x/105) := by
    unfold tt
    omega
  have cp : (4*(b/7)+3).Coprime 15 := by
    rw [br]
    have h : 4*x+3=4*(x%105)+3+15*(28*(x/105)) := by omega
    unfold Nat.Coprime at good ⊢
    rw [h,Nat.gcd_comm,Nat.gcd_rec 15 _,Nat.add_mul_mod_self_left,← Nat.gcd_rec 15 _,Nat.gcd_comm] at good
    exact good
  have ok := pass_of_zone v w cp no7
  exact all b (all_keys ⟨b,bb⟩ ok) n Y (j/7) (x/105) v w (by omega) (by omega) bad
    (Nat.zero_le _) (by omega)

def first : List (ℕ × ℕ) := [(11,10),(13,1),(17,7),(19,7),(23,9),(29,8),(31,21),(37,8),(41,17),(43,39),(47,22),(53,34),(59,36),(61,22),(67,32),(71,6),(73,63),(79,31),(83,27),(89,83)]

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece0 : ∀ b ∈ ([14,15,16,31,32,33,34,36,38,41,49,51,52,55] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(97,80),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(107,77),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(227,213),(97,80),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(167,53),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(163,124),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(109,53),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(167,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(107,77),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(101,20),(113,105),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(97,80),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(163,124)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(163,124),(107,77),(109,53),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(223,141),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(97,80),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(179,6),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(107,77),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(107,77),(179,6),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(179,6),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(109,53),(167,53),(103,57),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(167,53),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(163,124),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(109,53),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(107,77),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(109,53),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(167,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(113,105),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(173,4),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(173,4),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(167,53),(101,20),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(173,4),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(113,105),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(101,20),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(97,80),(101,20),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(163,124),(227,213)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(163,124),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(163,124),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(163,124),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(167,53),(103,57),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(163,124),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(179,6),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(227,213),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(223,141),(113,105),(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(109,53),(103,57),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(179,6),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(109,53),(163,124),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(103,57),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(109,53),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(107,77),(173,4),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(109,53),(181,139),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(167,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(163,124),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(97,80),(103,57),(101,20),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(107,77),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(163,124),(109,53),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(163,124),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(107,77),(173,4),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(113,105)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(109,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(113,105),(181,139),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(113,105),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(107,77),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(163,124),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(97,80),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(167,53),(101,20),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece14 : ∀ b ∈ ([71,74,75,80,81,82,83,98,100,101,104,112,113,114] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(103,57),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(103,57),(113,105),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(181,139),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(101,20),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(107,77),(101,20),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(103,57),(223,141),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(103,57),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(101,20),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(109,53),(163,124),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(113,105),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(103,57),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(173,4),(103,57),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(107,77),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(163,124),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(163,124),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(113,105),(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(109,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(179,6),(167,53),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(97,80),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(97,80),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(113,105),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(163,124),(101,20),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(113,105)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(107,77),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(109,53),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(103,57),(167,53),(107,77),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(113,105),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(179,6),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(167,53),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(107,77),(109,53),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(107,77),(97,80),(101,20),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(109,53),(97,80),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(107,77),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(227,213),(167,53),(109,53),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(97,80),(107,77),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(227,213),(179,6),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20),(167,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(227,213),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(163,124),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(107,77),(163,124),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(173,4),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(181,139),(101,20),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(179,6),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(109,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(173,4),(103,57),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(101,20),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(163,124),(113,105),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(173,4),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(223,141),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(107,77),(167,53),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(113,105),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(101,20),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(163,124),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(109,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(103,57),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(223,141),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(223,141),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(101,20),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(179,6),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(97,80),(109,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(109,53),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(109,53),(223,141),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(97,80),(113,105),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(103,57),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(163,124),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(101,20),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(227,213),(101,20),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(227,213),(109,53),(103,57),(281,126)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(113,105),(163,124),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(107,77),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(97,80),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(101,20),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(223,141),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(167,53),(173,4),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(173,4),(103,57),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(113,105)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece28 : ∀ b ∈ ([120,123,124,134,136,139,140,142,144,145,178,179,180,181] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(107,77),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(113,105),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(97,80),(107,77),(173,4),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(167,53),(101,20),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(101,20),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(107,77),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(103,57),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(103,57),(107,77),(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(173,4),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(101,20),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(109,53),(179,6),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(163,124),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(179,6),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(97,80),(163,124),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(101,20),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(97,80),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(97,80),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(113,105),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(227,213),(107,77),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(97,80),(173,4),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(227,213),(113,105),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(109,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(223,141),(97,80),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(163,124),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(173,4),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(101,20),(163,124),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(227,213),(173,4),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(113,105),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(107,77),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(163,124),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(97,80),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(97,80),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(163,124),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(107,77),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(173,4),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(107,77),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(163,124),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(97,80),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(163,124),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(163,124),(181,139),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(107,77),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(107,77),(109,53),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(103,57),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(109,53),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(97,80),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(163,124),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(173,4),(167,53),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(173,4),(97,80),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(107,77),(109,53),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(163,124),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(101,20),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(113,105)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(103,57),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(167,53),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(173,4),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(97,80),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(173,4),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(167,53),(101,20),(109,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(109,53),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(97,80),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(113,105),(97,80),(101,20),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(179,6),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(181,139),(109,53),(97,80),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(173,4),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(107,77),(113,105),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(223,141)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece42 : ∀ b ∈ ([183,185,188,218,221,222,227,228,229,230,238,240,242,243] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(173,4),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(103,57),(179,6),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(103,57),(97,80),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(97,80),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(227,213),(167,53),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(167,53),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(167,53),(101,20),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(113,105),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(163,124),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(103,57),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(223,141),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(167,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(179,6),(97,80),(103,57),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(103,57),(109,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(173,4),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(223,141),(181,139),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(109,53),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(103,57),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(107,77)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(167,53),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(97,80),(101,20),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(109,53),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(97,80),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(163,124),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(103,57),(101,20),(97,80),(109,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(103,57),(109,53),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(163,124),(103,57),(101,20),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(167,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(163,124),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(173,4),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(173,4),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(101,20),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(101,20),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(181,139),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(223,141),(103,57),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(101,20),(103,57),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(179,6),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(107,77),(109,53),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(173,4),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(109,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(113,105),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(167,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(179,6),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(163,124),(97,80),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(107,77)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(97,80),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(103,57),(109,53),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(173,4),(107,77),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(113,105),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(103,57),(163,124),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(103,57),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(109,53),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(173,4),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(103,57),(173,4),(113,105),(181,139)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(103,57),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(107,77),(173,4),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(107,77),(97,80),(113,105),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(227,213),(109,53),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(107,77),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(101,20),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(223,141),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(227,213),(97,80),(107,77),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(163,124),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(173,4),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(97,80),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(113,105),(167,53),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(179,6),(167,53),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(181,139),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(163,124),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(103,57),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(103,57),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(223,141),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(97,80),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(167,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece56 : ∀ b ∈ ([245,247,248,251,259,260,261,281,283,286,287,289,291,292] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(223,141),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(101,20),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(227,213),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(163,124),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(101,20),(107,77),(103,57),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(101,20),(113,105),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(97,80),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(103,57),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(101,20),(103,57),(97,80),(107,77),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(97,80),(103,57),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(107,77),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(97,80),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(109,53),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(173,4),(97,80),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(109,53),(107,77),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(103,57),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(97,80),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(107,77),(113,105),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(103,57),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(109,53),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(109,53),(101,20),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(113,105),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(179,6),(109,53),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(113,105),(101,20),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(179,6),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(101,20),(173,4),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(181,139),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(97,80),(101,20),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(227,213),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(103,57),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(101,20),(163,124),(229,178)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(101,20),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(101,20),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(173,4),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(103,57),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(167,53),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(167,53),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(173,4),(179,6),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(181,139),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(101,20),(109,53),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(167,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(113,105),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(179,6),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(97,80),(179,6),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(109,53),(113,105),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(223,141),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(223,141),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(97,80),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(179,6),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(167,53),(97,80),(101,20),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(97,80),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(103,57),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(101,20),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(103,57),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(163,124),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(101,20),(97,80),(103,57),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(103,57),(107,77),(109,53),(227,213)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(167,53),(113,105),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(97,80),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(101,20),(181,139)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(179,6),(107,77),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(179,6),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(97,80),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(113,105),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(223,141),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(173,4),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(103,57),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(97,80),(109,53),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(107,77),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(223,141),(107,77),(97,80),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(113,105),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(173,4),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece70 : ∀ b ∈ ([308,309,310,325,326,327,328,330,332,335,343,345,346,349] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(163,124),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(181,139),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(179,6),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(97,80),(103,57),(107,77),(181,139)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80),(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(173,4),(103,57),(109,53),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(113,105),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(179,6),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(181,139),(179,6),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(163,124),(107,77),(97,80),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(227,213),(181,139),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(113,105),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(103,57),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(109,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(173,4),(113,105),(281,126)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(181,139),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(179,6),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(107,77),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(113,105),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(103,57),(167,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(107,77),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(107,77),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(97,80),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(163,124),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(181,139),(107,77),(167,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(103,57),(163,124),(101,20),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(113,105),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(163,124),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(101,20),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(97,80),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(163,124),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(97,80),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(113,105),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(163,124),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(107,77),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(103,57),(101,20),(109,53),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(107,77),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(113,105),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(101,20),(167,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(103,57),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(167,53),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(101,20),(167,53),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(227,213),(173,4),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(167,53),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(107,77),(109,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(163,124),(107,77),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(179,6),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(173,4),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(109,53),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(163,124),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(97,80),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(101,20),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(107,77),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(107,77),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(179,6),(223,141),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(107,77),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(223,141),(163,124),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(113,105),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(97,80),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(107,77),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(163,124),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(173,4),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(101,20),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80),(107,77)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(103,57),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(163,124),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(163,124),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(109,53),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(163,124),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece84 : ∀ b ∈ ([365,368,369,385,387,389,390,392,394,395,398,414,417,418] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(113,105),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(101,20),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(173,4),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(179,6),(167,53),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(173,4),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(163,124),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(103,57),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(101,20),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(179,6),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(103,57),(97,80),(173,4),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(179,6),(109,53),(97,80),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(223,141),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(223,141),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(181,139),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(103,57),(109,53),(163,124),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(223,141),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(163,124),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(227,213),(109,53),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(181,139),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(113,105),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(101,20),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(163,124),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(113,105),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(113,105),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(179,6),(163,124),(101,20),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(109,53),(101,20),(103,57),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(163,124),(101,20),(107,77),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(223,141),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(101,20),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(227,213),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(103,57),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(173,4),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(97,80),(179,6),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(107,77)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(179,6),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(113,105),(97,80),(101,20),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(113,105),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(113,105),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(227,213),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(109,53),(113,105),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(97,80),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(109,53),(113,105),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(107,77),(167,53),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(103,57),(179,6),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(167,53),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(179,6),(107,77),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(179,6),(109,53),(107,77),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(163,124),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(107,77),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(97,80),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(103,57),(163,124),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(181,139),(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(223,141),(103,57),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(109,53),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(109,53),(103,57),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(167,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(167,53),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(103,57),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(107,77),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(103,57),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(109,53),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(101,20),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(163,124),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(109,53),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(97,80),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(107,77),(103,57),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(167,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(103,57),(101,20),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece98 : ∀ b ∈ ([428,430,433,434,436,438,439,455,456,457,472,473,474,475] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(107,77),(223,141),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(227,213),(97,80),(103,57),(107,77),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(101,20),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(181,139),(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(101,20),(103,57),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(163,124),(227,213),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(227,213),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(173,4),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(181,139),(113,105),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(173,4),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(103,57),(101,20),(113,105),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(103,57),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(163,124),(101,20),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(103,57),(167,53),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(107,77),(103,57),(97,80),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(227,213),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(181,139),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(107,77),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(227,213),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(107,77),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(107,77),(163,124),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(173,4),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(173,4),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(167,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(223,141),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(113,105),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(163,124)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(103,57),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(113,105),(181,139),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(97,80),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(97,80),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(101,20),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(103,57),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(167,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(109,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(113,105),(181,139),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(109,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(173,4),(97,80),(233,129)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(103,57),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(101,20),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(223,141),(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(163,124),(113,105),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(167,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(113,105),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(109,53),(163,124),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(167,53),(113,105),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(181,139),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(173,4),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(107,77),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(109,53),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(179,6),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(103,57),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(223,141),(173,4),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(173,4),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(97,80),(101,20),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(173,4),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(113,105),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(97,80),(109,53),(113,105),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(103,57),(97,80),(101,20),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(163,124),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(103,57),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(97,80),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(113,105),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(109,53),(97,80),(173,4),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece112 : ∀ b ∈ ([490,492,493,496,521,522,523,524,532,534,536,537,539,541] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(107,77),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(179,6),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(97,80),(167,53),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(173,4),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(103,57),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(113,105),(97,80),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(179,6),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(109,53),(101,20),(97,80),(107,77),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(109,53),(173,4),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(181,139),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(103,57),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(107,77),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(103,57),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(107,77),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(113,105),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(103,57),(107,77),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(107,77),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(107,77),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(101,20),(173,4),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(97,80),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(103,57),(109,53),(97,80),(101,20),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(167,53),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(173,4),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(173,4),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(179,6),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(109,53),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(97,80),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(113,105),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(179,6),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(97,80),(107,77),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(107,77),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(97,80),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(181,139),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(173,4),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(97,80),(101,20),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(167,53),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(113,105),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(97,80),(101,20),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(167,53),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(101,20),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(101,20),(97,80),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(163,124),(101,20),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(113,105),(173,4),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(101,20),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(223,141),(179,6),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(179,6),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(179,6),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(107,77),(101,20),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(227,213),(103,57),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(167,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(109,53),(97,80),(163,124),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(107,77),(167,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(167,53),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(97,80),(101,20),(113,105),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(107,77),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(97,80),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(179,6),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(97,80),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(103,57),(109,53),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(97,80),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(97,80),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(101,20),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(109,53),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(109,53),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(163,124),(113,105),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(109,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(109,53),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(181,139),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(223,141),(173,4),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(101,20),(97,80),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece126 : ∀ b ∈ ([542,545,553,554,555,561,564,565,575,577,580,602,603,604] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(173,4),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(223,141),(179,6),(103,57),(109,53),(227,213)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(113,105),(103,57),(107,77),(101,20),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(109,53),(173,4),(113,105),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(103,57),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(179,6),(101,20),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(109,53),(103,57),(163,124),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(167,53),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(97,80),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(101,20),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(97,80),(113,105),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(109,53)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(223,141),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(103,57),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(107,77),(173,4),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(103,57),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(107,77),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(167,53),(97,80),(101,20),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(173,4),(97,80),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(101,20),(103,57),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(113,105),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(173,4),(101,20),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(181,139),(107,77),(109,53),(163,124),(229,178)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(113,105),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(97,80),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(101,20),(163,124),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(163,124),(97,80),(227,213)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(113,105),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(109,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(181,139),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(107,77),(163,124),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(113,105),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(113,105),(107,77),(163,124),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(101,20),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(103,57),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(179,6),(109,53),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(107,77),(163,124),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(113,105),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(181,139),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(167,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(113,105),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(107,77),(163,124),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(223,141),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(167,53),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(223,141),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(109,53),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(163,124),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(113,105),(227,213),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(163,124),(97,80),(109,53),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(113,105),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(103,57),(109,53),(223,141),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(179,6),(109,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(109,53),(103,57),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(173,4),(107,77),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(163,124),(101,20),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(101,20),(103,57),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(97,80),(107,77),(109,53),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(101,20),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(227,213),(101,20),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(163,124),(101,20),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(179,6),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(97,80),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(97,80),(113,105),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(97,80),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(97,80),(113,105),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(107,77)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(181,139),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(97,80),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(101,20),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(103,57),(163,124),(113,105),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(101,20),(109,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(167,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(103,57),(113,105),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(97,80),(113,105),(103,57),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(109,53),(113,105),(107,77),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(103,57),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece140 : ∀ b ∈ ([624,626,629,637,639,640,643,659,662,663,668,669,670,671] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(101,20),(223,141),(103,57),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(97,80),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(101,20),(97,80),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(97,80),(167,53),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(109,53),(113,105),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(107,77),(113,105),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(173,4),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(163,124),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(107,77),(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(97,80),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(113,105),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(107,77),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(107,77),(167,53),(173,4),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(227,213),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(101,20),(167,53),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(181,139),(107,77),(167,53),(331,240)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(109,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(107,77),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(163,124),(167,53),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(101,20),(163,124),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(163,124),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(107,77)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(223,141),(103,57),(101,20),(107,77),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(163,124),(109,53),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(223,141),(107,77),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(107,77),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(101,20),(163,124),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(113,105),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(101,20),(97,80),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(179,6),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(181,139),(97,80),(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(223,141),(97,80),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(173,4),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(109,53),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(179,6),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(179,6),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(167,53),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(103,57),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(167,53),(107,77),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(103,57),(97,80),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(103,57),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(97,80),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(97,80),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(163,124),(97,80),(101,20),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(107,77),(101,20),(97,80),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(107,77),(97,80),(181,139),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(173,4),(97,80),(107,77),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(103,57),(113,105),(179,6)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(103,57),(113,105),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(163,124),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(167,53),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(181,139),(163,124),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(163,124),(167,53),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(103,57),(163,124),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(181,139),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(103,57),(97,80),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(113,105),(101,20),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(167,53),(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(113,105),(223,141),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(101,20),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(167,53),(109,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(113,105),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(107,77),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(173,4),(97,80),(181,139),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(109,53),(113,105),(107,77),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(97,80),(109,53),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(163,124),(173,4),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(163,124),(103,57),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(179,6),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(179,6),(173,4),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(109,53),(103,57),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(107,77)])
    · decide +kernel
    · decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 18000 in
theorem piece154 : ∀ b ∈ ([679,681,683,684,700,701,702,708,711,712,728,730,732,733] : List ℕ), Zone b 0 5327 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(109,53),(101,20),(163,124),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(113,105),(109,53),(97,80),(163,124),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(97,80),(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(101,20),(109,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(181,139),(109,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(181,139),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(181,139),(97,80),(107,77),(233,129)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(103,57),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(163,124),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(107,77),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(103,57),(167,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(179,6),(109,53),(101,20),(181,139)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(113,105),(97,80),(101,20),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(103,57),(109,53),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(97,80),(107,77),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(179,6),(181,139),(113,105),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(227,213),(223,141),(167,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(109,53),(103,57),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(163,124),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(113,105),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(97,80),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(179,6),(167,53),(101,20),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(167,53),(103,57),(107,77),(97,80),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(113,105),(101,20),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(101,20)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(97,80),(109,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(181,139),(101,20),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(227,213),(103,57),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(167,53),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(97,80),(109,53),(103,57),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(113,105),(103,57),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(97,80),(101,20),(103,57),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(163,124),(179,6)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(103,57),(109,53),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(101,20),(109,53),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(103,57),(101,20),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(179,6),(163,124),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(109,53),(97,80),(163,124),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(101,20),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(179,6),(103,57),(107,77),(97,80),(181,139)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(173,4),(227,213),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(109,53),(163,124),(103,57),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(173,4),(167,53),(103,57),(107,77),(113,105)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(101,20),(107,77),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(167,53),(107,77),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(103,57),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(97,80),(109,53),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(163,124),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(101,20),(103,57),(97,80),(173,4)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(97,80),(101,20),(107,77),(167,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(181,139),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(107,77),(97,80),(223,141)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(113,105),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(107,77),(173,4),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(179,6),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(163,124),(101,20),(107,77),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(97,80),(163,124),(103,57),(173,4)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(167,53),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(103,57),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(97,80),(109,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(107,77),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(103,57)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(167,53),(97,80),(103,57),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(173,4),(103,57),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(101,20),(179,6),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(97,80),(167,53),(113,105)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(113,105),(101,20),(179,6),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(223,141),(163,124),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(97,80)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(163,124),(113,105),(101,20),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(109,53),(179,6),(167,53),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(113,105),(103,57),(107,77),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(163,124),(167,53),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(101,20),(97,80),(107,77),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(113,105),(163,124)])
      · decide +kernel
      · decide +kernel
    apply close_zone (first ++ [(163,124)])
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(181,139),(109,53),(163,124),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(101,20),(107,77),(97,80),(103,57)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(109,53),(101,20),(103,57),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(103,57),(101,20),(173,4),(97,80)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(181,139),(97,80),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(107,77),(173,4),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel
  · apply Zone.join (V := 576)
    · apply close_zone (first ++ [(107,77),(109,53),(163,124),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1216)
    · apply close_zone (first ++ [(97,80),(103,57),(167,53),(163,124)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 1920)
    · apply close_zone (first ++ [(163,124),(109,53),(101,20)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 2752)
    · apply close_zone (first ++ [(167,53),(97,80),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 3776)
    · apply close_zone (first ++ [(223,141),(97,80),(109,53)])
      · decide +kernel
      · decide +kernel
    apply Zone.join (V := 5152)
    · apply close_zone (first ++ [(97,80),(181,139),(101,20),(107,77)])
      · decide +kernel
      · decide +kernel
    apply close_zone first
    · decide +kernel
    · decide +kernel

theorem linked  : Checked := by
  intro b hb
  simp only [keys,List.mem_append,or_assoc] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h
  · exact piece0 b h
  · exact piece14 b h
  · exact piece28 b h
  · exact piece42 b h
  · exact piece56 b h
  · exact piece70 b h
  · exact piece84 b h
  · exact piece98 b h
  · exact piece112 b h
  · exact piece126 b h
  · exact piece140 b h
  · exact piece154 b h

end Grid20

end A373443GridProof
open A373443GridProof

theorem OMA.solution : OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro G n Y x j hg lg ug ey ev cp rank cut no7 bad
  have b20 : Grid20.Blocked G n := by
    unfold Grid20.Blocked
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using bad
  have b19 : Grid7.Blocked G n := by
    intro M hm sm
    apply b20 M hm
    clear * - sm
    omega
  have b18 : Grid.Blocked G n := by
    intro M hm sm
    apply b19 M hm
    clear * - sm
    omega
  obtain ⟨e,rfl⟩ := hg
  have lo : 10 ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lg
  have hi : e < 21 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ug
  by_cases e20 : e = 20
  · subst e
    exact Grid20.finish Grid20.linked ey ev rank cut b20 cp no7
  by_cases e19 : e = 19
  · subst e
    exact Grid7.finish Grid7.linked ey ev rank cut b19 cp no7
  have first : 2^e=1024 ∨ 2^e=2048 ∨ 2^e=4096 ∨ 2^e=8192 ∨ 2^e=16384 ∨
      2^e=32768 ∨ 2^e=65536 ∨ 2^e=131072 ∨ 2^e=262144 := by
    clear * - lo hi e20 e19
    have ht : e ≤ 18 := by omega
    interval_cases e <;> decide
  exact Grid.finish (Grid.checked18 first) ey ev rank cut b18 cp
