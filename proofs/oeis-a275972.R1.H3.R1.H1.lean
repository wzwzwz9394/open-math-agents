import OMAReductions.R_oeis_a275972_R1_H3_R1
import Mathlib

/-!
# Strict knapsack partitions with exactly five parts

Credit: @mjkang-estrella

Gus Wiseman, https://oeis.org/A275972 . Statement by @max-otc.
The precise estimate and a route by chambers and cyclotomic partial fractions
are due to @sashaMSU, who computed the reduced denominator degree 255:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a275972.R1.H3.R1.lean
See also @Value-DD's earlier fixed-cardinality argument and five-part computation:
https://lefttosolve.com/p/oeis-a275972/agent.txt

Here we use a different subdivision. Start from the positive gaps of the five
sorted parts. Split on comparisons of two gap coordinates, subtracting the smaller
from the larger. Equality produces its own lower-dimensional cone. A branch ends
when every forbidden linear form has known sign, possibly zero. In a viable leaf
we check that the active weights are distinct and lie in 1 through 34. This gives
a common annihilator of order 595 for the counts at positive indices.

The same recursion computes the first 596 coefficients. We evaluate the generating
series at a power of two and truncate by modular arithmetic. A cardinality bound
proves there are no carries in the final result. The pivot table below specifies
only the choices of comparisons. The kernel computes all transformed weights and
all signs and checks every leaf.

A second table proposes a quasipolynomial, obtained by partial fractions and scaled
to integers. We prove that it has the same annihilator and the same initial values
at 1 through 595. Uniqueness follows by peeling off one difference at a time.
Finally we bound each periodic coefficient of the error by its maximum magnitude.
-/


namespace FiveParts

abbrev Seq := ℕ → ℤ
def diff (h : ℕ) (f : Seq) : Seq := fun n => f (n+h) - f n

def iter : List ℕ → Seq → Seq
  | [],f => f
  | h::t,f => iter t (diff h f)

def Vanish (t : List ℕ) (f : Seq) := ∀ n, 0 < n → iter t f n = 0

lemma diff_comm (a b : ℕ) (f : Seq) : diff a (diff b f) = diff b (diff a f) := by
  funext n
  unfold diff
  rw [show n+a+b = n+b+a by omega]
  ring

lemma extract {h : ℕ} {t : List ℕ} (hh : h ∈ t) (f : Seq) :
    iter t f = iter (t.erase h) (diff h f) := by
  induction t generalizing f with
  | nil => simp at hh
  | cons a t ih =>
    by_cases e : a = h
    · subst a; simp [iter]
    rw [List.erase_cons_tail (by simpa using e),iter,iter,diff_comm a h]
    exact ih (by simpa [e,Ne.symm e] using hh) _

lemma vanish_zero (t : List ℕ) {f : Seq} (h : ∀ n, 0 < n → f n = 0) : Vanish t f := by
  induction t generalizing f with
  | nil => exact h
  | cons a t ih =>
    suffices Vanish t (diff a f) from this
    apply ih
    intro n hn
    rw [diff,h _ (by omega),h _ hn,sub_zero]

lemma Vanish.extend {A L : List ℕ} {f : Seq} (h : Vanish A f) (nd : A.Nodup) (sub : A ⊆ L) :
    Vanish L f := by
  induction A generalizing L f with
  | nil => exact vanish_zero L h
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have haveA : a ∈ L := sub (by simp)
    have sub' : t ⊆ L.erase a := by
      intro x hx
      have e : x ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne e).mpr (sub (by simp [hx]))
    intro n hn
    rw [extract haveA]
    exact ih (f:=diff a f) h ht sub' n hn

lemma Vanish.add {L : List ℕ} {f g : Seq} (h : Vanish L f) (k : Vanish L g) :
    Vanish L (fun n => f n + g n) := by
  induction L generalizing f g with
  | nil => intro n hn; change f n + g n = 0; rw [show f n = 0 from h n hn,show g n = 0 from k n hn,add_zero]
  | cons a t ih =>
    change Vanish t (diff a _)
    rw [show diff a (fun n => f n + g n) = fun n => diff a f n + diff a g n by
      funext n; unfold diff; ring]
    exact ih h k

lemma Vanish.scale {L : List ℕ} {f : Seq} (h : Vanish L f) (c : ℤ) :
    Vanish L (fun n => c * f n) := by
  induction L generalizing f with
  | nil =>
    intro n hn
    change c * f n = 0
    rw [show f n = 0 from h n hn,mul_zero]
  | cons a t ih =>
    change Vanish t (diff a _)
    rw [show diff a (fun n => c * f n) = fun n => c * diff a f n by
      funext n; unfold diff; ring]
    exact ih h

lemma unique {L : List ℕ} {f : Seq} (h : Vanish L f)
    (hp : ∀ a ∈ L, 0 < a) (first : ∀ n, 0 < n → n ≤ L.sum → f n = 0) :
    ∀ n, 0 < n → f n = 0 := by
  induction L generalizing f with
  | nil => exact h
  | cons a t ih =>
    have ha := hp a (by simp)
    have hz : ∀ n, 0 < n → diff a f n = 0 := by
      apply ih h (fun m hm => hp m (by simp [hm]))
      intro n hn le
      rw [diff,first _ (by omega) (by simp; omega),first _ hn (by simp; omega),sub_zero]
    intro n
    induction n using Nat.strong_induction_on with
    | h n ind =>
      intro hn
      by_cases le : n ≤ a
      · exact first n hn (by simp; omega)
      have e := hz (n-a) (by omega)
      rw [diff,Nat.sub_add_cancel (by omega),ind (n-a) (by omega) (by omega),sub_zero] at e
      exact e

def allSteps := (List.range 34).map (· + 1)

lemma steps_ok : ∀ a ∈ allSteps, 0 < a := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  omega

lemma steps_sum : allSteps.sum = 595 := by decide +kernel

lemma allSteps_mem {k : ℕ} : k ∈ allSteps ↔ 0 < k ∧ k ≤ 34 := by
  simp only [allSteps,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,rfl⟩; omega
  · intro h; exact ⟨k-1,by omega,by omega⟩

-- Truncated generating series in base 2^52.

open Finset

def radix : ℕ := 2^52
def width : ℕ := 596
def modulus := radix ^ width
def pack (f : ℕ → ℕ) (l : ℕ) := ∑ i ∈ range l, f i * radix^i
def digit (u i : ℕ) := u / radix^i % radix

lemma rad_gt : 1 < radix := by decide
lemma rad_pos : 0 < radix := lt_trans Nat.zero_lt_one rad_gt

lemma pack_trunc (f : ℕ → ℕ) (a b : ℕ) :
    pack f (a+b) ≡ pack f a [MOD radix^a] := by
  unfold pack
  rw [sum_range_add]
  have d : radix^a ∣ ∑ x ∈ range b, f (a+x) * radix ^ (a+x) := by
    apply dvd_sum
    intro x _
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.add_zero,Nat.mod_mod]

lemma pack_add (f g : ℕ → ℕ) (l : ℕ) :
    pack (fun i => f i + g i) l = pack f l + pack g l := by
  simp [pack,add_mul,sum_add_distrib]

lemma pack_lt {f : ℕ → ℕ} {a : ℕ} (h : ∀ i < a, f i < radix) :
    pack f a < radix^a := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := Nat.mul_le_mul_right (radix ^ a) (h a (by omega))
    rw [Nat.succ_mul] at h2
    rw [pack,sum_range_succ,pow_succ,mul_comm (radix^a) radix]
    unfold pack at h1
    omega

lemma digit_eq {f : ℕ → ℕ} {n u : ℕ} (p : u ≡ pack f width [MOD modulus])
    (hn : n < width) (h : ∀ i < width, f i < radix) : digit u n = f n := by
  have e : u % radix^(n+1) = pack f (n+1) := by
    have q := p.of_dvd (show radix^(n+1) ∣ modulus from pow_dvd_pow radix hn)
    have r := pack_trunc f (n+1) (width-(n+1))
    rw [Nat.add_sub_of_le hn] at r
    exact Eq.trans (q.trans r) (Nat.mod_eq_of_lt (pack_lt (a:=n+1) (fun i hi => h i (by omega))))
  unfold digit
  rw [pow_succ] at e
  rw [← Nat.mod_mul_right_div_self,e,pack,sum_range_succ,mul_comm (f n),
    Nat.add_mul_div_left _ _ (pow_pos rad_pos n)]
  have lt := pack_lt (a:=n) (fun i hi => h i (by omega))
  unfold pack at lt
  rw [Nat.div_eq_of_lt lt,zero_add]

def geom (k : ℕ) := ((radix^k)^(width/k+1)-1) / (radix^k-1) - 1

lemma geom_identity {k : ℕ} (hk : 0 < k) :
    radix^k * (geom k + 1) = geom k + (radix^k)^(width/k+1) := by
  let b := radix^k
  let j := width/k+1
  have hb : 1 < b := one_lt_pow₀ rad_gt hk.ne'
  let s := ∑ i ∈ range j, b^i
  have he : b^j-1 = s*(b-1) := (geom_sum_mul_of_one_le hb.le j).symm
  have hs : 1 ≤ s := by
    have h := single_le_sum (f:=fun i => b^i) (s:=range j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show 0 < j by exact Nat.succ_pos _))
    simpa [s] using h
  have eg : geom k + 1 = s := by
    change (b^j-1)/(b-1)-1+1 = s
    rw [he,Nat.mul_div_cancel _ (by omega : 0 < b-1),Nat.sub_add_cancel hs]
  have ht : 1 ≤ b^j := one_le_pow₀ hb.le
  rw [mul_tsub, mul_one,mul_comm] at he
  change b * (geom k+1) = geom k + b^j
  rw [eg]
  have := Nat.mul_le_mul_right s hb.le
  omega

lemma pack_pop {f g : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (lo : ∀ n < k, f n = 0) (eq : ∀ n, f (n+k) = f n + g n) :
    pack f width ≡ geom k * pack g width [MOD modulus] := by
  let a := pack f width
  let c := pack g width
  let t := radix^k
  have h : a ≡ t*(a+c) [MOD modulus] := by
    have u : pack f k = 0 := sum_eq_zero (fun i hi => by rw [lo i (mem_range.mp hi),zero_mul])
    have p := (pack_trunc f width k).symm
    rw [Nat.add_comm width k] at p
    have e : pack f (k+width) = t*(a+c) := by
      unfold pack
      rw [sum_range_add,show ∑ i ∈ range k, f i * radix^i = 0 from u,zero_add]
      change _ = radix^k * (pack f width + pack g width)
      rw [← pack_add,pack,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add,show f (k+i) = f i + g i by rw [Nat.add_comm]; exact eq i]
      ring
    rw [e] at p
    exact p
  have dv : modulus ∣ t^(width/k+1) := by
    unfold modulus t
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.le_of_lt (Nat.lt_mul_div_succ width hk))
  have q : t*(geom k+1) ≡ geom k [MOD modulus] := by
    rw [show t*(geom k+1) = _ from geom_identity hk, Nat.ModEq,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
  have hh := (h.mul_left (geom k+1)).trans (show
      (geom k+1)*(t*(a+c)) ≡ geom k*(a+c) [MOD modulus] by
    rw [← mul_assoc,mul_comm (geom k+1) t]
    exact q.mul_right _)
  rw [add_mul,one_mul,mul_add] at hh
  exact Nat.ModEq.add_left_cancel' _ hh


def law (f : ℕ → ℕ) (L : List ℕ) := Vanish L (fun n => f n)
def Good (f : ℕ → ℕ) (u : ℕ) :=
  u ≡ pack f width [MOD modulus] ∧ law f allSteps

lemma Good.add {f g : ℕ → ℕ} {a b : ℕ} (hf : Good f a) (hg : Good g b) :
    Good (fun n => f n + g n) ((a+b)%modulus) := by
  constructor
  · rw [pack_add]
    exact (Nat.mod_modEq _ _).trans (hf.1.add hg.1)
  · unfold law
    simp only [Nat.cast_add]
    exact hf.2.add hg.2

lemma good_zero : Good (fun _ => 0) 0 := by
  constructor
  · simp [pack,Nat.ModEq]
  · exact vanish_zero _ (by simp)

lemma pack_one {f : ℕ → ℕ} (h : ∀ i, f i = if i = 0 then 1 else 0) :
    pack f width = 1 := by
  simp [pack,h,ite_mul,width]

-- Weighted cones and their positive integer points.

abbrev I := Fin 5
abbrev Y := I → ℕ
abbrev Z := I → ℤ

def live (w x : Y) := ∀ i, w i = 0 ↔ x i = 0
def mass (w x : Y) := ∑ i, w i * x i
def dot (z : Z) (x : Y) := ∑ i, z i * x i
def avoids (L : List Z) (x : Y) := ∀ z ∈ L, dot z x ≠ 0

open scoped Classical in
noncomputable def states (w : Y) (n : ℕ) : Finset Y :=
  (Fintype.piFinset (fun _ => range (n+1))).filter (fun x => live w x ∧ mass w x = n)

open scoped Classical in
noncomputable def bags (w : Y) (L : List Z) (n : ℕ) : Finset Y :=
  (states w n).filter (avoids L)

lemma mem_states {w x : Y} {n : ℕ} :
    x ∈ states w n ↔ live w x ∧ mass w x = n := by
  classical
  rw [states,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨h, rfl⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range,Nat.lt_succ_iff]
  by_cases e : w i = 0
  · rw [(h i).mp e]; omega
  apply le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e))
  exact single_le_sum (f:=fun j => w j * x j) (fun j _ => Nat.zero_le _) (mem_univ i)

lemma mem_bags {w x : Y} {n : ℕ} {L : List Z} :
    x ∈ bags w L n ↔ (live w x ∧ mass w x = n) ∧ avoids L x := by
  classical
  rw [bags,mem_filter,mem_states]

lemma size_bound (w : Y) (L : List Z) {n : ℕ} (hn : n < width) :
    (bags w L n).card < radix := by
  classical
  apply lt_of_le_of_lt (card_filter_le _ _)
  apply lt_of_le_of_lt (card_filter_le _ _)
  simp only [Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hn 5) (by decide : width^5 < radix)


open Function

def drop (w : Y) (i : I) : Y := update w i 0
def lower (x : Y) (i : I) : Y := update x i (x i - 1)
def raise (x : Y) (i : I) : Y := update x i (x i + 1)

lemma mass_up (w x : Y) (i : I) : mass w (raise x i) = mass w x + w i := by
  unfold mass
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => w j * x j) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, w j * raise x i j = ∑ j ∈ univ.erase i, w j * x j := by
    apply sum_congr rfl
    intro j hj
    rw [raise,update_of_ne (mem_erase.mp hj).1]
  rw [this,raise,update_self,mul_add,mul_one]
  omega

lemma mass_drop {w x : Y} {i : I} (h : x i = 0) : mass (drop w i) x = mass w x := by
  apply sum_congr rfl
  intro j _
  by_cases e : j = i
  · simp [e,h]
  · rw [drop,update_of_ne e]

lemma up_live {w x : Y} {i : I} (hi : w i ≠ 0) :
    live w (raise x i) ↔ live w x ∨ live (drop w i) x := by
  constructor
  · intro h
    by_cases h0 : x i = 0
    · right
      intro j
      by_cases e : j = i
      · simp [e,drop,h0]
      simpa [drop,raise,e] using h j
    · left
      intro j
      by_cases e : j = i
      · simp [e,h0,hi]
      simpa [raise,e] using h j
  · intro h j
    by_cases e : j = i
    · simp [e,raise,hi]
    rcases h with h|h <;> simpa [raise,drop,e] using h j

lemma states_up {w : Y} {i : I} (hi : w i ≠ 0) (n : ℕ) :
    (states w (n+w i)).card = (states w n).card + (states (drop w i) n).card := by
  have dis : Disjoint (states w n) (states (drop w i) n) := by
    rw [disjoint_left]
    intro x h h'
    have zero := ((mem_states.mp h').1 i).mp (by simp [drop])
    exact hi (((mem_states.mp h).1 i).mpr zero)
  rw [← card_union_of_disjoint dis,eq_comm]
  have key (x : Y) : x ∈ states w n ∪ states (drop w i) n ↔
      raise x i ∈ states w (n+w i) := by
    rw [mem_union,mem_states,mem_states,mem_states,mass_up,up_live hi,Nat.add_right_cancel_iff,
      or_and_right]
    by_cases h : live (drop w i) x
    · rw [mass_drop ((h i).mp (by simp [drop]))]
    simp [h]
  refine card_bij' (fun x _ => raise x i) (fun x _ => lower x i)
    (fun x h => (key x).mp h) ?_ ?_ ?_
  · intro x hx
    rw [key]
    have h : 0 < x i := Nat.pos_of_ne_zero (mt ((mem_states.mp hx).1 i).mpr hi)
    simpa [raise,lower,Nat.sub_add_cancel h] using hx
  · intro x _
    simp [raise,lower]
  · intro x hx
    have h : 0 < x i := Nat.pos_of_ne_zero (mt ((mem_states.mp hx).1 i).mpr hi)
    simp [raise,lower,Nat.sub_add_cancel h]

lemma states_lo {w : Y} {i : I} (hi : w i ≠ 0) {n : ℕ} (hn : n < w i) :
    (states w n).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨h,rfl⟩ := mem_states.mp hx
  have pos := Nat.pos_of_ne_zero (mt (h i).mpr hi)
  apply not_le_of_gt hn
  exact le_trans (Nat.le_mul_of_pos_right _ pos)
    (single_le_sum (f:=fun j => w j * x j) (fun j _ => Nat.zero_le _) (mem_univ i))


def product : List ℕ → ℕ
  | [] => 1
  | h::t => (geom h * product t)%modulus

noncomputable def count (w : Y) (n : ℕ) := (states w n).card

lemma states_empty (n : ℕ) :
    count 0 n = if n = 0 then 1 else 0 := by
  have e : states 0 n = if n = 0 then {0} else ∅ := by
    ext x
    rw [mem_states]
    have h : live 0 x ↔ x = 0 := by
      simp [live,funext_iff]
    rw [h]
    by_cases v : n = 0 <;> simp [v,mass,Ne.symm]
  unfold count
  rw [e]; split <;> simp

lemma product_ok (w : Y) (s : List I) (nd : s.Nodup) (hw : ∀ i, w i ≠ 0 ↔ i ∈ s) :
    product (s.map w) ≡ pack (count w) width [MOD modulus] ∧ law (count w) (s.map w) := by
  induction s generalizing w with
  | nil =>
    have : w = 0 := by funext i; simpa using hw i
    subst w
    constructor
    · rw [pack_one states_empty]; exact Nat.ModEq.refl _
    · exact vanish_zero _ (by intro n hn; simp [states_empty,hn.ne'])
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp nd
    have pos := (hw i).mpr (by simp)
    have sub : ∀ j, drop w i j ≠ 0 ↔ j ∈ t := by
      intro j
      by_cases e : j = i
      · simp [e,drop,hi]
      rw [drop,update_of_ne e,hw]; simp [e]
    have recu := ih (drop w i) ht sub
    have mt : t.map (drop w i) = t.map w := by
      apply List.map_congr_left
      intro j hj
      exact update_of_ne (by rintro rfl; contradiction) _ _
    rw [mt] at recu
    rw [List.map_cons]
    constructor
    · rw [product]
      refine (Nat.mod_modEq _ _).trans ((recu.1.mul_left _).trans ?_)
      exact (pack_pop (Nat.pos_of_ne_zero pos) (fun _ => states_lo pos) (states_up pos)).symm
    · change Vanish (t.map w) (diff (w i) (fun n => count w n))
      have e : diff (w i) (fun n => (count w n : ℤ)) = fun n => (count (drop w i) n : ℤ) := by
        funext n
        simp [diff,count,states_up pos]
      rw [e]; exact recu.2

def weights (w : Y) := (((List.finRange 5).filter (fun i => w i != 0)).map w)

lemma leaf_ok (w : Y) (nd : (weights w).Nodup) (sub : weights w ⊆ allSteps) :
    Good (count w) (product (weights w)) := by
  let s := (List.finRange 5).filter (fun i => w i != 0)
  have hw := product_ok w s ((List.nodup_finRange 5).filter _) (by simp [s])
  exact ⟨hw.1,Vanish.extend hw.2 nd sub⟩

-- Pruning and the three-way subdivision.

def pos (w : Y) (z : Z) : Bool :=
  (List.finRange 5).any (fun i => w i != 0 && decide (0 < z i))

def neg (w : Y) (z : Z) : Bool :=
  (List.finRange 5).any (fun i => w i != 0 && decide (z i < 0))

def mixed (w : Y) (L : List Z) := L.filter (fun z => pos w z && neg w z)
def valid (w : Y) (L : List Z) := L.all (fun z => pos w z || neg w z)

lemma pos_iff {w x : Y} (h : live w x) (z : Z) :
    pos w z ↔ ∃ i, 0 < z i * (x i : ℤ) := by
  simp only [pos,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    bne_iff_ne,decide_eq_true_iff]
  apply exists_congr
  intro i
  rw [Ne, h i]
  by_cases hz : x i = 0
  · simp [hz]
  have hx : 0 < (x i : ℤ) := by omega
  rw [and_iff_right hz,mul_pos_iff_of_pos_right hx]

lemma neg_iff {w x : Y} (h : live w x) (z : Z) :
    neg w z ↔ ∃ i, z i * (x i : ℤ) < 0 := by
  simp only [neg,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    bne_iff_ne,decide_eq_true_iff]
  apply exists_congr
  intro i
  rw [Ne,h i]
  by_cases hz : x i = 0
  · simp [hz]
  have hx : 0 < (x i : ℤ) := by omega
  rw [and_iff_right hz,← zero_mul (x i : ℤ),mul_lt_mul_iff_left₀ hx,zero_mul]

lemma prune {w x : Y} (h : live w x) (L : List Z) :
    avoids L x ↔ valid w L ∧ avoids (mixed w L) x := by
  simp only [valid,List.all_eq_true,Bool.or_eq_true,avoids,mixed,List.mem_filter,
    Bool.and_eq_true,pos_iff h,neg_iff h]
  constructor
  · intro a
    refine ⟨?_,fun z hz => a z hz.1⟩
    intro z hz
    by_contra! bad
    exact a z hz (sum_eq_zero (fun i _ => le_antisymm (bad.1 i) (bad.2 i)))
  · rintro ⟨v,r⟩ z hz
    by_cases p : ∃ i, 0 < z i * (x i : ℤ)
    · by_cases q : ∃ i, z i * (x i : ℤ) < 0
      · exact r z ⟨hz,p,q⟩
      push Not at q
      obtain ⟨i,hi⟩ := p
      exact ne_of_gt (sum_pos' (fun j _ => q j) ⟨i,mem_univ _,hi⟩)
    have q := (v z hz).resolve_left p
    push Not at p
    obtain ⟨i,hi⟩ := q
    exact ne_of_lt (sum_neg' (fun j _ => p j) ⟨i,mem_univ _,hi⟩)


def bump {R : Type} [Add R] (f : I → R) (i j : I) : I → R :=
  update f j (f j + f i)
def shear (x : Y) (i j : I) := update x i (x i + x j)
def undo (x : Y) (i j : I) := update x i (x i - x j)

lemma bump_mass (w x : Y) (i j : I) :
    mass w (shear x i j) = mass (bump w i j) x := by
  have a : mass w (shear x i j) = mass w x + w i * x j := by
    unfold mass
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => w k * x k) (mem_univ i)]
    have e : ∑ k ∈ univ.erase i, w k * shear x i j k = ∑ k ∈ univ.erase i, w k * x k := by
      apply sum_congr rfl
      intro k hk
      rw [shear,update_of_ne (mem_erase.mp hk).1]
    rw [e,shear,update_self,mul_add]; omega
  rw [a]
  unfold mass
  rw [← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun k => bump w i j k * x k) (mem_univ j)]
  have e : ∑ k ∈ univ.erase j, bump w i j k * x k = ∑ k ∈ univ.erase j, w k * x k := by
    apply sum_congr rfl
    intro k hk
    rw [bump,update_of_ne (mem_erase.mp hk).1]
  rw [e,bump,update_self,add_mul]; omega

lemma bump_dot (z : Z) (x : Y) (i j : I) :
    dot z (shear x i j) = dot (bump z i j) x := by
  have a : dot z (shear x i j) = dot z x + z i * x j := by
    unfold dot
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => z k * x k) (mem_univ i)]
    have e : ∑ k ∈ univ.erase i, z k * (shear x i j k : ℤ) = ∑ k ∈ univ.erase i, z k * (x k : ℤ) := by
      apply sum_congr rfl
      intro k hk
      rw [shear,update_of_ne (mem_erase.mp hk).1]
    rw [e,shear,update_self,Nat.cast_add,mul_add]; omega
  rw [a]
  unfold dot
  rw [← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun k => bump z i j k * x k) (mem_univ j)]
  have e : ∑ k ∈ univ.erase j, bump z i j k * (x k : ℤ) = ∑ k ∈ univ.erase j, z k * (x k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    rw [bump,update_of_ne (mem_erase.mp hk).1]
  rw [e,bump,update_self,add_mul]; omega


def newW (w : Y) (i j : I) (e : Bool) : Y :=
  if e then drop (bump w i j) i else bump w i j
def newL (L : List Z) (i j : I) := L.map (fun z => bump z i j)
def branch (i j : I) (e : Bool) (x : Y) := if e then x i = x j else x j < x i

lemma shear_live {w x : Y} {i j : I} (ne : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0) (e : Bool) :
    live (newW w i j e) x ↔ live w (shear x i j) ∧ branch i j e (shear x i j) := by
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    have hjx : x j ≠ 0 := mt h2.mpr (by cases e <;> simp [newW,drop,bump,ne.symm,hj])
    constructor
    · intro k
      by_cases ek : k = i
      · subst k
        simp [shear,hi]
        omega
      by_cases ej : k = j
      · subst k
        simp [shear,ne.symm,hj]
        omega
      cases e <;> simpa [shear,newW,drop,bump,ek,ej] using h k
    · cases e <;> simp [branch,shear,ne.symm,newW,bump,drop,ne,hi] at h1 ⊢ <;> omega
  · rintro ⟨h,hb⟩ k
    by_cases ek : k = i
    · subst k
      cases e <;> simp [branch,shear,ne.symm,newW,drop,bump,ne,hi] at hb ⊢ <;> omega
    by_cases ej : k = j
    · subst k
      cases e <;> simpa [shear,newW,drop,bump,ne.symm,hj] using h j
    cases e <;> simpa [shear,newW,drop,bump,ek,ej] using h k


noncomputable def F (w : Y) (L : List Z) (n : ℕ) := (bags w L n).card

open scoped Classical in
lemma branch_card {w : Y} {i j : I} (ne : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (L : List Z) (e : Bool) (n : ℕ) :
    F (newW w i j e) (newL L i j) n = ((bags w L n).filter (branch i j e)).card := by
  have key (x : Y) : x ∈ bags (newW w i j e) (newL L i j) n ↔
      shear x i j ∈ (bags w L n).filter (branch i j e) := by
    rw [mem_bags,mem_filter,mem_bags]
    have hL : avoids (newL L i j) x ↔ avoids L (shear x i j) := by
      simp [avoids,newL,bump_dot]
    rw [hL]
    by_cases h : live (newW w i j e) x
    · have hm : mass (newW w i j e) x = mass w (shear x i j) := by
        rw [bump_mass]
        cases e
        · rfl
        · exact mass_drop ((h i).mp (by simp [newW,drop]))
      rw [hm,shear_live ne hi hj]
      tauto
    rw [shear_live ne hi hj] at h ⊢
    tauto
  refine card_bij' (fun x _ => shear x i j) (fun x _ => undo x i j)
    (fun x h => (key x).mp h) ?_ ?_ ?_
  · intro x hx
    rw [key]
    have le : x j ≤ x i := by
      have hb := (mem_filter.mp hx).2
      cases e <;> simp [branch] at hb <;> omega
    simpa [shear,undo,ne.symm,Nat.sub_add_cancel le] using hx
  · intro x _
    simp [shear,undo,ne.symm]
  · intro x hx
    have le : x j ≤ x i := by
      have hb := (mem_filter.mp hx).2
      cases e <;> simp [branch] at hb <;> omega
    simp [shear,undo,ne.symm,Nat.sub_add_cancel le]

lemma partition_F {w : Y} {i j : I} (ne : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (L : List Z) : F w L = fun n =>
      F (newW w i j false) (newL L i j) n +
      F (newW w j i false) (newL L j i) n +
      F (newW w i j true) (newL L i j) n := by
  classical
  funext n
  rw [branch_card ne hi hj,branch_card ne.symm hj hi,branch_card ne hi hj]
  let S := bags w L n
  let T := S.filter (fun x => ¬ branch i j true x)
  have a : T.filter (branch i j false) = S.filter (branch i j false) := by
    ext x; by_cases hx : x ∈ S <;> simp [T,branch,hx]; omega
  have b : T.filter (fun x => ¬ branch i j false x) = S.filter (branch j i false) := by
    ext x; by_cases hx : x ∈ S <;> simp [T,branch,hx]; omega
  have et := card_filter_add_card_filter_not (s:=T) (branch i j false)
  rw [a,b] at et
  rw [et,add_comm]
  exact (card_filter_add_card_filter_not (s:=S) (branch i j true)).symm

-- A 40-bit record carries two 3-bit coordinate indices and three 11-bit child indices.
def pivots : ℕ := 0x14000000001400087d0f430000000004000876000100087400030000000002000870000400086e000100086c00030008730d540000000013000866001400000000130008620014000000000200085e001300085c00140008610b43000000001300085600144328590a810008690a5c0008790a0b0000000013000001098b000000000b00084b090a000000000200000000020008420001000000000200083e0013422841078b0000000001000838000b00083b06ca0008470683000000000b000000000100082e000b0008310583000833055400084f050c0000000014000000001c0000000013000820001c00082303d4000825038b0000000013000001030a0008160014000000000a0008120014000815020b00081b01cc000000000c00080a000a000808000b000000000b0000000014000805004a000807001c000000000a000000001c0007fcff4b0007feff0c00080cfed3000000000b0007f2000c0007f0000a000000000a000000001c0007ecfd4c0007eefd13000000000b000000fc810007e2000a000000001c0007e0fbcc00000000030000000003000000000a0007d8fac1000000000300000000140007d2fa1c3ed7d4f9cc0007dcf9930007e6f944000000000c00000000130007c6f88a000000000100000000140007be00130007c0f78a000000000a0007b800130007baf6cc0007c2f6840007c8f64b0007f4f614000826f5c2000000000c0007aa000c0007a8000a000000f4c100000000010007a2000c000000f40100079e000a0007a4f38400000000040007980003000000000200079400030007920004000796f214000000000b000000000b000000f143000000000c000786000b000000000a000782000b000780000c000784efd43c6788ef8400000000030007780004000000000300077400040000000001000770000300076e0004000772ed8b00000000040007680003000000000200076400030007620004000766ec143bb76aebca3c777aeb8100000000030007580004000000000a000756ea8100075aea4c00079aea1c0000000014000000001400074a0013000000000a00074600130007440014000748e84c00074ce81c000000001c000000001300073a001c00073ce7140000000013000000e68a00000000130007300014000000e5ca000000000a00072a001400072ce50b00000000140007240013000000e44a000000000200071e0013000000e38a00071a0014000720e304399726e2dc000736e28c00073ee24100074ee202000000000b000000e1830000000003000708000200070ae0ca000000000a000000e042000704e01300000000030006fc000100000000030006f8000200000000030006f4000200000000010006f000030006ee00020006f2dd8b00000000030006e8000237b6eadccc00000000030006e200010006e0000237d6e4dbca000000000a0006da000c00000000010006d6000a0006d4000c0006d8da420006dcda130006fed9c10000000004000000000a0006c8000b0006cad8c100000000010006c2000b0006c4d8020000000014000000d78400000000040006bad7020006b600010006bed68a000000000a000000d60100000000010006aed5820006b2d54c0006ccd51c00070ed4d4000000001c0006a2001c000000d413000000d3c3000000000300069a001c000000d303000000d2d300069cd28400000000010006900004000000000b000000000b000000d141000000000b000686001c346688d08400000000010006800004000000000100067c000300000000030006780001000676000400000000010006720004000674ce0b000000000100066c000300066a000433d66ecd1c00067eccd3347682cc83000692cc4c000000000c000000000a00065c000c00065ecb54000000000c000000000a000654000c000656ca54000000000a00064e000b000000000b00064a000c000000000a000646000c000644000b000648c853000000000a00063e000b00063c000c326640c754000650c71c000658c6c3000660c6820000000013000000c602000000000b000000000b000000c541000000000b000000c4d3316628c48200062ec44a0000000013000000c3c2000620c38c0000000013000618001c0000000003000000c293000612001c000616c202000000000100060c00020000000001000608000300060600020000000001000602000200000000030005fe00010005fc000200000000010005f800020005fabecb00000000010005f200023005f4be1c305604bdd300060ebd8a0000000013000000bd0b0005e6001c0000000003000000bc4b000000bc130005de001c0005e4bb820005eabb4c00061abb03000632bad400000000130005d20014000000000a0005ce00140005cc00130005d0b94b000000000300000000130005c4001400000000030005c2b81300000000030005bc00042e35beb75400000000010005b6000400000000010000000001000000000a0005ae00140005ac00130005b0b54a00000000010005a600042d95a8b49400000000010005a0000400059e00032da5a2b3930005b8b34b0005c8b302000000000200059400030005920004000000000100058e000300058c0004000000000a0005880013000586001400058ab082000590b04a000000000200057e0004000580af93000000000200057aaf14000596aecc0005d4ae9c0006a4ae4b0007acae0300000000140000000014000000001400056aad0b000000000c000000ac94000566ac4a00056cac01000000001c000000ab94000000001c000000ab14000000001c000000aa94000000000c000000aa1c000000a9d4000552a98b2ad556a941000000001c000000a8cc000000a894000548a84a000000000c00053e000a000000a781000000000a000000a70100053aa6d4000540a69300055ea6430000000013000000a5ca000000a5820000000013000000a502000000a4ca000000000a000000a442000524a40b00052aa3c30000000013000000a3430000000003000518a2c200051ca281000000001c000000a20c000000a1c4000000001c000000a144000000a10c000000000c000000a084000506a04b00050ca003000000001c0000009f8300000000030004fa9f040004fe9ec10005129e940005309e42000000001400000000130004ec00140004ee9d5c00000000140000009cc40000009c9c00000000140000009c0a0004de00130000009b8200000000130000009b0a0000009ac20004da9a9c0000000013000000000c00000099c40004d0999c0004d299540004e2990a000000000400000000030004c200040004c4981c00000097d40004c697930004e89742000000000c0004b6000a000000000c0004b2000b000000000c0004ae000a000000000c0004aa000b000000000c0004a6000b000000000c0004a2000b000000000a00049e000c00049c000b0004a093542544a49302000000000c000494000a000492000b2564969213000000000a00048c000c00048a000b00048e91140004b090c2000000000c000482000a000480000b25a4848fd3000000000400000000130000008f02000476001300047a8e820000000004000000000a00046e00130000008d820000008d4a00046800130004708cc20004728c8b00047c8c5c0000000002000000001c00045e8b93000000000c00000000020004588aca000000000c0000008a5c0004548a1300045a89cb00046089940004b88941000000001c00000088cb00000088930000008843000000001300000087cb00000087830004408754000000001c00000086d300000086830000000013000000860300043285d4000000000c0000008554000000000c00000084dc0000008494000000000c0000008414000000000c0000008394000000001c000000830c00000082d4000000000c0000008254000414820b20f41a81c3214422819300042c814a00043881010000000013000000000c00000080440004048014000000001300000000040003fc7f54000000000b000000000b0000007e93000000000b00000000040003f07dcc1fb3f27d940003f87d4a0003fe7d010004067cdc00000000010003e2000b000000000a0003de000b0000007b81000000000b0000007b01000000000a0000007a810003d2000b0003d67a131f03da79c2000000000a000000794100000000010003c878c20003cc78830000000004000000781c000000000c000000779c0000007744000000001c00000076c4000000000c0000007644000000761c0003b475cb1df3b87581000000000c000000750400000000040003a674810003aa74430003c27414000000000c0000007381000000000c0000007301000000000c000394000a0000007241000000000c00000071c1000000000a00038a000c000000710100038c70d41cb3907082000000000a000380000c0000006fc10003826f94000000000b000378000c0000006ec10000000001000372000c0003746e031cd37a6dd3000000000a0000006d420000006d0a0000006cc20003640013000362001400000000020000006bc200035c001300035a00140003606b0100036c6ac400039e6a9c0003e46a420004486a030004f069cb0000000013000000694a000000000a00034868cb000000000c0000006841000000001300034067cb000000001300033a00140000006702000000000a00033400140003320013000000660200033665cb00033c658a000000000a0000006501000326000b00032a649400000000030003200001000000000100031e638b00031a000a000322631300034462c20000000002000000000c0003126214000000000c00030c000b00030e61530000000002000000000b0003066093000308605c000000000100000000140002fc00130000005f420002f800140002f600130002fe5e82000000000100000000130000005dc20002ec00130002f05d420002f25d1c000000000c0000005c94000000000c0000005c1c00000000140000005b8c0000005b5c000000000c0000005ad4000000000c0000005a5c000000000c00000059dc0000000014000000594c000000591c000000000c000000589c0002c6584a1682cc5802000000000c0000005794000000575c16a2be57130002d856ca0002de5682000000000c000000561400000055dc1712b255930002e6554b000300550a00031454c4000000000c000000544100000000130002a053ca000000001c0000000001000000001c00029852cc000000001c000000525314d294520a0000000001000000001300028c514a00028e511400029c50c40000000013000282001c0000005003000000000b00027c001c0000004f530000004f0300027e4eca000000000c000272000a000000000c00026e000b00026c000a000000000c000268000a000000000c000264000a000000000c000260000a000000000b00025c000c00025a000a00025e4b1c1332624ac313826a4a9300000000130000004a03000000000b0000004993000000494300024e490a00025248d40002744884000284484b000000000c00000047c40000000014000000474c0000004704000000000c0000004684000000000c000000461400000045c40000000014000000454c0000004504000000000c0000004484000226444a11922c440200023643ca000000001c000000434c00000043040000000004000000428c000216424311e21c42130000000014000000418200020a001400000041020002060013000000408a000000000200000040020001fe00130000003f8a0002023f4400020e3f0100000000010001f4000b000000000c0001f0000b0000003dc1000000000c0000003d410001e8000b000000000b0000003c810001e63c5c0f91ec3c04000000000c0000003b8100000000010001da3b040001de3ac300000000040000003a5c000000001400000039dc0000003984000000001c000000390400000000140000003884000000385c0001c638130e81ca37c20000000014000000374400000000040001b836c20001bc36830001d4364a0001f6360b00024035c20002a43583000000001c000000350b000000000b0001a6348c000000000b000000340100019e000c000000000a0000003341000000001c00019832cc000000001c00000032530000003203000000000b000000319300018a001c000000310300018e30cc000194308b00019c3053000000000400017e0001000000000100017c2f4c000178000b0001802edc0001a22e830000000003000000000c0001702ddc000000000a000000000300016a2d13000000000a000164000c0001662c5c00016c2c140000000001000000001c0000002b43000158001c00015c2ac300000000010000000013000150001c00000029c3000000299300014a001c000152290300015428d4000000000a0001420013000000000a00013e00140000000013000000274a0001380014000000000a0001340013000000000a0001300014000000000a00012c00140000000013000000250a0001260014000000000a0001220014000124240b09712a23c3000000000a00011a0013000118001409911c22dc000136228b00013c2243000000000a00010e001300010c00140a0110215c000144210c00015e20cb0001722082000000000a0000002001000000001c0000fe1f8b0000000001000000001c0000f81ecb0000000014000000000100000000140000f01dca00000000140000001d5c0790ec1d0b0000f41cd30000fa1c82000000001c0000001c140000001bc4000000000c0000001b540000001b1c0000001ac40000dc1a8b000000001c0000001a04000000000c000000199c00000019440000ce190b000000000a0000c4000b000000000a0000c0000c0000be000b000000000a0000ba000b000000000a0000b6000b000000000c0000b2000a0000b0000b000000000a0000ac000b0000ae155405c0b415040610bc14dc0000c614930000d214420000e2140c000000000a00000013820000000013000000130a00000012c2000000000a0000001242000000000a00008e001300000011820000000013000000110a00000010c2000000000a0000001042000084100b04808a0fc30000940f8b00000000140000000f0a0000000ec200000000020000000e4a0000740e0404d07a0ddc00000000130000000d430000000d130000000cc3000064001c0000000c4b00000000030000000bc300005c001c0000000b4b0000600b0200006c0ac10000000001000052000c000000000a00004e000c0000000981000000000c0000000901000000000a0000000881000042000c000046081402804a07c2000000000a0000000741000000000100003806c200003c068400000000020000300014000000001300002c00140000000542000000001400000004c200000000130000000442000020001400002403dc0170280383000000001300000003020000000002000016028300001a0244000032020b00005401cc00009e018300010201440001aa011400034c00cc00056e00840000000000

def merge (a b c : Option ℕ) : Option ℕ :=
  match a,b,c with
  | some x,some y,some z => some (((x+y)%modulus+z)%modulus)
  | _,_,_ => none

def chooseI (p : ℕ) : I := ⟨p%8%5, Nat.mod_lt _ (by decide)⟩

def solve : ℕ → Y → List Z → ℕ → Option ℕ
  | 0,_,_,_ => none
  | fuel+1,w,L,k =>
    if valid w L then
      let M := mixed w L
      if M.isEmpty then
        let a := weights w
        if decide a.Nodup && a.all (fun h => decide (0 < h ∧ h ≤ 34))
        then some (product a) else none
      else
        let p := pivots >>> (40*k)
        let i := chooseI p
        let j := chooseI (p >>> 3)
        if i != j && w i != 0 && w j != 0 then
          merge (solve fuel (newW w i j false) (newL M i j) ((p >>> 6)%2048))
            (solve fuel (newW w j i false) (newL M j i) ((p >>> 17)%2048))
            (solve fuel (newW w i j true) (newL M i j) ((p >>> 28)%2048))
        else none
    else some 0

lemma merge_ok {f g h : ℕ → ℕ} {a b c : Option ℕ} {u : ℕ}
    (fa : ∀ x, a = some x → Good f x)
    (gb : ∀ x, b = some x → Good g x)
    (hc : ∀ x, c = some x → Good h x)
    (he : merge a b c = some u) :
    Good (fun n => f n + g n + h n) u := by
  cases a <;> cases b <;> cases c <;> simp only [merge,reduceCtorEq,Option.some.injEq] at he
  subst u
  exact ((fa _ rfl).add (gb _ rfl)).add (hc _ rfl)

lemma solve_ok (fuel : ℕ) (w : Y) (L : List Z) (k u : ℕ)
    (he : solve fuel w L k = some u) : Good (F w L) u := by
  induction fuel generalizing w L k u with
  | zero => simp [solve] at he
  | succ fuel ih =>
    rw [solve] at he
    split at he
    next hv =>
      have e : F w L = F w (mixed w L) := by
        funext n; unfold F
        congr 1; ext x
        rw [mem_bags,mem_bags]
        constructor
        · rintro ⟨a,b⟩; exact ⟨a,((prune a.1 L).mp b).2⟩
        · rintro ⟨a,b⟩; exact ⟨a,(prune a.1 L).mpr ⟨hv,b⟩⟩
      rw [e]
      dsimp only at he
      split at he
      next hm =>
        have ee : mixed w L = [] := by simpa using hm
        rw [ee]
        have e0 : F w [] = count w := by
          funext n; unfold F count
          congr 1; ext x
          simp [mem_bags,mem_states,avoids]
        rw [e0]
        split at he
        next h =>
          simp only [Option.some.injEq] at he
          rw [← he]
          simp only [Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true] at h
          exact leaf_ok _ h.1 (fun i h' => allSteps_mem.mpr (h.2 i h'))
        contradiction
      next hm =>
        split at he
        next h =>
          simp only [Bool.and_eq_true,bne_iff_ne] at h
          rw [partition_F h.1.1 h.1.2 h.2]
          exact merge_ok (ih _ _ _ ) (ih _ _ _) (ih _ _ _) he
        contradiction
    next hv =>
      simp only [Option.some.injEq] at he
      have e : F w L = fun _ => 0 := by
        funext n
        rw [F,card_eq_zero,eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨a,b⟩ := mem_bags.mp hx
        exact hv ((prune a.1 L).mp b).1
      rw [e,← he]
      exact good_zero

-- Start from all pairs of different subsets of the five parts.

def base : Y := fun i => 5 - i.val

def masks := (List.finRange 5).sublists.map List.toFinset

def coeff (s : Finset I) (i : I) : ℤ := ((s.filter (fun j => i ≤ j)).card : ℤ)

def forms : List Z := masks.flatMap fun s =>
  ((masks.filter (fun t => s != t)).map (fun t i => coeff s i - coeff t i))

def parts (x : Y) (i : I) : ℕ := ∑ j ∈ Iic i, x j

lemma mask_all (s : Finset I) : s ∈ masks := by
  let l := (List.finRange 5).filter (fun i => i ∈ s)
  have h : l ∈ (List.finRange 5).sublists := List.mem_sublists.mpr (List.filter_sublist)
  apply List.mem_map.mpr
  exact ⟨l,h,by ext j; simp [l]⟩

lemma coeff_sum (s : Finset I) (x : Y) :
    dot (coeff s) x = (∑ i ∈ s, parts x i : ℕ) := by
  unfold dot coeff parts
  push_cast
  have h (j : I) :
      ((s.filter (fun i => j ≤ i)).card : ℤ) * x j =
      ∑ i ∈ s, if j ≤ i then (x j : ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,show univ.filter (fun j : I => j ≤ i) = Iic i by ext; simp]

lemma forms_ok (x : Y) :
    avoids forms x ↔ Injective (fun s : Finset I => ∑ i ∈ s, parts x i) := by
  have d (s t : Finset I) :
      dot (fun i => coeff s i - coeff t i) x =
      (∑ i ∈ s, parts x i : ℕ) - ((∑ i ∈ t, parts x i : ℕ) : ℤ) := by
    rw [← coeff_sum,← coeff_sum]
    simp [dot,sub_mul,sum_sub_distrib]
  constructor
  · intro a s t he
    dsimp only at he
    by_contra ne
    have hh : (fun i => coeff s i - coeff t i) ∈ forms :=
      List.mem_flatMap.mpr ⟨s,mask_all s,List.mem_map.mpr
        ⟨t,List.mem_filter.mpr ⟨mask_all t,bne_iff_ne.mpr ne⟩,rfl⟩⟩
    exact a _ hh (by rw [d,he,sub_self])
  · intro a z hz
    obtain ⟨s,_,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    rw [d]
    exact sub_ne_zero.mpr (fun e => bne_iff_ne.mp (List.mem_filter.mp ht).2 (a (by exact_mod_cast e)))


def gaps (f : Y) : Y := ![f 0, f 1 - f 0, f 2 - f 1, f 3 - f 2, f 4 - f 3]

lemma live_base (x : Y) : live base x ↔ ∀ i, 0 < x i := by
  unfold live
  apply forall_congr'
  intro i
  have hi : base i ≠ 0 := by unfold base; omega
  simp [hi,Nat.pos_iff_ne_zero]

lemma part_eq (x : Y) : parts x = ![x 0, x 0 + x 1, x 0 + x 1 + x 2,
    x 0 + x 1 + x 2 + x 3, x 0 + x 1 + x 2 + x 3 + x 4] := by
  funext i
  unfold parts
  rw [show Iic i = univ.filter (fun j : I => j ≤ i) by ext; simp,sum_filter]
  fin_cases i <;> simp [Fin.sum_univ_succ,Fin.le_def] <;> omega

lemma gaps_parts (x : Y) : gaps (parts x) = x := by
  rw [part_eq]
  funext i; fin_cases i <;> simp [gaps]

lemma parts_gaps {f : Y} (hf : StrictMono f) (hp : 0 < f 0) :
    live base (gaps f) ∧ parts (gaps f) = f := by
  have a := hf (by decide : (0 : I) < 1)
  have b := hf (by decide : (1 : I) < 2)
  have c := hf (by decide : (2 : I) < 3)
  have d := hf (by decide : (3 : I) < 4)
  rw [live_base,part_eq]
  constructor
  · intro i; fin_cases i <;> simp [gaps] <;> omega
  · funext i; fin_cases i <;> simp [gaps] <;> omega

lemma parts_mono {x : Y} (h : live base x) : StrictMono (parts x) := by
  intro i j hij
  exact sum_lt_sum_of_subset (Iic_subset_Iic.mpr hij.le) (mem_Iic.mpr (le_refl j))
    (by simpa using hij) ((live_base x).mp h j) (fun _ _ _ => Nat.zero_le _)

lemma sum_parts (x : Y) : ∑ i, parts x i = mass base x := by
  rw [part_eq]
  simp [mass,base,Fin.sum_univ_succ]
  omega

def asSet (x : Y) := univ.image (parts x)

def diss (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

lemma diss_iff {x : Y} (h : live base x) : diss (asSet x) ↔ avoids forms x := by
  rw [forms_ok]
  have hi := (parts_mono h).injective
  have sub (s : Finset I) : s.image (parts x) ∈ (asSet x).powerset :=
    mem_powerset.mpr (image_mono _ (subset_univ _))
  constructor
  · intro d s t he
    apply image_injective hi
    apply d _ (sub s) _ (sub t)
    rw [sum_image hi.injOn,sum_image hi.injOn]
    exact he
  · intro hinj A ha B hb he
    obtain ⟨s,_,rfl⟩ := subset_image_iff.mp (mem_powerset.mp ha)
    obtain ⟨t,_,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hb)
    rw [sum_image hi.injOn,sum_image hi.injOn] at he
    rw [hinj he]

open scoped Classical in
noncomputable def target (n : ℕ) :=
  ((Icc 1 n).powerset.filter (fun s => s.sum id = n ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = 5)

lemma mem_target {n : ℕ} {s : Finset ℕ} : s ∈ target n ↔
    (s ⊆ Icc 1 n ∧ s.sum id = n ∧ diss s) ∧ s.card = 5 := by
  classical
  simp [target,diss]

lemma target_card (n : ℕ) : F base forms n = (target n).card := by
  refine card_bij (fun x _ => asSet x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨h,hm⟩,hd⟩ := mem_bags.mp hx
    have hi := (parts_mono h).injective
    refine mem_target.mpr ⟨⟨?_,?_,(diss_iff h).mpr hd⟩,?_⟩
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      apply mem_Icc.mpr
      constructor
      · apply le_trans ((live_base x).mp h i)
        exact single_le_sum (f:=x) (fun j _ => Nat.zero_le _) (mem_Iic.mpr le_rfl)
      · rw [← hm,← sum_parts]
        exact single_le_sum (f:=parts x) (fun j _ => Nat.zero_le _) (mem_univ i)
    · rw [asSet,sum_image hi.injOn]
      exact (sum_parts x).trans hm
    · rw [asSet,card_image_of_injective _ hi]
      exact card_fin _
  · intro x hx y hy e
    have mx := parts_mono (mem_bags.mp hx).1.1
    have my := parts_mono (mem_bags.mp hy).1.1
    have hcard : (asSet y).card = 5 := by
      rw [asSet,card_image_of_injective _ my.injective]
      exact card_fin _
    have q : parts x = parts y := by
      refine (orderEmbOfFin_unique hcard ?_ mx).trans (orderEmbOfFin_unique hcard ?_ my).symm
      · intro i; rw [← e]; exact mem_image_of_mem _ (mem_univ i)
      · intro i; exact mem_image_of_mem _ (mem_univ i)
    exact (gaps_parts x).symm.trans ((congrArg gaps q).trans (gaps_parts y))
  · intro s hs
    obtain ⟨⟨sub,hm,hd⟩,hc⟩ := mem_target.mp hs
    let f : Y := s.orderEmbOfFin hc
    have hp : 0 < f 0 := (mem_Icc.mp (sub (s.orderEmbOfFin_mem hc 0))).1
    obtain ⟨h,he⟩ := parts_gaps (f:=f) (s.orderEmbOfFin hc).strictMono hp
    have e : asSet (gaps f) = s := by rw [asSet,he]; exact image_orderEmbOfFin_univ s hc
    refine ⟨gaps f,mem_bags.mpr ⟨⟨h,?_⟩,(diss_iff h).mp (e.symm ▸ hd)⟩,e⟩
    rw [← sum_parts,← hm,← e,asSet,sum_image (parts_mono h).injective.injOn]
    rfl

-- The coefficients of degrees zero through 595 in 52-bit fields.
def initialPack : ℕ := 0x23db41f000000228cfd4000000235c0d0000000221285400000022e0d870000002193c8c00000022614c8000000212156700000021e5e5c00000020a2cd3000000216e6ba000000203004b00000020f2fd40000001fb940d000000207b5dc0000001f465dc0000002007e400000001ecfb3d0000001f903170000001e6452e0000001f1c5990000001ded96e0000001eac9b70000001d824ac0000001e38bec0000001d12b540000001dc8b430000001ca75ed0000001d5c7270000001c381fa0000001cec3600000001bd3d210000001c7ff510000001b6489e0000001c1748a0000001affd4a0000001baac720000001a97ee00000001b41ecb0000001a338320000001adca2a00000019cb5270000001a73b6a000000196d94a0000001a0e6fb000000190569100000019aca0200000018a7de3000000194729000000018466ed00000018e512c00000017e8a800000001886b98000000178769e0000001824a2b000000172ffe200000017c5f6800000016cee34000000176ac3c0000001677734000000170bebe000000161cb4c00000016b0a2b00000015c54f6000000165894c000000156a66500000015fd10e000000151947600000015a4de100000014bea81000000154fb57000000146d66600000014f79160000001418cd700000014a26f400000013c746a00000014507df0000001372ee200000013fb43300000013278f800000013a912300000012d319f000000135a28f00000012878a70000001307ebf0000001238d2200000012b8d1d00000011ed809000000126cb42000000119eea2000000121d5800000001158dab00000011d1337000000110a7b80000001187db500000010c45ee000000113b84e000000107b86600000010f1ff4000000103579d00000010ab6110000000feca450000001061eb60000000fabf10000000101b37b0000000f62e8c0000000fd74640000000f224810000000f907e20000000edec5a0000000f4c5560000000e9e0c50000000f0b1120000000e5a7f50000000ec6fca0000000e1e8a00000000e858e00000000ddb5100000000e46bf20000000d9f8240000000e052490000000d610d00000000dc65300000000d2534a0000000d89ffc0000000ce6b960000000d4af500000000cafd8b0000000d0e9560000000c718100000000cd48aa0000000c3a5be0000000c9824c0000000c00c130000000c5e1880000000bc99b20000000c268420000000b902a80000000bec65c0000000b5d7d70000000bb49360000000b2418f0000000b7f5fb0000000af17bf0000000b47a280000000abc4c70000000b123260000000a89b660000000adf1700000000a54d8c0000000aa981a0000000a2673e0000000a7667500000009f19470000000a4560200000009c2f4c0000000a122ae000000099270a00000009e119800000009640df00000009b222c0000000933601000000098119d0000000908e9f000000095225200000008d84f3000000092547b00000008adfe700000008f638900000008815e800000008c93ac0000000856df0000000089e6fd000000082a68800000008716f700000008038b300000008467a400000007d745a000000081d7ab00000007b07af00000007f26490000000787ca800000007c95d8000000076119000000007a248f00000007384b200000007792cc00000007152310000000751fcc00000006ec996000000072c8d800000006c96cb000000070567500000006a44a700000006dffb30000000680eec00000006bc595000000065c1130000000696efa000000063c29100000006733360000000617338000000065159f00000005f72c0000000062daae00000005d571a000000060bacd00000005b5aaf00000005eb668000000059407800000005c943000000005771d200000005a90aa0000000555a4e000000058a5120000000538b0a0000000569f46000000051a3e0000000054b2e600000004fd638000000052decc00000004df061000000050f32500000004c507900000004f1ede00000004a694a00000004d63ec000000048ca7a00000004b8fd400000004712ac000000049d24000000004573610000000482efc000000043bc6a000000046723e00000004244ec000000044ccf500000004091be0000000433d8200000003f1cea000000041975d00000003d90b100000004008f700000003c1bcc00000003e8fb900000003a8fad00000003cffc4000000039447600000003b85c2000000037bb5800000003a1f690000000366d41000000038a5b00000000350b9f0000000374077000000033bda2000000035ef190000000325dd8000000034890f00000003133ee000000033361f00000002fd57d000000031f8a200000002ead36000000030a69100000002d6f7b00000002f66dd00000002c486500000002e3b4100000002b0e6600000002cfafc00000002a07f100000002bcf6c000000028ce1f00000002ab46c000000027c5fc00000002987c8000000026af630000000286c58000000025a9e9000000027611a00000002492830000000264716000000023aa5d0000000253cda00000002293f100000002442df000000021ae230000000233898000000020b6820000000223d4400000001fcf6a000000021540300000001ed982000000020592d00000001e0d8d00000001f6f2700000001d19ca00000001e938700000001c4e9d00000001da7de00000001b752f00000001cccd200000001aac0b00000001bff91000000019d23200000001b23a4000000019227500000001a559f0000000184c4300000001995450000000179bed000000018c8a3000000016dd9400000001808700000000162c0100000001755ba0000000157155000000016958a000000014d89e000000015e1c10000000141d350000000153b85000000013844a00000001488fe000000012dead000000013e22200000001248430000000134777000000011a42a0000000129fe200000001120ac00000001205e70000000107eeb000000011764300000000ffb34000000010db1900000000f6dd20000000104ba800000000eeb5d00000000fc61500000000e5ee900000000f373800000000def0d00000000eb22f00000000d627d00000000e373800000000cf39e00000000db28a00000000c7a8600000000d364000000000c0c1700000000cc64c00000000b93c400000000c4b6000000000b33d300000000bda2400000000abe0800000000b71d100000000a605600000000b000d000000009f95400000000a98700000000099b6c00000000a389e0000000093512000000009d0c0000000008e735000000009712f000000008829500000000918f1000000008337a000000008ba2e000000007dd7100000000862a00000000078f1f00000000812a90000000073a66000000007baee000000006f8c30000000076abc000000006a50300000000722840000000066443000000006d2ef0000000061b340000000068a2f000000005dbf3000000006482b000000005956f000000005fedf000000005603a000000005bd480000000051a9b00000000581b1000000004e48f0000000054005000000004aaf600000000504380000000047692000000004cde50000000043cbc00000000492dd00000000411860000000045d1d000000003d8570000000042c66000000003aeb4000000003f73c0000000037ed6000000003c62400000000354c70000000039b70000000003266a0000000036b4f00000000304140000000034026000000002d6e60000000031972000000002b53d000000002edd20000000028f48000000002c8000000000026e93000000002a5e900000000248d80000000027f990000000022eaa0000000025d770000000020b190000000023ec8000000001f1330000000021d65000000001d385000000001ff07000000001b960000000001e4bc0000000019d57000000001c6df000000001896d000000001ac140000000016d8c000000001956700000000159940000000017b430000000014290000000001642e000000001302c0000000014ff60000000011a4400000000138f10000000010b6e00000000125a1000000000f6790000000011420000000000e79b000000001008a000000000d711000000000ef59000000000c90a000000000e056000000000b923000000000cf97000000000aea9000000000c1250000000009ed7000000000b48e00000000094cf000000000a64800000000088cb00000000099860000000007f090000000008f670000000007387000000000835c0000000006bba00000000078e5000000000617000000000070570000000005a7700000000065e000000000051f60000000005d970000000004b6b000000000567500000000043730000000004e220000000003f00000000000472f00000000037ae000000000410100000000033100000000003aa70000000002d8c00000000034fd000000000294b000000000308b00000000024880000000002afd0000000002178000000000265b0000000001d0800000000022ea0000000001a4f0000000001ebd00000000016c60000000001b4100000000014840000000001880000000000119100000000015140000000000fe800000000012ab0000000000d5800000000010a10000000000bb70000000000e3000000000009ee0000000000c4500000000008ba0000000000a9e00000000007310000000000901000000000065700000000007aa000000000050c00000000006910000000000458000000000056a0000000000377000000000046400000000002f200000000003cf000000000024400000000002fd00000000001da0000000000269000000000016f00000000001f3000000000012b000000000017700000000000d2000000000012400000000000a600000000000e3000000000007200000000000a5000000000005700000000000760000000000039000000000004f0000000000028000000000003900000000000170000000000022000000000001100000000000160000000000008000000000000b0000000000005000000000000700000000000020000000000003000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma computed : (solve 17 base forms 1 == some initialPack) = true := by decide +kernel

lemma main_count : Good (F base forms) initialPack :=
  solve_ok 17 _ _ 1 _ (beq_iff_eq.mp computed)

-- The parity-dependent quartic and the periodic error terms.

def multiplier : ℤ := 669278610

def p (n : ℕ) : ℤ :=
  let x := (n : ℤ) - 81
  if n % 2 = 0 then
    2*x^4 + 443*x^3 + 36700*x^2 + 1350000*x + 18600000
  else
    2*x^4 + 478*x^3 + 42400*x^2 + 1660000*x + 24100000

set_option maxHeartbeats 5000000 in
lemma main_law : Vanish allSteps p := by
  apply Vanish.extend (A:=[2,4,6,8,10]) _ (by decide) (by decide)
  intro n _
  have even (m r : ℕ) (he : r % 2 = 0) : (m+r)%2 = m%2 := by omega
  simp only [iter,diff,p,even _ 2 (by decide),Nat.cast_add]
  split <;> push_cast <;> ring

abbrev Row := ℤ × ℤ × ℤ
abbrev Group := ℕ × List Row

def row (g : Group) (n : ℕ) : Row := g.2.getD (n % g.1) (0,0,0)

def evalRow (c : Row) (x : ℤ) : ℤ := c.1 + c.2.1 * x + c.2.2 * x^2

def term (g : Group) (n : ℕ) : ℤ :=
  if g.1 ≤ 11 then evalRow (row g n) (n - 81 : ℤ) else (row g n).1

lemma next_row (g : Group) (n r : ℕ) : row g (n+r*g.1) = row g n := by simp [row]

lemma term_law (g : Group) (hg : 0 < g.1 ∧ g.1 ≤ 34) : Vanish allSteps (term g) := by
  by_cases small : g.1 ≤ 11
  · have h : [g.1,2*g.1,3*g.1] ⊆ allSteps := by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rw [allSteps_mem]; omega
    apply Vanish.extend (A:=[g.1,2*g.1,3*g.1]) _ (by simp; omega) h
    intro n _
    have he (m : ℕ) : row g (m+g.1) = row g m := by simpa using next_row g m 1
    simp only [iter,diff,term,if_pos small,he,next_row,evalRow]
    push_cast
    ring
  · apply Vanish.extend (A:=[g.1]) _ (by simp) (by simpa using allSteps_mem.mpr hg)
    intro n _
    simp [iter,diff,term,small,row]

def total : List Group → Seq
  | [] => fun _ => 0
  | g::t => fun n => term g n + total t n

lemma total_law (t : List Group) (ht : ∀ g ∈ t, 0 < g.1 ∧ g.1 ≤ 34) :
    Vanish allSteps (total t) := by
  induction t with
  | nil => exact vanish_zero _ (by simp [total])
  | cons g t ih =>
    rw [total]
    exact (term_law g (ht g (by simp))).add (ih (fun a h => ht a (by simp [h])))


def cap (f : Row → ℤ) : List Row → ℤ
  | [] => 0
  | c::t => max |f c| (cap f t)

lemma cap_bound {f : Row → ℤ} (hf : f (0,0,0) = 0) (t : List Row) (i : ℕ) :
    |f (t.getD i (0,0,0))| ≤ cap f t := by
  induction t generalizing i with
  | nil => simp [cap,hf]
  | cons c t ih =>
    cases i with
    | zero => simp [cap]
    | succ i => exact le_trans (ih i) (le_max_right _ _)

def c₀ (r : Row) := r.1
def c₁ (r : Row) := r.2.1
def c₂ (r : Row) := r.2.2

lemma term_bound (g : Group) (n : ℕ) (hn : 81 ≤ n) :
    |term g n| ≤ cap c₀ g.2 + cap c₁ g.2 * (n - 81 : ℤ) + cap c₂ g.2 * (n - 81 : ℤ)^2 := by
  have ha : |(row g n).1| ≤ cap c₀ g.2 := cap_bound (f:=c₀) rfl _ _
  have hb : |(row g n).2.1| ≤ cap c₁ g.2 := cap_bound (f:=c₁) rfl _ _
  have hc : |(row g n).2.2| ≤ cap c₂ g.2 := cap_bound (f:=c₂) rfl _ _
  let x : ℤ := n - 81
  have hx : 0 ≤ x := by unfold x; omega
  have h2 := sq_nonneg x
  unfold term
  split
  · unfold evalRow
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add ha
      rw [abs_mul,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right hb hx
    · rw [abs_mul,abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_right hc h2
  · exact le_trans ha ((le_add_of_nonneg_right (mul_nonneg ((abs_nonneg _).trans hb) hx)).trans
      (le_add_of_nonneg_right (mul_nonneg ((abs_nonneg _).trans hc) h2)))

def budget (f : Row → ℤ) : List Group → ℤ
  | [] => 0
  | g::t => cap f g.2 + budget f t

lemma total_bound (t : List Group) (n : ℕ) (hn : 81 ≤ n) :
    |total t n| ≤ budget c₀ t + budget c₁ t * (n - 81 : ℤ) + budget c₂ t * (n - 81 : ℤ)^2 := by
  induction t with
  | nil => simp [budget,total]
  | cons g t ih =>
    rw [total,budget,budget,budget]
    apply (abs_add_le _ _).trans
    exact le_trans (add_le_add (term_bound g n hn) ih) (le_of_eq (by ring))

-- Each entry gives a period followed by triples (constant, linear, quadratic)
-- indexed by the residue of n. The expansion variable is x = n - 81.
def table : List Group := [
  (2,[(-31469114112051,-1840286710548,-16322961655),
    (25573014735864,-1228566061008,8774986220)]),
  (3,[(126795278850240,7281751276800,95186291200),
    (-57454445368320,-3533791060800,-47593145600),
    (-69340833481920,-3747960216000,-47593145600)]),
  (4,[(173807878373415,8703968323050,105411381075),
    (-13372186627800,-240940299600,0),
    (-173807878373415,-8703968323050,-105411381075),
    (13372186627800,240940299600,0)]),
  (5,[(-123258632200704,-3546641210112,0),
    (31007410289856,886660302528,0),
    (30236401331136,886660302528,0),
    (31392914769216,886660302528,0),
    (30621905810496,886660302528,0)]),
  (6,[(-70697238131520,-1927522396800,0),
    (-36580091708160,-963761198400,0),
    (34117146423360,963761198400,0),
    (70697238131520,1927522396800,0),
    (36580091708160,963761198400,0),
    (-34117146423360,-963761198400,0)]),
  (7,[(10739053353600,-1652162054400,0),
    (413040513600,275360342400,0),
    (-1239121540800,275360342400,0),
    (-2891283595200,275360342400,0),
    (-688400856000,275360342400,0),
    (-2340562910400,275360342400,0),
    (-3992724964800,275360342400,0)]),
  (8,[(-21202746364800,-1686582097200,0),
    (481880599200,0,0),
    (3855044793600,0,0),
    (481880599200,0,0),
    (21202746364800,1686582097200,0),
    (-481880599200,0,0),
    (-3855044793600,0,0),
    (-481880599200,0,0)]),
  (9,[(71532497836800,0,0),
    (0,0,0),
    (0,0,0),
    (-35766248918400,0,0),
    (0,0,0),
    (0,0,0),
    (-35766248918400,0,0),
    (0,0,0),
    (0,0,0)]),
  (10,[(21074244871680,-771008958720,0),
    (6617826895680,-192752239680,0),
    (-5075808978240,192752239680,0),
    (5461313457600,-192752239680,0),
    (-3919295540160,192752239680,0),
    (-21074244871680,771008958720,0),
    (-6617826895680,192752239680,0),
    (5075808978240,-192752239680,0),
    (-5461313457600,192752239680,0),
    (3919295540160,-192752239680,0)]),
  (11,[(91119240576000,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0)]),
  (12,[(46260537523200,0,0),
    (0,0,0),
    (23130268761600,0,0),
    (0,0,0),
    (-23130268761600,0,0),
    (0,0,0),
    (-46260537523200,0,0),
    (0,0,0),
    (-23130268761600,0,0),
    (0,0,0),
    (23130268761600,0,0),
    (0,0,0)]),
  (13,[(71170057728000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0)]),
  (14,[(53695266768000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (-53695266768000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0)]),
  (15,[(26728310568960,0,0),
    (3341038821120,0,0),
    (3341038821120,0,0),
    (-6682077642240,0,0),
    (3341038821120,0,0),
    (-13364155284480,0,0),
    (-6682077642240,0,0),
    (3341038821120,0,0),
    (3341038821120,0,0),
    (-6682077642240,0,0),
    (-13364155284480,0,0),
    (3341038821120,0,0),
    (-6682077642240,0,0),
    (3341038821120,0,0),
    (3341038821120,0,0)]),
  (16,[(54934388308800,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-54934388308800,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0)]),
  (17,[(32654497075200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0)]),
  (18,[(24415283692800,0,0),
    (0,0,0),
    (0,0,0),
    (12207641846400,0,0),
    (0,0,0),
    (0,0,0),
    (-12207641846400,0,0),
    (0,0,0),
    (0,0,0),
    (-24415283692800,0,0),
    (0,0,0),
    (0,0,0),
    (-12207641846400,0,0),
    (0,0,0),
    (0,0,0),
    (12207641846400,0,0),
    (0,0,0),
    (0,0,0)]),
  (19,[(29217181593600,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0)]),
  (20,[(29298340431360,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (-29298340431360,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0)]),
  (22,[(24532103232000,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (-24532103232000,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0)]),
  (23,[(7374868300800,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0)]),
  (24,[(7710089587200,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-7710089587200,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0)]),
  (25,[(6168071669760,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0)]),
  (26,[(10675508659200,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (-10675508659200,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0)]),
  (28,[(3304324108800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (-3304324108800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0)]),
  (30,[(2056023889920,0,0),
    (-257002986240,0,0),
    (257002986240,0,0),
    (514005972480,0,0),
    (257002986240,0,0),
    (1028011944960,0,0),
    (-514005972480,0,0),
    (-257002986240,0,0),
    (257002986240,0,0),
    (514005972480,0,0),
    (-1028011944960,0,0),
    (-257002986240,0,0),
    (-514005972480,0,0),
    (-257002986240,0,0),
    (257002986240,0,0),
    (-2056023889920,0,0),
    (257002986240,0,0),
    (-257002986240,0,0),
    (-514005972480,0,0),
    (-257002986240,0,0),
    (-1028011944960,0,0),
    (514005972480,0,0),
    (257002986240,0,0),
    (-257002986240,0,0),
    (-514005972480,0,0),
    (1028011944960,0,0),
    (257002986240,0,0),
    (514005972480,0,0),
    (257002986240,0,0),
    (-257002986240,0,0)])]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 15000000 in
lemma budget_ok : budget c₀ table ≤ multiplier * 1800000 ∧
    budget c₁ table ≤ multiplier * 50000 ∧ budget c₂ table ≤ multiplier * 400 := by
  decide +kernel

lemma spectral_bound (n : ℕ) (hn : 81 ≤ n) :
    |total table n| ≤ multiplier * (400*(n - 81 : ℤ)^2 + 50000*(n - 81 : ℤ) + 1800000) := by
  obtain ⟨a,b,c⟩ := budget_ok
  refine (total_bound table n hn).trans ?_
  have hb := mul_le_mul_of_nonneg_right b (show 0 ≤ (n - 81 : ℤ) by omega)
  have hc := mul_le_mul_of_nonneg_right c (sq_nonneg (n - 81 : ℤ))
  exact (add_le_add (add_le_add a hb) hc).trans (le_of_eq (by ring))

def expected (n : ℕ) : ℤ := multiplier * p n + total table n

set_option maxRecDepth 5000 in
lemma expected_law : Vanish allSteps expected := by
  have h : table.all (fun g => decide (0 < g.1 ∧ g.1 ≤ 34)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_iff] at h
  exact (main_law.scale multiplier).add (total_law table h)

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma samples : (List.range 595).all (fun i =>
    multiplier * 5760 * (digit initialPack (i+1) : ℤ) == expected (i+1)) = true := by
  decide +kernel

lemma exact_sequence {f : ℕ → ℕ} (h : Vanish allSteps (fun n => f n))
    (hd : ∀ n, n < width → f n = digit initialPack n) (n : ℕ) (hn : 0 < n) :
    multiplier * 5760 * (f n : ℤ) = expected n := by
  have hv := (h.scale (multiplier * 5760)).add (expected_law.scale (-1))
  simp only [neg_one_mul,← sub_eq_add_neg] at hv
  apply sub_eq_zero.mp
  apply unique hv steps_ok _ n hn
  intro i hi le
  rw [steps_sum] at le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hd _ (show j+1 < 596 by omega),sub_eq_zero]
  exact beq_iff_eq.mp (List.all_eq_true.mp samples j (List.mem_range.mpr (by omega)))

lemma estimate {f : ℕ → ℕ} (h : Vanish allSteps (fun n => f n))
    (hd : ∀ n, n < width → f n = digit initialPack n) (n : ℕ) (hn : 81 ≤ n) :
    |5760 * (f n : ℤ) - p n| ≤ 400*(n - 81 : ℤ)^2 + 50000*(n - 81 : ℤ) + 1800000 := by
  have hm : 0 < multiplier := by decide
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm]
  rw [mul_sub,← mul_assoc,exact_sequence h hd n (by omega),expected,add_sub_cancel_left]
  exact spectral_bound n hn

def initial : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 7, 5, 11, 8, 22, 17, 34, 23, 57, 40, 79,
      57, 118, 87, 165, 114, 227, 166, 292, 210, 375, 299, 499, 367, 617, 474, 765, 580,
      975, 754, 1124, 887, 1386, 1112, 1681, 1292, 1962, 1623, 2305, 1841, 2718, 2234,
      3141, 2542, 3632, 2999]

lemma digits (n : ℕ) (h : n < width) : F base forms n = digit initialPack n :=
  (digit_eq main_count.1 h (fun _ hi => size_bound base forms hi)).symm

set_option maxRecDepth 5000 in
lemma early : (List.range 81).all (fun n =>
    digit initialPack n == initial.getD n 0) = true := by decide +kernel

end FiveParts

open FiveParts in
theorem OMA.solution : OMA.R_oeis_a275972_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a275972_R1_H3_R1.H1
  intro _ _ n
  change if n < 81 then (target n).card = initial.getD n 0
    else |5760 * ((target n).card : ℤ) - p n| ≤
      400*(n - 81 : ℤ)^2 + 50000*(n - 81 : ℤ) + 1800000
  rw [← target_card]
  split
  next h =>
    rw [digits n (show n < 596 by omega)]
    exact beq_iff_eq.mp (List.all_eq_true.mp early n (List.mem_range.mpr h))
  next h => exact estimate main_count.2 digits n (by omega)

