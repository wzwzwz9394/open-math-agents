import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1

-- Step oeis-a121571.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a121571.R1.H3.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card   (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102

-- The statement of OEIS A121571 is by @Dugongue. The conjecture is due
-- to T. D. Noe. The reduction to this group of residues is by @Oceanswave.
-- See also the fixed-cardinality recurrence credited to Patrick Sufka in
-- https://github.com/lefttosolve2/open-math-agents/blob/40293daeed24dfaae080426aced6474756560bf7/proofs/oeis-a121571.R1.H3.R1.H4.lean#L1-L28

/-!
An exact subtotal for 8 residues using 4 cardinalities.

For each of these residues, only one cardinality can contribute
below a certified threshold. Index sums by the excess over the cheapest
possible choice, discarding any whose cheapest possible completion
would exceed the threshold. Count the marked positions by bit columns.

To prove coverage above the threshold, fill a block of length 60668699
using one fewer prime from a short prefix. Adding one larger prime gives
a family of intervals meeting or abutting one another, since consecutive
prime weights differ by at most the length of that block.
-/


-- Credit: @Oceanswave for the rows and the reduction to the possible pairs
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40293daeed24dfaae080426aced6474756560bf7/proofs/oeis-a121571.R1.H3.R1.H3.R1.H3.lean#L5-L162
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40293daeed24dfaae080426aced6474756560bf7/proofs/oeis-a121571.R1.H3.R1.H3.R1.H3.lean#L216-L252
-- Use a shift to make the low mask cheap to compute.

namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& ((1 <<< (bound+1))-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        show (1 : ℕ) <<< (bound+1) = 2^(bound+1) by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega

end PrimeFourthRows

namespace PrimeFourthUniversal
open Finset PrimeFourthRows
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

end PrimeFourthUniversal

/-!
Count bits by gathering one column at a time in base 2^32.
A column with fewer than 2^32 - 1 places sums exactly by reduction
modulo 2^32 - 1. All 32 columns are disjoint.
-/
namespace Columns121571
open Finset

def stripe (n : ℕ) : ℕ := ((1 <<< (32*n))-1)/((1 <<< 32)-1)

theorem stripe_eq (n : ℕ) : stripe n = ∑ i ∈ range n, (2^32)^i := by
  unfold stripe
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [← geom_sum_mul_of_one_le (by decide : 1 ≤ (2:ℕ)^32),
      Nat.mul_div_cancel _ (by decide)]

lemma stripe_step (n : ℕ) : stripe (n+1) = 2^32 * stripe n + 1 := by
  rw [stripe_eq,stripe_eq,sum_range_succ',Finset.mul_sum]
  simp only [pow_succ',pow_zero]

lemma pluck (n x : ℕ) :
    x &&& stripe (n+1) = 2^32 * ((x >>> 32) &&& stripe n) +
      (if x.testBit 0 then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, stripe_step,
    Nat.testBit_two_pow_mul_add _ (by decide : (1:ℕ)<2^32),
    Nat.testBit_two_pow_mul_add _ (by split <;> decide :
      (if x.testBit 0 then 1 else 0 : ℕ) < 2^32)]
  by_cases hi : i < 32
  · rw [if_pos hi, if_pos hi]
    by_cases hx : x.testBit 0 = true
    · rw [if_pos hx]
      cases i <;> simp [hx, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [if_neg hx]
      cases i with
      | zero => simp [hx]
      | succ j =>
        have h : (1 : ℕ).testBit (j+1) = false := by
          apply Bool.eq_false_iff.mpr
          simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
        simp [h]
  · rw [if_neg hi, if_neg hi, Nat.testBit_and, Nat.testBit_shiftRight,
      show 32+(i-32)=i by omega]

lemma tally (n x : ℕ) (hn : n < 2^32-1) :
    (x &&& stripe n) % (2^32-1) =
      ∑ i ∈ range n, if x.testBit (32*i) then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [stripe_eq]
  | succ n ih =>
    have ih' := ih (x >>> 32) (by omega)
    have le : ((x >>> 32) &&& stripe n) % (2^32-1) ≤ n := by
      rw [ih']
      calc
        _ ≤ ∑ _i ∈ range n, (1:ℕ) := sum_le_sum fun i _ => by split <;> omega
        _ = n := by simp
    have bits (i : ℕ) : x.testBit (32*(i+1)) = (x >>> 32).testBit (32*i) := by
      rw [Nat.testBit_shiftRight, show 32*(i+1) = 32+32*i by omega]
    rw [pluck, sum_range_succ', mul_zero]
    simp_rw [bits]
    rw [← ih']
    split <;> omega

def pop (n x : ℕ) : ℕ :=
  ∑ r ∈ range 32, ((x >>> r) &&& stripe n) % (2^32-1)

theorem pop_eq (n x : ℕ) (hn : n < 2^32-1) :
    pop n x = ((range (32*n)).filter fun i => x.testBit i = true).card := by
  unfold pop
  simp_rw [fun z => tally n z hn, Nat.testBit_shiftRight]
  rw [← sum_product', card_filter]
  refine sum_bij (fun a _ => a.1+32*a.2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_product,mem_range] at ha
    exact mem_range.mpr (by omega)
  · intro a ha b hb e
    simp only [mem_product,mem_range] at ha hb
    exact Prod.ext (by omega) (by omega)
  · intro i hi
    rw [mem_range] at hi
    exact ⟨(i%32,i/32), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_range.mpr (by dsimp; omega)⟩, by dsimp; omega⟩
  · intro a _
    rfl

end Columns121571

/-!
Number the primes starting at seven, with a sentinel at the right.
Index i carries weight floor(p(i)^4/240). The cumulative weight before
it is C i. Finite data are checked by the kernel.
-/

namespace PrimeWindows
open Finset PrimeFourthRows

def px (i : ℕ) := ([
  7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317,
  331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487,
  491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 764] : List ℕ)[i]?.getD 0

def w (i : ℕ) := (px i)^4 / 240
def C (i : ℕ) := ([
  0, 10, 71, 190, 538, 1081, 2247, 5194, 9042,
  16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104,
  512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634,
  4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981,
  22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892,
  77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073,
  216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420,
  505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007,
  1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182,
  2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161,
  3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009,
  6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683,
  11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089,
  17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410,
  25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891] : List ℕ)[i]?.getD 0

def first (n : ℕ) : Finset ℕ := (range n).image px
def Reach (n k q : ℕ) : Prop :=
  ∃ T ⊆ first n, T.card = k ∧ ∑ p ∈ T, p^4/240 = q

set_option maxRecDepth 8000 in
theorem data_check : ∀ i : Fin 132,
    px i.val < px (i.val+1) ∧ C (i.val+1) = C i.val + w i.val := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem first_all : first 132 = primes.toFinset := by
  have h : first 132 = (Icc 7 763).filter Nat.Prime := by decide +kernel
  simpa [primes] using h

theorem cstep {i : ℕ} (hi : i < 132) : C (i+1) = C i + w i :=
  (data_check ⟨i,hi⟩).2

theorem increasing {i j : ℕ} (a : i < j) (b : j ≤ 132) : px i < px j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h : px j < px (j+1) := (data_check ⟨j,b⟩).1
    by_cases e : i = j
    · rwa [e]
    · exact (ih (by omega) (by omega)).trans h

theorem wle {i j : ℕ} (a : i ≤ j) (b : j ≤ 132) : w i ≤ w j := by
  rcases a.eq_or_lt with h|h
  · rw [h]
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (increasing h b).le 4)

theorem cle {i j : ℕ} (a : i ≤ j) (b : j ≤ 132) : C i ≤ C j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    rcases a.eq_or_lt with h|h
    · rw [h]
    rw [cstep b]
    exact le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

theorem first_mono {i j : ℕ} (h : i ≤ j) : first i ⊆ first j :=
  image_mono px (range_mono h)

theorem fresh {n : ℕ} (hn : n ≤ 132) : px n ∉ first n := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact (increasing (mem_range.mp hi) hn).ne e

theorem first_step (n : ℕ) : first (n+1) = insert (px n) (first n) := by
  simp only [first,range_add_one,image_insert]

theorem size_bound {n k q : ℕ} (h : Reach n k q) : k ≤ n := by
  obtain ⟨T,sub,num,_⟩ := h
  have a : (first n).card ≤ (range n).card := card_image_le
  have b := card_le_card sub
  rw [card_range] at a
  omega

theorem up {n m k q : ℕ} (h : Reach n k q) (b : n ≤ m) : Reach m k q := by
  obtain ⟨T,sub,num,total⟩ := h
  exact ⟨T,sub.trans (first_mono b),num,total⟩

theorem add_at {n i k q : ℕ} (h : Reach n k q) (hi : n ≤ i) (lim : i < 132) :
    Reach (i+1) (k+1) (q+w i) := by
  obtain ⟨T,sub,num,total⟩ := h
  have p : T ⊆ first i := sub.trans (first_mono hi)
  have nd : px i ∉ T := fun m => fresh lim.le (p m)
  refine ⟨insert (px i) T,?_,?_,?_⟩
  · rw [first_step]
    exact insert_subset_insert _ p
  · rw [card_insert_of_notMem nd,num]
  · rw [sum_insert nd,total,add_comm]
    rfl

theorem step_iff {n k q : ℕ} (lim : n < 132) :
    Reach (n+1) (k+1) q ↔ Reach n (k+1) q ∨ (w n ≤ q ∧ Reach n k (q-w n)) := by
  constructor
  · rintro ⟨T,sub,num,total⟩
    rw [first_step] at sub
    by_cases used : px n ∈ T
    · right
      have smaller : T.erase (px n) ⊆ first n := fun j hj =>
        (mem_insert.mp (sub (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
      have eq := sum_erase_add T (fun p : ℕ => p^4/240) used
      change (∑ p ∈ T.erase (px n), p^4/240) + w n = ∑ p ∈ T,p^4/240 at eq
      rw [total] at eq
      exact ⟨by omega,T.erase (px n),smaller,by rw [card_erase_of_mem used,num];omega,by omega⟩
    · exact Or.inl ⟨T,fun j hj => (mem_insert.mp (sub hj)).resolve_left
        (fun e => used (e ▸ hj)),num,total⟩
  · rintro (h|⟨a,h⟩)
    · exact up h (by omega)
    · simpa only [Nat.sub_add_cancel a] using add_at h le_rfl lim

theorem zero_row {n q : ℕ} : Reach n 0 q ↔ q = 0 := by
  simp [Reach,eq_comm]

theorem min_total {n k q : ℕ} (h : Reach n k q) (b : n ≤ 132) : C k ≤ q := by
  induction n generalizing k q with
  | zero =>
    have a := size_bound h
    have hk : k=0 := by omega
    rw [hk,show C 0 = 0 by rfl]
    omega
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have kn : k ≤ n := Nat.succ_le_succ_iff.mp (size_bound h)
      rcases (step_iff b).mp h with skip|⟨hle,left⟩
      · exact ih skip (by omega)
      · have low := ih left (by omega)
        rw [cstep (show k < 132 by omega)]
        have := wle kn (by omega)
        omega

end PrimeWindows

namespace PrimeWindows
open Finset

/-!
For a target of t primes with total weight at most b, suppose k primes
have been selected from the first n. Finishing needs at least the next
t-k weights. Store the current total relative to C k, the cheapest way
to choose k primes. All shifts are nonnegative.
-/

def room (t b n k : ℕ) : ℕ := b+C n+1 - (C k + C (n+(t-k)))
def mask (m : ℕ) : ℕ := (1 <<< m)-1
-- As in the packed proof of residue group H4, skip masks that
-- would do nothing. Test the high part before materializing a mask.
def trim (len x : ℕ) : ℕ := if x >>> len = 0 then x else x &&& mask len

def appendRow (len move y z : ℕ) : ℕ :=
  if len ≤ move then y else y ||| (trim (len-move) z <<< move)

def db (t b : ℕ) : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 =>
    if n < k then 0 else
    let len := room t b (n+1) (k+1)
    if len=0 then 0 else
    appendRow len (w n-w k) (db t b n (k+1)) (db t b n k)

lemma mask_test (m i : ℕ) : (mask m).testBit i = true ↔ i < m := by
  simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

lemma trim_test {x i len : ℕ} (h : i < len) :
    (trim len x).testBit i = true ↔ x.testBit i = true := by
  unfold trim
  split
  · rfl
  · rw [Nat.testBit_and,Bool.and_eq_true,mask_test,and_iff_left h]

lemma append_test {x y m d i : ℕ} (hi : i < m) :
    (appendRow m d x y).testBit i = true ↔
      x.testBit i = true ∨ (d ≤ i ∧ y.testBit (i-d) = true) := by
  unfold appendRow
  split
  · simp [show ¬ (d ≤ i) by omega]
  · rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,trim_test (show i-d < m-d by omega)]

-- The invariant only asserts correctness for totals whose least possible
-- completion is within the bound. No rejected bit is used positively.
set_option maxHeartbeats 900000 in
theorem db_spec (t b n k i : ℕ)
    (N : n ≤ 132) (K : k ≤ t) (L : n+(t-k) ≤ 132)
    (hi : i < room t b n k) :
    (db t b n k).testBit i = true ↔ Reach n k (C k+i) := by
  induction n generalizing k i with
  | zero =>
    by_cases h : k=0
    · subst k
      rw [zero_row,db,show C 0 = 0 by rfl]
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · have no : ¬ Reach 0 k (C k+i) := fun y => h (Nat.eq_zero_of_le_zero (size_bound y))
      simp [db,h,no]
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_row,db,show C 0 = 0 by rfl]
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    | succ k =>
      by_cases lt : n < k
      · have no : ¬ Reach (n+1) (k+1) (C (k+1)+i) := fun y =>
          (by have := size_bound y; omega)
        simp [db,lt,no]
      have kn : k ≤ n := by omega
      have m : n + (t - (k+1)) < 132 := by omega
      have skip : i < room t b n (k+1) := by
        have p := wle (show n ≤ n+(t-(k+1)) by omega) m.le
        unfold room at hi ⊢
        rw [cstep N, show n+1+(t-(k+1))=n+(t-(k+1))+1 by omega,cstep m] at hi
        omega
      have wk := wle kn (by omega)
      have ck := cstep (show k < 132 by omega)
      have use : (w n-w k ≤ i ∧ (db t b n k).testBit (i-(w n-w k)) = true) ↔
          (w n ≤ C (k+1)+i ∧ Reach n k (C (k+1)+i-w n)) := by
        by_cases h : w n-w k ≤ i
        · have hit : i-(w n-w k) < room t b n k := by
            unfold room at hi ⊢
            rw [cstep N,show n+1+(t-(k+1))=n+(t-k) by omega] at hi
            omega
          rw [ih k _ (by omega) (by omega) (by omega) hit,
              show C (k+1)+i-w n = C k+(i-(w n-w k)) by omega]
          simp [h,show w n ≤ C (k+1)+i by omega]
        · have hn : ¬ Reach n k (C (k+1)+i-w n) ∨ ¬ w n ≤ C (k+1)+i := by
            by_cases ha : w n ≤ C (k+1)+i
            · left
              intro reachable
              have := min_total reachable (by omega)
              omega
            · exact Or.inr ha
          tauto
      rw [db,if_neg lt]
      dsimp only
      rw [if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)),append_test hi,
        ih (k+1) i (by omega) K (by omega) skip,use,step_iff N]

lemma exact_row {t b q : ℕ} (_le : t ≤ 132) (a : C t ≤ q) (bnd : q ≤ b) :
    (db t b 132 t).testBit (q-C t) = true ↔ Reach 132 t q := by
  have hi : q-C t < room t b 132 t := by
    simp only [room, Nat.sub_self,add_zero]
    omega
  simpa only [Nat.add_sub_of_le a] using
    db_spec t b 132 t (q-C t) le_rfl le_rfl (by omega) hi

end PrimeWindows

/-!
A dense block at the bottom of one row gives all larger sums in the
next row. Reserve one prime outside the prefix. The gaps between the
weights of successive reserved primes are smaller than the block.
-/

namespace PrimeWindows
open Finset

def Solid (n k a m : ℕ) : Prop :=
  ∀ q, a ≤ q → q < a+m → Reach n k q

def filled (n k a m : ℕ) : ℕ :=
  (db k (a+m-1) n k >>> (a-C k)) &&& mask m

theorem certify {n k a m : ℕ} (bound : n ≤ 132) (lo : C k ≤ a)
    (all : filled n k a m = mask m) : Solid n k a m := by
  intro q low hi
  have d : q-a < m := by omega
  have test : (filled n k a m).testBit (q-a) = true := by
    rw [all,mask_test]
    exact d
  unfold filled at test
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,
    show a-C k+(q-a)=q-C k by omega] at test
  have len : q-C k < room k (a+m-1) n k := by
    simp only [room,Nat.sub_self,add_zero]
    omega
  have reach := (db_spec k (a+m-1) n k (q-C k) bound le_rfl (by omega) len).mp test.1
  rwa [Nat.add_sub_of_le (show C k ≤ q by omega)] at reach

set_option maxRecDepth 8000 in
theorem next_gap : ∀ i : Fin 131, w (i.val+1) ≤ w i.val + 60668699 := by decide +kernel

theorem spanning {n i k a q : ℕ} (dense : Solid n k a 60668699)
    (small : n ≤ i) (cap : i ≤ 131)
    (low : a + w n ≤ q) (high : q < a + w i + 60668699) :
    Reach 132 (k+1) q := by
  have once (j : ℕ) (hj : n ≤ j) (hn : j ≤ 131)
      (l : a + w j ≤ q) (u : q < a + w j + 60668699) : Reach 132 (k+1) q := by
    have prev := dense (q-w j) (by omega) (by omega)
    have e := up (add_at prev hj (by omega)) (show j+1 ≤ 132 by omega)
    rwa [Nat.sub_add_cancel (show w j ≤ q by omega)] at e
  induction i with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact once 0 le_rfl cap low high
  | succ i ih =>
    by_cases reach : a + w (i+1) ≤ q
    · exact once (i+1) small cap reach high
    · have lt : n ≤ i := by
        by_contra! b
        have e : n = i+1 := by omega
        exact reach (e ▸ low)
      have g : w (i+1) ≤ w i + 60668699 := next_gap ⟨i,cap⟩
      exact ih lt (by omega) (by omega)

theorem tail {n k a b : ℕ} (dense : Solid n k a 60668699)
    (lim : n ≤ 131) (start : a + w n ≤ b) :
    ∀ q, b ≤ q → q ≤ 1417710523 → Reach 132 (k+1) q := by
  intro q hl hu
  have endp : w 131 = 1397421386 := by decide +kernel
  exact spanning dense lim le_rfl (by omega) (by omega)

end PrimeWindows

namespace PrimeWindows
open Finset PrimeFourthRows PrimeFourthUniversal Columns121571 OMA.S_oeis_a121571

def Preferred (r t h bound : ℕ) : Prop :=
  (t,h) ∈ options r ∧
    ∀ x ∈ options r, x = (t,h) ∨ bound ≤ C x.1

instance (r t h bound : ℕ) : Decidable (Preferred r t h bound) := by
  unfold Preferred
  infer_instance

open scoped Classical

noncomputable def classCount (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))).card

theorem options_iff {r q : ℕ} (h : r < 240) (b : 240*q+r ≤ 340250525752) :
    Rep (240*q+r) ↔ ∃ k d, (k,d) ∈ options r ∧ d ≤ q ∧ Reach 132 k (q-d) := by
  rw [option_rows h b]
  have eq (k d : ℕ) :
      (rows (340250525752/240) primes k).testBit (q-d) = true ↔
      Reach 132 k (q-d) := by
    unfold Reach
    rw [first_all]
    exact row_spec (340250525752/240) primes (Finset.sort_nodup _ _) k (q-d) (by omega)
  simp_rw [eq]

theorem choice_low {r t h bound q : ℕ} (small : r < 240)
    (pref : Preferred r t h bound)
    (b : 240*q+r ≤ 340250525752) (lt : q < bound) :
    Rep (240*q+r) ↔ h ≤ q ∧ Reach 132 t (q-h) := by
  rw [options_iff small b]
  constructor
  · rintro ⟨k,d,mem,lo,hit⟩
    rcases pref.2 (k,d) mem with same|high
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact ⟨lo,hit⟩
    · change bound ≤ C k at high
      have := min_total hit le_rfl
      omega
  · exact fun H => ⟨t,h,pref.1,H⟩

def totalHits (t m : ℕ) := pop m (db t (C t+32*m-1) 132 t)

theorem initial_count {r t h m : ℕ} (small : r < 240) (lim : t ≤ 132)
    (ok : m < 2^32-1) (pref : Preferred r t h (C t+32*m+h))
    (b : C t+32*m+h ≤ 1417710523) :
    totalHits t m =
      ((range (C t+32*m+h)).filter (fun q => Rep (240*q+r))).card := by
  unfold totalHits
  rw [pop_eq _ _ ok]
  refine card_bij (fun i _ => C t+i+h) ?_ ?_ ?_
  · intro i hi
    obtain ⟨lo,bit⟩ := mem_filter.mp hi
    rw [mem_range] at lo
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [choice_low small pref (by omega) (by omega),Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    have eq := exact_row (t:=t) (q:=C t+i) (b:=C t+32*m-1) lim
      (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at eq
    exact eq.mp bit
  · intro i _ j _ e
    omega
  · intro q hq
    obtain ⟨lo,rep⟩ := mem_filter.mp hq
    rw [mem_range] at lo
    obtain ⟨low,hit⟩ := (choice_low small pref (by omega) lo).mp rep
    have he := min_total hit le_rfl
    refine ⟨q-h-C t,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    exact (exact_row lim he (by omega)).mpr hit

def Cert (t m hits : ℕ) : Prop :=
  totalHits t m = hits ∧
    ∀ q, C t+32*m ≤ q → q ≤ 1417710523 → Reach 132 t q

theorem class_eq {t m hits : ℕ} (r h ans : ℕ) (cert : Cert t m hits)
    (pos : 0 < r) (small : r < 240) (lim : t ≤ 132) (ok : m < 2^32-1)
    (pref : Preferred r t h (C t+32*m+h))
    (b : C t+32*m+h ≤ 1417710523) (sum : C t+32*m+h = hits+ans) :
    classCount r = ans := by
  have sub :
      ((range (340250525752/240+1)).filter (fun q =>
        240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))) =
      ((range (C t+32*m+h)).filter (fun q => ¬ Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨u,top,_,miss⟩
      refine ⟨?_,miss⟩
      by_contra! past
      exact miss ((options_iff small top).mpr
        ⟨t,h,pref.1,by omega,cert.2 (q-h) (by omega) (by omega)⟩)
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  unfold classCount
  rw [sub]
  have add := card_filter_add_card_filter_not (s := range (C t+32*m+h))
    (fun q => Rep (240*q+r))
  rw [← initial_count small lim ok pref b,cert.1,card_range] at add
  omega

end PrimeWindows

/-!
Check large rows in smaller computations. The list at a checkpoint
is just a proposed table of natural numbers, supplied as literals by
the eval% elaborator. In each case the kernel checks equality with
the recurrence from the previous verified table. No assumption about
the interpreter or the table generator is used in any proof.

Credit for the idea of interpolating and then kernel-checking fixed-size
rows to the proof for the fourth residue group, in particular
https://github.com/lefttosolve2/open-math-agents/blob/40293daeed24dfaae080426aced6474756560bf7/proofs/oeis-a121571.R1.H3.R1.H4.lean#L382-L410
-/
namespace PrimeWindows

def propose (t b n : ℕ) : List ℕ :=
  let r := (List.range n).foldl (fun (p : Array ℕ) i =>
    ((List.range (t+1)).map fun k =>
      if k=0 then 1 else if i+1 < k ∨ 132 < i+1+(t-k) then 0 else
      let len := room t b (i+1) k
      if len=0 then 0 else appendRow len (w i - w (k-1))
        (p[k]?.getD 0) (p[k-1]?.getD 0)).toArray) #[1]
  r.toList

def readAt (s : List ℕ) (k : ℕ) := s[k]?.getD 0

def following (t b n : ℕ) (s : List ℕ) : ℕ → ℕ → ℕ
  | 0,k => readAt s k
  | _+1,0 => 1
  | i+1,k+1 =>
    if n+i < k then 0 else
    let len := room t b (n+i+1) (k+1)
    if len=0 then 0 else
    appendRow len (w (n+i)-w k) (following t b n s i (k+1))
      (following t b n s i k)

def Agrees (t n : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ i : Fin (t+1), n+(t-i.val) ≤ 132 → f i.val = g i.val

instance (t n : ℕ) (f g : ℕ → ℕ) : Decidable (Agrees t n f g) := by
  unfold Agrees
  infer_instance

abbrev Stage (t b n : ℕ) (s : List ℕ) :=
  Agrees t n (readAt s) (db t b n)

theorem follows {t b n : ℕ} {s : List ℕ} (p : Stage t b n s)
    (i k : ℕ) (kt : k ≤ t) (l : n+i+(t-k) ≤ 132) :
    following t b n s i k = db t b (n+i) k := by
  induction i generalizing k with
  | zero =>
    rw [following,Nat.add_zero]
    exact p ⟨k,by omega⟩ (by dsimp;omega)
  | succ i ih =>
    cases k with
    | zero => rw [following,Nat.add_succ,db]
    | succ k =>
      change following t b n s (i+1) (k+1) = db t b (n+i+1) (k+1)
      rw [db,following,ih (k+1) kt (by omega),ih k (by omega) (by omega)]

theorem next_stage {t b n : ℕ} {s : List ℕ} (p : Stage t b n s)
    (m : ℕ) (v : List ℕ) (lt : n ≤ m)
    (chk : Agrees t m (readAt v) (following t b n s (m-n))) : Stage t b m v := by
  intro i hi
  rw [chk i hi, follows p _ i.val (by omega) (by omega),Nat.add_sub_of_le lt]

theorem final_hits {t m n : ℕ} {s : List ℕ} (p : Stage t (C t+32*m-1) n s)
    (l : n ≤ 132) (hits : ℕ)
    (chk : Columns121571.pop m (following t (C t+32*m-1) n s (132-n) t) = hits) :
    totalHits t m = hits := by
  rw [follows p _ t le_rfl (by omega), Nat.add_sub_of_le l] at chk
  exact chk

theorem final_dense {k a m n : ℕ} {s : List ℕ} (p : Stage k (a+m-1) n s)
    (last : ℕ) (lm : n ≤ last) (hm : last ≤ 132)
    (chk : ((following k (a+m-1) n s (last-n) k >>> (a-C k)) &&& mask m) = mask m) :
    filled last k a m = mask m := by
  rw [follows p _ k le_rfl (by omega), Nat.add_sub_of_le lm] at chk
  exact chk

end PrimeWindows

namespace PrimeWindows

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def dense57State58 : List ℕ := eval% propose 56 (420390424+60668699-1) 58

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem dense57Checked58 : Stage 56 (420390424+60668699-1) 58 dense57State58 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem filled57 : filled 66 56 420390424 60668699 = mask 60668699 :=
  final_dense (k:=56) (a:=420390424) (m:=60668699) dense57Checked58 66 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits57State62 : List ℕ := eval% propose 57 (C 57+32*6019825-1) 62

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits57Checked62 : Stage 57 (C 57+32*6019825-1) 62 hits57State62 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits57State73 : List ℕ := eval% propose 57 (C 57+32*6019825-1) 73

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits57Checked73 : Stage 57 (C 57+32*6019825-1) 73 hits57State73 :=
  next_stage hits57Checked62 73 hits57State73 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem total57 : totalHits 57 6019825 = 76430412 :=
  final_hits (t:=57) (m:=6019825) hits57Checked73 (by decide) 76430412 (by decide +kernel)

theorem cert57 : Cert 57 6019825 76430412 := by
  refine ⟨total57,?_⟩
  have h := certify (by decide) (by decide +kernel) filled57
  exact tail h (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count73 : classCount 73 = 405774535 :=
  class_eq 73 0 405774535 cert57 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count218 : classCount 218 = 405774537 :=
  class_eq 218 2 405774537 cert57 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeWindows

namespace PrimeWindows

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def dense58State59 : List ℕ := eval% propose 57 (462304722+60668699-1) 59

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem dense58Checked59 : Stage 57 (462304722+60668699-1) 59 dense58State59 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem filled58 : filled 67 57 462304722 60668699 = mask 60668699 :=
  final_dense (k:=57) (a:=462304722) (m:=60668699) dense58Checked59 67 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits58State63 : List ℕ := eval% propose 58 (C 58+32*6584552-1) 63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits58Checked63 : Stage 58 (C 58+32*6584552-1) 63 hits58State63 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits58State74 : List ℕ := eval% propose 58 (C 58+32*6584552-1) 74

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits58Checked74 : Stage 58 (C 58+32*6584552-1) 74 hits58State74 :=
  next_stage hits58Checked63 74 hits58State74 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem total58 : totalHits 58 6584552 = 81812915 :=
  final_hits (t:=58) (m:=6584552) hits58Checked74 (by decide) 81812915 (by decide +kernel)

theorem cert58 : Cert 58 6584552 81812915 := by
  refine ⟨total58,?_⟩
  have h := certify (by decide) (by decide +kernel) filled58
  exact tail h (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count74 : classCount 74 = 445189329 :=
  class_eq 74 0 445189329 cert58 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count219 : classCount 219 = 445189331 :=
  class_eq 219 2 445189331 cert58 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeWindows

namespace PrimeWindows

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def dense59State60 : List ℕ := eval% propose 58 (504796596+60668699-1) 60

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem dense59Checked60 : Stage 58 (504796596+60668699-1) 60 dense59State60 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem filled59 : filled 68 58 504796596 60668699 = mask 60668699 :=
  final_dense (k:=58) (a:=504796596) (m:=60668699) dense59Checked60 68 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits59State64 : List ℕ := eval% propose 59 (C 59+32*7093785-1) 64

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits59Checked64 : Stage 59 (C 59+32*7093785-1) 64 hits59State64 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits59State75 : List ℕ := eval% propose 59 (C 59+32*7093785-1) 75

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits59Checked75 : Stage 59 (C 59+32*7093785-1) 75 hits59State75 :=
  next_stage hits59Checked64 75 hits59State75 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem total59 : totalHits 59 7093785 = 86187722 :=
  final_hits (t:=59) (m:=7093785) hits59Checked75 (by decide) 86187722 (by decide +kernel)

theorem cert59 : Cert 59 7093785 86187722 := by
  refine ⟨total59,?_⟩
  have h := certify (by decide) (by decide +kernel) filled59
  exact tail h (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count75 : classCount 75 = 487818523 :=
  class_eq 75 0 487818523 cert59 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count220 : classCount 220 = 487818525 :=
  class_eq 220 2 487818525 cert59 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeWindows

namespace PrimeWindows

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def dense60State61 : List ℕ := eval% propose 59 (551783133+60668699-1) 61

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem dense60Checked61 : Stage 59 (551783133+60668699-1) 61 dense60State61 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem filled60 : filled 69 59 551783133 60668699 = mask 60668699 :=
  final_dense (k:=59) (a:=551783133) (m:=60668699) dense60Checked61 69 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits60State65 : List ℕ := eval% propose 60 (C 60+32*7604815-1) 65

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits60Checked65 : Stage 60 (C 60+32*7604815-1) 65 hits60State65 :=
  by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def hits60State77 : List ℕ := eval% propose 60 (C 60+32*7604815-1) 77

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem hits60Checked77 : Stage 60 (C 60+32*7604815-1) 77 hits60State77 :=
  next_stage hits60Checked65 77 hits60State77 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem total60 : totalHits 60 7604815 = 93556020 :=
  final_hits (t:=60) (m:=7604815) hits60Checked77 (by decide) 93556020 (by decide +kernel)

theorem cert60 : Cert 60 7604815 93556020 := by
  refine ⟨total60,?_⟩
  have h := certify (by decide) (by decide +kernel) filled60
  exact tail h (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count76 : classCount 76 = 533815160 :=
  class_eq 76 0 533815160 cert60 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem count221 : classCount 221 = 533815162 :=
  class_eq 221 2 533815162 cert60 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeWindows

namespace PrimeWindows
open Finset

private theorem addBand4 (f : ℕ → ℕ)
    (h73 : f 73 = 405774535)
    (h74 : f 74 = 445189329)
    (h75 : f 75 = 487818523)
    (h76 : f 76 = 533815160)
    (h218 : f 218 = 405774537)
    (h219 : f 219 = 445189331)
    (h220 : f 220 = 487818525)
    (h221 : f 221 = 533815162) :
    (∑ i ∈ range 4,
    (f (73+i) + f (218+i))) = 3745195102 := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.add_zero,
    h73, h74, h75, h76, h218, h219, h220, h221]

theorem group4 : (∑ i ∈ range 4,
    (classCount (73+i) + classCount (218+i))) = 3745195102 :=
  addBand4 classCount count73 count74 count75 count76 count218 count219 count220 count221

end PrimeWindows

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2 := by
  exact PrimeWindows.group4
