import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2

-- Step oeis-a121571.R1.H3.R1.H3.R2.H1: hypothesis H1 of reduction oeis-a121571.R1.H3.R1.H3.R2
-- Credit: @Cameron-Lyons
-- H1 := let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card   (([81,82,83,226,227,228] : List ℕ).map f).sum=5355089088

-- T. D. Noe's conjecture in https://oeis.org/A121571
-- Credit: @Dugongue for the statement, @Oceanswave for the split and
-- the fixed-size row and shift arguments cited below. The fixed-size
-- approach builds on the idea of Patrick Sufka.

/-!
For each low residue consider both possible cardinalities k and k+65.
Count the union of reachable weights once per position, with no
multiplicity. Store weights relative to the cheapest k-prime subset.
The kernel checks the recurrence at each intermediate table as well
as the bit counts and upper endpoints. Each column sum fits below
the modulus, so these counts are exact.

The paired residues are obtained by adding 625. The transfer uses the
explicit witnesses of @Oceanswave at the end of the interval.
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

/-!
Compute a succession of proposed tables in one pass. Every use of
a table as a starting point in a proof requires a kernel-checked
Stage, even for tables produced by the same call to suggest.
-/

def suggest (t b : ℕ) (points : List ℕ) : List (List ℕ) :=
  let state := (List.range (points.getLast?.getD 0)).foldl
    (fun (p : Array ℕ × List (List ℕ)) i =>
      let z := ((List.range (t+1)).map fun k =>
        if k=0 then 1 else if i+1 < k ∨ 132 < i+1+(t-k) then 0 else
        let len := room t b (i+1) k
        if len=0 then 0 else appendRow len (w i - w (k-1))
          (p.1[k]?.getD 0) (p.1[k-1]?.getD 0)).toArray
      (z, if points.contains (i+1) then z.toList :: p.2 else p.2))
    (#[1],[])
  state.2.reverse

theorem checked_at_end {k b : ℕ} {s : List ℕ}
    (p : Stage k b 132 s) :
    db k b 132 k = readAt s k := by
  symm
  exact p ⟨k,by omega⟩ (by dsimp;omega)

end PrimeWindows

namespace Columns121571
open Finset

def column (m x i : ℕ) : ℕ := ((x >>> i) &&& stripe m) % (2^32-1)

def panel (m x j : ℕ) : ℕ :=
  ∑ i ∈ range 4, column m x (j+i)

theorem panelSum (m x : ℕ) :
    pop m x =
      panel m x 0 + panel m x 4 + panel m x 8 + panel m x 12 +
      panel m x 16 + panel m x 20 + panel m x 24 + panel m x 28 := by
  change (∑ i ∈ range (28+4), column m x i) = _
  rw [sum_range_add (column m x) 28 4, sum_range_add (column m x) 24 4,
    sum_range_add (column m x) 20 4, sum_range_add (column m x) 16 4,
    sum_range_add (column m x) 12 4, sum_range_add (column m x) 8 4,
    sum_range_add (column m x) 4 4]
  simp only [panel,Nat.zero_add]

theorem eightPanels {m x a b c d e f g h : ℕ} (hits : ℕ)
    (first : panel m x 0 = a) (second : panel m x 4 = b)
    (third : panel m x 8 = c) (fourth : panel m x 12 = d)
    (fifth : panel m x 16 = e) (sixth : panel m x 20 = f)
    (seventh : panel m x 24 = g) (eighth : panel m x 28 = h)
    (total : a+b+c+d+e+f+g+h = hits) : pop m x = hits := by
  rw [panelSum,first,second,third,fourth,fifth,sixth,seventh,eighth,total]

end Columns121571

/-!
When two cardinalities are possible at the same offset zero, merge the
marked positions by disjunction. This charges every sum once regardless
of the number of distinct representations. The cutoff b is exclusive.
-/
namespace PrimeWindows
open Finset PrimeFourthRows PrimeFourthUniversal Columns121571 OMA.S_oeis_a121571

def PairOptions (r k l : ℕ) : Prop :=
  (k,0) ∈ options r ∧ (l,0) ∈ options r ∧
    ∀ x ∈ options r, x = (k,0) ∨ x = (l,0)

instance (r k l : ℕ) : Decidable (PairOptions r k l) := by
  unfold PairOptions
  infer_instance

theorem pair_iff {r k l q : ℕ} (h : r < 240) (b : 240*q+r ≤ 340250525752)
    (opt : PairOptions r k l) :
    Rep (240*q+r) ↔ Reach 132 k q ∨ Reach 132 l q := by
  rw [options_iff h b]
  constructor
  · rintro ⟨j,d,mem,_,hit⟩
    rcases opt.2.2 _ mem with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inl hit
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Or.inr hit
  · rintro (x|x)
    · exact ⟨k,0,opt.1,Nat.zero_le _,x⟩
    · exact ⟨l,0,opt.2.1,Nat.zero_le _,x⟩

def Verified (b k x : ℕ) : Prop :=
  ∀ q < b, (x <<< C k).testBit q = true ↔ Reach 132 k q

theorem verified {b k x : ℕ} (hk : k ≤ 132) (eq : db k (b-1) 132 k = x) :
    Verified b k x := by
  subst x
  intro q hq
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases lo : C k ≤ q
  · rw [and_iff_right lo,exact_row hk lo (by omega)]
  · exact iff_of_false (fun h => lo h.1) (fun h => lo (min_total h le_rfl))

theorem checkpoint {k b n : ℕ} {s : List ℕ}
    (p : Stage k (b-1) n s) (hn : n ≤ 132) (hk : k ≤ 132) (x : ℕ)
    (chk : following k (b-1) n s (132-n) k = x) : Verified b k x := by
  rw [follows p _ k le_rfl (by omega), Nat.add_sub_of_le hn] at chk
  exact verified hk chk

def mergedBits (b k l x y : ℕ) : ℕ :=
  ((x <<< C k) ||| (y <<< C l)) &&& mask b

theorem merged_test {r k l b x y : ℕ} (h : r < 240) (opt : PairOptions r k l)
    (left : Verified b k x) (right : Verified b l y)
    (last : 240*(b-1)+r ≤ 340250525752) (q : ℕ) :
    (mergedBits b k l x y).testBit q = true ↔ q < b ∧ Rep (240*q+r) := by
  unfold mergedBits
  rw [Nat.testBit_and,Bool.and_eq_true,mask_test,and_comm]
  refine and_congr_right fun lt => ?_
  rw [Nat.testBit_or,Bool.or_eq_true,left q lt,right q lt,pair_iff h (by omega) opt]

open scoped Classical

theorem tally_class {r b m z hits ans : ℕ} (pos : 0 < r)
    (last : 240*(b-1)+r ≤ 340250525752) (ok : m < 2^32-1) (wide : b ≤ 32*m)
    (test : ∀ q, z.testBit q = true ↔ q < b ∧ Rep (240*q+r))
    (dense : ∀ q, b ≤ q → q ≤ 1417710523 → Rep (240*q+r))
    (count : pop m z = hits) (balance : b = hits+ans) :
    classCount r = ans := by
  have sub : ((range (340250525752/240+1)).filter (fun q =>
          240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))) =
      ((range b).filter (fun q => ¬ Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨u,_,_,miss⟩
      refine ⟨?_,miss⟩
      by_contra! past
      exact miss (dense q past (by omega))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  have eq : ((range (32*m)).filter (fun q => z.testBit q = true)) =
      ((range b).filter (fun q => Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range,test]
    exact and_iff_right_of_imp fun h => by omega
  unfold classCount
  rw [sub]
  rw [pop_eq m z ok,eq] at count
  have add := card_filter_add_card_filter_not (s := range b) (fun q => Rep (240*q+r))
  rw [count,card_range] at add
  omega

theorem pair_class {r b m k l x y hits : ℕ} (ans : ℕ)
    (pos : 0 < r) (sm : r ≤ 232) (opt : PairOptions r k l)
    (last : 240*(b-1)+r ≤ 340250525752) (ok : m < 2^32-1) (wide : b ≤ 32*m)
    (left : Verified b k x) (right : Verified b l y)
    (dense : ∀ q, b ≤ q → q ≤ 1417710523 → Reach 132 l q)
    (count : pop m (mergedBits b k l x y) = hits) (balance : b = hits+ans) :
    classCount r = ans := by
  apply tally_class pos last ok wide (merged_test (by omega) opt left right last) _ count balance
  intro q lo hi
  exact (pair_iff (by omega) (by omega) opt).mpr (Or.inr (dense q lo hi))

end PrimeWindows

namespace PrimeWindows
open Finset PrimeFourthRows Columns121571 OMA.S_oeis_a121571

def justOne (b k x : ℕ) : ℕ := (x <<< C k) &&& mask b

theorem single_test {r k l b x : ℕ} (h : r < 240) (opt : PairOptions r k l)
    (left : Verified b k x)
    (last : 240*(b-1)+r ≤ 340250525752)
    (full : (justOne b k x >>> C l) = mask (b-C l)) (q : ℕ) :
    (justOne b k x).testBit q = true ↔ q < b ∧ Rep (240*q+r) := by
  have below : (justOne b k x).testBit q = true ↔ q < b ∧ Reach 132 k q := by
    unfold justOne
    rw [Nat.testBit_and,Bool.and_eq_true,mask_test,and_comm]
    exact and_congr_right fun hi => left q hi
  constructor
  · intro hx
    obtain ⟨lt,ok⟩ := below.mp hx
    exact ⟨lt,(pair_iff h (by omega) opt).mpr (Or.inl ok)⟩
  · rintro ⟨lt,rp⟩
    rcases (pair_iff h (by omega) opt).mp rp with small|large
    · exact below.mpr ⟨lt,small⟩
    · have lq := min_total large le_rfl
      have test : (justOne b k x >>> C l).testBit (q-C l) = true := by
        rw [full,mask_test]
        omega
      rw [Nat.testBit_shiftRight] at test
      convert test using 2 <;> omega

end PrimeWindows

-- Credit: @Oceanswave for the shift relation and all upper-edge witnesses.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/67c2cdf0f26250c2b85336e4e1de530b3b21f9f9/proofs/oeis-a121571.R1.H3.R1.H3.R1.H3.lean#L253-L428
-- Use the existing classCount throughout, so conversion never
-- has to expand a closed Finset.range with more than a billion terms.

open Finset
namespace PrimeFourthUniversal
open PrimeWindows PrimeFourthRows
open scoped Classical

private theorem opts {r : ℕ} (a : 81≤r) (b : r≤89) :
    options (r+145)=(options r).map (fun z => (z.1,z.2+2)) := by
  have table : ∀ j : Fin 9, options (81+j.val+145)=(options (81+j.val)).map (fun z => (z.1,z.2+2)) := by decide +kernel
  have e : 81+(r-81)=r := by omega
  simpa only [e] using table ⟨r-81,by omega⟩

theorem transfer {r q : ℕ} (a : 81≤r) (b : r≤89) (cap : 240*q+(r+145)≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+(r+145)) ↔ 2≤q ∧ OMA.S_oeis_a121571.Rep (240*(q-2)+r) := by
  rw [option_rows (by omega) cap,opts a b,option_rows (by omega) (by omega)]
  constructor
  · rintro ⟨k,s,mem,fit,bit⟩
    obtain ⟨⟨i,h⟩,hi,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨by omega,i,h,hi,by omega,by simpa only [show q-2-h=q-(h+2) by omega] using bit⟩
  · rintro ⟨large,k,h,mem,fit,bit⟩
    refine ⟨k,h+2,List.mem_map.mpr ⟨(k,h),mem,rfl⟩,by omega,?_⟩
    simpa only [show q-(h+2)=q-2-h by omega] using bit

theorem pair_count {r : ℕ} (a : 81≤r) (b : r≤89)
    (edge : ∀ q : ℕ, 240*q+r≤340250525752 → 340250525752<240*(q+2)+(r+145) →
      OMA.S_oeis_a121571.Rep (240*q+r)) : PrimeWindows.classCount (r+145)=PrimeWindows.classCount r+2 := by
  let cut (s : ℕ) := (range (340250525752/240+1)).filter (fun q => 240*q+s≤340250525752 ∧
    0<240*q+s ∧ ¬OMA.S_oeis_a121571.Rep (240*q+s))
  let early : Finset ℕ := {0,1}
  have eq : cut (r+145)=((cut r).image fun q => q+2) ∪ early := by
    ext q
    simp only [cut,mem_filter,mem_range,mem_union,mem_image,early,mem_insert,mem_singleton]
    constructor
    · rintro ⟨bound,max,pos,miss⟩
      by_cases small : q<2
      · exact Or.inr (by omega)
      · left
        refine ⟨q-2,⟨by omega,by omega,by omega,?_⟩,by omega⟩
        intro found
        exact miss ((transfer a b max).mpr ⟨by omega,found⟩)
    · rintro (⟨u,⟨bound,cap,pos,no⟩,rfl⟩|short)
      · have room : 240*(u+2)+(r+145)≤340250525752 := by by_contra! fail;exact no (edge _ cap fail)
        refine ⟨by omega,room,by omega,?_⟩
        intro found
        exact no (by simpa using ((transfer a b room).mp found).2)
      · have ql : q<2 := by omega
        have enough : 240*q+(r+145)≤340250525752 := by omega
        exact ⟨by omega,enough,by omega,fun h => by have := ((transfer a b enough).mp h).1;omega⟩
  have dis : Disjoint ((cut r).image fun q => q+2) early := by
    rw [Finset.disjoint_left]
    intro q seen small
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp seen
    simp [early] at small
  change (cut (r+145)).card=(cut r).card+2
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (by intro i j h;exact Nat.add_right_cancel h)]
  rfl
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeWindows
private theorem hit81_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+81) := by
  refine ⟨([2, 7, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 67, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 193, 197, 199, 211, 223, 227, 229, 233, 251, 257, 263, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit81_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+81) := by
  refine ⟨([2, 7, 11, 13, 19, 23, 29, 37, 41, 47, 53, 59, 67, 71, 73, 79, 83, 89, 101, 103, 107, 113, 127, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit82_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+82) := by
  refine ⟨([2, 7, 11, 13, 17, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 151, 157, 167, 173, 179, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit82_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+82) := by
  refine ⟨([2, 7, 11, 13, 17, 29, 31, 37, 43, 47, 53, 59, 67, 71, 73, 79, 83, 101, 103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 167, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit83_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+83) := by
  refine ⟨([2, 7, 11, 13, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 223, 229, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit83_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+83) := by
  refine ⟨([2, 7, 11, 13, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 83, 97, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
theorem pair81 : PrimeWindows.classCount 226=PrimeWindows.classCount 81+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit81_1417710522
  · exact hit81_1417710523
theorem pair82 : PrimeWindows.classCount 227=PrimeWindows.classCount 82+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit82_1417710522
  · exact hit82_1417710523
theorem pair83 : PrimeWindows.classCount 228=PrimeWindows.classCount 83+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit83_1417710522
  · exact hit83_1417710523
end PrimeFourthUniversal

/-!
A row for small cardinalities may exceed one billion bits.
Keep the first 720000000 positions in the first component and
the rest in the second. Inserting an item can transport a suffix
of the low component into the high component. Only the positions
below the current exclusive bound are read.
-/
namespace PrimeWindows
abbrev limb : ℕ := 720000000
abbrev DoubleRow := ℕ × ℕ

def test2 (x : DoubleRow) (i : ℕ) : Bool :=
  if i < limb then x.1.testBit i else x.2.testBit (i-limb)

def append2 (len d : ℕ) (y z : DoubleRow) : DoubleRow :=
  if len ≤ d then y
  else if len ≤ limb then (appendRow len d y.1 z.1, y.2)
  else if limb ≤ d then (y.1, appendRow (len-limb) (d-limb) y.2 z.1)
  else
    let carry := trim d (z.1 >>> (limb-d))
    (appendRow limb d y.1 z.1, appendRow (len-limb) d (y.2 ||| carry) z.2)

lemma trim_all (x n i : ℕ) :
    (trim n x).testBit i = true ↔ i < n ∧ x.testBit i = true := by
  by_cases a : i < n
  · rw [trim_test a,and_iff_right a]
  · unfold trim
    split
    next h =>
      have f : x.testBit i = false := by
        have b := congrArg (fun m : ℕ => m.testBit (i-n)) h
        rw [Nat.testBit_shiftRight,show n+(i-n)=i by omega] at b
        simpa using b
      simp [f]
    next => rw [Nat.testBit_and,Bool.and_eq_true,mask_test,and_comm]

lemma append2_test {y z : DoubleRow} {m d i : ℕ} (hi : i < m) (fit : i < 2*limb) :
    test2 (append2 m d y z) i = true ↔
      test2 y i = true ∨ (d ≤ i ∧ test2 z (i-d) = true) := by
  unfold append2
  split
  · simp [show ¬d ≤ i by omega]
  next md =>
    by_cases lo : i < limb
    · have sub : i-d < limb := by omega
      simp only [test2,if_pos lo,if_pos sub]
      split
      · exact append_test hi
      · split
        · simp [show ¬d ≤ i by omega]
        · exact append_test lo
    · have nl := lo
      have u : i-limb < m-limb := by omega
      rw [if_neg (show ¬m ≤ limb by omega)]
      split
      next big =>
        have sub : i-d < limb := by omega
        simp only [test2,if_neg nl,if_pos sub]
        rw [append_test u,show i-limb-(d-limb)=i-d by omega]
        rw [show (d-limb ≤ i-limb) ↔ d ≤ i by omega]
      next small =>
        simp only [test2,if_neg nl]
        rw [append_test u,Nat.testBit_or,Bool.or_eq_true,trim_all,
            Nat.testBit_shiftRight, show limb-d+(i-limb)=i-d by omega]
        by_cases s : i-d < limb
        · simp [s,show d ≤ i by omega,show i-limb < d by omega,show ¬d ≤ i-limb by omega]
        · simp [s,show d ≤ i by omega,show ¬i-limb < d by omega,
                show d ≤ i-limb by omega,show i-limb-d=i-d-limb by omega]

end PrimeWindows

namespace PrimeWindows

lemma test2_zero (i : ℕ) : test2 (0,0) i = false := by
  simp [test2]

lemma test2_one (i : ℕ) : test2 (1,0) i = true ↔ i = 0 := by
  unfold test2
  split
  · simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  next h =>
    have e : i ≠ 0 := by rintro rfl; exact h (by decide)
    simp [e]

def db2 (t b : ℕ) : ℕ → ℕ → DoubleRow
  | 0,k => if k=0 then (1,0) else (0,0)
  | _+1,0 => (1,0)
  | n+1,k+1 =>
    if n < k then (0,0) else
    let len := room t b (n+1) (k+1)
    if len=0 then (0,0) else
    append2 len (w n-w k) (db2 t b n (k+1)) (db2 t b n k)

set_option maxHeartbeats 900000 in
theorem db2_spec (t b n k i : ℕ)
    (N : n ≤ 132) (K : k ≤ t) (L : n+(t-k) ≤ 132)
    (hi : i < room t b n k) (fit : i < 2*limb) :
    test2 (db2 t b n k) i = true ↔ Reach n k (C k+i) := by
  induction n generalizing k i with
  | zero =>
    by_cases h : k=0
    · subst k
      rw [zero_row,db2,show C 0 = 0 by rfl]
      simp [test2_one]
    · have no : ¬ Reach 0 k (C k+i) := fun y => h (Nat.eq_zero_of_le_zero (size_bound y))
      simp [db2,h,no,test2_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [zero_row,db2,show C 0 = 0 by rfl]
      simp [test2_one]
    | succ k =>
      by_cases lt : n < k
      · have no : ¬ Reach (n+1) (k+1) (C (k+1)+i) := fun y =>
          (by have := size_bound y; omega)
        simp [db2,lt,no,test2_zero]
      have kn : k ≤ n := by omega
      have m : n + (t - (k+1)) < 132 := by omega
      have skip : i < room t b n (k+1) := by
        have p := wle (show n ≤ n+(t-(k+1)) by omega) m.le
        unfold room at hi ⊢
        rw [cstep N, show n+1+(t-(k+1))=n+(t-(k+1))+1 by omega,cstep m] at hi
        omega
      have wk := wle kn (by omega)
      have ck := cstep (show k < 132 by omega)
      have use : (w n-w k ≤ i ∧ test2 (db2 t b n k) (i-(w n-w k)) = true) ↔
          (w n ≤ C (k+1)+i ∧ Reach n k (C (k+1)+i-w n)) := by
        by_cases h : w n-w k ≤ i
        · have hit : i-(w n-w k) < room t b n k := by
            unfold room at hi ⊢
            rw [cstep N,show n+1+(t-(k+1))=n+(t-k) by omega] at hi
            omega
          rw [ih k _ (by omega) (by omega) (by omega) hit (by omega),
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
      rw [db2,if_neg lt]
      dsimp only
      rw [if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)),append2_test hi fit,
        ih (k+1) i (by omega) K (by omega) skip fit,use,step_iff N]


end PrimeWindows

namespace PrimeWindows

def readTwo (s : List DoubleRow) (k : ℕ) := s[k]?.getD (0,0)

def continueTwo (t b n : ℕ) (s : List DoubleRow) : ℕ → ℕ → DoubleRow
  | 0,k => readTwo s k
  | _+1,0 => (1,0)
  | i+1,k+1 =>
    if n+i < k then (0,0) else
    let len := room t b (n+i+1) (k+1)
    if len=0 then (0,0) else
    append2 len (w (n+i)-w k) (continueTwo t b n s i (k+1))
      (continueTwo t b n s i k)

def AgreesTwo (t n : ℕ) (f g : ℕ → DoubleRow) : Prop :=
  ∀ i : Fin (t+1), n+(t-i.val) ≤ 132 → f i.val = g i.val

instance (t n : ℕ) (f g : ℕ → DoubleRow) : Decidable (AgreesTwo t n f g) := by
  unfold AgreesTwo
  infer_instance

abbrev StageTwo (t b n : ℕ) (s : List DoubleRow) :=
  AgreesTwo t n (readTwo s) (db2 t b n)

theorem followsTwo {t b n : ℕ} {s : List DoubleRow} (p : StageTwo t b n s)
    (i k : ℕ) (kt : k ≤ t) (l : n+i+(t-k) ≤ 132) :
    continueTwo t b n s i k = db2 t b (n+i) k := by
  induction i generalizing k with
  | zero =>
    rw [continueTwo,Nat.add_zero]
    exact p ⟨k,by omega⟩ (by dsimp;omega)
  | succ i ih =>
    cases k with
    | zero => rw [continueTwo,Nat.add_succ,db2]
    | succ k =>
      change continueTwo t b n s (i+1) (k+1) = db2 t b (n+i+1) (k+1)
      rw [db2,continueTwo,ih (k+1) kt (by omega),ih k (by omega) (by omega)]

theorem stepTwo {t b n : ℕ} {s : List DoubleRow} (p : StageTwo t b n s)
    (m : ℕ) (v : List DoubleRow) (lt : n ≤ m)
    (chk : AgreesTwo t m (readTwo v) (continueTwo t b n s (m-n))) : StageTwo t b m v := by
  intro i hi
  rw [chk i hi, followsTwo p _ i.val (by omega) (by omega),Nat.add_sub_of_le lt]

def suggestTwo (t b : ℕ) (points : List ℕ) : List (List DoubleRow) :=
  let state := (List.range (points.getLast?.getD 0)).foldl
    (fun (p : Array DoubleRow × List (List DoubleRow)) i =>
      let z := ((List.range (t+1)).map fun k =>
        if k=0 then (1,0) else if i+1 < k ∨ 132 < i+1+(t-k) then (0,0) else
        let len := room t b (i+1) k
        if len=0 then (0,0) else append2 len (w i - w (k-1))
          (p.1[k]?.getD (0,0)) (p.1[k-1]?.getD (0,0))).toArray
      (z, if points.contains (i+1) then z.toList :: p.2 else p.2))
    (#[(1,0)],[])
  state.2.reverse

theorem checkedTwo {k b : ℕ} {s : List DoubleRow}
    (p : StageTwo k b 132 s) :
    db2 k b 132 k = readTwo s k := by
  symm
  exact p ⟨k,by omega⟩ (by dsimp;omega)

end PrimeWindows

namespace PrimeWindows
open Finset Columns121571 OMA.S_oeis_a121571
open scoped Classical

/-- The second part may be padded to a multiple of 32 with zeroes. -/
def upperPart (b : ℕ) (z : DoubleRow) : ℕ := z.2 &&& mask (b-limb)

theorem add_parts {b m : ℕ} {z : DoubleRow} {P : ℕ → Prop}
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (spec : ∀ q < b, test2 z q = true ↔ P q) :
    pop 22500000 z.1 + pop m (upperPart b z) = ((range b).filter P).card := by
  have low : ((range (32*22500000)).filter fun q => z.1.testBit q = true) =
      ((range limb).filter P) := by
    change ((range limb).filter fun q => z.1.testBit q = true) = _
    ext q
    simp only [mem_filter,mem_range]
    refine and_congr_right fun h => ?_
    simpa only [test2, if_pos h] using spec q (by omega)
  have high : ((range (32*m)).filter fun q => (upperPart b z).testBit q = true) =
      ((range (b-limb)).filter fun q => P (limb+q)) := by
    ext q
    simp only [mem_filter,mem_range,upperPart,Nat.testBit_and,Bool.and_eq_true,mask_test]
    constructor
    · rintro ⟨_,ok,h⟩
      refine ⟨h,(spec (limb+q) (by omega)).mp ?_⟩
      simpa only [test2,if_neg (show ¬limb+q < limb by omega),Nat.add_sub_cancel_left] using ok
    · rintro ⟨h,p⟩
      refine ⟨by omega,?_,h⟩
      have bit := (spec (limb+q) (by omega)).mpr p
      simpa only [test2,if_neg (show ¬limb+q < limb by omega),Nat.add_sub_cancel_left] using bit
  rw [pop_eq _ _ (by decide), pop_eq _ _ fit,low,high]
  simp only [card_filter]
  exact (by
    have a := sum_range_add (fun q => if P q then 1 else (0:ℕ)) limb (b-limb)
    rw [Nat.add_sub_of_le order] at a
    exact a.symm)

theorem count_from_parts {r b m h u : ℕ} {z : DoubleRow} (ans : ℕ)
    (pos : 0 < r) (last : 240*(b-1)+r ≤ 340250525752)
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (spec : ∀ q < b, test2 z q = true ↔ Rep (240*q+r))
    (dense : ∀ q, b ≤ q → q ≤ 1417710523 → Rep (240*q+r))
    (low : pop 22500000 z.1 = h) (high : pop m (upperPart b z) = u)
    (balance : b = h+u+ans) : classCount r = ans := by
  have eq := add_parts order pad fit spec
  rw [low,high] at eq
  have sub : ((range (340250525752/240+1)).filter (fun q =>
          240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))) =
      ((range b).filter (fun q => ¬ Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨v,_,_,miss⟩
      refine ⟨?_,miss⟩
      by_contra! past
      exact miss (dense q past (by omega))
    · rintro ⟨lt,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  unfold classCount
  rw [sub]
  have add := card_filter_add_card_filter_not (s := range b) (fun q => Rep (240*q+r))
  rw [← eq,card_range] at add
  omega

end PrimeWindows

namespace PrimeWindows
open Finset Columns121571 OMA.S_oeis_a121571

def aligned (b k : ℕ) (x : DoubleRow) :=
  append2 b (C k) (0,0) x

def GoodTwo (b k : ℕ) (x : DoubleRow) : Prop :=
  ∀ q < b, test2 (aligned b k x) q = true ↔ Reach 132 k q

theorem good_two {b k : ℕ} {x : DoubleRow} (K : k ≤ 132)
    (fit : b ≤ 2*limb) (eq : db2 k (b-1) 132 k = x) : GoodTwo b k x := by
  subst x
  intro q lt
  unfold aligned
  rw [append2_test lt (by omega),test2_zero,Bool.false_eq_true,false_or]
  by_cases l : C k ≤ q
  · have hi : q-C k < room k (b-1) 132 k := by
      simp only [room,Nat.sub_self,Nat.add_zero]
      omega
    rw [and_iff_right l,db2_spec k _ 132 k (q-C k) le_rfl le_rfl (by omega)
      hi (by omega),Nat.add_sub_of_le l]
  · exact iff_of_false (fun h => l h.1) (fun h => l (min_total h le_rfl))

def joinTwo (b k l : ℕ) (x : DoubleRow) (y : ℕ) :=
  append2 b (C l) (aligned b k x) (y,0)

theorem joined {r b k l y : ℕ} {x : DoubleRow} (opt : PairOptions r k l)
    (sm : r ≤ 232) (last : 240*(b-1)+r ≤ 340250525752)
    (fit : b ≤ 2*limb) (large : limb ≤ C l)
    (left : GoodTwo b k x) (right : Verified b l y) :
    ∀ q < b, test2 (joinTwo b k l x y) q = true ↔ Rep (240*q+r) := by
  intro q lt
  have ry := right q lt
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ry
  unfold joinTwo
  rw [append2_test lt (by omega),left q lt,pair_iff (by omega) (by omega) opt,
      ← ry]
  simp only [test2,if_pos (show q-C l < limb by omega)]

theorem dual_count {r b m k l y h u : ℕ} {x : DoubleRow} (ans : ℕ)
    (pos : 0 < r) (sm : r ≤ 232) (opt : PairOptions r k l)
    (last : 240*(b-1)+r ≤ 340250525752)
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (bound : b ≤ 2*limb) (large : limb ≤ C l)
    (left : GoodTwo b k x) (right : Verified b l y)
    (dense : ∀ q, b ≤ q → q ≤ 1417710523 → Reach 132 l q)
    (low : pop 22500000 (joinTwo b k l x y).1 = h)
    (high : pop m (upperPart b (joinTwo b k l x y)) = u)
    (balance : b = h+u+ans) : classCount r = ans := by
  apply count_from_parts ans pos last order pad fit
    (joined opt sm last bound large left right) _ low high balance
  intro q lo hi
  exact (pair_iff (by omega) (by omega) opt).mpr (Or.inr (dense q lo hi))

theorem single_count {r b m k l h u : ℕ} {x : DoubleRow} (ans : ℕ)
    (pos : 0 < r) (sm : r ≤ 232) (opt : PairOptions r k l)
    (last : 240*(b-1)+r ≤ 340250525752)
    (order : limb ≤ b) (pad : b-limb ≤ 32*m) (fit : m < 2^32-1)
    (all : 1417710523 < b) (large : limb ≤ C l)
    (left : GoodTwo b k x)
    (dense : upperPart b (aligned b k x) = mask (b-limb))
    (low : pop 22500000 (aligned b k x).1 = h)
    (high : pop m (upperPart b (aligned b k x)) = u)
    (balance : b = h+u+ans) : classCount r = ans := by
  apply count_from_parts ans pos last order pad fit _ (by intro q lo hi;omega) low high balance
  intro q lt
  rw [pair_iff (by omega) (by omega) opt]
  constructor
  · exact fun z => Or.inl ((left q lt).mp z)
  · rintro (a | a)
    · exact (left q lt).mpr a
    · have lq := min_total a le_rfl
      have test : (upperPart b (aligned b k x)).testBit (q-limb) = true := by
        rw [dense,mask_test]
        omega
      rw [upperPart,Nat.testBit_and,Bool.and_eq_true] at test
      rw [test2,if_neg (show ¬ q < limb by omega)]
      exact test.1

end PrimeWindows

namespace PrimeWindows
open Columns121571

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def block65Tables : List (List ℕ) :=
  eval% suggest 64 (833504036+60668699-1) [64, 70]

private noncomputable def block65At64 : List ℕ := block65Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block65Proof64 : Stage 64 (833504036+60668699-1) 64 block65At64 :=
  by decide +kernel

private noncomputable def block65At70 : List ℕ := block65Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block65Proof70 : Stage 64 (833504036+60668699-1) 70 block65At70 :=
  next_stage block65Proof64 70 block65At70 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block65Filled : filled 76 64 833504036 60668699 = mask 60668699 :=
  final_dense (k:=64) (a:=833504036) (m:=60668699) block65Proof70 76
    (by decide) (by decide) (by decide +kernel)

private theorem dense65 : ∀ q, 950099616 ≤ q → q ≤ 1417710523 → Reach 132 65 q := by
  have h := certify (by decide) (by decide +kernel) block65Filled
  exact tail h (by decide) (by decide +kernel)

private noncomputable def r0Value : ℕ := 1

private theorem r0Verified : Verified 950099616 0 r0Value :=
  verified (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def r65Tables : List (List ℕ) :=
  eval% suggest 65 (950099616-1) [66, 72, 79, 132]

private noncomputable def r65At66 : List ℕ := r65Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r65Proof66 : Stage 65 (950099616-1) 66 r65At66 :=
  by decide +kernel

private noncomputable def r65At72 : List ℕ := r65Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r65Proof72 : Stage 65 (950099616-1) 72 r65At72 :=
  next_stage r65Proof66 72 r65At72 (by decide) (by decide +kernel)

private noncomputable def r65At79 : List ℕ := r65Tables[2]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r65Proof79 : Stage 65 (950099616-1) 79 r65At79 :=
  next_stage r65Proof72 79 r65At79 (by decide) (by decide +kernel)

private noncomputable def r65At132 : List ℕ := r65Tables[3]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r65Proof132 : Stage 65 (950099616-1) 132 r65At132 :=
  next_stage r65Proof79 132 r65At132 (by decide) (by decide +kernel)

private noncomputable def r65Value : ℕ := readAt r65At132 65

private theorem r65Verified : Verified 950099616 65 r65Value :=
  verified (by decide) (checked_at_end r65Proof132)

private noncomputable def marks0 : ℕ := mergedBits 950099616 0 65 r0Value r65Value

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of0 : panel 29690613 marks0 0 = 16170351 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of1 : panel 29690613 marks0 4 = 16169760 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of2 : panel 29690613 marks0 8 = 16170953 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of3 : panel 29690613 marks0 12 = 16170078 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of4 : panel 29690613 marks0 16 = 16170489 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of5 : panel 29690613 marks0 20 = 16171092 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of6 : panel 29690613 marks0 24 = 16169283 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part0Of7 : panel 29690613 marks0 28 = 16171085 := by decide +kernel

private theorem markings0 : pop 29690613 marks0 = 129363091 :=
  eightPanels 129363091 part0Of0 part0Of1 part0Of2 part0Of3
    part0Of4 part0Of5 part0Of6 part0Of7 (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem count81 : classCount 81 = 820736525 :=
  pair_class (m:=29690613) 820736525 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) r0Verified r65Verified dense65 markings0 (by decide)

end PrimeWindows

namespace PrimeWindows
open Columns121571

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def block66Tables : List (List ℕ) :=
  eval% suggest 65 (916484334+60668699-1) [64, 69]

private noncomputable def block66At64 : List ℕ := block66Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block66Proof64 : Stage 65 (916484334+60668699-1) 64 block66At64 :=
  by decide +kernel

private noncomputable def block66At69 : List ℕ := block66Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block66Proof69 : Stage 65 (916484334+60668699-1) 69 block66At69 :=
  next_stage block66Proof64 69 block66At69 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block66Filled : filled 75 65 916484334 60668699 = mask 60668699 :=
  final_dense (k:=65) (a:=916484334) (m:=60668699) block66Proof69 75
    (by decide) (by decide) (by decide +kernel)

private theorem dense66 : ∀ q, 1024221696 ≤ q → q ≤ 1417710523 → Reach 132 66 q := by
  have h := certify (by decide) (by decide +kernel) block66Filled
  exact tail h (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def r1Tables : List (List ℕ) :=
  eval% suggest 1 (1024221696-1) [110, 132]

private noncomputable def r1At110 : List ℕ := r1Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r1Proof110 : Stage 1 (1024221696-1) 110 r1At110 :=
  by decide +kernel

private noncomputable def r1At132 : List ℕ := r1Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r1Proof132 : Stage 1 (1024221696-1) 132 r1At132 :=
  next_stage r1Proof110 132 r1At132 (by decide) (by decide +kernel)

private noncomputable def r1Value : ℕ := readAt r1At132 1

private theorem r1Verified : Verified 1024221696 1 r1Value :=
  verified (by decide) (checked_at_end r1Proof132)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def r66Tables : List (List ℕ) :=
  eval% suggest 66 (1024221696-1) [67, 73, 80, 132]

private noncomputable def r66At67 : List ℕ := r66Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r66Proof67 : Stage 66 (1024221696-1) 67 r66At67 :=
  by decide +kernel

private noncomputable def r66At73 : List ℕ := r66Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r66Proof73 : Stage 66 (1024221696-1) 73 r66At73 :=
  next_stage r66Proof67 73 r66At73 (by decide) (by decide +kernel)

private noncomputable def r66At80 : List ℕ := r66Tables[2]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r66Proof80 : Stage 66 (1024221696-1) 80 r66At80 :=
  next_stage r66Proof73 80 r66At80 (by decide) (by decide +kernel)

private noncomputable def r66At132 : List ℕ := r66Tables[3]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r66Proof132 : Stage 66 (1024221696-1) 132 r66At132 :=
  next_stage r66Proof80 132 r66At132 (by decide) (by decide +kernel)

private noncomputable def r66Value : ℕ := readAt r66At132 66

private theorem r66Verified : Verified 1024221696 66 r66Value :=
  verified (by decide) (checked_at_end r66Proof132)

private noncomputable def marks1 : ℕ := mergedBits 1024221696 1 66 r1Value r66Value

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of0 : panel 32006928 marks1 0 = 16661931 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of1 : panel 32006928 marks1 4 = 16663037 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of2 : panel 32006928 marks1 8 = 16663550 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of3 : panel 32006928 marks1 12 = 16663208 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of4 : panel 32006928 marks1 16 = 16663083 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of5 : panel 32006928 marks1 20 = 16663559 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of6 : panel 32006928 marks1 24 = 16663652 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem part1Of7 : panel 32006928 marks1 28 = 16662879 := by decide +kernel

private theorem markings1 : pop 32006928 marks1 = 133304899 :=
  eightPanels 133304899 part1Of0 part1Of1 part1Of2 part1Of3
    part1Of4 part1Of5 part1Of6 part1Of7 (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem count82 : classCount 82 = 890916797 :=
  pair_class (m:=32006928) 890916797 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) r1Verified r66Verified dense66 markings1 (by decide)

end PrimeWindows

namespace PrimeWindows
open Columns121571

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def block67Tables : List (List ℕ) :=
  eval% suggest 66 (992439313+60668699-1) [65, 70]

private noncomputable def block67At65 : List ℕ := block67Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block67Proof65 : Stage 66 (992439313+60668699-1) 65 block67At65 :=
  by decide +kernel

private noncomputable def block67At70 : List ℕ := block67Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block67Proof70 : Stage 66 (992439313+60668699-1) 70 block67At70 :=
  next_stage block67Proof65 70 block67At70 (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem block67Filled : filled 76 66 992439313 60668699 = mask 60668699 :=
  final_dense (k:=66) (a:=992439313) (m:=60668699) block67Proof70 76
    (by decide) (by decide) (by decide +kernel)

private theorem dense67 : ∀ q, 1109034880 ≤ q → q ≤ 1417710523 → Reach 132 67 q := by
  have h := certify (by decide) (by decide +kernel) block67Filled
  exact tail h (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def wide2Tables : List (List DoubleRow) :=
  eval% suggestTwo 2 (1109034880-1) [94, 106, 115, 132]

private noncomputable def wide2At94 : List DoubleRow := wide2Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide2Proof94 : StageTwo 2 (1109034880-1) 94 wide2At94 :=
  by decide +kernel

private noncomputable def wide2At106 : List DoubleRow := wide2Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide2Proof106 : StageTwo 2 (1109034880-1) 106 wide2At106 :=
  stepTwo wide2Proof94 106 wide2At106 (by decide) (by decide +kernel)

private noncomputable def wide2At115 : List DoubleRow := wide2Tables[2]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide2Proof115 : StageTwo 2 (1109034880-1) 115 wide2At115 :=
  stepTwo wide2Proof106 115 wide2At115 (by decide) (by decide +kernel)

private noncomputable def wide2At132 : List DoubleRow := wide2Tables[3]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wide2Proof132 : StageTwo 2 (1109034880-1) 132 wide2At132 :=
  stepTwo wide2Proof115 132 wide2At132 (by decide) (by decide +kernel)

private noncomputable def wide2Value : DoubleRow := readTwo wide2At132 2

private theorem wide2Verified : GoodTwo 1109034880 2 wide2Value :=
  good_two (by decide) (by decide) (checkedTwo wide2Proof132)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private noncomputable def r67Tables : List (List ℕ) :=
  eval% suggest 67 (1109034880-1) [68, 74, 81, 132]

private noncomputable def r67At68 : List ℕ := r67Tables[0]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r67Proof68 : Stage 67 (1109034880-1) 68 r67At68 :=
  by decide +kernel

private noncomputable def r67At74 : List ℕ := r67Tables[1]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r67Proof74 : Stage 67 (1109034880-1) 74 r67At74 :=
  next_stage r67Proof68 74 r67At74 (by decide) (by decide +kernel)

private noncomputable def r67At81 : List ℕ := r67Tables[2]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r67Proof81 : Stage 67 (1109034880-1) 81 r67At81 :=
  next_stage r67Proof74 81 r67At81 (by decide) (by decide +kernel)

private noncomputable def r67At132 : List ℕ := r67Tables[3]?.getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem r67Proof132 : Stage 67 (1109034880-1) 132 r67At132 :=
  next_stage r67Proof81 132 r67At132 (by decide) (by decide +kernel)

private noncomputable def r67Value : ℕ := readAt r67At132 67

private theorem r67Verified : Verified 1109034880 67 r67Value :=
  verified (by decide) (checked_at_end r67Proof132)

private noncomputable def joint2 : DoubleRow := joinTwo 1109034880 2 67 wide2Value r67Value

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo0 : panel 22500000 joint2.1 0 = 746 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo1 : panel 22500000 joint2.1 4 = 746 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo2 : panel 22500000 joint2.1 8 = 766 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo3 : panel 22500000 joint2.1 12 = 751 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo4 : panel 22500000 joint2.1 16 = 768 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo5 : panel 22500000 joint2.1 20 = 750 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo6 : panel 22500000 joint2.1 24 = 747 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Lo7 : panel 22500000 joint2.1 28 = 762 := by decide +kernel

private theorem tally2Lo : pop 22500000 joint2.1 = 6036 :=
  eightPanels 6036 pick2Lo0 pick2Lo1 pick2Lo2 pick2Lo3
    pick2Lo4 pick2Lo5 pick2Lo6 pick2Lo7 (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi0 : panel 12157340 (upperPart 1109034880 joint2) 0 = 17891355 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi1 : panel 12157340 (upperPart 1109034880 joint2) 4 = 17891456 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi2 : panel 12157340 (upperPart 1109034880 joint2) 8 = 17892911 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi3 : panel 12157340 (upperPart 1109034880 joint2) 12 = 17892690 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi4 : panel 12157340 (upperPart 1109034880 joint2) 16 = 17892618 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi5 : panel 12157340 (upperPart 1109034880 joint2) 20 = 17892821 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi6 : panel 12157340 (upperPart 1109034880 joint2) 24 = 17891874 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem pick2Hi7 : panel 12157340 (upperPart 1109034880 joint2) 28 = 17891900 := by decide +kernel

private theorem tally2Hi : pop 12157340 (upperPart 1109034880 joint2) = 143137625 :=
  eightPanels 143137625 pick2Hi0 pick2Hi1 pick2Hi2 pick2Hi3
    pick2Hi4 pick2Hi5 pick2Hi6 pick2Hi7 (by decide)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem count83 : classCount 83 = 965891219 :=
  dual_count (m:=12157340) 965891219 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    wide2Verified r67Verified dense67 tally2Lo tally2Hi (by decide)

end PrimeWindows

namespace PrimeWindows

private theorem combine1 (f : ℕ → ℕ)
    (h81 : f 81 = 820736525)
    (h82 : f 82 = 890916797)
    (h83 : f 83 = 965891219)
    (h226 : f 226 = f 81 + 2)
    (h227 : f 227 = f 82 + 2)
    (h228 : f 228 = f 83 + 2) :
    (([81, 82, 83, 226, 227, 228] : List ℕ).map f).sum = 5355089088 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h81, h82, h83, h226, h227, h228, Nat.reduceAdd]

theorem band1 : (([81, 82, 83, 226, 227, 228] : List ℕ).map classCount).sum = 5355089088 :=
  combine1 classCount count81 count82 count83 PrimeFourthUniversal.pair81 PrimeFourthUniversal.pair82 PrimeFourthUniversal.pair83

end PrimeWindows

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H1 := by
  exact PrimeWindows.band1
