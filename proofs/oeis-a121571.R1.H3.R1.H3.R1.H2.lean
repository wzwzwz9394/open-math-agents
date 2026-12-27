import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1

-- Step oeis-a121571.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a121571.R1.H3.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H2 := let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card   f 153=749108

-- OEIS A121571 by T. D. Noe. LTS statement by @Dugongue.
-- The case split and the fixed-size row criterion are from @Oceanswave.
-- Sources and specific line numbers appear below.

/-!
For m = 240*q + 153 there are exactly three choices of cardinality and
offset. When q < 38 million, only eight primes above 5 can occur.
A masked sum down 32 columns counts exactly the marked bits of that row.
Above the cutoff, prove representation by translating the six- and
seven-prime rows. The lists of additional primes were found by a search.
Their primality, disjointness and coverage are all checked in this file.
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

namespace Quartic153
open Finset PrimeFourthRows PrimeFourthUniversal OMA.S_oeis_a121571

def small : List ℕ := [307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def core : List ℕ := [263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]

def Eight (t : ℕ) : Prop :=
  ∃ T ⊆ primes.toFinset, T.card = 8 ∧ ∑ p ∈ T, p^4/240 = t

theorem small_nd : small.Nodup := by decide +kernel
theorem core_nd : core.Nodup := by decide +kernel
theorem small_ok : small.toFinset = (Icc 7 309).filter Nat.Prime := by decide +kernel
theorem core_ok : core.toFinset = (Icc 7 263).filter Nat.Prime := by decide +kernel
theorem prime_eq : primes.toFinset = (Icc 7 763).filter Nat.Prime := by simp [primes]
theorem small_sub : small.toFinset ⊆ primes.toFinset := by
  rw [small_ok,prime_eq]
  exact filter_subset_filter _ (Icc_subset_Icc_right (by decide))

theorem options153 : options 153 = [(8,2),(56,0),(72,0)] := by decide +kernel

theorem eight_rep {q : ℕ} (b : q ≤ 1417710523) (lo : 2 ≤ q) (x : Eight (q-2)) :
    Rep (240*q+153) := by
  rw [option_rows (by decide) (by omega), options153]
  exact ⟨8,2,by simp,lo,
    (row_spec _ _ (Finset.sort_nodup _ _) 8 _ (by omega)).mpr x⟩

theorem low_count {T : Finset ℕ} (ht : T ⊆ primes.toFinset)
    (s : ∑ p ∈ T, p^4/240 < 38000000) : T.card < 56 := by
  have sub : T.filter (· < 200) ⊆ (Icc 7 199).filter Nat.Prime := by
    rw [prime_eq] at ht
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨h,hprime⟩ := mem_filter.mp (ht h)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1, by omega⟩,hprime⟩
  have bound : ((Icc 7 199).filter Nat.Prime).card = 43 := by decide +kernel
  have low := card_le_card sub
  have high : (T.filter (fun p => ¬p < 200)).card * 6000000 ≤ ∑ p ∈ T,p^4/240 := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (filter_subset _ _))
    intro p hp
    have h := (mem_filter.mp hp).2
    have := Nat.pow_le_pow_left (show 200 ≤ p by omega) 4
    omega
  have total := card_filter_add_card_filter_not (s := T) (· < 200)
  omega

theorem small_row {t : ℕ} (ht : t < 38000000) :
    Eight t ↔ (rows 37999999 small 8).testBit t = true := by
  rw [row_spec _ _ small_nd _ _ (by omega)]
  constructor
  · rintro ⟨T,hT,k,s⟩
    refine ⟨T,?_,k,s⟩
    rw [small_ok]
    rw [prime_eq] at hT
    intro p hp
    obtain ⟨ip,pr⟩ := mem_filter.mp (hT hp)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ip).1,?_⟩,pr⟩
    have e : p^4/240 ≤ ∑ u ∈ T,u^4/240 :=
      single_le_sum (fun (u : ℕ) _ => Nat.zero_le (u^4/240)) hp
    by_contra! h
    have := Nat.pow_le_pow_left (show 310 ≤ p by omega) 4
    omega
  · rintro ⟨T,hT,hk,he⟩
    exact ⟨T,hT.trans small_sub,hk,he⟩

theorem cutoff {q : ℕ} (smallq : q < 38000000) :
    Rep (240*q+153) ↔ ((rows 37999999 small 8) <<< 2).testBit q = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ←small_row (by omega)]
  refine ⟨?_,fun h => eight_rep (by omega) h.1 h.2⟩
  intro h
  rw [option_rows (by decide) (by omega), options153] at h
  obtain ⟨k,d,mem,le,hit⟩ := h
  obtain ⟨T,sub,card,total⟩ :=
    (row_spec _ _ (Finset.sort_nodup _ _) k _ (by omega)).mp hit
  have hk := low_count sub (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  have e : k=8 ∧ d=2 := by omega
  exact ⟨by omega,T,sub,by omega,by omega⟩

end Quartic153

/-!
Cover an interval by translating the rows for six or seven small primes.
A tile is a list of additional primes. It is enough to use the rows in one
direction here. Bits outside their certified range are explicitly erased.
-/
namespace Quartic153
open Finset PrimeFourthRows

def valid (ps : List ℕ) : Bool :=
  decide ps.Nodup && decide (ps.length ≤ 8) &&
    ps.all (fun p => decide (263 < p ∧ p ≤ 763 ∧ p.Prime))

def weight (ps : List ℕ) : ℕ := (ps.map fun p => p^4/240).sum
def cut (n : ℕ) : ℕ := (1 <<< n)-1

def translate (lo w x : ℕ) : ℕ :=
  if w ≤ lo then x >>> (lo-w) else x <<< (w-lo)

def tile (lo : ℕ) (ps : List ℕ) : ℕ :=
  translate lo (weight ps) (rows 37999999 core (8-ps.length) &&& cut 38000000)

def marks (lo : ℕ) (ts : List (List ℕ)) : ℕ :=
  ts.foldr (fun ps acc => tile lo ps ||| acc) 0

def Covered (lo hi : ℕ) : Prop := ∀ n : ℕ, lo ≤ n → n < hi → Eight n

lemma cut_bit (n i : ℕ) : (cut n).testBit i = true ↔ i < n := by
  simp [cut,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

lemma translate_hit {lo w x i : ℕ} (h : (translate lo w x).testBit i = true) :
    ∃ j, x.testBit j = true ∧ j + w = lo + i := by
  unfold translate at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨_,h,by omega⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_,h.2,by omega⟩

lemma tile_sound {lo i : ℕ} {ps : List ℕ} (ok : valid ps = true)
    (hit : (tile lo ps).testBit i = true) : Eight (lo + i) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨nd,sz⟩,big⟩ := ok
  obtain ⟨j,hj,e⟩ := translate_hit hit
  rw [Nat.testBit_and,Bool.and_eq_true,cut_bit] at hj
  obtain ⟨T,sub,num,tot⟩ := (row_spec _ _ core_nd _ _ (by omega)).mp hj.1
  rw [core_ok] at sub
  have apart : Disjoint T ps.toFinset := by
    rw [disjoint_left]
    intro p ht hp
    have hb := (big p (List.mem_toFinset.mp hp)).1
    have hs := (mem_Icc.mp (mem_filter.mp (sub ht)).1).2
    omega
  refine ⟨T ∪ ps.toFinset,?_,?_,?_⟩
  · rw [prime_eq]
    intro p hp
    rcases mem_union.mp hp with ht|hl
    · obtain ⟨mem,prime⟩ := mem_filter.mp (sub ht)
      obtain ⟨a,b⟩ := mem_Icc.mp mem
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,by omega⟩,prime⟩
    · obtain ⟨a,b,prime⟩ := big p (List.mem_toFinset.mp hl)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,prime⟩
  · rw [card_union_of_disjoint apart,num,List.toFinset_card_of_nodup nd]
    omega
  · rw [sum_union apart,tot,List.sum_toFinset _ nd]
    exact e

lemma marks_sound {lo i : ℕ} {ts : List (List ℕ)} (ok : ts.all valid = true)
    (hit : (marks lo ts).testBit i = true) : Eight (lo + i) := by
  induction ts with
  | nil => simp [marks] at hit
  | cons ps ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change (tile lo ps ||| marks lo ts).testBit i = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (tile_sound ok.1) (ih ok.2)

theorem band (lo hi : ℕ) (ts : List (List ℕ)) (ok : ts.all valid = true)
    (full : marks lo ts &&& cut (hi-lo) = cut (hi-lo)) : Covered lo hi := by
  intro n a b
  have bit := congrArg (fun x : ℕ => x.testBit (n-lo)) full
  change (marks lo ts &&& cut (hi-lo)).testBit (n-lo) = _ at bit
  have good : (cut (hi-lo)).testBit (n-lo) = true := (cut_bit _ _).mpr (by omega)
  rw [Nat.testBit_and,good,Bool.and_true] at bit
  simpa only [Nat.add_sub_of_le a] using marks_sound ok bit

theorem join {a b c : ℕ} (ab : Covered a b) (bc : Covered b c) : Covered a c := by
  intro n l u
  by_cases h : n < b
  · exact ab n l h
  · exact bc n (by omega) u

end Quartic153

namespace Quartic153

-- The same additional primes occur many times. Check the table once.
def primeMap : ℕ := 0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a0000000000000000000000000000000000000000000000000000000000000000000

set_option maxHeartbeats 1500000 in
theorem map_checked : ∀ i : Fin 764, primeMap.testBit i.val = true →
    263 < i.val ∧ i.val ≤ 763 ∧ i.val.Prime := by decide +kernel

def fast (ps : List ℕ) : Bool :=
  decide ps.Nodup && decide (ps.length ≤ 8) &&
    ps.all (fun p => decide (p < 764) && primeMap.testBit p)

theorem to_valid {ps : List ℕ} (h : fast ps = true) : valid ps = true := by
  simp only [fast,valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,fun p hp => map_checked ⟨p,(h.2 p hp).1⟩ (h.2 p hp).2⟩

theorem fastBand (a b : ℕ) (ts : List (List ℕ)) (ok : ts.all fast = true)
    (full : marks a ts &&& cut (b-a) = cut (b-a)) : Covered a b := by
  apply band a b ts _ full
  rw [List.all_eq_true] at ok ⊢
  exact fun ps h => to_valid (ok ps h)

end Quartic153

namespace Quartic153

def list1 : List (List ℕ) := [
    [353], [349], [347], [337], [331], [317], [313], [311],
    [307], [293], [283], [281], [277], [271], [269]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page1 : Covered 37999998 67999998 :=
  fastBand _ _ list1 (by decide +kernel) (by decide +kernel)

def list2 : List (List ℕ) := [
    [389], [383], [379], [373], [367], [359], [353], [349],
    [347], [337], [331], [317], [313]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page2 : Covered 67999998 97999998 :=
  fastBand _ _ list2 (by decide +kernel) (by decide +kernel)

def list3 : List (List ℕ) := [
    [409], [401], [397], [389], [383], [379], [373], [367],
    [359], [349, 353], [271, 397], [331, 367], [307, 379], [293, 383]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page3 : Covered 97999998 127999998 :=
  fastBand _ _ list3 (by decide +kernel) (by decide +kernel)

def list4 : List (List ℕ) := [
    [439], [433], [431], [421], [419], [409], [401], [397],
    [389], [349, 389], [281, 421], [347, 389], [311, 409], [277, 421], [359, 379], [283, 419],
    [281, 419], [307, 409], [331, 397], [269, 421], [349, 383], [353, 379], [359, 373], [317, 401],
    [349, 379], [313, 401], [293, 409], [311, 401], [347, 379], [317, 397], [331, 389], [353, 373],
    [359, 367], [307, 401], [313, 397], [337, 383], [283, 409], [281, 409], [311, 397], [349, 373],
    [277, 409], [347, 373], [307, 397], [353, 367], [337, 379], [331, 383], [271, 409], [293, 401],
    [317, 389], [347, 367], [313, 389], [283, 401], [281, 401], [307, 389], [277, 401], [317, 383],
    [349, 359], [283, 397], [271, 401], [313, 383], [307, 383], [349, 353], [331, 367]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page4 : Covered 127999998 157999998 :=
  fastBand _ _ list4 (by decide +kernel) (by decide +kernel)

def list5 : List (List ℕ) := [
    [457], [449], [443], [439], [433], [431], [421], [419],
    [313, 433], [317, 431], [359, 409], [293, 439], [311, 433], [383, 389], [277, 443], [337, 421],
    [373, 397], [313, 431], [307, 433], [367, 401], [271, 443], [269, 443], [337, 419], [283, 439],
    [379, 389], [353, 409], [331, 421], [307, 431], [367, 397], [293, 433], [317, 421], [359, 397],
    [277, 433], [317, 419], [337, 409], [271, 433], [269, 433], [317, 409], [331, 401], [337, 397],
    [281, 421]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page5 : Covered 157999998 187999998 :=
  fastBand _ _ list5 (by decide +kernel) (by decide +kernel)

def list6 : List (List ℕ) := [
    [467], [463], [461], [457], [449], [443], [439], [379, 421],
    [349, 439], [277, 463], [283, 461], [379, 419], [269, 463], [277, 461], [389, 409], [373, 421],
    [317, 449], [353, 433], [331, 443], [313, 449], [373, 419], [283, 457], [311, 449], [349, 433],
    [281, 457], [347, 433], [307, 449], [383, 409], [331, 439], [347, 431], [367, 419], [313, 443],
    [337, 433], [359, 421], [293, 449], [311, 443], [359, 419], [337, 431], [307, 443], [373, 409],
    [317, 439], [331, 433], [283, 449], [353, 421], [313, 439], [277, 449], [331, 431], [311, 439],
    [379, 401], [383, 397], [353, 419], [349, 421], [367, 409], [271, 449], [307, 439], [347, 421],
    [293, 443], [269, 449], [349, 419], [379, 397], [347, 419], [317, 433], [373, 401], [283, 443],
    [313, 433], [281, 443], [317, 431], [359, 409], [293, 439], [311, 433], [383, 389]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page6 : Covered 187999998 217999998 :=
  fastBand _ _ list6 (by decide +kernel) (by decide +kernel)

def list7 : List (List ℕ) := [
    [491], [487], [479], [467], [463], [461], [457], [409, 421],
    [397, 431], [379, 443], [353, 457], [283, 479], [281, 479], [337, 463], [409, 419], [367, 449],
    [383, 439], [277, 479], [349, 457], [347, 457], [337, 461], [389, 433], [271, 479], [331, 463],
    [269, 479], [373, 443], [379, 439], [317, 467], [389, 431], [401, 421], [359, 449], [331, 461],
    [313, 467], [311, 467], [401, 419], [383, 433], [367, 443], [337, 457], [373, 439], [307, 467],
    [397, 421], [353, 449], [317, 463], [383, 431], [379, 433], [397, 419], [331, 457], [313, 463],
    [349, 449], [311, 463], [367, 439], [317, 461], [347, 449], [379, 431], [359, 443], [293, 467],
    [307, 463], [313, 461], [311, 461], [373, 433], [389, 421], [307, 461], [353, 443], [283, 467],
    [373, 431], [401, 409], [281, 467], [359, 439], [389, 419], [317, 457], [337, 449], [277, 467],
    [349, 443], [293, 463], [367, 433], [313, 457], [347, 443], [311, 457], [271, 467], [383, 421],
    [397, 409], [269, 467], [353, 439], [367, 431], [331, 449], [293, 461], [307, 457], [283, 463],
    [383, 419], [281, 463], [379, 421], [349, 439], [277, 463], [347, 439], [379, 419]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page7 : Covered 217999998 247999998 :=
  fastBand _ _ list7 (by decide +kernel) (by decide +kernel)

def list8 : List (List ℕ) := [
    [503], [499], [491], [487], [479], [383, 461], [379, 463], [421, 433],
    [389, 457], [401, 449], [409, 443], [317, 487], [419, 433], [421, 431], [313, 487], [379, 461],
    [367, 467], [311, 487], [337, 479], [293, 491], [397, 449], [419, 431], [373, 463], [383, 457],
    [307, 487], [409, 439], [331, 479], [283, 491], [373, 461], [401, 443], [281, 491], [379, 457],
    [359, 467], [367, 463], [277, 491], [293, 487], [389, 449], [271, 491], [269, 491], [397, 443],
    [367, 461], [409, 433], [353, 467], [401, 439], [373, 457], [317, 479], [283, 487], [359, 463],
    [409, 431], [281, 487], [349, 467], [313, 479], [419, 421], [383, 449], [277, 487], [347, 467],
    [311, 479], [397, 439], [359, 461], [367, 457], [271, 487], [307, 479], [269, 487], [353, 463],
    [389, 443], [379, 449], [401, 433], [349, 463], [353, 461], [337, 467], [347, 463], [401, 431],
    [359, 457], [389, 439], [383, 443], [293, 479], [349, 461], [373, 449], [397, 433], [347, 461],
    [331, 467], [409, 421], [397, 431], [379, 443], [353, 457], [283, 479], [281, 479], [337, 463],
    [409, 419], [367, 449], [383, 439], [277, 479], [349, 457], [347, 457], [389, 433], [271, 479],
    [331, 463], [269, 479]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page8 : Covered 247999998 277999998 :=
  fastBand _ _ list8 (by decide +kernel) (by decide +kernel)

def list9 : List (List ℕ) := [
    [521], [509], [503], [499], [491], [433, 443], [353, 491], [313, 503],
    [283, 509], [401, 467], [311, 503], [281, 509], [379, 479], [409, 461], [431, 443], [277, 509],
    [349, 491], [307, 503], [359, 487], [347, 491], [271, 509], [397, 467], [269, 509], [433, 439],
    [317, 499], [421, 449], [373, 479], [401, 463], [353, 487], [431, 439], [409, 457], [313, 499],
    [419, 449], [293, 503], [311, 499], [349, 487], [401, 461], [337, 491], [307, 499], [397, 463],
    [367, 479], [347, 487], [389, 467], [283, 503], [281, 503], [331, 491], [397, 461], [421, 443],
    [277, 503], [431, 433], [401, 457], [271, 503], [293, 499], [419, 443], [359, 479], [269, 503],
    [337, 487], [383, 467], [389, 463], [409, 449], [421, 439], [397, 457], [283, 499], [331, 487],
    [281, 499], [317, 491], [379, 467], [353, 479], [389, 461], [419, 439], [277, 499], [313, 491],
    [349, 479], [311, 491], [383, 463], [271, 499], [269, 499], [347, 479], [307, 491], [373, 467],
    [383, 461], [379, 463], [421, 433], [389, 457], [401, 449], [409, 443], [317, 487], [419, 433],
    [421, 431], [313, 487], [379, 461], [367, 467], [311, 487], [337, 479], [293, 491], [397, 449],
    [419, 431], [373, 463], [331, 479], [281, 491]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page9 : Covered 277999998 307999998 :=
  fastBand _ _ list9 (by decide +kernel) (by decide +kernel)

def list10 : List (List ℕ) := [
    [523], [521], [509], [433, 463], [397, 487], [281, 523], [293, 521], [389, 491],
    [439, 457], [277, 523], [409, 479], [359, 503], [431, 463], [433, 461], [271, 523], [367, 499],
    [283, 521], [269, 523], [337, 509], [281, 521], [431, 461], [383, 491], [277, 521], [353, 503],
    [443, 449], [389, 487], [331, 509], [271, 521], [421, 467], [269, 521], [349, 503], [433, 457],
    [379, 491], [359, 499], [347, 503], [401, 479], [419, 467], [431, 457], [439, 449], [383, 487],
    [353, 499], [397, 479], [373, 491], [421, 463], [317, 509], [337, 503], [379, 487], [349, 499],
    [419, 463], [313, 509], [421, 461], [347, 499], [311, 509], [367, 491], [331, 503], [307, 509],
    [419, 461], [433, 449], [439, 443], [373, 487], [409, 467], [389, 479], [431, 449], [421, 457],
    [337, 499], [359, 491], [293, 509], [419, 457], [367, 487], [383, 479], [317, 503], [331, 499],
    [409, 463], [433, 443], [353, 491], [313, 503], [283, 509], [401, 467], [311, 503], [281, 509],
    [379, 479], [409, 461], [431, 443], [277, 509], [349, 491], [307, 503], [359, 487], [347, 491],
    [271, 509], [397, 467], [269, 509], [433, 439], [317, 499], [421, 449], [373, 479], [401, 463],
    [353, 487], [409, 457], [293, 503], [307, 499]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page10 : Covered 307999998 337999998 :=
  fastBand _ _ list10 (by decide +kernel) (by decide +kernel)

def list11 : List (List ℕ) := [
    [541], [523], [521], [449, 467], [347, 521], [401, 499], [433, 479], [379, 509],
    [337, 523], [421, 487], [431, 479], [419, 487], [389, 503], [397, 499], [331, 523], [449, 463],
    [337, 521], [373, 509], [409, 491], [443, 467], [449, 461], [331, 521], [383, 503], [367, 509],
    [317, 523], [389, 499], [439, 467], [379, 503], [443, 463], [313, 523], [449, 457], [409, 487],
    [311, 523], [421, 479], [401, 491], [317, 521], [359, 509], [307, 523], [443, 461], [383, 499],
    [419, 479], [373, 503], [313, 521], [439, 463], [311, 521], [397, 491], [433, 467], [353, 509],
    [379, 499], [307, 521], [439, 461], [293, 523], [367, 503], [443, 457], [401, 487], [431, 467],
    [349, 509], [347, 509], [373, 499], [283, 523], [433, 463], [397, 487], [281, 523], [293, 521],
    [389, 491], [439, 457], [277, 523], [409, 479], [359, 503], [431, 463], [433, 461], [271, 523],
    [367, 499], [283, 521], [269, 523], [337, 509], [281, 521], [431, 461], [383, 491], [277, 521],
    [353, 503], [389, 487], [331, 509], [421, 467]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page11 : Covered 337999998 367999998 :=
  fastBand _ _ list11 (by decide +kernel) (by decide +kernel)

def list12 : List (List ℕ) := [
    [547], [541], [379, 523], [421, 503], [277, 547], [439, 491], [313, 541], [383, 521],
    [409, 509], [311, 541], [271, 547], [419, 503], [443, 487], [269, 547], [307, 541], [379, 521],
    [373, 523], [463, 467], [421, 499], [439, 487], [449, 479], [433, 491], [373, 521], [293, 541],
    [401, 509], [367, 523], [419, 499], [461, 467], [431, 491], [283, 541], [409, 503], [397, 509],
    [281, 541], [367, 521], [277, 541], [359, 523], [433, 487], [457, 467], [443, 479], [461, 463],
    [271, 541], [269, 541], [431, 487], [353, 523], [359, 521], [389, 509], [409, 499], [401, 503],
    [439, 479], [349, 523], [457, 463], [421, 491], [347, 523], [353, 521], [419, 491], [397, 503],
    [457, 461], [383, 509], [349, 521], [449, 467], [347, 521], [401, 499], [433, 479], [379, 509],
    [337, 523], [421, 487], [431, 479], [419, 487], [389, 503], [397, 499], [331, 523], [449, 463],
    [337, 521], [373, 509], [409, 491], [443, 467], [449, 461], [331, 521], [383, 503], [367, 509],
    [317, 523], [389, 499], [439, 467], [379, 503], [443, 463], [449, 457], [311, 523]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page12 : Covered 367999998 397999998 :=
  fastBand _ _ list12 (by decide +kernel) (by decide +kernel)

def list13 : List (List ℕ) := [
    [563], [557], [547], [283, 557], [449, 499], [443, 503], [281, 557], [337, 547],
    [433, 509], [359, 541], [463, 487], [277, 557], [457, 491], [409, 521], [271, 557], [431, 509],
    [331, 547], [269, 557], [461, 487], [353, 541], [439, 503], [401, 523], [443, 499], [349, 541],
    [467, 479], [347, 541], [457, 487], [397, 523], [317, 547], [401, 521], [433, 503], [439, 499],
    [313, 547], [311, 547], [449, 491], [463, 479], [337, 541], [421, 509], [397, 521], [431, 503],
    [307, 547], [419, 509], [461, 479], [389, 523], [331, 541], [433, 499], [293, 547], [449, 487],
    [443, 491], [389, 521], [431, 499], [383, 523], [457, 479], [283, 547], [281, 547], [317, 541],
    [379, 523], [421, 503], [277, 547], [439, 491], [313, 541], [383, 521], [409, 509], [311, 541],
    [271, 547], [419, 503], [443, 487], [269, 547], [307, 541], [379, 521], [373, 523], [463, 467],
    [421, 499], [439, 487], [449, 479], [433, 491], [373, 521], [293, 541], [401, 509], [367, 523],
    [419, 499], [461, 467], [431, 491], [283, 541]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page13 : Covered 397999998 427999998 :=
  fastBand _ _ list13 (by decide +kernel) (by decide +kernel)

def list14 : List (List ℕ) := [
    [571], [569], [563], [557], [311, 563], [467, 499], [307, 563], [431, 523],
    [461, 503], [337, 557], [479, 487], [373, 547], [433, 521], [389, 541], [331, 557], [431, 521],
    [463, 499], [293, 563], [449, 509], [367, 547], [457, 503], [383, 541], [461, 499], [283, 563],
    [281, 563], [277, 563], [317, 557], [379, 541], [421, 523], [359, 547], [271, 563], [313, 557],
    [269, 563], [467, 491], [419, 523], [443, 509], [457, 499], [311, 557], [307, 557], [421, 521],
    [353, 547], [373, 541], [449, 503], [419, 521], [349, 547], [439, 509], [463, 491], [347, 547],
    [467, 487], [367, 541], [293, 557], [461, 491], [409, 523], [283, 557], [449, 499], [443, 503],
    [281, 557], [337, 547], [433, 509], [359, 541], [463, 487], [277, 557], [457, 491], [409, 521],
    [271, 557], [431, 509], [331, 547], [269, 557], [461, 487], [353, 541], [439, 503], [401, 523],
    [443, 499], [349, 541], [467, 479], [347, 541]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page14 : Covered 427999998 457999998 :=
  fastBand _ _ list14 (by decide +kernel) (by decide +kernel)

def list15 : List (List ℕ) := [
    [577], [571], [569], [359, 563], [281, 577], [421, 541], [379, 557], [331, 569],
    [277, 577], [479, 503], [419, 541], [317, 571], [271, 577], [269, 577], [353, 563], [313, 571],
    [311, 571], [373, 557], [449, 523], [401, 547], [349, 563], [307, 571], [347, 563], [317, 569],
    [467, 509], [479, 499], [313, 569], [367, 557], [487, 491], [397, 547], [449, 521], [311, 569],
    [307, 569], [293, 571], [409, 541], [337, 563], [443, 523], [463, 509], [359, 557], [283, 571],
    [281, 571], [331, 563], [389, 547], [461, 509], [443, 521], [293, 569], [277, 571], [439, 523],
    [353, 557], [271, 571], [467, 503], [269, 571], [401, 541], [283, 569], [349, 557], [281, 569],
    [383, 547], [439, 521], [479, 491], [347, 557], [457, 509], [277, 569], [317, 563], [397, 541],
    [271, 569], [379, 547], [313, 563], [269, 569], [433, 523], [463, 503], [311, 563], [467, 499],
    [307, 563], [431, 523], [461, 503], [337, 557], [479, 487], [373, 547], [433, 521], [389, 541],
    [331, 557], [431, 521], [463, 499], [293, 563], [449, 509], [367, 547], [457, 503], [383, 541],
    [461, 499]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page15 : Covered 457999998 487999998 :=
  fastBand _ _ list15 (by decide +kernel) (by decide +kernel)

def list16 : List (List ℕ) := [
    [593], [587], [577], [409, 557], [373, 569], [443, 541], [271, 587], [431, 547],
    [269, 587], [337, 577], [487, 509], [389, 563], [367, 569], [359, 571], [331, 577], [439, 541],
    [467, 523], [491, 503], [401, 557], [383, 563], [353, 571], [359, 569], [467, 521], [349, 571],
    [379, 563], [397, 557], [421, 547], [317, 577], [433, 541], [347, 571], [463, 523], [313, 577],
    [353, 569], [419, 547], [487, 503], [311, 577], [431, 541], [491, 499], [461, 523], [373, 563],
    [479, 509], [307, 577], [349, 569], [463, 521], [347, 569], [337, 571], [389, 557], [461, 521],
    [367, 563], [457, 523], [331, 571], [487, 499], [293, 577], [383, 557], [337, 569], [409, 547],
    [457, 521], [283, 577], [359, 563], [281, 577], [421, 541], [379, 557], [331, 569], [277, 577],
    [479, 503], [419, 541], [317, 571], [271, 577], [269, 577], [353, 563], [313, 571], [311, 571],
    [373, 557], [449, 523], [401, 547], [349, 563], [307, 571], [347, 563], [317, 569], [467, 509],
    [479, 499], [313, 569], [367, 557], [487, 491], [449, 521], [307, 569], [293, 571], [409, 541]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page16 : Covered 487999998 517999998 :=
  fastBand _ _ list16 (by decide +kernel) (by decide +kernel)

def list17 : List (List ℕ) := [
    [601], [599], [593], [587], [379, 577], [433, 557], [419, 563], [397, 571],
    [503, 509], [487, 523], [293, 593], [461, 541], [431, 557], [331, 587], [401, 569], [373, 577],
    [449, 547], [283, 593], [487, 521], [281, 593], [397, 569], [277, 593], [457, 541], [389, 571],
    [499, 509], [271, 593], [367, 577], [269, 593], [317, 587], [409, 563], [313, 587], [311, 587],
    [443, 547], [383, 571], [389, 569], [421, 557], [307, 587], [479, 523], [359, 577], [419, 557],
    [379, 571], [439, 547], [353, 577], [383, 569], [401, 563], [479, 521], [449, 541], [293, 587],
    [499, 503], [349, 577], [373, 571], [379, 569], [347, 577], [397, 563], [491, 509], [283, 587],
    [281, 587], [433, 547], [277, 587], [367, 571], [409, 557], [373, 569], [443, 541], [271, 587],
    [431, 547], [269, 587], [337, 577], [487, 509], [389, 563], [367, 569], [359, 571], [331, 577],
    [439, 541], [467, 523], [491, 503], [401, 557], [383, 563], [353, 571], [359, 569], [467, 521],
    [349, 571], [379, 563], [421, 547], [317, 577], [347, 571]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page17 : Covered 517999998 547999998 :=
  fastBand _ _ list17 (by decide +kernel) (by decide +kernel)

def list18 : List (List ℕ) := [
    [607], [601], [599], [593], [349, 593], [313, 599], [479, 541], [347, 593],
    [311, 599], [373, 587], [293, 601], [421, 571], [503, 521], [307, 599], [439, 563], [419, 571],
    [467, 547], [449, 557], [283, 601], [367, 587], [499, 523], [281, 601], [401, 577], [337, 593],
    [277, 601], [421, 569], [293, 599], [271, 601], [269, 601], [397, 577], [499, 521], [331, 593],
    [419, 569], [433, 563], [463, 547], [359, 587], [283, 599], [431, 563], [281, 599], [443, 557],
    [461, 547], [277, 599], [409, 571], [353, 587], [271, 599], [269, 599], [317, 593], [389, 577],
    [349, 587], [439, 557], [313, 593], [347, 587], [467, 541], [457, 547], [311, 593], [491, 523],
    [409, 569], [307, 593], [383, 577], [401, 571], [421, 563], [491, 521], [337, 587], [463, 541],
    [379, 577], [433, 557], [419, 563], [397, 571], [503, 509], [487, 523], [293, 593], [461, 541],
    [431, 557], [331, 587], [401, 569], [373, 577], [449, 547], [283, 593], [487, 521], [281, 593],
    [397, 569], [277, 593], [457, 541], [389, 571], [409, 563], [311, 587]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page18 : Covered 547999998 577999998 :=
  fastBand _ _ list18 (by decide +kernel) (by decide +kernel)

def list19 : List (List ℕ) := [
    [617], [613], [607], [601], [317, 607], [487, 547], [461, 563], [449, 569],
    [313, 607], [431, 577], [359, 599], [349, 601], [383, 593], [311, 607], [347, 601], [443, 571],
    [307, 607], [401, 587], [379, 593], [353, 599], [457, 563], [467, 557], [491, 541], [349, 599],
    [397, 587], [439, 571], [337, 601], [443, 569], [347, 599], [293, 607], [373, 593], [331, 601],
    [421, 577], [463, 557], [479, 547], [283, 607], [281, 607], [439, 569], [509, 523], [487, 541],
    [367, 593], [419, 577], [277, 607], [337, 599], [389, 587], [433, 571], [461, 557], [271, 607],
    [449, 563], [269, 607], [431, 571], [509, 521], [331, 599], [317, 601], [359, 593], [383, 587],
    [313, 601], [433, 569], [457, 557], [311, 601], [379, 587], [307, 601], [431, 569], [353, 593],
    [443, 563], [317, 599], [503, 523], [409, 577], [349, 593], [313, 599], [479, 541], [347, 593],
    [311, 599], [373, 587], [293, 601], [421, 571], [503, 521], [307, 599], [439, 563], [419, 571],
    [467, 547], [449, 557], [283, 601], [367, 587], [499, 523], [281, 601], [401, 577], [421, 569],
    [269, 601], [397, 577]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page19 : Covered 577999998 607999998 :=
  fastBand _ _ list19 (by decide +kernel) (by decide +kernel)

def list20 : List (List ℕ) := [
    [619], [617], [613], [479, 563], [281, 619], [509, 541], [277, 619], [487, 557],
    [467, 569], [359, 607], [293, 617], [463, 571], [271, 619], [269, 619], [383, 601], [409, 593],
    [389, 599], [499, 547], [449, 577], [461, 571], [283, 617], [317, 613], [353, 607], [281, 617],
    [379, 601], [277, 617], [313, 613], [463, 569], [349, 607], [311, 613], [271, 617], [383, 599],
    [347, 607], [269, 617], [421, 587], [307, 613], [461, 569], [457, 571], [373, 601], [503, 541],
    [419, 587], [401, 593], [379, 599], [443, 577], [479, 557], [337, 607], [367, 601], [293, 613],
    [521, 523], [397, 593], [457, 569], [373, 599], [467, 563], [439, 577], [331, 607], [499, 541],
    [491, 547], [283, 613], [281, 613], [277, 613], [359, 601], [449, 571], [367, 599], [409, 587],
    [271, 613], [389, 593], [269, 613], [463, 563], [433, 577], [353, 601], [317, 607], [487, 547],
    [461, 563], [449, 569], [313, 607], [431, 577], [359, 599], [349, 601], [383, 593], [311, 607],
    [347, 601], [443, 571], [307, 607], [401, 587], [379, 593], [353, 599], [457, 563], [467, 557],
    [491, 541], [349, 599], [439, 571], [337, 601], [443, 569], [347, 599]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page20 : Covered 607999998 637999998 :=
  fastBand _ _ list20 (by decide +kernel) (by decide +kernel)

def list21 : List (List ℕ) := [
    [631], [619], [617], [503, 557], [421, 599], [349, 617], [337, 619], [419, 599],
    [347, 617], [449, 587], [367, 613], [521, 541], [479, 571], [331, 619], [433, 593], [389, 607],
    [491, 563], [409, 601], [467, 577], [499, 557], [431, 593], [337, 617], [359, 613], [479, 569],
    [383, 607], [443, 587], [331, 617], [317, 619], [463, 577], [353, 613], [409, 599], [487, 563],
    [509, 547], [313, 619], [379, 607], [401, 601], [311, 619], [349, 613], [461, 577], [439, 587],
    [347, 613], [307, 619], [397, 601], [373, 607], [421, 593], [317, 617], [401, 599], [313, 617],
    [419, 593], [457, 577], [491, 557], [311, 617], [293, 619], [337, 613], [367, 607], [433, 587],
    [467, 571], [307, 617], [397, 599], [503, 547], [389, 601], [431, 587], [283, 619], [331, 613],
    [479, 563], [281, 619], [509, 541], [277, 619], [487, 557], [467, 569], [359, 607], [293, 617],
    [463, 571], [271, 619], [269, 619], [383, 601], [409, 593], [389, 599], [499, 547], [449, 577],
    [461, 571], [283, 617], [317, 613], [353, 607], [281, 617], [379, 601], [313, 613]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page21 : Covered 637999998 667999998 :=
  fastBand _ _ list21 (by decide +kernel) (by decide +kernel)

def list22 : List (List ℕ) := [
    [631], [379, 619], [307, 631], [457, 593], [443, 599], [421, 607], [487, 577], [401, 613],
    [499, 569], [419, 607], [383, 617], [467, 587], [373, 619], [397, 613], [293, 631], [439, 599],
    [433, 601], [379, 617], [431, 601], [367, 619], [283, 631], [281, 631], [463, 587], [503, 563],
    [491, 571], [277, 631], [523, 547], [449, 593], [373, 617], [389, 613], [271, 631], [461, 587],
    [433, 599], [269, 631], [409, 607], [479, 577], [359, 619], [509, 557], [431, 599], [521, 547],
    [367, 617], [491, 569], [383, 613], [487, 571], [499, 563], [457, 587], [353, 619], [443, 593],
    [421, 601], [379, 613], [349, 619], [401, 607], [359, 617], [347, 619], [419, 601], [487, 569],
    [439, 593], [397, 607], [373, 613], [523, 541], [353, 617], [503, 557], [421, 599], [349, 617],
    [337, 619], [419, 599], [347, 617], [449, 587], [367, 613], [521, 541], [479, 571], [331, 619],
    [433, 593], [389, 607], [491, 563], [409, 601], [467, 577], [499, 557], [431, 593], [337, 617],
    [359, 613], [479, 569], [383, 607], [443, 587], [331, 617], [317, 619], [353, 613], [409, 599]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page22 : Covered 667999998 697999998 :=
  fastBand _ _ list22 (by decide +kernel) (by decide +kernel)

def list23 : List (List ℕ) := [
    [643], [641], [631], [277, 641], [463, 599], [443, 607], [271, 641], [521, 563],
    [457, 601], [353, 631], [269, 641], [461, 599], [509, 571], [349, 631], [347, 631], [409, 617],
    [439, 607], [499, 577], [401, 619], [421, 613], [457, 599], [419, 613], [509, 569], [397, 619],
    [337, 631], [479, 587], [467, 593], [449, 601], [523, 557], [433, 607], [401, 617], [331, 631],
    [503, 571], [431, 607], [521, 557], [397, 617], [389, 619], [463, 593], [449, 599], [409, 613],
    [443, 601], [491, 577], [503, 569], [461, 593], [317, 631], [383, 619], [499, 571], [313, 631],
    [311, 631], [389, 617], [439, 601], [509, 563], [379, 619], [307, 631], [457, 593], [443, 599],
    [421, 607], [487, 577], [401, 613], [499, 569], [419, 607], [383, 617], [467, 587], [373, 619],
    [397, 613], [293, 631], [439, 599], [433, 601], [379, 617], [431, 601], [367, 619], [283, 631],
    [281, 631], [463, 587], [503, 563], [491, 571], [277, 631], [523, 547], [449, 593], [373, 617],
    [389, 613], [271, 631], [461, 587], [433, 599], [409, 607]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page23 : Covered 697999998 727999998 :=
  fastBand _ _ list23 (by decide +kernel) (by decide +kernel)

def list24 : List (List ℕ) := [
    [653], [647], [643], [641], [541, 557], [449, 613], [491, 593], [337, 641],
    [463, 607], [283, 647], [281, 647], [389, 631], [479, 599], [431, 619], [523, 571], [277, 647],
    [317, 643], [461, 607], [331, 641], [499, 587], [271, 647], [313, 643], [269, 647], [311, 643],
    [433, 617], [383, 631], [521, 571], [487, 593], [307, 643], [443, 613], [523, 569], [431, 617],
    [457, 607], [379, 631], [317, 641], [521, 569], [313, 641], [439, 613], [293, 643], [421, 619],
    [311, 641], [467, 601], [509, 577], [373, 631], [307, 641], [419, 619], [283, 643], [281, 643],
    [491, 587], [277, 643], [367, 631], [463, 601], [449, 607], [433, 613], [421, 617], [271, 643],
    [467, 599], [479, 593], [293, 641], [269, 643], [419, 617], [431, 613], [461, 601], [523, 563],
    [283, 641], [541, 547], [359, 631], [281, 641], [487, 587], [503, 577], [409, 619], [277, 641],
    [463, 599], [443, 607], [271, 641], [521, 563], [457, 601], [353, 631], [269, 641], [461, 599],
    [509, 571], [349, 631], [347, 631], [409, 617], [439, 607], [499, 577], [401, 619], [421, 613],
    [457, 599]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page24 : Covered 727999998 757999998 :=
  fastBand _ _ list24 (by decide +kernel) (by decide +kernel)

def list25 : List (List ℕ) := [
    [659], [653], [647], [367, 643], [467, 613], [491, 601], [457, 617], [479, 607],
    [283, 653], [373, 641], [337, 647], [281, 653], [277, 653], [503, 593], [359, 643], [449, 619],
    [331, 647], [271, 653], [463, 613], [269, 653], [367, 641], [491, 599], [487, 601], [409, 631],
    [353, 643], [461, 613], [541, 563], [509, 587], [547, 557], [349, 643], [523, 577], [499, 593],
    [449, 617], [347, 643], [359, 641], [317, 647], [443, 619], [487, 599], [313, 647], [457, 613],
    [311, 647], [521, 577], [401, 631], [353, 641], [307, 647], [439, 619], [337, 643], [349, 641],
    [443, 617], [397, 631], [347, 641], [467, 607], [479, 601], [331, 643], [503, 587], [293, 647],
    [439, 617], [433, 619], [541, 557], [449, 613], [491, 593], [337, 641], [463, 607], [283, 647],
    [281, 647], [389, 631], [479, 599], [431, 619], [523, 571], [277, 647], [317, 643], [461, 607],
    [331, 641], [499, 587], [271, 647], [313, 643], [269, 647], [311, 643], [433, 617], [383, 631],
    [521, 571], [487, 593], [307, 643], [443, 613], [523, 569], [431, 617], [457, 607], [313, 641],
    [311, 641]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page25 : Covered 757999998 787999998 :=
  fastBand _ _ list25 (by decide +kernel) (by decide +kernel)

def list26 : List (List ℕ) := [
    [661], [659], [653], [271, 661], [269, 661], [293, 659], [379, 647], [509, 599],
    [547, 571], [397, 643], [439, 631], [283, 659], [281, 659], [337, 653], [401, 641], [373, 647],
    [277, 659], [503, 601], [467, 619], [547, 569], [271, 659], [491, 607], [479, 613], [389, 643],
    [269, 659], [331, 653], [433, 631], [397, 641], [523, 587], [367, 647], [431, 631], [463, 619],
    [503, 599], [467, 617], [499, 601], [383, 643], [521, 587], [487, 607], [461, 619], [541, 571],
    [317, 653], [359, 647], [389, 641], [379, 643], [313, 653], [311, 653], [463, 617], [509, 593],
    [353, 647], [499, 599], [307, 653], [541, 569], [457, 619], [383, 641], [373, 643], [461, 617],
    [349, 647], [547, 563], [421, 631], [347, 647], [379, 641], [419, 631], [293, 653], [367, 643],
    [467, 613], [491, 601], [457, 617], [479, 607], [283, 653], [373, 641], [337, 647], [281, 653],
    [277, 653], [503, 593], [359, 643], [449, 619], [331, 647], [271, 653], [463, 613], [269, 653],
    [367, 641], [491, 599], [487, 601], [409, 631], [353, 643], [509, 587], [547, 557], [349, 643],
    [523, 577], [317, 647], [487, 599]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page26 : Covered 787999998 817999998 :=
  fastBand _ _ list26 (by decide +kernel) (by decide +kernel)

def list27 : List (List ℕ) := [
    [661], [659], [349, 659], [383, 653], [431, 641], [409, 647], [499, 613], [347, 659],
    [487, 619], [491, 617], [331, 661], [509, 607], [557, 571], [379, 653], [521, 599], [421, 643],
    [457, 631], [419, 643], [337, 659], [373, 653], [487, 617], [401, 647], [557, 569], [317, 661],
    [331, 659], [313, 661], [547, 577], [311, 661], [421, 641], [397, 647], [367, 653], [307, 661],
    [503, 607], [419, 641], [479, 619], [491, 613], [449, 631], [409, 643], [317, 659], [523, 593],
    [359, 653], [293, 661], [313, 659], [389, 647], [311, 659], [499, 607], [509, 601], [479, 617],
    [307, 659], [487, 613], [353, 653], [521, 593], [283, 661], [281, 661], [443, 631], [409, 641],
    [401, 643], [277, 661], [383, 647], [557, 563], [349, 653], [541, 577], [347, 653], [271, 661],
    [269, 661], [293, 659], [379, 647], [509, 599], [547, 571], [397, 643], [439, 631], [283, 659],
    [281, 659], [337, 653], [401, 641], [373, 647], [277, 659], [503, 601], [467, 619], [547, 569],
    [271, 659], [479, 613]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page27 : Covered 817999998 847999998 :=
  fastBand _ _ list27 (by decide +kernel) (by decide +kernel)

def list28 : List (List ℕ) := [
    [677], [673], [523, 607], [271, 673], [433, 647], [269, 673], [373, 661], [383, 659],
    [409, 653], [431, 647], [449, 641], [443, 643], [521, 607], [541, 593], [379, 659], [367, 661],
    [503, 617], [499, 619], [509, 613], [547, 587], [439, 643], [373, 659], [401, 653], [359, 661],
    [443, 641], [557, 577], [499, 617], [563, 571], [367, 659], [397, 653], [421, 647], [353, 661],
    [467, 631], [433, 643], [419, 647], [439, 641], [349, 661], [431, 643], [347, 661], [563, 569],
    [523, 601], [503, 613], [359, 659], [491, 619], [389, 653], [463, 631], [541, 587], [521, 601],
    [353, 659], [433, 641], [337, 661], [461, 631], [523, 599], [349, 659], [383, 653], [431, 641],
    [409, 647], [499, 613], [347, 659], [487, 619], [491, 617], [331, 661], [509, 607], [557, 571],
    [379, 653], [521, 599], [421, 643], [457, 631], [419, 643], [337, 659], [373, 653], [487, 617],
    [401, 647], [557, 569], [317, 661], [331, 659], [313, 661], [547, 577], [311, 661], [421, 641],
    [397, 647], [367, 653], [307, 661], [503, 607], [419, 641], [479, 619], [491, 613], [313, 659]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page28 : Covered 847999998 877999998 :=
  fastBand _ _ list28 (by decide +kernel) (by decide +kernel)

def list29 : List (List ℕ) := [
    [683], [677], [673], [293, 677], [331, 673], [571, 577], [433, 653], [463, 643],
    [401, 661], [491, 631], [409, 659], [283, 677], [467, 641], [431, 653], [281, 677], [541, 601],
    [461, 643], [523, 613], [277, 677], [449, 647], [397, 661], [569, 577], [271, 677], [269, 677],
    [317, 673], [557, 587], [521, 613], [487, 631], [463, 641], [313, 673], [457, 643], [311, 673],
    [401, 659], [541, 599], [307, 673], [461, 641], [509, 619], [389, 661], [443, 647], [397, 659],
    [421, 653], [547, 593], [419, 653], [293, 673], [457, 641], [383, 661], [439, 647], [509, 617],
    [449, 643], [283, 673], [379, 661], [389, 659], [281, 673], [563, 577], [479, 631], [569, 571],
    [277, 673], [503, 619], [523, 607], [271, 673], [433, 647], [269, 673], [373, 661], [383, 659],
    [409, 653], [431, 647], [449, 641], [443, 643], [521, 607], [541, 593], [379, 659], [367, 661],
    [503, 617], [499, 619], [509, 613], [547, 587], [439, 643], [373, 659], [401, 653], [359, 661]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page29 : Covered 877999998 907999998 :=
  fastBand _ _ list29 (by decide +kernel) (by decide +kernel)

def list30 : List (List ℕ) := [
    [683], [677], [487, 641], [571, 587], [557, 599], [293, 683], [349, 677], [347, 677],
    [373, 673], [563, 593], [283, 683], [281, 683], [433, 659], [479, 643], [569, 587], [277, 683],
    [367, 673], [431, 659], [271, 683], [337, 677], [269, 683], [467, 647], [503, 631], [449, 653],
    [421, 661], [331, 677], [359, 673], [419, 661], [523, 619], [479, 641], [541, 607], [463, 647],
    [353, 673], [499, 631], [521, 619], [461, 647], [443, 653], [317, 677], [421, 659], [547, 601],
    [349, 673], [557, 593], [523, 617], [313, 677], [347, 673], [419, 659], [311, 677], [563, 587],
    [439, 653], [307, 677], [409, 661], [457, 647], [521, 617], [467, 643], [547, 599], [337, 673],
    [293, 677], [331, 673], [571, 577], [433, 653], [463, 643], [401, 661], [491, 631], [409, 659],
    [283, 677], [467, 641], [431, 653], [281, 677], [541, 601], [461, 643], [523, 613], [277, 677],
    [449, 647], [397, 661], [569, 577], [271, 677], [269, 677], [317, 673], [557, 587], [487, 631],
    [463, 641], [313, 673], [311, 673]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page30 : Covered 907999998 937999998 :=
  fastBand _ _ list30 (by decide +kernel) (by decide +kernel)

def list31 : List (List ℕ) := [
    [691], [683], [457, 659], [521, 631], [347, 683], [557, 607], [383, 677], [449, 661],
    [487, 647], [401, 673], [563, 601], [499, 641], [547, 613], [379, 677], [541, 617], [337, 683],
    [397, 673], [571, 593], [331, 683], [577, 587], [373, 677], [443, 661], [467, 653], [449, 659],
    [563, 599], [491, 643], [569, 593], [367, 677], [389, 673], [439, 661], [479, 647], [463, 653],
    [317, 683], [313, 683], [487, 643], [443, 659], [461, 653], [311, 683], [491, 641], [541, 613],
    [557, 601], [359, 677], [383, 673], [307, 683], [433, 661], [379, 673], [439, 659], [509, 631],
    [353, 677], [457, 653], [431, 661], [547, 607], [487, 641], [571, 587], [557, 599], [293, 683],
    [349, 677], [347, 677], [373, 673], [563, 593], [283, 683], [281, 683], [433, 659], [479, 643],
    [569, 587], [277, 683], [367, 673], [431, 659], [271, 683], [337, 677], [269, 683], [467, 647],
    [503, 631], [449, 653], [421, 661], [331, 677], [359, 673], [419, 661], [523, 619], [479, 641]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page31 : Covered 937999998 967999998 :=
  fastBand _ _ list31 (by decide +kernel) (by decide +kernel)

def list32 : List (List ℕ) := [
    [691], [503, 647], [383, 683], [467, 661], [379, 683], [317, 691], [487, 653], [509, 643],
    [409, 677], [313, 691], [557, 613], [311, 691], [499, 647], [373, 683], [307, 691], [463, 661],
    [571, 601], [421, 673], [547, 619], [563, 607], [467, 659], [461, 661], [419, 673], [509, 641],
    [401, 677], [367, 683], [293, 691], [569, 601], [571, 599], [503, 643], [397, 677], [463, 659],
    [457, 661], [577, 593], [479, 653], [547, 617], [283, 691], [281, 691], [359, 683], [277, 691],
    [461, 659], [569, 599], [271, 691], [491, 647], [523, 631], [269, 691], [353, 683], [409, 673],
    [389, 677], [499, 643], [503, 641], [541, 619], [349, 683], [457, 659], [521, 631], [347, 683],
    [557, 607], [383, 677], [449, 661], [487, 647], [401, 673], [563, 601], [499, 641], [547, 613],
    [379, 677], [541, 617], [337, 683], [397, 673], [571, 593], [331, 683], [577, 587], [373, 677],
    [443, 661], [467, 653], [449, 659], [563, 599], [569, 593]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page32 : Covered 967999998 997999998 :=
  fastBand _ _ list32 (by decide +kernel) (by decide +kernel)

def list33 : List (List ℕ) := [
    [701], [269, 701], [577, 607], [367, 691], [569, 613], [503, 653], [449, 673], [523, 643],
    [409, 683], [563, 617], [433, 677], [487, 659], [521, 643], [359, 691], [431, 677], [541, 631],
    [499, 653], [443, 673], [523, 641], [479, 661], [353, 691], [401, 683], [557, 619], [349, 691],
    [521, 641], [347, 691], [397, 683], [587, 593], [509, 647], [439, 673], [571, 607], [563, 613],
    [421, 677], [577, 601], [479, 659], [557, 617], [419, 677], [337, 691], [569, 607], [389, 683],
    [433, 673], [331, 691], [491, 653], [431, 673], [577, 599], [503, 647], [383, 683], [467, 661],
    [379, 683], [317, 691], [487, 653], [509, 643], [409, 677], [313, 691], [557, 613], [311, 691],
    [499, 647], [373, 683], [307, 691], [463, 661], [571, 601], [421, 673], [547, 619], [563, 607],
    [467, 659], [461, 661], [419, 673], [509, 641], [401, 677], [367, 683], [293, 691], [569, 601],
    [397, 677], [457, 661]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page33 : Covered 997999998 1027999998 :=
  fastBand _ _ list33 (by decide +kernel) (by decide +kernel)

def list34 : List (List ℕ) := [
    [709], [701], [401, 691], [457, 677], [331, 701], [571, 619], [499, 661], [397, 691],
    [433, 683], [467, 673], [503, 659], [593, 599], [431, 683], [577, 613], [569, 619], [317, 701],
    [571, 617], [463, 673], [313, 701], [389, 691], [311, 701], [449, 677], [499, 659], [307, 701],
    [461, 673], [523, 647], [569, 617], [383, 691], [587, 601], [421, 683], [491, 661], [509, 653],
    [521, 647], [293, 701], [457, 673], [379, 691], [443, 677], [419, 683], [547, 631], [283, 701],
    [281, 701], [571, 613], [587, 599], [277, 701], [373, 691], [563, 619], [439, 677], [487, 661],
    [271, 701], [491, 659], [269, 701], [577, 607], [367, 691], [569, 613], [503, 653], [449, 673],
    [523, 643], [409, 683], [563, 617], [433, 677], [487, 659], [521, 643], [359, 691], [431, 677],
    [541, 631], [499, 653], [443, 673], [523, 641], [479, 661], [353, 691], [401, 683], [557, 619],
    [349, 691], [347, 691], [397, 683], [509, 647], [571, 607]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page34 : Covered 1027999998 1057999998 :=
  fastBand _ _ list34 (by decide +kernel) (by decide +kernel)

def list35 : List (List ℕ) := [
    [709], [541, 647], [373, 701], [547, 643], [293, 709], [587, 613], [367, 701], [593, 607],
    [421, 691], [599, 601], [283, 709], [563, 631], [281, 709], [419, 691], [277, 709], [547, 641],
    [449, 683], [359, 701], [271, 709], [509, 661], [269, 709], [479, 673], [577, 619], [467, 677],
    [353, 701], [523, 653], [541, 643], [349, 701], [443, 683], [463, 677], [347, 701], [409, 691],
    [577, 617], [509, 659], [521, 653], [461, 677], [503, 661], [557, 631], [439, 683], [541, 641],
    [587, 607], [337, 701], [593, 601], [401, 691], [457, 677], [331, 701], [571, 619], [499, 661],
    [397, 691], [433, 683], [467, 673], [503, 659], [593, 599], [431, 683], [577, 613], [569, 619],
    [317, 701], [571, 617], [463, 673], [313, 701], [389, 691], [311, 701], [449, 677], [499, 659],
    [307, 701], [461, 673], [523, 647], [569, 617], [383, 691], [421, 683]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page35 : Covered 1057999998 1087999998 :=
  fastBand _ _ list35 (by decide +kernel) (by decide +kernel)

def list36 : List (List ℕ) := [
    [719], [709], [353, 709], [491, 677], [349, 709], [541, 653], [401, 701], [557, 643],
    [347, 709], [499, 673], [443, 691], [397, 701], [487, 677], [601, 607], [523, 661], [337, 709],
    [587, 619], [467, 683], [439, 691], [557, 641], [593, 613], [571, 631], [547, 647], [331, 709],
    [521, 661], [599, 607], [389, 701], [587, 617], [463, 683], [523, 659], [569, 631], [491, 673],
    [433, 691], [383, 701], [317, 709], [461, 683], [479, 677], [431, 691], [313, 709], [521, 659],
    [379, 701], [311, 709], [307, 709], [487, 673], [457, 683], [541, 647], [373, 701], [547, 643],
    [293, 709], [587, 613], [367, 701], [593, 607], [421, 691], [599, 601], [283, 709], [563, 631],
    [281, 709], [419, 691], [277, 709], [547, 641], [449, 683], [359, 701], [271, 709], [509, 661],
    [269, 709], [479, 673], [577, 619], [467, 677], [353, 701], [541, 643], [509, 659]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page36 : Covered 1087999998 1117999998 :=
  fastBand _ _ list36 (by decide +kernel) (by decide +kernel)

def list37 : List (List ℕ) := [
    [719], [601, 617], [571, 641], [293, 719], [541, 659], [383, 709], [503, 677], [463, 691],
    [487, 683], [283, 719], [599, 617], [569, 641], [281, 719], [379, 709], [461, 691], [277, 719],
    [421, 701], [271, 719], [269, 719], [419, 701], [509, 673], [499, 677], [373, 709], [601, 613],
    [457, 691], [557, 647], [563, 643], [547, 653], [367, 709], [593, 619], [479, 683], [599, 613],
    [409, 701], [577, 631], [359, 709], [563, 641], [503, 673], [449, 691], [593, 617], [353, 709],
    [491, 677], [349, 709], [541, 653], [401, 701], [557, 643], [347, 709], [499, 673], [443, 691],
    [397, 701], [487, 677], [601, 607], [523, 661], [337, 709], [587, 619], [467, 683], [439, 691],
    [557, 641], [593, 613], [571, 631], [547, 647], [331, 709], [521, 661], [599, 607], [389, 701],
    [587, 617], [463, 683], [523, 659], [569, 631], [461, 683]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page37 : Covered 1117999998 1147999998 :=
  fastBand _ _ list37 (by decide +kernel) (by decide +kernel)

def list38 : List (List ℕ) := [
    [727], [719], [607, 619], [563, 653], [593, 631], [449, 701], [349, 719], [577, 643],
    [347, 719], [503, 683], [571, 647], [607, 617], [409, 709], [479, 691], [547, 661], [337, 719],
    [569, 647], [443, 701], [523, 673], [577, 641], [499, 683], [331, 719], [521, 673], [439, 701],
    [401, 709], [547, 659], [557, 653], [397, 709], [317, 719], [601, 619], [587, 631], [571, 643],
    [509, 677], [607, 613], [313, 719], [433, 701], [311, 719], [541, 661], [307, 719], [431, 701],
    [569, 643], [491, 683], [563, 647], [389, 709], [467, 691], [599, 619], [601, 617], [571, 641],
    [293, 719], [541, 659], [383, 709], [503, 677], [463, 691], [487, 683], [283, 719], [599, 617],
    [569, 641], [281, 719], [379, 709], [461, 691], [277, 719], [421, 701], [271, 719], [269, 719],
    [419, 701], [509, 673], [499, 677], [373, 709], [601, 613], [457, 691], [557, 647], [563, 643]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page38 : Covered 1147999998 1177999998 :=
  fastBand _ _ list38 (by decide +kernel) (by decide +kernel)

def list39 : List (List ℕ) := [
    [733], [727], [439, 709], [587, 643], [317, 727], [563, 659], [467, 701], [601, 631],
    [313, 727], [383, 719], [311, 727], [307, 727], [571, 653], [613, 619], [379, 719], [433, 709],
    [587, 641], [463, 701], [599, 631], [431, 709], [557, 661], [293, 727], [569, 653], [461, 701],
    [373, 719], [613, 617], [491, 691], [577, 647], [283, 727], [281, 727], [367, 719], [277, 727],
    [457, 701], [523, 677], [557, 659], [271, 727], [509, 683], [269, 727], [487, 691], [421, 709],
    [359, 719], [521, 677], [419, 709], [353, 719], [607, 619], [563, 653], [593, 631], [449, 701],
    [349, 719], [577, 643], [347, 719], [503, 683], [571, 647], [607, 617], [409, 709], [479, 691],
    [547, 661], [337, 719], [569, 647], [443, 701], [523, 673], [577, 641], [499, 683], [331, 719],
    [521, 673], [439, 701], [401, 709], [547, 659], [557, 653], [317, 719], [587, 631]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page39 : Covered 1177999998 1207999998 :=
  fastBand _ _ list39 (by decide +kernel) (by decide +kernel)

def list40 : List (List ℕ) := [
    [733], [457, 709], [293, 733], [359, 727], [541, 677], [569, 661], [409, 719], [509, 691],
    [283, 733], [281, 733], [571, 659], [353, 727], [547, 673], [593, 643], [277, 733], [607, 631],
    [349, 727], [479, 701], [271, 733], [587, 647], [269, 733], [347, 727], [569, 659], [449, 709],
    [401, 719], [577, 653], [593, 641], [523, 683], [337, 727], [397, 719], [503, 691], [617, 619],
    [563, 661], [331, 727], [521, 683], [443, 709], [541, 673], [389, 719], [499, 691], [439, 709],
    [587, 643], [317, 727], [563, 659], [467, 701], [601, 631], [313, 727], [383, 719], [311, 727],
    [307, 727], [571, 653], [613, 619], [379, 719], [433, 709], [587, 641], [463, 701], [599, 631],
    [431, 709], [557, 661], [293, 727], [569, 653], [461, 701], [373, 719], [613, 617], [491, 691],
    [577, 647], [281, 727], [367, 719], [457, 701], [509, 683]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page40 : Covered 1207999998 1237999998 :=
  fastBand _ _ list40 (by decide +kernel) (by decide +kernel)

def list41 : List (List ℕ) := [
    [739], [733], [353, 733], [397, 727], [277, 739], [599, 647], [271, 739], [349, 733],
    [269, 739], [499, 701], [617, 631], [541, 683], [347, 733], [523, 691], [433, 719], [389, 727],
    [431, 719], [577, 661], [521, 691], [337, 733], [601, 643], [557, 673], [383, 727], [331, 733],
    [587, 653], [467, 709], [379, 727], [613, 631], [599, 643], [491, 701], [547, 677], [577, 659],
    [601, 641], [593, 647], [317, 733], [373, 727], [421, 719], [463, 709], [313, 733], [419, 719],
    [311, 733], [461, 709], [487, 701], [307, 733], [599, 641], [367, 727], [571, 661], [457, 709],
    [293, 733], [359, 727], [541, 677], [569, 661], [409, 719], [509, 691], [283, 733], [281, 733],
    [571, 659], [353, 727], [547, 673], [593, 643], [277, 733], [607, 631], [349, 727], [479, 701],
    [271, 733], [587, 647], [269, 733], [347, 727], [569, 659], [449, 709], [401, 719], [577, 653],
    [523, 683]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page41 : Covered 1237999998 1267999998 :=
  fastBand _ _ list41 (by decide +kernel) (by decide +kernel)

def list42 : List (List ℕ) := [
    [743], [739], [571, 673], [283, 743], [337, 739], [281, 743], [607, 647], [457, 719],
    [491, 709], [421, 727], [277, 743], [599, 653], [563, 677], [331, 739], [383, 733], [419, 727],
    [271, 743], [613, 641], [269, 743], [569, 673], [587, 661], [379, 733], [487, 709], [509, 701],
    [317, 739], [373, 733], [449, 719], [313, 739], [311, 739], [587, 659], [409, 727], [547, 683],
    [307, 739], [367, 733], [607, 643], [557, 677], [443, 719], [601, 647], [293, 739], [563, 673],
    [503, 701], [593, 653], [619, 631], [479, 709], [359, 733], [401, 727], [283, 739], [607, 641],
    [281, 739], [439, 719], [353, 733], [397, 727], [277, 739], [599, 647], [271, 739], [349, 733],
    [269, 739], [499, 701], [617, 631], [541, 683], [347, 733], [523, 691], [433, 719], [389, 727],
    [431, 719], [577, 661], [521, 691], [337, 733], [601, 643], [557, 673], [383, 727], [331, 733],
    [587, 653], [467, 709], [379, 727], [373, 727]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page42 : Covered 1267999998 1297999998 :=
  fastBand _ _ list42 (by decide +kernel) (by decide +kernel)

def list43 : List (List ℕ) := [
    [751], [743], [563, 683], [443, 727], [619, 643], [337, 743], [373, 739], [607, 653],
    [547, 691], [599, 659], [331, 743], [503, 709], [409, 733], [439, 727], [613, 647], [367, 739],
    [571, 677], [523, 701], [577, 673], [617, 643], [619, 641], [521, 701], [569, 677], [359, 739],
    [317, 743], [467, 719], [499, 709], [593, 661], [401, 733], [433, 727], [313, 743], [311, 743],
    [557, 683], [431, 727], [353, 739], [617, 641], [541, 691], [307, 743], [397, 733], [463, 719],
    [349, 739], [347, 739], [461, 719], [601, 653], [593, 659], [613, 643], [293, 743], [389, 733],
    [571, 673], [283, 743], [337, 739], [281, 743], [607, 647], [457, 719], [491, 709], [421, 727],
    [277, 743], [599, 653], [563, 677], [331, 739], [383, 733], [419, 727], [271, 743], [613, 641],
    [269, 743], [569, 673], [587, 661], [379, 733], [487, 709], [509, 701], [317, 739], [373, 733],
    [449, 719], [313, 739], [311, 739], [409, 727], [547, 683]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page43 : Covered 1297999998 1327999998 :=
  fastBand _ _ list43 (by decide +kernel) (by decide +kernel)

def list44 : List (List ℕ) := [
    [751], [439, 733], [293, 751], [379, 743], [491, 719], [463, 727], [283, 751], [461, 727],
    [607, 659], [281, 751], [557, 691], [373, 743], [401, 739], [277, 751], [571, 683], [587, 673],
    [433, 733], [487, 719], [271, 751], [269, 751], [431, 733], [397, 739], [613, 653], [457, 727],
    [367, 743], [569, 683], [619, 647], [359, 743], [601, 661], [389, 739], [577, 677], [353, 743],
    [617, 647], [421, 733], [449, 727], [479, 719], [509, 709], [383, 739], [599, 661], [349, 743],
    [419, 733], [347, 743], [601, 659], [379, 739], [563, 683], [443, 727], [619, 643], [337, 743],
    [373, 739], [607, 653], [547, 691], [599, 659], [331, 743], [503, 709], [409, 733], [439, 727],
    [613, 647], [367, 739], [571, 677], [523, 701], [577, 673], [617, 643], [619, 641], [521, 701],
    [569, 677], [359, 739], [317, 743], [467, 719], [499, 709], [593, 661], [401, 733], [353, 739]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page44 : Covered 1327999998 1357999998 :=
  fastBand _ _ list44 (by decide +kernel) (by decide +kernel)

def list45 : List (List ℕ) := [
    [757], [751], [349, 751], [569, 691], [431, 739], [409, 743], [347, 751], [457, 733],
    [613, 661], [479, 727], [503, 719], [547, 701], [337, 751], [401, 743], [331, 751], [613, 659],
    [421, 739], [397, 743], [631, 643], [449, 733], [499, 719], [419, 739], [593, 673], [587, 677],
    [619, 653], [563, 691], [577, 683], [317, 751], [313, 751], [389, 743], [523, 709], [311, 751],
    [631, 641], [443, 733], [541, 701], [307, 751], [467, 727], [617, 653], [607, 661], [521, 709],
    [383, 743], [409, 739], [439, 733], [293, 751], [379, 743], [491, 719], [463, 727], [283, 751],
    [461, 727], [607, 659], [281, 751], [557, 691], [373, 743], [401, 739], [277, 751], [571, 683],
    [587, 673], [433, 733], [487, 719], [271, 751], [269, 751], [431, 733], [397, 739], [613, 653],
    [457, 727], [367, 743], [569, 683], [619, 647], [359, 743]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page45 : Covered 1357999998 1387999998 :=
  fastBand _ _ list45 (by decide +kernel) (by decide +kernel)

def list46 : List (List ℕ) := [
    [761], [757], [433, 743], [641, 643], [383, 751], [431, 743], [449, 739], [577, 691],
    [599, 677], [379, 751], [317, 757], [541, 709], [313, 757], [311, 757], [557, 701], [619, 661],
    [491, 727], [373, 751], [307, 757], [443, 739], [587, 683], [467, 733], [367, 751], [421, 743],
    [617, 661], [293, 757], [601, 673], [487, 727], [419, 743], [619, 659], [439, 739], [283, 757],
    [359, 751], [463, 733], [281, 757], [509, 719], [571, 691], [277, 757], [599, 673], [461, 733],
    [271, 757], [631, 647], [593, 677], [353, 751], [269, 757], [617, 659], [433, 739], [349, 751],
    [569, 691], [431, 739], [409, 743], [347, 751], [457, 733], [613, 661], [479, 727], [503, 719],
    [547, 701], [337, 751], [401, 743], [331, 751], [613, 659], [421, 739], [397, 743], [631, 643],
    [449, 733], [499, 719], [419, 739], [593, 673], [587, 677], [619, 653], [563, 691], [317, 751],
    [313, 751], [389, 743], [523, 709]]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem page46 : Covered 1387999998 1417710522 :=
  fastBand _ _ list46 (by decide +kernel) (by decide +kernel)

theorem all_high : Covered 37999998 1417710522 :=
  (Quartic153.join (Quartic153.join (Quartic153.join (Quartic153.join (Quartic153.join page1 page2) (Quartic153.join page3 (Quartic153.join page4 page5))) (Quartic153.join (Quartic153.join page6 (Quartic153.join page7 page8)) (Quartic153.join page9 (Quartic153.join page10 page11)))) (Quartic153.join (Quartic153.join (Quartic153.join page12 (Quartic153.join page13 page14)) (Quartic153.join page15 (Quartic153.join page16 page17))) (Quartic153.join (Quartic153.join page18 (Quartic153.join page19 page20)) (Quartic153.join page21 (Quartic153.join page22 page23))))) (Quartic153.join (Quartic153.join (Quartic153.join (Quartic153.join page24 page25) (Quartic153.join page26 (Quartic153.join page27 page28))) (Quartic153.join (Quartic153.join page29 (Quartic153.join page30 page31)) (Quartic153.join page32 (Quartic153.join page33 page34)))) (Quartic153.join (Quartic153.join (Quartic153.join page35 (Quartic153.join page36 page37)) (Quartic153.join page38 (Quartic153.join page39 page40))) (Quartic153.join (Quartic153.join page41 (Quartic153.join page42 page43)) (Quartic153.join page44 (Quartic153.join page45 page46))))))

end Quartic153

namespace Quartic153
open Finset PrimeFourthRows Columns121571 OMA.S_oeis_a121571
open scoped Classical

def lowBits : ℕ := rows 37999999 small 8 <<< 2

-- A filter on 38 million entries would be too expensive to reduce directly.
-- Count the marked positions by their 32 bit columns.
set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem counted : pop 1187500 lowBits = 37250892 := by decide +kernel

theorem high_rep {q : ℕ} (a : 38000000 ≤ q) (b : q ≤ 1417710523) :
    Rep (240*q+153) :=
  eight_rep b (by omega) (all_high (q-2) (by omega) (by omega))

theorem final_count : OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H2 := by
  let marked : ℕ → Prop := fun q => lowBits.testBit q = true
  have same :
      ((range (340250525752/240+1)).filter fun q =>
       240*q+153 ≤ 340250525752 ∧ 0<240*q+153 ∧ ¬ Rep (240*q+153)) =
      ((range 38000000).filter fun q => ¬ marked q) := by
    ext q
    simp only [mem_filter,mem_range]
    by_cases h : q < 38000000
    · have iff : Rep (240*q+153) ↔ marked q := cutoff h
      rw [iff]
      exact ⟨fun g => ⟨h,g.2.2.2⟩, fun g => ⟨by omega,by omega,by omega,g.2⟩⟩
    · constructor
      · rintro ⟨_,b,_,no⟩
        exact (no (high_rep (by omega) (by omega))).elim
      · rintro ⟨bad,_⟩
        exact (h bad).elim
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H2
  dsimp only
  rw [same]
  have sum := card_filter_add_card_filter_not (s := range 38000000) marked
  have total : ((range 38000000).filter marked).card = 37250892 :=
    (pop_eq 1187500 lowBits (by decide)).symm.trans counted
  rw [total,card_range] at sum
  omega

end Quartic153

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H2 := by
  exact Quartic153.final_count
