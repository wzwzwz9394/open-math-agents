import OMAReductions.R_oeis_a085068_R4
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.Data.Nat.Log

/-!
The modular counting argument uses the approximate multiplication setting
of Lagarias and Sloane, *Approximate Squaring*, arXiv:math/0309389.
The formulas here count starts needing more than a logarithmic number of steps.
-/


namespace A085068Density

def step (x : ℚ) : ℚ := (4/3 : ℚ) * (⌈x⌉ : ℚ)
def next (n : ℕ) := (4*n+2)/3
def orbit (k n : ℕ) := next^[k] n

private theorem orbit_succ (k n : ℕ) : orbit (k+1) n=next (orbit k n) :=
  Function.iterate_succ_apply' next k n

/-- Indicator of avoiding a positive-time integer hit for k consecutive steps. -/
def live : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => if orbit k n % 3 = 0 then 0 else live k n

private theorem affine (k n j : ℕ) : orbit k (n+3^k*j)=orbit k n+4^k*j := by
  induction k generalizing n j with
  | zero => simp [orbit]
  | succ k ih =>
    have shift : n+3^(k+1)*j=n+3^k*(3*j) := by ring
    rw [shift,orbit_succ,ih,orbit_succ]
    change (4*(orbit k n+4^k*(3*j))+2)/3 = (4*orbit k n+2)/3+4^(k+1)*j
    have rearr : 4*(orbit k n+4^k*(3*j))+2=(4*orbit k n+2)+3*(4^(k+1)*j) := by ring
    rw [rearr,Nat.add_mul_div_left _ _ (by decide : 0<3)]

theorem live_periodic (k n j : ℕ) : live k (n+3^k*j)=live k n := by
  induction k generalizing n j with
  | zero => rfl
  | succ k ih =>
    have shift : n+3^(k+1)*j=n+3^k*(3*j) := by ring
    rw [shift,live,live,affine,ih]
    have m : (orbit k n+4^k*(3*j))%3=orbit k n%3 := by
      rw [show 4^k*(3*j)=4^k*j*3 by ring,Nat.add_mul_mod_self_right]
    rw [m]

private theorem powMod (k : ℕ) : 4^k%3=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem branch (k n j : ℕ) : live (k+1) (n+3^k*j) =
    if (orbit k n+j)%3=0 then 0 else live k n := by
  rw [live,affine,live_periodic]
  have e : (orbit k n+4^k*j)%3=(orbit k n+j)%3 := by
    calc
      _ = (orbit k n%3+j%3)%3 := by rw [Nat.add_mod,Nat.mul_mod,powMod,one_mul,Nat.mod_mod]
      _ = _ := (Nat.add_mod _ _ _).symm
  rw [e]

private theorem three (k n : ℕ) :
    live (k+1) n+live (k+1) (n+3^k)+live (k+1) (n+(3^k+3^k))=2*live k n := by
  have a:=branch k n 0
  have b:=branch k n 1
  have c:=branch k n 2
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.mul_two] at a b c
  rw [a,b,c]
  split_ifs <;> omega

/-- Exactly two of the three lifts of each surviving class survive one further step. -/
theorem surviving_residues (k : ℕ) : ∑ n ∈ Finset.range (3^k), live k n = 2^k := by
  induction k with
  | zero => simp [live]
  | succ k ih =>
    have part : 3^(k+1)=(3^k+3^k)+3^k := by ring
    rw [part,Finset.sum_range_add,Finset.sum_range_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp_rw [show ∀ n : ℕ, 3^k+n=n+3^k from fun n => Nat.add_comm _ _,
      show ∀ n : ℕ, (3^k+3^k)+n=n+(3^k+3^k) from fun n => Nat.add_comm _ _,three]
    rw [← Finset.mul_sum,ih,pow_succ,Nat.mul_comm]


/- The ceiling calculation also appears in the verified A085068Detection3
certificate contributed by the maths chat. -/
private theorem ceil_four_thirds (c : ℕ) :
    ⌈(4/3 : ℚ)*(c : ℚ)⌉ = ((next c : ℕ) : ℤ) := by
  have h₁ : 3 * next c ≤ 4*c+2 := Nat.mul_div_le _ _
  have h₂ : 4*c+2 < 3*(next c+1) := by
    have := Nat.div_add_mod (4*c+2) 3
    have := Nat.mod_lt (4*c+2) (by decide : 0<3)
    unfold next; omega
  apply Int.ceil_eq_iff.mpr
  constructor
  · have hq : (3:ℚ)*(next c : ℚ) < 4*(c:ℚ)+3 := by exact_mod_cast (show 3*next c<4*c+3 by omega)
    have e : (next c : ℚ)-1 < (4/3 : ℚ)*(c : ℚ) := by linarith
    exact_mod_cast e
  · have hq : (4:ℚ)*(c:ℚ) ≤ 3*(next c : ℚ) := by exact_mod_cast (show 4*c≤3*next c by omega)
    have e : (4/3 : ℚ)*(c : ℚ) ≤ (next c : ℚ) := by linarith
    exact_mod_cast e

private theorem value (k n : ℕ) :
    (step^[k+1]) (n:ℚ)=(4/3 : ℚ)*(orbit k n : ℚ) := by
  induction k with
  | zero => simp [orbit,step]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,step,ceil_four_thirds,Int.cast_natCast]
    rw [orbit_succ]

private theorem hit_iff (k n : ℕ) :
    (∃ z : ℤ, (step^[k+1]) (n:ℚ)=(z:ℚ)) ↔ orbit k n % 3=0 := by
  rw [value]
  constructor
  · rintro ⟨z,h⟩
    have rat : (4:ℚ)*(orbit k n : ℚ)=3*(z:ℚ) := by linarith
    have int : (4:ℤ)*(orbit k n : ℤ)=3*z := by exact_mod_cast rat
    omega
  · intro h
    obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h
    refine ⟨((4*t : ℕ) : ℤ),?_⟩
    rw [ht];push_cast;ring

def avoids (k n : ℕ) := ∀ j<k, ¬ ∃ z : ℤ, (step^[j+1]) (n:ℚ)=(z:ℚ)

theorem live_eq (k n : ℕ) : live k n=1 ↔ avoids k n := by
  induction k with
  | zero => simp [live,avoids]
  | succ k ih =>
    have split : avoids (k+1) n ↔ avoids k n ∧ orbit k n%3≠0 := by
      constructor
      · intro all
        exact ⟨fun j hj => all j (by omega),fun h => all k (by omega) ((hit_iff k n).mpr h)⟩
      · rintro ⟨old,last⟩ j hj hit
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact old j lt hit
        · exact last ((hit_iff j n).mp hit)
    rw [split,live]
    by_cases h : orbit k n%3=0 <;> simp [h,ih]

private theorem one_or_zero (k n : ℕ) : live k n=1 ∨ live k n=0 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rw [live];split <;> simp_all

/-- In every complete period, exactly 2^k of the 3^k inputs have missed
an integer at each of the first k positive iteration times. -/
noncomputable def avoidSet (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (3^k)).filter (avoids k)

theorem count_without_hit (k : ℕ) : (avoidSet k).card=2^k := by
  classical
  unfold avoidSet
  rw [← surviving_residues]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rcases one_or_zero k n with h|h
  · simp [((live_eq k n).mp h),h]
  · have absent : ¬ avoids k n := fun a => by have := (live_eq k n).mpr a;omega
    simp [absent,h]


def neverHits (n : ℕ) := ∀ j : ℕ, ¬ ∃ z : ℤ, (step^[j+1]) (n:ℚ)=(z:ℚ)

noncomputable def exceptional (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter neverHits

private theorem blocks (k b : ℕ) : ∑ n ∈ Finset.range (3^k*b), live k n = b*2^k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have shifted (n : ℕ) : live k (3^k*b+n)=live k n := by
      rw [Nat.add_comm];exact live_periodic k n b
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [shifted]
    rw [surviving_residues,Nat.succ_mul]

theorem exceptional_bound (k N : ℕ) : (exceptional N).card ≤ (N/3^k+1)*2^k := by
  classical
  have room : N≤3^k*(N/3^k+1) := by
    have total:=Nat.div_add_mod N (3^k)
    have remn:=Nat.mod_lt N (by positivity : 0<3^k)
    rw [Nat.mul_succ];omega
  calc
    (exceptional N).card = ∑ n ∈ Finset.range N, if neverHits n then 1 else 0 := by
      unfold exceptional;rw [Finset.card_filter]
    _ ≤ ∑ n ∈ Finset.range N, live k n := by
      apply Finset.sum_le_sum
      intro n _
      by_cases fail : neverHits n
      · have val : live k n=1 := (live_eq k n).mpr (fun j _ => fail j)
        simp [fail,val]
      · simp [fail]
    _ ≤ ∑ n ∈ Finset.range (3^k*(N/3^k+1)), live k n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) room))
        (by intros;omega)
    _ = _ := blocks k _

private theorem power_growth (k : ℕ) : (k+2)*2^k≤2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (k*2^k)]

/-- The exceptional set has natural density zero. For any requested
denominator D, its proportion in [0,N) is at most 1/D for every sufficiently
large N. No assertion about an individual exceptional input is needed. -/
theorem exceptional_density_zero (D : ℕ) :
    ∃ threshold : ℕ, ∀ N≥threshold, D*(exceptional N).card≤N := by
  let k := 4*D
  refine ⟨3^k,?_⟩
  intro N hN
  have growth : 2*(D*2^k)≤3^k := by
    have prior:=power_growth k
    dsimp [k] at prior ⊢
    nlinarith only [prior,Nat.zero_le (2^(4*D))]
  let b:=N/3^k+1
  have cover : b*3^k≤2*N := by
    dsimp [b]
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self N (3^k)
    omega
  have cap : 2*(D*(b*2^k))≤2*N := calc
    _ = b*(2*(D*2^k)) := by ring
    _ ≤ b*3^k := Nat.mul_le_mul_left _ growth
    _ ≤ _ := cover
  have count:=Nat.mul_le_mul_left D (exceptional_bound k N)
  change D*(exceptional N).card ≤ D*(b*2^k) at count
  omega

noncomputable def firstHit (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (3^(k+1))).filter fun n => avoids k n ∧ ¬avoids (k+1) n

/-- In a period of length 3^(k+1), exactly 2^k starting residues make their
first integer hit at step k+1. -/
theorem first_hit_count (k : ℕ) : (firstHit k).card=2^k := by
  classical
  have localCount (n : ℕ) :
      (if avoids k n ∧ ¬avoids (k+1) n then 1 else 0)+live (k+1) n=live k n := by
    by_cases a : avoids (k+1) n
    · have b : avoids k n := fun j hj => a j (by omega)
      simp [a,b,(live_eq _ _).mpr a,(live_eq _ _).mpr b]
    · have az := (one_or_zero (k+1) n).resolve_left (fun h => a ((live_eq _ _).mp h))
      by_cases b : avoids k n
      · simp [a,b,az,(live_eq _ _).mpr b]
      · have bz := (one_or_zero k n).resolve_left (fun h => b ((live_eq _ _).mp h))
        simp [a,b,az,bz]
  have partition : (firstHit k).card+(∑ n ∈ Finset.range (3^(k+1)), live (k+1) n)
      = ∑ n ∈ Finset.range (3^(k+1)), live k n := by
    unfold firstHit
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => localCount n)
  rw [surviving_residues,pow_succ (3:ℕ),blocks,pow_succ (2:ℕ)] at partition
  omega

end A085068Density

namespace A085068Density

open Classical Finset

private def translate (c : ℕ) : ℕ ↪ ℕ where
  toFun n := n + c
  inj' := fun _ _ h => Nat.add_right_cancel h

private theorem avoids_shift (k n j : ℕ) : avoids k (n+3^k*j) ↔ avoids k n := by
  rw [← live_eq, ← live_eq, live_periodic]

private theorem period_block_eq (k j : ℕ) :
    ((Ico (3^k*j) (3^k*(j+1))).filter (avoids k)) =
      (avoidSet k).map (translate (3^k*j)) := by
  classical
  ext n
  simp only [mem_filter, mem_Ico, mem_map, avoidSet, mem_range, translate]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hn⟩
    have he : n-3^k*j+3^k*j = n := Nat.sub_add_cancel hlo
    refine ⟨n-3^k*j, ⟨?_, (avoids_shift k (n-3^k*j) j).mp (he.symm ▸ hn)⟩, he⟩
    rw [Nat.mul_succ] at hhi
    omega
  · rintro ⟨m, ⟨hm,havoid⟩, rfl⟩
    change (3^k*j ≤ m+3^k*j ∧ m+3^k*j < 3^k*(j+1)) ∧ avoids k (m+3^k*j)
    exact ⟨⟨by omega, by rw [Nat.mul_succ]; omega⟩, (avoids_shift k m j).mpr havoid⟩

private theorem period_block_count (k j : ℕ) :
    (((Ico (3^k*j) (3^k*(j+1))).filter (avoids k))).card = 2^k := by
  classical
  rw [period_block_eq, card_map, count_without_hit]

private theorem card_filter_Ico_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (p : ℕ → Prop) [DecidablePred p] :
    ((Ico a c).filter p).card = ((Ico a b).filter p).card + ((Ico b c).filter p).card := by
  have hu : (Ico a c).filter p = (Ico a b).filter p ∪ (Ico b c).filter p := by
    ext n
    simp only [mem_filter, mem_Ico, mem_union]
    constructor
    · rintro ⟨⟨ha,hc⟩,hn⟩
      by_cases hb : n < b
      · exact Or.inl ⟨⟨ha,hb⟩,hn⟩
      · exact Or.inr ⟨⟨by omega,hc⟩,hn⟩
    · rintro (⟨⟨ha,hb⟩,hn⟩ | ⟨⟨hb,hc⟩,hn⟩)
      · exact ⟨⟨ha,hb.trans_le hbc⟩,hn⟩
      · exact ⟨⟨hab.trans hb,hc⟩,hn⟩
  have hd : Disjoint ((Ico a b).filter p) ((Ico b c).filter p) := by
    rw [disjoint_left]
    simp only [mem_filter, mem_Ico]
    omega
  rw [hu, card_union_of_disjoint hd]

/-- Exactly two periods of surviving starts occur between consecutive powers of three. -/
theorem count_without_hit_between_powers (k : ℕ) :
    (((Ico (3^k) (3^(k+1))).filter (avoids k))).card = 2^(k+1) := by
  classical
  have hfirst : (((Ico (3^k) (3^k*2)).filter (avoids k))).card = 2^k := by
    simpa only [Nat.mul_one] using period_block_count k 1
  have hsecond : (((Ico (3^k*2) (3^k*3)).filter (avoids k))).card = 2^k :=
    period_block_count k 2
  rw [pow_succ, card_filter_Ico_split (b := 3^k*2) (by omega) (by omega), hfirst, hsecond,
    pow_succ]
  omega

/-- The exact number of positive starts below `3^K` which avoid an integer
through the first `log₃ n` positive iteration times. -/
theorem count_without_hit_at_log (K : ℕ) :
    (((Ico 1 (3^K)).filter (fun n => avoids (Nat.log 3 n) n))).card = 2^(K+1)-2 := by
  classical
  induction K with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ (3 : ℕ)^k := Nat.one_le_pow k 3 (by decide)
    have hle : (3 : ℕ)^k ≤ 3^(k+1) := by rw [pow_succ]; omega
    have he : (Ico (3^k) (3^(k+1))).filter (fun n => avoids (Nat.log 3 n) n) =
        (Ico (3^k) (3^(k+1))).filter (avoids k) := by
      ext n
      by_cases hn : n ∈ Ico (3^k) (3^(k+1))
      · have hk := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
        simp only [mem_filter, hn, hk]
      · simp only [mem_filter, hn, false_and]
    rw [card_filter_Ico_split hpos hle, ih, he, count_without_hit_between_powers,
      pow_succ (2 : ℕ) (k+1)]
    have hb : 2 ≤ (2 : ℕ)^(k+1) := by
      rw [pow_succ]
      have h : 0 < (2 : ℕ)^k := by positivity
      omega
    omega

end A085068Density
theorem OMA.solution : OMA.R_oeis_a085068_R4.H1 := by
  intro n j hj hd
  have zero : A085068Density.orbit j n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  obtain ⟨z, hz⟩ := (A085068Density.hit_iff j n).mpr zero
  exact ⟨j + 1, by omega, by omega, z, hz⟩
