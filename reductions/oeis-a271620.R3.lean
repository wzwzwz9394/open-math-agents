import OMAStatements.S_oeis_a271620
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

-- Credit: @PeteZahut068

/-!
# A271620 from weighted counts of strictly ordered triples

Write F(a,r) = G(0,r,a+2r). Give (a,r) the labels a, a+3r and 2a+3r.
H1 is a finite-width covering lemma for colors below 14. H2 concerns
only r > 0, so every position used there has three distinct piles.
Its sum U(T) weights each small color by the distance of its third
label below T. Only an upper bound at powers of two is required.

For a label n covered by all fourteen colors, at most two of those
colors can come from r = 0. The one at a = n is lost if G(0,0,n) ≥ 14,
and the one at a = n/2 is possible only at even n. Thus the proper
pairs must account for at least 13 + [G(0,0,n) ≥ 14] - [n even] hits.
Weight by N-n and sum below N. Each pair contributes at most its
weights in U(N) and U(2N) plus 207, since its first two labels are
at distance at most 207. There are at most 70N pairs to charge.
The leading terms cancel exactly. The remaining O(N) error allows
only finitely many exceptional indices, enough for boundedness.

The incidence coordinates follow @TheBeems, @seionwon and @dzako.
The Grundy existence argument is due to @MMexicann as used in R2.
-/

open OMA.S_oeis_a271620
open scoped BigOperators

namespace OMA.R_oeis_a271620_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a271620.R2.lean

private theorem energy_decreases {p q : Position} (h : IsMove p q) :
    (∑ i, q i ^ 2) < ∑ i, p i ^ 2 := by
  obtain ⟨i, j, hij, k, hk, hbound, hqi, hqj, hrest⟩ := h
  let s := ((Finset.univ : Finset (Fin 3)).erase i).erase j
  have hsum (x : Position) :
      (∑ l, x l ^ 2) = (∑ l ∈ s, x l ^ 2) + x j ^ 2 + x i ^ 2 := by
    have hj : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj]
  have hsame : (∑ l ∈ s, q l ^ 2) = ∑ l ∈ s, p l ^ 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hrest l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
      (Finset.ne_of_mem_erase hl)]
  have hpi : p i = q i + k := by omega
  have hkj : p j + k ≤ q i := by omega
  rw [hsum q, hsum p, hsame, hpi, hqj]
  nlinarith [Nat.mul_le_mul_left k hkj, Nat.mul_pos hk hk]

private theorem moveWellFounded : WellFounded (fun q p : Position => IsMove p q) :=
  Subrelation.wf (fun h => energy_decreases h) (measure fun p : Position => ∑ i, p i ^ 2).wf

private theorem missing (p : Position) (g : ∀ q, IsMove p q → ℕ) :
    ∃ m : ℕ, ∀ q (h : IsMove p q), g q h ≠ m := by
  classical
  let energy (x : Position) : ℕ := ∑ i, x i ^ 2
  let value (q : Position) : ℕ := if h : IsMove p q then g q h else 0
  let values : Finset ℕ := Finset.univ.image (fun q : Fin 3 → Fin (energy p) =>
    value fun i => (q i).val)
  refine ⟨values.sup id + 1, ?_⟩
  intro q h
  have hq (i : Fin 3) : q i < energy p := by
    apply lt_of_le_of_lt _ (energy_decreases h)
    exact (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (q i)).trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (q j ^ 2)) (Finset.mem_univ i))
  have hmem : g q h ∈ values := by
    apply Finset.mem_image.mpr
    refine ⟨fun i => ⟨q i, hq i⟩, Finset.mem_univ _, ?_⟩
    simp [value, h]
  exact ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))

/-- Every position has a Grundy value because legal moves decrease the sum of squared piles. -/
private theorem exists_grundy : ∃ g : Position → ℕ, IsGrundy g := by
  classical
  let g : Position → ℕ := moveWellFounded.fix fun p rec => Nat.find (missing p rec)
  refine ⟨g, fun p => ?_⟩
  have he : g p = Nat.find (missing p (fun q _ => g q)) := by
    dsimp only [g]
    rw [WellFounded.fix_eq]
  rw [he]
  exact ⟨Nat.find_spec _, fun _ hm => Nat.find_min' _ hm⟩

open Finset

private theorem lowerAt (F : ℕ × ℕ → ℕ) (N n : ℕ) (lt : n < N)
    (cov : ∀ c : ℕ, c < 14 → ∃ a r : ℕ, r < 70 ∧
      (n = a ∨ n = a+3*r ∨ n = 2*a+3*r) ∧ F (a,r) = c)
    (S : Finset (ℕ × ℕ))
    (mem : ∀ p, p ∈ S ↔ p.1 < N ∧ p.2 < 70 ∧ 0 < p.2 ∧ F p < 14) :
    13 + (if 14 ≤ F (n,0) then 1 else 0) ≤
      (if n%2=0 then 1 else 0) + ∑ p ∈ S, ((if n=p.1 then 1 else 0) +
        (if n=p.1+3*p.2 then 1 else 0) + (if n=2*p.1+3*p.2 then 1 else 0 : ℕ)) := by
  let hit := fun p : ℕ × ℕ => n=p.1 ∨ n=p.1+3*p.2 ∨ n=2*p.1+3*p.2
  let A : Finset ℕ := if F (n,0) < 14 then {F (n,0)} else ∅
  let B : Finset ℕ := if n%2=0 then {F (n/2,0)} else ∅
  let T := S.filter hit
  have cover : range 14 ⊆ (A ∪ B) ∪ T.image F := by
    intro c hc
    have small := mem_range.mp hc
    obtain ⟨a,r,hr,h,e⟩ := cov c small
    by_cases z : r = 0
    · subst r
      apply mem_union.mpr
      left
      apply mem_union.mpr
      by_cases hn : n = a
      · left
        subst a
        simp [A,e,small]
      · right
        have even : n%2=0 := by omega
        have half : n/2=a := by omega
        simp [B,even,half,e]
    · apply mem_union.mpr
      right
      apply mem_image.mpr
      refine ⟨(a,r),mem_filter.mpr ⟨(mem _).mpr ?_,h⟩,e⟩
      exact ⟨show a < N by omega,hr,show 0 < r by omega,e.symm ▸ small⟩
  have cnt := card_le_card cover
  rw [card_range] at cnt
  have un := card_union_le (A ∪ B) (T.image F)
  have ab := card_union_le A B
  have im : (T.image F).card ≤ T.card := card_image_le
  have ca : A.card + (if 14 ≤ F (n,0) then 1 else 0) = 1 := by
    unfold A
    split_ifs <;> simp <;> omega
  have cb : B.card = (if n%2=0 then 1 else 0) := by
    unfold B
    split <;> simp
  have point (p : ℕ × ℕ) (_ : p ∈ S) :
      (if hit p then 1 else 0 : ℕ) ≤ (if n=p.1 then 1 else 0) +
        (if n=p.1+3*p.2 then 1 else 0) + (if n=2*p.1+3*p.2 then 1 else 0 : ℕ) := by
    unfold hit
    split_ifs <;> omega
  have count := sum_le_sum point
  rw [sum_boole, Nat.cast_id] at count
  change T.card ≤ _ at count
  omega

private theorem tailBound (A : ℕ → ℕ) (D : ℕ)
    (h : ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
      (∑ n ∈ range N, (N-n)*(if 14 ≤ A n then 1 else 0 : ℕ)) ≤ D*N) :
    ∃ B : ℕ, ∀ n : ℕ, A n ≤ B := by
  suffices htail : ∃ t : ℕ, ∀ n ≥ t, A n < 14 by
    obtain ⟨t,ht⟩ := htail
    refine ⟨max 14 ((range t).sup A),fun n => ?_⟩
    by_cases hn : t ≤ n
    · exact le_max_of_le_left (ht n hn).le
    exact le_max_of_le_right (Finset.le_sup (f := A) (mem_range.mpr (by omega)))
  by_contra! no
  let Z (t : ℕ) := (range t).filter fun n => 14 ≤ A n
  have grow (m : ℕ) : ∃ t, m ≤ (Z t).card := by
    induction m with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨n,ge,bad⟩ := no t
      have bigger : (Z t).card < (Z (n+1)).card := by
        apply card_lt_card
        refine ⟨filter_subset_filter _ (range_mono (by omega)),?_⟩
        intro back
        have hn := back (show n ∈ Z (n+1) from
          mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩)
        have := mem_range.mp (mem_filter.mp hn).1
        omega
      exact ⟨n+1,by omega⟩
  obtain ⟨t,ht⟩ := grow (2*D+1)
  obtain ⟨N,large,upper⟩ := h (2*t+1)
  have sub : Z t ⊆ range N := fun _ hn =>
    mem_range.mpr (by have := mem_range.mp (mem_filter.mp hn).1; omega)
  have lower : (Z t).card * (N-t) ≤
      ∑ n ∈ range N, (N-n)*(if 14 ≤ A n then 1 else 0 : ℕ) := by
    have eq : (∑ _n ∈ Z t, (N-t)) = (Z t).card * (N-t) := by simp
    rw [← eq]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro n hn
    have lt := mem_range.mp (mem_filter.mp hn).1
    rw [if_pos (mem_filter.mp hn).2,mul_one]
    omega
  have a := Nat.mul_le_mul_right (N-t) ht
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm] at a
  have b := Nat.mul_le_mul_left D (show N ≤ 2*(N-t) by omega)
  omega

private theorem triangle (N : ℕ) :
    2 * (∑ n ∈ range N, (N-n)) = N*(N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [mul_add,ih]
    ring

private theorem evenWeight (N : ℕ) :
    4 * (∑ n ∈ range N, (N-n)*(if n%2=0 then 1 else 0 : ℕ)) ≤ N^2+4*N := by
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [sum_range_succ',sum_range_succ']
    have e (i : ℕ) : (i+1+1)%2 = i%2 := by omega
    simp only [e,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    have eq : (n+2)^2+4*(n+2) = n^2+4*n+4*n+12 := by ring
    rw [eq]
    norm_num at ih ⊢
    omega

private theorem evalHit (N x : ℕ) :
    (∑ n ∈ range N, (N-n) * (if n=x then 1 else 0 : ℕ)) = N-x := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]
  split <;> omega

private theorem countWeight (F : ℕ × ℕ → ℕ) (N : ℕ)
    (cov : ∀ n c : ℕ, c < 14 → ∃ a r : ℕ, r < 70 ∧
      (n = a ∨ n = a+3*r ∨ n = 2*a+3*r) ∧ F (a,r) = c)
    (U : ℕ → ℕ)
    (u : ∀ T, U T = ∑ p ∈ ((range T) ×ˢ (range 70)).filter
        (fun p => 0 < p.2 ∧ F p < 14), (T-(2*p.1+3*p.2))) :
    13 * (∑ n ∈ range N, (N-n)) +
      (∑ n ∈ range N, (N-n)*(if 14 ≤ F (n,0) then 1 else 0 : ℕ)) ≤
      (∑ n ∈ range N, (N-n)*(if n%2=0 then 1 else 0 : ℕ)) +
      (U (2*N) + U N + N*70*207) := by
  let S := ((range N) ×ˢ (range 70)).filter (fun p => 0 < p.2 ∧ F p < 14)
  have mem (p) : p ∈ S ↔ p.1 < N ∧ p.2 < 70 ∧ 0 < p.2 ∧ F p < 14 := by
    simp only [S,mem_filter,mem_product,mem_range,and_assoc]
  have h := sum_le_sum (s:=range N) (fun n hn =>
    Nat.mul_le_mul_left (N-n) (lowerAt F N n (mem_range.mp hn) (cov n) S mem))
  simp only [mul_add,sum_add_distrib,Finset.mul_sum] at h
  have rev (M : ℕ) :
      (∑ n ∈ range N, (N-n)*M) = M * (∑ n ∈ range N, (N-n)) := by
    rw [← sum_mul,mul_comm]
  rw [rev] at h
  apply le_trans h
  apply Nat.add_le_add_left
  rw [sum_comm,sum_comm (s:=range N),sum_comm (s:=range N)]
  simp only [evalHit]
  have upper : (∑ p ∈ S, (2*N-(2*p.1+3*p.2))) ≤ U (2*N) := by
    rw [u]
    apply sum_le_sum_of_subset
    apply filter_subset_filter
    exact product_subset_product (range_mono (by omega)) (by rfl)
  have lim : S.card ≤ N*70 := by
    exact (card_filter_le _ _).trans (by simp)
  have total : (∑ _p ∈ S, 207) ≤ N*70*207 := by
    simpa using Nat.mul_le_mul_right 207 lim
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add_right upper (U N)) total)
  rw [u N]
  change _ ≤ (∑ p ∈ S, (2*N-(2*p.1+3*p.2))) + (∑ p ∈ S, (N-(2*p.1+3*p.2))) + _
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have bound := (mem p).mp hp
  omega

/-- Every label sees all fourteen colors within a fixed finite width. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ n c : ℕ, c < 14 →
    ∃ a r : ℕ, r < 70 ∧ (n = a ∨ n = a+3*r ∨ n = 2*a+3*r) ∧
      g ![0,r,a+2*r] = c

/-- A weighted upper estimate on strictly ordered triples. Natural
subtraction cuts the summand off at zero. The error constant can be
arbitrarily large but must be independent of the scale. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    let U := fun T : ℕ => ∑ p ∈ ((range T) ×ˢ (range 70)).filter
      (fun p => 0 < p.2 ∧ g ![0,p.2,p.1+2*p.2] < 14), (T-(2*p.1+3*p.2))
    ∃ C j₀ : ℕ, ∀ j ≥ j₀, 4*U (2^j) ≤ 5*(2^j)^2 + C*(2^j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271620.main := by
  intro cover bound
  obtain ⟨g,hg⟩ := exists_grundy
  let F := fun p : ℕ × ℕ => g ![0,p.2,p.1+2*p.2]
  let U := fun T : ℕ => ∑ p ∈ ((range T) ×ˢ (range 70)).filter
    (fun p => 0 < p.2 ∧ F p < 14), (T-(2*p.1+3*p.2))
  obtain ⟨C,j₀,est⟩ := bound g hg
  refine ⟨g,hg,?_⟩
  apply tailBound (fun n => g ![0,0,n]) (C+15000)
  intro L
  let j := L+j₀
  let N := 2^j
  have ge : L ≤ N := le_trans (show L ≤ j by unfold j;omega) Nat.lt_two_pow_self.le
  refine ⟨N,ge,?_⟩
  have v : 4*U N ≤ 5*N^2+C*N := est j (by unfold j;omega)
  have w : 4*U (2*N) ≤ 5*(2*N)^2+C*(2*N) := by
    have h := est (j+1) (by unfold j;omega)
    rw [pow_succ,Nat.mul_comm _ 2] at h
    exact h
  have a := countWeight F N (cover g hg) U (fun _ => rfl)
  have t := triangle N
  have b := evenWeight N
  have e (n) : F (n,0) = g ![0,0,n] := by simp [F]
  simp only [e] at a
  rw [show N*(N+1) = N^2+N by ring] at t
  rw [show (2*N)^2 = 4*N^2 by ring,show C*(2*N) = 2*(C*N) by ring] at w
  rw [Nat.add_mul]
  omega

end OMA.R_oeis_a271620_R3
