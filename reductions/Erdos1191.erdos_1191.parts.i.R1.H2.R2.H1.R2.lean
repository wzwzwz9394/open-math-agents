import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R1.H2.R2.H1.R2 of step Erdos1191.erdos_1191.parts.i.R1.H2.R2.H1
-- Credit: @dchaplinsky

/-!
# Exact populations in geometrically spaced intervals

Source: https://github.com/lefttosolve2/open-math-agents/pull/23514
The step is the regular dyadic case of Erdős 1191(i). The compactness
suggestion in the step notes is due to @tylerdegroff.
Related compactness argument: https://www.erdosproblemaday.com/report/1191

Write P(r) for the number of points through 2^r. We prove that failure
of the assigned step is equivalent to existence of one Sidon set with
2^r / D ≤ r P(r)^2 ≤ C 2^r for every sufficiently large r.

More concretely, fix a spacing L ≥ 4. Start above 2^L and prescribe
exactly the least t with L r t² ≥ 2^r points in each interval
(2^(r-L),2^r], for r = 2L,3L,... . No other count constraints are needed.

* If the assigned step holds, for every L some finite number of blocks
  is impossible. Otherwise compactness supplies a single set with every
  prescribed count. Its two-sided profile contradicts the step.
* If the step fails, there is one infinite witness. For each sufficiently
  large L a subset depending on L meets every quota for that spacing.
  A failed light-window test supplies the lower bound at its right endpoint.

Thus one only needs finite obstructions at arbitrarily large spacings.
This remaining question is H2. The compactness input H1 is proved below.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2_H1_R2

open Finset

/-- Compactness of finite Boolean prefixes, proved by subsequence extraction. -/
def H1 : Prop :=
  ∀ P : ℕ → Finset ℕ → Prop,
    (∀ k : ℕ, ∃ S : Finset ℕ, ∀ n ≤ k, P n (S.filter (· ≤ n))) →
    ∃ A : ℕ → Bool, ∀ n : ℕ, P n ((range (n+1)).filter (fun x => A x = true))

/-- A finite obstruction at arbitrarily large spacings. In a block with
upper endpoint 2^r the prescribed size is the least t with L r t² ≥ 2^r. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ L : ℕ, M ≤ L ∧ 4 ≤ L ∧ ∃ m : ℕ,
    ¬ ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Ioc (2^L) (2^(L+L*m)) ∧
      IsSidon (↑S : Set ℕ) ∧ ∀ i < m,
        let r := L+L*(i+1)
        let t := (S.filter (fun x => 2^(L+L*i) < x ∧ x ≤ 2^r)).card
        2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z

namespace Compact
open Filter Topology

/-- A convergent subsequence of finite witnesses eventually agrees with
its limit on each fixed finite prefix. -/
theorem extract (P : ℕ → Finset ℕ → Prop)
    (h : ∀ k : ℕ, ∃ S : Finset ℕ, ∀ n ≤ k, P n (S.filter (· ≤ n))) :
    ∃ A : ℕ → Bool, ∀ n : ℕ, P n ((Finset.range (n+1)).filter (fun x => A x = true)) := by
  choose S hS using h
  let f (k x : ℕ) := decide (x ∈ S k)
  obtain ⟨A, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq f
  refine ⟨A, fun n => ?_⟩
  have stable : ∀ᶠ k in atTop, ∀ x ∈ Finset.range (n+1), f (φ k) x = A x := by
    refine (eventually_all_finset _).mpr ?_
    intro x _
    have hx := tendsto_pi_nhds.mp hlim x
    rw [nhds_discrete, tendsto_pure] at hx
    exact hx
  obtain ⟨k, hk, agree⟩ := ((eventually_ge_atTop n).and stable).exists
  have eq : ((Finset.range (n+1)).filter (fun x => A x = true)) =
      (S (φ k)).filter (· ≤ n) := by
    ext x
    by_cases hx : x < n+1
    · rw [Finset.mem_filter, ← agree x (Finset.mem_range.mpr hx)]
      simp [f, hx, Nat.le_of_lt_succ hx]
    · simp [hx, show ¬ x ≤ n by omega]
  rw [eq]
  exact hS (φ k) n (hk.trans (hφ.id_le k))

end Compact

theorem compactness : H1 := Compact.extract

/-- A failed test forces growth at the right endpoint. Either the prefix
is already large or the window by itself supplies the lower bound. -/
theorem failed {L r x y z : ℕ} (hx : x ≤ z) (hy : y ≤ z)
    (miss : ¬ (x^2*r ≤ 512*2^r ∧ 2^L*y^2*(r+L) ≤ 2^(r+L))) :
    2^(r+L) ≤ 2^L*z^2*(r+L) := by
  by_cases h : x^2*r ≤ 512*2^r
  · have hh := Nat.le_of_not_ge (fun w => miss ⟨h,w⟩)
    exact hh.trans (by gcongr)
  · have hh : 2^r ≤ x^2*r := by omega
    rw [pow_add,mul_comm (2^r), mul_assoc]
    exact Nat.mul_le_mul_left _ (hh.trans (by gcongr;omega))

theorem restrict_below {S : Finset ℕ} {n b : ℕ} (hb : b ≤ n) :
    (S.filter (· ≤ n)).filter (· ≤ b) = S.filter (· ≤ b) := by
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hb⟩,h.2⟩⟩

theorem regular_of_failure (compact : H1) (neg : ¬ OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1) :
    ∃ (A : ℕ → Bool) (N C D : ℕ), (∀ x, A x = true → 0 < x) ∧
      IsSidon {x | A x = true} ∧ 1 ≤ D ∧
      ∀ r : ℕ, N ≤ r →
        let t := ((range (2^r+1)).filter (fun x => A x = true)).card
        t^2*r ≤ C*2^r ∧ 2^r ≤ D*t^2*r := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1 at neg
  push Not at neg
  obtain ⟨L,C,R,hL,_,hR,bad⟩ := neg
  let P := fun (n : ℕ) (F : Finset ℕ) =>
    (∀ x ∈ F, 0 < x) ∧ IsSidon (↑F : Set ℕ) ∧
    ∀ r : ℕ, R+L ≤ r → 2^r ≤ n →
      let t := (F.filter (· ≤ 2^r)).card
      t^2*r ≤ C*2^r ∧ 2^r ≤ 2^L*t^2*r
  have fin : ∀ k : ℕ, ∃ S : Finset ℕ, ∀ n ≤ k, P n (S.filter (· ≤ n)) := by
    intro k
    obtain ⟨S,hS,sid,upper,miss⟩ := bad (k+2*R+L) (by omega)
    refine ⟨S, fun n hn => ⟨fun x hx => (hS (mem_filter.mp hx).1).1, ?_, ?_⟩⟩
    · exact fun a ha b hb c hc d hd =>
        sid a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 d
          (mem_filter.mp hd).1
    intro r hr hrn
    dsimp only
    rw [restrict_below hrn]
    have lt : r < 2^r := Nat.lt_two_pow_self
    refine ⟨upper r ⟨by omega,by omega⟩,?_⟩
    obtain ⟨j,rfl⟩ : ∃ j, r=j+L := ⟨r-L,by omega⟩
    refine failed (x := (S.filter (· ≤ 2^j)).card)
      (y := (S.filter (fun x => 2^j < x ∧ x ≤ 2^(j+L))).card) ?_ ?_ ?_
    · apply card_le_card
      exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (mem_filter.mp hx).2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · apply card_le_card
      exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩
    · exact fun h => (miss j ⟨by omega, by omega⟩ h.1).not_ge h.2
  obtain ⟨A,hA⟩ := compact P fin
  have mem {x n : ℕ} (h : A x = true) (le : x ≤ n) :
      x ∈ (range (n+1)).filter (fun x => A x = true) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  refine ⟨A,R+L,C,2^L,fun x hx => (hA x).1 x (mem hx le_rfl),?_,Nat.two_pow_pos L,?_⟩
  · intro a ha b hb c hc d hd
    exact (hA (a+b+c+d)).2.1 a (mem ha (by omega)) b (mem hb (by omega))
      c (mem hc (by omega)) d (mem hd (by omega))
  intro r hr
  have endpt := (hA (2^r)).2.2 r hr le_rfl
  have hf : ((range (2^r+1)).filter (fun x => A x = true)).filter (· ≤ 2^r) =
      (range (2^r+1)).filter (fun x => A x = true) := by
    exact filter_true_of_mem fun x hx => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
  dsimp only at endpt
  rwa [hf] at endpt

namespace Windows

/-- Under the cutoff, doubling x alone still falls short of the lower bound. -/
private theorem window {D C L : ℕ} (hD : 1 ≤ D) (cut : 4*D*(2*C+1) < 2^L) :
    ∀ r x z : ℕ, L ≤ r → x^2 * r ≤ C * 2^r →
      2^(r+L) ≤ D * (x+z)^2 * (r+L) → 2^(r+L) ≤ (4*D) * z^2 * (r+L) := by
  intro r x z hr hx lower
  have small : (4*D)*x^2*(r+L) < 2^(r+L) := by
    calc
      _ ≤ (4*D)*x^2*(r+r) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hr _)
      _ = (4*D)*(2*(x^2*r)) := by ring
      _ ≤ (4*D)*(2*(C*2^r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx)
      _ = (4*D*(2*C))*2^r := by ring
      _ < 2^L * 2^r := Nat.mul_lt_mul_of_pos_right
        (lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega : 0 < 4*D)) cut)
        (Nat.two_pow_pos _)
      _ = 2^(r+L) := by rw [← pow_add, Nat.add_comm L r]
  have lt : x < z := by
    by_contra! h
    apply small.not_ge
    apply lower.trans
    calc
      _ ≤ D*(x+x)^2*(r+L) := by gcongr
      _ = (4*D)*x^2*(r+L) := by ring
  apply lower.trans
  calc
    _ ≤ D*(z+z)^2*(r+L) := by gcongr
    _ = (4*D)*z^2*(r+L) := by ring

theorem given {D C L : ℕ} (hD : 1 ≤ D) (hDL : 4*D ≤ L) (cut : 4*D*(2*C+1) < 2^L) :
    ∀ r x z : ℕ, L ≤ r → x^2 * r ≤ C * 2^r →
      2^(r+L) ≤ D * (x+z)^2 * (r+L) → 2^(r+L) ≤ L*z^2*(r+L) := by
  intro r x z hr hx lower
  exact (window hD cut r x z hr hx lower).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDL))

theorem wide {D C : ℕ} (hD : 1 ≤ D) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ r x y : ℕ, L ≤ r → x^2 * r ≤ C * 2^r →
      2^(r+L) ≤ D * (x+y)^2 * (r+L) → 2^r < y^2 * (r+L) := by
  let L := Nat.log 2 (4*D*(2*C+1)) + 1
  have cut : 4*D*(2*C+1) < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  have gap : 4*D < 2^L := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) cut
  refine ⟨L, Nat.succ_pos _, ?_⟩
  intro r x y hr hx lower
  apply Nat.lt_of_mul_lt_mul_left (a := 4*D)
  calc
    _ < 2^L * 2^r := Nat.mul_lt_mul_of_pos_right gap (Nat.two_pow_pos _)
    _ = 2^(r+L) := by rw [← pow_add, Nat.add_comm L r]
    _ ≤ (4*D)*y^2*(r+L) := window hD cut r x y hr hx lower
    _ = (4*D)*(y^2*(r+L)) := Nat.mul_assoc _ _ _

end Windows

namespace Thin

/-- Choose subsets independently inside the disjoint half-open intervals. -/
theorem select (A : ℕ → Bool) (a t : ℕ → ℕ) (inc : StrictMono a)
    (h : ∀ i, t i ≤ ((Finset.Ioc (a i) (a (i+1))).filter (fun x => A x = true)).card) :
    ∃ B : ℕ → Bool, (∀ x, B x = true → A x = true) ∧
      (∀ x, B x = true → a 0 < x) ∧
      ∀ i, ((Finset.Ioc (a i) (a (i+1))).filter (fun x => B x = true)).card = t i := by
  classical
  choose S sub card using fun i => Finset.exists_subset_card_eq (h i)
  let B (x : ℕ) := decide (∃ i, x ∈ S i)
  have spec (x : ℕ) : B x = true ↔ ∃ i, x ∈ S i := decide_eq_true_iff
  have inside {i x : ℕ} (hx : x ∈ S i) : a i < x ∧ x ≤ a (i+1) :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp (sub i hx)).1
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (spec x).mp hx
    exact (Finset.mem_filter.mp (sub i hi)).2
  · intro x hx
    obtain ⟨i,hi⟩ := (spec x).mp hx
    exact (inc.monotone (Nat.zero_le i)).trans_lt (inside hi).1
  intro i
  rw [← card i]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_Ioc, spec]
  constructor
  · rintro ⟨⟨lo,hi⟩,j,hj⟩
    obtain ⟨jl,ju⟩ := inside hj
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (jl.not_ge (hi.trans (inc.monotone lt))).elim
    · exact eq.symm ▸ hj
    · exact (lo.not_ge (ju.trans (inc.monotone gt))).elim
  · exact fun hx => ⟨inside hx, i, hx⟩

/-- The smallest integer count meeting the quadratic target. -/
theorem size (D r : ℕ) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∃ t : ℕ, 2^r ≤ D*t^2*r ∧ ∀ z, 2^r ≤ D*z^2*r → t ≤ z := by
  have ex : ∃ t : ℕ, 2^r ≤ D*t^2*r := by
    refine ⟨2^r, ?_⟩
    calc
      (2:ℕ)^r ≤ (2^r)^2 := by
        rw [sq]
        exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.two_pow_pos r)
      _ ≤ D*(2^r)^2 := le_mul_of_one_le_left (Nat.zero_le _) hD
      _ ≤ D*(2^r)^2*r := le_mul_of_one_le_right (Nat.zero_le _) hr
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hz => Nat.find_min' ex hz⟩

end Thin

theorem add_counts (A : ℕ → Bool) {x y : ℕ} (le : x ≤ y) :
    ((range (x+1)).filter (fun j => A j = true)).card +
      ((Ioc x y).filter (fun j => A j = true)).card =
    ((range (y+1)).filter (fun j => A j = true)).card := by
  have eq : range (y+1) = range (x+1) ∪ Ioc x y := by
    ext j
    simp only [mem_union,mem_range,mem_Ioc]
    omega
  rw [eq, filter_union, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro i hi hj
  have a := mem_range.mp (mem_filter.mp hi).1
  have b := (mem_Ioc.mp (mem_filter.mp hj).1).1
  omega

/-- Every sufficiently large spacing works. Thinning does not create
any collisions between sums, even across different blocks. -/
theorem prescribe (A : ℕ → Bool) (sid : IsSidon {x | A x = true}) (N C D : ℕ)
    (hD : 1 ≤ D)
    (profile : ∀ r : ℕ, N ≤ r →
      let t := ((range (2^r+1)).filter (fun x => A x = true)).card
      t^2*r ≤ C*2^r ∧ 2^r ≤ D*t^2*r)
    (L : ℕ) (hN : N ≤ L) (hDL : 4*D ≤ L) (cut : 4*D*(2*C+1) < 2^L) :
    ∃ B : ℕ → Bool, (∀ x, B x = true → 2^L < x) ∧ IsSidon {x | B x = true} ∧
      ∀ i : ℕ, let r := L+L*(i+1)
               let t := ((Ioc (2^(L+L*i)) (2^r)).filter (fun x => B x = true)).card
               2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z := by
  let a := fun i : ℕ => 2^(L+L*i)
  have lp : 0 < L := by omega
  have inc : StrictMono a := fun _ _ h => Nat.pow_lt_pow_right (by decide)
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h lp) _)
  choose t lower least using fun i : ℕ =>
    Thin.size L (L+L*(i+1)) lp (by omega)
  have enough (i : ℕ) :
      t i ≤ ((Ioc (a i) (a (i+1))).filter (fun x => A x = true)).card := by
    have e : L+L*(i+1) = L+L*i+L := by ring
    let r := L+L*i
    have hr : L ≤ r := Nat.le_add_right _ _
    have c := add_counts A (inc (Nat.lt_succ_self i)).le
    dsimp only [a] at c ⊢
    apply least
    rw [e] at c ⊢
    apply Windows.given hD hDL cut r _ _ hr (profile r (hN.trans hr)).1
    rw [c]
    exact (profile (r+L) (by omega)).2
  obtain ⟨B,hsub,hpos,count⟩ := Thin.select A a t inc enough
  refine ⟨B,?_,?_,?_⟩
  · simpa [a] using hpos
  · exact fun a ha b hb c hc d hd =>
      sid a (hsub _ ha) b (hsub _ hb) c (hsub _ hc) d (hsub _ hd)
  intro i
  dsimp only
  rw [show ((Ioc (2^(L+L*i)) (2^(L+L*(i+1)))).filter
      (fun x => B x = true)).card = t i from count i]
  exact ⟨lower i,least i⟩

theorem finite_blocks {L : ℕ} (B : ℕ → Bool) (hpos : ∀ x, B x = true → 2^L < x)
    (sid : IsSidon {x | B x = true})
    (block : ∀ i : ℕ, let r := L+L*(i+1)
                      let t := ((Ioc (2^(L+L*i)) (2^r)).filter (fun x => B x = true)).card
                      2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z) (m : ℕ) :
    ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Ioc (2^L) (2^(L+L*m)) ∧
      IsSidon (↑S : Set ℕ) ∧ ∀ i < m,
        let r := L+L*(i+1)
        let t := (S.filter (fun x => 2^(L+L*i) < x ∧ x ≤ 2^r)).card
        2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z := by
  let S := (range (2^(L+L*m)+1)).filter (fun x => B x = true)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hpos _ (mem_filter.mp hx).2, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)⟩
  · exact fun a ha b hb c hc d hd =>
      sid a (mem_filter.mp ha).2 b (mem_filter.mp hb).2 c (mem_filter.mp hc).2 d
        (mem_filter.mp hd).2
  intro i hi
  have le : 2^(L+L*(i+1)) ≤ 2^(L+L*m) := by gcongr <;> omega
  have eq : S.filter (fun x => 2^(L+L*i) < x ∧ x ≤ 2^(L+L*(i+1))) =
      (Ioc (2^(L+L*i)) (2^(L+L*(i+1)))).filter (fun x => B x = true) := by
    ext j
    simp only [S,mem_filter,mem_range,mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Nat.lt_succ_of_le (h.1.2.trans le),h.2⟩,h.1⟩⟩
  dsimp only
  rw [eq]
  exact block i

theorem suffices_blocks (h : H1) (g : H2) : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1 := by
  by_contra neg
  obtain ⟨A,N,C,D,_,sid,hD,prof⟩ := regular_of_failure h neg
  obtain ⟨L,hl,_,m,bad⟩ := g (N+4*D+4*D*(2*C+1))
  have cut : 4*D*(2*C+1) < 2^L :=
    lt_of_le_of_lt (by omega : 4*D*(2*C+1) ≤ L) Nat.lt_two_pow_self
  obtain ⟨B,hpos,hsid,hblock⟩ := prescribe A sid N C D hD prof L (by omega) (by omega) cut
  exact bad (finite_blocks B hpos hsid hblock m)

namespace Normalize

private theorem quota_upper {D t r : ℕ} (hD : 1 ≤ D)
    (least : ∀ z : ℕ, 2^r ≤ D*z^2*r → t ≤ z) : t^2*r ≤ 4*2^r := by
  by_cases small : t ≤ 1
  · have h := Nat.mul_le_mul_right r (Nat.pow_le_pow_left small 2)
    have h' : r < 2^r := Nat.lt_two_pow_self
    norm_num at h
    omega
  have fail : D*(t-1)^2*r < 2^r := lt_of_not_ge (fun h => by
    have := least (t-1) h
    omega)
  calc
    t^2*r ≤ (2*(t-1))^2*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4*((t-1)^2*r) := by ring
    _ ≤ 4*(D*(t-1)^2*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ hD))
    _ ≤ _ := Nat.mul_le_mul_left _ fail.le

private theorem advance {x t r L : ℕ} (hL : 4 ≤ L) (hr : L ≤ r)
    (hx : x^2*r ≤ 16*2^r) (ht : t^2*(r+L) ≤ 4*2^(r+L)) :
    (x+t)^2*(r+L) ≤ 16*2^(r+L) := by
  have grow : 16*2^r ≤ 2^(r+L) := by
    rw [add_comm r L, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hL)
  have old : x^2*(r+L) ≤ 2*2^(r+L) := by
    calc
      _ ≤ x^2*(2*r) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(x^2*r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hx.trans grow)
  have sq : (x+t)^2 ≤ 2*(x^2+t^2) := by nlinarith only [two_mul_le_add_sq x t]
  apply (Nat.mul_le_mul_right (r+L) sq).trans
  rw [mul_assoc, add_mul]
  omega

theorem bounds (P : ℕ → ℕ) (mono : Monotone P) {L D R : ℕ}
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hR : L ≤ R) (zero : P R = 0)
    (quota : ∀ i : ℕ, let r := R+L*(i+1); let t := P r - P (R+L*i)
      2^r ≤ D*t^2*r ∧ ∀ z : ℕ, 2^r ≤ D*z^2*r → t ≤ z) :
    ∀ r : ℕ, R+L ≤ r → (P r)^2*r ≤ (16*2^L)*2^r ∧ 2^r ≤ (D*2^L)*(P r)^2*r := by
  have upper (i : ℕ) : (P (R+L*i))^2 * (R+L*i) ≤ 16*2^(R+L*i) := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      have q := quota_upper hD (quota i).2
      rw [Nat.mul_succ, ← add_assoc] at q ⊢
      have ha := advance hL (hR.trans (Nat.le_add_right R (L*i))) ih q
      rw [Nat.add_sub_of_le (mono (Nat.le_add_right _ _))] at ha
      exact ha
  intro r hr
  let i := (r-R)/L
  have pos : 0 < L := by omega
  have hi : 1 ≤ i := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have low : R+L*i ≤ r := by
    have h : L*i ≤ r-R := Nat.mul_div_le _ _
    omega
  have high : r < R+L*(i+1) := by
    have h : r-R < L*(i+1) := Nat.lt_mul_div_succ _ pos
    omega
  constructor
  · have top : R+L*(i+1) ≤ L+r := by rw [Nat.mul_succ]; omega
    calc
      _ ≤ (P (R+L*(i+1)))^2 * (R+L*(i+1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (mono high.le) _) high.le
      _ ≤ _ := upper (i+1)
      _ ≤ 16*2^(L+r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) top)
      _ = _ := by rw [pow_add, mul_assoc]
  · have bottom : r ≤ L+(R+L*i) := by rw [Nat.mul_succ] at high; omega
    have q := (quota (i-1)).1
    rw [Nat.sub_add_cancel hi] at q
    have inc : P (R+L*i) - P (R+L*(i-1)) ≤ P r :=
      (Nat.sub_le _ _).trans (mono low)
    calc
      2^r ≤ 2^(L+(R+L*i)) := Nat.pow_le_pow_right (by decide) bottom
      _ = 2^L * 2^(R+L*i) := by rw [pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ q
      _ ≤ 2^L * (D*(P r)^2*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left D (Nat.pow_le_pow_left inc _)) low)
      _ = _ := by ring

end Normalize

open Finset

/-- The finite witnesses need not be nested. A prefix ending at n
retains every exact quota whose upper endpoint is at most n. -/
theorem compact_quota (L : ℕ) (hL : 4 ≤ L)
    (finite : ∀ m : ℕ, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ Set.Ioc (2^L) (2^(L+L*m)) ∧ IsSidon (↑S : Set ℕ) ∧
      ∀ i < m, let r := L+L*(i+1)
               let t := (S.filter (fun x => 2^(L+L*i) < x ∧ x ≤ 2^r)).card
               2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z) :
    ∃ A : ℕ → Bool, (∀ x, A x = true → 2^L < x) ∧ IsSidon {x | A x = true} ∧
      ∀ i : ℕ, let r := L+L*(i+1)
               let t := ((Finset.Ioc (2^(L+L*i)) (2^r)).filter (fun x => A x = true)).card
               2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z := by
  let bound (i : ℕ) := (2:ℕ)^(L+L*i)
  let quota (i t : ℕ) := let r := L+L*(i+1)
                         2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z
  let P (n : ℕ) (F : Finset ℕ) :=
    (∀ x ∈ F, 2^L < x) ∧ IsSidon (↑F : Set ℕ) ∧
    ∀ i, bound (i+1) ≤ n →
      quota i (F.filter (fun x => bound i < x ∧ x ≤ bound (i+1))).card
  have witnesses (k : ℕ) : ∃ S : Finset ℕ, ∀ n ≤ k, P n (S.filter (· ≤ n)) := by
    obtain ⟨S,inside,sidon,counts⟩ := finite k
    refine ⟨S, ?_⟩
    intro n hn
    have sub {x : ℕ} (hx : x ∈ S.filter (· ≤ n)) : x ∈ S := (mem_filter.mp hx).1
    refine ⟨fun _ hx => (inside (sub hx)).1, ?_, ?_⟩
    · intro a ha b hb c hc d hd
      exact @sidon a (sub ha) b (sub hb) c (sub hc) d (sub hd)
    intro i hi
    have subindex : i < k := by
      have linear : i+1 ≤ L*(i+1) := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
      have exp : L+L*(i+1) < bound (i+1) := Nat.lt_pow_self (by decide : 1 < 2)
      omega
    have eq : (S.filter (· ≤ n)).filter (fun x => bound i < x ∧ x ≤ bound (i+1)) =
        S.filter (fun x => bound i < x ∧ x ≤ bound (i+1)) := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.2.trans hi⟩,h.2⟩⟩
    rw [eq]
    exact counts i subindex
  obtain ⟨A,hA⟩ := Compact.extract P witnesses
  have mem {x n : ℕ} (hx : A x = true) (hle : x ≤ n) :
      x ∈ (range (n+1)).filter (fun y => A y = true) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hx⟩
  refine ⟨A, fun x hx => (hA x).1 x (mem hx le_rfl), ?_, ?_⟩
  · intro a ha b hb c hc d hd
    exact @(hA (a+b+c+d)).2.1 a (mem ha (by omega)) b (mem hb (by omega))
      c (mem hc (by omega)) d (mem hd (by omega))
  intro i
  have counts := (hA (bound (i+1))).2.2 i le_rfl
  have eq : ((range (bound (i+1)+1)).filter (fun x => A x = true)).filter
        (fun x => bound i < x ∧ x ≤ bound (i+1)) =
      (Finset.Ioc (bound i) (bound (i+1))).filter (fun x => A x = true) := by
    ext x
    simp only [mem_filter,mem_range,mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Nat.lt_succ_of_le h.1.2,h.2⟩,h.1⟩⟩
  rw [eq] at counts
  exact counts

open Finset

theorem forbid (h : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1) (A : ℕ → Bool) (pos : ∀ x, A x = true → 0 < x)
    (sid : IsSidon {x | A x = true}) (N C D : ℕ) (hD : 1 ≤ D)
    (profile : ∀ r : ℕ, N ≤ r →
      let t := ((range (2^r+1)).filter (fun x => A x = true)).card
      t^2*r ≤ C*2^r ∧ 2^r ≤ D*t^2*r) : False := by
  obtain ⟨L,hL,wide⟩ := Windows.wide (C := C) hD
  let R₁ := max N (max 86 (4*L))
  obtain ⟨K,hK,obstruction⟩ := h L (max 512 C) R₁ hL (le_max_left _ _) (le_max_right _ _)
  let F (r : ℕ) := (range (2^r+1)).filter (fun x => A x = true)
  let S := F K
  have mem {x r : ℕ} : x ∈ F r ↔ x ≤ 2^r ∧ A x = true := by
    simp [F]
  have sub : (↑S : Set ℕ) ⊆ Set.Icc 1 (2^K) :=
    fun x hx => ⟨pos x (mem.mp hx).2, (mem.mp hx).1⟩
  have sidS : IsSidon (↑S : Set ℕ) := by
    intro i hi j hj k hk t ht
    exact sid i (mem.mp hi).2 j (mem.mp hj).2 k (mem.mp hk).2 t (mem.mp ht).2
  have cut (k r : ℕ) (hr : r ≤ k) : (F k).filter (· ≤ 2^r) = F r := by
    have le : 2^r ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hr
    ext x
    rw [mem_filter, mem, mem]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans le, h.2⟩, h.1⟩⟩
  have start : N ≤ R₁ := le_max_left _ _
  have bound : 4*L ≤ R₁ := (le_max_right _ _).trans (le_max_right _ _)
  have upper (r : ℕ) (hr : r ∈ Set.Icc R₁ (K-L)) :
      (S.filter (· ≤ 2^r)).card^2*r ≤ max 512 C * 2^r := by
    rw [show S = F K from rfl, cut K r (hr.2.trans (Nat.sub_le _ _))]
    exact (profile r (start.trans hr.1)).1.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  obtain ⟨r,⟨hr,ht⟩,_,small⟩ := obstruction S sub sidS upper
  let W := S.filter (fun a => 2^r < a ∧ a ≤ 2^(r+L))
  have top : r+L ≤ K := by omega
  have win : ((F (r+L)).filter (fun x => ¬x ≤ 2^r)) = W := by
    rw [← cut K _ top]
    ext x
    simp only [W, S, mem_filter, not_le]
    tauto
  have left := cut (r+L) r (Nat.le_add_right _ _)
  have count := card_filter_add_card_filter_not (s := F (r+L)) (fun x => x ≤ 2^r)
  rw [left,win] at count
  have lower : 2^(r+L) ≤ D*((F r).card + W.card)^2*(r+L) := by
    rw [count]
    exact (profile _ (by omega)).2
  have big := wide r (F r).card W.card (by omega) (profile r (by omega)).1 lower
  change 2^L * W.card^2 * (r+L) ≤ 2^(r+L) at small
  rw [mul_assoc, add_comm r L, pow_add, add_comm L r] at small
  exact big.not_ge (Nat.le_of_mul_le_mul_left small (Nat.two_pow_pos _))

/-- If the finite-window assertion is true, each fixed spacing eventually
fails, regardless of how its finite witnesses are chosen. -/
theorem every_spacing (h : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1) (L : ℕ) (hL : 4 ≤ L) :
    ∃ m : ℕ, ¬ ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Ioc (2^L) (2^(L+L*m)) ∧
      IsSidon (↑S : Set ℕ) ∧ ∀ i < m,
        let r := L+L*(i+1)
        let t := (S.filter (fun x => 2^(L+L*i) < x ∧ x ≤ 2^r)).card
        2^r ≤ L*t^2*r ∧ ∀ z : ℕ, 2^r ≤ L*z^2*r → t ≤ z := by
  by_contra! hfin
  obtain ⟨A,pos,sid,quota⟩ := compact_quota L hL hfin
  let P (r : ℕ) := ((range (2^r+1)).filter (fun x => A x = true)).card
  have mono : Monotone P := by
    intro i j ij
    have le : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) ij
    exact card_le_card (filter_subset_filter _ (range_mono (Nat.succ_le_succ le)))
  have zero : P L = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    have small : x ≤ 2^L := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
    exact small.not_gt (pos _ (mem_filter.mp hx).2)
  apply forbid h A (fun x hx => lt_trans (Nat.two_pow_pos _) (pos x hx)) sid
    (L+L) (16*2^L) (L*2^L) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  apply Normalize.bounds P mono hL (by omega) le_rfl zero
  intro i
  have lt : 2^(L+L*i) ≤ 2^(L+L*(i+1)) := by gcongr <;> omega
  have eq := add_counts A lt
  dsimp only [P]
  rw [← eq, Nat.add_sub_cancel_left]
  exact quota i

theorem exact_reduction : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1 ↔ H2 := by
  refine ⟨?_, suffices_blocks compactness⟩
  intro h M
  exact ⟨max M 4, le_max_left _ _, le_max_right _ _, every_spacing h _ (le_max_right _ _)⟩

/-- Two-sided bounds at the critical order are precisely the obstruction
to the regular finite step. -/
theorem regular_iff :
    ¬ OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1 ↔
      ∃ (A : ℕ → Bool) (N C D : ℕ), (∀ x, A x = true → 0 < x) ∧
        IsSidon {x | A x = true} ∧ 1 ≤ D ∧
        ∀ r : ℕ, N ≤ r →
          let t := ((range (2^r+1)).filter (fun x => A x = true)).card
          t^2*r ≤ C*2^r ∧ 2^r ≤ D*t^2*r := by
  refine ⟨regular_of_failure compactness,?_⟩
  rintro ⟨A,N,C,D,pos,sid,hD,prof⟩ h
  exact forbid h A pos sid N C D hD prof

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2.H1 := by
  exact suffices_blocks

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R2_H1_R2
