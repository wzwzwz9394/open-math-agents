import OMAReductions.R_oeis_a397150_R1_H3_R1
import Mathlib

/-!
# Average Euclidean cost for all pairs below a height bound

Credit: @ddanila. The sampling reduction is by @Zihanbubu, see
https://github.com/lefttosolve2/open-math-agents/pull/376246 and https://oeis.org/A397150.
For background on this classical average, see "The Number of Steps in the
Euclidean Algorithm", https://www.sciencedirect.com/science/article/pii/S0022314X84710882.

Sum the cost over triangles a*u + b*v ≤ n with 0 < v < u. A division step
acts on the weights by (a,b) ↦ (b+a*r,a). Every primitive interior state
occurs exactly once, so the recurrence telescopes. Two boundary states
produce a factor of two, cancelled by the half-area of the triangles.
Reflection gives upper and lower bounds whose total error is at most 4n².

Dropping coprimality from the resulting area sum gives harmonic sums
with leading term log(2) log(n). Grouping pairs by their gcd and applying
dominated convergence gives the factor 1/ζ(2). This needs no uniform
asymptotic for the cost at any individual denominator.
-/

open Finset Filter OMA.S_oeis_a397150
open scoped Topology
noncomputable section
namespace MeanCost

def pairs (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.2 < p.1

theorem mem_pairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs n ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ n := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  omega

theorem rows (n : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ pairs n, f p = ∑ u ∈ Icc 1 n, ∑ v ∈ Ico 1 u, f (u,v) := by
  rw [pairs, sum_filter, sum_product]
  refine sum_congr rfl fun u hu => ?_
  change ∑ v ∈ Icc 1 n, (if v < u then f (u, v) else 0) = _
  rw [← sum_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_Icc, mem_Ico]
  have := mem_Icc.mp hu
  omega

def cost (u v : ℕ) : ℝ := (cfList u v).length

theorem fuel (v u f : ℕ) (h : v < f) : cfAux f u v = cfList u v := by
  induction v using Nat.strong_induction_on generalizing u f with
  | h v ih =>
    cases f with
    | zero => omega
    | succ k =>
      by_cases hv : v = 0
      · simp [hv, cfList, cfAux]
      have hv' := Nat.mod_lt u (show 0 < v by omega)
      unfold cfList
      simp only [cfAux, if_neg hv]
      rw [ih _ hv' v k (by omega), ih _ hv' v v hv']

@[simp] theorem cost_zero (u : ℕ) : cost u 0 = 0 := by
  simp [cost, cfList, cfAux]

theorem cost_step (u v : ℕ) (hv : 0 < v) : cost u v = 1 + cost v (u % v) := by
  unfold cost
  rw [cfList, cfAux, if_neg (by omega), fuel _ _ _ (Nat.mod_lt u hv)]
  simp [add_comm]

def tri (n a b : ℕ) := (pairs n).filter fun p => a * p.1 + b * p.2 ≤ n

theorem mem_tri {n a b : ℕ} {p : ℕ × ℕ} :
    p ∈ tri n a b ↔ p ∈ pairs n ∧ a * p.1 + b * p.2 ≤ n :=
  mem_filter

def C (n a b : ℕ) := ∑ p ∈ tri n a b, cost p.1 p.2
def G (n a b : ℕ) : ℝ := (tri n a b).card

theorem C_large {n a : ℕ} (b : ℕ) (h : n < a) : C n a b = 0 := by
  have he : tri n a b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp', he⟩ := mem_tri.mp hp
    obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp hp'
    have := Nat.mul_le_mul_left a (show 1 ≤ p.1 by omega)
    omega
  simp [C, he]

theorem flat (s n : ℕ) (f : ℕ → List ℕ) :
    (((List.range' s n).flatMap f).length : ℝ) =
    ∑ k ∈ Ico s (s+n), ((f k).length : ℝ) := by
  have ht : (List.range' s n).toFinset = Ico s (s+n) := by
    ext x
    simp [List.mem_range'_1]
  rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_range'), ht, Nat.cast_sum]

theorem block_length (m : ℕ) : ((block m).length : ℝ) = C (m+1) 1 0 := by
  have ht : tri (m+1) 1 0 = pairs (m+1) := by
    ext p
    simp [mem_tri, mem_pairs]
  rw [block, flat, C, ht, rows]
  have he : Icc 1 (m+1) = insert 1 (Ico 2 (2+m)) := by
    ext i
    simp only [mem_Icc, mem_insert, mem_Ico]
    omega
  rw [he, sum_insert (by simp)]
  simp only [Ico_self, sum_empty, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Ico.mp hi
  rw [flat, show 1 + (i-1) = i by omega]
  rfl

/-- Reindex nonterminal divisions by the quotient and the next pair of inputs. -/
theorem divide (n : ℕ) (f : ℕ → ℕ → ℝ)
    (hbig : ∀ u v, n < u → f u v = 0)
    (hdone : ∀ u v, u % v = 0 → f u v = 0) :
    ∑ p ∈ pairs n, f p.1 p.2 =
      ∑ r ∈ Icc 1 n, ∑ p ∈ pairs n, f (p.2 + p.1 * r) p.1 := by
  let s := (pairs n).filter fun p => p.1 % p.2 ≠ 0
  let t := (Icc 1 n ×ˢ pairs n).filter fun p => p.2.2 + p.2.1 * p.1 ≤ n
  calc
    _ = ∑ p ∈ s, f p.1 p.2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp h
      exact hdone _ _ (by simpa [s, hp] using h)
    _ = ∑ p ∈ t, f (p.2.2 + p.2.1 * p.1) p.2.1 := by
      refine sum_nbij' (fun p => (p.1 / p.2, p.2, p.1 % p.2))
        (fun p => (p.2.2 + p.2.1 * p.1, p.2.1)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨u,v⟩ h
        simp only [s, mem_filter, mem_pairs] at h
        obtain ⟨⟨hv, hvu, hu⟩, hmod⟩ := h
        have hq := Nat.div_pos hvu.le hv
        have hq' := Nat.div_le_self u v
        have hm := Nat.mod_lt u hv
        simp only [t, mem_filter, mem_product, mem_Icc, mem_pairs]
        have := Nat.div_add_mod u v
        omega
      · rintro ⟨r,x,y⟩ h
        simp only [t, mem_filter, mem_product, mem_Icc, mem_pairs] at h
        obtain ⟨⟨⟨hr,_⟩, hy, hyx, _⟩, hl⟩ := h
        have hx := Nat.mul_le_mul_left x hr
        simp only [s, mem_filter, mem_pairs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyx]
        omega
      · rintro ⟨u,v⟩ _
        simp [Nat.mod_add_div]
      · rintro ⟨r,x,y⟩ h
        simp only [t, mem_filter, mem_product, mem_Icc, mem_pairs] at h
        obtain ⟨⟨_, hy, hyx, _⟩, _⟩ := h
        have hx : 0 < x := by omega
        simp [Nat.add_mul_div_left _ _ hx, Nat.div_eq_of_lt hyx, Nat.mod_eq_of_lt hyx]
      · rintro ⟨u,v⟩ _
        simp [Nat.mod_add_div]
    _ = ∑ p ∈ Icc 1 n ×ˢ pairs n, f (p.2.2 + p.2.1 * p.1) p.2.1 := by
      apply sum_subset (filter_subset _ _)
      intro p hp h
      exact hbig _ _ (by simpa [t, hp] using h)
    _ = _ := sum_product _ _ _

/-- Transposition of one division step to the linear constraint. -/
theorem recurrence (n a b : ℕ) (ha : 0 < a) :
    C n a b = G n a b + ∑ r ∈ Icc 1 n, C n (b + a*r) a := by
  let f := fun u v : ℕ => if a*u+b*v ≤ n then cost v (u%v) else 0
  have hbig : ∀ u v, n < u → f u v = 0 := by
    intro u v hu
    have := Nat.mul_le_mul_right u ha
    exact if_neg (by omega)
  have hdone : ∀ u v, u % v = 0 → f u v = 0 := by
    intro u v hm
    simp [f, hm]
  calc
    _ = ∑ p ∈ tri n a b, (1 + cost p.2 (p.1%p.2)) := by
      refine sum_congr rfl fun p hp => ?_
      exact cost_step _ _ (mem_pairs.mp (mem_tri.mp hp).1).1
    _ = G n a b + ∑ p ∈ pairs n, f p.1 p.2 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      unfold G tri
      rw [sum_filter]
    _ = _ := by
      rw [divide n f hbig hdone]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      rw [C, tri, sum_filter]
      refine sum_congr rfl fun p hp => ?_
      have h := (mem_pairs.mp hp).2.1
      simp only [f, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
      rw [show a * (p.2 + p.1 * r) + b * p.1 = (b+a*r)*p.1 + a*p.2 by ring]

def prim (n : ℕ) := (pairs n).filter fun p => p.1.Coprime p.2

theorem mem_prim {n : ℕ} {p : ℕ × ℕ} :
    p ∈ prim n ↔ p ∈ pairs n ∧ p.1.Coprime p.2 := mem_filter

/-- After summing over coprime weights, division gives every interior
state exactly once. Only the states of the form (a,1) remain. -/
theorem cancel_states (n : ℕ) :
    ∑ p ∈ prim n, C n p.1 p.2 =
      (∑ a ∈ Icc 2 n, C n a 1) +
        ∑ p ∈ prim n, ∑ r ∈ Icc 1 n, C n (p.2 + p.1*r) p.1 := by
  let f := fun u v : ℕ => if v ≠ 1 ∧ u.Coprime v then C n u v else 0
  have hbig : ∀ u v, n < u → f u v = 0 := by
    intro u v hu
    simp [f, C_large v hu]
  have hdone : ∀ u v, u % v = 0 → f u v = 0 := by
    intro u v hm
    have hc : u.Coprime v → v = 1 := by
      intro h
      have hd : v ∣ u := Nat.dvd_of_mod_eq_zero hm
      exact Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl v))
    exact if_neg fun h => h.1 (hc h.2)
  calc
    _ = (∑ p ∈ pairs n with p.2 = 1, C n p.1 1) +
          ∑ p ∈ pairs n, f p.1 p.2 := by
      rw [prim, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p.2 = 1 <;> simp [h, f]
    _ = _ := by
      rw [divide n f hbig hdone, sum_comm (s := prim n)]
      congr 1
      · refine sum_nbij' Prod.fst (fun a => (a,1)) ?_ ?_ ?_ (by intros; rfl) (by intros; rfl)
        · intro p hp
          simp only [mem_filter, mem_pairs] at hp
          rw [mem_Icc]
          omega
        · intro a ha
          simp only [mem_Icc] at ha
          simp [mem_pairs]
          omega
        · rintro ⟨a,b⟩ h
          simp only [mem_filter] at h
          simp [h.2]
      · refine sum_congr rfl fun r _ => ?_
        rw [prim, sum_filter]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hv, hvu, _⟩ := mem_pairs.mp hp
        have h : p.1 ≠ 1 := by omega
        simp [f, h, Nat.coprime_add_mul_left_left, Nat.coprime_comm (m := p.2)]

theorem primitive_boundary (n : ℕ) :
    ∑ p ∈ prim n, G n p.1 p.2 = ∑ a ∈ Icc 2 n, C n a 1 := by
  have h := cancel_states n
  have h' : ∑ p ∈ prim n, C n p.1 p.2 =
      ∑ p ∈ prim n, (G n p.1 p.2 + ∑ r ∈ Icc 1 n, C n (p.2+p.1*r) p.1) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hv, hvu, _⟩ := mem_pairs.mp (mem_prim.mp hp).1
    exact recurrence _ _ _ (by omega)
  rw [sum_add_distrib] at h'
  exact add_right_cancel (h'.symm.trans h)

theorem identity (n : ℕ) (hn : 1 ≤ n) :
    C n 1 0 = G n 1 0 + G n 1 1 + 2 * ∑ p ∈ prim n, G n p.1 p.2 := by
  have ha : Icc 1 n = insert 1 (Icc 2 n) := by
    ext a
    simp only [mem_insert, mem_Icc]
    omega
  have hb : ∑ r ∈ Icc 1 n, C n (1+r) 1 = ∑ a ∈ Icc 2 n, C n a 1 := by
    calc
      _ = ∑ a ∈ Icc 2 (n+1), C n a 1 := by
        refine sum_nbij' (fun r => 1+r) (fun a => a-1) ?_ ?_ ?_ ?_ ?_ <;>
          simp [mem_Icc] <;> omega
      _ = _ := by
        rw [sum_Icc_succ_top (by omega), C_large 1 (by omega), add_zero]
  have h0 := recurrence n 1 0 (by decide)
  have h1 := recurrence n 1 1 (by decide)
  simp only [one_mul, zero_add] at h0 h1
  rw [ha, sum_insert (by simp)] at h0
  rw [hb] at h1
  rw [primitive_boundary, h0, h1]
  ring

def box (d v : ℕ) := Icc 1 d ×ˢ Icc 1 v

def part (n a b d v : ℕ) := (box d v).filter fun p => a*p.1 + b*p.2 ≤ n

theorem mem_box {d v : ℕ} {p : ℕ × ℕ} :
    p ∈ box d v ↔ (1 ≤ p.1 ∧ p.1 ≤ d) ∧ (1 ≤ p.2 ∧ p.2 ≤ v) := by
  simp [box]

/-- Replace u > v by positive coordinates (u-v,v). -/
theorem shear (n a b : ℕ) (ha : 0 < a) :
    (tri n a b).card = (part n a (a+b) (n/a) (n/(a+b))).card := by
  refine card_nbij' (fun p => (p.1-p.2,p.2)) (fun p => (p.1+p.2,p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_coe, mem_tri, mem_pairs] at h
    obtain ⟨⟨hy, hyx, _⟩, h⟩ := h
    have hc : a * (x-y) + (a+b) * y ≤ n := by
      rw [add_mul, ← add_assoc, ← mul_add, Nat.sub_add_cancel hyx.le]
      exact h
    simp only [mem_coe, part, mem_filter, mem_box, Nat.le_div_iff_mul_le ha,
      Nat.le_div_iff_mul_le (show 0 < a+b by omega)]
    rw [mul_comm (x-y), mul_comm y]
    omega
  · rintro ⟨d,y⟩ h
    simp only [mem_coe, part, mem_filter, mem_box] at h
    obtain ⟨⟨⟨hd,_⟩, hy,_⟩, hc⟩ := h
    have hl : a * (d+y) + b*y ≤ n := by
      rw [mul_add, add_assoc, ← add_mul]
      exact hc
    have := Nat.mul_le_mul_right (d+y) ha
    simp only [mem_coe, mem_tri, mem_pairs]
    omega
  · rintro ⟨x,y⟩ h
    simp only [mem_coe, mem_tri, mem_pairs] at h
    simp [Nat.sub_add_cancel h.1.2.1.le]
  · rintro ⟨d,y⟩ _
    simp

def reflPt (d v : ℕ) (p : ℕ × ℕ) := (d+1-p.1, v+1-p.2)

theorem twice (d v : ℕ) (f : ℕ × ℕ → ℕ) :
    2 * ∑ p ∈ box d v, f p =
    ∑ p ∈ box d v, (f p + f (reflPt d v p)) := by
  rw [two_mul, sum_add_distrib]
  congr 1
  symm
  have hm : ∀ p ∈ box d v, reflPt d v p ∈ box d v := by
    intro p hp
    simp only [mem_box, reflPt] at *
    omega
  have hi : ∀ p ∈ box d v, reflPt d v (reflPt d v p) = p := by
    rintro ⟨x,y⟩ hp
    simp only [mem_box, reflPt, Prod.mk.injEq] at *
    omega
  exact sum_nbij' (reflPt d v) (reflPt d v) hm hm hi hi (by intros; rfl)

theorem refl_cost (d v a b : ℕ) (p : ℕ × ℕ) (hp : p ∈ box d v) :
    a * p.1 + b * p.2 + (a * (reflPt d v p).1 + b * (reflPt d v p).2) =
      a * (d+1) + b * (v+1) := by
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  simp only [mem_box, reflPt] at *
  rw [Nat.add_sub_of_le (by omega : p.1 ≤ d+1), Nat.add_sub_of_le (by omega : p.2 ≤ v+1)]

theorem count_part (n a b d v : ℕ) :
    2 * (part n a b d v).card =
      ∑ p ∈ box d v, ((if a*p.1+b*p.2 ≤ n then 1 else 0) +
        (if a*(reflPt d v p).1+b*(reflPt d v p).2 ≤ n then 1 else 0)) := by
  rw [← twice d v (fun p => if a*p.1+b*p.2 ≤ n then 1 else 0),
    ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rfl

theorem part_upper (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 * (part n a b (n/a) (n/b)).card ≤ n/a * (n/b) := by
  rw [count_part]
  apply le_trans (b := ∑ _p ∈ box (n/a) (n/b), 1)
  · refine sum_le_sum fun p hp => ?_
    have h := refl_cost _ _ a b p hp
    have h₁ := Nat.lt_mul_div_succ n ha
    have h₂ := Nat.lt_mul_div_succ n hb
    split_ifs <;> omega
  · simp [box, card_product, Nat.card_Icc]

theorem part_lower (n a b : ℕ) :
    (n/a - 1) * (n/b - 1) ≤ 2 * (part n a b (n/a) (n/b)).card := by
  let d := n/a - 1
  let v := n/b - 1
  have hs : part n a b d v ⊆ part n a b (n/a) (n/b) := by
    intro p hp
    simp only [part, mem_filter, mem_box, d, v] at *
    omega
  apply le_trans _ (Nat.mul_le_mul_left 2 (card_le_card hs))
  rw [count_part]
  apply le_trans (b := ∑ _p ∈ box d v, 1)
  · simp [box, card_product, Nat.card_Icc, d, v]
  · refine sum_le_sum fun p hp => ?_
    have h := refl_cost _ _ a b p hp
    have hp' := mem_box.mp hp
    have ha : d+1 = n/a := by unfold d at *; omega
    have hb : v+1 = n/b := by unfold v at *; omega
    rw [ha, hb] at h
    have h₁ := Nat.mul_div_le n a
    have h₂ := Nat.mul_div_le n b
    split_ifs <;> omega

def w (p : ℕ × ℕ) : ℝ := 1 / ((p.1:ℝ) * (p.1 + (p.2:ℝ)))
def P (n : ℕ) := ∑ p ∈ prim n, w p
def S (n : ℕ) := ∑ p ∈ pairs n, w p

theorem w_nonneg (p : ℕ × ℕ) : 0 ≤ w p := by unfold w; positivity

theorem floor_le (n a : ℕ) (ha : 0 < a) :
    ((n/a:ℕ) : ℝ) ≤ (n:ℝ) / a := by
  apply (le_div_iff₀ (by positivity : 0 < (a:ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self n a

theorem floor_ge (n a : ℕ) (ha : 0 < a) :
    (n:ℝ) / a ≤ ((n/a-1:ℕ) : ℝ) + 2 := by
  apply (div_le_iff₀ (by positivity : 0 < (a:ℝ))).mpr
  have h := Nat.lt_mul_div_succ n ha
  have h' := Nat.mul_le_mul_left a (show n/a+1 ≤ (n/a-1)+2 by omega)
  rw [mul_comm]
  exact_mod_cast h.le.trans h'

theorem prod_bound {x y u v : ℝ} (hv : 0 ≤ v)
    (hy : y ≤ x) (h₁ : x ≤ u+2) (h₂ : y ≤ v+2) (h₃ : v ≤ y) :
    x*y ≤ u*v + 4*x := by
  have hx : 0 ≤ x := hv.trans (h₃.trans hy)
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hx, mul_le_mul_of_nonneg_right h₁ hv,
    h₃, hy]

/-- The area estimate costs at most 4n/a in the doubled count. -/
theorem area (n a b : ℕ) (ha : 0 < a) :
    2 * G n a b ≤ (n:ℝ)^2 * w (a,b) ∧
    (n:ℝ)^2 * w (a,b) ≤ 2 * G n a b + 4 * (n:ℝ) / a := by
  have hb : 0 < a+b := by omega
  have hu := part_upper n a (a+b) ha hb
  have hl := part_lower n a (a+b)
  rw [← shear n a b ha] at hu hl
  have he : (n:ℝ)^2 * w (a,b) = (n:ℝ)/a * ((n:ℝ)/↑(a+b:ℕ)) := by
    simp only [w, Nat.cast_add, div_mul_div_comm]
    ring
  rw [he, mul_div_assoc]
  constructor
  · have h : 2 * G n a b ≤ ((n/a:ℕ) : ℝ) * ((n/(a+b):ℕ) : ℝ) := by
      unfold G
      exact_mod_cast hu
    exact h.trans (mul_le_mul (floor_le n a ha) (floor_le n (a+b) hb)
      (by positivity) (by positivity))
  · have h : ((n/a-1:ℕ) : ℝ) * ((n/(a+b)-1:ℕ) : ℝ) ≤ 2 * G n a b := by
      unfold G
      exact_mod_cast hl
    have hv : ((n/(a+b)-1:ℕ) : ℝ) ≤ (n:ℝ)/↑(a+b:ℕ) :=
      le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (floor_le _ _ hb)
    have hy : (n:ℝ)/↑(a+b:ℕ) ≤ (n:ℝ)/a :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr (by omega))
    exact (prod_bound (by positivity) hy (floor_ge _ _ ha)
      (floor_ge _ _ hb) hv).trans (add_le_add_left h _)

theorem prim_le (n : ℕ) (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ prim n, f p ≤ ∑ p ∈ pairs n, f p :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hf p

theorem boundary_bound (n a b : ℕ) : G n a b ≤ (n:ℝ)^2 := by
  have h : tri n a b ⊆ Icc 1 n ×ˢ Icc 1 n :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hc := card_le_card h
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [sq, G]
  exact_mod_cast hc

theorem E_bound (n : ℕ) :
    ∑ p ∈ prim n, (4*(n:ℝ)/p.1) ≤ 4*(n:ℝ)^2 := by
  apply (prim_le n (fun p => 4*(n:ℝ)/p.1) (fun _ => by positivity)).trans
  rw [rows]
  apply le_trans (b := ∑ _a ∈ Icc 1 n, 4*(n:ℝ))
  · apply sum_le_sum
    intro a ha
    have ha' := (mem_Icc.mp ha).1
    have hpos : 0 < (a:ℝ) := by exact_mod_cast ha'
    dsimp only
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    have h : ((a-1:ℕ):ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
    calc
      _ ≤ (a:ℝ) * (4*n/a) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by ring)

theorem whole (n : ℕ) (hn : 1 ≤ n) :
    |C n 1 0 - (n:ℝ)^2 * P n| ≤ 4*(n:ℝ)^2 := by
  have h (p : ℕ × ℕ) (hp : p ∈ prim n) : 0 < p.1 := by
    have := mem_pairs.mp (mem_prim.mp hp).1
    omega
  have hu := sum_le_sum (s := prim n) fun p hp => (area n p.1 p.2 (h p hp)).1
  have hl := sum_le_sum (s := prim n) fun p hp => (area n p.1 p.2 (h p hp)).2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hl
  rw [← mul_sum, ← mul_sum] at hu
  have h₀ : 0 ≤ G n 1 0 := by unfold G; positivity
  have h₁ : 0 ≤ G n 1 1 := by unfold G; positivity
  rw [identity _ hn, P, abs_le]
  constructor
  · linarith only [h₀, h₁, hl, E_bound n]
  · linarith only [hu, boundary_bound n 1 0, boundary_bound n 1 1, sq_nonneg (n:ℝ)]

theorem log_step (x : ℝ) (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ 1/x := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x / (x+1))
    rw [Real.log_div hx.ne' (by positivity)] at h
    rw [show x / (x+1) - 1 = -(1/(x+1)) by field_simp; ring] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (x+1) / x)
    rw [Real.log_div (by positivity) hx.ne'] at h
    rwa [show (x+1) / x - 1 = 1/x by field_simp; ring] at h

theorem harmonic (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ ∑ i ∈ Ico a b, 1/(i:ℝ) ∧
    ∑ i ∈ Ico a b, 1/(i:ℝ) ≤
      Real.log b - 1/b - (Real.log a - 1/a) := by
  have hp (i : ℕ) (hi : i ∈ Ico a b) : 0 < (i:ℝ) := by
    exact_mod_cast ha.trans (mem_Ico.mp hi).1
  constructor
  · rw [← sum_Ico_sub (fun k : ℕ => Real.log k) hab]
    refine sum_le_sum fun i hi => ?_
    simpa using (log_step i (hp i hi)).2
  · rw [← sum_Ico_sub (fun k : ℕ => Real.log k - 1/k) hab]
    refine sum_le_sum fun i hi => ?_
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [(log_step i (hp i hi)).1]

theorem H_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log n ≤ ∑ i ∈ Icc 1 n, 1/(i:ℝ) ∧
    ∑ i ∈ Icc 1 n, 1/(i:ℝ) ≤ Real.log n + 1 := by
  have h := harmonic 1 n le_rfl hn
  have he : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [he, sum_Ico_succ_top hn]
  rw [Nat.cast_one, Real.log_one, div_one] at h
  constructor <;> linarith [show (0:ℝ) ≤ 1/n by positivity]

theorem inner (a : ℕ) (ha : 1 ≤ a) :
    Real.log 2 / a - 1 / (a:ℝ)^2 ≤ ∑ b ∈ Ico 1 a, w (a,b) ∧
    ∑ b ∈ Ico 1 a, w (a,b) ≤ Real.log 2 / a := by
  have hpos : 0 < (a:ℝ) := by exact_mod_cast ha
  have h := harmonic a (a+a) ha (by omega)
  rw [sum_eq_sum_Ico_succ_bot (by omega), ← add_comm 1 a,
    ← sum_Ico_add (fun i : ℕ => 1/(i:ℝ)) 1 a a] at h
  simp only [Nat.cast_add] at h
  rw [show (a:ℝ)+a = 2*a by ring, Real.log_mul (by norm_num) hpos.ne'] at h
  have he : ∑ b ∈ Ico 1 a, w (a,b) =
      (∑ b ∈ Ico 1 a, 1/((a:ℝ)+b)) / a := by
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    simp [w, div_eq_mul_inv, mul_comm]
  rw [he, show Real.log 2 / a - 1/(a:ℝ)^2 = (Real.log 2 - 1/a)/a by
    rw [sub_div, div_div, sq]]
  constructor <;> apply (div_le_div_iff_of_pos_right hpos).mpr <;>
    linarith [show (0:ℝ) ≤ 1/(2*a) by positivity]

theorem S_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log 2 * Real.log n - Real.pi^2/6 ≤ S n ∧
    S n ≤ Real.log 2 * (Real.log n + 1) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := sum_le_sum (s := Icc 1 n) fun i hi => (inner i (mem_Icc.mp hi).1).1
  have hu := sum_le_sum (s := Icc 1 n) fun i hi => (inner i (mem_Icc.mp hi).1).2
  have hz : ∑ i ∈ Icc 1 n, 1/(i:ℝ)^2 ≤ Real.pi^2/6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have he : ∑ i ∈ Icc 1 n, Real.log 2 / i =
      Real.log 2 * ∑ i ∈ Icc 1 n, 1/(i:ℝ) := by
    simp [mul_sum, div_eq_mul_inv]
  rw [S, rows]
  rw [sum_sub_distrib, he] at hl
  rw [he] at hu
  exact ⟨le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (H_bounds n hn).1 hp.le) hz) hl,
    hu.trans (mul_le_mul_of_nonneg_left (H_bounds n hn).2 hp.le)⟩

def z (g : ℕ) : ℝ := 1/(g:ℝ)^2

/-- Decompose every pair uniquely as a positive multiple of a primitive pair. -/
theorem scales (n : ℕ) : S n = ∑ g ∈ Icc 1 n, z g * P (n/g) := by
  simp only [P, mul_sum]
  rw [sum_sigma', S]
  symm
  refine sum_nbij' (fun p => (p.2.1*p.1, p.2.2*p.1))
    (fun p => ⟨p.1.gcd p.2, p.1/(p.1.gcd p.2), p.2/(p.1.gcd p.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨g,u,v⟩ h
    simp only [mem_sigma, mem_Icc, mem_prim, mem_pairs] at h
    obtain ⟨⟨hg,_⟩, ⟨hv,hvu,hu⟩, _⟩ := h
    exact mem_pairs.mpr ⟨Nat.mul_pos hv hg, (Nat.mul_lt_mul_right hg).mpr hvu,
      (Nat.le_div_iff_mul_le hg).mp hu⟩
  · rintro ⟨u,v⟩ hp
    obtain ⟨hv,hvu,hu⟩ := mem_pairs.mp hp
    have hu' : 0 < u := lt_trans hv hvu
    have hg := Nat.gcd_pos_of_pos_left v hu'
    have h₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
    have h₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
    simp only [mem_sigma, mem_Icc, mem_prim, mem_pairs]
    refine ⟨⟨hg,(Nat.gcd_le_left v hu').trans hu⟩,
      ⟨Nat.div_pos (Nat.gcd_le_right u hv) hg, ?_, ?_⟩, Nat.coprime_div_gcd_div_gcd hg⟩
    · rwa [← Nat.mul_lt_mul_right hg, h₁, h₂]
    · rwa [Nat.le_div_iff_mul_le hg, h₁]
  · rintro ⟨g,u,v⟩ h
    simp only [mem_sigma, mem_Icc, mem_prim, mem_pairs] at h
    obtain ⟨⟨hg,_⟩, _, hc⟩ := h
    simp [Nat.gcd_mul_right, hc.gcd_eq_one, Nat.mul_div_left _ hg]
  · rintro ⟨u,v⟩ _
    simp [Nat.div_mul_cancel (Nat.gcd_dvd_left u v), Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
  · rintro ⟨g,u,v⟩ _
    simp only [z, w, Nat.cast_mul, div_mul_div_comm, one_mul]
    congr 1
    ring

@[simp] theorem P_zero : P 0 = 0 := by
  have he : prim 0 = ∅ := by
    ext p
    simp only [mem_prim, mem_pairs, notMem_empty, iff_false]
    omega
  simp [P, he]

theorem scale_sum (n : ℕ) :
    HasSum (fun g => z g * P (n/g)) (S n) := by
  rw [scales]
  apply hasSum_sum_of_ne_finset_zero
  intro g hg
  by_cases h : g = 0
  · simp [h, z]
  · have hlt : n < g := by simp only [mem_Icc] at hg; omega
    simp [Nat.div_eq_of_lt hlt]

theorem P_ge (n : ℕ) : 0 ≤ P n := sum_nonneg fun p _ => w_nonneg p

theorem P_mono : Monotone P := by
  intro m n h
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => w_nonneg p)
  intro p hp
  simp only [mem_prim, mem_pairs] at *
  exact ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.trans h⟩,hp.2⟩

theorem P_upper (n : ℕ) : P n ≤ S n := prim_le _ _ w_nonneg

/-- Each row omitted by a fixed dilation has weight at most g/n. -/
theorem loss (n g : ℕ) (hn : 0 < n) (hg : 0 < g) :
    P n - P (n/g) ≤ g := by
  let f := fun p : ℕ × ℕ => if n/g < p.1 then w p else 0
  have he : P n = P (n/g) + ∑ p ∈ prim n, f p := by
    have hs : prim (n/g) = (prim n).filter (fun p => p.1 ≤ n/g) := by
      ext p
      simp only [mem_filter, mem_prim, mem_pairs]
      have := Nat.div_le_self n g
      exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.1,h.1.2.2.trans this⟩,h.2⟩,h.1.2.2⟩,
        fun h => ⟨⟨h.1.1.1,h.1.1.2.1,h.2⟩,h.1.2⟩⟩
    unfold P
    rw [hs, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.1 ≤ n/g
    · simp [f, h, not_lt.mpr h]
    · simp [f, h, lt_of_not_ge h]
  rw [he, add_sub_cancel_left]
  have hf (p : ℕ × ℕ) : 0 ≤ f p := by unfold f; split; exact w_nonneg _; exact le_rfl
  apply (prim_le n f hf).trans
  rw [rows]
  apply le_trans (b := ∑ _a ∈ Icc 1 n, (g:ℝ)/n)
  · refine sum_le_sum fun a ha => ?_
    have ha' := (mem_Icc.mp ha).1
    by_cases h : n/g < a
    · simp only [f, h, if_true]
      have h₁ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have h₂ : (n:ℝ) ≤ (g:ℝ)*a := by
        exact_mod_cast (Nat.lt_mul_div_succ n hg).le.trans (Nat.mul_le_mul_left g h)
      apply (inner a ha').2.trans
      apply (div_le_div_iff₀ (by positivity : 0 < (a:ℝ)) (by positivity : 0 < (n:ℝ))).mpr
      exact (mul_le_of_le_one_left (by positivity) h₁).trans h₂
    · simp [f, h]; positivity
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by field_simp)

theorem log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem S_ratio : Tendsto (fun n : ℕ => S n / Real.log n) atTop (𝓝 (Real.log 2)) := by
  have h (c : ℝ) :
      Tendsto (fun n : ℕ => Real.log 2 + c / Real.log n) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).add
      ((tendsto_const_nhds (x := c)).div_atTop log_grows)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h (-(Real.pi^2/6))) (h (Real.log 2))
  · filter_upwards [eventually_ge_atTop 1, log_grows.eventually (eventually_gt_atTop 0)]
      with n hn hl
    change 0 < Real.log n at hl
    rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    linarith only [(S_bounds n hn).1]
  · filter_upwards [eventually_ge_atTop 1, log_grows.eventually (eventually_gt_atTop 0)]
      with n hn hl
    change 0 < Real.log n at hl
    rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    linarith only [(S_bounds n hn).2]

def err (n g : ℕ) : ℝ := z g * (P n - P (n/g)) / Real.log n

theorem err_nonneg (n g : ℕ) : 0 ≤ err n g := by
  have hp := sub_nonneg.mpr (P_mono (Nat.div_le_self n g))
  unfold err z
  positivity

theorem err_fixed (g : ℕ) : Tendsto (fun n => err n g) atTop (𝓝 0) := by
  by_cases hg : g = 0
  · simp [hg, err, z]
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x := z g * g)).div_atTop log_grows)
  · exact Eventually.of_forall fun _ => err_nonneg _ _
  · filter_upwards [eventually_gt_atTop 0, log_grows.eventually (eventually_ge_atTop 0)]
      with n hn hl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (loss n g hn (Nat.pos_of_ne_zero hg))
        (by unfold z; positivity)) hl

theorem basel : HasSum z (Real.pi^2/6) := hasSum_zeta_two

theorem err_sum (n : ℕ) :
    ∑' g, err n g = ((Real.pi^2/6)*P n - S n) / Real.log n := by
  have h := (((basel.mul_right (P n)).sub (scale_sum n)).div_const (Real.log n)).tsum_eq
  simpa only [err, mul_sub] using h

/-- The normalized sum of all dilation errors tends to zero. The bound
is summable by Euler's evaluation of the Basel sum. -/
theorem error_limit : Tendsto (fun n => ∑' g, err n g) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ∀ g, ‖err n g‖ ≤ z g * 2 := by
    have hc : Real.log 2 < 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    filter_upwards [S_ratio.eventually (gt_mem_nhds hc)] with n hn
    intro g
    rw [Real.norm_eq_abs, abs_of_nonneg (err_nonneg n g), err, mul_div_assoc]
    have h : P n - P (n/g) ≤ S n := (sub_le_self _ (P_ge _)).trans (P_upper _)
    apply mul_le_mul_of_nonneg_left _ (by unfold z; positivity)
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ Real.log n)).trans (le_of_lt hn)
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
    (basel.summable.mul_right 2) err_fixed hb
  simpa using ht

theorem P_ratio : Tendsto (fun n => P n / Real.log n) atTop
    (𝓝 (6 * Real.log 2 / Real.pi^2)) := by
  have h := (error_limit.add S_ratio).div_const (Real.pi^2/6)
  have hc : (0 + Real.log 2) / (Real.pi^2/6) = 6 * Real.log 2 / Real.pi^2 := by
    field_simp
    ring
  rw [hc] at h
  apply h.congr'
  filter_upwards [log_grows.eventually (eventually_gt_atTop 0)] with n hl
  change 0 < Real.log n at hl
  rw [err_sum]
  field_simp
  ring

theorem C_ratio : Tendsto (fun n : ℕ => C n 1 0 / ((n:ℝ)^2 * Real.log n)) atTop
    (𝓝 (6 * Real.log 2 / Real.pi^2)) := by
  let f := fun n : ℕ => (C n 1 0 - (n:ℝ)^2 * P n) / ((n:ℝ)^2 * Real.log n)
  have h : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ ((tendsto_const_nhds (x := (4:ℝ))).div_atTop log_grows)
    filter_upwards [eventually_gt_atTop 0, log_grows.eventually (eventually_gt_atTop 0)]
      with n hn hl
    change 0 < Real.log n at hl
    have hp : 0 < (n:ℝ)^2 * Real.log n := by positivity
    rw [Real.norm_eq_abs, show f n = _ from rfl, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (whole n hn) hp.le).trans (le_of_eq (by field_simp))
  have hh := h.add P_ratio
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0, log_grows.eventually (eventually_gt_atTop 0)]
    with n hn hl
  change 0 < Real.log n at hl
  dsimp [f]
  field_simp
  ring

theorem shift (k : ℕ) :
    Tendsto (fun m : ℕ => (↑(m+k:ℕ):ℝ)^2 * Real.log (m+k:ℕ) /
      ((m:ℝ)^2 * Real.log m)) atTop (𝓝 1) := by
  have hx : Tendsto (fun m : ℕ => (↑(m+k:ℕ):ℝ)/m) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (k:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [Nat.cast_add, add_div, div_self (by positivity)]
  have hy : Tendsto (fun m : ℕ => Real.log (m+k:ℕ) / Real.log m) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((hx.log (by norm_num)).div_atTop log_grows)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0, log_grows.eventually (eventually_gt_atTop 0)]
      with m hm hl
    change 0 < Real.log m at hl
    rw [Real.log_div (by positivity) (by positivity), sub_div, div_self hl.ne']
    ring
  simpa only [one_pow, one_mul, div_pow, div_mul_div_comm] using (hx.pow 2).mul hy

theorem block_limit (j : ℕ) :
    Tendsto (fun m : ℕ => ((block (m+j)).length:ℝ) / ((m:ℝ)^2*Real.log m)) atTop
      (𝓝 (6 * Real.log 2 / Real.pi^2)) := by
  have ht : Tendsto (fun m => m+(j+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right m (j+1)) tendsto_id
  have h := (C_ratio.comp ht).mul (shift (j+1))
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hp : (1:ℝ) < ↑(m+(j+1):ℕ) := by exact_mod_cast (by omega : 1 < m+(j+1))
  have hl := Real.log_pos hp
  dsimp only [Function.comp_apply]
  rw [block_length, Nat.add_assoc, div_mul_div_cancel₀ (by positivity)]

end MeanCost
end

theorem OMA.solution : OMA.R_oeis_a397150_R1_H3_R1.H3 := by
  unfold OMA.R_oeis_a397150_R1_H3_R1.H3
  exact fun j _ => MeanCost.block_limit j
