import FormalConjectures.ErdosProblems.«507»
import Mathlib

/-!
# A rational asymptotic equivalent for the Heilbronn triangle area

For n ≥ 3, the answer below divided by α(n) is in
[(1−1/n)/(1+2/n), 1+2/n]. It is an explicit sequence given by finite
sums, products and ratios on integers. It uses no geometric extrema and
needs no solution of real feasibility problems.

Take D = 256 n⁴. Use ordered n-tuples of integer pairs in the disk
of radius D, scaled by 1/D. In each row use the unsigned determinants
of triples divided by 2D², with the determinants taken before scaling.
A zero entry gives row weight zero. Otherwise take the reciprocals,
apply the moment ratio R(x) = (∑ xᵢ^(p+1))/(∑ xᵢ^p), and invert.
Apply R a second time to the row weights. Both use
p = n(n + n³ + 2n(2D+1)), and a 0/0 ratio is interpreted as zero.
The Lean definition uses real arithmetic with triangle_area, whose
determinant expansion is established in det_area.

The estimate for R splits at a multiplicative threshold and works
without a gap between any two input values. For the mesh error, round
each coordinate toward zero, and compare with a parabola construction.
This gives an effective relative error of order 1/n. Direct evaluation
takes n^O(n) arithmetic operations. This asymptotic equivalent does
not identify a power-law exponent or improve known order bounds.

The elementary collinearity argument is adapted from my proof in
https://github.com/lefttosolve2/open-math-agents/pull/261151.
-/

noncomputable section
namespace Crescent
open EuclideanGeometry

section Arithmetic
variable {R : Type} [CommRing R]
def cross (a b c d : R) := a*d-b*c
end Arithmetic

def area (p q r : ℝ²) :=
  cross (q 0-p 0) (q 1-p 1) (r 0-p 0) (r 1-p 1)

lemma area_zero (p q r : ℝ²) :
    area p q r = 0 ↔ Collinear ℝ ({p,q,r} : Set ℝ²) := by
  unfold area cross
  rw [collinear_iff_of_mem (Set.mem_insert p _)]
  constructor
  · intro h
    by_cases he : q = p
    · subst q
      refine ⟨r-p,?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro x (rfl|rfl|rfl)
      · exact ⟨0,by simp⟩
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
    refine ⟨q-p,?_⟩
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    by_cases h0 : q 0-p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply he
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      refine ⟨(x 1 - p 1)/(q 1 - p 1),?_⟩
      ext i
      fin_cases i
      · simp [h0]
        have hx := sub_eq_zero.mp h
        rw [h0,zero_mul] at hx
        exact sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left h1)
      · simp; field_simp; ring
    · refine ⟨(x 0-p 0)/(q 0-p 0),?_⟩
      ext i
      fin_cases i <;> simp <;> field_simp <;> linarith
  · rintro ⟨v,hv⟩
    obtain ⟨s,hs⟩ := hv q (by simp)
    obtain ⟨t,ht⟩ := hv r (by simp)
    rw [hs,ht]
    simp
    ring

end Crescent
end

noncomputable section
namespace Heil
open Finset

def mean {ι : Type} (S : Finset ι) (a : ι → ℝ) (p : ℕ) : ℝ :=
  (∑ i ∈ S, a i ^ (p+1)) / ∑ i ∈ S, a i ^ p

def factor (n : ℕ) : ℝ := 1 + 2 / n

lemma fact_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

variable {ι : Type} {S : Finset ι} {a : ι → ℝ} {n p : ℕ}

lemma mean_nn (ha : ∀ i ∈ S, 0 ≤ a i) (p : ℕ) : 0 ≤ mean S a p :=
  div_nonneg (sum_nonneg fun i hi => pow_nonneg (ha i hi) _)
    (sum_nonneg fun i hi => pow_nonneg (ha i hi) _)

lemma mean_le (ha : ∀ i ∈ S, 0 ≤ a i) (p : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i ∈ S, a i ≤ u) : mean S a p ≤ u := by
  by_cases he : (∑ i ∈ S, a i ^ p) = 0
  · simpa [mean,he] using hu
  have hp := lt_of_le_of_ne (sum_nonneg fun i hi => pow_nonneg (ha i hi) p) (Ne.symm he)
  rw [mean,div_le_iff₀ hp,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg (ha i hi) _)

lemma score (hn : 0 < n) (hc : (n:ℝ) * S.card ≤ (1 + 1 / (n:ℝ)) ^ p)
    (ha : ∀ i ∈ S, 0 ≤ a i) {j : ι} (hj : j ∈ S) :
    a j ≤ factor n * mean S a p := by
  by_cases he : a j = 0
  · rw [he];exact mul_nonneg (fact_pos n).le (mean_nn ha p)
  let b := a j
  let c := 1 + 1 / (n:ℝ)
  have hb : 0 < b := lt_of_le_of_ne (ha j hj) (Ne.symm he)
  have hc' : 0 < c := by unfold c;positivity
  have hp : 0 < (∑ i ∈ S, a i ^ p) :=
    lt_of_lt_of_le (pow_pos hb p) (single_le_sum (f:=fun i => a i ^ p)
      (fun i hi => pow_nonneg (ha i hi) _) hj)
  have h1 : b ^ (p+1) ≤ ∑ i ∈ S, a i ^ (p+1) :=
    single_le_sum (f:=fun i => a i ^ (p+1)) (fun i hi => pow_nonneg (ha i hi) _) hj
  have h2 (i) (hi : i ∈ S) : b * a i^p ≤ c * a i^(p+1) + b^(p+1)/c^p := by
    by_cases hh : b ≤ c * a i
    · rw [pow_succ' (a i),← mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hh
        (pow_nonneg (ha i hi) _)) (by positivity)
    · apply le_add_of_nonneg_of_le (mul_nonneg hc'.le (pow_nonneg (ha i hi) _))
      rw [pow_succ',mul_div_assoc,← div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ha i hi) ((le_div_iff₀ hc').mpr (by linarith)) p) hb.le
  have h3 := sum_le_sum h2
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h3
  have h4 : S.card * (b^(p+1)/c^p) ≤ 1/(n:ℝ) * ∑ i ∈ S, a i ^ (p+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1/(n:ℝ)))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hn' : 0 < (n:ℝ) := by positivity
    rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ hn']
    convert mul_le_mul_of_nonneg_right hc (pow_nonneg hb.le (p+1)) using 1 <;> (try unfold c) <;> ring
  rw [mean,← mul_div_assoc,le_div_iff₀ hp]
  change b * _ ≤ _
  rw [show factor n = c + 1 / n by unfold factor c;ring,add_mul]
  exact h3.trans (add_le_add_right h4 _)

lemma bernoulli (hn : 0 < n) (t : ℕ) :
    (2:ℝ)^t ≤ (1+1/(n:ℝ))^(n*t) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(n:ℝ) by
    have : 0 ≤ 1/(n:ℝ) := by positivity
    linarith) n
  have hh : (n:ℝ) ≠ 0 := by positivity
  norm_num [mul_one_div,hh] at h ⊢
  exact h

end Heil
end

noncomputable section
namespace Heil
open Finset EuclideanGeometry

def mesh (n : ℕ) := 256*n^4
def prec (n : ℕ) := n*(n+n^3+(2*mesh n+1)*(2*n))

abbrev Site (n : ℕ) := Fin (2*mesh n+1) × Fin (2*mesh n+1)
def lattice (n : ℕ) : Finset (Site n) :=
  univ.filter fun v => ((v.1.val:ℤ) - mesh n)^2 + ((v.2.val:ℤ) - mesh n)^2 ≤ (mesh n:ℤ)^2

def code (n : ℕ) (a : Fin (2*mesh n+1)) : ℝ := ((a.val:ℝ) - mesh n) / mesh n

variable {n : ℕ}

def site (v : Site n) : ℝ² := !₂[code n v.1,code n v.2]

def table (n : ℕ) :=
  (univ : Finset (Fin n → Site n)).filter fun f => ∀ i, f i ∈ lattice n

def triples (n : ℕ) := (univ : Finset (Fin 3 → Fin n)).filter Function.Injective

lemma count {ι : Type} (S : Finset ι) (hn : 0 < n)
    (h : S.card ≤ 2 ^ (n^3+(2*mesh n+1)*(2*n))) :
    (n:ℝ) * S.card ≤ (1 + 1 / (n:ℝ)) ^ prec n := by
  apply le_trans _ (bernoulli hn _)
  rw [add_assoc,pow_add]
  exact mul_le_mul (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n:=n)))
    (by exact_mod_cast h) (by positivity) (by positivity)

lemma table_card (hn : 0 < n) :
    (n:ℝ) * (table n).card ≤ (1 + 1 / (n:ℝ)) ^ prec n := by
  apply count _ hn
  apply le_trans (card_filter_le _ _)
  rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq,← pow_mul]
  calc
    _ ≤ (2^(2*mesh n+1))^(2*n) := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma tri_card (hn : 0 < n) :
    (n:ℝ) * (triples n).card ≤ (1 + 1 / (n:ℝ)) ^ prec n := by
  apply count _ hn
  apply le_trans (card_filter_le _ _)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma disk (x : ℝ²) : x ∈ Metric.closedBall (0:ℝ²) 1 ↔ (x 0)^2 + (x 1)^2 ≤ 1 := by
  rw [Metric.mem_closedBall,← sq_le_sq₀ dist_nonneg zero_le_one]
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two,sq_abs]

lemma mesh_pos (hn : 0 < n) : 0 < (mesh n:ℝ) := by unfold mesh; positivity

lemma site_in (hn : 0 < n) (v : Site n) (hv : v ∈ lattice n) :
    site v ∈ Metric.closedBall (0:ℝ²) 1 := by
  have h := (mem_filter.mp hv).2
  have hh : ((v.1.val:ℝ) - mesh n)^2 + ((v.2.val:ℝ) - mesh n)^2 ≤ (mesh n:ℝ)^2 :=
    by exact_mod_cast h
  have hm := mesh_pos hn
  rw [disk]
  simp [site,code,div_pow,← add_div,div_le_iff₀ (by positivity : 0 < (mesh n:ℝ)^2),hh]

lemma round_coord (hn : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ a : Fin (2*mesh n+1), |code n a| ≤ |x| ∧ |code n a - x| ≤ 1 / mesh n := by
  have hm := mesh_pos hn
  let b := ⌊|x| * mesh n⌋₊
  have h0 : (b:ℝ) ≤ |x| * mesh n := Nat.floor_le (by positivity)
  have h1 : |x| * mesh n < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : b ≤ mesh n := by
    have h : (b:ℝ) ≤ mesh n := h0.trans (by nlinarith)
    exact_mod_cast h
  have h2 : (b:ℝ) / mesh n ≤ |x| := (div_le_iff₀ hm).mpr h0
  have h3 : |x| - b / (mesh n:ℝ) ≤ 1 / mesh n := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hm]
    linarith
  by_cases hx' : 0 ≤ x
  · let a : Fin (2*mesh n+1) := ⟨mesh n+b,by omega⟩
    have he : code n a = (b:ℝ) / mesh n := by simp [a,code]
    refine ⟨a,?_,?_⟩
    · rw [he,abs_of_nonneg (by positivity)]
      exact h2
    · rw [abs_of_nonneg hx'] at h2 h3
      rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h2)]
      exact h3
  · let a : Fin (2*mesh n+1) := ⟨mesh n-b,by omega⟩
    have he : code n a = -((b:ℝ) / mesh n) := by simp [a,code,Nat.cast_sub hb,neg_div]
    refine ⟨a,?_,?_⟩
    · rw [he,abs_neg,abs_of_nonneg (by positivity)]
      exact h2
    · rw [abs_of_neg (not_le.mp hx')] at h2 h3
      rw [he,abs_of_nonneg (by linarith)]
      linarith

lemma snap (hn : 0 < n) {x : ℝ²} (hx : x ∈ Metric.closedBall (0:ℝ²) 1) :
    ∃ v ∈ lattice n, ∀ i, |site v i - x i| ≤ 1 / mesh n := by
  rw [disk] at hx
  obtain ⟨a,ha,he⟩ := round_coord hn (show |x 0| ≤ 1 by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (x 1)])
  obtain ⟨b,hb,hf⟩ := round_coord hn (show |x 1| ≤ 1 by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (x 0)])
  refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · have hm := mesh_pos hn
    have h : code n a ^2 + code n b ^2 ≤ 1 :=
      (add_le_add (sq_le_sq.mpr ha) (sq_le_sq.mpr hb)).trans hx
    rw [code,code,div_pow,div_pow,← add_div,div_le_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h
  · intro i
    fin_cases i
    · simpa [site] using he
    · simpa [site] using hf

end Heil
end

noncomputable section
namespace Heil
open Finset EuclideanGeometry
variable {n : ℕ}

def size (p : Fin n → ℝ²) (t : Fin 3 → Fin n) :=
  |triangle_area (p (t 0)) (p (t 1)) (p (t 2))|

def inside (p : Fin n → ℝ²) := ∀ i, p i ∈ Metric.closedBall (0:ℝ²) 1

lemma coord {x : ℝ²} (h : x ∈ Metric.closedBall (0:ℝ²) 1) (i : Fin 2) :
    |x i| ≤ 1 := by
  rw [disk] at h
  fin_cases i <;> simp <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

lemma product_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    -1 ≤ x*y ∧ x*y ≤ 1 := by
  rw [← abs_le,abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma size_le {p : Fin n → ℝ²} (hp : inside p) (t : Fin 3 → Fin n) :
    size p t ≤ 3 := by
  have h (i j : Fin 3) := product_bound (coord (hp (t i)) 0) (coord (hp (t j)) 1)
  rw [size,triangle_area_eq_det,Matrix.det_fin_three,abs_le]
  simp
  have h01 := h 0 1
  have h10 := h 1 0
  have h02 := h 0 2
  have h20 := h 2 0
  have h12 := h 1 2
  have h21 := h 2 1
  constructor <;> linarith

lemma prod_error {x y x' y' e : ℝ} (hx : |x| ≤ 1) (hy : |y'| ≤ 1)
    (h1 : |x'-x| ≤ e) (h2 : |y'-y| ≤ e) :
    -2*e ≤ x'*y' - x*y ∧ x'*y' - x*y ≤ 2*e := by
  have h3 : |(x'-x)*y'| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans h1
  have h4 : |x*(y'-y)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h2
  obtain ⟨h5,h6⟩ := abs_le.mp h3
  obtain ⟨h7,h8⟩ := abs_le.mp h4
  constructor <;> linarith

lemma drift {p q : Fin n → ℝ²} (hp : inside p) (hq : inside q) {e : ℝ}
    (he : ∀ i j, |q i j - p i j| ≤ e) (t : Fin 3 → Fin n) :
    size p t ≤ size q t + 6*e := by
  have h (i j : Fin 3) := prod_error (coord (hp (t i)) 0) (coord (hq (t j)) 1)
    (he (t i) 0) (he (t j) 1)
  unfold size
  apply sub_le_iff_le_add'.mp
  apply le_trans (le_abs_self _)
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [triangle_area_eq_det,triangle_area_eq_det,Matrix.det_fin_three,Matrix.det_fin_three,abs_le]
  simp
  have h01 := h 0 1
  have h10 := h 1 0
  have h02 := h 0 2
  have h20 := h 2 0
  have h12 := h 1 2
  have h21 := h 2 1
  constructor <;> linarith

lemma det_area (x y z : ℝ²) : triangle_area x y z = Crescent.area x y z / 2 := by
  rw [triangle_area_eq_det,Matrix.det_fin_three]
  simp [Crescent.area,Crescent.cross]
  ring

lemma index_triple (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ t ∈ triples n, t 0 = i ∧ t 1 = j := by
  obtain ⟨k,hk,hk'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin n)).card < univ.card by simp [hij];omega)
  simp only [mem_insert,mem_singleton,not_or] at hk'
  refine ⟨![i,j,k],mem_filter.mpr ⟨mem_univ _,?_⟩,rfl,rfl⟩
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

lemma injective (hn : 3 ≤ n) {p : Fin n → ℝ²} (h : ∀ t ∈ triples n, 0 < size p t) :
    Function.Injective p := by
  intro i j h1
  by_contra hn'
  obtain ⟨t,ht,h2,h3⟩ := index_triple hn hn'
  have := h t ht
  simp [size,h2,h3,h1,det_area,Crescent.area,Crescent.cross] at this

lemma sample (hn : 3 ≤ n) : (triples n).Nonempty :=
  ⟨fun i => i.castLE hn,mem_filter.mpr ⟨mem_univ _,fun _ _ e => Fin.ext
    (congrArg (fun i : Fin n => i.val) e)⟩⟩

lemma not_col (hn : 3 ≤ n) {p : Fin n → ℝ²} (h : ∀ t ∈ triples n, 0 < size p t) :
    ¬ Collinear ℝ ((univ.image p : Finset ℝ²) : Set ℝ²) := by
  intro hc
  obtain ⟨t,ht⟩ := sample hn
  have he := (Crescent.area_zero (p (t 0)) (p (t 1)) (p (t 2))).mpr
    (hc.subset (by simp [Set.insert_subset_iff]))
  have := h t ht
  simp [size,det_area,he] at this
end Heil
end

noncomputable section
namespace Heil
open Finset EuclideanGeometry
variable {n : ℕ}

def widths (S : Finset ℝ²) :=
  {abs (triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

def admiss (n : ℕ) := {S : Finset ℝ² |
  S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²)}

lemma realize {S : Finset ℝ²} (h : S ∈ admiss n) :
    ∃ p : Fin n → ℝ², Function.Injective p ∧ inside p ∧ univ.image p = S := by
  let e := (Fintype.equivFinOfCardEq (α:=↥S)
    (show Fintype.card ↥S = n by rw [Fintype.card_coe,h.1])).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => h.2.1 (e i).property,?_⟩
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩

lemma as_image {p : Fin n → ℝ²} (hp : Function.Injective p) :
    widths (univ.image p) = size p '' (triples n : Set (Fin 3 → Fin n)) := by
  ext a
  constructor
  · rintro ⟨q,hq,hv,rfl⟩
    choose t _ ht using fun i => mem_image.mp (hv i)
    have he : p ∘ t = q := funext ht
    rw [← he] at hq
    refine ⟨t,mem_filter.mpr ⟨mem_univ _,Function.Injective.of_comp hq⟩,?_⟩
    simp [size,ht]
  · rintro ⟨t,ht,rfl⟩
    exact ⟨p ∘ t,hp.comp (mem_filter.mp ht).2,fun i =>
      mem_image.mpr ⟨t i,mem_univ _,rfl⟩,rfl⟩

lemma least {p : Fin n → ℝ²} (hp : Function.Injective p)
    (t) (ht : t ∈ triples n) :
    Erdos507.minTriangleArea (univ.image p) ≤ size p t := by
  change sInf (widths _) ≤ _
  rw [as_image hp]
  exact csInf_le ⟨0,by rintro _ ⟨a,_,rfl⟩; exact abs_nonneg _⟩ ⟨t,ht,rfl⟩

lemma bounded (hn : 3 ≤ n) : BddAbove (Erdos507.minTriangleArea '' admiss n) := by
  refine ⟨3,?_⟩
  rintro _ ⟨S,h,rfl⟩
  obtain ⟨p,hp,hi,rfl⟩ := realize h
  obtain ⟨t,ht⟩ := sample hn
  exact (least hp t ht).trans (size_le hi t)

lemma witness (hn : 3 ≤ n) {p : Fin n → ℝ²} (hi : inside p)
    {r : ℝ} (hr : 0 < r) (h : ∀ t ∈ triples n, r ≤ size p t) :
    (univ.image p ∈ admiss n) ∧ r ≤ Erdos507.α n := by
  have hh : ∀ t ∈ triples n, 0 < size p t := fun t ht => hr.trans_le (h t ht)
  have hp := injective hn hh
  have hs : univ.image p ∈ admiss n := by
    refine ⟨by rw [card_image_of_injective _ hp,card_univ,Fintype.card_fin],?_,not_col hn hh⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hi i
  refine ⟨hs,le_trans ?_ (le_csSup (bounded hn) ⟨_,hs,rfl⟩)⟩
  change r ≤ sInf (widths _)
  rw [as_image hp]
  apply le_csInf
  · obtain ⟨t,ht⟩ := sample hn
    exact ⟨_,t,ht,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact h t ht

def arc (n : ℕ) (i : Fin n) : ℝ² :=
  !₂[(i.val:ℝ)/(2*n), (i.val:ℝ)^2 / (2*(n:ℝ)^2)]

lemma arc_in (hn : 0 < n) : inside (arc n) := by
  intro i
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have h1 : (i.val:ℝ)/(2*n) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];linarith
  have h2 : (i.val:ℝ)^2/(2*(n:ℝ)^2) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]
  rw [disk]
  simp only [arc]
  change ((i.val:ℝ)/(2*n))^2 + ((i.val:ℝ)^2/(2*(n:ℝ)^2))^2 ≤ _
  linarith [pow_le_pow_left₀ (by positivity) h1 2,pow_le_pow_left₀ (by positivity) h2 2]

lemma spacing (i j : Fin n) (h : i ≠ j) : 1 ≤ |(i.val:ℝ) - j.val| := by
  have h1 : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne h1 with h2|h2
  · rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast (show i.val+1 ≤ j.val from h2)
  · apply le_trans _ (le_abs_self _)
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast (show j.val+1 ≤ i.val from h2)

lemma arc_size (hn : 0 < n) (t) (ht : t ∈ triples n) : 1/(8*(n:ℝ)^3) ≤ size (arc n) t := by
  have h := (mem_filter.mp ht).2
  have a := spacing _ _ (h.ne (by decide : (0:Fin 3) ≠ 1))
  have b := spacing _ _ (h.ne (by decide : (0:Fin 3) ≠ 2))
  have c := spacing _ _ (h.ne (by decide : (1:Fin 3) ≠ 2))
  have eq : triangle_area (arc n (t 0)) (arc n (t 1)) (arc n (t 2)) =
      (((t 0).val:ℝ) - (t 1).val) * (((t 0).val:ℝ) - (t 2).val) *
        (((t 2).val:ℝ) - (t 1).val) / (8*(n:ℝ)^3) := by
    rw [triangle_area_eq_det,Matrix.det_fin_three]
    simp [arc]
    field_simp
    ring
  rw [size,eq,abs_div,abs_of_pos (by positivity : 0 < 8*(n:ℝ)^3),abs_mul,abs_mul,
    abs_sub_comm ((t 2).val:ℝ)]
  gcongr
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c

lemma parabola (hn : 3 ≤ n) : (admiss n).Nonempty ∧ 1/(8*(n:ℝ)^3) ≤ Erdos507.α n := by
  have hpos : 0 < n := by omega
  obtain ⟨ha,hb⟩ := witness hn (arc_in hpos) (by positivity) (arc_size hpos)
  exact ⟨⟨_,ha⟩,hb⟩

end Heil
end

noncomputable section
namespace Heil
open Finset EuclideanGeometry
variable {n : ℕ}

def reciprocal (q : Fin n → ℝ²) (t : Fin 3 → Fin n) : ℝ := (size q t)⁻¹

def moment (q : Fin n → ℝ²) := mean (triples n) (reciprocal q) (prec n)

def row (q : Fin n → ℝ²) : ℝ :=
  if ∀ t ∈ triples n, 0 < size q t then (moment q)⁻¹ else 0

def weight (f : Fin n → Site n) : ℝ := row (site ∘ f)

def formula (n : ℕ) : ℝ := mean (table n) weight (prec n)

lemma rn (q : Fin n → ℝ²) (t) (_ : t ∈ triples n) : 0 ≤ reciprocal q t :=
  inv_nonneg.mpr (abs_nonneg _)

lemma row_nn (q : Fin n → ℝ²) : 0 ≤ row q := by
  unfold row
  split
  · exact inv_nonneg.mpr (mean_nn (rn q) _)
  · exact le_rfl

lemma moment_pos (hn : 3 ≤ n) {q : Fin n → ℝ²} (h : ∀ t ∈ triples n, 0 < size q t) :
    0 < moment q := by
  have hn' : 0 < n := by omega
  obtain ⟨t,ht⟩ := sample hn
  have h1 : 0 < reciprocal q t := inv_pos.mpr (h t ht)
  exact pos_of_mul_pos_right
    (h1.trans_le (score hn' (tri_card hn') (rn q) ht)) (fact_pos n).le

lemma row_lower (hn : 3 ≤ n) {q : Fin n → ℝ²} {r : ℝ}
    (h : ∀ t ∈ triples n, r ≤ size q t) : r ≤ row q := by
  rcases le_or_gt r 0 with hr|hr
  · exact hr.trans (row_nn q)
  have hs : ∀ t ∈ triples n, 0 < size q t := fun t ht => hr.trans_le (h t ht)
  rw [row,if_pos hs,le_inv_comm₀ hr (moment_pos hn hs)]
  apply mean_le (rn q) _ (by positivity)
  intro t ht
  exact (one_div_le_one_div_of_le hr (h t ht)) |> fun z => by
    simpa only [one_div,reciprocal] using z

lemma positive (hn : 3 ≤ n) : 0 < Erdos507.α n :=
  lt_of_lt_of_le (by positivity) (parabola hn).2

lemma row_upper (hn : 3 ≤ n) {q : Fin n → ℝ²} (hi : inside q) :
    row q ≤ factor n * Erdos507.α n := by
  have hn' : 0 < n := by omega
  have hf := fact_pos n
  rw [row]
  split
  next hs =>
    have hm := moment_pos hn hs
    have h1 (t) (ht : t ∈ triples n) : (moment q)⁻¹ / factor n ≤ size q t := by
      have hc : (size q t)⁻¹ ≤ factor n * moment q :=
        score hn' (tri_card hn') (rn q) ht
      rw [div_eq_mul_inv,← mul_inv_rev]
      exact (inv_le_comm₀ (by positivity) (hs t ht)).mpr hc
    rw [mul_comm,← div_le_iff₀ hf]
    exact (witness hn hi (by positivity) h1).2
  next => exact mul_nonneg hf.le (positive hn).le

lemma formula_upper (hn : 3 ≤ n) : formula n ≤ factor n * Erdos507.α n := by
  apply mean_le (fun f _ => row_nn (site ∘ f)) _ (mul_nonneg (fact_pos n).le (positive hn).le)
  intro f hf
  exact row_upper hn (fun i => site_in (by omega) (f i) ((mem_filter.mp hf).2 i))

lemma formula_lower (hn : 3 ≤ n) :
    Erdos507.α n ≤ factor n * formula n + 6 * (1 / mesh n) := by
  have hn' : 0 < n := by omega
  change sSup (Erdos507.minTriangleArea '' admiss n) ≤ _
  apply csSup_le ((parabola hn).1.image _)
  rintro _ ⟨S,hS,rfl⟩
  obtain ⟨p,hp,hi,rfl⟩ := realize hS
  choose f hf he using fun i => snap hn' (hi i)
  have hq : inside (site ∘ f) := fun i => site_in hn' (f i) (hf i)
  rw [← sub_le_iff_le_add]
  apply le_trans _ (score hn' (table_card hn') (a:=weight)
    (fun g _ => row_nn (site ∘ g)) (j:=f) (mem_filter.mpr ⟨mem_univ _,hf⟩))
  apply row_lower hn
  intro t ht
  rw [sub_le_iff_le_add]
  exact (least hp t ht).trans (drift hi hq he t)

end Heil
end

noncomputable section
namespace Heil
open Filter Asymptotics Topology
variable {n : ℕ}

lemma resolution (hn : 3 ≤ n) : 6 * (1 / mesh n : ℝ) ≤ Erdos507.α n / n := by
  apply le_trans _ (div_le_div_of_nonneg_right (parabola hn).2 (Nat.cast_nonneg n))
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [mesh,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  field_simp
  norm_num

lemma sandwich (hn : 3 ≤ n) :
    (1 - 1/(n:ℝ)) / factor n ≤ formula n / Erdos507.α n ∧
    formula n / Erdos507.α n ≤ factor n := by
  have ha := positive hn
  have hf := fact_pos n
  constructor
  · rw [div_le_div_iff₀ hf ha,sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [resolution hn,formula_lower hn]
  · exact (div_le_iff₀ ha).mpr (formula_upper hn)

lemma equivalent : Erdos507.α ~[atTop] formula := by
  symm
  apply isEquivalent_of_tendsto_one
  have h : Tendsto factor atTop (𝓝 1) := by
    simpa only [add_zero] using! (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun n : ℕ => (1 - 1/(n:ℝ)) / factor n) atTop (𝓝 1) := by
    simpa only [sub_zero,div_one] using!
      ((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)).div h one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h
    ((eventually_ge_atTop 3).mono fun _ hn => (sandwich hn).1)
    ((eventually_ge_atTop 3).mono fun _ hn => (sandwich hn).2)
end Heil
end

noncomputable def OMA.answer : ℕ → ℝ := Heil.formula

theorem OMA.solution : Erdos507.erdos_507.equivalent.answer = OMA.answer →
    type_of% @Erdos507.erdos_507.equivalent := by
  intro h
  rw [h]
  exact Heil.equivalent
