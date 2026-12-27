import OMAStatements.S_mo_71455
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

open OMA.S_mo_71455 ComplexConjugate

namespace OMA.P_mo_71455

theorem second (a b x y : ℝ) (hne : (x-a)^2 + (y-b)^2 ≠ 0) :
    let n := 1 - x^2 - y^2
    let d := (x-a)^2 + (y-b)^2
    deriv (fun s => deriv (fun t => poissonKernel a b t y) s) x =
      ((-2*d - 2*n)*d - 4*(x-a)*((-2*x)*d - n*(2*(x-a)))) / d^3 := by
  let n (s : ℝ) := 1 - s^2 - y^2
  let d (s : ℝ) := (s-a)^2 + (y-b)^2
  let q (s : ℝ) := (-2*s)*d s - n s*(2*(s-a))
  change deriv (fun s => deriv (fun t => n t / d t) s) x =
    ((-2*d x - 2*n x)*d x - 4*(x-a)*q x) / (d x)^3
  have hi (s : ℝ) : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id' s
  have hs (s : ℝ) : HasDerivAt (fun t => t-a) 1 s := by
    exact HasDerivAt.congr_deriv (HasDerivAt.sub (hi s) (hasDerivAt_const s a)) (by ring)
  have hn (s : ℝ) : HasDerivAt n (-2*s) s := by
    have h := ((hi s).fun_pow 2).const_sub 1
    exact HasDerivAt.congr_deriv (HasDerivAt.sub h (hasDerivAt_const s (y^2))) (by ring)
  have hd (s : ℝ) : HasDerivAt d (2*(s-a)) s := by
    exact HasDerivAt.congr_deriv (HasDerivAt.add ((hs s).fun_pow 2) (hasDerivAt_const s ((y-b)^2))) (by ring)
  have hq : HasDerivAt q (-2*d x - 2*n x) x := by
    have hleft := ((hi x).const_mul (-2)).mul (hd x)
    have hright := (hn x).mul ((hs x).const_mul 2)
    exact HasDerivAt.congr_deriv (HasDerivAt.sub hleft hright) (by ring)
  have hd2 : HasDerivAt (fun s => (d s)^2) (4*(x-a)*d x) x := by
    exact ((hd x).fun_pow 2).congr_deriv (by ring)
  have hlocal : (fun s => deriv (fun t => n t / d t) s) =ᶠ[nhds x]
      (fun s => q s / (d s)^2) := by
    filter_upwards [(hd x).continuousAt.eventually_ne hne] with s hs
    exact ((hn s).fun_div (hd s) hs).deriv
  have h := ((hq.fun_div hd2 (pow_ne_zero 2 hne)).congr_of_eventuallyEq hlocal).deriv
  rw [h]
  have hx : d x ≠ 0 := hne
  field_simp [hx]

end OMA.P_mo_71455

open OMA.P_mo_71455

theorem OMA.solution : type_of% @OMA.S_mo_71455.main := by
  constructor
  · intro a b x y hab hxy
    have hd : (x-a)^2 + (y-b)^2 ≠ 0 := by
      have h : x ≠ a ∨ y ≠ b := by
        by_contra! h
        exact hxy (Prod.ext h.1 h.2)
      rcases h with h | h
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _))
      · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
    have hswap : (fun t => poissonKernel a b x t) = (fun t => poissonKernel b a t x) := by
      funext t
      unfold poissonKernel
      congr 1 <;> ring
    have hd' : (y-b)^2 + (x-a)^2 ≠ 0 := by rwa [add_comm]
    rw [hswap, second a b x y hd, second b a y x hd']
    rw [show 1-y^2-x^2 = 1-x^2-y^2 by ring,
      show (y-b)^2+(x-a)^2 = (x-a)^2+(y-b)^2 by ring, ← add_div]
    apply div_eq_zero_iff.mpr
    left
    linear_combination (-4 * ((x-a)^2+(y-b)^2)) * hab
  · intro w u hw hu
    have hunit : conj u * u = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
      norm_num
    have hnorm : ‖1 - star w * u‖ = ‖u - w‖ := by
      calc
        ‖1 - star w * u‖ = ‖conj (u - w) * u‖ := by
          rw [Complex.star_def, map_sub, sub_mul, hunit]
        _ = ‖u - w‖ := by rw [norm_mul, Complex.norm_conj, hu, mul_one]
    have hne : u ≠ w := by
      intro h
      exact (ne_of_lt hw) (h ▸ hu)
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
