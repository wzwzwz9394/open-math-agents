import OMAStatements.S_finance_max_min_greedy_matching

-- Problem: Max-min greedy matching: is the best price-order guarantee two thirds?
-- Upstream: formal-conjectures statements/finance-max-min-greedy-matching.lean:0 (declaration OMA.S_finance_max_min_greedy_matching.main)
-- Credit: @IvanTrendafilov

/-!
# A counterexample to the two-thirds guarantee

Each item carries a vector of hidden labels and a list of noisy readings
of that vector. A buyer has the type given by the first reading on its
own item, and may buy any item listing its type. Thus the diagonal
is a perfect matching. The adversary chooses a coordinate and sorts
buyers by their type in this coordinate.

The proof works with finite averages throughout. Ordered pairs of large
sets of transactions have a positive overlap under the noise law. This
rules out many early sales with few available slots (rare_trade). After
independent thinning, inclusion-exclusion and a projection estimate give
one coordinate where the cumulative sales to early buyers are almost
uniform over the remaining hidden labels (proxy_coord, proxy_close).
The capacity inequalities then contradict the proposed guarantee
(sales_end). The last theorem puts the choices in quantifier order.
-/

/-! ## Common -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Fintype ι] [DecidableEq ι]

def dep (a : W → A) (f : W → ℝ) : Prop := ∀ x y, a x = a y → f x = f y

def respects (a : W → A) (f : (ι → W) → ℝ) : Prop := ∀ x y, (∀ i, a (x i) = a (y i)) → f x = f y

def psi (r x z : ℝ) := (1-r)*x*z + r*(x+z-1)/2

def box {X : Type} (f : X → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

def corr (a : W → A) (b : W → B) (r : ℝ) : Prop :=
  ∀ f g : W → ℝ, dep a f → dep b g → (𝔼 w, f w) = 0 → (𝔼 w, g w) = 0 →
   (𝔼 w, f w * g w)^2 ≤ r^2 * (𝔼 w, f w ^ 2) * (𝔼 w, g w ^ 2)

def proj (s : Finset ι) (f : (ι → W) → ℝ) (x : ι → W) := 𝔼 y, f (s.piecewise x y)

def normSq {X : Type} [Fintype X] (f : X → ℝ) := 𝔼 x, f x ^ 2

def pairAvg {X : Type} [Fintype X] (f g : X → ℝ) := 𝔼 x, f x * g x

def cmp (s : Finset ι) (f : (ι → W) → ℝ) (x : ι → W) :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * proj t f x

def smooth (t : ℝ) (f : (ι → W) → ℝ) (x : ι → W) :=
  ∑ s : Finset ι, t ^ s.card * cmp s f x

end
end PriceMatch

end

/-! ## Measures -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

variable {V X U : Type} [Fintype V] [Fintype X]

def mass (T : Finset V) : ℝ := (T.card : ℝ) / Fintype.card V

def law (T : Finset V) (z : V → U) (p : X → U) (f : X → ℝ) : Prop :=
  box f ∧ dep p f ∧ ∀ h : U → ℝ, (𝔼 x, f x * h (p x)) = 𝔼 v, if v ∈ T then h (z v) else 0

def tag (a : W → A) (x : ι → W) : ι → A := a ∘ x

def cell (a : W → A) (J : Finset ι) (x : ι → W) : (↥J → A) := fun j => a (x j)

def past (T : Finset V) (t : V → ℤ) (i : V) := T.filter (fun v => t v ≤ t i)

def copies (z : V → U) (p : X → U) : Prop := ∀ h : U → ℝ, (𝔼 v, h (z v)) = 𝔼 x, h (p x)


end
end PriceMatch

end

/-! ## Laws -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

section MarkedLaws
variable {V X U : Type} [Fintype V] [Fintype X] [DecidableEq U]

/-- The fraction of representatives of a value that belong to the selected set. -/
private def markedFraction (T : Finset V) (z : V → U) (u : U) : ℝ :=
  𝔼 v ∈ univ with z v = u, if v ∈ T then (1 : ℝ) else 0

private theorem markedFraction_box (T : Finset V) (z : V → U) :
    box (markedFraction T z) := by
  intro u
  unfold markedFraction
  constructor
  · exact expect_nonneg fun _ _ => by split <;> norm_num
  · rcases (univ.filter (fun v => z v = u)).eq_empty_or_nonempty with h | h
    · rw [h, expect_empty]
      exact zero_le_one
    · exact expect_le h fun _ _ => by split <;> norm_num

/-- Count a weighted mark by first summing over the fibers of the label. -/
private theorem markedFraction_mean (T : Finset V) (z : V → U) (h : U → ℝ) :
    (𝔼 v, markedFraction T z (z v) * h (z v)) =
      𝔼 v, if v ∈ T then h (z v) else 0 := by
  have hm : ∀ v ∈ (univ : Finset V), z v ∈ univ.image z :=
    fun v hv => mem_image.mpr ⟨v, hv, rfl⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine congrArg (fun y : ℝ => y / (Fintype.card V : ℝ)) ?_
  rw [← sum_fiberwise_of_maps_to hm (fun v => markedFraction T z (z v) * h (z v)),
      ← sum_fiberwise_of_maps_to hm (fun v => if v ∈ T then h (z v) else 0)]
  refine sum_congr rfl fun u _ => ?_
  calc
    _ = ∑ _v ∈ univ.filter (fun v => z v = u), markedFraction T z u * h u := by
      refine sum_congr rfl fun v hv => ?_
      rw [(mem_filter.mp hv).2]
    _ = ∑ v ∈ univ.filter (fun v => z v = u), (if v ∈ T then (1 : ℝ) else 0) * h u := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, markedFraction, card_mul_expect, sum_mul]
    _ = _ := by
      refine sum_congr rfl fun v hv => ?_
      rw [(mem_filter.mp hv).2, ite_mul, one_mul, zero_mul]

/-- Injectively represented marks have a density bounded by one under the copy law. -/
theorem law_exists {V X U : Type} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [DecidableEq U]
    (T : Finset V) (z z₀ : V → U) (p : X → U)
    (hc : copies z₀ p) (e : V → V) (he : Set.InjOn e ↑T)
    (hz : ∀ i ∈ T, z i = z₀ (e i)) : ∃ f, law T z p f := by
  let F := markedFraction (T.image e) z₀
  refine ⟨fun x => F (p x), fun x => markedFraction_box _ _ _, ?_, ?_⟩
  · intro x y heq
    exact congrArg F heq
  · intro h
    calc
      _ = 𝔼 v, F (z₀ v) * h (z₀ v) := (hc (fun u => F u * h u)).symm
      _ = 𝔼 v, if v ∈ T.image e then h (z₀ v) else 0 := markedFraction_mean _ _ _
      _ = _ := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
          sum_ite_mem_eq, sum_ite_mem_eq, sum_image he]
        exact congrArg (fun y : ℝ => y / (Fintype.card V : ℝ))
          (sum_congr rfl fun v hv => congrArg h (hz v hv).symm)

private theorem law_atom_pos (p : X → U) (x : X) :
    0 < (𝔼 y, if p y = p x then (1 : ℝ) else 0) := by
  apply expect_pos'
  · intro y _
    split <;> norm_num
  · exact ⟨x, mem_univ x, by simp⟩

private theorem law_atom_eq {T : Finset V} {z : V → U} {p : X → U} {f : X → ℝ}
    (hf : law T z p f) (x : X) :
    f x * (𝔼 y, if p y = p x then (1 : ℝ) else 0) =
      𝔼 v, if v ∈ T then (if z v = p x then (1 : ℝ) else 0) else 0 := by
  refine Eq.trans ?_ (hf.2.2 (fun u => if u = p x then 1 else 0))
  rw [mul_expect]
  refine expect_congr rfl fun y _ => ?_
  by_cases h : p y = p x
  · rw [hf.2.1 y x h]
  · simp only [if_neg h, mul_zero]

/-- Adding marks can only increase the density at each observed value. -/
theorem law_mono {V X U : Type} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [DecidableEq U]
    {T S : Finset V} {z : V → U}
    {p : X → U} {f g : X → ℝ} (hf : law T z p f) (hg : law S z p g) (ht : T ⊆ S)
    (x : X) : f x ≤ g x := by
  apply (mul_le_mul_iff_left₀ (law_atom_pos p x)).mp
  rw [law_atom_eq hf x, law_atom_eq hg x]
  refine expect_le_expect fun v _ => ?_
  by_cases hv : v ∈ T
  · rw [if_pos hv, if_pos (ht hv)]
  · rw [if_neg hv]
    split_ifs <;> norm_num

/-- A positive value must be represented by an actual marked point. -/
theorem law_supp {V X U : Type} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [DecidableEq U]
    {T : Finset V} {z : V → U} {p : X → U}
    {f : X → ℝ} (hf : law T z p f) (x : X) (hx : 0 < f x) :
    ∃ v ∈ T, z v = p x := by
  have h := mul_pos hx (law_atom_pos p x)
  rw [law_atom_eq hf x] at h
  obtain ⟨v, _, hv⟩ := exists_lt_of_lt_expect univ_nonempty h
  refine ⟨v, ?_, ?_⟩
  · by_contra hn
    simp [hn] at hv
  · by_contra hn
    simp [hn] at hv

end MarkedLaws
end
end PriceMatch

end

/-! ## Drift -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

private theorem driftAbs {x y s u v : ℝ} (hx : |x| ≤ s) (hy : |y| ≤ s)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    |v*x + u*y| ≤ 2*s := by
  calc
    _ ≤ |v*x| + |u*y| := abs_add_le _ _
    _ = v*|x| + u*|y| := by rw [abs_mul, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg hu.1]
    _ ≤ s + s := add_le_add ((mul_le_of_le_one_left (abs_nonneg x) hv.2).trans hx)
      ((mul_le_of_le_one_left (abs_nonneg y) hu.2).trans hy)
    _ = _ := by ring

private theorem driftErrors {x y u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hf : 0 ≤ u+x ∧ u+x ≤ 1) :
    let a := v*x + u*y
    let h := (u+x)*(v+y) - u*v
    let S := |x|^3 + |y|^3;
    -(h^2 - a^2) ≤ 4*S ∧ -(h*a^2) ≤ 8*S := by
  intro a h S
  let s := max |x| |y|
  have hx : |x| ≤ s := le_max_left _ _
  have hy : |y| ≤ s := le_max_right _ _
  have hs : 0 ≤ s := (abs_nonneg _).trans hx
  have hs3 : s^3 ≤ S := by
    unfold s S
    rcases le_total |x| |y| with hxy | hyx
    · rw [max_eq_right hxy]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hyx]
      exact le_add_of_nonneg_right (by positivity)
  have ha : |a| ≤ 2*s := driftAbs hx hy hu hv
  have hh : |h| ≤ 2*s := by
    rw [show h = v*x + (u+x)*y by unfold h; ring]
    exact driftAbs hx hy hf hv
  constructor
  · have hadd : |h+a| ≤ 4*s :=
      (abs_add_le _ _).trans ((add_le_add hh ha).trans_eq (by ring))
    calc
      _ ≤ |h^2 - a^2| := neg_le_abs _
      _ = |x| * |y| * |h+a| := by
        rw [show h^2-a^2 = x*y*(h+a) by unfold h a; ring, abs_mul, abs_mul]
      _ ≤ s*s*(4*s) := by gcongr
      _ = 4*s^3 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ |h*a^2| := neg_le_abs _
      _ = |h| * |a|^2 := by rw [abs_mul, abs_pow]
      _ ≤ (2*s)*(2*s)^2 := by gcongr
      _ = 8*s^3 := by ring
      _ ≤ _ := by gcongr

private theorem driftScale (j : ℕ) :
    4*((j:ℝ)+2)^2 ≤ 3*(4:ℝ)^(j+2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show j.succ + 2 = (j+2)+1 by omega, pow_succ (4:ℝ)]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]

private theorem driftQuadratic {j : ℕ} {u v A B C r : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hmr : ((j:ℝ)+2)*r ≤ ((j:ℝ)+2)-1) (hc : C^2 ≤ r^2 * A * B) :
    0 ≤ ((j:ℝ)+2)*(u*v)^(j+1)*C +
    (((j:ℝ)+2)*((j:ℝ)+1)/2)*(u*v)^j*(v^2*A+u^2*B+(2*u*v)*C) := by
  have hbound : -(2*u*v)*C ≤ r*(v^2*A+u^2*B) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = (2*u*v)^2 * C^2 := by ring
      _ ≤ (2*u*v)^2 * (r^2*A*B) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ ≤ (r*(v^2*A+u^2*B))^2 := by nlinarith only [sq_nonneg (r*(v^2*A-u^2*B))]
  have hlin : 0 ≤ ((j:ℝ)+1)*(v^2*A+u^2*B) + 2*((j:ℝ)+2)*u*v*C := by
    linarith only [mul_le_mul_of_nonneg_right hmr (show 0 ≤ v^2*A+u^2*B by positivity),
      mul_le_mul_of_nonneg_left hbound (show 0 ≤ (j:ℝ)+2 by positivity)]
  calc
    _ ≤ (((j:ℝ)+2)/2*(u*v)^j) * (((j:ℝ)+1)*(v^2*A+u^2*B) + 2*((j:ℝ)+2)*u*v*C) :=
      mul_nonneg (by positivity) hlin
    _ = _ := by rw [pow_succ]; ring

private theorem driftWeight {z S t K c : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (hS : 0 ≤ S)
    (ht : t ≤ c*S) (hK : 0 ≤ K) (hc : 0 ≤ c) (k : ℕ) :
    K*z^k*t ≤ K*(c*S) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  exact (mul_le_mul_of_nonneg_left ht (pow_nonneg hz.1 _)).trans
    (mul_le_of_le_one_left (mul_nonneg hc hS) (pow_le_one₀ hz.1 hz.2))

private theorem driftStep {F z h a S : ℝ} (hF : 0 ≤ F ∧ F ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hS : 0 ≤ S) (heq : F = z+h)
    (he : -(h^2-a^2) ≤ 4*S ∧ -(h*a^2) ≤ 8*S) (j : ℕ) :
    z^(j+2)+ ((j:ℝ)+2)*z^(j+1)*h +
        (((j:ℝ)+2)*((j:ℝ)+1)/2)*z^j*a^2
    ≤ F^(j+2)+(4:ℝ)^(j+2)*S := by
  induction j with
  | zero =>
    rw [heq]
    norm_num
    linarith only [he.1, hS]
  | succ j ih =>
    let m := (j:ℝ)+2
    let K := ((j:ℝ)+2)*((j:ℝ)+1)/2
    let P := z^(j+2)+m*z^(j+1)*h+K*z^j*a^2
    have hP : F*P ≤ F^(j.succ+2) + (4:ℝ)^(j+2)*S := by
      calc
        F*P ≤ F*(F^(j+2)+(4:ℝ)^(j+2)*S) := mul_le_mul_of_nonneg_left ih hF.1
        _ = F^(j.succ+2) + F*((4:ℝ)^(j+2)*S) := by
          rw [mul_add, pow_succ' F (j+2)]
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hF.2)
    calc
      _ = F*P + m*z^(j+1)*(-(h^2-a^2)) + K*z^j*(-(h*a^2)) := by
        unfold P K m
        rw [heq]
        push_cast
        simp only [pow_succ]
        ring
      _ ≤ F^(j.succ+2) + (4:ℝ)^(j+2)*S + m*(4*S) + K*(8*S) :=
        add_le_add (add_le_add hP (driftWeight hz hS he.1 (by unfold m; positivity)
          (by norm_num) _)) (driftWeight hz hS he.2 (by unfold K; positivity) (by norm_num) _)
      _ ≤ _ := by
        unfold K m
        rw [Nat.succ_eq_add_one, pow_succ (4:ℝ) (j+2)]
        linarith only [mul_le_mul_of_nonneg_right (driftScale j) hS]

private theorem driftProd {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    0 ≤ u*v ∧ u*v ≤ 1 :=
  ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_left hv.1 hu.2).trans hv.2⟩

private theorem driftPoint {f g u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hf : 0 ≤ f ∧ f ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) (j : ℕ) :
    (u*v)^(j+2)+ ((j:ℝ)+2)*(u*v)^(j+1)*(f*g-u*v) +
      (((j:ℝ)+2)*((j:ℝ)+1)/2)*(u*v)^j*(v*(f-u)+u*(g-v))^2
    ≤ (f*g)^(j+2)+(4:ℝ)^(j+2)*(|f-u|^3+|g-v|^3) := by
  have hx : u+(f-u) = f := by ring
  have hy : v+(g-v) = g := by ring
  apply driftStep (driftProd hf hg) (driftProd hu hv) (by positivity) (by ring)
  have he := driftErrors (x:=f-u) (y:=g-v) hu hv (by rw [hx]; exact hf)
  dsimp only at he
  rw [hx, hy] at he
  exact he

/-- A one-letter second-order drift bound, including the cubic error. -/
theorem drift {W A B : Type} [Fintype W] [Nonempty W] {a : W → A} {b : W → B}
    {r : ℝ} (hr : 0 ≤ r) (hc : corr a b r)
    (m : ℕ) (hm : 2 ≤ m) (hmr : (m:ℝ)*r ≤ m-1)
    (f g : W → ℝ) (hf : box f) (hg : box g) (ha : dep a f) (hb : dep b g) :
    ((𝔼 w, f w) * (𝔼 w, g w))^m ≤ (𝔼 w, (f w*g w)^m) +
    (4:ℝ)^m * ((𝔼 w, |f w - (𝔼 x, f x)|^3) + (𝔼 w, |g w - (𝔼 x, g x)|^3)) := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, m=j+2 := ⟨m-2, by omega⟩
  push_cast at hmr
  let u := 𝔼 w, f w
  let v := 𝔼 w, g w
  let X := fun w => f w - u
  let Y := fun w => g w - v
  have hu : 0 ≤ u ∧ u ≤ 1 :=
    ⟨expect_nonneg (fun w _ => (hf w).1), expect_le univ_nonempty (fun w _ => (hf w).2)⟩
  have hv : 0 ≤ v ∧ v ≤ 1 :=
    ⟨expect_nonneg (fun w _ => (hg w).1), expect_le univ_nonempty (fun w _ => (hg w).2)⟩
  have hX : (𝔼 w, X w) = 0 := by
    unfold X u
    rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hY : (𝔼 w, Y w) = 0 := by
    unfold Y v
    rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hxy := hc X Y (fun x y h => congrArg (· - u) (ha x y h))
    (fun x y h => congrArg (· - v) (hb x y h)) hX hY
  have hquad := driftQuadratic (j:=j) hu.1 hv.1
    (expect_nonneg (fun w _ => sq_nonneg (X w)))
    (expect_nonneg (fun w _ => sq_nonneg (Y w))) hr hmr hxy
  have hfirst : (𝔼 w, (f w*g w-u*v)) = (𝔼 w, X w*Y w) := by
    calc
      _ = 𝔼 w, (v*X w + u*Y w + X w*Y w) := by
        apply expect_congr rfl
        intro w _
        unfold X Y
        ring
      _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
          hX, hY, mul_zero, mul_zero, add_zero, zero_add]
  have hsecond : (𝔼 w, (v*X w+u*Y w)^2) =
      v^2*(𝔼 w, X w^2) + u^2*(𝔼 w, Y w^2) + (2*u*v)*(𝔼 w, X w*Y w) := by
    calc
      _ = 𝔼 w, (v^2*X w^2 + u^2*Y w^2 + (2*u*v)*(X w*Y w)) := by
        apply expect_congr rfl
        intro w _
        ring
      _ = _ := by simp only [expect_add_distrib, ← mul_expect]
  have hpoint : (𝔼 w, ((u*v)^(j+2)+ ((j:ℝ)+2)*(u*v)^(j+1)*(f w*g w-u*v) +
      (((j:ℝ)+2)*((j:ℝ)+1)/2)*(u*v)^j*(v*X w+u*Y w)^2)) ≤
      (𝔼 w, ((f w*g w)^(j+2)+(4:ℝ)^(j+2)*(|X w|^3+|Y w|^3))) :=
    expect_le_expect (fun w _ => driftPoint hu hv (hf w) (hg w) j)
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, hfirst, hsecond] at hpoint
  rw [add_assoc] at hpoint
  exact (le_add_of_nonneg_right hquad).trans hpoint

end
end PriceMatch

end

/-! ## Projections -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι W A : Type} [Fintype W] [Fintype ι] [DecidableEq ι]

theorem proj_empty (f : (ι → W) → ℝ) (x : ι → W) :
    proj ∅ f x = 𝔼 y, f y := by
  simp only [proj, piecewise_empty]

theorem proj_univ [Nonempty W] (f : (ι → W) → ℝ) :
    proj univ f = f := by
  funext x
  simp only [proj, piecewise_univ, Fintype.expect_const]

theorem proj_box [Nonempty W] {f : (ι → W) → ℝ} (s : Finset ι) (hf : box f) :
    box (proj s f) := by
  intro x
  unfold proj
  exact ⟨expect_nonneg fun _ _ => (hf _).1, expect_le univ_nonempty fun _ _ => (hf _).2⟩

theorem proj_respects {a : W → A} {f : (ι → W) → ℝ} (s : Finset ι)
    (hf : respects a f) : respects a (proj s f) := by
  intro x y h
  unfold proj
  refine expect_congr rfl fun z _ => hf _ _ ?_
  intro i
  by_cases hi : i ∈ s <;> simp [hi, h i]

/-- Exchange the two independent words outside the given coordinate set. -/
private theorem pm_swap_expect (s : Finset ι) (F : (ι → W) → (ι → W) → ℝ) :
    (𝔼 x, 𝔼 y, F (s.piecewise x y) (s.piecewise y x)) = 𝔼 x, 𝔼 y, F x y := by
  let e : (ι → W) × (ι → W) → (ι → W) × (ι → W) :=
    fun p => (s.piecewise p.1 p.2, s.piecewise p.2 p.1)
  have he : Function.Involutive e := by
    intro p
    simp only [e, piecewise_idem_left, piecewise_idem_right, piecewise_same]
  rw [← expect_product', ← expect_product']
  exact Finset.expect_equiv (he.toPerm) (fun _ => by simp) (fun _ _ => rfl)

theorem proj_proj [Nonempty W] (s t : Finset ι) (f : (ι → W) → ℝ) :
    proj s (proj t f) = proj (s ∩ t) f := by
  funext x
  calc
    proj s (proj t f) x = 𝔼 y, 𝔼 z, f ((s ∩ t).piecewise x (t.piecewise y z)) := by
      unfold proj
      refine expect_congr rfl fun y _ => expect_congr rfl fun z _ => congrArg f ?_
      funext i
      by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [hi, hj]
    _ = 𝔼 y, 𝔼 _z : ι → W, f ((s ∩ t).piecewise x y) :=
      pm_swap_expect t (fun y _ => f ((s ∩ t).piecewise x y))
    _ = proj (s ∩ t) f x := by simp only [Fintype.expect_const, proj]

theorem proj_pair (s : Finset ι) (f g : (ι → W) → ℝ) :
    pairAvg (proj s f) g = pairAvg f (proj s g) := by
  simp only [pairAvg, proj, expect_mul, mul_expect]
  rw [← pm_swap_expect s (fun x y => f x * g (s.piecewise x y))]
  simp only [piecewise_idem_left, piecewise_idem_right, piecewise_same]

/-- The alternating subset sum is a finite difference in each coordinate. -/
private def pmDiff (s : Finset ι) (h : Finset ι → ℝ) :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * h t

omit [Fintype ι] in
private theorem pmDiff_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (h : Finset ι → ℝ) :
    pmDiff (insert i s) h = pmDiff s (fun t => h (insert i t)) - pmDiff s h := by
  unfold pmDiff
  rw [sum_powerset_insert hi, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hts := mem_powerset.mp ht
  have hc : s.card + 1 - t.card = s.card - t.card + 1 := by
    have := card_le_card hts
    omega
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono hts hi),
    hc, Nat.add_sub_add_right, pow_succ]
  ring

omit [Fintype ι] in
private theorem sum_pmDiff (s : Finset ι) (h : Finset ι → ℝ) :
    ∑ t ∈ s.powerset, pmDiff t h = h s := by
  induction s using Finset.induction_on generalizing h with
  | empty => simp [pmDiff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← ih (fun t => h (insert i t))]
    refine sum_congr rfl fun t ht => ?_
    rw [pmDiff_insert (notMem_mono (mem_powerset.mp ht) hi)]
    ring

theorem sum_cmp [Nonempty W] (f : (ι → W) → ℝ) (x : ι → W) :
    ∑ s : Finset ι, cmp s f x = f x := by
  have h := sum_pmDiff univ (fun u => proj u f x)
  rw [powerset_univ, proj_univ] at h
  exact h

private theorem pm_proj_cmp_value [Nonempty W] (s t : Finset ι) (f : (ι → W) → ℝ) (x : ι → W) :
    proj s (cmp t f) x = pmDiff t (fun u => proj (s ∩ u) f x) := by
  rw [proj, pmDiff]
  simp only [cmp, expect_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_expect]
  change (-1 : ℝ) ^ (t.card - u.card) * proj s (proj u f) x = _
  rw [proj_proj]

theorem proj_cmp [Nonempty W] (s t : Finset ι) (f : (ι → W) → ℝ) :
    proj s (cmp t f) = if t ⊆ s then cmp t f else 0 := by
  funext x
  rw [pm_proj_cmp_value]
  by_cases ht : t ⊆ s
  · rw [if_pos ht, pmDiff, cmp]
    refine sum_congr rfl fun u hu => ?_
    rw [inter_eq_right.mpr (Subset.trans (mem_powerset.mp hu) ht)]
  · rw [if_neg ht, Pi.zero_apply]
    obtain ⟨i, hit, his⟩ := Finset.not_subset.mp ht
    rw [← insert_erase hit, pmDiff_insert (notMem_erase i t)]
    simp only [inter_insert_of_notMem his, sub_self]

end
end PriceMatch

end

/-! ## Smooth -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι W A : Type} [Fintype W] [Fintype ι] [DecidableEq ι]

theorem proj_weighted_sum {κ : Type} (s : Finset ι) (I : Finset κ)
    (c : κ → ℝ) (F : κ → (ι → W) → ℝ) (x : ι → W) :
    proj s (fun y => ∑ j ∈ I, c j * F j y) x = ∑ j ∈ I, c j * proj s (F j) x := by
  simp only [proj, expect_sum_comm, mul_expect]

theorem cmp_respects {a : W → A} (s : Finset ι) {f : (ι → W) → ℝ}
    (hf : respects a f) : respects a (cmp s f) := by
  intro x y h
  unfold cmp
  refine sum_congr rfl fun u _ => ?_
  rw [proj_respects u hf x y h]

theorem smooth_respects {a : W → A} (t : ℝ) {f : (ι → W) → ℝ}
    (hf : respects a f) : respects a (smooth t f) := by
  intro x y h
  unfold smooth
  refine sum_congr rfl fun u _ => ?_
  rw [cmp_respects u hf x y h]

variable [Nonempty W]

theorem cmp_proj (s t : Finset ι) (f : (ι → W) → ℝ) :
    cmp s (proj t f) = if s ⊆ t then cmp s f else 0 := by
  rw [← proj_cmp t s f]
  funext x
  unfold cmp
  rw [proj_weighted_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [proj_proj, proj_proj, inter_comm u t]

theorem proj_smooth (s : Finset ι) (t : ℝ) (f : (ι → W) → ℝ) :
    proj s (smooth t f) = smooth t (proj s f) := by
  funext x
  unfold smooth
  rw [proj_weighted_sum]
  simp only [proj_cmp, cmp_proj]

/-- Smooth only coordinates in J. Inserting a coordinate mixes the current
function with its conditional mean after forgetting that coordinate. -/
private def pmSmoothOn (J : Finset ι) (t : ℝ) (f : (ι → W) → ℝ) (x : ι → W) :=
  ∑ s : Finset ι, t ^ (s ∩ J).card * cmp s f x

private theorem pmSmoothOn_insert {i : ι} {J : Finset ι} (hi : i ∉ J)
    (t : ℝ) (f : (ι → W) → ℝ) (x : ι → W) :
    pmSmoothOn (insert i J) t f x =
      t * pmSmoothOn J t f x + (1 - t) * proj (univ.erase i) (pmSmoothOn J t f) x := by
  unfold pmSmoothOn
  rw [proj_weighted_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [proj_cmp]
  by_cases h : i ∈ s
  · have hs : ¬ s ⊆ univ.erase i := fun hs => notMem_erase i univ (hs h)
    have hJ : i ∉ s ∩ J := fun hmem => hi (mem_inter.mp hmem).2
    rw [if_neg hs, Pi.zero_apply, inter_insert_of_mem h, card_insert_of_notMem hJ, pow_succ]
    ring
  · have hs : s ⊆ univ.erase i := subset_erase.mpr ⟨subset_univ s, h⟩
    rw [if_pos hs, inter_insert_of_notMem h]
    ring

private theorem pmSmoothOn_box (J : Finset ι) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {f : (ι → W) → ℝ} (hf : box f) : box (pmSmoothOn J t f) := by
  induction J using Finset.induction_on with
  | empty =>
    intro x
    simpa only [pmSmoothOn, inter_empty, card_empty, pow_zero, one_mul, sum_cmp] using hf x
  | @insert i J hi ih =>
    intro x
    rw [pmSmoothOn_insert hi]
    have hp := proj_box (univ.erase i) ih x
    have hc := sub_nonneg.mpr ht1
    refine ⟨add_nonneg (mul_nonneg ht (ih x).1) (mul_nonneg hc hp.1), ?_⟩
    calc
      _ ≤ t * 1 + (1 - t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ih x).2 ht)
          (mul_le_mul_of_nonneg_left hp.2 hc)
      _ = 1 := by ring

theorem smooth_box (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {f : (ι → W) → ℝ} (hf : box f) : box (smooth t f) := by
  intro x
  simpa only [smooth, pmSmoothOn, inter_univ] using pmSmoothOn_box univ t ht ht1 hf x

end
end PriceMatch

end

/-! ## Fourth -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

/-- Resampling one uniform coordinate leaves the product law unchanged. -/
theorem avg_update {ι W : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    (i : ι) (f : (ι → W) → ℝ) :
    (𝔼 x, 𝔼 z : W, f (Function.update x i z)) = 𝔼 x, f x := by
  let swap : (ι → W) × W → (ι → W) × W :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨x, b⟩
    simp [swap]
  calc
    _ = 𝔼 p : (ι → W) × W, f (swap p).1 :=
      (expect_product univ univ (fun p => f (swap p).1)).symm
    _ = 𝔼 p : (ι → W) × W, f p.1 :=
      Fintype.expect_equiv (hs.toPerm swap) _ _ (fun _ => rfl)
    _ = 𝔼 x, 𝔼 _b : W, f x :=
      expect_product univ univ (fun p : (ι → W) × W => f p.1)
    _ = 𝔼 x, f x := by simp only [Fintype.expect_const]

namespace FourthMoment

variable {W X : Type} [Fintype W] [Fintype X]

private theorem raw_fourth (Z : W → ℝ) :
    (𝔼 b, Z b ^ 4) ≤ Fintype.card W * (𝔼 b, Z b ^ 2)^2 := by
  calc
    _ ≤ 𝔼 b, Z b ^ 2 * ∑ a, Z a ^ 2 := by
      refine expect_le_expect fun b _ => ?_
      rw [show Z b ^ 4 = Z b ^ 2 * Z b ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun a => Z a ^ 2) (fun a _ => sq_nonneg _) (mem_univ b))
        (sq_nonneg _)
    _ = _ := by
      rw [← expect_mul, ← Fintype.card_mul_expect]
      ring

private theorem one_letter [Nonempty W] (C u : ℝ) (Z : W → ℝ)
    (hC : 4 ≤ C) (hW : 3 * (Fintype.card W : ℝ) ≤ C^2)
    (hZ : (𝔼 b, Z b) = 0) :
    (𝔼 b, (u + Z b)^4) ≤ (u^2 + C * (𝔼 b, Z b ^ 2))^2 := by
  calc
    _ ≤ 𝔼 b, (u^4 + 4*u^3 * Z b + 8*u^2 * Z b ^ 2 + 3 * Z b ^ 4) := by
      refine expect_le_expect fun b _ => ?_
      nlinarith only [sq_nonneg (u * Z b - Z b ^ 2)]
    _ = u^4 + 8*u^2 * (𝔼 b, Z b ^ 2) + 3 * (𝔼 b, Z b ^ 4) := by
      simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, hZ, mul_zero, add_zero]
    _ ≤ u^4 + (2*C)*u^2 * (𝔼 b, Z b ^ 2) + (3 * Fintype.card W) * (𝔼 b, Z b ^ 2)^2 := by
      refine add_le_add (add_le_add le_rfl ?_) ?_
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hC]) (sq_nonneg _))
          (expect_nonneg fun _ _ => sq_nonneg _)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (raw_fourth Z) (by norm_num)
    _ ≤ u^4 + (2*C)*u^2 * (𝔼 b, Z b ^ 2) + C^2 * (𝔼 b, Z b ^ 2)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hW (sq_nonneg _))
    _ = _ := by ring

private theorem cross (f g : X → ℝ) (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hf : (𝔼 x, f x ^ 4) ≤ U^2) (hg : (𝔼 x, g x ^ 4) ≤ V^2) :
    (𝔼 x, f x ^ 2 * g x ^ 2) ≤ U * V := by
  apply le_of_sq_le_sq _ (mul_nonneg hU hV)
  calc
    _ ≤ (𝔼 x, (f x ^ 2)^2) * (𝔼 x, (g x ^ 2)^2) :=
      expect_mul_sq_le_sq_mul_sq univ (fun x => f x ^ 2) (fun x => g x ^ 2)
    _ = (𝔼 x, f x ^ 4) * (𝔼 x, g x ^ 4) := by simp only [← pow_mul]
    _ ≤ U^2 * V^2 := mul_le_mul hf hg (expect_nonneg fun _ _ => by positivity) (sq_nonneg U)
    _ = _ := (mul_pow _ _ _).symm

/-- Integrate a test function against the sum of the squared slices. -/
private theorem test (C U D : ℝ) (V : W → ℝ) (g u : X → ℝ) (Z : W → X → ℝ)
    (hC : 0 ≤ C)
    (hu : (𝔼 x, g x * u x ^ 2) ≤ D * U)
    (hz : ∀ b, (𝔼 x, g x * Z b x ^ 2) ≤ D * V b) :
    (𝔼 x, g x * (u x ^ 2 + C * (𝔼 b, Z b x ^ 2))) ≤ D * (U + C * (𝔼 b, V b)) := by
  calc
    _ = (𝔼 x, g x * u x ^ 2) + C * (𝔼 b, 𝔼 x, g x * Z b x ^ 2) := by
      rw [expect_comm (univ : Finset W) (univ : Finset X), mul_expect, ← expect_add_distrib]
      refine expect_congr rfl fun x _ => ?_
      rw [← mul_expect]
      ring
    _ ≤ D * U + C * (𝔼 b, D * V b) :=
      add_le_add hu (mul_le_mul_of_nonneg_left (expect_le_expect fun b _ => hz b) hC)
    _ = _ := by rw [← mul_expect]; ring

/-- Twice applying the test bound reduces all products to the two-factor estimate. -/
private theorem tensor (C U : ℝ) (V : W → ℝ) (u : X → ℝ) (Z : W → X → ℝ)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : ∀ b, 0 ≤ V b)
    (hu : (𝔼 x, u x ^ 4) ≤ U^2)
    (hz : ∀ b, (𝔼 x, Z b x ^ 4) ≤ (V b)^2) :
    (𝔼 x, (u x ^ 2 + C * (𝔼 b, Z b x ^ 2))^2) ≤ (U + C * (𝔼 b, V b))^2 := by
  let Q : X → ℝ := fun x => u x ^ 2 + C * (𝔼 b, Z b x ^ 2)
  let B := U + C * (𝔼 b, V b)
  have he (f : X → ℝ) (D : ℝ) (hD : 0 ≤ D) (hf : (𝔼 x, f x ^ 4) ≤ D^2) :
      (𝔼 x, Q x * f x ^ 2) ≤ B * D := by
    simp_rw [mul_comm (Q _) (_ ^ 2), mul_comm B D]
    exact test C U D V (fun x => f x ^ 2) u Z hC
      (cross f u D U hD hU hf hu)
      (fun b => cross f (Z b) D (V b) hD (hV b) hf (hz b))
  change (𝔼 x, Q x ^ 2) ≤ B^2
  simp only [sq]
  exact test C U B V Q u Z hC (he u U hU hu) (fun b => he (Z b) (V b) (hV b) (hz b))

private theorem step [Nonempty W] (C U : ℝ) (V : W → ℝ) (u : X → ℝ) (Z : W → X → ℝ)
    (hC : 4 ≤ C) (hW : 3 * (Fintype.card W : ℝ) ≤ C^2)
    (hU : 0 ≤ U) (hV : ∀ b, 0 ≤ V b)
    (hu : (𝔼 x, u x ^ 4) ≤ U^2)
    (hz : ∀ b, (𝔼 x, Z b x ^ 4) ≤ (V b)^2)
    (hcen : ∀ x, (𝔼 b, Z b x) = 0) :
    (𝔼 x, 𝔼 b, (u x + Z b x)^4) ≤ (U + C * (𝔼 b, V b))^2 :=
  (expect_le_expect (s := univ) (g := fun x => (u x ^ 2 + C * (𝔼 b, Z b x ^ 2))^2)
    (fun x _ => one_letter C (u x) (fun b => Z b x) hC hW (hcen x))).trans
      (tensor C U V u Z (by linarith only [hC]) hU hV hu hz)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty W]

private def total (J : Finset ι) (H : Finset ι → (ι → W) → ℝ) (x : ι → W) :=
  ∑ s ∈ J.powerset, H s x

private def cost (C : ℝ) (J : Finset ι) (H : Finset ι → (ι → W) → ℝ) :=
  ∑ s ∈ J.powerset, C ^ s.card * normSq (H s)

private def slice (i : ι) (H : Finset ι → (ι → W) → ℝ) (b : W)
    (s : Finset ι) (x : ι → W) :=
  H (insert i s) (Function.update x i b)

omit [Nonempty W] in
private theorem cost_nonneg (C : ℝ) (hC : 0 ≤ C) (J : Finset ι) (H : Finset ι → (ι → W) → ℝ) :
    0 ≤ cost C J H :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hC _) (expect_nonneg fun _ _ => sq_nonneg _)

private theorem slice_energy (i : ι) (H : Finset ι → (ι → W) → ℝ) (s : Finset ι) :
    (𝔼 b, normSq (slice i H b s)) = normSq (H (insert i s)) := by
  unfold normSq slice
  rw [expect_comm]
  exact avg_update i (fun x => H (insert i s) x ^ 2)

private theorem cost_insert (C : ℝ) (J : Finset ι) (i : ι) (hi : i ∉ J)
    (H : Finset ι → (ι → W) → ℝ) :
    cost C (insert i J) H = cost C J H + C * (𝔼 b, cost C J (slice i H b)) := by
  unfold cost
  rw [sum_powerset_insert hi, expect_sum_comm, mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun s hs => ?_)
  have his : i ∉ s := notMem_mono (mem_powerset.mp hs) hi
  rw [card_insert_of_notMem his, pow_succ, ← mul_expect, slice_energy]
  ring

omit [Fintype W] [Fintype ι] [Nonempty W] in
private theorem total_insert (J : Finset ι) (i : ι) (hi : i ∉ J)
    (H : Finset ι → (ι → W) → ℝ)
    (hdep : ∀ s x y, (∀ j ∈ s, x j = y j) → H s x = H s y)
    (b : W) (x : ι → W) :
    total (insert i J) H (Function.update x i b) = total J H x + total J (slice i H b) x := by
  unfold total slice
  rw [sum_powerset_insert hi]
  refine congrArg (· + _) (sum_congr rfl fun s hs => hdep s _ _ fun j hj => ?_)
  have hji : j ≠ i := ne_of_mem_of_not_mem (mem_powerset.mp hs hj) hi
  exact Function.update_of_ne hji _ _

omit [Fintype W] [Fintype ι] [Nonempty W] in
private theorem slice_dep (i : ι) (H : Finset ι → (ι → W) → ℝ)
    (hdep : ∀ s x y, (∀ j ∈ s, x j = y j) → H s x = H s y) (b : W) :
    ∀ s x y, (∀ j ∈ s, x j = y j) → slice i H b s x = slice i H b s y := by
  intro s x y heq
  apply hdep
  intro j hj
  by_cases h : j = i
  · subst j
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact heq j ((mem_insert.mp hj).resolve_left h)

/-- The active set shrinks on each slice. Keeping the ambient product fixed allows us
to resample one letter at a time without transport between different index types. -/
private theorem bound (C : ℝ) (hC : 4 ≤ C) (hW : 3 * (Fintype.card W : ℝ) ≤ C^2)
    (J : Finset ι) (H : Finset ι → (ι → W) → ℝ)
    (hdep : ∀ s x y, (∀ j ∈ s, x j = y j) → H s x = H s y)
    (hcen : ∀ s j, j ∈ s → j ∈ J → ∀ x : ι → W, (𝔼 b : W, H s (Function.update x j b)) = 0) :
    (𝔼 x, total J H x ^ 4) ≤ (cost C J H)^2 := by
  induction J using Finset.induction_on generalizing H with
  | empty =>
    let x₀ : ι → W := fun _ => Classical.choice ‹Nonempty W›
    have he (x : ι → W) : H ∅ x = H ∅ x₀ :=
      hdep ∅ x x₀ (fun _ hj => False.elim (notMem_empty _ hj))
    simp only [total, cost, powerset_empty, sum_singleton, normSq, he, Fintype.expect_const,
      card_empty, pow_zero, one_mul]
    exact le_of_eq (by ring)
  | @insert i J hi ih =>
    have hC₀ : 0 ≤ C := by linarith only [hC]
    calc
      _ = 𝔼 x, 𝔼 b, (total J H x + total J (slice i H b) x)^4 := by
        rw [← avg_update i (fun x => total (insert i J) H x ^ 4)]
        simp only [total_insert J i hi H hdep]
      _ ≤ (cost C J H + C * (𝔼 b, cost C J (slice i H b)))^2 := by
        refine step C (cost C J H) (fun b => cost C J (slice i H b))
          (total J H) (fun b => total J (slice i H b)) hC hW (cost_nonneg C hC₀ J H)
          (fun b => cost_nonneg C hC₀ J (slice i H b)) ?_ ?_ ?_
        · exact ih H hdep (fun s j hj hjJ => hcen s j hj (mem_insert_of_mem hjJ))
        · intro b
          refine ih (slice i H b) (slice_dep i H hdep b) ?_
          intro s j hj hjJ x
          have hji : j ≠ i := ne_of_mem_of_not_mem hjJ hi
          unfold slice
          simp_rw [Function.update_comm hji]
          exact hcen (insert i s) j (mem_insert_of_mem hj) (mem_insert_of_mem hjJ)
            (Function.update x i b)
        · intro x
          unfold total slice
          rw [expect_sum_comm]
          exact sum_eq_zero fun s _ => hcen (insert i s) i (mem_insert_self _ _)
            (mem_insert_self _ _) x
      _ = _ := by rw [cost_insert C J i hi H]

end FourthMoment

/-- Fourth moment estimate for the sum of components centered on every one
of their own coordinates. -/
theorem fourth {ι W : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    (C : ℝ) (hC : 4 ≤ C) (hW : 3 * (Fintype.card W : ℝ) ≤ C^2)
    (H : Finset ι → (ι → W) → ℝ)
    (hdep : ∀ s x y, (∀ i ∈ s, x i = y i) → H s x = H s y)
    (hcen : ∀ s i, i ∈ s → ∀ x : ι → W, (𝔼 b : W, H s (Function.update x i b)) = 0) :
    (𝔼 x, (∑ s : Finset ι, H s x)^4) ≤ (∑ s : Finset ι, C ^ s.card * normSq (H s))^2 := by
  simpa only [FourthMoment.total, FourthMoment.cost, powerset_univ] using
    FourthMoment.bound C hC hW univ H hdep (fun s i hi _ => hcen s i hi)

end
end PriceMatch

end

/-! ## Atom -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

theorem proj_fixed (s : Finset ι) (f : (ι → W) → ℝ)
    {x y : ι → W} (h : ∀ i ∈ s, x i = y i) : proj s f x = proj s f y := by
  unfold proj
  refine expect_congr rfl fun z _ => congrArg f ?_
  funext i
  by_cases hi : i ∈ s
  · simp [hi, h i hi]
  · simp [hi]

theorem proj_erase_univ (i : ι) (f : (ι → W) → ℝ) (x : ι → W) :
    proj (univ.erase i) f x = 𝔼 b : W, f (Function.update x i b) := by
  rw [proj, ← avg_update i]
  trans 𝔼 _ : ι → W, 𝔼 b : W, f (Function.update x i b)
  · refine expect_congr rfl fun y _ => expect_congr rfl fun b _ => congrArg f ?_
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  · exact Fintype.expect_const _

theorem proj_drop (s : Finset ι) (i : ι) (f : (ι → W) → ℝ) (x : ι → W) :
    (𝔼 b : W, proj s f (Function.update x i b)) = proj (s.erase i) f x := by
  rw [← proj_erase_univ, proj_proj]
  congr 2
  ext j
  simp [and_comm]

theorem proj_atom (J : Finset ι) (x : ι → W) (f : (ι → W) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    proj J f x ≤ (Fintype.card W : ℝ)^J.card * (𝔼 z, f z) := by
  induction J using Finset.induction_on with
  | empty => simp only [proj_empty, card_empty, pow_zero, one_mul, le_refl]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    have h := proj_drop (insert i s) i f x
    rw [erase_insert hi] at h
    rw [← h, expect_eq_sum_div_card, card_univ, mul_div_cancel₀ _ (by positivity : (Fintype.card W : ℝ) ≠ 0)]
    simpa using single_le_sum (f := fun b => proj (insert i s) f (Function.update x i b))
      (fun b _ => expect_nonneg (fun _ _ => hf _)) (mem_univ (x i))


end
end PriceMatch

end

/-! ## Energy -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι W : Type} [Fintype W] [Fintype ι] [DecidableEq ι] [Nonempty W]

theorem cmp_center (s : Finset ι) (f : (ι → W) → ℝ) (i : ι) (hi : i ∈ s) (x : ι → W) :
    (𝔼 b : W, cmp s f (Function.update x i b)) = 0 := by
  have hs : ¬ s ⊆ univ.erase i := fun hs => notMem_erase i univ (hs hi)
  rw [← proj_erase_univ, proj_cmp, if_neg hs, Pi.zero_apply]

theorem cmp_fixed (s : Finset ι) (f : (ι → W) → ℝ) (x y : ι → W)
    (h : ∀ i ∈ s, x i = y i) : cmp s f x = cmp s f y := by
  have hp := proj_fixed s (cmp s f) h
  rwa [proj_cmp, if_pos (Subset.refl s)] at hp

/-- A projection fixing one component and annihilating the other separates
any two different supports. Self-adjointness then gives orthogonality. -/
theorem cmp_orth (s t : Finset ι) (hn : s ≠ t) (f g : (ι → W) → ℝ) :
    pairAvg (cmp s f) (cmp t g) = 0 := by
  by_cases h : s ⊆ t
  · have hts : ¬ t ⊆ s := fun hts => hn (Subset.antisymm h hts)
    have hp := proj_pair s (cmp s f) (cmp t g)
    rw [proj_cmp, proj_cmp, if_pos (Subset.refl s), if_neg hts] at hp
    simpa only [pairAvg, Pi.zero_apply, mul_zero, expect_const_zero] using hp
  · have hp := proj_pair t (cmp s f) (cmp t g)
    rw [proj_cmp, proj_cmp, if_pos (Subset.refl t), if_neg h] at hp
    simpa only [pairAvg, Pi.zero_apply, zero_mul, expect_const_zero] using hp.symm

omit [Nonempty W] in
private theorem pm_scaled_pair (a b : ℝ) (f g : (ι → W) → ℝ) :
    (𝔼 x, a * f x * (b * g x)) = a * b * pairAvg f g := by
  rw [pairAvg, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  ring

theorem pair_weighted (c d : Finset ι → ℝ) (f g : (ι → W) → ℝ) :
    pairAvg (fun x => ∑ s, c s * cmp s f x) (fun x => ∑ s, d s * cmp s g x) =
      ∑ s, c s * d s * pairAvg (cmp s f) (cmp s g) := by
  rw [pairAvg]
  simp_rw [sum_mul, mul_sum, expect_sum_comm, pm_scaled_pair]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem s (mem_univ s)]
  intro t _ hts
  rw [cmp_orth s t hts.symm, mul_zero]

theorem norm_weighted (c : Finset ι → ℝ) (f : (ι → W) → ℝ) :
    normSq (fun x => ∑ s, c s * cmp s f x) = ∑ s, c s ^ 2 * normSq (cmp s f) := by
  simpa only [pairAvg, normSq, pow_two] using pair_weighted c c f f

theorem sum_cmp_norm (f : (ι → W) → ℝ) :
    ∑ s, normSq (cmp s f) = normSq f := by
  simpa only [one_pow, one_mul, sum_cmp] using (norm_weighted (fun _ => 1) f).symm

theorem sum_cmp_pair (f g : (ι → W) → ℝ) :
    ∑ s, pairAvg (cmp s f) (cmp s g) = pairAvg f g := by
  simpa only [one_mul, sum_cmp] using (pair_weighted (fun _ => 1) (fun _ => 1) f g).symm

end
end PriceMatch

end

/-! ## Cubic -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι W : Type} [Fintype W] [Fintype ι] [DecidableEq ι]

/-- Energy in components through degree d which depend on the indicated coordinate. -/
def influence (d : ℕ) (f : (ι → W) → ℝ) (i : ι) :=
  ∑ s : Finset ι, if i ∈ s ∧ s.card ≤ d then normSq (cmp s f) else 0

namespace CubicStep

private theorem nonneg {X : Type} [Fintype X] (g : X → ℝ) : 0 ≤ normSq g :=
  expect_nonneg fun _ _ => sq_nonneg _

private theorem scaled {X : Type} [Fintype X] (a : ℝ) (g : X → ℝ) :
    normSq (fun x => a * g x) = a ^ 2 * normSq g := by
  simp only [normSq, mul_pow, mul_expect]

/-- The increment is bounded by one, so its tail costs a second moment. -/
private theorem split_abs (x a b : ℝ) (hx : x = a + b) (h1 : |x| ≤ 1) :
    |x|^3 ≤ 8 * |a|^3 + 4 * b^2 := by
  by_cases h : |x| ≤ 2 * |a|
  · calc
      _ ≤ (2 * |a|)^3 := pow_le_pow_left₀ (abs_nonneg _) h 3
      _ = 8 * |a|^3 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hb : |x| ≤ 2 * |b| := by
      have ht : |x| ≤ |a| + |b| := hx ▸ abs_add_le a b
      linarith only [h, ht]
    calc
      _ ≤ |x|^2 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (sq_nonneg _) h1
      _ ≤ (2 * |b|)^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = 4 * b^2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Interpolation between a small second moment and a controlled fourth moment. -/
private theorem third {X : Type} [Fintype X] (g : X → ℝ) (η D : ℝ)
    (he : 0 ≤ η) (hD : 0 ≤ D) (hg : normSq g ≤ η^2)
    (hf : (𝔼 x, g x ^ 4) ≤ (D * normSq g)^2) :
    (𝔼 x, |g x|^3) ≤ η * D * normSq g := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg he hD) (nonneg g))
  calc
    _ = (𝔼 x, |g x| * g x ^ 2)^2 := by
      simp only [show ∀ z : ℝ, |z|^3 = |z| * z^2 from fun z => by rw [pow_succ', sq_abs]]
    _ ≤ (𝔼 x, |g x| ^ 2) * (𝔼 x, (g x ^ 2)^2) :=
      expect_mul_sq_le_sq_mul_sq univ (fun x => |g x|) (fun x => g x ^ 2)
    _ = normSq g * (𝔼 x, g x ^ 4) := by simp only [normSq, sq_abs, ← pow_mul]
    _ ≤ η^2 * (D * normSq g)^2 :=
      mul_le_mul hg hf (expect_nonneg fun _ _ => by positivity) (sq_nonneg _)
    _ = _ := by ring

variable [Nonempty W]

private def weighted (c : Finset ι → ℝ) (f : (ι → W) → ℝ) (x : ι → W) :=
  ∑ s, c s * cmp s f x

private theorem fourth_low (C : ℝ) (d : ℕ) (hC : 4 ≤ C)
    (hW : 3 * (Fintype.card W : ℝ) ≤ C^2)
    (c : Finset ι → ℝ) (f : (ι → W) → ℝ)
    (hd : ∀ s, ¬ s.card ≤ d → c s = 0) :
    (𝔼 x, weighted c f x ^ 4) ≤ (C^d * normSq (weighted c f))^2 := by
  let H : Finset ι → (ι → W) → ℝ := fun s x => c s * cmp s f x
  have he (s : Finset ι) : normSq (H s) = c s ^ 2 * normSq (cmp s f) := scaled _ _
  have hC₀ : 0 ≤ C := by linarith only [hC]
  calc
    _ ≤ (∑ s, C^s.card * normSq (H s))^2 := by
      refine fourth C hC hW H ?_ ?_
      · intro s x y h
        exact congrArg (c s * ·) (cmp_fixed s f x y h)
      · intro s i hi x
        simp only [H, ← mul_expect, cmp_center s f i hi x, mul_zero]
    _ ≤ _ := by
      refine pow_le_pow_left₀
        (sum_nonneg fun s _ => mul_nonneg (pow_nonneg hC₀ _) (nonneg _)) ?_ 2
      unfold weighted
      rw [norm_weighted, mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [he]
      by_cases hs : s.card ≤ d
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith only [hC]) hs)
          (mul_nonneg (sq_nonneg _) (nonneg _))
      · simp [hd s hs]

private def coeff (J : Finset ι) (i : ι) (t : ℝ) (P : Finset ι → Prop) (s : Finset ι) : ℝ :=
  if (i ∈ s ∧ s ⊆ insert i J) ∧ P s then t ^ s.card else 0

omit [Fintype ι] in
private theorem fresh (J : Finset ι) (i : ι) (hi : i ∉ J) (s : Finset ι) :
    (i ∈ s ∧ s ⊆ insert i J) ↔ (s ⊆ insert i J ∧ ¬ s ⊆ J) := by
  refine ⟨fun h => ⟨h.2, fun hs => hi (hs h.1)⟩, ?_⟩
  rintro ⟨hs, h⟩
  refine ⟨by_contra fun his => h ?_, hs⟩
  intro j hj
  exact (mem_insert.mp (hs hj)).resolve_left (ne_of_mem_of_not_mem hj his)

private theorem norm_increase (J : Finset ι) (i : ι) (hi : i ∉ J)
    (f : (ι → W) → ℝ) :
    normSq (proj (insert i J) f) - normSq (proj J f) =
      ∑ s : Finset ι, if i ∈ s ∧ s ⊆ insert i J then normSq (cmp s f) else 0 := by
  rw [← sum_cmp_norm, ← sum_cmp_norm, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [cmp_proj, fresh J i hi]
  by_cases hs : s ⊆ J
  · have hs' := Subset.trans hs (subset_insert i J)
    simp [hs, hs']
  · by_cases hs' : s ⊆ insert i J <;> simp [hs, hs', normSq]

private theorem weighted_bound (J : Finset ι) (i : ι) (hi : i ∉ J) (t B : ℝ)
    (P : Finset ι → Prop) (hB : 0 ≤ B)
    (hc : ∀ s, P s → (t^s.card)^2 ≤ B) (f : (ι → W) → ℝ) :
    normSq (weighted (coeff J i t P) f) ≤
      B * (normSq (proj (insert i J) f) - normSq (proj J f)) := by
  unfold weighted
  rw [norm_weighted, norm_increase J i hi, mul_sum]
  refine sum_le_sum fun s _ => ?_
  unfold coeff
  by_cases hs : i ∈ s ∧ s ⊆ insert i J
  · rw [if_pos hs]
    by_cases h : P s
    · rw [if_pos ⟨hs, h⟩]
      exact mul_le_mul_of_nonneg_right (hc s h) (nonneg _)
    · simpa only [if_neg (show ¬ ((i ∈ s ∧ s ⊆ insert i J) ∧ P s) from fun k => h k.2),
        zero_pow (by decide : 2 ≠ 0), zero_mul] using mul_nonneg hB (nonneg (cmp s f))
  · simp [hs]

private theorem inc_split (J : Finset ι) (i : ι) (hi : i ∉ J)
    (t : ℝ) (d : ℕ) (f : (ι → W) → ℝ) (x : ι → W) :
    proj (insert i J) (smooth t f) x - proj J (smooth t f) x =
      weighted (coeff J i t (fun s => s.card ≤ d)) f x +
      weighted (coeff J i t (fun s => d < s.card)) f x := by
  rw [proj_smooth, proj_smooth]
  unfold smooth weighted
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [cmp_proj, coeff, fresh J i hi]
  by_cases hs : s ⊆ J
  · have hs' := Subset.trans hs (subset_insert i J)
    simp [hs, hs']
  · by_cases hs' : s ⊆ insert i J
    · rcases le_or_gt s.card d with hd | hd
      · simp [hs, hs', hd, not_lt.mpr hd]
      · simp [hs, hs', hd, not_le.mpr hd]
    · simp [hs, hs']

private theorem low_influence (J : Finset ι) (i : ι) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (d : ℕ) (f : (ι → W) → ℝ) :
    normSq (weighted (coeff J i t (fun s => s.card ≤ d)) f) ≤ influence d f i := by
  unfold weighted influence
  rw [norm_weighted]
  refine sum_le_sum fun s _ => ?_
  unfold coeff
  split_ifs with h h' h'
  · exact mul_le_of_le_one_left (nonneg _) (pow_le_one₀ (pow_nonneg ht _) (pow_le_one₀ ht ht1))
  · exact False.elim (h' ⟨h.1.1, h.2⟩)
  · simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using nonneg (cmp s f)
  · simp

private theorem low_third (C t η : ℝ) (d : ℕ) (hC : 4 ≤ C)
    (hW : 3 * (Fintype.card W : ℝ) ≤ C^2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ η) (J : Finset ι) (i : ι) (hi : i ∉ J)
    (f : (ι → W) → ℝ) (hin : influence d f i ≤ η^2) :
    (𝔼 x, |weighted (coeff J i t (fun s => s.card ≤ d)) f x|^3)
      ≤ η * C^d * (normSq (proj (insert i J) f) - normSq (proj J f)) := by
  let c := coeff J i t (fun s => s.card ≤ d)
  have hc : ∀ s : Finset ι, ¬ s.card ≤ d → c s = 0 := by
    intro s h
    simp [c, coeff, h]
  have hD : 0 ≤ C^d := pow_nonneg (by linarith only [hC]) _
  have h2 := (low_influence J i t ht ht1 d f).trans hin
  have h4 := fourth_low C d hC hW c f hc
  refine (third (weighted c f) η (C^d) he hD h2 h4).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg he hD)
  simpa only [one_mul] using weighted_bound J i hi t 1 (fun s => s.card ≤ d)
    zero_le_one (fun _ _ => pow_le_one₀ (pow_nonneg ht _) (pow_le_one₀ ht ht1)) f

private theorem high_second (t : ℝ) (d : ℕ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (J : Finset ι) (i : ι) (hi : i ∉ J) (f : (ι → W) → ℝ) :
    normSq (weighted (coeff J i t (fun s => d < s.card)) f) ≤
      t^(2*d) * (normSq (proj (insert i J) f) - normSq (proj J f)) := by
  refine weighted_bound J i hi t _ _ (pow_nonneg ht _) ?_ f
  intro s hs
  rw [← pow_mul]
  exact pow_le_pow_of_le_one ht ht1 (by omega)

end CubicStep

open CubicStep in
/-- Each increment away from the large coordinates pays only a small multiple of
its unsmoothed increase in projected energy. These increases telescope. -/
theorem cubic [Nonempty W] (C t η : ℝ) (d : ℕ) (hC : 4 ≤ C)
    (hW : 3 * (Fintype.card W : ℝ) ≤ C^2) (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ η)
    (J : Finset ι) (i : ι) (hi : i ∉ J) (f : (ι → W) → ℝ)
    (hf : box f) (hin : influence d f i ≤ η^2) :
    (𝔼 x, |proj (insert i J) (smooth t f) x - proj J (smooth t f) x|^3) ≤
      (8*η*C^d + 4*t^(2*d)) * (normSq (proj (insert i J) f) - normSq (proj J f)) := by
  let L := weighted (coeff J i t (fun s => s.card ≤ d)) f
  let H := weighted (coeff J i t (fun s => d < s.card)) f
  let D := normSq (proj (insert i J) f) - normSq (proj J f)
  have hb := smooth_box t ht ht1 hf
  calc
    _ ≤ 𝔼 x, (8 * |L x|^3 + 4 * H x ^ 2) := by
      refine expect_le_expect fun x _ => split_abs _ _ _ (inc_split J i hi t d f x) ?_
      obtain ⟨hl, hu⟩ := proj_box (insert i J) hb x
      obtain ⟨hl', hu'⟩ := proj_box J hb x
      exact abs_le.mpr ⟨by linarith only [hl, hu'], by linarith only [hu, hl']⟩
    _ = 8 * (𝔼 x, |L x|^3) + 4 * normSq H := by
      rw [expect_add_distrib, ← mul_expect, ← mul_expect, normSq]
    _ ≤ 8 * (η * C^d * D) + 4 * (t^(2*d) * D) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (low_third C t η d hC hW ht ht1 he J i hi f hin) (by norm_num))
        (mul_le_mul_of_nonneg_left (high_second t d ht ht1 J i hi f) (by norm_num))
    _ = _ := by unfold D; ring

end
end PriceMatch

end

/-! ## Rise -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

namespace RiseStep

private theorem jensen {X : Type} [Fintype X] (q : X → ℝ)
    (hq : ∀ x, 0 ≤ q x) (m : ℕ) (hm : 2 ≤ m) :
    (𝔼 x, q x)^m ≤ (𝔼 x, q x^m) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=n+1 := ⟨m-1, by omega⟩
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_pow,
    pow_succ ((univ : Finset X).card : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right
    (pow_sum_div_card_le_sum_pow (f:=q) (fun x _ => hq x) n) (by positivity)

omit [Nonempty W] [Fintype W] [Fintype ι] in
private theorem letter {a : W → A} {f : (ι → W) → ℝ} (ha : respects a f)
    (x : ι → W) (i : ι) : dep a (fun z => f (Function.update x i z)) := by
  intro z w h
  apply ha
  intro j
  by_cases hj : j = i
  · subst j
    simpa using h
  · simp [hj]

private theorem ignored {J : Finset ι} {i : ι} (hi : i ∉ J)
    (f : (ι → W) → ℝ) (x : ι → W) (z : W) :
    proj J f (Function.update x i z) = proj J f x := by
  apply proj_fixed
  intro j hj
  exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _

/-- Average the single-letter drift over the other coordinates. -/
private theorem step {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hc : corr a b r)
    (m : ℕ) (hm : 2 ≤ m) (hmr : (m:ℝ)*r ≤ m-1)
    (J : Finset ι) (i : ι) (hi : i ∉ J)
    (f g : (ι → W) → ℝ) (hf : box f) (hg : box g) (ha : respects a f) (hb : respects b g) :
    (𝔼 x, (proj J f x * proj J g x)^m) ≤
      (𝔼 x, (proj (insert i J) f x * proj (insert i J) g x)^m) +
        (4:ℝ)^m*((𝔼 x, |proj (insert i J) f x - proj J f x|^3) +
          (𝔼 x, |proj (insert i J) g x - proj J g x|^3)) := by
  let M := fun x => (proj (insert i J) f x * proj (insert i J) g x)^m
  let D := fun (q : (ι → W) → ℝ) x => |proj (insert i J) q x - proj J q x|^3
  have h (x : ι → W) : (proj J f x * proj J g x)^m ≤
      (𝔼 z : W, M (Function.update x i z)) +
        (4:ℝ)^m*((𝔼 z : W, D f (Function.update x i z)) +
          (𝔼 z : W, D g (Function.update x i z))) := by
    have h' := drift hr hc m hm hmr
      (fun z => proj (insert i J) f (Function.update x i z))
      (fun z => proj (insert i J) g (Function.update x i z))
      (fun _ => proj_box _ hf _) (fun _ => proj_box _ hg _)
      (letter (proj_respects _ ha) x i) (letter (proj_respects _ hb) x i)
    simp only [proj_drop, erase_insert hi] at h'
    simpa only [M, D, ignored hi] using h'
  have hmean := expect_le_expect (s:=univ) (fun x _ => h x)
  rw [expect_add_distrib, ← mul_expect, expect_add_distrib, avg_update i M,
    avg_update i (D f), avg_update i (D g)] at hmean
  exact hmean

private theorem monotone (P : Finset ι → ℝ) (J : Finset ι)
    (hstep : ∀ K, J ⊆ K → ∀ i, i ∉ K → P K ≤ P (insert i K)) :
    P J ≤ P univ := by
  suffices h : ∀ L : Finset ι, P J ≤ P (L ∪ J) by
    simpa only [Finset.union_eq_left.mpr (subset_univ J)] using h univ
  intro L
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L _ ih =>
    rw [insert_union]
    by_cases hi : i ∈ L ∪ J
    · rwa [insert_eq_of_mem hi]
    · exact ih.trans (hstep _ subset_union_right i hi)

/-- Charge each power drift error to the increase of projection energy.
The two energies at the end of the chain are bounded by one each. -/
private theorem bound {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hc : corr a b r)
    (m : ℕ) (hm : 2 ≤ m) (hmr : (m:ℝ)*r ≤ m-1)
    (R : ℝ) (hR : 0 ≤ R) (J : Finset ι) (f g F G : (ι → W) → ℝ)
    (hf : box f) (hg : box g) (hF : box F) (hG : box G)
    (ha : respects a F) (hb : respects b G)
    (hcf : ∀ K : Finset ι, J ⊆ K → ∀ i, i ∉ K →
      (𝔼 x, |proj (insert i K) F x - proj K F x|^3) ≤
        R * (normSq (proj (insert i K) f) - normSq (proj K f)))
    (hcg : ∀ K : Finset ι, J ⊆ K → ∀ i, i ∉ K →
      (𝔼 x, |proj (insert i K) G x - proj K G x|^3) ≤
        R * (normSq (proj (insert i K) g) - normSq (proj K g))) :
    (pairAvg (proj J F) (proj J G))^m ≤ pairAvg F G + 2*(4:ℝ)^m*R := by
  let P := fun K : Finset ι => (𝔼 x, (proj K F x * proj K G x)^m) +
    (4:ℝ)^m * R * (normSq (proj K f) + normSq (proj K g))
  have start : (pairAvg (proj J F) (proj J G))^m ≤ P J := by
    refine le_trans (jensen (fun x => proj J F x * proj J G x)
      (fun x => mul_nonneg (proj_box J hF x).1 (proj_box J hG x).1) m hm) ?_
    have hnorm (q : (ι → W) → ℝ) : 0 ≤ normSq q :=
      expect_nonneg fun _ _ => sq_nonneg _
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (add_nonneg (hnorm _) (hnorm _)))
  have chain : P J ≤ P univ := by
    apply monotone
    intro K hK i hi
    have h := step hr hc m hm hmr K i hi F G hF hG ha hb
    have h' := h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add (hcf K hK i hi) (hcg K hK i hi)) (by positivity)))
    unfold P
    linarith only [h']
  have finish : P univ ≤ pairAvg F G + 2*(4:ℝ)^m*R := by
    unfold P
    rw [proj_univ, proj_univ, proj_univ, proj_univ]
    refine add_le_add (expect_le_expect (fun x _ => ?_)) ?_
    · exact pow_le_of_le_one (mul_nonneg (hF x).1 (hG x).1)
        ((mul_le_of_le_one_left (hG x).1 (hF x).2).trans (hG x).2) (by omega)
    · have hnorm (q : (ι → W) → ℝ) (hq : box q) : normSq q ≤ 1 :=
        expect_le univ_nonempty (fun x _ => pow_le_one₀ (hq x).1 (hq x).2)
      calc
        _ ≤ (4:ℝ)^m * R * (1+1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hnorm f hf) (hnorm g hg)) (by positivity)
        _ = _ := by ring
  exact start.trans (chain.trans finish)

end RiseStep

/-- Reveal all coordinates outside J. A low influence bound pays for the
third moments of the increments via the telescoping projection energies. -/
theorem rise {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hc : corr a b r)
    (m : ℕ) (hm : 2 ≤ m) (hmr : (m:ℝ)*r ≤ m-1)
    (C t η : ℝ) (d : ℕ) (hC : 4 ≤ C) (hW : 3*(Fintype.card W:ℝ) ≤ C^2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ η) (J : Finset ι)
    (f g : (ι → W) → ℝ) (hf : box f) (hg : box g) (ha : respects a f) (hb : respects b g)
    (hin : ∀ i, i ∉ J → influence d f i ≤ η^2 ∧ influence d g i ≤ η^2) :
    (pairAvg (proj J (smooth t f)) (proj J (smooth t g)))^m ≤
      pairAvg (smooth t f) (smooth t g) + 2*(4:ℝ)^m*(8*η*C^d+4*t^(2*d)) := by
  have hC0 : 0 ≤ C := by linarith only [hC]
  exact RiseStep.bound hr hc m hm hmr _ (by positivity) J f g _ _ hf hg
    (smooth_box t ht ht1 hf) (smooth_box t ht ht1 hg)
    (smooth_respects t ha) (smooth_respects t hb)
    (fun K hK i hi => cubic C t η d hC hW ht ht1 he K i hi f hf
      (hin i (notMem_mono hK hi)).1)
    (fun K hK i hi => cubic C t η d hC hW ht ht1 he K i hi g hg
      (hin i (notMem_mono hK hi)).2)

end
end PriceMatch

end

/-! ## Tensor -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

section TensorProof
variable {ι W A B : Type} [Fintype W]

/-- Average over the letters indistinguishable by the observation at the right. -/
private def fiberAvgT (b : W → B) (f : W → ℝ) (w : W) : ℝ :=
  𝔼 y ∈ univ with b y = b w, f y

private theorem fiberAvgT_dep (b : W → B) (f : W → ℝ) : dep b (fiberAvgT b f) := by
  intro x y he
  unfold fiberAvgT
  rw [he]

private theorem fiberAvgT_mean (b : W → B) (f : W → ℝ) :
    (𝔼 x, fiberAvgT b f x) = 𝔼 x, f x := by
  have hm : ∀ w ∈ (univ : Finset W), b w ∈ univ.image b :=
    fun w hw => mem_image.mpr ⟨w, hw, rfl⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine congrArg (fun z : ℝ => z / (Fintype.card W : ℝ)) ?_
  rw [← sum_fiberwise_of_maps_to hm (fiberAvgT b f), ← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun v _ => ?_
  calc
    _ = ∑ _w ∈ univ.filter (fun w : W => b w = v), (𝔼 y ∈ univ with b y = v, f y) := by
      refine sum_congr rfl fun w hw => ?_
      unfold fiberAvgT
      rw [(mem_filter.mp hw).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_mul_expect]

private theorem fiberAvgT_pair (b : W → B) (f g : W → ℝ) (hg : dep b g) :
    (𝔼 x, fiberAvgT b f x * g x) = 𝔼 x, f x * g x := by
  refine Eq.trans ?_ (fiberAvgT_mean b (fun x => f x * g x))
  refine expect_congr rfl fun x _ => ?_
  unfold fiberAvgT
  rw [expect_mul]
  refine expect_congr rfl fun y hy => ?_
  exact congrArg (fun z => f y * z) (hg x y (mem_filter.mp hy).2.symm)

private theorem fiberAvgT_contract {a : W → A} {b : W → B} {r : ℝ}
    (hc : corr a b r) (f : W → ℝ) (hf : dep a f) (hcen : (𝔼 w, f w) = 0) :
    (𝔼 w, fiberAvgT b f w ^ 2) ≤ r^2 * (𝔼 w, f w ^ 2) := by
  have hd := fiberAvgT_dep b f
  have h := hc f (fiberAvgT b f) hf hd hcen ((fiberAvgT_mean b f).trans hcen)
  have he : (𝔼 w, f w * fiberAvgT b f w) = 𝔼 w, fiberAvgT b f w ^ 2 := by
    simpa only [sq] using (fiberAvgT_pair b f (fiberAvgT b f) hd).symm
  rw [he] at h
  have hn : 0 ≤ (𝔼 w, fiberAvgT b f w ^ 2) := expect_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h) hp

variable [Fintype ι] [DecidableEq ι]

/-- An independent letter can replace the one at a specified coordinate. -/
private theorem tensor_resample [Nonempty W] (i : ι) (F : (ι → W) → ℝ) :
    (𝔼 x : ι → W, 𝔼 w, F (Function.update x i w)) = 𝔼 x, F x := by
  let sw : ((ι → W) × W) → ((ι → W) × W) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hs : Function.Involutive sw := by
    rintro ⟨x, w⟩
    simp [sw]
  calc
    _ = 𝔼 p : (ι → W) × W, F (sw p).1 :=
      (expect_product' univ univ (fun x w => F (Function.update x i w))).symm
    _ = 𝔼 p : (ι → W) × W, F p.1 :=
      Fintype.expect_bijective sw hs.bijective _ _ (fun _ => rfl)
    _ = 𝔼 x : ι → W, 𝔼 _w : W, F x :=
      expect_product' univ univ (fun x (_ : W) => F x)
    _ = _ := by simp only [Fintype.expect_const]

private def fiberProjT (b : W → B) (i : ι) (f : (ι → W) → ℝ) (x : ι → W) : ℝ :=
  fiberAvgT b (fun w => f (Function.update x i w)) (x i)

omit [Fintype ι] in
private theorem fiberProjT_slice (b : W → B) (i : ι) (f : (ι → W) → ℝ) (x : ι → W)
    (w : W) : fiberProjT b i f (Function.update x i w) =
      fiberAvgT b (fun u => f (Function.update x i u)) w := by
  simp only [fiberProjT, Function.update_idem, Function.update_self]

omit [Fintype ι] [Fintype W] in
private theorem tensor_slice {a : W → A} {f : (ι → W) → ℝ} (hf : respects a f)
    (i : ι) (x : ι → W) : dep a (fun w => f (Function.update x i w)) := by
  intro u v huv
  apply hf
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using huv
  · simp only [Function.update_of_ne h]

/-- Requirements on the coordinates that have yet to be processed. -/
private def tensorGood (a : W → A) (s : Finset ι) (f : (ι → W) → ℝ) : Prop :=
  ∀ i ∈ s, ∀ x : ι → W, dep a (fun w => f (Function.update x i w)) ∧
    (𝔼 w, f (Function.update x i w)) = 0

omit [Fintype ι] in
private theorem tensorGood_step {a : W → A} (b : W → B) {s : Finset ι} {i : ι}
    (hi : i ∉ s) {f : (ι → W) → ℝ} (hf : tensorGood a (insert i s) f) :
    tensorGood a s (fiberProjT b i f) := by
  intro j hj x
  have hij : i ≠ j := fun he => hi (he.symm ▸ hj)
  have h := hf j (mem_insert_of_mem hj)
  constructor
  · intro u v huv
    simp only [fiberProjT, fiberAvgT, Function.update_of_ne hij]
    refine expect_congr rfl fun w _ => ?_
    rw [Function.update_comm hij.symm, Function.update_comm hij.symm]
    exact (h (Function.update x i w)).1 u v huv
  · simp only [fiberProjT, fiberAvgT, Function.update_of_ne hij]
    rw [expect_comm]
    refine expect_eq_zero fun w _ => ?_
    simp only [Function.update_comm hij.symm]
    exact (h (Function.update x i w)).2

variable [Nonempty W]

private theorem fiberProjT_pair {b : W → B} (i : ι) (f g : (ι → W) → ℝ)
    (hg : respects b g) : pairAvg (fiberProjT b i f) g = pairAvg f g := by
  unfold pairAvg
  rw [← tensor_resample i (fun x => fiberProjT b i f x * g x),
      ← tensor_resample i (fun x => f x * g x)]
  refine expect_congr rfl fun x _ => ?_
  simp only [fiberProjT_slice]
  exact fiberAvgT_pair b (fun w => f (Function.update x i w))
    (fun w => g (Function.update x i w)) (tensor_slice hg i x)

private theorem fiberProjT_contract {a : W → A} {b : W → B} {r : ℝ} (hc : corr a b r)
    {s : Finset ι} {i : ι} {f : (ι → W) → ℝ} (hf : tensorGood a (insert i s) f) :
    normSq (fiberProjT b i f) ≤ r^2 * normSq f := by
  unfold normSq
  rw [← tensor_resample i (fun x => fiberProjT b i f x ^ 2),
      ← tensor_resample i (fun x => f x ^ 2), mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp only [fiberProjT_slice]
  have h := hf i (mem_insert_self i s) x
  exact fiberAvgT_contract hc (fun w => f (Function.update x i w)) h.1 h.2

private theorem tensor_aux {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r)
    (hc : corr a b r) (s : Finset ι) (f g : (ι → W) → ℝ)
    (hg : respects b g) (hf : tensorGood a s f) :
    (pairAvg f g)^2 ≤ (r^s.card)^2 * normSq f * normSq g := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [card_empty, pow_zero, one_pow, one_mul]
    exact expect_mul_sq_le_sq_mul_sq univ f g
  | @insert i s hi ih =>
    have hn : 0 ≤ normSq g := expect_nonneg fun _ _ => sq_nonneg _
    have hstep := fiberProjT_contract hc hf
    rw [← fiberProjT_pair i f g hg, card_insert_of_notMem hi, pow_succ r s.card]
    calc
      _ ≤ (r^s.card)^2 * normSq (fiberProjT b i f) * normSq g :=
        ih _ (tensorGood_step b hi hf)
      _ ≤ (r^s.card)^2 * (r^2 * normSq f) * normSq g :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep (pow_nonneg (pow_nonneg hr _) _)) hn
      _ = _ := by rw [mul_pow, mul_assoc ((r^s.card)^2) (r^2) (normSq f)]

end TensorProof

/-- Each centered coordinate contributes a factor of the one-letter correlation. -/
theorem tensor {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hc : corr a b r)
    (s : Finset ι) (f g : (ι → W) → ℝ) (hf : respects a f) (hg : respects b g)
    (hcen : ∀ i ∈ s, ∀ x : ι → W, (𝔼 w, f (Function.update x i w)) = 0) :
    (pairAvg f g)^2 ≤ (r^s.card)^2 * normSq f * normSq g := by
  exact tensor_aux hr hc s f g hg fun i hi x => ⟨tensor_slice hf i x, hcen i hi x⟩

end
end PriceMatch

end

/-! ## Spectral -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

private theorem spectral_norm_nonneg {X : Type} [Fintype X] (f : X → ℝ) :
    0 ≤ normSq f :=
  expect_nonneg fun _ _ => sq_nonneg _

private theorem spectral_norm_mean {X : Type} [Fintype X] {f : X → ℝ} (hf : box f) :
    normSq f ≤ 𝔼 x, f x :=
  expect_le_expect fun x _ => sq_le (hf x).1 (hf x).2

private theorem spectral_twice {c u v r : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : c ^ 2 ≤ r ^ 2 * u * v) : 2 * |c| ≤ r * (u + v) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (add_nonneg hu hv))
  rw [mul_pow, sq_abs]
  nlinarith only [h, sq_nonneg (r * (u - v))]

section SpectralEstimates
variable {ι W A B : Type} [Fintype W]

private theorem spectral_clamp {a : W → A} {b : W → B} {r : ℝ} (hc : corr a b r) :
    corr a b (min r 1) := by
  rcases le_total r 1 with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    intro f g _ _ _ _
    rw [one_pow, one_mul]
    exact expect_mul_sq_le_sq_mul_sq univ f g

variable [Nonempty W] [Fintype ι] [DecidableEq ι]

private theorem spectral_component {a : W → A} {b : W → B} {r : ℝ}
    (hr : 0 ≤ r) (hc : corr a b r) {f g : (ι → W) → ℝ} (ha : respects a f)
    (hb : respects b g) (s : Finset ι) :
    2 * |pairAvg (cmp s f) (cmp s g)| ≤
      r ^ s.card * (normSq (cmp s f) + normSq (cmp s g)) := by
  exact spectral_twice (pow_nonneg hr _) (spectral_norm_nonneg _)
    (spectral_norm_nonneg _) (tensor hr hc s _ _ (cmp_respects s ha)
      (cmp_respects s hb) (cmp_center s f))

omit [Nonempty W] in
private theorem spectral_empty (f : (ι → W) → ℝ) (x : ι → W) :
    cmp ∅ f x = 𝔼 y, f y := by
  simp [cmp, proj_empty]

private theorem spectral_empty_norm (f : (ι → W) → ℝ) :
    normSq (cmp ∅ f) = (𝔼 x, f x)^2 := by
  simp only [normSq, spectral_empty, Fintype.expect_const]

private theorem spectral_empty_pair (f g : (ι → W) → ℝ) :
    pairAvg (cmp ∅ f) (cmp ∅ g) = (𝔼 x, f x) * (𝔼 x, g x) := by
  simp only [pairAvg, spectral_empty, Fintype.expect_const]

/-- Every nonconstant component has correlation at most the one-letter bound. -/
private theorem spectral_nonempty {a : W → A} {b : W → B} {r : ℝ}
    (hr : 0 ≤ r) (hc : corr a b r) {f g : (ι → W) → ℝ} (ha : respects a f)
    (hb : respects b g) (s : Finset ι) (hs : s ≠ ∅) :
    -r * (normSq (cmp s f) + normSq (cmp s g)) ≤ 2 * pairAvg (cmp s f) (cmp s g) := by
  have hr' : 0 ≤ min r 1 := le_min hr zero_le_one
  have hpow : (min r 1)^s.card ≤ r :=
    (pow_le_of_le_one hr' (min_le_right _ _) (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs))).trans (min_le_left _ _)
  have hc' := (spectral_component hr' (spectral_clamp hc) ha hb s).trans
    (mul_le_mul_of_nonneg_right hpow
      (add_nonneg (spectral_norm_nonneg _) (spectral_norm_nonneg _)))
  linarith only [hc', neg_le_abs (pairAvg (cmp s f) (cmp s g))]

/-- A lower bound on the joint expectation of two unit-interval observables. -/
theorem spectral_psi {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hc : corr a b r)
    (f g : (ι → W) → ℝ) (hf : box f) (hg : box g) (ha : respects a f)
    (hb : respects b g) :
    psi r (𝔼 x, f x) (𝔼 x, g x) ≤ pairAvg f g := by
  have hs := sum_le_sum (s := (univ : Finset (Finset ι)).erase ∅)
    (fun s h => spectral_nonempty hr hc ha hb s (mem_erase.mp h).1)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_erase_eq_sub (mem_univ _),
      sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
      sum_cmp_norm, sum_cmp_norm, sum_cmp_pair, spectral_empty_norm, spectral_empty_norm,
      spectral_empty_pair] at hs
  have hF := mul_le_mul_of_nonneg_left (spectral_norm_mean hf) hr
  have hG := mul_le_mul_of_nonneg_left (spectral_norm_mean hg) hr
  have hgap := mul_nonneg hr (sq_nonneg (1 - (𝔼 x, f x) - (𝔼 x, g x)))
  unfold psi
  linarith only [hs, hF, hG, hgap]

/-- The loss on a component after smoothing both sides, with its correlation weight. -/
private theorem spectral_factor {r t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    (1 - t^n * t^n) * r^n ≤ 2 * (1 - t) / (1 - r) := by
  have ht2 : t * t ≤ 1 := (mul_le_of_le_one_left ht ht1).trans ht1
  have hsum : (∑ j ∈ range n, (t*t)^j) * r^n ≤ ∑ j ∈ range n, r^j := by
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    exact (mul_le_of_le_one_left (pow_nonneg hr n)
      (pow_le_one₀ (mul_nonneg ht ht) ht2)).trans
        (pow_le_pow_of_le_one hr hr1.le (mem_range.mp hj).le)
  refine (le_div_iff₀ (sub_pos.mpr hr1)).mpr ?_
  calc
    _ = (1 - t*t) * (((∑ j ∈ range n, (t*t)^j) * r^n) * (1-r)) := by
      rw [← mul_pow t t, ← geom_sum_mul_neg (t*t) n]
      ring
    _ ≤ (1 - t*t) * ((∑ j ∈ range n, r^j) * (1-r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hr1.le))
        (sub_nonneg.mpr ht2)
    _ = (1 - t*t) * (1 - r^n) := by rw [geom_sum_mul_neg]
    _ ≤ 1 - t*t := mul_le_of_le_one_right (sub_nonneg.mpr ht2)
      (sub_le_self _ (pow_nonneg hr _))
    _ ≤ 2 * (1 - t) := by nlinarith only [sq_nonneg (1 - t)]

private theorem spectral_weighted {a : W → A} {b : W → B} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hc : corr a b r)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {f g : (ι → W) → ℝ}
    (ha : respects a f) (hb : respects b g) (s : Finset ι) :
    2 * |(1 - t^s.card * t^s.card) * pairAvg (cmp s f) (cmp s g)| ≤
      2 * (1-t) / (1-r) * (normSq (cmp s f) + normSq (cmp s g)) := by
  have ht2 : t * t ≤ 1 := (mul_le_of_le_one_left ht ht1).trans ht1
  have hn : 0 ≤ 1 - t^s.card * t^s.card := by
    rw [← mul_pow]
    exact sub_nonneg.mpr (pow_le_one₀ (mul_nonneg ht ht) ht2)
  rw [abs_mul, abs_of_nonneg hn, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (spectral_component hr hc ha hb s) hn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (spectral_factor hr hr1 ht ht1 s.card)
    (add_nonneg (spectral_norm_nonneg _) (spectral_norm_nonneg _))

/-- The change in product expectation is bounded independently of the dimension. -/
theorem smooth_err {a : W → A} {b : W → B} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hc : corr a b r)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (f g : (ι → W) → ℝ) (hf : box f) (hg : box g) (ha : respects a f)
    (hb : respects b g) :
    |pairAvg f g - pairAvg (smooth t f) (smooth t g)| ≤ 2 * (1-t) / (1-r) := by
  have hF : normSq f ≤ 1 := (spectral_norm_mean hf).trans
    (expect_le univ_nonempty fun x _ => (hf x).2)
  have hG : normSq g ≤ 1 := (spectral_norm_mean hg).trans
    (expect_le univ_nonempty fun x _ => (hg x).2)
  have hK : 0 ≤ 2 * (1-t) / (1-r) :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hr1.le)
  let d := fun s : Finset ι => (1 - t^s.card * t^s.card) * pairAvg (cmp s f) (cmp s g)
  have hd : pairAvg f g - pairAvg (smooth t f) (smooth t g) = ∑ s, d s := by
    unfold smooth
    rw [pair_weighted (fun s => t^s.card) (fun s => t^s.card) f g,
      ← sum_cmp_pair f g, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [d]
    rw [sub_mul, one_mul]
  rw [hd]
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
  calc
    _ ≤ 2 * ∑ s, |d s| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs d univ) zero_le_two
    _ ≤ ∑ s, 2 * (1-t) / (1-r) * (normSq (cmp s f) + normSq (cmp s g)) := by
      rw [mul_sum]
      exact sum_le_sum fun s _ => spectral_weighted hr hr1 hc ht ht1 ha hb s
    _ = 2 * (1-t) / (1-r) * (normSq f + normSq g) := by
      rw [← mul_sum, sum_add_distrib, sum_cmp_norm, sum_cmp_norm]
    _ ≤ 2 * (1-t) / (1-r) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hF, hG]) hK
    _ = _ := mul_comm _ _

end SpectralEstimates
end
end PriceMatch

end

/-! ## Positive -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

namespace PositiveStep

variable {ι W : Type} [Fintype W] [Fintype ι] [DecidableEq ι]

private theorem influence_nonneg (d : ℕ) (f : (ι → W) → ℝ) (i : ι) :
    0 ≤ influence d f i := by
  apply sum_nonneg
  intro s _
  split_ifs
  · exact expect_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

variable [Nonempty W]

/-- Every component below the cutoff can be counted at most d times. -/
private theorem influence_budget (d : ℕ) (f : (ι → W) → ℝ) (hf : box f)
    (J : Finset ι) : (∑ i ∈ J, influence d f i) ≤ (d:ℝ) := by
  unfold influence
  rw [sum_comm]
  calc
    _ ≤ ∑ s : Finset ι, (d:ℝ)*normSq (cmp s f) := by
      apply sum_le_sum
      intro s _
      let U := J.filter (fun i => i ∈ s ∧ s.card ≤ d)
      have hU : U.card ≤ d := by
        by_cases hs : s.card ≤ d
        · have sub : U ⊆ s := fun i hi => (mem_filter.mp hi).2.1
          exact (card_le_card sub).trans hs
        · simp [U, hs]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU)
        (expect_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, sum_cmp_norm]
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      exact expect_le univ_nonempty (fun x _ => pow_le_one₀ (hf x).1 (hf x).2)

/-- Mark the coordinates whose low-degree influence is large on either side. -/
private theorem heavy (d K : ℕ) (η : ℝ) (he : 0 < η) (hK : 2*(d:ℝ)/η^2 ≤ K)
    (f g : (ι → W) → ℝ) (hf : box f) (hg : box g) :
    ∃ J : Finset ι, J.card ≤ K ∧
      ∀ i, i ∉ J → influence d f i ≤ η^2 ∧ influence d g i ≤ η^2 := by
  let J := univ.filter (fun i => η^2 < influence d f i ∨ η^2 < influence d g i)
  refine ⟨J, ?_, ?_⟩
  · have hb : (J.card:ℝ)*η^2 ≤ 2*(d:ℝ) := by
      calc
        _ = ∑ _i ∈ J, η^2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ J, (influence d f i + influence d g i) := by
          apply sum_le_sum
          intro i hi
          rcases (mem_filter.mp hi).2 with h | h
          · exact h.le.trans (le_add_of_nonneg_right (influence_nonneg d g i))
          · exact h.le.trans (le_add_of_nonneg_left (influence_nonneg d f i))
        _ ≤ _ := by
          rw [sum_add_distrib, two_mul]
          exact add_le_add (influence_budget d f hf J) (influence_budget d g hg J)
    have hcard := ((le_div_iff₀ (show 0 < η^2 by positivity)).mpr hb).trans hK
    exact_mod_cast hcard
  · intro i hi
    constructor
    · exact le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩))
    · exact le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩))

private theorem cutoff (r δ : ℝ) (hr : r < 1) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ 2*(1-t)/(1-r) ≤ δ := by
  have hrp := sub_pos.mpr hr
  let u := min 1 (δ*(1-r)/2)
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have h1 : u ≤ 1 := min_le_left _ _
  have h2 : u ≤ δ*(1-r)/2 := min_le_right _ _
  refine ⟨1-u, sub_nonneg.mpr h1, sub_lt_self _ hu, ?_⟩
  exact (div_le_iff₀ hrp).mpr (by linarith only [h2])

private theorem parameters (m : ℕ) (C t Q : ℝ) (hC : 0 < C) (ht : 0 ≤ t)
    (ht1 : t < 1) (hQ : 0 < Q) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ 2*(4:ℝ)^m*(8*η*C^d+4*t^(2*d)) ≤ Q/4 := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0 < Q/(64*(4:ℝ)^m) by positivity) ht1
  let η := Q/(128*(4:ℝ)^m*C^d)
  have hlow : η*(128*(4:ℝ)^m*C^d) ≤ Q := (le_div_iff₀ (by positivity)).mp le_rfl
  have hhigh : t^(2*d)*(64*(4:ℝ)^m) ≤ Q :=
    (le_div_iff₀ (by positivity)).mp
      ((pow_le_pow_of_le_one ht ht1.le (by omega : d ≤ 2*d)).trans hd.le)
  exact ⟨d, η, by unfold η; positivity, by linarith only [hlow, hhigh]⟩

end PositiveStep

/-- Positivity of the paired conditional means on all small blocks
implies a dimension-independent positive lower bound on the joint mean. -/
theorem positive_block {W A B : Type} [Fintype W] [Nonempty W]
    {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hc : corr a b r) (κ : ℝ) (hk : 0 < κ) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f g : (ι → W) → ℝ),
        box f → box g → respects a f → respects b g →
          (∀ J : Finset ι, J.card ≤ K → κ ≤ pairAvg (proj J f) (proj J g)) →
          c ≤ pairAvg f g := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max (2:ℝ) (1/(1-r)))
  have hm2 : 2 ≤ m := by exact_mod_cast (max_le_iff.mp hm).1
  have hmr : (m:ℝ)*r ≤ m-1 := by
    have h := (div_le_iff₀ (sub_pos.mpr hr1)).mp (max_le_iff.mp hm).2
    linarith only [h]
  let Q := (κ/2)^m
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨t,ht,ht1,herr⟩ := PositiveStep.cutoff r (min (κ/2) (Q/4)) hr1
    (lt_min (by positivity) (by positivity))
  let C := 4+3*(Fintype.card W:ℝ)
  have hC : 4 ≤ C := le_add_of_nonneg_right (by positivity)
  have hW : 3*(Fintype.card W:ℝ) ≤ C^2 := by
    unfold C
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card W), sq_nonneg (Fintype.card W:ℝ)]
  obtain ⟨d,η,he,hsmall⟩ := PositiveStep.parameters m C t Q (by linarith only [hC]) ht ht1 hQ
  obtain ⟨K,hK⟩ := exists_nat_ge (2*(d:ℝ)/η^2)
  refine ⟨K, Q/2, by positivity, ?_⟩
  intro ι _ _ f g hf hg ha hb hblocks
  obtain ⟨J,hJ,hin⟩ := PositiveStep.heavy d K η he hK f g hf hg
  have hproj := smooth_err hr hr1 hc t ht ht1.le (proj J f) (proj J g)
    (proj_box J hf) (proj_box J hg) (proj_respects J ha) (proj_respects J hb)
  rw [← proj_smooth, ← proj_smooth] at hproj
  have hstart : κ/2 ≤ pairAvg (proj J (smooth t f)) (proj J (smooth t g)) := by
    have he' := (abs_le.mp (hproj.trans (le_min_iff.mp herr).1)).2
    linarith only [he', hblocks J hJ]
  have hpow : Q ≤ (pairAvg (proj J (smooth t f)) (proj J (smooth t g)))^m :=
    pow_le_pow_left₀ (by positivity) hstart m
  have hmain := hpow.trans
    (rise hr hc m hm2 hmr C t η d hC hW ht ht1.le he.le J f g hf hg ha hb hin)
  have hend := smooth_err hr hr1 hc t ht ht1.le f g hf hg ha hb
  have he' := (abs_le.mp (hend.trans (le_min_iff.mp herr).2)).1
  linarith only [hmain, he', hsmall]

end
end PriceMatch

end

/-! ## Regular -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι W : Type} [Fintype W] [Fintype ι] [DecidableEq ι]

def calm (J : Finset ι) (d : ℕ) (u : ℝ) (f : (ι → W) → ℝ) (x : ι → W) :=
  ∀ S : Finset ι, S.card ≤ d → ∀ y, proj (J ∪ S) f (J.piecewise x y) ≤ proj J f x + u

theorem calm_congr {J : Finset ι} {d : ℕ} {u : ℝ} {f : (ι → W) → ℝ} {x x' : ι → W}
    (eq : ∀ i ∈ J, x i = x' i) : calm J d u f x ↔ calm J d u f x' := by
  have same (y : ι → W) : J.piecewise x y = J.piecewise x' y := by
    funext i
    by_cases h : i ∈ J
    · simp [h,eq i h]
    · simp [h]
  have projEq : proj J f x = proj J f x' := by
    unfold proj
    exact expect_congr rfl fun y _ => congrArg f (same y)
  simp only [calm,projEq,same]


variable [Nonempty W]

private lemma reg_jensen {X : Type} [Fintype X] [Nonempty X] (q : X → ℝ) :
    (𝔼 x, q x)^2 ≤ 𝔼 x, q x^2 := by
  let m := 𝔼 x, q x
  have h : 0 ≤ 𝔼 x, (q x^2 - 2*m*q x + m^2) :=
    expect_nonneg fun x _ => by nlinarith [sq_nonneg (q x-m)]
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at h
  unfold m at h
  linarith

omit [Nonempty W] in
private lemma reg_local (J S : Finset ι) (q : (ι → W) → ℝ) (x y : ι → W) :
    proj S (fun z => q (J.piecewise x z)) y = proj (J ∪ S) q (J.piecewise x y) := by
  unfold proj
  refine expect_congr rfl fun z _ => congrArg q ?_
  funext i
  by_cases a : i ∈ J <;> by_cases b : i ∈ S <;> simp [a,b]

private lemma reg_proj_mean (J : Finset ι) (q : (ι → W) → ℝ) :
    (𝔼 x, proj J q x) = 𝔼 x, q x := by
  have t := congrFun (proj_proj ∅ J q) (Classical.arbitrary (ι → W))
  simpa only [proj_empty, empty_inter] using t

private lemma reg_energy (J K : Finset ι) (f : (ι → W) → ℝ) (sub : J ⊆ K) :
    normSq (proj K f) = normSq (proj J f) + (𝔼 x, (proj K f x - proj J f x)^2) := by
  have mix : pairAvg (proj K f) (proj J f) = normSq (proj J f) := by
    have h := proj_pair J (proj K f) (proj J f)
    rw [proj_proj,inter_eq_left.mpr sub,proj_proj,inter_self] at h
    simpa only [pairAvg,normSq,pow_two] using h.symm
  unfold pairAvg normSq at mix
  unfold normSq
  have ex : (𝔼 x, (proj K f x - proj J f x)^2) =
      (𝔼 x, (proj K f x ^ 2 - 2*(proj K f x * proj J f x) + proj J f x^2)) :=
    expect_congr rfl (fun x _ => by ring)
  rw [ex,expect_add_distrib,expect_sub_distrib,← mul_expect,mix]
  ring

private lemma reg_mono (J K : Finset ι) (f : (ι → W) → ℝ) (sub : J ⊆ K) :
    normSq (proj J f) ≤ normSq (proj K f) := by
  rw [reg_energy J K f sub]
  exact le_add_of_nonneg_right (expect_nonneg fun _ _ => sq_nonneg _)

private lemma reg_witness (J : Finset ι) (d : ℕ) (u : ℝ) (f : (ι → W) → ℝ) :
    ∃ K : Finset ι, J ⊆ K ∧ K.card ≤ J.card + Fintype.card W ^ J.card * d ∧
      ∀ x, ¬ calm J d u f x → ∃ S : Finset ι, S.card ≤ d ∧ S ⊆ K ∧
        ∃ y, proj J f x + u < proj (J ∪ S) f (J.piecewise x y) := by
  let extd (a : J → W) (i : ι) := if hi : i ∈ J then a ⟨i,hi⟩ else Classical.arbitrary W
  have pick (a : J → W) : ∃ S : Finset ι, S.card ≤ d ∧
      (¬ calm J d u f (extd a) → ∃ y, proj J f (extd a) + u <
          proj (J ∪ S) f (J.piecewise (extd a) y)) := by
    by_cases h : calm J d u f (extd a)
    · exact ⟨∅,by simp,fun no => (no h).elim⟩
    · unfold calm at h
      push Not at h
      obtain ⟨S,hS,y,hy⟩ := h
      exact ⟨S,hS,fun _ => ⟨y,hy⟩⟩
  choose s hs best using pick
  let V := univ.biUnion s
  refine ⟨J ∪ V,subset_union_left,?_,?_⟩
  · have size : V.card ≤ Fintype.card W ^ J.card * d := by
      calc
        V.card ≤ ∑ a, (s a).card := card_biUnion_le
        _ ≤ ∑ _a : J → W, d := sum_le_sum (fun a _ => hs a)
        _ = _ := by simp
    exact (card_union_le J V).trans (Nat.add_le_add_left size _)
  · intro x no
    let a : J → W := fun i => x i.1
    have eq (i : ι) (hi : i ∈ J) : x i = extd a i := by simp [extd,a,hi]
    obtain ⟨y,hy⟩ := best a (fun good => no ((calm_congr eq).mpr good))
    have same : J.piecewise x y = J.piecewise (extd a) y := by
      funext i
      by_cases hi : i ∈ J
      · simp [hi,eq i hi]
      · simp [hi]
    refine ⟨s a,hs a,?_,y,?_⟩
    · exact fun i hi => mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hi⟩)
    · rw [same,proj_fixed J f eq]
      exact hy


private lemma reg_local_gain (J K S : Finset ι) (d : ℕ) (u : ℝ) (hu : 0 < u)
    (f : (ι → W) → ℝ) (x y : ι → W) (jk : J ⊆ K) (sk : S ⊆ K) (ds : S.card ≤ d)
    (bad : proj J f x + u < proj (J ∪ S) f (J.piecewise x y)) :
    u^2 / (Fintype.card W : ℝ)^d ≤
      proj J (fun z => (proj K f z - proj J f z)^2) x := by
  let q := fun z => proj K f z - proj J f z
  let H := fun z => q (J.piecewise x z)
  have cond : proj S H y =
      proj (J ∪ S) f (J.piecewise x y) - proj J f x := by
    unfold H
    rw [reg_local]
    have eq : proj (J ∪ S) q (J.piecewise x y) =
        proj (J ∪ S) (proj K f) (J.piecewise x y) -
        proj (J ∪ S) (proj J f) (J.piecewise x y) := by
      simp only [q,proj,expect_sub_distrib]
    rw [eq, proj_proj, inter_eq_left.mpr (union_subset jk sk),proj_proj,
      inter_eq_right.mpr (show J ⊆ J ∪ S from subset_union_left)]
    exact congrArg (fun t => proj (J ∪ S) f (J.piecewise x y) - t)
      (proj_fixed J f (fun i hi => by simp [hi]))
  have grow : u ≤ proj S H y := by rw [cond]; linarith
  have sq : (proj S H y)^2 ≤ proj S (fun z => H z ^ 2) y :=
    reg_jensen (fun z => H (S.piecewise y z))
  have base : 1 ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos)
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card W : ℝ)^d)).mpr
  rw [mul_comm]
  exact ((pow_le_pow_left₀ hu.le grow 2).trans sq).trans
    ((proj_atom S y (fun z => H z ^ 2) (fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base ds)
        (expect_nonneg fun _ _ => sq_nonneg _)))

private def reg_bad (J : Finset ι) (d : ℕ) (u : ℝ) (f : (ι → W) → ℝ) : ℝ :=
  𝔼 x, if calm J d u f x then (0 : ℝ) else 1

private lemma reg_gain (J : Finset ι) (d : ℕ) (u e : ℝ) (hu : 0 < u)
    (f : (ι → W) → ℝ) (bad : e < reg_bad J d u f) :
    ∃ K : Finset ι, J ⊆ K ∧ K.card ≤ J.card + Fintype.card W ^ J.card * d ∧
      normSq (proj J f) + u^2 / (Fintype.card W : ℝ)^d * e ≤ normSq (proj K f) := by
  obtain ⟨K,jk,card,witness⟩ := reg_witness J d u f
  refine ⟨K,jk,card,?_⟩
  rw [reg_energy J K f jk]
  apply add_le_add_right
  let q := fun z => (proj K f z - proj J f z)^2
  calc
    _ ≤ u^2 / (Fintype.card W : ℝ)^d * reg_bad J d u f :=
      mul_le_mul_of_nonneg_left bad.le (by positivity)
    _ ≤ 𝔼 x, proj J q x := by
      unfold reg_bad
      rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      by_cases good : calm J d u f x
      · rw [if_pos good,mul_zero]
        exact expect_nonneg fun _ _ => sq_nonneg _
      · rw [if_neg good,mul_one]
        obtain ⟨S,ds,sk,y,hy⟩ := witness x good
        exact reg_local_gain J K S d u hu f x y jk sk ds hy
    _ = _ := reg_proj_mean J q


private lemma reg_nsq_bound (J : Finset ι) (f : (ι → W) → ℝ) (hf : box f) :
    normSq (proj J f) ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  obtain ⟨l,r⟩ := proj_box J hf x
  nlinarith

omit [Nonempty W] in
private lemma reg_nsq_nonneg (J : Finset ι) (f : (ι → W) → ℝ) :
    0 ≤ normSq (proj J f) :=
  expect_nonneg fun _ _ => sq_nonneg _

end

noncomputable section

private theorem reg_rounds (W : Type) [Fintype W] [Nonempty W] (d : ℕ) (u e : ℝ)
    (hu : 0 < u) (n : ℕ) :
    ∃ B : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f g : (ι → W) → ℝ),
      ∃ J : Finset ι, J.card ≤ B ∧
        ((reg_bad J d u f ≤ e ∧ reg_bad J d u g ≤ e) ∨
          n * (u^2 / (Fintype.card W : ℝ)^d * e) ≤ normSq (proj J f) + normSq (proj J g)) := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro ι _ _ f g
    refine ⟨∅,by simp,Or.inr ?_⟩
    rw [Nat.cast_zero,zero_mul]
    exact add_nonneg (reg_nsq_nonneg ∅ f) (reg_nsq_nonneg ∅ g)
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B + Fintype.card W ^ B * d,?_⟩
    intro ι _ _ f g
    obtain ⟨J,card,status⟩ := hB f g
    by_cases ok : reg_bad J d u f ≤ e ∧ reg_bad J d u g ≤ e
    · exact ⟨J,card.trans (Nat.le_add_right _ _),Or.inl ok⟩
    have old := status.resolve_left ok
    have size : J.card + Fintype.card W ^ J.card * d ≤ B + Fintype.card W ^ B * d :=
      Nat.add_le_add card (Nat.mul_le_mul_right d (Nat.pow_le_pow_right Fintype.card_pos card))
    by_cases left : reg_bad J d u f ≤ e
    · have fail : e < reg_bad J d u g := lt_of_not_ge (fun z => ok ⟨left,z⟩)
      obtain ⟨K,jk,ck,gain⟩ := reg_gain J d u e hu g fail
      refine ⟨K,ck.trans size,Or.inr ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [old,gain,reg_mono J K f jk]
    · obtain ⟨K,jk,ck,gain⟩ := reg_gain J d u e hu f (lt_of_not_ge left)
      refine ⟨K,ck.trans size,Or.inr ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [old,gain,reg_mono J K g jk]

theorem regular (W : Type) [Fintype W] [Nonempty W] (d : ℕ) (u e : ℝ)
    (hu : 0 < u) (he : 0 < e) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f g : (ι → W) → ℝ),
      box f → box g → ∃ J : Finset ι, J.card ≤ K ∧
        (𝔼 x, if calm J d u f x then (0 : ℝ) else 1) ≤ e ∧
        (𝔼 x, if calm J d u g x then (0 : ℝ) else 1) ≤ e := by
  let c := u^2 / (Fintype.card W : ℝ)^d * e
  have pos : 0 < c := by unfold c; positivity
  obtain ⟨n,ln⟩ := exists_nat_gt (2/c)
  have high : 2 < (n : ℝ) * c := (div_lt_iff₀ pos).mp ln
  obtain ⟨K,hK⟩ := reg_rounds W d u e hu n
  refine ⟨K,?_⟩
  intro ι _ _ f g hf hg
  obtain ⟨J,card,ok|large⟩ := hK f g
  · exact ⟨J,card,ok⟩
  · have le : normSq (proj J f) + normSq (proj J g) ≤ 2 := by
      linarith only [reg_nsq_bound J f hf,reg_nsq_bound J g hg]
    exact (high.not_ge (large.trans le)).elim

end
end PriceMatch

end

/-! ## Cells -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {V X U ι W A : Type} [Fintype V] [Fintype X] [Fintype W]
  [Fintype ι] [DecidableEq ι]

/-- Test the law on the original words, provided the test depends only on the tag. -/
theorem law_test (T : Finset V) (z : V → X) (p : X → U) (f : X → ℝ)
    (hf : law T (p ∘ z) p f) (h : X → ℝ) (hh : dep p h) :
    (𝔼 x, f x * h x) = 𝔼 v, if v ∈ T then h (z v) else 0 := by
  have fact : Function.FactorsThrough h p := fun x y => hh x y
  simpa only [Function.comp_apply, fact.extend_apply] using
    hf.2.2 (Function.extend p h (fun _ => 0))

def cellGood (J : Finset ι) (d : ℕ) (u e : ℝ) (f : (ι → W) → ℝ) (x : ι → W) :=
  e ≤ proj J f x ∧ calm J d u f x

omit [Fintype ι] [Fintype W] in
private theorem pm_tag_piece {a : W → A} {J : Finset ι} {x y : ι → W}
    (hc : cell a J x = cell a J y) (v : ι → W) :
    tag a (J.piecewise x v) = tag a (J.piecewise y v) := by
  funext i
  change a (J.piecewise x v i) = a (J.piecewise y v i)
  by_cases hi : i ∈ J
  · simpa only [piecewise_eq_of_mem _ _ _ hi] using
      (show a (x i) = a (y i) from congrFun hc ⟨i,hi⟩)
  · simp [hi]

theorem cellGood_congr {a : W → A} {J : Finset ι} {d : ℕ} {u e : ℝ}
    {f : (ι → W) → ℝ} (hf : dep (tag a) f) {x y : ι → W} (hc : cell a J x = cell a J y) :
    cellGood J d u e f x ↔ cellGood J d u e f y := by
  have hJ : proj J f x = proj J f y :=
    expect_congr rfl fun v _ => hf _ _ (pm_tag_piece hc v)
  have hr : respects a f := fun v w h => hf v w (funext h)
  have hp (S : Finset ι) (v : ι → W) :
      proj (J ∪ S) f (J.piecewise x v) = proj (J ∪ S) f (J.piecewise y v) :=
    proj_respects (J ∪ S) hr _ _ fun i => congrFun (pm_tag_piece hc v) i
  simp only [cellGood, calm, hJ, hp]

variable [Nonempty W]

/-- A union of cells has the same marked mass when counted directly or by
integrating the projected density over the uniform word space. -/
theorem law_cell_filter (T : Finset V) (z : V → ι → W) (a : W → A)
    (f : (ι → W) → ℝ) (hf : law T (tag a ∘ z) (tag a) f) (J : Finset ι)
    (P : (ι → W) → Prop) [DecidablePred P]
    (hP : ∀ x y, cell a J x = cell a J y → (P x ↔ P y)) :
    mass (T.filter fun v => P (z v)) = pairAvg (proj J f) (fun x => if P x then 1 else 0) := by
  let B := fun x => if P x then (1 : ℝ) else 0
  have hc {x y : ι → W} (h : cell a J x = cell a J y) : B x = B y := by
    simp only [B, hP x y h]
  have hb : dep (tag a) B := fun x y h => hc (funext fun i => congrFun h i.1)
  have hfixed : proj J B = B := by
    funext x
    trans 𝔼 _ : ι → W, B x
    · refine expect_congr rfl fun y _ => hc ?_
      funext i
      simp only [cell, piecewise_eq_of_mem _ _ _ i.2]
    · exact Fintype.expect_const _
  change _ = pairAvg (proj J f) B
  rw [proj_pair, hfixed, pairAvg, law_test T z (tag a) f hf B hb,
    Fintype.expect_eq_sum_div_card, ← sum_filter]
  simp only [B, filter_mem_eq_inter, univ_inter, sum_boole, mass]

theorem cell_cost (T : Finset V) (z : V → ι → W) (a : W → A)
    (f : (ι → W) → ℝ) (hf : law T (tag a ∘ z) (tag a) f)
    (J : Finset ι) (d : ℕ) (u e : ℝ) (he : 0 < e)
    (hcalm : (𝔼 x, if calm J d u f x then (0 : ℝ) else 1) ≤ e) :
    mass (T.filter fun v => ¬cellGood J d u e f (z v)) ≤ 2 * e := by
  rw [law_cell_filter T z a f hf J (fun x => ¬cellGood J d u e f x)
    (fun _ _ h => not_congr (cellGood_congr hf.2.1 h))]
  calc
    _ ≤ 𝔼 x, (e + if calm J d u f x then (0 : ℝ) else 1) := by
      refine expect_le_expect fun x _ => ?_
      by_cases good : calm J d u f x
      · by_cases dense : e ≤ proj J f x
        · simp [cellGood, good, dense, he.le]
        · simpa [cellGood, good, dense] using (le_of_not_ge dense)
      · simpa [cellGood, good] using
          (proj_box J hf.1 x).2.trans (le_add_of_nonneg_left he.le)
    _ ≤ 2 * e := by
      rw [expect_add_distrib, Fintype.expect_const, two_mul]
      exact add_le_add le_rfl hcalm

end
end PriceMatch

end

/-! ## Ranks -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

def qr {V U : Type} (T : Finset V) (cell : V → U) (t : V → ℤ) (x : V) : ℝ :=
  ((T.filter fun y => cell y = cell x ∧ t y ≤ t x).card : ℝ) /
    (T.filter fun y => cell y = cell x).card

theorem qr_box {V U : Type} (T : Finset V) (cell : V → U) (t : V → ℤ) (x : V) :
    0 ≤ qr T cell t x ∧ qr T cell t x ≤ 1 := by
  let A := T.filter fun y => cell y = cell x
  let S := T.filter fun y => cell y = cell x ∧ t y ≤ t x
  have sub : S ⊆ A := by
    intro y hy
    obtain ⟨h,e,_⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h,e⟩
  change 0 ≤ (S.card : ℝ) / A.card ∧ (S.card : ℝ) / A.card ≤ 1
  refine ⟨by positivity,?_⟩
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_card sub) (by positivity)


variable {V U : Type}

private lemma rank_partition (T : Finset V) (cell : V → U) (f g : V → ℝ)
    (bound : ∀ j : U, (T.filter fun x => cell x = j).Nonempty →
      (𝔼 x ∈ T.filter (fun y => cell y = j), f x) ≤
        (𝔼 x ∈ T.filter (fun y => cell y = j), g x)) :
    (𝔼 x ∈ T, f x) ≤ (𝔼 x ∈ T, g x) := by
  have hits (x : V) (hx : x ∈ T) : cell x ∈ T.image cell := mem_image_of_mem cell hx
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_fiberwise_of_maps_to hits f,← sum_fiberwise_of_maps_to hits g]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨x,hx,ex⟩ := mem_image.mp hj
  have h : (T.filter fun y => cell y = j).Nonempty := ⟨x,mem_filter.mpr ⟨hx,ex⟩⟩
  have b := bound j h
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card] at b
  exact (div_le_div_iff_of_pos_right (by exact_mod_cast card_pos.mpr h :
    0 < ((T.filter fun y => cell y = j).card : ℝ))).mp b

private lemma rank_cell (T : Finset V) (cell : V → U) (t : V → ℤ) (j : U) (x : V)
    (eq : cell x = j) :
    qr T cell t x =
      (𝔼 y ∈ T.filter (fun w => cell w = j), if t y ≤ t x then (1 : ℝ) else 0) := by
  rw [expect_eq_sum_div_card,sum_boole,filter_filter]
  subst j
  rfl

theorem qr_mean (T : Finset V) (hT : T.Nonempty) (cell : V → U) (t : V → ℤ) :
    (1 : ℝ)/2 ≤ 𝔼 x ∈ T, qr T cell t x := by
  rw [← expect_const hT ((1 : ℝ)/2)]
  apply rank_partition T cell
  intro j hj
  let A := T.filter fun y => cell y = j
  let P (x y : V) := if t y ≤ t x then (1 : ℝ) else 0
  have eq : (𝔼 x ∈ A, qr T cell t x) = 𝔼 x ∈ A, 𝔼 y ∈ A, P x y :=
    expect_congr rfl fun x hx => rank_cell T cell t j x (mem_filter.mp hx).2
  have h : (1 : ℝ) ≤ (𝔼 x ∈ A, 𝔼 y ∈ A, (P x y + P y x)) := by
    rw [← expect_const hj (1 : ℝ)]
    refine expect_le_expect fun x _ => ?_
    rw [← expect_const hj (1 : ℝ)]
    refine expect_le_expect fun y _ => ?_
    unfold P
    split_ifs <;> norm_num
    omega
  simp only [expect_add_distrib] at h
  rw [← expect_comm A A P] at h
  rw [expect_const hj,eq]
  linarith

theorem qr_small (T : Finset V) (hT : T.Nonempty) (cell : V → U) (t : V → ℤ) :
    (𝔼 x ∈ T, if qr T cell t x < 1 / 4 then (1 : ℝ) else 0) ≤ 1 / 4 := by
  rw [← expect_const hT ((1 : ℝ)/4)]
  conv_lhs => simp only [expect_const hT]
  apply rank_partition T cell
  intro j hj
  let A := T.filter fun y => cell y = j
  let S := A.filter fun y => qr T cell t y < 1/4
  rw [expect_const hj,expect_eq_sum_div_card,sum_boole]
  change ((S.card : ℝ) / A.card) ≤ 1 / 4
  rcases S.eq_empty_or_nonempty with emp|ne
  · rw [emp]; norm_num
  obtain ⟨m,hm,mx⟩ := S.exists_max_image t ne
  obtain ⟨inA,low⟩ := mem_filter.mp hm
  have sub : S ⊆ A.filter (fun y => t y ≤ t m) :=
    fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,mx _ hy⟩
  rw [rank_cell T cell t j m (mem_filter.mp inA).2,expect_eq_sum_div_card,sum_boole] at low
  exact le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub :
      (S.card : ℝ) ≤ ((A.filter (fun y => t y ≤ t m)).card : ℝ)) (by positivity)) low.le


private lemma rank_product (T : Finset V) (hT : T.Nonempty) (f g : V → ℝ)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x)
    (fs : (𝔼 x ∈ T, if f x < 1 / 4 then (1 : ℝ) else 0) ≤ 1 / 4)
    (gs : (𝔼 x ∈ T, if g x < 1 / 4 then (1 : ℝ) else 0) ≤ 1 / 4) :
    (1 : ℝ)/32 ≤ 𝔼 x ∈ T, f x * g x := by
  let A (x : V) := if f x < 1/4 then (1 : ℝ) else 0
  let B (x : V) := if g x < 1/4 then (1 : ℝ) else 0
  have point (x : V) : 1 ≤ A x + B x + 16 * (f x*g x) := by
    have nonneg := mul_nonneg (fn x) (gn x)
    unfold A B
    by_cases h : f x < 1/4
    · rw [if_pos h]
      split <;> linarith
    by_cases k : g x < 1/4
    · rw [if_neg h,if_pos k]
      linarith
    rw [if_neg h,if_neg k]
    linarith [mul_le_mul (le_of_not_gt h) (le_of_not_gt k) (by norm_num) (fn x)]
  have sum : (𝔼 _x ∈ T, (1 : ℝ)) ≤
      (𝔼 x ∈ T, (A x + B x + 16 * (f x*g x))) := expect_le_expect (fun x _ => point x)
  rw [expect_const hT,expect_add_distrib,expect_add_distrib,← mul_expect] at sum
  unfold A B at sum
  linarith

private lemma rank_psi (T : Finset V) (hT : T.Nonempty) (f g : V → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (fm : (1 : ℝ)/2 ≤ 𝔼 x ∈ T, f x) (gm : (1 : ℝ)/2 ≤ 𝔼 x ∈ T, g x)
    (prod : (1 : ℝ)/32 ≤ 𝔼 x ∈ T, f x * g x) :
    (1-r)/32 ≤ 𝔼 x ∈ T, psi r (f x) (g x) := by
  have eq : (𝔼 x ∈ T, psi r (f x) (g x)) =
      (1-r)*(𝔼 x ∈ T, f x * g x) + (r/2)*((𝔼 x ∈ T, f x) + (𝔼 x ∈ T, g x) - 1) := by
    calc
      _ = 𝔼 x ∈ T, ((1-r)*(f x*g x) + (r/2)*(f x+g x-1)) :=
        expect_congr rfl fun x _ => by unfold psi; ring
      _ = _ := by
        rw [expect_add_distrib,← mul_expect,← mul_expect,expect_sub_distrib,
          expect_add_distrib,expect_const hT]
  rw [eq]
  have low : 0 ≤ (𝔼 x ∈ T, f x) + (𝔼 x ∈ T, g x) - 1 := by linarith
  linarith only [mul_nonneg (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2)) low,
    mul_le_mul_of_nonneg_left prod (sub_nonneg.mpr hr1.le)]

private lemma rank_cap {f g r : ℝ} (hf : 0 ≤ f ∧ f ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1)
    (hr : 0 ≤ r) (hr1 : r < 1) : psi r f g ≤ 1 := by
  have p := mul_le_mul hf.2 hg.2 hg.1 zero_le_one
  have s : f + g - 1 ≤ 1 := by linarith [hf.2,hg.2]
  unfold psi
  linarith only [hr,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hr1.le),
    mul_le_mul_of_nonneg_left s hr]

end

noncomputable section

theorem ranked {V U Z : Type} (T : Finset V) (hT : T.Nonempty) (a : V → U) (b : V → Z)
    (t : V → ℤ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (good : V → Prop)
    (hg : (𝔼 x ∈ T, if good x then (0 : ℝ) else 1) ≤ 4*((1-r)/256)) :
    ∃ x ∈ T, good x ∧ 4*((1-r)/256) ≤ psi r (qr T a t x) (qr T b (-t) x) := by
  let f := qr T a t
  let g := qr T b (-t)
  have prod := rank_product T hT f g (fun x => (qr_box T a t x).1)
    (fun x => (qr_box T b (-t) x).1) (qr_small T hT a t) (qr_small T hT b (-t))
  have avg := rank_psi T hT f g r hr hr1 (qr_mean T hT a t) (qr_mean T hT b (-t)) prod
  by_contra! no
  have small (x : V) (hx : x ∈ T) :
      psi r (f x) (g x) < 4*((1-r)/256) + (if good x then (0 : ℝ) else 1) := by
    by_cases yes : good x
    · rw [if_pos yes,add_zero]
      exact no x hx yes
    · rw [if_neg yes]
      have cap : psi r (f x) (g x) ≤ 1 :=
        rank_cap (qr_box T a t x) (qr_box T b (-t) x) hr hr1
      linarith
  obtain ⟨y,hy⟩ := hT
  have strict : (𝔼 x ∈ T, psi r (f x) (g x)) <
      (𝔼 x ∈ T, (4*((1-r)/256) + (if good x then (0 : ℝ) else 1))) :=
    expect_lt_expect (fun x hx => (small x hx).le) ⟨y,hy,small y hy⟩
  rw [expect_add_distrib,expect_const ⟨y,hy⟩] at strict
  linarith only [strict,avg,hg]

end
end PriceMatch

end

/-! ## Select -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {V ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
  [Fintype V] [Nonempty V]

/-- Convert the cost on the ambient space to a fraction of the marked list. -/
private theorem pm_bad_average (T : Finset V) (hne : T.Nonempty)
    (γ δ : ℝ) (hγ : 0 ≤ γ) (hw : δ ≤ mass T) (P : V → Prop)
    (hc : mass (T.filter fun v => ¬P v) ≤ 2 * (γ * δ)) :
    (𝔼 v ∈ T, if P v then (0 : ℝ) else 1) ≤ 2 * γ := by
  have heq : (𝔼 v ∈ T, if P v then (0 : ℝ) else 1) =
      ((T.filter fun v => ¬P v).card : ℝ) / T.card := by
    rw [expect_eq_sum_div_card, ← sum_boole]
    congr 1
    exact sum_congr rfl fun v _ => by by_cases h : P v <;> simp [h]
  have hp : (0 : ℝ) < Fintype.card V := by positivity
  have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hne
  rw [mass, div_le_iff₀ hp] at hc
  rw [mass, le_div_iff₀ hp] at hw
  rw [heq, div_le_iff₀ ht]
  linarith only [hc, mul_le_mul_of_nonneg_left hw hγ]

omit [Fintype V] [Nonempty V] in
private theorem pm_two_bad (T : Finset V) (P Q : V → Prop) (γ : ℝ)
    (hP : (𝔼 v ∈ T, if P v then (0 : ℝ) else 1) ≤ 2 * γ)
    (hQ : (𝔼 v ∈ T, if Q v then (0 : ℝ) else 1) ≤ 2 * γ) :
    (𝔼 v ∈ T, @ite ℝ (P v ∧ Q v) (Classical.propDecidable _) 0 1) ≤ 4 * γ := by
  calc
    _ ≤ 𝔼 v ∈ T, ((if P v then (0 : ℝ) else 1) + (if Q v then (0 : ℝ) else 1)) := by
      refine expect_le_expect fun v _ => ?_
      by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp,hq]
    _ ≤ _ := by rw [expect_add_distrib]; linarith only [hP,hQ]

theorem select_pair (T : Finset V) (z : V → ι → W) (a : W → A) (b : W → B)
    (f g : (ι → W) → ℝ) (hf : law T (tag a ∘ z) (tag a) f)
    (hg : law T (tag b ∘ z) (tag b) g) (r δ : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hd : 0 < δ) (hw : δ ≤ mass T) (t : V → ℤ) (J : Finset ι) (d : ℕ) (u : ℝ)
    (h1 : (𝔼 x, if calm J d u f x then (0 : ℝ) else 1) ≤ (1-r)/256 * δ)
    (h2 : (𝔼 x, if calm J d u g x then (0 : ℝ) else 1) ≤ (1-r)/256 * δ) :
    ∃ v ∈ T, cellGood J d u ((1-r)/256 * δ) f (z v) ∧
      cellGood J d u ((1-r)/256 * δ) g (z v) ∧
      4*((1-r)/256) ≤ psi r (qr T (cell a J ∘ z) t v) (qr T (cell b J ∘ z) (-t) v) := by
  let γ := (1-r)/256
  have hγ : 0 < γ := div_pos (sub_pos.mpr hr1) (by norm_num)
  have he := mul_pos hγ hd
  have hne : T.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty] at hw
    simp [mass] at hw
    exact hd.not_ge hw
  let P (v : V) := cellGood J d u (γ * δ) f (z v)
  let Q (v : V) := cellGood J d u (γ * δ) g (z v)
  have hP := pm_bad_average T hne γ δ hγ.le hw P (cell_cost T z a f hf J d u _ he h1)
  have hQ := pm_bad_average T hne γ δ hγ.le hw Q (cell_cost T z b g hg J d u _ he h2)
  obtain ⟨v,hv,⟨hp,hq⟩,high⟩ := ranked T hne (cell a J ∘ z) (cell b J ∘ z) t r hr hr1
    (fun v => P v ∧ Q v) (pm_two_bad T P Q γ hP hQ)
  exact ⟨v,hv,hp,hq,high⟩

omit [Nonempty V] in
private theorem pm_cell_mass (T : Finset V) (z : V → ι → W) (a : W → A)
    (f : (ι → W) → ℝ) (hf : law T (tag a ∘ z) (tag a) f) (J : Finset ι) (x : ι → W) :
    mass (T.filter fun w => cell a J (z w) = cell a J x) =
      proj J f x * (𝔼 y, if cell a J y = cell a J x then (1 : ℝ) else 0) := by
  rw [law_cell_filter T z a f hf J (fun y => cell a J y = cell a J x)
    (fun _ _ h => by rw [h]), pairAvg, mul_expect]
  refine expect_congr rfl fun y _ => ?_
  by_cases hc : cell a J y = cell a J x
  · have hJ : proj J f y = proj J f x := by
      refine expect_congr rfl fun w _ => hf.2.1 _ _ ?_
      funext i
      by_cases hi : i ∈ J
      · simpa only [tag, Function.comp_apply, piecewise_eq_of_mem _ _ _ hi] using
          (show a (y i) = a (x i) from congrFun hc ⟨i,hi⟩)
      · simp [tag,hi]
    rw [hJ]
  · simp [hc]

private theorem pm_ratio_mass {U : Type} (T : Finset V) (c : V → U)
    (t : V → ℤ) (v : V) (hv : v ∈ T) :
    mass ((past T t v).filter fun w => c w = c v) =
      mass (T.filter fun w => c w = c v) * qr T c t v := by
  have hp : (0 : ℝ) < (T.filter fun w => c w = c v).card := by
    rw [Nat.cast_pos, card_pos]
    exact ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  have heq : (past T t v).filter (fun w => c w = c v) =
      T.filter (fun w => c w = c v ∧ t w ≤ t v) := by
    ext w
    simp [past, and_comm, and_assoc]
  rw [heq, mass, mass, qr]
  field_simp

/-- The inclusive rank in a cell is exactly the retained fraction of its density. -/
theorem rank_ratio (T : Finset V) (z : V → ι → W) (a : W → A) (f F : (ι → W) → ℝ)
    (hf : law T (tag a ∘ z) (tag a) f) (t : V → ℤ) (J : Finset ι) (v : V) (hv : v ∈ T)
    (hF : law (past T t v) (tag a ∘ z) (tag a) F) :
    proj J F (z v) = proj J f (z v) * qr T (cell a J ∘ z) t v := by
  have hp : 0 < (𝔼 y, if cell a J y = cell a J (z v) then (1 : ℝ) else 0) := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole]
    refine div_pos ?_ (by positivity)
    rw [Nat.cast_pos, card_pos]
    exact ⟨z v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hm := pm_ratio_mass T (cell a J ∘ z) t v hv
  simp only [Function.comp_apply] at hm
  rw [pm_cell_mass _ z a F hF J (z v), pm_cell_mass _ z a f hf J (z v)] at hm
  apply mul_right_cancel₀ hp.ne'
  rw [hm]
  ring

end
end PriceMatch

end

/-! ## Lower -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

/-- The extra factor used to normalize each side costs at most twice the margin. -/
private theorem lower_psi_scale {r u v c : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 4*c ≤ psi r u v) :
    2*c ≤ (1+c)^2 * psi r (u/(1+c)) (v/(1+c)) := by
  have hd : 0 < 1+c := add_pos_of_pos_of_nonneg one_pos hc
  have hscale : (1+c)^2 * psi r (u/(1+c)) (v/(1+c)) =
      psi r u v + c*r*(u+v-2-c)/2 := by
    unfold psi
    field_simp
    ring
  have hlo := mul_nonneg (mul_nonneg hc hr) (add_nonneg hu hv)
  have hcr := mul_le_mul_of_nonneg_left hr1.le hc
  have hcc := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hc hr)
  rw [hscale]
  linarith only [hlo, hcr, hcc, hp, hc]

private theorem lower_undo {X : Type} [Fintype X] (F G : X → ℝ) {m n c : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hd : 0 < 1+c) :
    (1+c)^2 * pairAvg (fun y => F y / (m * (1+c))) (fun y => G y / (n * (1+c))) *
      (m*n) = pairAvg F G := by
  unfold pairAvg
  rw [mul_expect, expect_mul]
  refine expect_congr rfl fun y _ => ?_
  field_simp

section CellLower
variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

/-- Normalize a projected restriction by its cell mean times a common safety factor. -/
private theorem lower_control {a : W → A} {d : ℕ} {e c : ℝ} (he : 0 < e)
    (hc : 0 ≤ c) (J I : Finset ι) (hi : I.card ≤ d) (x : ι → W)
    (f F : (ι → W) → ℝ) (hF : box F) (ra : respects a F)
    (lf : ∀ y, F y ≤ f y) (cf : cellGood J d (c*e) e f x) {u : ℝ}
    (h1 : proj J F x = proj J f x * u) :
    let H := fun y => proj I (fun z => F (J.piecewise x z)) y / (proj J f x * (1+c))
    box H ∧ respects a H ∧ (𝔼 y, H y) = u/(1+c) := by
  have hm : 0 < proj J f x := he.trans_le cf.1
  have hd : 0 < proj J f x * (1+c) :=
    mul_pos hm (add_pos_of_pos_of_nonneg one_pos hc)
  let L := fun y => F (J.piecewise x y)
  have hL : box L := fun y => hF _
  have hR : respects a L := by
    intro y z hyz
    apply ra
    intro j
    by_cases hj : j ∈ J <;> simp [hj, hyz j]
  have hmean : (𝔼 y, proj I L y) = proj J F x := by
    have h := congrFun (proj_proj ∅ I L) x
    rw [empty_inter, proj_empty, proj_empty] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨div_nonneg (proj_box I hL y).1 hd.le, (div_le_one hd).mpr ?_⟩
    calc
      _ ≤ proj (J ∪ I) f (J.piecewise x y) := by
        unfold proj
        refine expect_le_expect fun z _ => ?_
        refine (lf _).trans (le_of_eq (congrArg f ?_))
        funext j
        by_cases hj : j ∈ J <;> by_cases hj' : j ∈ I <;> simp [hj, hj']
      _ ≤ proj J f x + c*e := cf.2 I hi y
      _ ≤ proj J f x * (1+c) := by
        linarith only [mul_le_mul_of_nonneg_left cf.1 hc]
  · intro y z heq
    exact congrArg (fun w : ℝ => w / (proj J f x * (1+c))) (proj_respects I hR y z heq)
  · change (𝔼 y, proj I L y / (proj J f x * (1+c))) = u/(1+c)
    rw [← expect_div, hmean, h1, mul_div_mul_left _ _ hm.ne']

/-- In a pair of good cells, the rank margin survives every short further restriction. -/
theorem lower_cell {a : W → A} {b : W → B} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hc : corr a b r) (d : ℕ) (e : ℝ) (he : 0 < e) (J : Finset ι) (x : ι → W)
    (f g F G : (ι → W) → ℝ) (hF : box F) (hG : box G)
    (ra : respects a F) (rb : respects b G)
    (lf : ∀ y, F y ≤ f y) (lg : ∀ y, G y ≤ g y)
    (cf : cellGood J d ((1-r)/256*e) e f x) (cg : cellGood J d ((1-r)/256*e) e g x)
    (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (h1 : proj J F x = proj J f x * u) (h2 : proj J G x = proj J g x * v)
    (hp : 4*((1-r)/256) ≤ psi r u v) (I : Finset ι) (hi : I.card ≤ d) :
    2*((1-r)/256)*e^2 ≤
      pairAvg (proj I (fun y => F (J.piecewise x y))) (proj I (fun y => G (J.piecewise x y))) := by
  let c := (1-r)/256
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hr1.le) (by norm_num)
  have hc1 : c ≤ 1 := by unfold c; linarith only [hr]
  have hd : 0 < 1+c := add_pos_of_pos_of_nonneg one_pos hc0
  have hm : 0 < proj J f x := he.trans_le cf.1
  have hn : 0 < proj J g x := he.trans_le cg.1
  obtain ⟨bf, rf, ef⟩ := lower_control he hc0 J I hi x f F hF ra lf cf h1
  obtain ⟨bg, rg, eg⟩ := lower_control he hc0 J I hi x g G hG rb lg cg h2
  have hspec := spectral_psi hr hc _ _ bf bg rf rg
  rw [ef, eg] at hspec
  have hs := (lower_psi_scale hr hr1 hc0 hc1 hu.1 hv.1 hp).trans
    (mul_le_mul_of_nonneg_left hspec (sq_nonneg _))
  have hs' := mul_le_mul_of_nonneg_right hs (mul_nonneg hm.le hn.le)
  rw [lower_undo _ _ hm hn hd] at hs'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hc0)) hs'
  rw [sq]
  exact mul_le_mul cf.1 cg.1 he.le hm.le

end CellLower
end
end PriceMatch

end

/-! ## Ordered -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

/-- Uniform estimate for a cut of a list of supported pairs. The word z v
encodes an edge through its two coordinate projections. -/
def Crosses (W : Type) [Fintype W] {A B : Type} (a : W → A) (b : W → B)
    (δ c : ℝ) : Prop :=
  ∀ {V ι : Type} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
    (T : Finset V) (z : V → ι → W) (t : V → ℤ),
    δ ≤ mass T →
    (∀ S : Finset V, S ⊆ T → ∃ f, law S (tag a ∘ z) (tag a) f) →
    (∀ S : Finset V, S ⊆ T → ∃ g, law S (tag b ∘ z) (tag b) g) →
    ∃ v ∈ T, ∃ F G,
      law (past T t v) (tag a ∘ z) (tag a) F ∧
      law (past T (-t) v) (tag b ∘ z) (tag b) G ∧
      c ≤ pairAvg F G

omit [Fintype ι] [Nonempty W] [Fintype W] in
private theorem restrict_side (a : W → A) (f : (ι → W) → ℝ)
    (h : respects a f) (J : Finset ι) (x : ι → W) :
    respects a (fun y => f (J.piecewise x y)) := by
  intro y y' hy
  apply h
  intro j
  by_cases hj : j ∈ J <;> simp [hj, hy j]

theorem ordered {a : W → A} {b : W → B} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hc : corr a b r)
    (δ : ℝ) (hd : 0 < δ) : ∃ c : ℝ, 0 < c ∧ Crosses W a b δ c := by
  let γ := (1-r)/256
  let e := γ*δ
  have hp : 0 < γ := div_pos (sub_pos.mpr hr1) (by norm_num)
  have he : 0 < e := mul_pos hp hd
  obtain ⟨d,c,hc0,pos⟩ := positive_block hr hr1 hc (2*γ*e^2) (by positivity)
  obtain ⟨K,reg⟩ := regular W d (γ*e) e (mul_pos hp he) he
  refine ⟨c/(Fintype.card W:ℝ)^K, by positivity, ?_⟩
  intro V ι instV neV instI decI T z t hw lawsA lawsB
  obtain ⟨f,hf⟩ := lawsA T (Subset.refl T)
  obtain ⟨g,hg⟩ := lawsB T (Subset.refl T)
  obtain ⟨J,hJ,h1,h2⟩ := reg f g hf.1 hg.1
  obtain ⟨v,hv,cf,cg,hp'⟩ :=
    select_pair T z a b f g hf hg r δ hr hr1 hd hw t J d (γ*e) h1 h2
  have sub (p : V → ℤ) : past T p v ⊆ T := filter_subset _ _
  obtain ⟨F,hF⟩ := lawsA _ (sub t)
  obtain ⟨G,hG⟩ := lawsB _ (sub (-t))
  refine ⟨v,hv,F,G,hF,hG,?_⟩
  have ha : respects a F := fun x y h => hF.2.1 x y (funext h)
  have hb : respects b G := fun x y h => hG.2.1 x y (funext h)
  have core := lower_cell hr hr1 hc d e he J (z v) f g F G hF.1 hG.1 ha hb
    (law_mono hF hf (sub t)) (law_mono hG hg (sub (-t))) cf cg
    _ _ (qr_box T (cell a J ∘ z) t v) (qr_box T (cell b J ∘ z) (-t) v)
    (rank_ratio T z a f F hf t J v hv hF) (rank_ratio T z b g G hg (-t) J v hv hG) hp'
  have localpos := pos _ _ (fun y => hF.1 _) (fun y => hG.1 _)
    (restrict_side a F ha J (z v)) (restrict_side b G hb J (z v)) core
  have hnn : ∀ y, 0 ≤ F y * G y := fun y => mul_nonneg (hF.1 y).1 (hG.1 y).1
  have hpow : 1 ≤ (Fintype.card W:ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card W:ℝ)^K)).mpr
  rw [mul_comm]
  exact localpos.trans ((proj_atom J (z v) (fun y => F y * G y) hnn).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hpow hJ)
      (expect_nonneg fun y _ => hnn y)))

end
end PriceMatch

end

/-! ## Channel -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

abbrev Label := Fin 10
abbrev Seed := Label × Fin 1000000
abbrev Letter := Label × Seed
abbrev Row (D : Type) := Label × (D → Seed)
abbrev Items (ι D : Type) := ι → Row D

def code (j : Label) (r : Seed) : ℕ :=
  if r.2 = 0 then (if r.1 < j then (r.1 : ℕ) else 10) else j.val

def lbl (w : Letter) := code w.1 w.2

def retain (j : Label) (x : ℕ) : ℝ := if j.val = x then 1 / 9999990 else 1

def tolerance : ℝ := 1 / 1000000

variable {D : Type}

def lat (v : Items ι D) : ι → Label := fun i => (v i).1

def slot (v : Items ι D) (d : D) : ι → ℕ := fun i => code (v i).1 ((v i).2 d)

def edge (v : Items ι D) (b : ι → ℕ) := ∃ d : D, slot v d = b

def thin (a : Label) (j : Label) (x : ℕ) : ℝ := if x ≤ a.val then retain j x else 0

def testProd (I : Finset D) (a : Label) (w : Row D) : ℝ :=
  ∏ d ∈ I, thin a w.1 (code w.1 (w.2 d))

def observable (I : Finset D) (w : Row D) : (↥I → ℕ) := fun d => code w.1 (w.2 d)

end
end PriceMatch

end

/-! ## Market -/

section

open Finset
namespace PriceMatch
open scoped Classical
noncomputable section

def claim : Prop := type_of% @OMA.S_finance_max_min_greedy_matching.main

structure Run {V B : Type} [Fintype V] (own : V → B) (ok : V → B → Prop) (price : V → ℕ) (level : B → ℕ) where
  sold : Finset V
  buys : V → V
  cut : B → ℕ
  inj : Set.InjOn buys ↑sold
  many : 2 * Fintype.card V ≤ 3 * sold.card
  sale : ∀ v ∈ sold, ok v (own (buys v)) ∧ price v < cut (own (buys v))
  best : ∀ v b, ok v b → price v < cut b → v ∈ sold ∧ level (own (buys v)) ≤ level b

section Auction

variable {n : ℕ}

/-- The rank of an item in the price permutation. -/
private def rankOf (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := (π.symm v).val

private def pickItem (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (u : Fin n) : Option (Fin n) :=
  ((List.finRange n).map π).find? fun v => decide ((u, v) ∈ E ∧ v ∉ s)

private def processBuyer (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  match pickItem E π s u with
  | some v => insert v s
  | none => s

/-- After a sale, every acceptable item up to its price has been taken. -/
private theorem pickItem_spec {E : Finset (Fin n × Fin n)} {π : Equiv.Perm (Fin n)}
    {s : Finset (Fin n)} {u w : Fin n} (hp : pickItem E π s u = some w) :
    (u, w) ∈ E ∧ w ∉ s ∧
      ∀ v, (u, v) ∈ E → rankOf π v ≤ rankOf π w → v ∈ insert w s := by
  unfold pickItem at hp
  rw [← List.ofFn_eq_map] at hp
  obtain ⟨h, i, hi, hfirst⟩ := List.find?_ofFn_eq_some.mp hp
  have hw : (u, w) ∈ E ∧ w ∉ s := of_decide_eq_true h
  refine ⟨hw.1, hw.2, ?_⟩
  intro v hv hle
  by_cases ht : v ∈ s
  · exact mem_insert_of_mem ht
  have hidx : π.symm v ≤ i := by
    unfold rankOf at hle
    rw [← hi, π.symm_apply_apply] at hle
    exact hle
  rcases hidx.eq_or_lt with he | hlt
  · have hvw : v = w := by
      rw [← hi, ← he, π.apply_symm_apply]
    exact mem_insert.mpr (.inl hvw)
  · exfalso
    apply hfirst _ hlt
    rw [π.apply_symm_apply]
    exact decide_eq_true ⟨hv, ht⟩

/-- Keep the buyer of each sold item, and the conclusion for all items
that this buyer would have preferred. -/
private structure SaleTrace (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (lev : Fin n → ℕ) (xs : List (Fin n)) (s : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  inj : Set.InjOn f ↑s
  valid : ∀ w ∈ s, f w ∈ xs ∧ (f w, w) ∈ E
  lower : ∀ w ∈ s, ∀ v, (f w, v) ∈ E → rankOf π v ≤ rankOf π w →
    v ∈ s ∧ lev (f v) ≤ lev (f w)

private theorem addSale {E : Finset (Fin n × Fin n)} {π : Equiv.Perm (Fin n)}
    {lev : Fin n → ℕ} {xs : List (Fin n)} {s : Finset (Fin n)} {f : Fin n → Fin n}
    {u w : Fin n} (tr : SaleTrace E π lev xs s f)
    (earlier : ∀ b ∈ xs, b ≠ u ∧ lev b ≤ lev u)
    (hp : pickItem E π s u = some w) :
    ∃ g, SaleTrace E π lev (xs ++ [u]) (insert w s) g := by
  obtain ⟨hedge, hfree, hmin⟩ := pickItem_spec hp
  let g := fun x => if x = w then u else f x
  have hnew : g w = u := if_pos rfl
  have hold (x) (hx : x ∈ s) : g x = f x :=
    if_neg (show x ≠ w from fun h => hfree (h ▸ hx))
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert, Set.injOn_insert (show w ∉ (s : Set (Fin n)) from hfree)]
    constructor
    · intro a ha b hb he
      rw [hold a ha, hold b hb] at he
      exact tr.inj ha hb he
    · rintro ⟨a, ha, he⟩
      rw [hold a ha, hnew] at he
      exact (earlier _ (tr.valid a ha).1).1 he
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [hnew]
      exact ⟨by simp, hedge⟩
    · rw [hold x hx]
      exact ⟨List.mem_append_left _ (tr.valid x hx).1, (tr.valid x hx).2⟩
  · intro x hx v he hle
    rcases mem_insert.mp hx with rfl | hx
    · rw [hnew] at he ⊢
      have hv := hmin v he hle
      refine ⟨hv, ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact le_of_eq (congrArg lev hnew)
      · rw [hold v hv]
        exact (earlier _ (tr.valid v hv).1).2
    · rw [hold x hx] at he ⊢
      obtain ⟨hv, hl⟩ := tr.lower x hx v he hle
      rw [hold v hv]
      exact ⟨mem_insert_of_mem hv, hl⟩

private theorem traceFold (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (lev : Fin n → ℕ) (xs : List (Fin n))
    (hs : xs.Pairwise (fun i j => i ≠ j ∧ lev i ≤ lev j)) :
    ∃ f, SaleTrace E π lev xs (xs.foldl (processBuyer E π) ∅) f := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨id, Set.injOn_id _, ?_, ?_⟩ <;> simp
  | append_singleton xs u ih =>
    obtain ⟨hxs, _, hlast⟩ := List.pairwise_append.mp hs
    obtain ⟨f, tr⟩ := ih hxs
    let s := xs.foldl (processBuyer E π) ∅
    change SaleTrace E π lev xs s f at tr
    rw [List.foldl_append]
    change ∃ g, SaleTrace E π lev (xs ++ [u]) (processBuyer E π s u) g
    unfold processBuyer
    cases hp : pickItem E π s u with
    | none =>
      refine ⟨f, tr.inj, ?_, tr.lower⟩
      intro w hw
      exact ⟨List.mem_append_left _ (tr.valid w hw).1, (tr.valid w hw).2⟩
    | some w =>
      exact addSale tr (fun b hb => hlast b hb u (by simp)) hp

end Auction

theorem market (yes : claim) {V B : Type} [Fintype V] (own : V → B)
    (ok : V → B → Prop) (diag : ∀ v, ok v (own v)) :
    ∃ price : V → ℕ, Function.Injective price ∧
      ∀ level : B → ℕ, Nonempty (Run own ok price level) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let E : Finset (Fin n × Fin n) := univ.filter fun p => ok (e.symm p.2) (own (e.symm p.1))
  have edge (u v : Fin n) : (u, v) ∈ E ↔ ok (e.symm v) (own (e.symm u)) := by
    simp [E]
  have pm : ∃ τ : Equiv.Perm (Fin n), ∀ u, (u, τ u) ∈ E :=
    ⟨Equiv.refl _, fun u => (edge u u).mpr (diag _)⟩
  obtain ⟨π, hπ⟩ := yes n E pm
  let price (v : V) := rankOf π (e v)
  have pinj : Function.Injective price := by
    intro x y he
    exact e.injective (π.symm.injective (Fin.ext he))
  refine ⟨price, pinj, ?_⟩
  intro level
  let lev (u : Fin n) := level (own (e.symm u))
  let σ := Tuple.sort lev
  let xs := (List.finRange n).map σ
  have hs : xs.Pairwise (fun i j => i ≠ j ∧ lev i ≤ lev j) := by
    unfold xs
    rw [← List.ofFn_eq_map, List.pairwise_ofFn]
    intro i j hij
    exact ⟨fun h => hij.ne (σ.injective h), Tuple.monotone_sort lev hij.le⟩
  let s := xs.foldl (processBuyer E π) ∅
  have hm : 2 * n ≤ 3 * s.card := hπ σ
  obtain ⟨f, tr⟩ := traceFold E π lev xs hs
  change SaleTrace E π lev xs s f at tr
  let sold := s.image e.symm
  let buys (v : V) := e.symm (f (e v))
  have mem (v : V) : v ∈ sold ↔ e v ∈ s := by
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      simpa using hi
    · intro hv
      exact mem_image.mpr ⟨e v, hv, e.symm_apply_apply v⟩
  -- A type stays active up to and including its last purchase.
  let cut (b : B) :=
    (sold.filter fun w => own (buys w) = b).sup (fun w => price w + 1)
  have active (v : V) (b : B) : price v < cut b ↔
      ∃ w ∈ sold, own (buys w) = b ∧ price v ≤ price w := by
    simp only [cut, Finset.lt_sup_iff, mem_filter, Nat.lt_succ_iff]
    constructor
    · rintro ⟨w, ⟨hw, he⟩, hl⟩
      exact ⟨w, hw, he, hl⟩
    · rintro ⟨w, hw, he, hl⟩
      exact ⟨w, ⟨hw, he⟩, hl⟩
  refine ⟨⟨sold, buys, cut, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx y hy he
    exact e.injective (tr.inj ((mem x).mp hx) ((mem y).mp hy) (e.symm.injective he))
  · unfold sold
    rw [card_image_of_injective _ e.symm.injective]
    exact hm
  · intro v hv
    refine ⟨?_, (active _ _).mpr ⟨v, hv, rfl, le_rfl⟩⟩
    have h := (edge _ _).mp (tr.valid _ ((mem v).mp hv)).2
    rw [e.symm_apply_apply] at h
    exact h
  · intro v b hv hb
    obtain ⟨w, hw, rfl, hl⟩ := (active _ _).mp hb
    have h : (f (e w), e v) ∈ E := by
      rw [edge, e.symm_apply_apply]
      exact hv
    obtain ⟨hvs, hlev⟩ := tr.lower _ ((mem w).mp hw) _ h hl
    exact ⟨(mem v).mpr hvs, hlev⟩

end
end PriceMatch

end

/-! ## Sales -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

abbrev Trade (d₀ : D) (price : Items ι D → ℕ) (i : ι) :=
  Run (fun v => slot v d₀) edge price (fun b => b i)

variable {d₀ : D} {price : Items ι D → ℕ} {i : ι}

def buyerAt (R : Trade d₀ price i) (v : Items ι D) : ℕ :=
  if v ∈ R.sold then slot (R.buys v) d₀ i else 11

def portion (R : Trade d₀ price i) (a j : Label) : ℝ :=
  𝔼 v, if buyerAt R v = a.val ∧ lat v i = j then (1:ℝ) else 0

def cum (R : Trade d₀ price i) (a j : Label) : ℝ :=
  𝔼 v, if buyerAt R v ≤ a.val ∧ lat v i = j then (1:ℝ) else 0

def active (R : Trade d₀ price i) (a : Label) (v : Items ι D) : Finset D :=
  univ.filter (fun d => price v < R.cut (slot v d) ∧ slot v d i ≤ a.val)

def scarce (R : Trade d₀ price i) (a : Label) (L : ℕ) : Finset (Items ι D) :=
  univ.filter (fun v => buyerAt R v ≤ a.val ∧ (active R a v).card < L)

def estimate (R : Trade d₀ price i) (a : Label) (v : Items ι D) : ℝ :=
  1 - ∏ d : D, (1 - if price v < R.cut (slot v d) then thin a (lat v i) (slot v d i) else 0)

def proxy (R : Trade d₀ price i) (a j : Label) : ℝ :=
  𝔼 v, if lat v i = j then estimate R a v else 0

end
end PriceMatch

end

/-! ## SlotBound -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

namespace SlotStep

/-- Uniform words of pairs are two independent uniform words. -/
private theorem unpack {X Y : Type} [Fintype X] [Fintype Y]
    (H : (ι → X × Y) → ℝ) :
    (𝔼 x, H x) = 𝔼 a : ι → X, 𝔼 b : ι → Y, H (fun i => (a i,b i)) := by
  let e : (ι → X × Y) ≃ (ι → X) × (ι → Y) :=
    { toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      invFun := fun p i => (p.1 i,p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = 𝔼 p : (ι → X) × (ι → Y), H (e.symm p) :=
      Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := expect_product univ univ (fun p => H (e.symm p))

private def extra (v : Items ι D) (z : ι → Seed) : Items ι (Option D) :=
  fun i => ((v i).1, fun d => match d with
    | none => z i
    | some j => (v i).2 j)

/-- Add one independent seed word as the distinguished slot. -/
private theorem add_slot (H : Items ι (Option D) → ℝ) :
    (𝔼 x, H x) = 𝔼 v : Items ι D, 𝔼 z : ι → Seed, H (extra v z) := by
  let e : Items ι (Option D) ≃ Items ι D × (ι → Seed) :=
    { toFun := fun x => (fun i => ((x i).1, fun d => (x i).2 (some d)), fun i => (x i).2 none)
      invFun := fun p => extra p.1 p.2
      left_inv := by
        intro x
        funext i
        refine Prod.ext rfl ?_
        funext k
        cases k <;> rfl
      right_inv := fun _ => rfl }
  calc
    _ = 𝔼 p : Items ι D × (ι → Seed), H (e.symm p) :=
      Fintype.expect_equiv e _ _ (fun x => congrArg H (e.symm_apply_apply x).symm)
    _ = _ := expect_product univ univ (fun p => H (e.symm p))

private def relabel (π : D ≃ D) : Items ι D ≃ Items ι D :=
  { toFun := fun x i => ((x i).1, fun d => (x i).2 (π d))
    invFun := fun x i => ((x i).1, fun d => (x i).2 (π.symm d))
    left_inv := by
      intro x
      funext i
      refine Prod.ext rfl ?_
      funext d
      simp only [Equiv.apply_symm_apply]
    right_inv := by
      intro x
      funext i
      refine Prod.ext rfl ?_
      funext d
      simp only [Equiv.symm_apply_apply] }

omit [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] in
private theorem slot_relabel (π : D ≃ D) (v : Items ι D) (d : D) :
    slot (relabel π v) d = slot v (π d) := rfl

end SlotStep

open SlotStep

theorem lat_copies : copies (lat : Items ι D → ι → Label) (tag (Prod.fst : Letter → Label)) := by
  intro h
  rw [unpack (X:=Label) (Y:=D → Seed), unpack (X:=Label) (Y:=Seed)]
  refine expect_congr rfl fun u _ => ?_
  exact (Fintype.expect_const (ι:=ι → D → Seed) (h u)).trans
    (Fintype.expect_const (ι:=ι → Seed) (h u)).symm

theorem slot_copies (d : D) : copies (fun v : Items ι D => slot v d) (tag lbl) := by
  intro h
  calc
    _ = 𝔼 x : Items ι (Option D), h (slot x (some d)) := by
      rw [add_slot]
      refine expect_congr rfl fun v _ => ?_
      exact (Fintype.expect_const (ι:=ι → Seed) (h (slot v d))).symm
    _ = 𝔼 x : Items ι (Option D), h (slot x none) := by
      refine Fintype.expect_equiv (relabel (Equiv.swap none (some d))) _ _ ?_
      intro v
      rw [slot_relabel, Equiv.swap_apply_left]
    _ = 𝔼 v : Items ι D, 𝔼 z : ι → Seed, h (fun i => code (lat v i) (z i)) :=
      add_slot (fun x : Items ι (Option D) => h (slot x none))
    _ = 𝔼 w : ι → Letter, 𝔼 z : ι → Seed, h (fun i => code (w i).1 (z i)) :=
      lat_copies (D:=D) (ι:=ι) (fun u => 𝔼 z : ι → Seed, h (fun i => code (u i) (z i)))
    _ = _ := by
      rw [unpack (X:=Label) (Y:=Seed), unpack (X:=Label) (Y:=Seed)]
      simp only [Fintype.expect_const]
      rfl

namespace SlotStep

private def hit (E : (ι → ℕ) → Prop) (b : ι → ℕ) : ℝ := if E b then 1 else 0

private def hits (E : (ι → ℕ) → Prop) (x : Items ι D) : ℝ :=
  ∑ d, hit E (slot x d)

private def limited (E : (ι → ℕ) → Prop) (L : ℕ) (x : Items ι D) (d : D) : ℝ :=
  if hits E x ≤ (L:ℝ) then hit E (slot x d) else 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
private theorem hits_relabel (π : D ≃ D) (E : (ι → ℕ) → Prop) (x : Items ι D) :
    hits E (relabel π x) = hits E x := by
  simp only [hits, slot_relabel]
  exact Equiv.sum_comp π (fun k => hit E (slot x k))

private theorem exchange (E : (ι → ℕ) → Prop) (L : ℕ) (j k : D) :
    (𝔼 x : Items ι D, limited E L x k) = 𝔼 x : Items ι D, limited E L x j := by
  refine Fintype.expect_equiv (relabel (Equiv.swap j k)) _ _ ?_
  intro v
  rw [limited, limited, hits_relabel, slot_relabel, Equiv.swap_apply_left]

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
private theorem budget (E : (ι → ℕ) → Prop) (L : ℕ) (x : Items ι D) :
    (∑ k, limited E L x k) ≤ (L:ℝ) := by
  by_cases h : hits E x ≤ (L:ℝ)
  · simpa only [limited, if_pos h] using (show (∑ k, hit E (slot x k)) ≤ (L:ℝ) from h)
  · simp [limited, h]

/-- At most L slots can be counted, and each slot has the same expectation. -/
private theorem distinguished (E : (ι → ℕ) → Prop) (L : ℕ) :
    (𝔼 x : Items ι (Option D), limited E L x none) ≤ (L:ℝ)/(Fintype.card D+1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ k : Option D, (𝔼 x : Items ι (Option D), limited E L x k) := by
      rw [sum_congr rfl (fun k _ => exchange E L none k), sum_const,
        nsmul_eq_mul, card_univ, Fintype.card_option, Nat.cast_add, Nat.cast_one, mul_comm]
    _ = 𝔼 x : Items ι (Option D), ∑ k, limited E L x k := by rw [expect_sum_comm]
    _ ≤ _ := expect_le univ_nonempty fun x _ => budget E L x

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
private theorem extra_bound (E : (ι → ℕ) → Prop) (L : ℕ) (v : Items ι D) (z : ι → Seed)
    (hv : (univ.filter fun d => E (slot v d)).card < L) :
    hits E (extra v z) ≤ (L:ℝ) := by
  have hc : hits E v = ((univ.filter fun d => E (slot v d)).card:ℝ) := by
    unfold hits hit
    exact sum_boole _ _
  have hh : hit E (slot (extra v z) none) ≤ 1 := by unfold hit; split <;> norm_num
  rw [hits, Fintype.sum_option]
  change hit E (slot (extra v z) none) + hits E v ≤ (L:ℝ)
  have hcard : ((univ.filter fun d => E (slot v d)).card:ℝ) + 1 ≤ L := by
    exact_mod_cast Nat.succ_le_iff.mpr hv
  linarith only [hh, hc, hcard]

private def test (E : (ι → ℕ) → Prop) (u : ι → Label) (z : ι → Seed) : ℝ :=
  hit E (fun i => code (u i) (z i))

/-- The selected density depends only on the latent word, so the test
event can be evaluated on fresh seeds without changing the mean. -/
private theorem refresh (E : (ι → ℕ) → Prop) (F : (ι → Letter) → ℝ)
    (hF : dep (tag (Prod.fst : Letter → Label)) F) :
    (𝔼 x, F x * hit E (tag lbl x)) =
      (𝔼 x, F x * (𝔼 z, test E (tag Prod.fst x) z)) := by
  rw [unpack (X:=Label) (Y:=Seed), unpack (X:=Label) (Y:=Seed)]
  refine expect_congr rfl fun u _ => ?_
  let w := fun (z : ι → Seed) (i : ι) => (u i,z i)
  let z₀ := Classical.arbitrary (ι → Seed)
  have heq (z : ι → Seed) : F (w z) = F (w z₀) := hF _ _ rfl
  change (𝔼 z, F (w z) * test E u z) =
    (𝔼 z, F (w z) * (𝔼 y, test E u y))
  simp only [heq, ← mul_expect, Fintype.expect_const]

end SlotStep

/-- A prefix whose items each have fewer than L slots in E has small
joint mass with an independent test of E sharing its latent word. -/
theorem slot_bound (E : (ι → ℕ) → Prop) (L : ℕ) (T : Finset (Items ι D))
    (F : (ι → Letter) → ℝ) (hf : law T lat (tag (Prod.fst : Letter → Label)) F)
    (hrare : ∀ v ∈ T, (univ.filter fun d => E (slot v d)).card < L) :
    (𝔼 x, F x * (if E (tag lbl x) then (1:ℝ) else 0)) ≤ (L:ℝ)/(Fintype.card D + 1) := by
  calc
    _ = (𝔼 x, F x * (𝔼 z, test E (tag Prod.fst x) z)) := refresh E F hf.2.1
    _ ≤ 𝔼 v : Items ι D, 𝔼 z, limited E L (extra v z) none := by
      rw [hf.2.2 (fun u => 𝔼 z, test E u z)]
      refine expect_le_expect fun v _ => ?_
      by_cases hv : v ∈ T
      · rw [if_pos hv]
        refine expect_le_expect fun z _ => ?_
        rw [limited, if_pos (extra_bound E L v z (hrare v hv))]
        exact le_rfl
      · rw [if_neg hv]
        refine expect_nonneg fun z _ => ?_
        unfold limited hit
        split_ifs <;> norm_num
    _ = 𝔼 x : Items ι (Option D), limited E L x none :=
      (add_slot (fun x : Items ι (Option D) => limited E L x none)).symm
    _ ≤ _ := distinguished E L

end
end PriceMatch

end

/-! ## Alphabet -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

theorem channel_range (j : Label) (z : Seed) : code j z ≤ j.val ∨ code j z = 10 := by
  by_cases hz : z.2 = 0
  · rw [code, if_pos hz]
    by_cases h : z.1 < j
    · rw [if_pos h]
      exact Or.inl (Nat.le_of_lt h)
    · rw [if_neg h]
      exact Or.inr rfl
  · rw [code, if_neg hz]
    exact Or.inl le_rfl

namespace Alphabet

variable {A B : Type} [Fintype A] [Fintype B]

private theorem second (F : A × B → ℝ) :
    (𝔼 p, F p) = (𝔼 b, 𝔼 a, F (a,b)) := by
  calc
    _ = 𝔼 a, 𝔼 b, F (a,b) := expect_product univ univ F
    _ = _ := expect_comm univ univ (fun a b => F (a,b))

private theorem letter (F : Letter → ℝ) :
    (𝔼 p, F p) = (𝔼 n : Fin 1000000, 𝔼 a : Label, 𝔼 j : Label, F (j,a,n)) :=
  (second F).trans (second (fun z : Seed => 𝔼 j : Label, F (j,z)))

private theorem atom [DecidableEq A] (x : A) :
    (𝔼 a : A, if a = x then (1:ℝ) else 0) = 1 / (Fintype.card A : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sum_ite_eq', mem_univ, if_true]

private theorem cap_point (j a l : Label) (n : Fin 1000000) :
    (if lbl (j,l,n) = a.val then (1:ℝ) else 0) ≤
      if n = 0 then (if l = a then 1 else 0) else (if j = a then 1 else 0) := by
  by_cases hn : n = 0
  · rw [if_pos hn]
    by_cases h : l < j
    · simp [lbl, code, hn, h, Fin.val_inj]
    · have h10 : 10 ≠ a.val := Nat.ne_of_gt a.isLt
      simp only [lbl, code, if_pos hn, if_neg h, if_neg h10]
      split <;> norm_num
  · simp [lbl, code, hn, Fin.val_inj]

private theorem zero_point (j l : Label) (n : Fin 1000000) :
    (if lbl (j,l,n) = 10 then (1:ℝ) else 0) ≤ if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · rw [if_pos hn]
    split <;> norm_num
  · have h10 : j.val ≠ 10 := Nat.ne_of_lt j.isLt
    simp [lbl, code, hn, h10]

end Alphabet

open Alphabet in
theorem channel_cap (a : Label) :
    (𝔼 w : Letter, if lbl w = a.val then (1:ℝ) else 0) ≤ 1/10 := by
  rw [letter]
  refine expect_le univ_nonempty fun n _ => ?_
  calc
    _ ≤ 𝔼 l : Label, 𝔼 j : Label,
        (if n = 0 then (if l = a then (1:ℝ) else 0) else (if j = a then 1 else 0)) :=
      expect_le_expect fun l _ => expect_le_expect fun j _ => cap_point j a l n
    _ = 1/10 := by
      by_cases hn : n = 0
      · simp only [if_pos hn, Fintype.expect_const, atom, Label, Fintype.card_fin, Nat.cast_ofNat]
      · simp only [if_neg hn, Fintype.expect_const, atom, Label, Fintype.card_fin, Nat.cast_ofNat]

open Alphabet in
theorem channel_zero : (𝔼 w : Letter, if lbl w = 10 then (1:ℝ) else 0) ≤ tolerance := by
  rw [letter]
  calc
    _ ≤ 𝔼 n : Fin 1000000, (if n = 0 then (1:ℝ) else 0) :=
      expect_le_expect fun n _ => expect_le univ_nonempty fun l _ =>
        expect_le univ_nonempty fun j _ => zero_point j l n
    _ = tolerance := by simp only [atom, tolerance, Fintype.card_fin, Nat.cast_ofNat]

namespace Alphabet

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- Masking a single seed removes exactly its slice divided by the seed count. -/
private theorem mask_mean (z : B) (F : A × B → ℝ) :
    (𝔼 w : A × B, if w.2 = z then 0 else F w) =
      (𝔼 w, F w) - (1 / (Fintype.card B : ℝ)) * (𝔼 a, F (a,z)) := by
  rw [second, second F, ← atom z, expect_mul, ← expect_sub_distrib]
  refine expect_congr rfl fun b _ => ?_
  by_cases hb : b = z
  · subst b
    simp
  · simp [hb]

omit [DecidableEq B] in
private theorem dep_slice [Nonempty B] (z : B) (F : A × B → ℝ)
    (hF : dep Prod.fst F) :
    (𝔼 a, F (a,z)) = 𝔼 w, F w := by
  rw [second F]
  calc
    _ = 𝔼 _b : B, 𝔼 a, F (a,z) := (Fintype.expect_const _).symm
    _ = _ := expect_congr rfl fun b _ => expect_congr rfl fun a _ => hF (a,z) (a,b) rfl

/-- An entire slice where the second variable is constant contributes nothing
to the mixed moment. Apply Cauchy–Schwarz after deleting that slice. -/
private theorem strict_bound [Nonempty B] (z : B) (f g : A × B → ℝ) (u : ℝ)
    (hf : dep Prod.fst f) (h0 : (𝔼 w, f w) = 0) (hg : ∀ a, g (a,z) = u) :
    (𝔼 w, f w * g w)^2 ≤
      (1 - 1 / (Fintype.card B : ℝ)) * (𝔼 w, f w ^ 2) * (𝔼 w, g w ^ 2) := by
  let F : A × B → ℝ := fun w => if w.2 = z then 0 else f w
  have hm : (𝔼 w, F w * g w) = 𝔼 w, f w * g w := by
    calc
      _ = 𝔼 w : A × B, (if w.2 = z then 0 else f w * g w) := by
        refine expect_congr rfl fun w _ => ?_
        simp only [F, ite_mul, zero_mul]
      _ = _ := by
        rw [mask_mean z (fun w => f w * g w)]
        simp only [hg, ← expect_mul, dep_slice z f hf, h0, zero_mul, mul_zero, sub_zero]
  have h2 : (𝔼 w, F w ^ 2) = (1 - 1 / (Fintype.card B : ℝ)) * (𝔼 w, f w ^ 2) := by
    have hs : dep Prod.fst (fun w => f w ^ 2) :=
      fun x y h => congrArg (· ^ 2) (hf x y h)
    calc
      _ = 𝔼 w : A × B, (if w.2 = z then 0 else f w ^ 2) := by
        refine expect_congr rfl fun w _ => ?_
        by_cases hw : w.2 = z <;> simp [F, hw]
      _ = _ := by
        rw [mask_mean z (fun w => f w ^ 2), dep_slice z _ hs, sub_mul, one_mul]
  rw [← hm, ← h2]
  exact expect_mul_sq_le_sq_mul_sq univ F g

private def wildcard : Seed := (9,0)

private theorem wildcard_label (j : Label) : lbl (j,wildcard) = 10 := by
  have h9 : ¬ (9 : Label) < j := by
    change ¬ (9 : ℕ) < j.val
    have hj : j.val < 10 := j.isLt
    omega
  simp [lbl, code, wildcard, h9]

end Alphabet

open Alphabet in
theorem channel_corr : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ corr (Prod.fst : Letter → Label) lbl r := by
  let r : ℝ := 1 - 1 / 20000000
  have hr : 1 - 1 / (Fintype.card Seed : ℝ) ≤ r^2 := by
    norm_num [r, Seed, Label, Fintype.card_prod]
  refine ⟨r, by norm_num [r], by norm_num [r], ?_⟩
  intro f g hf hg h0 _
  have hx (a : Label) : g (a,wildcard) = g (0,wildcard) :=
    hg _ _ ((wildcard_label a).trans (wildcard_label 0).symm)
  exact (strict_bound wildcard f g _ hf h0 hx).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr (expect_nonneg fun _ _ => sq_nonneg _))
      (expect_nonneg fun _ _ => sq_nonneg _))

end
end PriceMatch

end

/-! ## Scarcity -/

section

open Finset
open scoped Classical BigOperators
namespace PriceMatch
noncomputable section

variable {ι W A B : Type} [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

variable {D : Type} [Fintype D] [DecidableEq D]
  {d₀ : D} {price : Items ι D → ℕ} {i : ι}

/-- The slot-pair obstruction holds for every price order. -/
theorem rare_trade (R : Trade d₀ price i) (a : Label) (L : ℕ)
    (c : ℝ) (hcross : Crosses Letter Prod.fst lbl tolerance c)
    (hD : (L:ℝ)/(Fintype.card D + 1) < c) : mass (scarce R a L) ≤ tolerance := by
  let T := scarce R a L
  let t (v : Items ι D) : ℤ := price v
  have sale (v) (hv : v ∈ T) :
      v ∈ R.sold ∧ slot (R.buys v) d₀ i ≤ a.val ∧ (active R a v).card < L := by
    obtain ⟨le,small⟩ := (mem_filter.mp hv).2
    rw [buyerAt] at le
    split at le
    · exact ⟨by assumption,le,small⟩
    · have h := a.isLt
      omega
  have represented (v : Items ι D) : ∃ d : D,
      v ∈ T → slot v d = slot (R.buys v) d₀ := by
    by_cases h : v ∈ T
    · obtain ⟨d,hd⟩ := (R.sale v (sale v h).1).1
      exact ⟨d,fun _ => hd⟩
    · exact ⟨d₀,fun hv => (h hv).elim⟩
  choose select hs using represented
  let z (v : Items ι D) (j : ι) : Letter := ((v j).1, (v j).2 (select v))
  have ok (v : Items ι D) (hv : v ∈ T) : (tag lbl ∘ z) v = slot (R.buys v) d₀ := hs v hv
  have lawsA (S : Finset (Items ι D)) (_ : S ⊆ T) :
      ∃ f, law S (tag Prod.fst ∘ z) (tag (Prod.fst : Letter → Label)) f :=
    law_exists S _ lat _ lat_copies id (Set.injOn_id _) (fun _ _ => rfl)
  have lawsB (S : Finset (Items ι D)) (sub : S ⊆ T) :
      ∃ g, law S (tag lbl ∘ z) (tag lbl) g :=
    law_exists S _ _ _ (slot_copies d₀) R.buys
      (R.inj.mono fun v hv => (sale v (sub hv)).1) (fun v hv => ok v (sub hv))
  by_contra! hmass
  obtain ⟨v,_,F,G,hF,hG,hbound⟩ := hcross T z t hmass.le lawsA lawsB
  let E (b : ι → ℕ) := price v < R.cut b ∧ b i ≤ a.val
  let : DecidablePred E := fun b => Classical.propDecidable (E b)
  have large (x : ι → Letter) :
      G x ≤ (if E (tag lbl x) then (1:ℝ) else 0) := by
    by_cases h : 0 < G x
    · obtain ⟨w,hw,eq⟩ := law_supp hG x h
      obtain ⟨hwT,hwv⟩ := mem_filter.mp hw
      have hp : price v ≤ price w := by
        change -(price w : ℤ) ≤ -(price v : ℤ) at hwv
        exact_mod_cast neg_le_neg_iff.mp hwv
      have hit : E (tag lbl x) := by
        rw [← eq,ok w hwT]
        exact ⟨lt_of_le_of_lt hp (R.sale w (sale w hwT).1).2,(sale w hwT).2.1⟩
      rw [if_pos hit]
      exact (hG.1 x).2
    · exact (le_of_not_gt h).trans (by split <;> norm_num)
  have rare (y) (hy : y ∈ past T t v) :
      (univ.filter fun d => E (slot y d)).card < L := by
    obtain ⟨hyT,hyv⟩ := mem_filter.mp hy
    have hp : price y ≤ price v := by
      change (price y : ℤ) ≤ price v at hyv
      exact_mod_cast hyv
    refine lt_of_le_of_lt (card_le_card ?_) (sale y hyT).2.2
    intro d hd
    obtain ⟨h1,h2⟩ := (mem_filter.mp hd).2
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt hp h1,h2⟩
  have hu := slot_bound E L (past T t v) F hF rare
  apply hD.not_ge
  refine hbound.trans (le_trans ?_ hu)
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (large x) (hF.1 x).1

end
end PriceMatch

end

/-! ## Approx -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
variable {d₀ : D} {price : Items ι D → ℕ} {i : ι}

namespace ProxyBound

private def miss (R : Trade d₀ price i) (a : Label) (v : Items ι D) : ℝ :=
  ∏ d ∈ active R a v, (1 - retain (lat v i) (slot v d i))

private theorem estimate_eq (R : Trade d₀ price i) (a : Label) (v : Items ι D) :
    estimate R a v = 1 - miss R a v := by
  rw [estimate, miss, active, prod_filter]
  refine congrArg ((1 : ℝ) - ·) (prod_congr rfl fun d _ => ?_)
  by_cases hp : price v < R.cut (slot v d)
  · by_cases ht : slot v d i ≤ a.val <;> simp [hp, thin, ht]
  · simp [hp]

private theorem retain_factor (j : Label) (x : ℕ) :
    0 ≤ 1 - retain j x ∧ 1 - retain j x ≤ 1 - 1/10000000 := by
  unfold retain
  split <;> norm_num

private theorem miss_bound (R : Trade d₀ price i) (a : Label) (v : Items ι D) :
    0 ≤ miss R a v ∧ miss R a v ≤ (1 - 1/10000000 : ℝ)^(active R a v).card := by
  unfold miss
  refine ⟨prod_nonneg fun d _ => (retain_factor _ _).1, ?_⟩
  rw [← prod_const]
  exact prod_le_prod (fun d _ => (retain_factor _ _).1) (fun d _ => (retain_factor _ _).2)

/-- Even one qualifying slot forces an actual sale at or below the threshold. -/
private theorem no_active (R : Trade d₀ price i) (a : Label) (v : Items ι D)
    (h : ¬ buyerAt R v ≤ a.val) : active R a v = ∅ := by
  apply eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨_, hp, ht⟩ := mem_filter.mp hd
  obtain ⟨hsold, hbest⟩ := R.best v (slot v d) ⟨d, rfl⟩ hp
  apply h
  rw [buyerAt, if_pos hsold]
  exact le_trans hbest ht

private theorem small_miss (R : Trade d₀ price i) (a : Label) (v : Items ι D)
    (L : ℕ) (hL : (1 - 1/10000000 : ℝ)^L ≤ tolerance) (h : buyerAt R v ≤ a.val) :
    |miss R a v| ≤ tolerance + (if v ∈ scarce R a L then 1 else 0) := by
  obtain ⟨h0, hu⟩ := miss_bound R a v
  rw [abs_of_nonneg h0]
  have hq : (0:ℝ) ≤ 1 - 1/10000000 := by norm_num
  have hq' : (1:ℝ) - 1/10000000 ≤ 1 := by norm_num
  apply hu.trans
  by_cases hs : v ∈ scarce R a L
  · rw [if_pos hs]
    exact (pow_le_one₀ hq hq').trans (le_add_of_nonneg_left (by norm_num [tolerance]))
  · rw [if_neg hs, add_zero]
    have hn : L ≤ (active R a v).card := le_of_not_gt fun hlt =>
      hs (mem_filter.mpr ⟨mem_univ _, h, hlt⟩)
    exact (pow_le_pow_of_le_one hq hq' hn).trans hL

private theorem pointwise (R : Trade d₀ price i) (a j : Label) (v : Items ι D)
    (L : ℕ) (hL : (1 - 1/10000000 : ℝ)^L ≤ tolerance) :
    |(if buyerAt R v ≤ a.val ∧ lat v i = j then (1:ℝ) else 0) -
      (if lat v i = j then estimate R a v else 0)| ≤
        tolerance + (if v ∈ scarce R a L then 1 else 0) := by
  have hn : (0:ℝ) ≤ tolerance + (if v ∈ scarce R a L then 1 else 0) := by
    unfold tolerance
    split <;> norm_num
  by_cases hj : lat v i = j
  · rw [if_pos hj, estimate_eq]
    by_cases h : buyerAt R v ≤ a.val
    · rw [if_pos ⟨h, hj⟩, sub_sub_cancel]
      exact small_miss R a v L hL h
    · rw [if_neg (fun k => h k.1), miss, no_active R a v h, prod_empty,
        sub_self, sub_self, abs_zero]
      exact hn
  · rw [if_neg hj, if_neg (fun k => hj k.2), sub_self, abs_zero]
    exact hn

private theorem mean_indicator {U : Type} [Fintype U] [DecidableEq U] (S : Finset U) :
    (𝔼 x, if x ∈ S then (1 : ℝ) else 0) = mass S := by
  simp [mass, Fintype.expect_eq_sum_div_card]

end ProxyBound

open ProxyBound in
/-- Scarce items contribute at most their own mass. Every other item incurs
at most the prescribed tolerance, uniformly in the latent label. -/
theorem proxy_close (R : Trade d₀ price i) (a j : Label) (L : ℕ)
    (hL : (1 - 1/10000000 : ℝ)^L ≤ tolerance)
    (hs : mass (scarce R a L) ≤ tolerance) :
    |cum R a j - proxy R a j| ≤ 2*tolerance := by
  rw [cum, proxy, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 v, (tolerance + (if v ∈ scarce R a L then (1:ℝ) else 0)) :=
      expect_le_expect fun v _ => pointwise R a j v L hL
    _ = tolerance + mass (scarce R a L) := by
      rw [expect_add_distrib, Fintype.expect_const, mean_indicator]
    _ ≤ 2 * tolerance := by rw [two_mul]; exact add_le_add le_rfl hs

end
end PriceMatch

end

/-! ## Balance -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

/-- Count a constant function away from a single special argument. -/
private lemma balanceSumExcept {X : Type} [Fintype X] (x : X) (f : X → ℝ)
    (c : ℝ) (hf : ∀ t, t ≠ x → f t = c) :
    (∑ t, f t) = f x + ((Fintype.card X - 1 : ℕ) : ℝ) * c := by
  rw [← add_sum_erase univ f (mem_univ x)]
  congr 1
  calc
    _ = ∑ _t ∈ univ.erase x, c :=
      sum_congr rfl fun t ht => hf t (mem_erase.mp ht).1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ x), card_univ]

/-- Collect all nonzero second components of the seed at the distinguished label. -/
private lemma balanceSeedCount {X : Type} [Fintype X] (x : X)
    (hc : Fintype.card X = 1000000) (j : Label) (F : Label × X → ℝ) (c : ℝ)
    (h : ∀ (l : Label) (t : X), t ≠ x → F (l, t) = c) :
    (𝔼 r, F r) =
      (1 / 10000000 : ℝ) * ∑ l : Label, (F (l, x) + if l = j then 9999990 * c else 0) := by
  have he (l : Label) : (∑ t : X, F (l, t)) = F (l, x) + 999999 * c := by
    rw [balanceSumExcept x (fun t => F (l, t)) c (h l), hc]
    norm_num
  have hs : (∑ r, F r) =
      ∑ l : Label, (F (l, x) + if l = j then 9999990 * c else 0) := by
    rw [Fintype.sum_prod_type]
    simp_rw [he]
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, if_true]
    push_cast
    ring
  rw [Fintype.expect_eq_sum_div_card, hs, Fintype.card_prod, Fintype.card_fin, hc]
  push_cast
  ring

/-- A retained seed has the same weighted law for every latent label above a. -/
private lemma balanceSeed (a j : Label) (hj : a ≤ j) (u : ℕ → ℝ) :
    (𝔼 r : Seed, thin a j (code j r) * u (code j r)) =
      (1 / 10000000 : ℝ) * ∑ l : Label with l ≤ a, u l.val := by
  let F (r : Seed) := thin a j (code j r) * u (code j r)
  let c := thin a j j.val * u j.val
  have h (l : Label) (t : Fin 1000000) (ht : t ≠ 0) : F (l, t) = c := by
    simp only [F, c, code, if_neg ht]
  refine Eq.trans (balanceSeedCount (0 : Fin 1000000) (Fintype.card_fin _) j F c h) ?_
  congr 1
  · rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    have hcode : code j (l, 0) = if l < j then l.val else 10 := if_pos rfl
    have hz : thin a j 10 = 0 := if_neg (Nat.not_le.mpr a.isLt)
    unfold F
    rw [hcode]
    rcases lt_trichotomy l j with hlt | he | hgt
    · have hne : j.val ≠ l.val := (show l.val < j.val from hlt).ne.symm
      rw [if_pos hlt, if_neg hlt.ne, add_zero]
      by_cases hl : l ≤ a
      · rw [if_pos hl, thin, if_pos (show l.val ≤ a.val from hl), retain, if_neg hne, one_mul]
      · rw [if_neg hl, thin, if_neg (show ¬ l.val ≤ a.val from hl), zero_mul]
    · subst l
      rw [if_neg (lt_irrefl j), hz, zero_mul, zero_add, if_pos rfl]
      by_cases hl : j ≤ a
      · rw [if_pos hl]
        unfold c thin retain
        rw [if_pos (show j.val ≤ a.val from hl), if_pos rfl]
        ring
      · rw [if_neg hl]
        unfold c thin
        rw [if_neg (show ¬ j.val ≤ a.val from hl), zero_mul, mul_zero]
    · rw [if_neg hgt.not_gt, hz, zero_mul, if_neg hgt.ne.symm,
        if_neg (not_le.mpr (hj.trans_lt hgt)), add_zero]
/-- Integrate a single observed slot, keeping an arbitrary test of all the
other observed values. The one-slot identity makes this independent of j. -/
private lemma balanceSlots {D : Type} [Fintype D] (I : Finset D)
    (a j k : Label) (hj : a ≤ j) (hk : a ≤ k) (u : (↥I → ℕ) → ℝ) :
    (𝔼 q : D → Seed, testProd I a (j, q) * u (observable I (j, q))) =
      𝔼 q : D → Seed, testProd I a (k, q) * u (observable I (k, q)) := by
  induction I using Finset.induction_on with
  | empty =>
    refine expect_congr rfl fun q _ => ?_
    have he : observable (∅ : Finset D) (j, q) = observable ∅ (k, q) := by
      funext d
      exact (notMem_empty _ d.property).elim
    simp only [testProd, prod_empty, he]
  | @insert i I hi ih =>
    let joinVal (x : ℕ) (g : ↥I → ℕ) (d : ↥(insert i I : Finset D)) :=
      if hd : d.val = i then x else g ⟨d.val, (mem_insert.mp d.property).resolve_left hd⟩
    have ht (l : Label) (q : D → Seed) (r : Seed) :
        testProd (insert i I) a (l, Function.update q i r) =
          thin a l (code l r) * testProd I a (l, q) := by
      simp only [testProd, prod_insert hi, Function.update_self]
      congr 1
      refine prod_congr rfl fun d hd => ?_
      have hdi : d ≠ i := fun h => hi (h ▸ hd)
      rw [Function.update_of_ne hdi]
    have ho (l : Label) (q : D → Seed) (r : Seed) :
        observable (insert i I) (l, Function.update q i r) =
          joinVal (code l r) (observable I (l, q)) := by
      funext d
      by_cases hd : d.val = i
      · simp only [observable, joinVal, dif_pos hd, hd, Function.update_self]
      · simp only [observable, joinVal, dif_neg hd, Function.update_of_ne hd]
    have avg (l : Label) (hl : a ≤ l) :
        (𝔼 q : D → Seed, testProd (insert i I) a (l, q) * u (observable (insert i I) (l, q))) =
          (1 / 10000000 : ℝ) * ∑ x : Label with x ≤ a, 𝔼 q : D → Seed,
            testProd I a (l, q) * u (joinVal x.val (observable I (l, q))) := by
      rw [← avg_update i, ← Finset.expect_sum_comm, Finset.mul_expect]
      refine expect_congr rfl fun q _ => ?_
      let f (x : ℕ) := testProd I a (l, q) * u (joinVal x (observable I (l, q)))
      refine Eq.trans ?_ (balanceSeed a l hl f)
      refine expect_congr rfl fun r _ => ?_
      rw [ht, ho, mul_assoc]
    rw [avg j hj, avg k hk]
    congr 1
    exact sum_congr rfl fun x _ => ih (fun g => u (joinVal x.val g))

/-- Select one latent label and average the seeds over that row. -/
private lemma balanceSelect {D : Type} [Fintype D] (I : Finset D)
    (a t : Label) (u : (↥I → ℕ) → ℝ) :
    (𝔼 w : Row D, (if w.1 = t then testProd I a w else 0) * u (observable I w)) =
      (𝔼 q : D → Seed, testProd I a (t, q) * u (observable I (t, q))) /
        (Fintype.card Label : ℝ) := by
  let F (w : Row D) := (if w.1 = t then testProd I a w else 0) * u (observable I w)
  let G (l : Label) := 𝔼 q : D → Seed, testProd I a (l, q) * u (observable I (l, q))
  calc
    _ = 𝔼 l : Label, 𝔼 q : D → Seed, F (l, q) := expect_product univ univ F
    _ = 𝔼 l : Label, if l = t then G l else 0 := by
      refine expect_congr rfl fun l _ => ?_
      by_cases h : l = t
      · simp only [F, G, if_pos h]
      · simp only [F, if_neg h, zero_mul, expect_const_zero]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, sum_ite_eq', if_pos (mem_univ t)]

theorem thin_balance {D : Type} [Fintype D] (I : Finset D) (a j k : Label)
    (hj : a ≤ j) (hk : a ≤ k) (u : (↥I → ℕ) → ℝ) :
    (𝔼 w : Row D, ((if w.1 = j then testProd I a w else 0) -
      (if w.1 = k then testProd I a w else 0)) * u (observable I w)) = 0 := by
  simp_rw [sub_mul]
  rw [expect_sub_distrib, balanceSelect I a j u, balanceSelect I a k u,
    balanceSlots I a j k hj hk u, sub_self]

end
end PriceMatch

end

/-! ## Bessel -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

section
variable {V ι : Type} [Fintype ι]

private lemma prefixLinear (s : Finset V) (A : V → ℝ) (Z : ι → V → ℝ) (c : ι → ℝ) :
    (𝔼 v ∈ s, A v * ∑ i, c i * Z i v) = ∑ i, c i * (𝔼 v ∈ s, A v * Z i v) := by
  simp_rw [Finset.mul_sum, Finset.expect_sum_comm, Finset.mul_expect]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.expect_congr rfl fun v _ => mul_left_comm _ _ _

/-- Bessel's bound on a finite sample with orthogonal functions of norm at most one. -/
private lemma prefixFixed (s : Finset V) (hs : s.Nonempty)
    (Z : ι → V → ℝ) (hz : ∀ i v, v ∈ s → |Z i v| ≤ 1)
    (hort : ∀ i j, i ≠ j → (𝔼 v ∈ s, Z i v * Z j v) = 0)
    (A : V → ℝ) (ha : ∀ v ∈ s, |A v| ≤ 1) :
    (∑ i, (𝔼 v ∈ s, A v * Z i v) ^ 2) ≤ 1 := by
  let c (i : ι) := 𝔼 v ∈ s, A v * Z i v
  let W (v : V) := ∑ i, c i * Z i v
  have hsum : (𝔼 v ∈ s, A v * W v) = ∑ i, (c i)^2 := by
    rw [prefixLinear s A Z c]
    simp only [c, pow_two]
  have hdiag (i : ι) : (𝔼 v ∈ s, W v * Z i v) = c i * (𝔼 v ∈ s, Z i v * Z i v) := by
    simp_rw [mul_comm (W _) (Z i _)]
    rw [prefixLinear s (Z i) Z c, sum_eq_single_of_mem i (mem_univ i)]
    intro j _ hji
    rw [hort i j (Ne.symm hji), mul_zero]
  have hnorm : (𝔼 v ∈ s, W v * W v) ≤ ∑ i, (c i)^2 := by
    rw [prefixLinear s W Z c]
    refine Finset.sum_le_sum fun i _ => ?_
    have hzi : (𝔼 v ∈ s, Z i v * Z i v) ≤ 1 :=
      Finset.expect_le hs fun v hv => by
        rw [← pow_two, sq_le_one_iff_abs_le_one]
        exact hz i v hv
    rw [hdiag, ← mul_assoc, ← pow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) hzi
  have hpoint : (𝔼 v ∈ s, 2 * (A v * W v)) ≤ (𝔼 v ∈ s, (1 + W v * W v)) := by
    apply Finset.expect_le_expect
    intro v hv
    nlinarith only [sq_nonneg (A v - W v), (sq_le_one_iff_abs_le_one _).mpr (ha v hv)]
  rw [← Finset.mul_expect, hsum, Finset.expect_add_distrib, Finset.expect_const hs] at hpoint
  change (∑ i, (c i)^2) ≤ 1
  linarith only [hnorm, hpoint]

/-- Prefixes in a common bucket differ on at most a 1/J fraction of the cell. -/
private lemma prefixNear (s : Finset V) (hs : s.Nonempty)
    (price : V → ℕ) (Z : V → ℝ) (hz : ∀ v ∈ s, |Z v| ≤ 1)
    (J : ℕ) (hj : 0 < J) (a b : ℕ) (hab : a ≤ b)
    (hb : J * (s.filter fun v => price v < a).card / s.card =
          J * (s.filter fun v => price v < b).card / s.card) :
    |(𝔼 v ∈ s, if price v < b then Z v else 0) -
     (𝔼 v ∈ s, if price v < a then Z v else 0)| ≤ 1 / (J : ℝ) := by
  let S := s.filter fun v => price v < a
  let T := s.filter fun v => price v < b
  have hm : 0 < s.card := card_pos.mpr hs
  have hsub : S ⊆ T := by
    intro v hv
    obtain ⟨hvs, hvp⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvs, hvp.trans_le hab⟩
  have hcard : (T \ S).card * J ≤ s.card := by
    rw [mul_comm, card_sdiff_of_subset hsub, Nat.mul_sub]
    change J * S.card / s.card = J * T.card / s.card at hb
    have hu := @Nat.lt_div_mul_add (J * T.card) s.card hm
    rw [← hb] at hu
    have hl := Nat.div_mul_le_self (J * S.card) s.card
    omega
  have hsum : |∑ v ∈ T \ S, Z v| ≤ ((T \ S).card : ℝ) := by
    calc
      _ ≤ ∑ v ∈ T \ S, |Z v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ T \ S, (1 : ℝ) := Finset.sum_le_sum fun v hv =>
        hz v (mem_filter.mp (mem_sdiff.mp hv).1).1
      _ = _ := by simp
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    ← Finset.sum_filter, ← Finset.sum_filter, ← sub_div, ← Finset.sum_sdiff_eq_sub hsub,
    abs_div, abs_of_nonneg (show 0 ≤ (s.card : ℝ) from Nat.cast_nonneg _)]
  apply (div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hj)).mpr
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg J)).trans (by exact_mod_cast hcard)

/-- Each coordinate may choose any of the J+1 columns. -/
private lemma prefixGrid [Nonempty ι] (J : ℕ) (hj : 0 < J)
    (hn : J^2*(J+1) ≤ Fintype.card ι)
    (g : ℕ → ι → ℝ) (hg : ∀ j, (∑ i, g j i ^ 2) ≤ 1)
    (b : ι → ℕ) (hb : ∀ i, b i < J+1) :
    (𝔼 i, |g (b i) i|) ≤ 1 / (J : ℝ) := by
  have hsq : (∑ i, g (b i) i ^ 2) ≤ (J : ℝ) + 1 := by
    calc
      _ ≤ ∑ i, ∑ j ∈ range (J+1), g j i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg (g j i)) (mem_range.mpr (hb i))
      _ = ∑ j ∈ range (J+1), ∑ i, g j i ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j ∈ range (J+1), (1 : ℝ) := Finset.sum_le_sum fun j _ => hg j
      _ = _ := by simp
  have hbound : (J : ℝ)^2 * (∑ i, g (b i) i ^ 2) ≤ (Fintype.card ι : ℝ) :=
    (mul_le_mul_of_nonneg_left hsq (sq_nonneg (J : ℝ))).trans (by exact_mod_cast hn)
  have he : 2 * (J : ℝ) * (∑ i, |g (b i) i|) ≤
      (Fintype.card ι : ℝ) + (J : ℝ)^2 * (∑ i, g (b i) i ^ 2) := by
    calc
      _ = ∑ i, 2 * (J : ℝ) * |g (b i) i| := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (1 + (J : ℝ)^2 * g (b i) i ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := sq_nonneg (1 - (J : ℝ) * |g (b i) i|)
        rw [sub_sq, mul_pow, sq_abs] at h
        linarith only [h]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  rw [Fintype.expect_eq_sum_div_card]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hj)).mpr
  linarith only [hbound, he]

end

/-- Uniformly control the average correlation with coordinate-specific price prefixes. -/
theorem prefixBessel {V ι : Type} [Fintype ι] [Nonempty ι] (s : Finset V) (hs : s.Nonempty)
    (price : V → ℕ) (hinj : Function.Injective price) (Z : ι → V → ℝ)
    (hz : ∀ i v, v ∈ s → |Z i v| ≤ 1)
    (hort : ∀ i j, i ≠ j → (𝔼 v ∈ s, Z i v * Z j v) = 0)
    (J : ℕ) (hj : 0 < J) (hn : J^2*(J+1) ≤ Fintype.card ι) (cut : ι → ℕ) :
    (𝔼 i, |𝔼 v ∈ s, if price v < cut i then Z i v else 0|) ≤ 2/(J:ℝ) := by
  -- Nestedness of price prefixes suffices, even if some prices coincide.
  have _ := hinj
  let C (a : ℕ) (i : ι) := 𝔼 v ∈ s, if price v < a then Z i v else 0
  have hc (a : ℕ) : (∑ i, C a i ^ 2) ≤ 1 := by
    let A (v : V) : ℝ := if price v < a then 1 else 0
    have ha (v : V) (_hv : v ∈ s) : |A v| ≤ 1 := by
      unfold A
      split <;> norm_num
    simpa only [C, A, ite_mul, one_mul, zero_mul] using prefixFixed s hs Z hz hort A ha
  let b (i : ι) := J * (s.filter fun v => price v < cut i).card / s.card
  have hb (i : ι) : b i < J+1 := by
    apply Nat.lt_succ_of_le
    calc
      b i ≤ J * s.card / s.card :=
        Nat.div_le_div_right (Nat.mul_le_mul_left J (card_filter_le _ _))
      _ = J := Nat.mul_div_cancel J (card_pos.mpr hs)
  let r : ℕ → ι := Function.invFun b
  let g (j : ℕ) := C (cut (r j))
  have hg := prefixGrid J hj hn g (fun j => hc (cut (r j))) b hb
  have hd (i : ι) : |C (cut i) i - g (b i) i| ≤ 1 / (J : ℝ) := by
    have he : b (r (b i)) = b i := Function.invFun_eq ⟨i, rfl⟩
    rcases le_total (cut (r (b i))) (cut i) with h | h
    · exact prefixNear s hs price (Z i) (hz i) J hj _ _ h he
    · rw [abs_sub_comm]
      exact prefixNear s hs price (Z i) (hz i) J hj _ _ h he.symm
  calc
    _ ≤ 𝔼 i, (|g (b i) i| + 1 / (J : ℝ)) := by
      apply Finset.expect_le_expect
      intro i _
      change |C (cut i) i| ≤ _
      have h := abs_sub_abs_le_abs_sub (C (cut i) i) (g (b i) i)
      linarith only [h, hd i]
    _ ≤ 2 / (J : ℝ) := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      exact (add_le_add hg (le_refl (1 / (J : ℝ)))).trans_eq (by ring)

end
end PriceMatch

end

/-! ## Conditional -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

/-- Average first over each observed value, then over the original uniform sample. -/
private theorem prefixTower {X C : Type} [Fintype X] [DecidableEq C] (obs : X → C) (f : X → ℝ) :
    (𝔼 x, 𝔼 y ∈ univ with obs y = obs x, f y) = 𝔼 x, f x := by
  let g (x : X) := 𝔼 y ∈ univ with obs y = obs x, f y
  have hm : ∀ x ∈ (univ : Finset X), obs x ∈ univ.image obs :=
    fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine congrArg (fun z : ℝ => z / (Fintype.card X : ℝ)) ?_
  rw [← sum_fiberwise_of_maps_to hm g, ← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ _x ∈ univ.filter (fun x : X => obs x = c), (𝔼 y ∈ univ with obs y = c, f y) := by
      refine sum_congr rfl fun x hx => ?_
      unfold g
      rw [(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_mul_expect]

/-- On each observation cell the distinct centered coordinates are orthogonal. -/
private theorem prefixFiberOrth {ι W C : Type} [Fintype W] [Nonempty W] [Fintype ι]
    [DecidableEq ι] (obs : W → C) (z : W → ℝ)
    (hmean : ∀ u : C → ℝ, (𝔼 w, z w * u (obs w)) = 0)
    (c : ι → C) (i j : ι) (hne : i ≠ j) :
    (𝔼 v : ι → W with obs ∘ v = c, z (v i) * z (v j)) = 0 := by
  let F (v : ι → W) := if obs ∘ v = c then z (v i) * z (v j) else 0
  have h : (𝔼 v, F v) = 0 := by
    rw [← avg_update i]
    refine expect_eq_zero fun v _ => ?_
    let u (b : C) := if Function.update (obs ∘ v) i b = c then z (v j) else 0
    refine Eq.trans ?_ (hmean u)
    refine expect_congr rfl fun w _ => ?_
    simp only [F, u, Function.comp_update, Function.update_self,
      Function.update_of_ne (Ne.symm hne), mul_ite, mul_zero]
  have hsum : (∑ v, F v) = 0 := by
    rw [← Fintype.card_mul_expect, h, mul_zero]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_filter, hsum, zero_div]

/-- Prefix bounds after observing a full word of coordinatewise observations.
The cutoff may depend on every observed coordinate. -/
theorem prefixConditional {ι W C : Type} [Fintype W] [Nonempty W] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (price : (ι → W) → ℕ) (hinj : Function.Injective price)
    (obs : W → C) (z : W → ℝ) (hz : ∀ w, |z w| ≤ 1)
    (hmean : ∀ u : C → ℝ, (𝔼 w, z w * u (obs w)) = 0)
    (J : ℕ) (hj : 0 < J) (hn : J^2*(J+1) ≤ Fintype.card ι)
    (cut : ι → (ι → C) → ℕ) :
    (𝔼 i, |𝔼 v, if price v < cut i (obs ∘ v) then z (v i) else 0|) ≤ 2/(J:ℝ) := by
  let G (v : ι → W) := obs ∘ v
  let cell (x : ι → W) := univ.filter fun v => G v = G x
  let A (i : ι) (v : ι → W) := if price v < cut i (obs ∘ v) then z (v i) else 0
  let B (i : ι) (x : ι → W) := 𝔼 v ∈ cell x, A i v
  change (𝔼 i, |𝔼 v, A i v|) ≤ _
  calc
    _ ≤ 𝔼 i, 𝔼 x, |B i x| := by
      refine expect_le_expect fun i _ => ?_
      have ht : (𝔼 x, B i x) = 𝔼 v, A i v := prefixTower G (A i)
      exact (congrArg abs ht.symm).trans_le (Finset.abs_expect_le univ (B i))
    _ = 𝔼 x, 𝔼 i, |B i x| := Finset.expect_comm _ _ _
    _ ≤ 2/(J:ℝ) := by
      refine Finset.expect_le univ_nonempty fun x _ => ?_
      have hs : (cell x).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have h := prefixBessel (cell x) hs price hinj (fun i v => z (v i))
        (fun _ _ _ => hz _) (prefixFiberOrth obs z hmean (G x)) J hj hn
        (fun i => cut i (G x))
      refine Eq.trans_le ?_ h
      refine expect_congr rfl fun i _ => congrArg abs ?_
      refine expect_congr rfl fun v hv => ?_
      have he : obs ∘ v = G x := (mem_filter.mp hv).2
      unfold A
      rw [he]

end
end PriceMatch

end

/-! ## Term -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

def term {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    {d₀ : D} {price : Items ι D → ℕ} {i : ι} (R : Trade d₀ price i)
    (I : Finset D) (a j : Label) : ℝ :=
  𝔼 v, if lat v i = j then
    (∏ d ∈ I, if price v < R.cut (slot v d) then thin a (lat v i) (slot v d i) else 0)
  else 0
/-- The earliest cutoff can be recovered from the observed slot words. -/
private def termCut {D ι : Type} (I : Finset D) (hI : I.Nonempty)
    (cut : (ι → ℕ) → ℕ) (X : ι → (↥I → ℕ)) : ℕ :=
  I.attach.inf' hI.attach (fun d => cut (fun t => X t d))

private lemma termPrefix {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    {d₀ : D} {price : Items ι D → ℕ} {i : ι} (R : Trade d₀ price i)
    (I : Finset D) (hI : I.Nonempty) (a j : Label) :
    term R I a j = 𝔼 v : Items ι D,
      if price v < termCut I hI R.cut (observable I ∘ v) then
        (if (v i).1 = j then testProd I a (v i) else 0)
      else 0 := by
  unfold term
  refine expect_congr rfl fun v _ => ?_
  have he : price v < termCut I hI R.cut (observable I ∘ v) ↔
      ∀ d ∈ I, price v < R.cut (slot v d) := by
    rw [termCut, Finset.lt_inf'_iff]
    constructor
    · exact fun h d hd => h ⟨d, hd⟩ (mem_attach _ _)
    · exact fun h d _ => h d.val d.property
  rw [Finset.prod_ite_zero]
  by_cases hp : price v < termCut I hI R.cut (observable I ∘ v)
  · rw [if_pos hp, if_pos (he.mp hp)]
    rfl
  · rw [if_neg hp, if_neg (mt he.mpr hp), ite_self]

private lemma termWeight {D : Type} (I : Finset D) (a j : Label) (w : Row D) :
    0 ≤ (if w.1 = j then testProd I a w else 0) ∧
    (if w.1 = j then testProd I a w else 0) ≤ 1 := by
  have ht (x : ℕ) : 0 ≤ thin a w.1 x ∧ thin a w.1 x ≤ 1 := by
    unfold thin retain
    split_ifs <;> norm_num
  by_cases h : w.1 = j
  · rw [if_pos h]
    unfold testProd
    exact ⟨prod_nonneg (fun _ _ => (ht _).1),
      prod_le_one (fun _ _ => (ht _).1) (fun _ _ => (ht _).2)⟩
  · rw [if_neg h]
    exact ⟨le_rfl, zero_le_one⟩

/-- The uniform balance identity is independent of the enumeration used
for the finite type of rows. -/
private lemma termBalance {D : Type} [Fintype D] (I : Finset D) (a j k : Label)
    (hj : a ≤ j) (hk : a ≤ k) (u : (↥I → ℕ) → ℝ) :
    ∀ [Fintype (Row D)], (𝔼 w : Row D, ((if w.1 = j then testProd I a w else 0) -
      (if w.1 = k then testProd I a w else 0)) * u (observable I w)) = 0 := by
  let base : Fintype (Row D) := inferInstance
  have he := thin_balance I a j k hj hk u
  intro inst
  have h : inst = base := Subsingleton.elim _ _
  subst inst
  exact he

theorem term_control {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Nonempty D] (d₀ : D) (price : Items ι D → ℕ) (hinj : Function.Injective price)
    (R : ∀ i, Trade d₀ price i) (I : Finset D) (hI : I.Nonempty) (a j k : Label)
    (hj : a ≤ j) (hk : a ≤ k) (J : ℕ) (hJ : 0 < J) (hn : J^2*(J+1) ≤ Fintype.card ι) :
    (𝔼 i, |term (R i) I a j - term (R i) I a k|) ≤ 2/(J:ℝ) := by
  let z (w : Row D) := (if w.1 = j then testProd I a w else 0) -
    (if w.1 = k then testProd I a w else 0)
  have hz (w : Row D) : |z w| ≤ 1 := by
    obtain ⟨hj0, hj1⟩ := termWeight I a j w
    obtain ⟨hk0, hk1⟩ := termWeight I a k w
    unfold z
    rw [abs_le]
    constructor <;> linarith only [hj0, hj1, hk0, hk1]
  let cut (i : ι) := termCut I hI (R i).cut
  have hm : ∀ u : (↥I → ℕ) → ℝ, (𝔼 w, z w * u (observable I w)) = 0 := by
    intro u
    exact termBalance I a j k hj hk u
  have h := prefixConditional (ι := ι) (W := Row D) (C := ↥I → ℕ)
    price hinj (observable I) z hz hm J hJ hn cut
  refine Eq.trans_le ?_ h
  refine expect_congr rfl fun i _ => congrArg abs ?_
  rw [termPrefix (R i) I hI a j, termPrefix (R i) I hI a k, ← expect_sub_distrib]
  refine expect_congr rfl fun v _ => ?_
  unfold cut z
  split <;> simp only [sub_self]

end
end PriceMatch

end

/-! ## Proxy -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

/-- Average a sum of nonnegative errors once to select a common coordinate. -/
private theorem pm_common_coordinate {X U : Type} [Fintype X] [Nonempty X]
    (S : Finset U) (E : X → U → ℝ) (u : ℝ)
    (hn : ∀ i w, 0 ≤ E i w) (hb : ∀ w ∈ S, (𝔼 i, E i w) ≤ u) :
    ∃ i, ∀ w ∈ S, E i w ≤ S.card * u := by
  have h : (𝔼 i, ∑ w ∈ S, E i w) ≤ S.card * u := by
    rw [expect_sum_comm]
    exact (sum_le_sum hb).trans (by simp)
  obtain ⟨i,_,hi⟩ := exists_le_of_expect_le univ_nonempty h
  exact ⟨i, fun w hw => (single_le_sum (f := E i) (fun v _ => hn i v) hw).trans hi⟩

variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

private theorem pm_one_sub_prod (g : D → ℝ) :
    1 - (∏ d, (1 - g d)) =
      -(∑ I ∈ (univ : Finset (Finset D)).erase ∅, (-1 : ℝ)^I.card * ∏ d ∈ I, g d) := by
  rw [prod_sub (fun _ => (1 : ℝ)) g univ]
  simp only [powerset_univ, prod_const_one, mul_one]
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset D))]
  simp only [card_empty, pow_zero, prod_empty, one_mul]
  ring

variable {d₀ : D} {price : Items ι D → ℕ} {i : ι}

theorem proxy_terms (R : Trade d₀ price i) (a j : Label) :
    proxy R a j =
      -(∑ I ∈ (univ : Finset (Finset D)).erase ∅, (-1 : ℝ)^I.card * term R I a j) := by
  simp only [proxy, term, mul_expect, ← expect_sum_comm, ← expect_neg_distrib]
  refine expect_congr rfl fun v _ => ?_
  by_cases hj : lat v i = j
  · simp only [if_pos hj, estimate, pm_one_sub_prod]
  · simp [hj]

private theorem pm_proxy_diff (R : Trade d₀ price i) (a j k : Label) :
    |proxy R a j - proxy R a k| ≤
      ∑ I ∈ (univ : Finset (Finset D)).erase ∅, |term R I a j - term R I a k| := by
  rw [proxy_terms, proxy_terms, neg_sub_neg, abs_sub_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
  rw [← mul_sub, abs_mul, abs_neg_one_pow, one_mul]

private theorem pm_proxy_avg (R : ∀ i, Trade d₀ price i) (a j k : Label) (u : ℝ)
    (h : ∀ I : Finset D, I.Nonempty → (𝔼 i, |term (R i) I a j - term (R i) I a k|) ≤ u) :
    (𝔼 i, |proxy (R i) a j - proxy (R i) a k|) ≤
      ((univ : Finset (Finset D)).erase ∅).card * u := by
  refine (expect_le_expect (s := univ) (fun i _ => pm_proxy_diff (R i) a j k)).trans ?_
  rw [expect_sum_comm]
  exact (sum_le_sum (fun I hI => h I (nonempty_iff_ne_empty.mpr (mem_erase.mp hI).1))).trans
    (by simp)

end
noncomputable section

/-- The number of subsets and valid label pairs is independent of the word length.
Choose the length after fixing this finite family of tests. -/
theorem proxy_coord (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    ∃ n : ℕ, 0 < n ∧ ∀ (d₀ : D) (price : Items (Fin n) D → ℕ), Function.Injective price →
      ∀ R : (∀ i, Trade d₀ price i), ∃ i, ∀ a j : Label, a ≤ j →
        |proxy (R i) a j - proxy (R i) a 9| ≤ tolerance := by
  let S := (univ : Finset (Label × Label)).filter (fun w => w.1 ≤ w.2)
  let Q := (univ : Finset (Finset D)).erase ∅
  have hp : 0 < tolerance := by norm_num [tolerance]
  obtain ⟨J,hJ⟩ := exists_nat_gt (((S.card : ℝ) * Q.card * 2) / tolerance)
  have hj : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  have hjn : 0 < J := by exact_mod_cast hj
  have bound : (S.card : ℝ) * ((Q.card : ℝ) * (2 / J)) ≤ tolerance := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hj]
    linarith only [(div_lt_iff₀ hp).mp hJ]
  let n := J^2 * (J+1)
  have hn : 0 < n := by unfold n; positivity
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hcN : J^2*(J+1) ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]
  refine ⟨n,hn,?_⟩
  intro d₀ price hinj R
  let E (i : Fin n) (w : Label × Label) := |proxy (R i) w.1 w.2 - proxy (R i) w.1 9|
  have avg (w : Label × Label) (hw : w ∈ S) :
      (𝔼 i, E i w) ≤ (Q.card : ℝ) * (2 / J) := by
    apply pm_proxy_avg R w.1 w.2 9 (2 / J)
    intro I hI
    exact term_control d₀ price hinj R I hI w.1 w.2 9 (mem_filter.mp hw).2 (Fin.le_last w.1) J hjn hcN
  obtain ⟨i,hi⟩ := pm_common_coordinate S E _ (fun _ _ => abs_nonneg _) avg
  exact ⟨i, fun a j h => (hi (a,j) (mem_filter.mpr ⟨mem_univ _,h⟩)).trans bound⟩

end
end PriceMatch

end

/-! ## Capacity -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

private lemma capSplit (p : Label → ℝ) (a : Label) :
    (∑ b : Label with b ≤ a, p b) = p a + ∑ b : Label with b < a, p b := by
  have eq : (univ.filter fun b : Label => b ≤ a) =
      insert a (univ.filter fun b => b < a) := by
    ext b
    simp [le_iff_eq_or_lt]
  rw [eq,sum_insert (by simp)]


private lemma capPoint (p : Label → Label → ℝ)
    (hbal : ∀ a j, a ≤ j →
      |(∑ b : Label with b ≤ a, p b j) - (∑ b : Label with b ≤ a, p b (9 : Label))| ≤
        5*tolerance)
    (a j : Label) (aj : a ≤ j) :
    p a j ≤ p a 9 + 10*tolerance := by
  have lower : -(5*tolerance) ≤
      (∑ b : Label with b < a, p b j) - (∑ b : Label with b < a, p b (9 : Label)) := by
    by_cases hz : a.val = 0
    · have h : (univ.filter fun b : Label => b < a) = ∅ := by
        ext b
        simp [Fin.lt_def,hz]
      rw [h,sum_empty,sum_empty]
      norm_num [tolerance]
    · let c : Label := ⟨a.val - 1,by omega⟩
      have ca : c ≤ a := Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _)
      have h : (univ.filter fun b : Label => b < a) = (univ.filter fun b => b ≤ c) := by
        ext b
        simp only [mem_filter,mem_univ,true_and,Fin.lt_def,Fin.le_iff_val_le_val,c]
        omega
      rw [h]
      exact (abs_le.mp (hbal c j (ca.trans aj))).1
  have upper := (abs_le.mp (hbal a j aj)).2
  rw [capSplit (fun b => p b j),capSplit (fun b => p b 9)] at upper
  linarith only [lower,upper]

private lemma capRow (p : Label → Label → ℝ) (htri : ∀ a j, j < a → p a j = 0)
    (hbal : ∀ a j, a ≤ j →
      |(∑ b : Label with b ≤ a, p b j) - (∑ b : Label with b ≤ a, p b (9 : Label))| ≤
        5*tolerance)
    (a : Label) :
    (∑ j, p a j) ≤ ((10-a.val : ℕ) : ℝ) * (p a 9 + 10*tolerance) := by
  have support : (∑ j ∈ Ici a, p a j) = ∑ j, p a j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact htri _ _ (lt_of_not_ge (fun e => hj (mem_Ici.mpr e)))
  rw [← support]
  calc
    _ ≤ ∑ _j ∈ Ici a, (p a 9 + 10*tolerance) :=
      sum_le_sum fun j hj => capPoint p hbal a j (mem_Ici.mp hj)
    _ = _ := by rw [sum_const,Fin.card_Ici,nsmul_eq_mul]

private def capRemainder (n : ℝ) := max 0 ((n-4)/(10*n))

private lemma capTrade {s q n : ℝ} (pq : 0 ≤ q) (cap : s ≤ 1/10) (row : s ≤ n*q) :
    s ≤ 4*q + capRemainder n := by
  rcases le_or_gt n 4 with h|h
  · have le := mul_le_mul_of_nonneg_right h pq
    exact (row.trans le).trans (le_add_of_nonneg_right (le_max_left _ _))
  · have pos : 0 < 10*n := by linarith
    have le : s - 4*q ≤ (n-4)/(10*n) := by
      apply (le_div_iff₀ pos).mpr
      linarith only [row,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr h.le)]
    unfold capRemainder
    linarith only [le.trans (le_max_right 0 _)]

private lemma capNumeric :
    4*((1 : ℝ)/10 + 10*(10*tolerance)) +
      (∑ a : Label, capRemainder ((10-a.val : ℕ) : ℝ)) + tolerance < 2/3 := by
  norm_num [Label,Fin.sum_univ_succ,capRemainder,tolerance,max_def]


theorem capacity (p : Label → Label → ℝ) (hp : ∀ a j, 0 ≤ p a j)
    (htri : ∀ a j, j < a → p a j = 0)
    (hcap : ∀ a, (∑ j, p a j) ≤ 1/10)
    (htop : (∑ a, p a (9 : Label)) ≤ 1/10)
    (hbal : ∀ a j, a ≤ j →
      |(∑ b : Label with b ≤ a, p b j) - (∑ b : Label with b ≤ a, p b (9 : Label))| ≤
        5*tolerance) :
    (∑ a, ∑ j, p a j) + tolerance < 2/3 := by
  have tr (a : Label) : (∑ j, p a j) ≤
      4*(p a 9 + 10*tolerance) + capRemainder ((10-a.val : ℕ) : ℝ) :=
    capTrade (add_nonneg (hp a _) (by norm_num [tolerance])) (hcap a)
      (capRow p htri hbal a)
  have agg := sum_le_sum (s := univ) (fun a _ => tr a)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at agg
  have card : (Fintype.card Label : ℝ) = 10 := by norm_num [Label]
  rw [card] at agg
  exact lt_of_le_of_lt (by linarith only [agg,htop]) capNumeric

end
end PriceMatch

end

/-! ## SalesEnd -/

section

open Finset
open scoped Classical BigOperators

namespace PriceMatch
noncomputable section

private lemma sale_marginal {V W U ι : Type} [Fintype V] [Fintype W] [Nonempty W]
    [Fintype ι] [DecidableEq ι] (i : ι) (z : V → ι → U) (f : W → U)
    (hz : copies z (tag f)) (h : U → ℝ) :
    (𝔼 v, h (z v i)) = (𝔼 w, h (f w)) := by
  calc
    _ = 𝔼 x, h (tag f x i) := hz (fun v => h (v i))
    _ = 𝔼 x : ι → W, 𝔼 w, h (tag f (Function.update x i w) i) :=
      (avg_update i (fun x => h (tag f x i))).symm
    _ = _ := by simp only [tag,Function.comp_apply,Function.update_self,Fintype.expect_const]

private lemma sale_lat_atom (j : Label) :
    (𝔼 w : Letter, if w.1 = j then (1:ℝ) else 0) = 1/10 := by
  calc
    _ = 𝔼 a : Label, 𝔼 _z : Seed, if a = j then (1:ℝ) else 0 :=
      expect_product univ univ (fun w : Letter => if w.1 = j then (1:ℝ) else 0)
    _ = _ := by
      simp only [Fintype.expect_const]
      rw [Fintype.expect_eq_sum_div_card]
      simp only [sum_ite_eq',mem_univ,if_true,Label,Fintype.card_fin,Nat.cast_ofNat]

private lemma sale_count {V : Type} [Fintype V] (f z : V → ℕ) (k : ℕ)
    (T : Finset V) (b : V → V) (inj : Set.InjOn b ↑T)
    (hit : ∀ v, f v = k → v ∈ T ∧ z (b v) = k) :
    (𝔼 v, if f v = k then (1 : ℝ) else 0) ≤
      (𝔼 v, if z v = k then (1 : ℝ) else 0) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,sum_boole,sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have card : (univ.filter fun v => f v = k).card ≤ (univ.filter fun v => z v = k).card := by
    refine card_le_card_of_injOn b ?_ ?_
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(hit _ (mem_filter.mp hv).2).2⟩
    · intro x hx y hy hxy
      exact inj (hit x (mem_filter.mp hx).2).1 (hit y (mem_filter.mp hy).2).1 hxy
  exact_mod_cast card

private lemma sale_prefix_point (n : ℕ) (a : Label) (P : Prop) [Decidable P] :
    (∑ b : Label with b ≤ a, if n = b.val ∧ P then (1:ℝ) else 0) =
      if n ≤ a.val ∧ P then (1:ℝ) else 0 := by
  by_cases h : P
  · simp only [h,and_true]
    by_cases low : n < 10
    · let j : Label := ⟨n,low⟩
      have eq (b : Label) : n = b.val ↔ j = b := by
        change j.val = b.val ↔ j = b
        exact Fin.val_inj
      simp only [eq,sum_ite_eq,mem_filter,mem_univ,true_and]
      rfl
    · have hnot (b : Label) : n ≠ b.val := by
        have := b.isLt
        omega
      have no : ¬ n ≤ a.val := by have := a.isLt; omega
      simp only [if_neg (hnot _),sum_const_zero,if_neg no]
  · simp [h]


private lemma sale_last_filter :
    (univ.filter fun a : Label => a ≤ (9 : Label)) = univ := by
  ext a
  have le : a ≤ (9 : Label) := by
    change a.val ≤ 9
    have := a.isLt
    omega
  simp [le]

private lemma sale_sum_low (n : ℕ) :
    (∑ a : Label, if n = a.val then (1:ℝ) else 0) = if n ≤ 9 then (1:ℝ) else 0 := by
  have h := sale_prefix_point n 9 True
  rw [sale_last_filter] at h
  simpa only [and_true,show (9 : Label).val = (9 : ℕ) from rfl] using h

private lemma sale_sum_row (n : ℕ) (j a : Label) :
    (∑ l : Label, if n = a.val ∧ j = l then (1:ℝ) else 0) =
      if n = a.val then (1:ℝ) else 0 := by
  by_cases he : n = a.val
  · simp only [he,true_and,sum_ite_eq,mem_univ,if_true]
  · simp [he]

private lemma sale_many {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (T : Finset V)
    (many : 2 * Fintype.card V ≤ 3 * T.card) :
    (2:ℝ)/3 ≤ 𝔼 v, if v ∈ T then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card,sum_boole]
  have filt : (univ.filter fun v => v ∈ T) = T := by ext v; simp
  rw [filt]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  rw [mul_comm (T.card : ℝ)]
  exact_mod_cast many

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
variable {d₀ : D} {price : Items ι D → ℕ} {i : ι}

private lemma sale_cum (R : Trade d₀ price i) (a j : Label) :
    (∑ b : Label with b ≤ a, portion R b j) = cum R a j := by
  unfold portion cum
  rw [← expect_sum_comm]
  exact expect_congr rfl fun v _ => sale_prefix_point (buyerAt R v) a (lat v i = j)

private lemma sale_row (R : Trade d₀ price i) (a : Label) :
    (∑ j, portion R a j) = 𝔼 v, if buyerAt R v = a.val then (1:ℝ) else 0 := by
  unfold portion
  rw [← expect_sum_comm]
  exact expect_congr rfl fun v _ => sale_sum_row (buyerAt R v) (lat v i) a

private lemma sale_location (R : Trade d₀ price i) (v : Items ι D) (hv : v ∈ R.sold) :
    buyerAt R v ≤ (lat v i).val ∨ buyerAt R v = 10 := by
  obtain ⟨d,hd⟩ := (R.sale v hv).1
  unfold buyerAt
  rw [if_pos hv,← hd]
  exact channel_range (lat v i) ((v i).2 d)

private lemma sale_tri (R : Trade d₀ price i) (a j : Label) (lt : j < a) :
    portion R a j = 0 := by
  have no (v : Items ι D) : ¬ (buyerAt R v = a.val ∧ lat v i = j) := by
    rintro ⟨ea,ej⟩
    have ha := a.isLt
    by_cases sold : v ∈ R.sold
    · have h := sale_location R v sold
      rw [ea,ej] at h
      have la : j.val < a.val := lt
      omega
    · rw [buyerAt,if_neg sold] at ea
      omega
  unfold portion
  simp only [if_neg (no _),Fintype.expect_const]

private lemma sale_buyer (R : Trade d₀ price i)
    (hown : copies (fun v : Items ι D => slot v d₀) (tag lbl)) (k : ℕ) (hk : k ≤ 10) :
    (𝔼 v, if buyerAt R v = k then (1:ℝ) else 0) ≤
      𝔼 w : Letter, if lbl w = k then (1:ℝ) else 0 := by
  have hit (v : Items ι D) (eq : buyerAt R v = k) :
      v ∈ R.sold ∧ slot (R.buys v) d₀ i = k := by
    by_cases sold : v ∈ R.sold
    · rw [buyerAt,if_pos sold] at eq
      exact ⟨sold,eq⟩
    · rw [buyerAt,if_neg sold] at eq
      omega
  exact (sale_count (buyerAt R) (fun v => slot v d₀ i) k R.sold R.buys R.inj hit).trans_eq
    (sale_marginal i (fun v => slot v d₀) lbl hown (fun n => if n = k then 1 else 0))


private lemma sale_column (R : Trade d₀ price i)
    (hlat : copies (lat : Items ι D → ι → Label) (tag (Prod.fst : Letter → Label))) :
    (∑ a, portion R a (9 : Label)) ≤ 1/10 := by
  have eq := sale_cum R 9 9
  rw [sale_last_filter] at eq
  rw [eq]
  calc
    _ ≤ 𝔼 v : Items ι D, if lat v i = (9 : Label) then (1:ℝ) else 0 := by
      unfold cum
      refine expect_le_expect fun v _ => ?_
      by_cases yes : lat v i = (9 : Label)
      · rw [if_pos yes]
        split <;> norm_num
      · simp [yes]
    _ = 𝔼 w : Letter, if w.1 = (9 : Label) then (1:ℝ) else 0 :=
      sale_marginal i lat (Prod.fst : Letter → Label) hlat
        (fun j => if j = (9 : Label) then 1 else 0)
    _ = _ := sale_lat_atom 9

private lemma sale_split (R : Trade d₀ price i) (v : Items ι D) :
    (if v ∈ R.sold then (1:ℝ) else 0) =
      (if buyerAt R v ≤ 9 then 1 else 0) + (if buyerAt R v = 10 then 1 else 0) := by
  by_cases sold : v ∈ R.sold
  · rw [if_pos sold]
    rcases sale_location R v sold with le|ten
    · have h := (lat v i).isLt
      have low : buyerAt R v ≤ 9 := by omega
      have ne : buyerAt R v ≠ 10 := by omega
      rw [if_pos low,if_neg ne,add_zero]
    · rw [ten]
      norm_num
  · simp [sold,buyerAt]

private lemma sale_total (R : Trade d₀ price i)
    (hown : copies (fun v : Items ι D => slot v d₀) (tag lbl)) :
    2/3 ≤ (∑ a, ∑ j, portion R a j) + tolerance := by
  have sum : (∑ a, ∑ j, portion R a j) =
      𝔼 v, if buyerAt R v ≤ 9 then (1:ℝ) else 0 := by
    simp only [sale_row,← expect_sum_comm,sale_sum_low]
  rw [sum]
  calc
    _ ≤ (𝔼 v, if v ∈ R.sold then (1:ℝ) else 0) := sale_many R.sold R.many
    _ = (𝔼 v, if buyerAt R v ≤ 9 then (1:ℝ) else 0) +
        (𝔼 v, if buyerAt R v = 10 then (1:ℝ) else 0) := by
      rw [← expect_add_distrib]
      exact expect_congr rfl fun v _ => sale_split R v
    _ ≤ _ := add_le_add (le_refl _) ((sale_buyer R hown 10 le_rfl).trans channel_zero)

theorem sales_end (R : Trade d₀ price i)
    (hown : copies (fun v : Items ι D => slot v d₀) (tag lbl))
    (hlat : copies (lat : Items ι D → ι → Label) (tag (Prod.fst : Letter → Label)))
    (hbal : ∀ a j : Label, a ≤ j → |cum R a j - cum R a 9| ≤ 5*tolerance) : False := by
  have hp (a j : Label) : 0 ≤ portion R a j := by
    unfold portion
    exact expect_nonneg fun _ _ => by split <;> norm_num
  have row (a : Label) : (∑ j, portion R a j) ≤ 1/10 := by
    rw [sale_row]
    exact (sale_buyer R hown a.val a.isLt.le).trans (channel_cap a)
  have fine (a j : Label) (aj : a ≤ j) :
      |(∑ b : Label with b ≤ a, portion R b j) -
       (∑ b : Label with b ≤ a, portion R b 9)| ≤ 5*tolerance := by
    rw [sale_cum,sale_cum]
    exact hbal a j aj
  exact (capacity (portion R) hp (sale_tri R) row (sale_column R hlat) fine).not_ge
    (sale_total R hown)

end
end PriceMatch

end

/-! ## The counterexample -/

open Finset
open scoped Classical BigOperators
namespace PriceMatch

private theorem combine_error {s t x y : ℝ} (h1 : |s - x| ≤ 2*tolerance)
    (h2 : |t - y| ≤ 2*tolerance) (h3 : |x - y| ≤ tolerance) :
    |s - t| ≤ 5*tolerance := by
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  obtain ⟨hl',hu'⟩ := abs_le.mp h2
  obtain ⟨hl'',hu''⟩ := abs_le.mp h3
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu,hl',hu',hl'',hu'']

/-- Choose the number of slots before choosing the number of coordinates.
The graph is fixed before the price order. Only the coordinate and hence
the buyer order depend on that price order. -/
theorem defeat (yes : claim) : False := by
  obtain ⟨r, hr, hr1, hc⟩ := channel_corr
  have he : 0 < tolerance := by norm_num [tolerance]
  obtain ⟨c, hc0, hcross⟩ := ordered hr hr1 hc tolerance he
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 - 1/10000000 : ℝ) < 1)
  obtain ⟨d,hd⟩ := exists_nat_gt ((L:ℝ)/c)
  have hD : (L:ℝ)/(Fintype.card (Fin (d+1)) + 1) < c := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, div_lt_iff₀ (by positivity)]
    linarith only [hc0, (div_lt_iff₀ hc0).mp hd]
  obtain ⟨n,_,chooseCoord⟩ := proxy_coord (Fin (d+1))
  let d₀ : Fin (d+1) := 0
  obtain ⟨price,hinj,runs⟩ := market yes
    (fun v : Items (Fin n) (Fin (d+1)) => slot v d₀) edge (fun v => ⟨d₀,rfl⟩)
  let R : ∀ i : Fin n, Trade d₀ price i := fun i =>
    Classical.choice (runs (fun b => b i))
  obtain ⟨i,hi⟩ := chooseCoord d₀ price hinj R
  apply sales_end (R i) (slot_copies d₀) lat_copies
  intro a j hj
  have hs := rare_trade (R i) a L c hcross hD
  exact combine_error (proxy_close (R i) a j L hL.le hs)
    (proxy_close (R i) a 9 L hL.le hs) (hi a j hj)

end PriceMatch

theorem OMA.disproof : ¬ (type_of% @OMA.S_finance_max_min_greedy_matching.main) :=
  PriceMatch.defeat
