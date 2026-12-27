import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1
import Mathlib

-- Reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R2 of step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R2

/-!
For a stress w put c(x) = sum over y of w(y,x) times the length of xy.
The row potential identity expresses c(x) through squared distances to
any anchor. Antisymmetry then gives zero total weight. Testing against
a linear functional and exchanging the summations also gives zero
first moment, so the signed second moment is independent of the anchor.

At the final vertex the path removes just one copy of the retained
last edge. The doubled chord therefore contributes its full length
twice, and all other terms there are nonnegative.

The remaining tasks separate the extraction of a five-site affine
dependence with prescribed signs from a scalar obstruction on interior
rows. The latter uses only four anchors, with no endpoint rows to test.
-/

open OMA.S_mo_364543 Finset

variable {S : Finset E} {w : E → E → ℝ}

/-- Polarization with the diagonal case included. -/
lemma edge_potential (x y z : E) :
    2 * (@inner ℝ E _ (direction y x) (x-z)) =
      ‖x-y‖ + (‖x-z‖^2 - ‖y-z‖^2)/‖x-y‖ := by
  by_cases h : x=y
  · subst y
    simp [direction]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have eu := norm_sub_sq_real (x-z) (x-y)
  rw [show x-z-(x-y) = y-z by abel] at eu
  rw [direction, real_inner_smul_left,real_inner_comm (x-z)]
  field_simp
  nlinarith

/-- Test balance at one vertex against its displacement from an arbitrary anchor. -/
lemma row_potential (hb : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0)
    (x : E) (hx : x ∈ S) (z : E) :
    ∑ y ∈ S, w y x * ‖x-y‖ =
      ∑ y ∈ S, w y x * ((‖y-z‖^2 - ‖x-z‖^2)/‖x-y‖) := by
  have eq := congrArg (fun a : E => @inner ℝ E _ a (x-z)) (hb x hx)
  simp only [sum_inner,real_inner_smul_left,inner_zero_left] at eq
  rw [←sub_eq_zero,←sum_sub_distrib]
  calc
    _ = 2 * ∑ y ∈ S, w y x * @inner ℝ E _ (direction y x) (x-z) := by
      rw [mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      have e := edge_potential x y z
      linear_combination w y x * (-e)
    _ = _ := by rw [eq,mul_zero]

/-- The signed incident lengths annihilate all linear functions. -/
lemma harmonic_test (hb : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0)
    (hs : ∀ x y, w x y = w y x) (L : E →ₗ[ℝ] ℝ) :
    ∑ x ∈ S, (∑ y ∈ S, w y x * ‖x-y‖) * L x = 0 := by
  have eq (x) (hx : x ∈ S) : ∑ y ∈ S, w y x * ((L x - L y)/‖x-y‖) = 0 := by
    have h := congrArg L (hb x hx)
    simpa only [direction,map_sum,map_smul,map_sub,map_zero,smul_eq_mul,div_eq_inv_mul] using h
  let f (x y : E) := w y x * ((‖y‖^2 - ‖x‖^2)/‖x-y‖) * L x
  let g (x y : E) := w y x * ((L x - L y)/‖x-y‖) * ‖x‖^2
  have h (x y : E) : f x y + f y x = -(g x y + g y x) := by
    unfold f g
    rw [hs x y,norm_sub_rev y x]
    ring
  have hg : ∑ x ∈ S, ∑ y ∈ S, g x y = 0 := by
    apply sum_eq_zero
    intro x hx
    unfold g
    rw [←sum_mul,eq x hx,zero_mul]
  have hfg : ∑ x ∈ S, ∑ y ∈ S, (f x y + f y x) =
      ∑ x ∈ S, ∑ y ∈ S, -(g x y + g y x) := by simp_rw [h]
  simp only [sum_neg_distrib,sum_add_distrib] at hfg
  rw [sum_comm (f:=fun x y => f y x),sum_comm (f:=fun x y => g y x),hg] at hfg
  have hf : ∑ x ∈ S, ∑ y ∈ S, f x y = 0 := by linarith
  rw [←hf]
  apply sum_congr rfl
  intro x hx
  rw [row_potential hb x hx 0,sum_mul]
  simp [f]

/-- Summing the row formula gives zero total weight by antisymmetry. -/
lemma total_length (hb : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0)
    (hs : ∀ x y, w x y = w y x) :
    ∑ x ∈ S, ∑ y ∈ S, w y x * ‖x-y‖ = 0 := by
  let f (x y : E) := w y x * ((‖y‖^2 - ‖x‖^2)/‖x-y‖)
  have he : ∑ x ∈ S, ∑ y ∈ S, w y x * ‖x-y‖ = ∑ x ∈ S, ∑ y ∈ S, f x y := by
    apply sum_congr rfl
    intro x hx
    simpa [f] using row_potential hb x hx 0
  have h : ∑ x ∈ S, ∑ y ∈ S, f x y = -∑ x ∈ S, ∑ y ∈ S, f x y := by
    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    unfold f
    rw [hs x y,norm_sub_rev y x]
    ring
  linarith

/-- The signed second moment is independent of the anchor. -/
lemma quadratic_test (hb : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0)
    (hs : ∀ x y, w x y = w y x) (z : E) :
    ∑ x ∈ S, (∑ y ∈ S, w y x * ‖x-y‖) * ‖x-z‖^2 =
      ∑ x ∈ S, (∑ y ∈ S, w y x * ‖x-y‖) * ‖x‖^2 := by
  have hc := harmonic_test hb hs ((innerSL ℝ z).toLinearMap)
  have hc' : ∑ x ∈ S, (∑ y ∈ S, w y x * ‖x-y‖) * @inner ℝ E _ z x = 0 := hc
  simp_rw [norm_sub_sq_real,real_inner_comm z,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib]
  rw [←sum_mul,total_length hb hs, zero_mul,add_zero]
  simp_rw [mul_left_comm _ (2 : ℝ),←mul_sum,hc',mul_zero,sub_zero]


open Classical in
lemma last_count (γ : List E) (a : E → E → ℕ)
    (ha : ∀ u v, a u v = ((γ.zip γ.tail).map fun p =>
      if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then 1 else 0).sum)
    (hnd : γ.Nodup) (hg : 7 ≤ γ.length) (y : E) :
    a y (γ[γ.length - 1]'(by omega)) = if y = γ[γ.length - 2]'(by omega) then 1 else 0 := by
  let e := γ[γ.length - 1]'(by omega)
  let p := γ[γ.length - 2]'(by omega)
  let L := (γ.zip γ.tail).map (fun u =>
      if (u.1 = y ∧ u.2 = e) ∨ (u.1 = e ∧ u.2 = y) then 1 else 0)
  have hl : L.length = γ.length - 1 := by simp [L]
  let k : Fin L.length := ⟨γ.length - 2,by omega⟩
  rw [ha]
  change L.sum = if y = p then 1 else 0
  have he : L = List.ofFn (fun i : Fin L.length => L[i.val]) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  calc
    L.sum = ∑ i : Fin L.length, L[i.val] := by
      exact (congrArg List.sum he).trans List.sum_ofFn
    _ = L[k.val] := by
      apply sum_eq_single_of_mem k (mem_univ _)
      intro i _ hne
      have hi := i.isLt
      have hne' : i.val ≠ γ.length - 2 := fun h => hne (Fin.ext h)
      have h₁ : γ[i.val]'(by omega) ≠ e := by
        intro h; have := hnd.getElem_inj_iff.mp h; omega
      have h₂ : γ[i.val + 1]'(by omega) ≠ e := by
        intro h; have := hnd.getElem_inj_iff.mp h; omega
      simp [L,List.getElem_zip,List.getElem_tail,h₁,h₂]
    _ = if y = p then 1 else 0 := by
      have hp : p ≠ e := by
        intro h; have := hnd.getElem_inj_iff.mp h; omega
      have hk : k.val + 1 = γ.length - 1 := by simp [k];omega
      have hi : γ[k.val]'(by have := k.isLt; omega) = p := rfl
      have hj : γ[k.val + 1]'(by have := k.isLt; omega) = e := hnd.getElem_inj_iff.mpr hk
      simp [L,List.getElem_zip,List.getElem_tail,hi,hj,hp,eq_comm]


open Classical in
lemma end_mass (γ : List E) (a : E → E → ℕ)
    (ha : ∀ u v, a u v = ((γ.zip γ.tail).map fun p =>
      if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then 1 else 0).sum)
    (hnd : γ.Nodup) (hg : 7 ≤ γ.length) (m : E → E → ℕ)
    (hbe : m (γ[0]'(by omega)) (γ[γ.length - 1]'(by omega)) = 2)
    (ht : 1 ≤ m (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) :
    let e := γ[γ.length - 1]'(by omega)
    2 * ‖e - γ[0]'(by omega)‖ ≤ ∑ y ∈ γ.toFinset,
      ((m y e : ℝ) - (a y e : ℝ)) * ‖e-y‖ := by
  let b := γ[0]'(by omega)
  let p := γ[γ.length - 2]'(by omega)
  let e := γ[γ.length - 1]'(by omega)
  have hb : b ∈ γ.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
  have hne : b ≠ p := by
    intro h; have := hnd.getElem_inj_iff.mp h; omega
  have h0 (y : E) : 0 ≤ ((m y e : ℝ) - (a y e : ℝ)) * ‖e-y‖ := by
    apply mul_nonneg _ (norm_nonneg _)
    apply sub_nonneg.mpr
    have hle : a y e ≤ m y e := by
      rw [last_count γ a ha hnd hg]
      split_ifs with hy
      · rw [hy]; exact ht
      · exact Nat.zero_le _
    exact_mod_cast hle
  have hb0 : a b e = 0 := (last_count γ a ha hnd hg b).trans (if_neg hne)
  have hh := single_le_sum (f:=fun y => ((m y e : ℝ) - (a y e : ℝ)) * ‖e-y‖)
    (fun y _ => h0 y) hb
  change m b e = 2 at hbe
  simpa only [hbe,hb0,Nat.cast_ofNat,Nat.cast_zero,sub_zero] using hh

open Classical in
lemma stress_symmetry (γ : List E) (a : E → E → ℕ)
    (ha : ∀ u v, a u v = ((γ.zip γ.tail).map fun p =>
      if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then 1 else 0).sum)
    (m : E → E → ℕ) (hs : ∀ x y, m x y = m y x) (x y : E) :
    (m x y : ℝ) - (a x y : ℝ) = (m y x : ℝ) - (a y x : ℝ) := by
  rw [hs x y, ha, ha]
  simp only [or_comm]


/- Extract a sign-compatible affine circuit through a prescribed positive site,
retaining a quantitative fraction of its coefficient. -/
open Classical in
def H1 : Prop :=
  ∀ (γ : List E) (c : E → ℝ) (e : E),
    let S := γ.toFinset
    IsGeneric γ → e ∈ S → 0 < c e →
    ∑ y ∈ S, c y = 0 →
    (∀ L : E →ₗ[ℝ] ℝ, ∑ y ∈ S, c y * L y = 0) →
    ∃ T ⊆ S, T.card = 5 ∧ e ∈ T ∧ ∃ a : E → ℝ,
      c e ≤ S.card * a e ∧
      (∀ y ∈ T, 0 < a y * c y ∧ |a y| ≤ |c y|) ∧
      ∑ y ∈ T, a y = 0 ∧
      ∀ z ∈ S, ∑ y ∈ T, a y * ‖y-z‖^2 = ∑ y ∈ T, a y * ‖y-e‖^2

/- A scalar test on interior rows only. The four anchors are fixed in advance.
The weights of the five sites are bounded by the signed incident lengths. -/
open Classical in
def H2 : Prop :=
  ∀ (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ) (p q : E),
    let S := γ.toFinset
    let b := γ[0]'(by omega)
    let e := γ[γ.length-1]'(by omega)
    let w := fun u v => (m u v : ℝ) - (((γ.zip γ.tail).map fun j =>
      if (j.1=u ∧ j.2=v) ∨ (j.1=v ∧ j.2=u) then 1 else 0).sum : ℕ)
    let c := fun y => ∑ v ∈ S, w v y * ‖y-v‖
    let k := ((γ.zip γ.tail).map fun j => if m j.1 j.2 = 0 then 1 else 0).sum
    IsGeneric γ → 9 ≤ γ.length → 7 ≤ k → (∀ u v, u ∈ S → v ∈ S → m u v ≤ k+1) →
    (∀ u v, m u v = m v u) → (∀ u, m u u = 0) →
    p ∈ S → q ∈ S → p ≠ b → q ≠ b → p ≠ e → q ≠ e → p ≠ q →
    p ≠ γ[1]'(by omega) → q ≠ γ[1]'(by omega) →
    (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
    (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
    m b e = 2 → m b p = 1 → m b q = 1 → m b (γ[1]'(by omega)) = 0 →
    (∑ u ∈ S.erase b, m u b) = 4 → 6 ≤ (∑ u ∈ S.erase e, m u e) →
    (∀ v ∈ S, 2 ≤ (∑ u ∈ S.erase v, m u v) ∧ (∑ u ∈ S.erase v, m u v) % 2 = 0) →
    1 ≤ m (γ[γ.length-2]'(by omega)) e →
    ∑ y ∈ S, c y = 0 →
    (∀ z ∈ S, ∑ y ∈ S, c y * ‖y-z‖^2 = ∑ y ∈ S, c y * ‖y-e‖^2) →
    (∃ T ⊆ S, T.card = 5 ∧ e ∈ T ∧ ∃ a : E → ℝ,
      2 * ‖e-b‖ ≤ S.card * a e ∧
      (∀ y ∈ T, 0 < a y * c y ∧ |a y| ≤ |c y|) ∧
      ∑ y ∈ T, a y = 0 ∧
      ∀ z ∈ S, ∑ y ∈ T, a y * ‖y-z‖^2 = ∑ y ∈ T, a y * ‖y-e‖^2) →
    ∃ y ∈ S, y ≠ b ∧ y ≠ e ∧ ∃ z ∈ ({b,e,p,q} : Finset E),
      c y ≠ ∑ v ∈ S, w v y * ((‖v-z‖^2 - ‖y-z‖^2)/‖y-v‖)

open Classical in
theorem main : H1 → H2 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1.H4 := by
  intro hsign hanchor γ hg m p q
  dsimp only
  intro _ hgen hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx
    hbe hbp hbq hbx hb4 hbexp heexp he6 _ hall hdrop htail _ _
    hbound hbal _ _ hextra _
  let S := γ.toFinset
  let b := γ[0]'(by omega)
  let e := γ[γ.length-1]'(by omega)
  let A := fun u v : E => ((γ.zip γ.tail).map fun j =>
    if (j.1=u ∧ j.2=v) ∨ (j.1=v ∧ j.2=u) then 1 else 0).sum
  let W := fun u v => (m u v : ℝ) - (A u v : ℝ)
  let c := fun y => ∑ v ∈ S, W v y * ‖y-v‖
  have hW : ∀ y ∈ S, ∑ v ∈ S, W v y • direction v y = 0 := hbal
  have hWs : ∀ u v, W u v = W v u :=
    stress_symmetry γ A (fun _ _ => rfl) m hsym
  have hmass : 2 * ‖e-b‖ ≤ c e :=
    end_mass γ A (fun _ _ => rfl) hgen.1 hg m hbe htail
  have he : e ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hne : e ≠ b := by
    intro h; have := hgen.1.getElem_inj_iff.mp h; omega
  have hepos : 0 < c e :=
    lt_of_lt_of_le (mul_pos (by norm_num) (norm_sub_pos_iff.mpr hne)) hmass
  have hsum : ∑ y ∈ S, c y = 0 := total_length hW hWs
  have hdist (z : E) (_hz : z ∈ S) :
      ∑ y ∈ S, c y * ‖y-z‖^2 = ∑ y ∈ S, c y * ‖y-e‖^2 :=
    (quadratic_test hW hWs z).trans (quadratic_test hW hWs e).symm
  obtain ⟨T,hT,h5,hET,a,ha,hac,haz,hat⟩ :=
    hsign γ c e hgen he hepos hsum (harmonic_test hW hWs)
  obtain ⟨y,hy,_,_,z,_,hz⟩ :=
    hanchor γ hg m p q hgen hextra.1 hdrop (fun u v hu hv => hbound u hu v hv)
      hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx hbexp heexp
      hbe hbp hbq hbx hb4 he6 hall htail hsum hdist
      ⟨T,hT,h5,hET,a,hmass.trans ha,hac,haz,hat⟩
  exact hz (row_potential hW y hy z)

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R2
