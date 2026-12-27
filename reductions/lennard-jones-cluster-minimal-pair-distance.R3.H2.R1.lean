import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R3
import Mathlib

-- Credit: @Gallium71
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376175
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99102eb8de01c04709013fe3ad023344d5aaae98/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean
/-!
Pass from a best normalized shape to a physical minimizer.
The small orders admit the separation certificate of @sturdy4days.
For the other orders we reduce to bounded integer arrays. The margin
parameter keeps the short bond away from one. The mesh can be chosen
separately for each order and margin. A second variation estimate makes
the energy allowance quadratic in the mesh width. All distance tests
and comparisons in the remaining certificate are rational.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R3_H2_R1
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open OMA.R_lennard_jones_cluster_minimal_pair_distance_R3
open Finset
open scoped RealInnerProductSpace
variable {N : ℕ}

/-- The three finite orders covered by the sinc certificate of @sturdy4days
in the upstream proof of R1.H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 12 →
    ∀ x : Fin n → EuclideanSpace ℝ (Fin 3), IsOptimal x →
    ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)

/-- For fixed n and margin 1/m, a single finite certificate suffices.
The two configurations use the same integer box and mesh. Squared
distances and energy comparisons involve only rational arithmetic.
The k⁻² allowance accounts for rounding a stationary configuration. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ m : ℕ, 2 ≤ m →
    ∃ k : ℕ, 100 ≤ k ∧ 2*m ≤ k ∧
    let box := fun a : Fin n → Fin 3 → ℤ => ∀ i l, |a i l| ≤ (2:ℤ)*n*k
    let D := fun (a : Fin n → Fin 3 → ℤ) i j =>
      ∑ l : Fin 3, (((a i l:ℚ) - a j l)/k)^2
    let V := fun a => ∑ i, ∑ j ∈ Finset.Ioi i, (((D a i j)^6)⁻¹ - ((D a i j)^3)⁻¹)
    ∃ w : Fin n → Fin 3 → ℤ, box w ∧ Function.Injective w ∧
      ∀ a : Fin n → Fin 3 → ℤ, box a →
        (∀ i j, i ≠ j → (17/20:ℚ)^2 ≤ D a i j) →
        (∃ i j, i ≠ j ∧ D a i j ≤ (1 - 1/(m:ℚ))^2) →
        V w + 4000*(n:ℚ)^2/k^2 < V a

lemma quadratic (f g h : ℝ → ℝ) (K : ℝ)
    (df : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (cap : ∀ t ∈ Set.Icc (0:ℝ) 1, h t ≤ K) :
    f 1 ≤ f 0 + g 0 + K/2 := by
  let F := fun x => f x - g 0 * x - K/2*x^2
  let G := fun x => g x - g 0 - K*x
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    convert! ((df t ht).sub ((hasDerivAt_id' t).const_mul (g 0))).sub
      (((hasDerivAt_id' t).fun_pow 2).const_mul (K/2)) using 1
    simp [G]; ring
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have sub : Set.Icc 0 a ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl ha.2.le
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope g h ha.1
    (fun x hx => (dg x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx => dg x (sub (Set.Ioo_subset_Icc_self hx)))
  rw [sub_zero,eq_div_iff ha.1.ne'] at eb
  have hv := mul_le_mul_of_nonneg_right (cap b (sub (Set.Ioo_subset_Icc_self hb))) ha.1.le
  simp [F,G] at ea
  linarith only [ea,eb,hv]

lemma sqdist (a u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun y : ℝ => ‖a + y • u‖^2) (2 * (⟪u,a⟫ + t*‖u‖^2)) t := by
  have eq : (fun y : ℝ => ‖a+y • u‖^2) =
      (fun y : ℝ => ‖a‖^2+y*(2*⟪u,a⟫)+y^2*‖u‖^2) := by
    funext y
    rw [add_comm a, norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    ring
  rw [eq]
  have ht := hasDerivAt_id' t
  have hc := hasDerivAt_const t (‖a‖^2)
  convert! (hc.add (ht.mul_const (2*⟪u,a⟫))).add ((ht.fun_pow 2).mul_const (‖u‖^2)) using 1
  norm_num
  ring

lemma first_pair (a u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (h : a+t • u ≠ 0) :
    let s := fun y : ℝ => ‖a+y • u‖^2
    HasDerivAt (fun y : ℝ => pairEnergy ‖a+y • u‖)
      (6*((⟪u,a⟫+t*‖u‖^2)*(((s t)^4)⁻¹-2*((s t)^7)⁻¹))) t := by
  intro s
  have hs : 0 < s t := pow_pos (norm_pos_iff.mpr h) _
  have d : HasDerivAt s _ t := sqdist a u t
  have h6 := (d.fun_pow 6).fun_inv (by change (s t)^6 ≠ 0; positivity)
  have h3 := (d.fun_pow 3).fun_inv (by change (s t)^3 ≠ 0; positivity)
  have eq : (fun y : ℝ => pairEnergy ‖a+y • u‖) =
      (fun y => ((s y)^6)⁻¹ - ((s y)^3)⁻¹) := by
    funext y
    simp only [s,pairEnergy,← pow_mul]
  rw [eq]
  convert! h6.sub h3 using 1
  norm_num
  field_simp
  ring

lemma second_pair (a u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (h : a+t • u ≠ 0) :
    let s := fun y : ℝ => ‖a+y • u‖^2
    HasDerivAt (fun y : ℝ => 6*((⟪u,a⟫+y*‖u‖^2)*(((s y)^4)⁻¹-2*((s y)^7)⁻¹)))
      (6*(‖u‖^2*(((s t)^4)⁻¹-2*((s t)^7)⁻¹) +
        (⟪u,a⟫+t*‖u‖^2)^2*(28*((s t)^8)⁻¹-8*((s t)^5)⁻¹))) t := by
  intro s
  have hs : 0 < s t := pow_pos (norm_pos_iff.mpr h) 2
  have d : HasDerivAt s _ t := sqdist a u t
  have h4 := (d.fun_pow 4).fun_inv (by change (s t)^4 ≠ 0; positivity)
  have h7 := (d.fun_pow 7).fun_inv (by change (s t)^7 ≠ 0; positivity)
  have e := (hasDerivAt_const t ⟪u,a⟫).add ((hasDerivAt_id' t).mul_const (‖u‖^2))
  convert! (e.mul (h4.sub (h7.const_mul 2))).const_mul 6 using 1
  norm_num
  field_simp
  ring

lemma radial_bound (b u : EuclideanSpace ℝ (Fin 3)) (h : 17/20 ≤ ‖b‖) :
    let s := ‖b‖^2
    6*(‖u‖^2*((s^4)⁻¹-2*(s^7)⁻¹) +
        ⟪u,b⟫^2*(28*(s^8)⁻¹-8*(s^5)⁻¹)) ≤ 2000 * ‖u‖^2 := by
  intro s
  have hs : (17/20:ℝ)^2 ≤ s := pow_le_pow_left₀ (by norm_num) h 2
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have h4 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 4)
  have h7 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 7)
  simp only [one_div] at h4 h7
  have haux : 6*((s^4)⁻¹ + 28*(s^7)⁻¹) ≤ 2000 := by linarith only [h4,h7]
  have hb : ⟪u,b⟫^2 ≤ ‖u‖^2*s := by
    simpa only [s,sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u b) 2
  have hm := mul_le_mul_of_nonneg_right hb (show 0 ≤ (s^8)⁻¹ by positivity)
  rw [mul_assoc,show s * (s^8)⁻¹ = (s^7)⁻¹ by field_simp] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right haux (sq_nonneg ‖u‖),
    show 0 ≤ ‖u‖^2*(s^7)⁻¹ by positivity,show 0 ≤ ⟪u,b⟫^2*(s^5)⁻¹ by positivity]

lemma pair_error (a u : EuclideanSpace ℝ (Fin 3)) (ha : 22/25 ≤ ‖a‖) (hu : ‖u‖ ≤ 1/50) :
    pairEnergy ‖a + u‖ ≤ pairEnergy ‖a‖ +
      6*((‖a‖^6-2)*⟪a,u⟫ / ‖a‖^14) + 1000 * ‖u‖^2 := by
  let s := fun t : ℝ => ‖a+t • u‖^2
  let f := fun t : ℝ => pairEnergy ‖a+t • u‖
  let g := fun t : ℝ => 6*((⟪u,a⟫+t*‖u‖^2)*(((s t)^4)⁻¹-2*((s t)^7)⁻¹))
  let h := fun t : ℝ => 6*(‖u‖^2*(((s t)^4)⁻¹-2*((s t)^7)⁻¹) +
       (⟪u,a⟫+t*‖u‖^2)^2*(28*((s t)^8)⁻¹-8*((s t)^5)⁻¹))
  have good (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 17/20 ≤ ‖a + t • u‖ := by
    have aux := norm_sub_le (a + t • u) (t • u)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at aux
    linarith only [aux,ha,hu,mul_le_of_le_one_left (norm_nonneg u) ht.2]
  have ne (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : a+t • u ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (good t ht))
  have hh (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : h t ≤ 2000 * ‖u‖^2 := by
    have hb := radial_bound _ u (good t ht)
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hb
    exact hb
  have tt := quadratic f g h _ (fun t ht => first_pair a u t (ne t ht))
    (fun t ht => second_pair a u t (ne t ht)) hh
  have ge : g 0 = 6*((‖a‖^6-2)*⟪a,u⟫ / ‖a‖^14) := by
    have h0 : 0 < ‖a‖ := by linarith
    simp only [g,s,zero_smul,add_zero,zero_mul,real_inner_comm u a]
    field_simp
  rw [ge] at tt
  simp only [f,one_smul,zero_smul,add_zero] at tt
  linarith only [tt]

lemma grid_error (x y : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (sep : ∀ i j, i ≠ j → 22/25 ≤ dist (x i) (x j))
    (k : ℝ) (hk : 100 ≤ k) (err : ∀ i, ‖y i-x i‖ ≤ 1/k) :
    energy y ≤ energy x + 4000*(N:ℝ)^2/k^2 := by
  have kp : 0 < k := by linarith
  let v := fun i => y i-x i
  let F := fun i j => (dist (x i) (x j)^6-2)*⟪x i-x j,v i-v j⟫ / dist (x i) (x j)^14
  let C := 4000/k^2
  have pc : 0 ≤ C := by unfold C; positivity
  have he (i j) (h : i < j) : pairEnergy (dist (y i) (y j)) ≤
      pairEnergy (dist (x i) (x j)) + 6*F i j + C := by
    have eu := (norm_sub_le (v i) (v j)).trans (add_le_add (err i) (err j))
    have hu : ‖v i-v j‖ ≤ 2/k := eu.trans_eq (by ring)
    have ha := sep i j h.ne
    rw [dist_eq_norm] at ha
    have h1 := pair_error _ _ ha (hu.trans ((div_le_iff₀ kp).mpr (by linarith)))
    rw [show x i-x j + (v i-v j) = y i-y j by unfold v; abel] at h1
    simp only [F,dist_eq_norm]
    refine h1.trans (add_le_add le_rfl ?_)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [div_pow] at h2
    unfold C
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 1000)).trans_eq (by ring)
  have hsum : energy y ≤ ∑ i, ∑ j ∈ Ioi i, (pairEnergy (dist (x i) (x j)) + 6*F i j + C) :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => he i j (mem_Ioi.mp hj)
  have cap : (∑ i : Fin N, ∑ _j ∈ Ioi i, C) ≤ 4000*(N:ℝ)^2/k^2 := by
    apply le_trans (b := ∑ _i : Fin N, ∑ _j : Fin N, C)
    · exact sum_le_sum fun _ _ => sum_le_univ_sum_of_nonneg fun _ => pc
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,C]
    exact le_of_eq (by ring)
  have hf : (∑ i, ∑ j ∈ Ioi i, F i j) = 0 := directional_force x v hx
  simp only [sum_add_distrib,← mul_sum,hf,mul_zero,add_zero] at hsum
  exact hsum.trans (add_le_add le_rfl cap)

lemma round_site (x : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (hk : 0 < (k:ℝ)) :
    let a := fun l => ⌊(k:ℝ)*x l + 1/2⌋
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun l => (a l:ℝ)/k
    ‖y-x‖ ≤ 1/(k:ℝ) := by
  intro a y
  have aux (l : Fin 3) : ‖(y-x) l‖ ≤ 1/(2*(k:ℝ)) := by
    change ‖(a l:ℝ)/k - x l‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    have hle : (a l:ℝ) ≤ k*x l + 1/2 := Int.floor_le _
    have hlt : (k:ℝ)*x l + 1/2 < (a l:ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> field_simp <;> linarith
  have e : ‖y-x‖^2 ≤ (1/(k:ℝ))^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply le_trans (b := ∑ _i : Fin 3, (1/(2*(k:ℝ)))^2)
    · exact sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (aux l) 2
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    field_simp
    norm_num
  exact le_of_sq_le_sq e (by positivity)

lemma boxed (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) (i : Fin N)
    (hi : x i = 0) (k : ℕ) (hk : 100 ≤ k) (a : Fin N) (l : Fin 3) :
    |⌊(k:ℝ)*x a l + 1/2⌋| ≤ (2:ℤ)*N*k := by
  have hn : 13 ≤ (N:ℝ) := by exact_mod_cast n
  have hr : 100 ≤ (k:ℝ) := by exact_mod_cast hk
  have d := diameter x hx a i
  rw [hi,dist_zero_right] at d
  have bd : ‖x a‖ ≤ 2*((N:ℝ)-1) := by
    by_contra! bad
    have ge := pow_lt_pow_left₀ bad (by linarith : 0 ≤ 2*((N:ℝ)-1)) (by decide : 6 ≠ 0)
    rw [mul_pow] at ge
    linarith only [ge,d,show (0:ℝ) ≤ ((N:ℝ)-1)^6 by positivity]
  have hl := (PiLp.norm_apply_le (x a) l).trans bd
  rw [Real.norm_eq_abs,abs_le] at hl
  have hle := Int.floor_le ((k:ℝ)*x a l + 1/2)
  have hlt := Int.lt_floor_add_one ((k:ℝ)*x a l + 1/2)
  have left := mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg (α := ℝ) k)
  have right := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α := ℝ) k)
  suffices h : |(⌊(k:ℝ)*x a l + 1/2⌋:ℝ)| ≤ 2*(N:ℝ)*k by exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith

lemma grid_sq (k : ℕ) (a : Fin N → Fin 3 → ℤ) (i j : Fin N) :
    let D := fun i j => ∑ l : Fin 3, (((a i l:ℚ) - a j l)/k)^2
    let y := fun i => (WithLp.toLp 2 fun l => (a i l:ℝ)/k : EuclideanSpace ℝ (Fin 3))
    dist (y i) (y j)^2 = (D i j:ℝ) := by
  intro D y
  simp only [D,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,y]
  push_cast
  exact sum_congr rfl fun l _ => by rw [sub_div]

lemma grid_value (k : ℕ) (a : Fin N → Fin 3 → ℤ) :
    let D := fun i j => ∑ l : Fin 3, (((a i l:ℚ) - a j l)/k)^2
    let y := fun i => (WithLp.toLp 2 fun l => (a i l:ℝ)/k : EuclideanSpace ℝ (Fin 3))
    energy y = ((∑ i, ∑ j ∈ Ioi i, (((D i j)^6)⁻¹ - ((D i j)^3)⁻¹) : ℚ) : ℝ) := by
  intro D y
  unfold energy
  push_cast
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : dist (y i) (y j)^2 = (D i j:ℝ) := grid_sq k a i j
  rw [← e]
  simp only [pairEnergy,← pow_mul]

lemma large_grid (cert : H2) (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (sep : ∀ i j, i ≠ j → 22/25 ≤ dist (x i) (x j))
    (i j : Fin N) (hi : x i = 0) (hij : i ≠ j) : 1 ≤ dist (x i) (x j) := by
  by_contra! bad
  obtain ⟨b,hb⟩ := exists_nat_one_div_lt (half_pos (sub_pos.mpr bad))
  let m := b+2
  have m2 : 2 ≤ m := by unfold m; omega
  have em : 1/(m:ℝ) < (1-dist (x i) (x j))/2 := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hb
    unfold m
    push_cast
    linarith
  obtain ⟨k,k1,k2,w,_,hw,comp⟩ := cert N n m m2
  have hk : (100:ℝ) ≤ k := by exact_mod_cast k1
  have hm : (2:ℝ)*m ≤ k := by exact_mod_cast k2
  have kp : (0:ℝ) < k := by linarith
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a := fun p l => ⌊(k:ℝ)*x p l + 1/2⌋
  let D := fun (z : Fin N → Fin 3 → ℤ) p q =>
    ∑ l : Fin 3, (((z p l:ℚ) - z q l)/k)^2
  let V := fun z => ∑ p, ∑ q ∈ Ioi p, (((D z p q)^6)⁻¹ - ((D z p q)^3)⁻¹)
  let Y := fun (z : Fin N → Fin 3 → ℤ) p => (WithLp.toLp 2 fun l => (z p l:ℝ)/k : EuclideanSpace ℝ (Fin 3))
  have err (p) : ‖Y a p-x p‖ ≤ 1/(k:ℝ) := round_site (x p) k kp
  have de (p) : dist (Y a p) (x p) ≤ 1/(k:ℝ) := by rw [dist_eq_norm]; exact err p
  have lo (p q) (ne : p ≠ q) : (17/20:ℚ)^2 ≤ D a p q := by
    have eq : dist (Y a p) (Y a q)^2 = (D a p q:ℝ) := grid_sq k a p q
    have e := dist_triangle (x p) (Y a p) (x q)
    rw [dist_comm (x p) (Y a p)] at e
    have h : 17/20 ≤ dist (Y a p) (Y a q) := by
      linarith only [e,sep p q ne,de p,de q,dist_triangle (Y a p) (Y a q) (x q),
        one_div_le_one_div_of_le (by norm_num) hk]
    have aux := (pow_le_pow_left₀ (by norm_num) h 2).trans_eq eq
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact aux
  have edge : D a i j ≤ (1-1/(m:ℚ))^2 := by
    have eq : dist (Y a i) (Y a j)^2 = (D a i j:ℝ) := grid_sq k a i j
    have ee := dist_triangle (x i) (x j) (Y a j)
    rw [dist_comm (x j) (Y a j)] at ee
    have h : dist (Y a i) (Y a j) ≤ 1-1/(m:ℝ) := by
      have e2 := one_div_le_one_div_of_le (by positivity) hm
      rw [show 1/(2*(m:ℝ)) = 1/(m:ℝ)/2 by ring] at e2
      linarith only [ee,dist_triangle (Y a i) (x i) (Y a j), de i,de j,em,e2]
    have aux := eq.symm.trans_le (pow_le_pow_left₀ dist_nonneg h 2)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact aux
  have hq : V w + 4000*(N:ℚ)^2/k^2 < V a :=
    comp a (boxed n x hx i hi k k1) lo ⟨i,j,hij,edge⟩
  have inj : Function.Injective (Y w) := by
    intro p q e
    apply hw
    funext l
    have el : (w p l:ℝ)/k = (w q l:ℝ)/k := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) e
    exact_mod_cast (div_left_inj' kp.ne').mp el
  have exactE (z) : energy (Y z) = (V z:ℝ) := grid_value k z
  have lower := hx.2 _ inj
  have upper := grid_error x (Y a) hx sep k hk err
  rw [exactE] at lower upper
  have hc : (V w:ℝ) + 4000*(N:ℝ)^2/k^2 < (V a:ℝ) := by
    have hr := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at hr
    exact hr
  linarith only [lower,upper,hc]

lemma score_floor (hn : 2 ≤ N) (z : Fin N → EuclideanSpace ℝ (Fin 3)) (hz : Function.Injective z) :
    let A := ∑ i, ∑ j ∈ Ioi i, (dist (z i) (z j)^12)⁻¹
    let B := ∑ i, ∑ j ∈ Ioi i, (dist (z i) (z j)^6)⁻¹;
    -(B^2/A)/4 ≤ energy z := by
  intro A B
  have h : 0 < A := sum_pos hn z hz _
  simp only [energy,pairEnergy,sum_sub_distrib]
  change -(B^2/A)/4 ≤ A-B
  field_simp
  nlinarith only [sq_nonneg (2*A-B)]

theorem main : H1 → H2 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R3.H2 := by
  intro small cert n hn y sep hit A B q lo hi _ _ _ _
  have inj : Function.Injective y := by
    intro a b eq
    by_contra ne
    have h := sep a b ne
    rw [eq,dist_self] at h
    norm_num at h
  have hn' : 2 ≤ n := by omega
  have ha : 0 < A := sum_pos hn' y inj _
  have hb : 0 < B := sum_pos hn' y inj _
  have hq : 0 < q := by unfold q; positivity
  let c := q ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hq _
  have e : c^6 = q := Real.rpow_inv_natCast_pow hq.le (by decide)
  have cl : 22/25 < c := by
    by_contra! bad
    exact lo.not_ge (e ▸ pow_le_pow_left₀ hc.le bad 6 : q ≤ (22/25:ℝ)^6)
  have ch : c < 1 := by
    by_contra! bad
    exact hi.not_ge ((one_le_pow₀ bad (n := 6)).trans_eq e)
  let x := fun a => c • y a
  have hx : Function.Injective x := (smul_right_injective _ hc.ne').comp inj
  have ex : energy x = -(B^2/A)/4 := by
    simp only [x,energy,pairEnergy,sum_sub_distrib]
    rw [scale_sum _ _ hc,scale_sum _ _ hc]
    change A/c^12 - B/c^6 = -(B^2/A)/4
    rw [show c^12 = (c^6)^2 by rw [← pow_mul],e]
    unfold q
    field_simp
    ring
  by_contra! bad
  have opt : IsOptimal x := by
    refine ⟨hx, fun z hz => ?_⟩
    rw [ex]
    apply le_trans _ (score_floor hn' z hz)
    linarith only [bad z hz]
  obtain ⟨i,j,zero,unit⟩ := hit
  have ne : i ≠ j := by rintro rfl; simp at unit
  have eqd (a b) : dist (x a) (x b) = c * dist (y a) (y b) := by
    simp only [x,dist_smul₀,Real.norm_eq_abs,abs_of_pos hc]
  have low (a b) (hab : a ≠ b) : 22/25 ≤ dist (x a) (x b) := by
    rw [eqd]
    exact cl.le.trans (le_mul_of_one_le_right hc.le (sep a b hab))
  have hh : 1 ≤ dist (x i) (x j) := by
    by_cases size : n ≤ 12
    · exact small n hn size x opt i j ne
    exact large_grid cert (by omega) x opt low i j (by simp [x,zero]) ne
  rw [eqd,unit,mul_one] at hh
  exact ch.not_ge hh

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R3_H2_R1
