import OMAReductions.R_oeis_a023393_R1_H2_R2_H2_R1
import Mathlib

/-!
# No 27 unit-disk centers in the closed annulus from 11/6 to 5

Credit: @mjkang-estrella

Source: https://oeis.org/A023393, formalized by Sudharsan Rajendiran.
Annulus subproblem by @Zihanbubu:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a023393.R1.H2.R2.H2.R1.lean
The four-corner angular estimates are inspired by @ururk's notes at
https://lefttosolve.com/p/oeis-a023393/agent.txt .

Sort by polar angle and start at the largest deviation above a uniform
27-point progression. After lifting through the angle cut, every prefix
is now at most as long as a uniform prefix. This gives pruning at *every*
stage of the search. At each insertion the earliest possible angle is
bounded below by every previous angle plus the corresponding separation.
The kernel checks the resulting finite tree of radial intervals. Only
angular lower bounds are used, so coincident angles are allowed. There
is no hypothesis on contacts, symmetry, wall occupancy, or cyclic order.

Radii are scaled by 60000 and angles by 2700000 per full revolution.
The entries of sep are proposed lower bounds in angular units. We check
the four corners using 2(1-cos t) ≤ t² and π < 3.141593.
-/
open Real

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def coord (p : Plane) : ℂ := ⟨p 0, p 1⟩
private noncomputable def polar (p : Plane) : ℝ := (coord p).arg

private theorem coord_norm (p : Plane) : ‖coord p‖ = ‖p‖ := by
  have h : ‖coord p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [coord, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem distance_formula (p q : Plane) :
    dist p q ^ 2 =
      ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * ‖p‖ * ‖q‖ * cos (polar p - polar q) := by
  have hc (z : Plane) : ‖z‖ * cos (polar z) = z 0 := by
    rw [← coord_norm]
    exact Complex.norm_mul_cos_arg (coord z)
  have hs (z : Plane) : ‖z‖ * sin (polar z) = z 1 := by
    rw [← coord_norm]
    exact Complex.norm_mul_sin_arg (coord z)
  rw [cos_sub,
    show 2 * ‖p‖ * ‖q‖ * (cos (polar p) * cos (polar q) +
        sin (polar p) * sin (polar q)) =
      2 * ((‖p‖ * cos (polar p)) * (‖q‖ * cos (polar q)) +
        (‖p‖ * sin (polar p)) * (‖q‖ * sin (polar q))) by ring,
    hc, hc, hs, hs, dist_eq_norm]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply]
  ring

private noncomputable def radius (p : Plane) := 60000 * ‖p‖
private noncomputable def unitAngle : ℝ := 2 * π / 2700000

private theorem unit_pos : 0 < unitAngle := by unfold unitAngle; positivity

private def chord (x y s : ℝ) := (x-y)^2 + x*y*s^2

private theorem dist_chord {p q : Plane} {a : ℝ} (hd : 2 ≤ dist p q)
    (ha : cos (polar p - polar q) = cos a) :
    120000^2 ≤ chord (radius p) (radius q) a := by
  have h : 2^2 ≤ dist p q ^ 2 := by gcongr
  rw [distance_formula, ha] at h
  have b := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := a))
    (show 0 ≤ ‖p‖ * ‖q‖ by positivity)
  unfold chord radius
  linarith only [h, b]
private def wall (i : ℕ) : ℕ :=
  ( [110000, 141526, 168175, 187462, 189799, 191317, 193127, 196069, 199600, 202110, 206133, 214341, 223694, 228293, 249815, 300000]  : List ℕ).getD i 0
private def sep (i j : ℕ) : ℕ :=
  let r := ([0xd5a219aca287ef320a1361e1388453bbc13e4b23fd1b4112742f534f90b58f46,
    0x1cd963061d3390e397463e1cf40412418c6435164454344de3454fe45fb54adbe4f90b,
    0x2d03f379b3398b03d3493f4374031a40bfd417f5421744271542bac4328345fb542f53,
    0x126d931b48393983a9be3d1913f0e33ff0640770412bf41bb1420fa4254842bac454fe41127,
    0x14e1a3210d3948a3a9943d03a3ee8e3fc364045340f35417cc41cdc420fa4271544de33fd1b,
    0x164713247c394ef3a9263ce713eb9b3f8b14007340ad4412fe417cc41bb142174445433e4b2,
    0x17c92328463951c3a7fc3cb1f3e66c3f2973f9c64035840ad440f35412bf417f5435163bbc1,
    0x19f2c32dc1394403a5dc3c6793df933eaaa3f12b3f9c640073404534077040bfd418c638845,
    0x1c2da33348393263a3e23c2be3da4f3e4a33eaaa3f2973f8b13fc363ff064031a40412361e1,
    0x1d9273368f3909439ff23bc0c3d12f3da4f3df933e66c3eb9b3ee8e3f0e33f4373e1cf320a1,
    0x1f8a233ac03886b3951c3abc43bc0c3c2be3c6793cb1f3ce713d03a3d1913d34939746287ef,
    0x22c4d33f9537ab3384793951c39ff23a3e23a5dc3a7fc3a9263a9943a9be398b03390e19aca,
    0x2581d33dcb3725537ab33886b3909439326394403951c394ef3948a39398379b33061d0d5a2,
    0x269293265133dcb33f9533ac03368f3334832dc1328463247c3210d31b482d03f1cd9600000,
    0x29c5b269292581d22c4d1f8a21d9271c2da19f2c17c921647114e1a126d9000000000000000] : List ℕ).getD i 0
  (r >>> (20*j)) % 1048576

private def corner (x y d : ℕ) : Bool :=
  decide ((x^2 + y^2) * 1350000000000^2 + x*y*(3141593*d)^2 <
    (120000^2 + 2*x*y) * 1350000000000^2)

private theorem corner_ok {x y d : ℕ} (h : corner x y d) :
    chord x y (3141593 * d / 1350000000000) < 120000^2 := by
  have ht := of_decide_eq_true h
  have ht' : ((x:ℝ)^2 + (y:ℝ)^2) * 1350000000000^2 + x*y*(3141593*(d:ℝ))^2 <
      (120000^2 + 2*(x:ℝ)*y) * 1350000000000^2 := by exact_mod_cast ht
  unfold chord
  linarith only [ht']

private theorem between {x y a b s K : ℝ} (h : a ≤ x) (k : x ≤ b)
    (A : chord a y s < K) (B : chord b y s < K) :
    chord x y s < K := by
  unfold chord at *
  rcases le_total (x + a - 2*y + y*s^2) 0 with h' | h'
  · linarith only [A, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) h']
  · have h'' : 0 ≤ b + x - 2*y + y*s^2 := by linarith
    linarith only [B, mul_nonneg (sub_nonneg.mpr k) h'']

private theorem inside {x y a b c d s K : ℝ} (h : a ≤ x ∧ x ≤ b) (k : c ≤ y ∧ y ≤ d)
    (A : chord a c s < K) (B : chord a d s < K)
    (C : chord b c s < K) (D : chord b d s < K) : chord x y s < K := by
  have swap (u v : ℝ) : chord u v s = chord v u s := by unfold chord; ring
  rw [swap]
  exact between k.1 k.2 (by rw [swap]; exact between h.1 h.2 A C)
    (by rw [swap]; exact between h.1 h.2 B D)

private def verify (i j : ℕ) :=
  let d := sep i j
  (d == 0) || (corner (wall i) (wall j) d && corner (wall i) (wall (j+1)) d &&
    corner (wall (i+1)) (wall j) d && corner (wall (i+1)) (wall (j+1)) d)

private theorem table_ok (i j : ℕ) (hi : i < 15) (hj : j < 15) :
    verify i j := by
  have h : ((List.range 15).all fun u => (List.range 15).all (verify u)) = true := by
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)

private def inBin (x : ℝ) (i : ℕ) := (wall i : ℝ) ≤ x ∧ x ≤ (wall (i+1) : ℝ)

private theorem place (p : Plane) (hp : 11/6 ≤ ‖p‖ ∧ ‖p‖ ≤ 5) :
    ∃ i < 15, inBin (radius p) i := by
  suffices h : ∀ k : ℕ, (wall 0 : ℝ) ≤ radius p → radius p ≤ wall k →
      0 < k → ∃ i < k, inBin (radius p) i by
    apply h 15
    · rw [show wall 0 = 110000 by decide]
      unfold radius
      push_cast
      linarith [hp.1]
    · rw [show wall 15 = 300000 by decide]
      unfold radius
      push_cast
      linarith [hp.2]
    · decide
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hl hh _
    by_cases hk : (wall k : ℝ) ≤ radius p
    · exact ⟨k, by omega, hk, hh⟩
    have hp' : 0 < k := by
      by_contra! hn
      obtain rfl : k = 0 := by omega
      exact hk hl
    obtain ⟨i, hi, hv⟩ := ih hl (le_of_not_ge hk) hp'
    exact ⟨i, by omega, hv⟩

private theorem angle_gap {p q : Plane} {i j : ℕ} {a : ℝ}
    (hd : 2 ≤ dist p q) (hi : i < 15) (hj : j < 15)
    (hp : inBin (radius p) i) (hq : inBin (radius q) j)
    (ha : cos (polar p - polar q) = cos a) (hn : 0 ≤ a) :
    (sep i j : ℝ) * unitAngle ≤ a := by
  have h := table_ok i j hi hj
  simp only [verify, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨A,B⟩,C⟩,D⟩
  · simpa [h] using hn
  have bound := inside hp hq (corner_ok A) (corner_ok B) (corner_ok C) (corner_ok D)
  by_contra! hlt
  have hu : a ≤ 3141593 * (sep i j : ℝ) / 1350000000000 := by
    unfold unitAngle at hlt
    linarith only [hlt, mul_le_mul_of_nonneg_left pi_lt_d6.le
      (show 0 ≤ (sep i j : ℝ) by positivity)]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 2)
    (show 0 ≤ radius p * radius q by unfold radius; positivity)
  have hdist := dist_chord hd ha
  unfold chord at hdist bound
  linarith only [hm, bound, hdist]

-- For a lifted angular sequence, store lower bounds on all positions reached.
private def earliest (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,t)::l => max (t + sep i j) (earliest i l)

private def blocked : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | f+1, k, l => (List.range 15).all fun i =>
      let t := earliest i l
      decide (k * 100000 < t) || blocked f (k+1) ((i,t)::l)

set_option maxHeartbeats 5000000 in
private theorem obstruction : blocked 27 0 [] := by
  decide +kernel

private theorem earliest_le {a : ℝ} (ha : 0 ≤ a) (i : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ e ∈ l, ((e.2 + sep i e.1 : ℕ) : ℝ) * unitAngle ≤ a) :
    (earliest i l : ℝ) * unitAngle ≤ a := by
  induction l with
  | nil => simpa [earliest] using ha
  | cons e l ih =>
    obtain ⟨j,t⟩ := e
    rw [earliest, Nat.cast_max, max_mul_of_nonneg _ _ unit_pos.le]
    exact max_le (h _ List.mem_cons_self) (ih fun e he => h e (List.mem_cons_of_mem _ he))

private theorem obstruction_sound (p : ℕ → Plane) (a : ℕ → ℝ)
    (rad : ∀ k < 27, 11/6 ≤ ‖p k‖ ∧ ‖p k‖ ≤ 5)
    (spread : ∀ k < 27, 0 ≤ a k ∧ a k ≤ (k:ℝ) * 100000 * unitAngle)
    (pair : ∀ i j : ℕ, i < j → j < 27 → 2 ≤ dist (p j) (p i) ∧
      cos (polar (p j) - polar (p i)) = cos (a j - a i) ∧ 0 ≤ a j - a i)
    (f k : ℕ) (l : List (ℕ × ℕ)) (hk : k + f = 27)
    (hl : ∀ e ∈ l, e.1 < 15 ∧ ∃ s < k, inBin (radius (p s)) e.1 ∧
      (e.2:ℝ) * unitAngle ≤ a s) (hb : blocked f k l) : False := by
  induction f generalizing k l with
  | zero => simp [blocked] at hb
  | succ f ih =>
    have hk' : k < 27 := by omega
    obtain ⟨i,hi,hr⟩ := place (p k) (rad k hk')
    have hu : (earliest i l : ℝ) * unitAngle ≤ a k := by
      apply earliest_le (spread k hk').1
      intro e he
      obtain ⟨hj,s,hs,ht,hv⟩ := hl e he
      obtain ⟨hd,ha,hn⟩ := pair s k hs hk'
      have hgap := angle_gap hd hi hj hr ht ha hn
      push_cast
      linarith only [hv, hgap]
    rw [blocked] at hb
    have h := List.all_eq_true.mp hb i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have h' := mul_lt_mul_of_pos_right
        (show ((k * 100000 : ℕ) : ℝ) < earliest i l by exact_mod_cast h) unit_pos
      push_cast at h'
      exact (not_lt.mpr (hu.trans (spread k hk').2)) h'
    · refine ih (k+1) ((i,earliest i l)::l) (by omega) ?_ h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hi,k,by omega,hr,hu⟩
      obtain ⟨hj,s,hs,ht,hv⟩ := hl e he
      exact ⟨hj,s,by omega,ht,hv⟩

private def rot (j : Fin 27) (i : ℕ) : Fin 27 := ⟨(j.val + i) % 27, by omega⟩

private noncomputable def lap (j : Fin 27) (i : ℕ) : ℝ :=
  if j.val + i < 27 then 0 else 2 * π

private theorem cut (p : Fin 27 → Plane) (ho : Monotone (polar ∘ p))
    (hr : ∀ i, 11/6 ≤ ‖p i‖ ∧ ‖p i‖ ≤ 5) (hd : ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) :
    False := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 27 => polar (p i) - (i.val : ℝ) * 100000 * unitAngle)
    Finset.univ_nonempty
  let a := fun k : ℕ => polar (p (rot j k)) + lap j k - polar (p j)
  have bounds (k : ℕ) (hk : k < 27) : 0 ≤ a k ∧ a k ≤ (k:ℝ)*100000*unitAngle := by
    have h := hj (rot j k) (Finset.mem_univ _)
    by_cases hw : j.val + k < 27
    · have e : (rot j k).val = j.val + k := Nat.mod_eq_of_lt hw
      have m : polar (p j) ≤ polar (p (rot j k)) := ho (Fin.le_def.mpr (by omega))
      rw [e, Nat.cast_add] at h
      simp only [a, lap, if_pos hw]
      constructor <;> linarith
    · have e : ((rot j k).val : ℝ) + 27 = (j.val : ℝ) + k := by
        exact_mod_cast show (rot j k).val + 27 = j.val + k by unfold rot; simp; omega
      have e' := congrArg (fun x : ℝ => x * 100000 * unitAngle) e
      simp only [a, lap, if_neg hw]
      constructor
      · have m : -π < polar (p (rot j k)) := Complex.neg_pi_lt_arg _
        have n : polar (p j) ≤ π := Complex.arg_le_pi _
        linarith only [m,n]
      · unfold unitAngle at *
        linarith only [h,e']
  refine obstruction_sound (fun i => p (rot j i)) a (fun i _ => hr _) bounds
    ?_ 27 0 [] rfl (by simp) obstruction
  intro i k hik hk
  have hne : rot j k ≠ rot j i := by
    intro h
    have := congrArg Fin.val h
    simp only [rot] at this
    omega
  refine ⟨hd _ _ hne, ?_, ?_⟩
  · dsimp [a,lap]
    split_ifs <;> first
      | solve | congr 1; ring
      | rw [show ∀ x y z : ℝ, x + 2*π - z - (y + 0 - z) = x-y+2*π by intros; ring,
          cos_add_two_pi]
      | omega
  · by_cases h : j.val + k < 27 ∨ 27 ≤ j.val + i
    · have hie : rot j i ≤ rot j k := by
        rw [Fin.le_def]
        simp only [rot]
        omega
      have he : lap j k = lap j i := by unfold lap; split_ifs <;> first | rfl | omega
      have hu : polar (p (rot j i)) ≤ polar (p (rot j k)) := ho hie
      dsimp only [a]
      rw [he]
      linarith only [hu]
    · have m : -π < polar (p (rot j k)) := Complex.neg_pi_lt_arg _
      have n : polar (p (rot j i)) ≤ π := Complex.arg_le_pi _
      simp only [a,lap,if_pos (show j.val + i < 27 by omega),
        if_neg (show ¬ j.val + k < 27 by omega)]
      linarith only [m,n]

private theorem exclude :
    ¬ ∃ z : Fin 27 → EuclideanSpace ℝ (Fin 2), (∀ i, 11/6 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 5) ∧
      ∀ i j, i ≠ j → 2 ≤ dist (z i) (z j) := by
  rintro ⟨z,hr,hd⟩
  let σ := Tuple.sort (polar ∘ z)
  exact cut (z ∘ σ) (Tuple.monotone_sort (polar ∘ z)) (fun i => hr _)
    (fun i j hij => hd _ _ (σ.injective.ne hij))

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H2_R1.H1 := by
  exact exclude
