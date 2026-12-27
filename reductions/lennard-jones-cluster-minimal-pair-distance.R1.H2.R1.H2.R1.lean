import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1
import Mathlib

-- Credit: @Gallium71
/-!
Two contacts and a displaced vacancy. The geometric comparison is inspired by
Xinglang Zhang and Zhiqing Cui, PC-90225, §2, and the earlier work they cite.
Here we bypass graph connectivity and second derivatives. An exterior pole
at an extreme *nonisolated* center suffices. A sparse remainder is ruled out
using a rank bound, followed by a finite ball count.
-/

namespace OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1
open OMA.S_lennard_jones_cluster_minimal_pair_distance
open OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1
open Finset Metric MeasureTheory
variable {N : ℕ}

lemma two_contacts (x : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin N)) {r : ℝ} (hr : 0 < r)
    (close : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ dist (x i) (x j) ≤ 2*r)
    (inj : Set.InjOn x S) :
    ∃ p : EuclideanSpace ℝ (Fin 3), (∀ k ∈ S, r ≤ dist p (x k)) ∧
      ∃ b ∈ S, ∃ a ∈ S, a ≠ b ∧ dist p (x b) = r ∧ dist p (x a) = r := by
  let T := S.filter fun i => ∃ j ∈ S, i ≠ j ∧ dist (x i) (x j) ≤ 2*r
  obtain ⟨i,hi,h⟩ := close
  obtain ⟨b,hb,hm⟩ := T.exists_max_image (fun k => x k 0) ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨bs,c,cs,ne,dc⟩ := mem_filter.mp hb
  let u := x b + EuclideanSpace.single (0 : Fin 3) r
  have hu : u ∈ sphere (x b) r := by
    simp [u, abs_of_pos hr]
  have lower (k) (hk : k ∈ S.erase b) : r ≤ dist u (x k) := by
    obtain ⟨kn,ks⟩ := mem_erase.mp hk
    by_cases hn : dist (x k) (x b) ≤ 2*r
    · have hmax := hm k (mem_filter.mpr ⟨ks,b,bs,kn,hn⟩)
      have hl : r ≤ (u - x k) 0 := by simp [u]; linarith only [hmax]
      rw [dist_eq_norm]
      exact hl.trans ((le_abs_self _).trans (PiLp.norm_apply_le (u-x k) 0))
    linarith only [hn, mem_sphere.mp hu, dist_triangle_left (x k) (x b) u]
  let d := dist (x c) (x b)
  have hd : 0 < d := dist_pos.mpr fun e => ne (inj bs cs e.symm)
  have he : ‖x c - x b‖ = d := (dist_eq_norm _ _).symm
  let v := x b + (r/d) • (x c - x b)
  have hv : v ∈ sphere (x b) r := by
    rw [mem_sphere, dist_eq_norm, show v - x b = (r/d) • (x c-x b) by unfold v; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he, div_mul_cancel₀ _ hd.ne']
  have hvc : dist v (x c) ≤ r := by
    have e : v - x c = (r/d - 1) • (x c-x b) := by unfold v; rw [sub_smul, one_smul]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, he, ← abs_of_pos hd, ← abs_mul]
    rw [abs_of_pos hd, sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
    rw [dist_comm] at dc
    exact abs_le.mpr ⟨by change d ≤ _ at dc; linarith, by linarith⟩
  have hc : c ∈ S.erase b := mem_erase.mpr ⟨ne.symm,cs⟩
  have hn : (S.erase b).Nonempty := ⟨c,hc⟩
  let f := fun p : EuclideanSpace ℝ (Fin 3) => (S.erase b).inf' hn (fun k => dist p (x k))
  have cf : Continuous f := by
    have h0 := Continuous.finset_inf' (f := fun k (p : EuclideanSpace ℝ (Fin 3)) => dist p (x k)) hn
      (fun _ _ => continuous_id.dist continuous_const)
    convert h0 using 1
    ext p
    simp [f, Finset.inf'_apply]
  have cv : f v ≤ r := (inf'_le (fun k => dist v (x k)) hc).trans hvc
  have cu : r ≤ f u := le_inf' hn _ lower
  have dim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := Module.one_lt_rank_of_one_lt_finrank (by simp)
  obtain ⟨p,hp,eq⟩ := (isPreconnected_sphere dim _ _).intermediate_value hv hu
    cf.continuousOn (show r ∈ Set.Icc (f v) (f u) from ⟨cv,cu⟩)
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_inf' hn (fun k => dist p (x k))
  refine ⟨p,?_,b,bs,a,(mem_erase.mp ha).2,(mem_erase.mp ha).1,mem_sphere.mp hp,ea.symm.trans eq⟩
  intro k hk
  by_cases hkb : k = b
  · subst k; exact (mem_sphere.mp hp).ge
  exact eq.ge.trans (inf'_le (fun l => dist p (x l)) (mem_erase.mpr ⟨hkb,hk⟩))

lemma insertion (x : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin N))
    (close : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ dist (x i) (x j) ≤ 56/25)
    (inj : Set.InjOn x S) :
    ∃ p : EuclideanSpace ℝ (Fin 3), (∀ k ∈ S, p ≠ x k) ∧
      (∑ k ∈ S, pairEnergy (dist p (x k))) ≤ -1/2 := by
  let r := (2:ℝ)^((1:ℝ)/6)
  have hr : 0 < r := by unfold r; positivity
  have he : r^6 = 2 := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hl : 56/25 ≤ 2*r := by
    by_contra! h
    have h1 : r ≤ 28/25 := by linarith
    linarith only [pow_le_pow_left₀ hr.le h1 6, he]
  obtain ⟨i,hi,j,hj,hij,hd⟩ := close
  obtain ⟨p,hp,b,hb,a,ha,ne,eb,ea⟩ := two_contacts x S hr
    ⟨i,hi,j,hj,hij,hd.trans hl⟩ inj
  refine ⟨p,fun k hk => dist_pos.mp (hr.trans_le (hp k hk)),?_⟩
  let g := fun k => pairEnergy (dist p (x k))
  have eg : pairEnergy r = -1/4 := by
    unfold pairEnergy
    rw [show r^12 = 4 by rw [show 12 = 6 * 2 by decide, pow_mul, he]; norm_num, he]
    norm_num
  have neg (k) (hk : k ∈ S) : g k ≤ 0 := by
    have h6 := he.ge.trans (pow_le_pow_left₀ hr.le (hp k hk) 6)
    have ht : 1 ≤ dist p (x k)^6 := by linarith only [h6]
    unfold g pairEnergy
    apply sub_nonpos.mpr
    apply inv_anti₀ (by linarith only [ht])
    rw [show 12 = 6 * 2 by decide, pow_mul]
    exact le_self_pow₀ ht (by decide)
  have hneg : (∑ k ∈ (S.erase b).erase a, g k) ≤ 0 :=
    sum_nonpos fun k hk => neg k (mem_erase.mp (mem_erase.mp hk).2).2
  change S.sum g ≤ _
  rw [← sum_erase_add S g hb, ← sum_erase_add (S.erase b) g (mem_erase.mpr ⟨ne,ha⟩)]
  have ga : g a = -1/4 := by unfold g; rw [ea, eg]
  have gb : g b = -1/4 := by unfold g; rw [eb, eg]
  linarith only [ga,gb,hneg]

-- Subset version of packing from PR #375342.
lemma subset_pack (x : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) {d R : ℝ} (hd : 0 < d) (hr : 0 ≤ R)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ dist (x i) (x j))
    (inside : ∀ i ∈ S, dist c (x i) ≤ R) :
    (S.card : ℝ) * d^3 ≤ (2 * R + d)^3 := by
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have vpos : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have vol (y : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (h : 0 < r) :
      volume.real (ball y r) = r^3 * V := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume y h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [V, measureReal_def]
  let f := fun i => ball (x i) (d/2)
  have dis : (↑S : Set (Fin N)).PairwiseDisjoint f := by
    intro i hiS j hjS h
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have hi := mem_ball.mp hy
    have hj := mem_ball.mp hy'
    linarith only [hi, hj, dist_triangle_left (x i) (x j) y, sep i hiS j hjS h]
  have sub : (⋃ i ∈ S, f i) ⊆ ball c (R + d/2) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
    rw [mem_ball, dist_comm]
    exact lt_of_le_of_lt (dist_triangle _ (x i) _)
      (add_lt_add_of_le_of_lt (inside i hi) ((dist_comm _ _).trans_lt (mem_ball.mp hyi)))
  have h := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), vol c _ (by positivity)] at h
  have hf (i) : volume.real (f i) = (d/2)^3 * V := vol (x i) _ (by positivity)
  simp only [hf, sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ vpos
  linarith only [h]


lemma cheap {d r : ℝ} (hd : 0 < d) (h : d ≤ r) :
    -pairEnergy r ≤ (d^6)⁻¹ := by
  unfold pairEnergy
  linarith only [show 0 ≤ (r^12)⁻¹ by positivity, inv_anti₀ (pow_pos hd 6) (pow_le_pow_left₀ hd.le h 6)]

lemma sparse (x : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin N)) (c : EuclideanSpace ℝ (Fin 3))
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 56/25 ≤ dist (x a) (x b))
    (far : ∀ a ∈ S, 56/25 ≤ dist c (x a)) :
    (∑ a ∈ S, -pairEnergy (dist c (x a))) ≤ 44/100 := by
  let d : ℝ := 56/25
  have hd : 0 < d := by unfold d; norm_num
  have h : 2*(27/d^3)*(d^3)⁻¹ + ((d^3)⁻¹)^2 ≤ 44/100 := by unfold d; norm_num
  refine le_trans (sum_envelope (fun a => dist c (x a)) _ S (by positivity) (by positivity) ?_ ?_) h
  · intro a ha
    rw [inv_pow, ← pow_mul]
    exact cheap hd (far a ha)
  intro T ht j hj hmax
  let r := dist c (x j)
  have dr : d ≤ r := far _ (ht hj)
  have hr : 0 < r := hd.trans_le dr
  have pk := subset_pack x c T hd hr.le
    (fun a ha b hb => sep a (ht ha) b (ht hb)) hmax
  have card : (T.card : ℝ) ≤ (27/d^3)*r^3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : 2*r + d ≤ 3*r := by linarith
    linarith only [pk, pow_le_pow_left₀ (by positivity) h1 3]
  refine (mul_le_mul_of_nonneg_right (cheap hr le_rfl) (sq_nonneg _)).trans ?_
  rw [inv_mul_le_iff₀ (pow_pos hr 6)]
  convert pow_le_pow_left₀ (Nat.cast_nonneg T.card) card 2 using 1
  ring

lemma strong_site (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) (i j : Fin N)
    (hij : i ≠ j) (d : dist (x i) (x j) < 1) (k : Fin N) (ki : k ≠ i) (kj : k ≠ j) :
    (∑ a ∈ univ.erase k, pairEnergy (dist (x k) (x a))) ≤ -1/2 := by
  obtain ⟨p,hp,h⟩ := insertion x (univ.erase k)
    ⟨i,mem_erase.mpr ⟨ki.symm,mem_univ _⟩,j,mem_erase.mpr ⟨kj.symm,mem_univ _⟩,hij,by linarith⟩
    hx.1.injOn
  exact (best_site x hx k p (fun a ha => hp _ (mem_erase.mpr ⟨ha,mem_univ _⟩))).trans h

/-- A short bond forces a second, disjoint bond of length at most twice
the equilibrium distance. The sparse estimate localizes all remaining
centers. Three successive ball counts then contradict N ≥ 13. -/
lemma disjoint_bond (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (d : dist (x i) (x j) < 1) :
    let S := (univ.erase i).erase j
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist (x a) (x b) ≤ 56/25 := by
  intro S
  have sz : S.card = N-1-1 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  by_contra! h
  have sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 56/25 ≤ dist (x a) (x b) :=
    fun a ha b hb ab => (h a ha b hb ab).le
  let W := fun k a => -pairEnergy (dist (x k) (x a))
  have big (k) (hk : k ∈ S) :
      (1:ℝ)/2 ≤ (∑ a ∈ S.erase k, W k a) + W k j + W k i := by
    obtain ⟨kj,hi⟩ := mem_erase.mp hk
    have ki := (mem_erase.mp hi).1
    have ht := strong_site x hx i j hij d k ki kj
    have ii : i ∈ univ.erase k := mem_erase.mpr ⟨ki.symm,mem_univ _⟩
    have jj : j ∈ (univ.erase k).erase i :=
      mem_erase.mpr ⟨hij.symm, mem_erase.mpr ⟨kj.symm,mem_univ _⟩⟩
    have eq : S.erase k = ((univ.erase k).erase i).erase j := by
      ext a; simp [S]; tauto
    rw [eq, sum_erase_add _ _ jj, sum_erase_add _ _ ii]
    unfold W
    rw [sum_neg_distrib]
    linarith
  have localize (k) (hk : k ∈ S) : dist (x k) (x i) < 9/5 ∨ dist (x k) (x j) < 9/5 := by
    have hw := sparse x (S.erase k) (x k)
      (fun a ha b hb => sep a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
      (fun a ha => sep k hk a (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm)
    by_contra! hh
    have ht := big k hk
    unfold W at ht
    linarith only [hw,ht,cheap (by norm_num) hh.1,cheap (by norm_num) hh.2]
  let c := x i + (1/2 : ℝ) • (x j - x i)
  have ci : dist (x i) c ≤ 1/2 := by
    rw [dist_comm, dist_eq_norm, show c - x i = (1/2 : ℝ) • (x j-x i) by unfold c; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← dist_eq_norm, dist_comm]
    linarith
  have cj : dist (x j) c ≤ 1/2 := by
    have e : c - x j = (1/2 : ℝ) • (x i-x j) := by unfold c; module
    rw [dist_comm, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      ← dist_eq_norm]
    linarith
  have bound := subset_pack x c S (by norm_num) (by norm_num : (0:ℝ) ≤ 23/10) sep (by
    intro k hk
    rw [dist_comm]
    rcases localize k hk with hi|hj
    · linarith only [hi,ci,dist_triangle (x k) (x i) c]
    · linarith only [hj,cj,dist_triangle (x k) (x j) c])
  have b28 : S.card ≤ 28 := by
    have : (S.card : ℝ) < 29 := by linarith only [bound]
    have : S.card < 29 := by exact_mod_cast this
    omega
  have step (m l : ℕ) (R : ℝ) (hr : 0 < R)
      (hcost : ((m:ℝ)-1)*(((56:ℝ)/25)^6)⁻¹ + 1/4 + (R^6)⁻¹ < 1/2)
      (hsize : (2*R+56/25)^3 < ((l:ℝ)+1)*(56/25)^3)
      (hm : S.card ≤ m) : S.card ≤ l := by
    have inside (k) (hk : k ∈ S) : dist (x i) (x k) ≤ R := by
      rw [dist_comm]
      by_contra! bad
      have hv : (∑ a ∈ S.erase k, W k a) ≤ ((m:ℝ)-1)*(((56:ℝ)/25)^6)⁻¹ := by
        have hcard : ((S.erase k).card : ℝ) ≤ (m:ℝ)-1 := by
          have eq : (S.erase k).card + 1 ≤ m := by rw [card_erase_add_one hk]; exact hm
          exact le_sub_iff_add_le.mpr (by exact_mod_cast eq)
        have h0 := (S.erase k).sum_le_card_nsmul (W k) (((56/25:ℝ)^6)⁻¹)
          (fun a ha => cheap (by norm_num) (sep k hk a (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm))
        rw [nsmul_eq_mul] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
      have ht := big k hk
      unfold W at hv ht
      linarith only [ht,hv,cap_quarter (dist (x k) (x j)),cheap hr bad.le,hcost]
    have hp := (subset_pack x (x i) S (by norm_num) hr.le sep inside).trans_lt hsize
    have hlt := lt_of_mul_lt_mul_right hp (by norm_num)
    have hlt' : S.card < l+1 := by exact_mod_cast hlt
    omega
  have b16 := step 28 16 (7/4) (by norm_num) (by norm_num) (by norm_num) b28
  have b11 := step 16 11 (71/50) (by norm_num) (by norm_num) (by norm_num) b16
  have b10 := step 11 10 (34/25) (by norm_num) (by norm_num) (by norm_num) b11
  omega

lemma change_site (x z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (same : ∀ k, k ≠ i → z k = x k) :
    energy z - energy x =
      (∑ k ∈ univ.erase i, pairEnergy (dist (z i) (x k))) -
      (∑ k ∈ univ.erase i, pairEnergy (dist (x i) (x k))) := by
  have h := split_site z i
  have eq : (∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, pairEnergy (dist (z a) (z b))) =
      ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, pairEnergy (dist (x a) (x b)) := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [same a (mem_erase.mp ha).1, same b (mem_erase.mp hb).1]
  have eq' : (∑ k ∈ univ.erase i, pairEnergy (dist (z i) (z k))) =
      ∑ k ∈ univ.erase i, pairEnergy (dist (z i) (x k)) := by
    refine sum_congr rfl fun k hk => ?_
    rw [same k (mem_erase.mp hk).1]
  dsimp only at h
  rw [eq, eq'] at h
  have h' := split_site x i
  dsimp only at h'
  linarith only [h,h']

/-- Replace *both* endpoints with an arbitrary new center and a two-contact insertion. -/
lemma vacancy (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (d : dist (x i) (x j) < 1) :
    let S := (univ.erase i).erase j
    ∀ p : EuclideanSpace ℝ (Fin 3), (∀ k ∈ S, p ≠ x k) →
      pairEnergy (dist (x i) (x j)) + 1/2 ≤
        ∑ k ∈ S, (pairEnergy (dist p (x k)) - pairEnergy (dist (x i) (x k)) -
          pairEnergy (dist (x j) (x k))) := by
  intro S p hp
  let z := Function.update x j p
  have zj : z j = p := Function.update_self _ _ _
  have zo (a) (h : a ≠ j) : z a = x a := Function.update_of_ne h _ _
  have inj : Set.InjOn z (↑(univ.erase i) : Set (Fin N)) := by
    intro a ha b hb eq
    by_cases h : a = j
    · subst a
      by_contra hn
      exact hp b (mem_erase.mpr ⟨(Ne.symm hn),hb⟩) (by rwa [zj, zo b (Ne.symm hn)] at eq)
    by_cases h' : b = j
    · subst b
      rw [zo a h,zj] at eq
      exact (hp a (mem_erase.mpr ⟨h,ha⟩) eq.symm).elim
    exact hx.1 (by rwa [zo a h,zo b h'] at eq)
  obtain ⟨a,ha,b,hb,ab,hd⟩ := disjoint_bond n x hx i j hij d
  rw [← zo a (mem_erase.mp ha).1, ← zo b (mem_erase.mp hb).1] at hd
  obtain ⟨q,hq,cost⟩ := insertion z (univ.erase i)
    ⟨a,(mem_erase.mp ha).2,b,(mem_erase.mp hb).2,ab,hd⟩ inj
  let y := Function.update z i q
  have yi : y i = q := Function.update_self _ _ _
  have yo (a) (h : a ≠ i) : y a = z a := Function.update_of_ne h _ _
  have hy : Function.Injective y := by
    intro a b eq
    by_cases h : a = i
    · subst a
      by_contra hn
      exact hq b (mem_erase.mpr ⟨(Ne.symm hn),mem_univ _⟩) (by rwa [yi, yo b (Ne.symm hn)] at eq)
    by_cases h' : b = i
    · subst b
      rw [yo a h,yi] at eq
      exact (hq a (mem_erase.mpr ⟨h,mem_univ _⟩) eq.symm).elim
    exact inj (mem_erase.mpr ⟨h,mem_univ _⟩) (mem_erase.mpr ⟨h',mem_univ _⟩)
      (by rwa [yo a h,yo b h'] at eq)
  have e1 := change_site x z j zo
  have e2 := change_site z y i yo
  have ii : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
  have jj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have se : (univ.erase j).erase i = S := erase_right_comm
  rw [zj, ← sum_erase_add _ _ ii, ← sum_erase_add _ (fun k => pairEnergy (dist (x j) (x k))) ii,
    se,dist_comm (x j) (x i)] at e1
  have eq : (∑ k ∈ S, pairEnergy (dist (x i) (z k))) =
      ∑ k ∈ S, pairEnergy (dist (x i) (x k)) :=
    sum_congr rfl fun k hk => by rw [zo k (mem_erase.mp hk).1]
  rw [yi,zo i hij, ← sum_erase_add _ (fun k => pairEnergy (dist (x i) (z k))) jj,
      zj,dist_comm (x i) p,eq] at e2
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [e1,e2,cost,hx.2 y hy]

open Filter
open scoped Topology InnerProductSpace

-- Adapted from derivativeV and sqDerivative by @bigdog69-lab in
-- proofs/lennard-jones-cluster-minimal-pair-distance.R2.H1.lean.
lemma radial (a b v : EuclideanSpace ℝ (Fin 3)) (hne : a ≠ b) :
    HasDerivAt (fun t : ℝ => pairEnergy (dist (a + t • v) b))
      (6 * ((dist a b ^ 6 - 2) * ⟪v,a-b⟫_ℝ / dist a b ^ 14)) 0 := by
  let g := fun t : ℝ => dist (a + t • v) b
  have g0 : g 0 = dist a b := by simp [g]
  have h : 0 < g 0 := g0.symm ▸ dist_pos.mpr hne
  have hg : HasDerivAt (fun t => g t ^ 2) (2*⟪v,a-b⟫_ℝ) 0 := by
    have he : (fun t => g t ^ 2) =
        (fun t : ℝ => ‖a-b‖^2 + t*(2*⟪v,a-b⟫_ℝ) + t^2 * ‖v‖^2) := by
      funext t
      unfold g
      rw [dist_eq_norm, show a + t • v - b = t • v + (a-b) by abel,
        norm_add_sq_real,real_inner_smul_left]
      rw [← real_inner_self_eq_norm_sq (t • v),real_inner_smul_left,
        real_inner_smul_right,real_inner_self_eq_norm_sq]
      ring
    rw [he]
    have ht := hasDerivAt_id' (0:ℝ)
    have hc := hasDerivAt_const (0:ℝ) (‖a-b‖^2)
    have hlin := ht.mul_const (2*⟪v,a-b⟫_ℝ)
    have hsq := (ht.fun_pow 2).mul_const (‖v‖^2)
    simpa only [Nat.cast_ofNat, one_mul, zero_add, zero_mul, add_zero,
      show 2-1=1 from rfl,pow_one,mul_zero] using! (hc.add hlin).add hsq
  have h6 := (hg.fun_pow 6).fun_inv (by change (g 0 ^ 2) ^ 6 ≠ 0; positivity)
  have h3 := (hg.fun_pow 3).fun_inv (by change (g 0 ^ 2) ^ 3 ≠ 0; positivity)
  have he : (fun t => pairEnergy (g t)) =
      (fun t => ((g t ^ 2)^6)⁻¹ - ((g t ^ 2)^3)⁻¹) := by
    funext t
    simp only [pairEnergy,← pow_mul]
  change HasDerivAt (fun t => pairEnergy (g t)) _ _
  rw [he, ← g0]
  convert! h6.sub h3 using 1
  norm_num
  field_simp
  ring

lemma balance (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x) (i : Fin N) (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ k ∈ univ.erase i, (dist (x i) (x k) ^ 6 - 2) *
      ⟪v,x i - x k⟫_ℝ / dist (x i) (x k) ^ 14) = 0 := by
  let f := fun t : ℝ => ∑ k ∈ univ.erase i, pairEnergy (dist (x i + t • v) (x k))
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, k ≠ i → x i + t • v ≠ x k := by
    refine eventually_all.mpr fun k => ?_
    by_cases h : k = i
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    have hc : ContinuousAt (fun t : ℝ => x i + t • v) 0 := by fun_prop
    exact (hc.eventually_ne (show x i + (0:ℝ) • v ≠ x k by simpa using hx.1.ne (Ne.symm h))).mono
      fun _ hne _ => hne
  have station : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t
    exact good.mono fun t ht => by simpa [f] using best_site x hx i (x i + t • v) ht
  have der : HasDerivAt f (∑ k ∈ univ.erase i, 6 * ((dist (x i) (x k) ^ 6 - 2) *
      ⟪v,x i - x k⟫_ℝ / dist (x i) (x k) ^ 14)) 0 :=
    HasDerivAt.fun_sum (A := fun k (t : ℝ) => pairEnergy (dist (x i + t • v) (x k)))
      fun k hk => radial _ _ _ (hx.1.ne (mem_erase.mp hk).1.symm)
  have eq := station.hasDerivAt_eq_zero der
  rw [← mul_sum] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

lemma half_site (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (d : dist (x i) (x j) < 1) :
    (∑ k ∈ univ.erase i, pairEnergy (dist (x i) (x k))) ≤ -1/2 := by
  obtain ⟨a,ha,b,hb,ab,hab⟩ := disjoint_bond n x hx i j hij d
  obtain ⟨p,hp,h⟩ := insertion x (univ.erase i)
    ⟨a,(mem_erase.mp ha).2,b,(mem_erase.mp hb).2,ab,hab⟩ hx.1.injOn
  exact (best_site x hx i p (fun k hk => hp _ (mem_erase.mpr ⟨hk,mem_univ _⟩))).trans h

lemma size_barrier (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) (d : dist (x i) (x j) < 1) :
    4 * pairEnergy (dist (x i) (x j)) + 4 ≤ (N:ℝ) := by
  have h := half_site n x hx i j hij d
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [← sum_erase_add _ _ hj] at h
  have bound := ((univ.erase i).erase j).sum_le_card_nsmul
    (fun k => -pairEnergy (dist (x i) (x k))) ((1/2:ℝ)^2) (fun k _ => cap_quarter _)
  rw [sum_neg_distrib, nsmul_eq_mul,card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at bound
  linarith only [bound,h]

lemma repulsive {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) :
    pairEnergy s ≤ pairEnergy r := by
  have hp := hr.trans_le hrs
  have h := inv_anti₀ (pow_pos hr 6) (pow_le_pow_left₀ hr.le hrs 6)
  have h1 : 1 ≤ (s^6)⁻¹ := by
    simpa using inv_anti₀ (pow_pos hp 6) (pow_le_pow_left₀ hp.le hs 6)
  unfold pairEnergy
  rw [show 12 = 6 * 2 by decide,pow_mul,pow_mul,← inv_pow (s^6) 2,← inv_pow (r^6) 2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (r^6)⁻¹ + (s^6)⁻¹ - 1 by linarith)]

lemma small_cluster (n : 13 ≤ N) (m : N ≤ 14) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j) : 7/8 < dist (x i) (x j) := by
  by_contra! bad
  have h := repulsive (dist_pos.mpr (hx.1.ne hij)) bad (by norm_num)
  have h1 := size_barrier n x hx i j hij (by linarith)
  have h2 : (N:ℝ) ≤ 14 := by exact_mod_cast m
  norm_num [pairEnergy] at h h1
  linarith only [h,h1,h2]

lemma shifted (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (sep : ∀ a b, a ≠ b → 3/4 < dist (x a) (x b)) (d : dist (x i) (x j) < 1)
    (k : Fin N) (hk : k ∈ (univ.erase i).erase j) :
    x j + (9/64:ℝ) • (x i - x j) ≠ x k := by
  intro eq
  have h := sep k j (mem_erase.mp hk).1
  rw [← eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num), ← dist_eq_norm] at h
  linarith only [h,d]

/-- A two-center packing question. Only the two axial forces and two
fixed displacements occur. See Zhang and Cui, PC-90225, §§2–5. -/
def H1 : Prop :=
  ∀ n : ℕ, 15 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3), ∀ i j : Fin n, i ≠ j →
    let d := dist (x i) (x j)
    3/4 < d → d ≤ 7/8 → (∀ a b, a ≠ b → d ≤ dist (x a) (x b)) →
    let test := fun a b : Fin n =>
      let p := x b + (9/64 : ℝ) • (x a - x b)
      ((∑ k ∈ univ.erase b, (dist (x b) (x k)^6 - 2) *
        ⟪x b-x a,x b-x k⟫_ℝ / dist (x b) (x k)^14) = 0) ∧
      pairEnergy (dist (x a) (x b)) + 1/2 ≤
        ∑ k ∈ (univ.erase a).erase b, (pairEnergy (dist p (x k)) -
          pairEnergy (dist (x a) (x k)) - pairEnergy (dist (x b) (x k)))
    test i j → test j i → False

/-- The remaining comparison problem above 7/8. The test configuration
has zero forces and satisfies all one-site and displaced vacancy tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
    (∀ a b, a ≠ b → 7/8 < dist (x a) (x b)) →
    (∃ i j, i ≠ j ∧ dist (x i) (x j) < 1) →
    (∀ i, (∑ k ∈ univ.erase i, pairEnergy (dist (x i) (x k))) ≤ -1/2) →
    (∀ i (v : EuclideanSpace ℝ (Fin 3)), (∑ k ∈ univ.erase i, (dist (x i) (x k)^6 - 2) *
      ⟪v,x i - x k⟫_ℝ / dist (x i) (x k)^14) = 0) →
    (∀ i (p : EuclideanSpace ℝ (Fin 3)), (∀ k, k ≠ i → p ≠ x k) →
      (∑ k ∈ univ.erase i, pairEnergy (dist (x i) (x k))) ≤
        ∑ k ∈ univ.erase i, pairEnergy (dist p (x k))) →
    (∀ i j, i ≠ j → dist (x i) (x j) < 1 →
      ∀ p : EuclideanSpace ℝ (Fin 3), (∀ k ∈ (univ.erase i).erase j, p ≠ x k) →
      pairEnergy (dist (x i) (x j)) + 1/2 ≤
        ∑ k ∈ (univ.erase i).erase j, (pairEnergy (dist p (x k)) -
          pairEnergy (dist (x i) (x k)) - pairEnergy (dist (x j) (x k)))) →
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y < energy x

lemma raise_bound (h1 : H1) (n : 13 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (sep : ∀ i j, i ≠ j → 3/4 < dist (x i) (x j))
    (a b : Fin N) (ab : a ≠ b) : 7/8 < dist (x a) (x b) := by
  by_cases sm : N ≤ 14
  · exact small_cluster n sm x hx a b ab
  by_contra! bad
  let T := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hm : (a,b) ∈ T := by simp [T,ab]
  obtain ⟨⟨i,j⟩,hp,hmin⟩ := T.exists_min_image (fun t => dist (x t.1) (x t.2)) ⟨_,hm⟩
  have ij : i ≠ j := (mem_filter.mp hp).2
  have hu : dist (x i) (x j) ≤ 7/8 := (hmin _ hm).trans bad
  have d : dist (x i) (x j) < 1 := by linarith
  have d' : dist (x j) (x i) < 1 := by rwa [dist_comm]
  exact h1 N (by omega) x i j ij (sep i j ij) hu
    (fun u v h => hmin (u,v) (by simp [T,h]))
    ⟨balance x hx j _,vacancy n x hx i j ij d _ (shifted x i j sep d)⟩
    ⟨balance x hx i _,vacancy n x hx j i ij.symm d' _ (shifted x j i sep d')⟩

theorem main : H1 → H2 → OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1.H2 := by
  intro h1 h2 n hn S A B x hinj sep short vir _ _
  by_contra! fail
  have optimal : IsOptimal x := by
    refine ⟨hinj,?_⟩
    intro y hy
    have ex : energy x = B x - A x := by rw [flat_energy,sum_sub_distrib]
    have ey : energy y = B y - A y := by rw [flat_energy,sum_sub_distrib]
    have hb : 0 < B y := (best_scale y hy (by omega)).2.1
    rw [ex,ey,vir]
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [fail y hy,sq_nonneg (A y - 2*B y)]
  have sites (k) : (∑ a ∈ univ.erase k, pairEnergy (dist (x k) (x a))) ≤ -1/2 := by
    obtain ⟨i,j,ij,hd⟩ := short
    by_cases ki : k = i
    · subst k; exact half_site hn x optimal i j ij hd
    by_cases kj : k = j
    · subst k; exact half_site hn x optimal j i ij.symm (by rwa [dist_comm])
    exact strong_site x optimal i j ij hd k ki kj
  obtain ⟨y,hy,he⟩ := h2 n hn x (raise_bound h1 hn x optimal sep) short sites
    (balance x optimal) (best_site x optimal) (vacancy hn x optimal)
  exact he.not_ge (optimal.2 y hy)

end OMA.R_lennard_jones_cluster_minimal_pair_distance_R1_H2_R1_H2_R1
