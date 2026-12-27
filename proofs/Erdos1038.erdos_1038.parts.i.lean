import FormalConjectures.ErdosProblems.«1038»

/-!
# Erdős 1038 第一问的根式级数

令 aᵢ 为下文的有理格点计数除以网格分母。取 R₀ = 0，
Rₙ = (∑_{i<n} 2^(-i-1) aᵢ^(2^n))^(1/2^n)。
答案为 4 - ∑_{n≥0} (Rₙ₊₁ - Rₙ)。每一项只需有限的有理运算、比较和开平方。

Cauchy–Schwarz 不等式保证 Rₙ 递增，所有格点计数的共同上界也是 Rₙ 的上界。
每个 aᵢ 的权重严格为正，所以级数和至少为 aᵢ。为识别级数和的几何含义，
一方面证明每个计分格子都与相应的子水平集不交，另一方面把任意多项式的根
向下取整到逐渐加细的网格，证明严格超水平集中的每个点最终都进入计分格子。
这里给出的是精确级数，未估计收敛速度。
-/

open MeasureTheory Set Filter Polynomial
open scoped ENNReal Topology

/- 用有理数格点计数的二次幂矩给出一个根式级数。每一项仅用有限算术和开方。
   k 为网格分母，r 为格点序列。一个格子计分的条件是各点到其左端点
   的距离各扣去一步、截断到非负后，乘积仍大于一。 -/
namespace GridMoment

abbrev Code := Σ d : ℕ, ℕ × (Fin (d + 1) → ℕ)

def cells {d : ℕ} (k : ℕ) (r : Fin (d + 1) → ℕ) : Finset ℕ :=
  (Finset.range (4 * k)).filter fun j =>
    1 < ∏ i, max 0 (|((j : ℚ) / k - 2) - ((r i : ℚ) / k - 1)| - 1 / (k : ℚ))

def row (a : Code) : ℚ :=
  if 0 < a.2.1 ∧ ∀ i, a.2.2 i ≤ 2 * a.2.1 then
    ((cells a.2.1 a.2.2).card : ℚ) / a.2.1
  else 0

def entry (i : ℕ) : ℚ := ((Encodable.decode i : Option Code).map row).getD 0

noncomputable section

def w (i : ℕ) : ℝ := (1/2 : ℝ) ^ (i + 1)

def moment (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, w i * (entry i : ℝ) ^ (2^n : ℕ)

def rad (n : ℕ) : ℝ := moment n ^ (((2^n : ℕ) : ℝ)⁻¹)

def total : ℝ := ∑' n : ℕ, (rad (n + 1) - rad n)

lemma wpos (i : ℕ) : 0 < w i := by unfold w; positivity

lemma mass (n : ℕ) : (∑ i ∈ Finset.range n, w i) ≤ 1 := by
  have e : (∑ i ∈ Finset.range n, w i) + (1/2 : ℝ)^n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, w, pow_succ]
      linarith
  linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]

lemma liftEntry (P : ℝ → Prop) (h : P 0)
    (f : ∀ (d k : ℕ) (r : Fin (d + 1) → ℕ), 0 < k → (∀ i, r i ≤ 2 * k) →
      P ((cells k r).card / (k : ℝ))) (i : ℕ) : P (entry i) := by
  unfold entry
  cases (Encodable.decode i : Option Code) with
  | none => simpa using h
  | some a =>
    rcases a with ⟨d,k,r⟩
    by_cases hc : 0 < k ∧ ∀ i, r i ≤ 2 * k
    · simpa [row, hc] using f d k r hc.1 hc.2
    · simpa [row, hc] using h

lemma epos (i : ℕ) : 0 ≤ (entry i : ℝ) :=
  liftEntry (fun a => 0 ≤ a) le_rfl (by intros; positivity) i

lemma mpos (n : ℕ) : 0 ≤ moment n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (wpos i).le (pow_nonneg (epos i) _)

lemma rpos (n : ℕ) : 0 ≤ rad n := Real.rpow_nonneg (mpos _) _

lemma rpow_eq (n : ℕ) : rad n ^ (2^n : ℕ) = moment n :=
  Real.rpow_inv_natCast_pow (mpos _) (by positivity)

lemma rmono (n : ℕ) : rad n ≤ rad (n + 1) := by
  apply le_of_pow_le_pow_left₀ (by positivity : (2^(n + 1) : ℕ) ≠ 0) (rpos _)
  rw [rpow_eq, pow_succ, pow_mul, rpow_eq]
  let g := fun i => w i * (entry i : ℝ) ^ (2^(n + 1) : ℕ)
  have hg (i) : 0 ≤ g i := mul_nonneg (wpos i).le (pow_nonneg (epos i) _)
  calc
    _ ≤ (∑ i ∈ Finset.range n, w i) * ∑ i ∈ Finset.range n, g i := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (wpos i).le) (fun i _ => hg i)
      intro i _
      unfold g
      rw [pow_succ 2 n, pow_mul, mul_pow, sq (w i), mul_assoc]
    _ ≤ ∑ i ∈ Finset.range n, g i :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => hg i) (mass n)
    _ ≤ moment (n + 1) := by
      unfold moment
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (hg n)

lemma rbound {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, (entry i : ℝ) ≤ b) (n : ℕ) : rad n ≤ b := by
  apply le_of_pow_le_pow_left₀ (by positivity : (2^n : ℕ) ≠ 0) hb
  rw [rpow_eq]
  calc
    _ ≤ ∑ i ∈ Finset.range n, w i * b ^ (2^n : ℕ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (epos i) (h i) _) (wpos i).le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (pow_nonneg hb _) (mass n)

lemma series : HasSum (fun n : ℕ => rad (n + 1) - rad n) total := by
  have hb : ∀ i, (entry i : ℝ) ≤ 4 := by
    apply liftEntry (fun a => a ≤ 4) (by norm_num)
    intro d k r hk _
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range (4 * k)).le
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ rmono)
    (show BddAbove (Set.range rad) from ⟨4, by
      rintro _ ⟨n,rfl⟩
      exact rbound (by norm_num) hb n⟩)
  have hs : HasSum (fun n : ℕ => rad (n + 1) - rad n) (⨆ n, rad n) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (rmono i)) _).mpr
    simpa only [Finset.sum_range_sub, show rad 0 = 0 by simp [rad, moment], sub_zero] using ht
  exact hs.summable.hasSum

lemma rad_lim : Tendsto rad atTop (𝓝 total) := by
  simpa only [Finset.sum_range_sub, show rad 0 = 0 by simp [rad, moment], sub_zero]
    using series.tendsto_sum_nat

lemma e_le (i : ℕ) : (entry i : ℝ) ≤ total := by
  have hu (n : ℕ) := (monotone_nat_of_le_succ rmono).ge_of_tendsto rad_lim n
  have ht := (rpos 0).trans (hu 0)
  by_contra! h
  have hp := lt_of_le_of_lt ht h
  have hlim : Tendsto (fun n : ℕ => (total / (entry i : ℝ)) ^ (2^n : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht hp.le)
      ((div_lt_one hp).mpr h)).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop i).and (hlim.eventually (gt_mem_nhds (wpos i)))).exists
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn'
  apply hn'.not_ge
  refine le_trans ?_ (pow_le_pow_left₀ (rpos n) (hu n) (2^n : ℕ))
  rw [rpow_eq]
  exact Finset.single_le_sum (f := fun j => w j * (entry j : ℝ) ^ (2^n : ℕ))
    (fun j _ => mul_nonneg (wpos j).le (pow_nonneg (epos j) _)) (Finset.mem_range.mpr hn)

def tile (k j : ℕ) : Set ℝ := Ico (j / (k : ℝ) - 2) ((j + 1 : ℝ) / k - 2)

def cover {d : ℕ} (k : ℕ) (r : Fin (d + 1) → ℕ) : Set ℝ :=
  ⋃ j ∈ cells k r, tile k j

lemma tile_order {k i j : ℕ} (hk : 0 < k) (h : i < j) :
    ((i : ℝ) + 1) / k - 2 ≤ j / (k : ℝ) - 2 := by
  refine sub_le_sub ?_ le_rfl
  exact div_le_div_of_nonneg_right (by exact_mod_cast h : (i : ℝ) + 1 ≤ j) (by positivity)

lemma measure_cover {d k : ℕ} (hk : 0 < k) (r : Fin (d + 1) → ℕ) :
    volume (cover k r) = ENNReal.ofReal ((cells k r).card / (k : ℝ)) := by
  have hdis : (↑(cells k r) : Set ℕ).PairwiseDisjoint (tile k) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hx.2.trans_le (tile_order hk h)).not_ge hy.1
    · exact (hy.2.trans_le (tile_order hk h)).not_ge hx.1
  rw [cover, measure_biUnion_finset hdis (fun _ _ => measurableSet_Ico)]
  have he (j : ℕ) : volume (tile k j) = ENNReal.ofReal (1 / k) := by
    rw [tile, Real.volume_Ico]
    congr 1
    ring
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def point (k a : ℕ) : ℝ := a / (k : ℝ) - 1

lemma mem_cells {d k j : ℕ} {r : Fin (d + 1) → ℕ} :
    j ∈ cells k r ↔ j < 4 * k ∧
      1 < ∏ i, max 0 (|((j : ℝ) / k - 2) - point k (r i)| - 1 / (k : ℝ)) := by
  rw [cells, Finset.mem_filter, Finset.mem_range]
  unfold point
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

def poly {d : ℕ} (v : Fin (d + 1) → ℝ) : ℝ[X] := ∏ i, (X - C (v i))

lemma peval {d : ℕ} (v : Fin (d + 1) → ℝ) (x : ℝ) :
    |(poly v).eval x| = ∏ i, |x - v i| := by
  simp [poly, eval_prod, Finset.abs_prod]

lemma safe {d k : ℕ} (hk : 0 < k) (r : Fin (d + 1) → ℕ) {x : ℝ} (hx : x ∈ cover k r) :
    x ∈ Ico (-2 : ℝ) 2 ∧ 1 < |(poly (fun i => point k (r i))).eval x| := by
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
  obtain ⟨hj,hp⟩ := mem_cells.mp hj
  obtain ⟨hl,hr⟩ := hxj
  have hk' : (0:ℝ) < k := by positivity
  constructor
  · constructor
    · exact le_trans (by linarith [show (0:ℝ) ≤ j / (k : ℝ) by positivity]) hl
    · have ht := hr.trans_le (tile_order hk hj)
      push_cast at ht
      rwa [mul_div_cancel_right₀ _ hk'.ne', show (4:ℝ)-2 = 2 by norm_num] at ht
  · rw [peval]
    apply lt_of_lt_of_le hp
    apply Finset.prod_le_prod (fun _ _ => le_max_left _ _)
    intro i _
    refine max_le (abs_nonneg _) ?_
    have hs := abs_sub_le ((j : ℝ) / k - 2) x (point k (r i))
    rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hs
    rw [add_div] at hr
    linarith

abbrev Adm := {f : ℝ[X] // f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree}

def small (p : ℝ[X]) : Set ℝ := {x | |p.eval x| < 1}

lemma admiss {d : ℕ} (v : Fin (d + 1) → ℝ) (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1) :
    (poly v).Monic ∧ poly v ≠ 1 ∧
    ((poly v).roots.filter fun x => x ∈ Icc (-1 : ℝ) 1).card = (poly v).natDegree := by
  have hm : (poly v).Monic := monic_prod_X_sub_C v _
  have hd : (poly v).natDegree = d + 1 := by
    unfold poly
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  refine ⟨hm, fun h => ?_, ?_⟩
  · rw [h, natDegree_one] at hd
    omega
  · have hr : (poly v).roots = (Finset.univ : Finset (Fin (d + 1))).val.map v := by
      unfold poly
      rw [roots_prod _ _ hm.ne_zero]
      simp_rw [roots_X_sub_C, Multiset.bind_singleton]
    rw [hr, Multiset.filter_eq_self.mpr, Multiset.card_map, hd]
    · simp
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact hv i

lemma small_sub {d : ℕ} (v : Fin (d + 1) → ℝ) (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1) :
    small (poly v) ⊆ Ico (-2 : ℝ) 2 := by
  intro x hx
  change |(poly v).eval x| < 1 at hx
  rw [peval] at hx
  by_contra h
  apply hx.not_ge
  apply Finset.one_le_prod
  intro i _
  rw [le_abs]
  simp only [mem_Ico, not_and_or, not_le, not_lt] at h
  rcases h with h|h
  · right; linarith [(hv i).1]
  · left; linarith [(hv i).2]

lemma repr_poly (f : Adm) : ∃ (d : ℕ) (v : Fin (d + 1) → ℝ),
    (∀ i, v i ∈ Icc (-1 : ℝ) 1) ∧ f.val = poly v := by
  obtain ⟨p,hm,hne,hc⟩ := f
  have hfilter := Multiset.eq_of_le_of_card_le (Multiset.filter_le _ p.roots)
    (p.card_roots'.trans hc.ge)
  rw [hfilter] at hc
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc
  have hmem := Multiset.filter_eq_self.mp hfilter
  change ∃ (d : ℕ) (v : Fin (d + 1) → ℝ), (∀ i, v i ∈ Icc (-1 : ℝ) 1) ∧ p = poly v
  generalize p.roots = m at hp hmem
  induction m using Quotient.inductionOn with
  | _ l =>
    cases l with
    | nil =>
      simp at hp
      exact (hne hp.symm).elim
    | cons a l =>
      let u := a :: l
      refine ⟨l.length, u.get, fun i => hmem _ (List.get_mem u i), ?_⟩
      change p = ∏ i : Fin u.length, (X - C (u.get i))
      rw [← Fin.prod_ofFn]
      have equ : List.ofFn (fun i => (X : ℝ[X]) - C (u.get i)) =
          u.map (fun x => X - C x) := by
        simpa only [List.ofFn_get, Function.comp_def] using
          (List.map_ofFn (g := fun x : ℝ => (X : ℝ[X]) - C x) (f := u.get)).symm
      rw [equ]
      exact hp.symm

lemma four : volume (Ico (-2 : ℝ) 2) = 4 := by
  rw [Real.volume_Ico]
  norm_num

def target : ℝ≥0∞ := ⨅ f : Adm, volume (small f.val)

lemma upper_grid (d k : ℕ) (r : Fin (d + 1) → ℕ) (hk : 0 < k) (hr : ∀ i, r i ≤ 2 * k) :
    target + ENNReal.ofReal ((cells k r).card / (k : ℝ)) ≤ 4 := by
  let v := fun i => point k (r i)
  have hv (i) : v i ∈ Icc (-1 : ℝ) 1 := by
    have hh : (r i : ℝ) / k ≤ 2 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
      exact_mod_cast hr i
    change (r i : ℝ) / k - 1 ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith [show 0 ≤ (r i : ℝ) / k by positivity], by linarith⟩
  have ht : target ≤ volume (small (poly v)) :=
    iInf_le (fun f : Adm => volume (small f.val)) ⟨poly v, admiss v hv⟩
  have hd : Disjoint (small (poly v)) (cover k r) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (safe hk r hy).2.not_ge (le_of_lt hx)
  have hmeas : MeasurableSet (cover k r) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_Ico
  rw [← measure_cover hk]
  refine (add_le_add ht (le_refl _)).trans ?_
  rw [← measure_union hd hmeas, ← four]
  exact measure_mono (union_subset (small_sub v hv) (fun x hx => (safe hk r hx).1))

lemma upper : target ≤ 4 - ENNReal.ofReal total := by
  have h4 : target ≤ 4 := le_trans le_self_add
    (upper_grid 0 1 (fun _ => 0) one_pos (by simp))
  have hne : target ≠ ∞ := ne_top_of_le_ne_top (by norm_num) h4
  have hb : ∀ i, (entry i : ℝ) ≤ (4 - target).toReal := by
    apply liftEntry (fun a => a ≤ (4 - target).toReal) ENNReal.toReal_nonneg
    intro d k r hk hr
    apply (ENNReal.ofReal_le_iff_le_toReal (by finiteness : (4 : ℝ≥0∞) - target ≠ ∞)).mp
    exact ENNReal.le_sub_of_add_le_left hne (upper_grid d k r hk hr)
  have ht := le_of_tendsto rad_lim (Eventually.of_forall (rbound ENNReal.toReal_nonneg hb))
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
    (add_le_of_le_tsub_left_of_le h4 (ENNReal.ofReal_le_of_le_toReal ht))

def near {d : ℕ} (v : Fin (d + 1) → ℝ) (k : ℕ) (i : Fin (d + 1)) : ℕ :=
  ⌊(v i + 1) * k⌋₊

lemma cover_bound {d : ℕ} (v : Fin (d + 1) → ℝ) (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) : volume (cover k (near v k)) ≤ ENNReal.ofReal total := by
  rw [measure_cover hk]
  apply ENNReal.ofReal_le_ofReal
  have hcode : ∀ i, near v k i ≤ 2 * k := by
    intro i
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(hv i).2]) (by positivity)
  have h := e_le (Encodable.encode (⟨d, k, near v k⟩ : Code))
  simpa [entry, Encodable.encodek, row, hk, hcode] using h

lemma approx {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun k : ℕ => (⌊a * k⌋₊ : ℝ) / k) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

lemma eventually_mem {d : ℕ} (v : Fin (d + 1) → ℝ) (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Ico (-2 : ℝ) 2) (he : 1 < |(poly v).eval x|) :
    ∀ᶠ k : ℕ in atTop, x ∈ cover k (near v k) := by
  let j := fun k : ℕ => ⌊(x+2) * k⌋₊
  have hx' : 0 ≤ x + 2 := by linarith [hx.1]
  have hj : Tendsto (fun k => (j k : ℝ) / k - 2) atTop (𝓝 x) := by
    simpa using (approx hx').sub_const 2
  have hr (i) : Tendsto (fun k => point k (near v k i)) atTop (𝓝 (v i)) := by
    simpa [point, near] using (approx (show 0 ≤ v i + 1 by linarith [(hv i).1])).sub_const 1
  have hstep : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht : Tendsto (fun k : ℕ =>
      ∏ i, max 0 (|((j k : ℝ) / k - 2) - point k (near v k i)| - 1 / (k : ℝ)))
      atTop (𝓝 (∏ i, |x - v i|)) := by
    apply tendsto_finsetProd
    intro i _
    simpa [max_eq_right (abs_nonneg (x - v i))] using
      (tendsto_const_nhds (x := (0:ℝ))).max (((hj.sub (hr i)).abs).sub hstep)
  rw [peval] at he
  filter_upwards [eventually_gt_atTop 0, ht.eventually (lt_mem_nhds he)] with k hk hprod
  have hk' : (0 : ℝ) < k := by positivity
  have hnn := mul_nonneg hx' hk'.le
  refine mem_iUnion₂.mpr ⟨j k, mem_cells.mpr ⟨?_, hprod⟩, ?_, ?_⟩
  · apply (Nat.floor_lt hnn).mpr
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith [hx.2]) hk'
  · exact sub_le_iff_le_add.mpr ((div_le_iff₀ hk').mpr (Nat.floor_le hnn))
  · exact lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hk').mpr (Nat.lt_floor_add_one _))

lemma boundary {d : ℕ} (v : Fin (d + 1) → ℝ) :
    volume {x : ℝ | |(poly v).eval x| = 1} = 0 := by
  have hd : (poly v).natDegree ≠ 0 := by
    unfold poly
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hf := (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mp
    ((poly v).tendstoCofinite_of_natDegree_ne_zero hd)
  apply Set.Finite.measure_zero
  apply ((hf 1).union (hf (-1))).subset
  intro x hx
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx

lemma lower : 4 - ENNReal.ofReal total ≤ target := by
  apply le_iInf
  intro f
  obtain ⟨d,v,hv,heq⟩ := repr_poly f
  rw [heq]
  let U (n : ℕ) := ⋂ k ≥ n, cover k (near v k)
  have hm : Monotone U := by
    intro a b hab x hx
    exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (hab.trans hk)
  have hu : volume (⋃ n, U n) ≤ ENNReal.ofReal total := by
    rw [hm.measure_iUnion]
    refine iSup_le fun n => le_trans (measure_mono ?_) (cover_bound v hv (Nat.succ_pos n))
    exact fun x hx => mem_iInter₂.mp hx (n + 1) (Nat.le_succ n)
  let B := {x : ℝ | |(poly v).eval x| = 1}
  have hs : Ico (-2 : ℝ) 2 ⊆ (small (poly v) ∪ ⋃ n, U n) ∪ B := by
    intro x hx
    rcases lt_trichotomy |(poly v).eval x| 1 with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_mem v hv hx h)
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n, mem_iInter₂.mpr hn⟩))
  apply tsub_le_iff_right.mpr
  calc
    4 = volume (Ico (-2 : ℝ) 2) := four.symm
    _ ≤ volume ((small (poly v) ∪ ⋃ n, U n) ∪ B) := measure_mono hs
    _ ≤ volume (small (poly v) ∪ ⋃ n, U n) + volume B := measure_union_le _ _
    _ ≤ _ := by
      rw [show volume B = 0 from boundary v, add_zero]
      exact (measure_union_le _ _).trans (add_le_add le_rfl hu)

end
end GridMoment

noncomputable def OMA.answer : ℝ≥0∞ := 4 - ENNReal.ofReal GridMoment.total

theorem OMA.solution : Erdos1038.erdos_1038.parts.i.answer = OMA.answer →
    type_of% @Erdos1038.erdos_1038.parts.i := by
  intro h
  rw [h]
  exact le_antisymm GridMoment.lower GridMoment.upper

