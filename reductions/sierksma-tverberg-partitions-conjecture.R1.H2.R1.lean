import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R1

-- Reduction sierksma-tverberg-partitions-conjecture.R1.H2.R1 of step sierksma-tverberg-partitions-conjecture.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R1_H2_R1

/-!
A word assigns one color to each input index. For each affine scoring rule
with one score per color, form the product of the sets of colors scoring
strictly above the mean at each index.

The first part of the proof converts geometric failures to membership in
such products. We use a centered version of the Sarkaria lift. Strict
separation gives an affine test. Rounding the points and linear terms
at scale k and the constants at scale k^2 preserves all the needed strict
inequalities simultaneously, even for repeated input points.

The two remaining tasks are an integer height estimate and a finite
extremal problem. The proposed cutoff in the height estimate allows
space for one test per distinct strict comparison pattern, at most
2^(n*r) patterns. This cutoff is a hypothesis. The finite problem
counts words up to a permutation of the alphabet. We recover the full
ordered count by proving injectivity after permuting the fibers.
-/

open Finset Filter Topology

variable {n d r : ℕ}

/-- A convex combination yielding zero gives the same positive mass and barycenter in each fiber. -/
lemma origin_fibers
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → Fin r)
    (hz : (0 : Fin r → ℝ × EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (Set.range fun i => fun j =>
        (if w i = j then (r : ℝ) • ((1 : ℝ), x i) else 0) - ((1 : ℝ), x i))) :
    ∃ z : EuclideanSpace ℝ (Fin d), ∀ j,
      z ∈ convexHull ℝ (x '' ((univ.filter (fun i => w i = j)) : Set (Fin n))) := by
  obtain ⟨ι,hi,t,y,ht,hone,hy,hsum⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose a ha using hy
  let z := ∑ k, t k • x (a k)
  refine ⟨z,?_⟩
  intro j
  let I := univ.filter (fun k => w (a k) = j)
  have e : (r : ℝ) • (∑ k ∈ I, t k • ((1 : ℝ), x (a k))) =
      ∑ k, t k • ((1 : ℝ), x (a k)) := by
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hj
    have ey (k : ι) : y k j =
        (if w (a k) = j then (r : ℝ) • ((1 : ℝ), x (a k)) else 0) - ((1 : ℝ),x (a k)) :=
      congrFun (ha k).symm j
    simp only [ey,smul_sub,sum_sub_distrib,sub_eq_zero] at hj
    rw [←hj]
    unfold I
    rw [sum_filter,smul_sum]
    apply sum_congr rfl
    intro k _
    split_ifs
    · exact smul_comm _ _ _
    · simp
  have et := congrArg Prod.fst e
  simp only [Prod.smul_fst,Prod.fst_sum,smul_eq_mul,mul_one,hone] at et
  have ez := congrArg Prod.snd e
  simp only [Prod.smul_snd,Prod.snd_sum] at ez
  have hmass : 0 < ∑ k ∈ I, t k := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (r:ℝ)) h
    linarith
  have hrec : (∑ k ∈ I, t k)⁻¹ = (r:ℝ) := inv_eq_of_mul_eq_one_left et
  have hin := I.centerMass_mem_convexHull (w:=t)
    (s:=x '' ((univ.filter (fun i => w i = j)) : Set (Fin n)))
    (z:=fun k => x (a k)) (fun k _ => ht k) hmass
    (fun k hk => ⟨a k, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, rfl⟩)
  rw [centerMass,hrec,ez] at hin
  exact hin

/-- Expand a functional on the lifted space into one affine score for each color. -/
lemma linear_scores (f : (Fin r → ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    ∃ b : Fin r → ℝ, ∃ c : Fin r → Fin d → ℝ,
      ∀ (j : Fin r) (v : EuclideanSpace ℝ (Fin d)),
        f (Pi.single j ((1:ℝ),v)) = b j + ∑ l, v l * c j l := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨fun j => f (Pi.single j ((1:ℝ),0)),fun j l => f (Pi.single j ((0:ℝ),e l)),?_⟩
  intro j v
  have he : (Pi.single j ((1:ℝ),v) : Fin r → ℝ × EuclideanSpace ℝ (Fin d)) =
      Pi.single j ((1:ℝ),0) + ∑ l, v l • (Pi.single j ((0:ℝ), e l) : Fin r → ℝ × EuclideanSpace ℝ (Fin d)) := by
    funext k
    by_cases hk : k = j
    · subst k
      have hv : ∑ l, v l • e l = v := by
        simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
      simp only [Pi.add_apply,Finset.sum_apply, Pi.smul_apply,Pi.single_eq_same]
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum,hv]
    · simp [Finset.sum_apply,Pi.single_eq_of_ne hk]
  rw [he,map_add,map_sum]
  simp only [map_smul,smul_eq_mul]

/-- Every failure has a strict separator in the centered lift. -/
lemma alternative (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n → Fin r)
    (h : ¬ ∃ z : EuclideanSpace ℝ (Fin d), ∀ j,
      z ∈ convexHull ℝ (x '' ((univ.filter (fun i => w i = j)) : Set (Fin n)))) :
    ∃ b : Fin r → ℝ, ∃ c : Fin r → Fin d → ℝ, ∀ i,
      (∑ j, (b j + ∑ l, x i l * c j l)) <
        (r:ℝ) * (b (w i) + ∑ l, x i l * c (w i) l) := by
  let Y : Fin n → Fin r → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun i j => (if w i = j then (r:ℝ) • ((1:ℝ),x i) else 0) - ((1:ℝ),x i)
  have ho : 0 ∉ convexHull ℝ (Set.range Y) := fun hz => h (origin_fibers x w hz)
  obtain ⟨f,u,h0,hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull _ _) ((Set.finite_range Y).isCompact_convexHull ℝ).isClosed ho
  obtain ⟨b,c,hbc⟩ := linear_scores f
  refine ⟨b,c,?_⟩
  intro i
  have eyi : Y i = (r:ℝ) • (Pi.single (w i) ((1:ℝ),x i) : Fin r → ℝ × EuclideanSpace ℝ (Fin d)) -
      ∑ j : Fin r, Pi.single j ((1:ℝ),x i) := by
    rw [univ_sum_single (fun _ : Fin r => ((1:ℝ),x i))]
    funext j
    by_cases hj : j = w i
    · subst j; simp [Y]
    · simp [Y,Ne.symm hj]
  have hh := h0.trans (hf _ (subset_convexHull ℝ _ (Set.mem_range_self i)))
  rw [map_zero,eyi,map_sub,map_smul,map_sum,sub_pos] at hh
  simpa only [hbc,smul_eq_mul] using hh

/-- Floor rounding at a positive scale has vanishing normalized error. -/
lemma round_limit (x : ℝ) :
    Tendsto (fun k : ℝ => (⌊k*x⌋ : ℝ)/k) atTop (𝓝 x) := by
  have hl : Tendsto (fun k : ℝ => x - 1/k) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_id (α:=ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x:=x))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    rw [le_div_iff₀ hk, sub_mul,div_mul_cancel₀ _ hk.ne']
    linarith [Int.lt_floor_add_one (k*x)]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    rw [div_le_iff₀ hk, mul_comm x k]
    exact Int.floor_le _

/-- The constant term needs the square of the scale used on the two linear factors. -/
lemma affine_limit (b : ℝ) (x c : Fin d → ℝ) :
    Tendsto (fun k : ℝ => ((⌊k^2*b⌋ + ∑ l, ⌊k*x l⌋ * ⌊k*c l⌋ : ℤ) : ℝ)/k^2)
      atTop (𝓝 (b + ∑ l, x l * c l)) := by
  have hb := (round_limit b).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hc := tendsto_finsetSum univ (fun l _ => (round_limit (x l)).mul (round_limit (c l)))
  refine (hb.add hc).congr' (Eventually.of_forall ?_)
  intro k
  simp only [Function.comp_apply, Int.cast_add, Int.cast_sum, Int.cast_mul,add_div,
    Finset.sum_div,div_mul_div_comm,sq]

/-- One failed word keeps a certificate at all sufficiently large scales. -/
lemma integer_witness {x : Fin n → EuclideanSpace ℝ (Fin d)} {w : Fin n → Fin r}
    (b : Fin r → ℝ) (c : Fin r → Fin d → ℝ)
    (hw : ∀ i, (∑ j, (b j + ∑ l, x i l * c j l)) <
        (r:ℝ) * (b (w i) + ∑ l, x i l * c (w i) l)) :
    ∀ᶠ k : ℝ in atTop, ∃ B : Fin r → ℤ, ∃ C : Fin r → Fin d → ℤ, ∀ i,
      (∑ j, (B j + ∑ l, ⌊k*x i l⌋ * C j l)) <
        (r:ℤ) * (B (w i) + ∑ l, ⌊k*x i l⌋ * C (w i) l) := by
  let A (i : Fin n) (j : Fin r) (k : ℝ) : ℤ := ⌊k^2*b j⌋ + ∑ l, ⌊k*x i l⌋ * ⌊k*c j l⌋
  have hall : ∀ᶠ k : ℝ in atTop, ∀ i, (∑ j, A i j k) < (r:ℤ)*A i (w i) k := by
    apply eventually_all.mpr
    intro i
    have h (j) := affine_limit (b j) (fun l => x i l) (c j)
    have hh := (tendsto_finsetSum univ (fun j _ => h j)).eventually_lt
      ((tendsto_const_nhds (x:=(r:ℝ))).mul (h (w i))) (hw i)
    filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with k hk hpos
    change (∑ j, (A i j k:ℝ)/k^2) < (r:ℝ)*((A i (w i) k : ℝ)/k^2) at hk
    rw [←Finset.sum_div,←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity : 0 < k^2)] at hk
    exact_mod_cast hk
  filter_upwards [hall] with k hk
  exact ⟨fun j => ⌊k^2*b j⌋,fun j l => ⌊k*c j l⌋,hk⟩

/-- A common scale for all words gives one integer configuration retaining all failures. -/
lemma integer_model (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∃ X : Fin n → Fin d → ℤ, ∀ w : Fin n → Fin r,
      (¬ ∃ z : EuclideanSpace ℝ (Fin d), ∀ j,
        z ∈ convexHull ℝ (x '' ((univ.filter (fun i => w i = j)) : Set (Fin n)))) →
      ∃ b : Fin r → ℤ, ∃ c : Fin r → Fin d → ℤ, ∀ i,
        (∑ j, (b j + ∑ l, X i l * c j l)) <
          (r:ℤ)*(b (w i) + ∑ l, X i l * c (w i) l) := by
  have hall : ∀ᶠ k : ℝ in atTop, ∀ w : Fin n → Fin r,
      (¬ ∃ z : EuclideanSpace ℝ (Fin d), ∀ j,
        z ∈ convexHull ℝ (x '' ((univ.filter (fun i => w i = j)) : Set (Fin n)))) →
      ∃ b : Fin r → ℤ, ∃ c : Fin r → Fin d → ℤ, ∀ i,
        (∑ j, (b j + ∑ l, ⌊k*x i l⌋ * c j l)) <
          (r:ℤ)*(b (w i) + ∑ l, ⌊k*x i l⌋ * c (w i) l) := by
    apply eventually_all.mpr
    intro w
    apply eventually_all.mpr
    intro hw
    obtain ⟨b,c,h⟩ := alternative x w hw
    exact integer_witness (x:=x) (w:=w) b c h
  obtain ⟨k,hk⟩ := hall.exists
  exact ⟨fun i l => ⌊k*x i l⌋,hk⟩


/-- Distinct orbits give disjoint families of ordered partitions, each of size r factorial. -/
lemma count_fibers (x : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Finset (Fin n → Fin r))
    (horbit : ∀ f ∈ F, ∀ g ∈ F, ∀ π : Equiv.Perm (Fin r),
      (∀ i, f i = π (g i)) → f = g)
    (hh : ∀ w ∈ F, ∃ z : EuclideanSpace ℝ (Fin d), ∀ j,
      z ∈ convexHull ℝ (x '' ((univ.filter (fun i => w i = j)) : Set (Fin n)))) :
    r.factorial * F.card ≤
      {P : Fin r → Finset (Fin n) |
        (∀ i, (P i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ k, ∃ i, k ∈ P i) ∧
        ∃ z : EuclideanSpace ℝ (Fin d), ∀ i,
          z ∈ convexHull ℝ (x '' (P i : Set (Fin n)))}.ncard := by
  classical
  let D := Equiv.Perm (Fin r) × ↥F
  let P : D → Fin r → Finset (Fin n) := fun q j =>
    univ.filter (fun i => q.2.val i = q.1 j)
  have he (q : D) (j : Fin r) (i : Fin n) : i ∈ P q j ↔ q.2.val i = q.1 j := by
    simp [P]
  have hn (q : D) (j) : (P q j).Nonempty := by
    obtain ⟨z,hz⟩ := hh q.2 q.2.property
    have h : (convexHull ℝ (x '' (P q j : Set (Fin n)))).Nonempty := ⟨z,hz (q.1 j)⟩
    obtain ⟨_,i,hi,_⟩ := convexHull_nonempty_iff.mp h
    exact ⟨i,hi⟩
  have hi : Function.Injective P := by
    rintro ⟨σ,f⟩ ⟨τ,g⟩ eq
    have h (i) (j) : f.val i = σ j ↔ g.val i = τ j := by
      rw [← show i ∈ P (σ,f) j ↔ f.val i = σ j from he _ _ _,eq]
      exact he _ _ _
    have hfg : f.val = g.val := by
      apply horbit f f.property g g.property (τ.symm.trans σ)
      intro i
      exact (h i (τ.symm (g.val i))).mpr (τ.apply_symm_apply _).symm
    have hστ : σ = τ := by
      apply Equiv.ext
      intro j
      obtain ⟨i,hij⟩ := hn (σ,f) j
      have ha : f.val i = σ j := (he _ _ _).mp hij
      have hb := (h i j).mp ha
      exact ha.symm.trans ((congrFun hfg i).trans hb)
    exact Prod.ext hστ (Subtype.ext hfg)
  have hD : r.factorial * F.card = (Set.univ : Set D).ncard := by
    simp [D,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_perm]
  rw [hD]
  apply Set.ncard_le_ncard_of_injOn P _ hi.injOn
  intro q _
  obtain ⟨z,hz⟩ := hh q.2 q.2.property
  refine ⟨hn q,?_,?_,z,fun j => hz (q.1 j)⟩
  · intro j k hjk
    apply disjoint_left.mpr
    intro i hij hik
    exact hjk (q.1.injective (((he q j i).mp hij).symm.trans ((he q k i).mp hik)))
  · intro i
    exact ⟨q.1.symm (q.2.val i),(he _ _ _).mpr (q.1.apply_symm_apply _).symm⟩

/-- Compress the sign patterns of affine comparisons on an integer array.
One new array has to serve every test. Only strict wins must be preserved. -/
def H1 : Prop :=
  ∀ n d r : ℕ,
    let K := (2:ℤ) ^ (2 ^ ((2 ^ (n*r) + n + d + r + 100 : ℕ)^8) : ℕ)
    ∀ X : Fin n → Fin d → ℤ, ∃ Y : Fin n → Fin d → ℤ,
      (∀ i l, |Y i l| ≤ K) ∧
      ∀ (b : Fin r → ℤ) (c : Fin r → Fin d → ℤ),
      ∃ B : Fin r → ℤ, ∃ C : Fin r → Fin d → ℤ,
        (∀ j, |B j| ≤ K) ∧ (∀ j l, |C j l| ≤ K) ∧
        ∀ i j,
          (∑ k, (b k + ∑ l, X i l * c k l)) < (r:ℤ)*(b j + ∑ l, X i l * c j l) →
          (∑ k, (B k + ∑ l, Y i l * C k l)) < (r:ℤ)*(B j + ∑ l, Y i l * C j l)

/-- Finite box avoidance. Pick inequivalent words outside all products of
the sets of strictly above-average labels, using only bounded integer data. -/
def H2 : Prop :=
  ∀ d r : ℕ, 3 ≤ d → 3 ≤ r →
    let n := (r-1)*(d+1)+1
    let K := (2:ℤ) ^ (2 ^ ((2 ^ (n*r) + n + d + r + 100 : ℕ)^8) : ℕ)
    ∀ Y : Fin n → Fin d → ℤ, (∀ i l, |Y i l| ≤ K) →
    ∃ F : Finset (Fin n → Fin r),
      (r-1).factorial^d ≤ F.card ∧
      (∀ f ∈ F, ∀ g ∈ F, ∀ π : Equiv.Perm (Fin r),
        (∀ i, f i = π (g i)) → f = g) ∧
      ∀ w ∈ F, ∀ (B : Fin r → ℤ) (C : Fin r → Fin d → ℤ),
        (∀ j, |B j| ≤ K) → (∀ j l, |C j l| ≤ K) →
        ∃ i, (r:ℤ)*(B (w i) + ∑ l, Y i l * C (w i) l) ≤
          ∑ k, (B k + ∑ l, Y i l * C k l)

theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R1.H2 := by
  intro h₁ h₂ d r hd hr x
  obtain ⟨X,hX⟩ := integer_model x r
  obtain ⟨Y,hY,hs⟩ := h₁ _ d r X
  obtain ⟨F,hF,ho,hcover⟩ := h₂ d r hd hr Y hY
  refine (Nat.mul_le_mul_left _ hF).trans (count_fibers x F ho ?_)
  intro w hw
  by_contra hfail
  obtain ⟨b,c,hwin⟩ := hX w hfail
  obtain ⟨B,C,hB,hC,hm⟩ := hs b c
  obtain ⟨i,hi⟩ := hcover w hw B C hB hC
  exact (not_lt_of_ge hi) (hm i (w i) (hwin i))

end OMA.R_sierksma_tverberg_partitions_conjecture_R1_H2_R1
