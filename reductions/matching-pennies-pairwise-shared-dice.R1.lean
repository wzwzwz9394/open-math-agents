import OMAStatements.S_matching_pennies_pairwise_shared_dice

-- Reduction matching-pennies-pairwise-shared-dice.R1 of Matching pennies with pairwise shared dice: the value for an odd number of players
-- Credit: @MonMothma1ABY

/-!
# Reducing the odd shared-dice game to removal of a single pair

The three hypotheses are at the end. Each concerns a finite network with
independent biased bits and monotone Boolean gates. The cases distinguish
a degree-two vertex in a triangle, higher degree with a necessary input,
and higher degree with no necessary input. No hypothesis asks for an
inequality about the value of the original game.

Guide to the argument

* DiceSample, DiceSort, DiceChord, DicePrivate. Approximate measurable
  payoffs by product grids, include private randomization, sort each
  coordinate, and retain two faces of each die simultaneously for both
  payoffs. DiceLower realizes the proposed family and obtains its maximum.
* DiceTriangle, DiceConnect. Classify the feasible three-player events
  and dominate the two payoffs by those of an equal-bias triangle in
  one of the two orientations.
* DiceOpt, DiceGlobal, DiceFinner. Choose a Pareto maximum with strict
  active slopes and a common tangent. Finner bounds the normalized product.
  A bit necessary for both signs already gives an isolated pair.
* DiceDegree through DiceCut. Remove paths of adjacent degree-two vertices,
  rule out multiple triangle components, and test for a large conditional
  influence at every player. Reroute a degree-two vertex if the opposite
  edge is inactive. A disconnected network allows an even block to be
  replaced by pairs.
* DicePenalty. Optimize the symmetric minimum of two monomials of degree
  25. This keeps the tangent weight in [0.48,0.52] at each removal step.
  Support inequalities show that this new objective has the same balanced
  optimizer on the proposed family. Induct on the number of remaining
  players, equalizing the biases of the pairs already taken out.

The game is from Brice, Henzinger and Thejaswini, Dicey Games, section 6.
The statement uses the refined two-parameter question of @cole-dav,
formalized by @cenyejinxi. Earlier desk notes, in particular @hjamet on
binary compression and the triangle frontier, informed this approach.
-/

namespace OMA.R_matching_pennies_pairwise_shared_dice_R1

/-!
Finite approximation of two bounded payoffs on a product space.
A table supplies one independent continuous sample for each edge and each
face of its finite die. For fixed offsets, different translates of the
diagonal use disjoint samples at every edge. Their payoff values are
pairwise independent, so averaging along such a diagonal has variance at
most 1/(4N). Averaging over the offsets gives the full product grid and
cannot increase the mean squared error.
-/

namespace DiceSample
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical
noncomputable section

variable {E D : Type} [Fintype E] [Fintype D]

private abbrev rolls (E : Type) [Fintype E] : Measure (E → unitInterval) :=
  Measure.pi fun _ => volume

private abbrev tables (E D : Type) [Fintype E] [Fintype D] : Measure (E → D → unitInterval) :=
  Measure.pi fun _ => rolls D

private def row (u : E → D) (t : E → D → unitInterval) : E → unitInterval :=
  fun e => t e (u e)

lemma row_law (u : E → D) : MeasurePreserving (row u) (tables E D) (rolls E) :=
  measurePreserving_pi (fun _ : E => rolls D) (fun _ : E => volume)
    (f := fun e x => x (u e)) (fun e => measurePreserving_eval _ (u e))

lemma pair_law {i j : D} (hij : i ≠ j) :
    MeasurePreserving (fun x : D → unitInterval => (x i, x j)) (rolls D)
      ((volume : Measure unitInterval).prod volume) := by
  have hi := measurePreserving_eval (fun _ : D => (volume : Measure unitInterval)) i
  have hj := measurePreserving_eval (fun _ : D => (volume : Measure unitInterval)) j
  have hind : iIndepFun (fun k (x : D → unitInterval) => x k) (rolls D) :=
    iIndepFun_pi (μ := fun _ : D => (volume : Measure unitInterval))
      (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨by fun_prop, ?_⟩
  have h := (indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).mp
    (hind.indepFun hij)
  rw [hi.map_eq, hj.map_eq] at h
  exact h

lemma row_indep (u v : E → D) (huv : ∀ e, u e ≠ v e) :
    IndepFun (row u) (row v) (tables E D) := by
  have hp := measurePreserving_pi (fun _ : E => rolls D)
    (fun _ : E => (volume : Measure unitInterval).prod volume)
    (f := fun e x => (x (u e), x (v e))) (fun e => pair_law (huv e))
  have h := (measurePreserving_arrowProdEquivProdArrow unitInterval unitInterval E
    (fun _ => volume) (fun _ => volume)).comp hp
  rw [indepFun_iff_map_prod_eq_prod_map_map (row_law u).aemeasurable
    (row_law v).aemeasurable, (row_law u).map_eq, (row_law v).map_eq]
  exact h.map_eq

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma expect_integrable {X : D → Ω → ℝ} (hX : ∀ i, Integrable (X i) μ) :
    Integrable (fun x => 𝔼 i, X i x) μ := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  exact (integrable_finsetSum univ (f := X) (fun i _ => hX i)).mul_const _

lemma integral_expect {X : D → Ω → ℝ} (hX : ∀ i, Integrable (X i) μ) :
    (∫ x, (𝔼 i, X i x) ∂μ) = 𝔼 i, ∫ x, X i x ∂μ := by
  simp only [expect_eq_sum_div_card, integral_div]
  rw [integral_finsetSum univ (f := X) (fun i _ => hX i)]

lemma mean_error [Nonempty D] [IsProbabilityMeasure μ] (X : D → Ω → ℝ) (a : ℝ)
    (hb : ∀ i x, X i x ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, Measurable (X i))
    (ha : ∀ i, (∫ x, X i x ∂μ) = a)
    (hi : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) :
    Integrable (fun x => ((𝔼 i, X i x) - a)^2) μ ∧
    (∫ x, ((𝔼 i, X i x) - a)^2 ∂μ) ≤ 1 / (4 * Fintype.card D) := by
  have hl (i : D) : MemLp (X i) 2 μ :=
    memLp_of_bounded (ae_of_all μ (hb i)) (hm i).aestronglyMeasurable _
  let Y : Ω → ℝ := fun x => 𝔼 i, X i x
  have hy : MemLp Y 2 μ := by
    simp only [Y, expect_eq_sum_div_card, div_eq_mul_inv]
    exact (memLp_finsetSum univ (f := X) (fun i _ => hl i)).mul_const _
  have he : (∫ x, Y x ∂μ) = a := by
    rw [show Y = (fun x => 𝔼 i, X i x) from rfl,
      integral_expect (X := X) (fun i => (hl i).integrable (by norm_num))]
    simp only [ha, Fintype.expect_const]
  refine ⟨(hy.sub (memLp_const a)).integrable_sq, ?_⟩
  have hv := variance_eq_integral hy.aemeasurable
  rw [he] at hv
  change (∫ x, (Y x - a)^2 ∂μ) ≤ _
  rw [← hv]
  have hy' : Y = fun x => (∑ i, X i) x * (Fintype.card D : ℝ)⁻¹ := by
    funext x
    simp only [Y, expect_eq_sum_div_card, card_univ, Finset.sum_apply, div_eq_mul_inv]
  rw [hy', variance_mul_const, IndepFun.variance_sum (X := X) (s := univ)
    (fun i _ => hl i) (fun i _ j _ hij => hi i j hij)]
  have hvar (i : D) : variance (X i) μ ≤ 1/4 := by
    have := variance_le_sq_of_bounded (ae_of_all μ (hb i)) (hm i).aemeasurable
    norm_num at this
    exact this
  refine (mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) (fun i _ => hvar i))
    (sq_nonneg _)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  field_simp
  <;> norm_num

variable [AddCommGroup D]

private def diagonal (f : (E → unitInterval) → ℝ) (u : E → D) (t : E → D → unitInterval) :=
  𝔼 i : D, f (row (u + fun _ => i) t)

lemma diagonal_error (f : (E → unitInterval) → ℝ) (hf : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (u : E → D) :
    Integrable (fun t => (diagonal f u t - ∫ x, f x ∂rolls E)^2) (tables E D) ∧
    (∫ t, (diagonal f u t - ∫ x, f x ∂rolls E)^2 ∂tables E D) ≤
      1 / (4 * Fintype.card D) := by
  let r (i : D) := u + fun _ => i
  refine mean_error (μ := tables E D) (fun i => f ∘ row (r i)) _
    (fun _ _ => hb _) (fun i => hf.comp (row_law (r i)).measurable) ?_ ?_
  · intro i
    have h := row_law (r i)
    exact (integral_map h.aemeasurable hf.aestronglyMeasurable).symm.trans
      (by rw [h.map_eq])
  · intro i j hij
    have h (e : E) : r i e ≠ r j e := by simpa [r] using hij
    exact (row_indep (r i) (r j) h).comp hf hf

private def grid (f : (E → unitInterval) → ℝ) (t : E → D → unitInterval) :=
  𝔼 u : E → D, f (row u t)

lemma grid_error (f : (E → unitInterval) → ℝ) (a : ℝ) (t : E → D → unitInterval) :
    (grid f t - a)^2 ≤ 𝔼 u : E → D, (diagonal f u t - a)^2 := by
  have hm : (𝔼 u : E → D, diagonal f u t) = grid f t := by
    unfold diagonal
    rw [expect_comm]
    have ht (i : D) : (𝔼 u : E → D, f (row (u + fun _ => i) t)) = grid f t :=
      Fintype.expect_equiv (Equiv.addRight (fun _ : E => i)) _ _ (fun _ => rfl)
    simp only [ht, Fintype.expect_const]
  have h := expect_mul_sq_le_sq_mul_sq univ (fun _ : E → D => (1:ℝ))
    (fun u => diagonal f u t - a)
  simp only [one_mul, one_pow, Fintype.expect_const, expect_sub_distrib, hm] at h
  exact h

end
end DiceSample

namespace DiceSample
open MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section

variable {E D : Type} [Fintype E] [Fintype D] [AddCommGroup D]

/-- If every table underestimates at least one payoff by δ, then
the sum of the mean squared errors must be at least δ². -/
lemma gap_bound (f g : (E → unitInterval) → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hbg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (c δ : ℝ) (hδ : 0 < δ)
    (ha : c + δ ≤ ∫ x, f x ∂rolls E) (hb : c + δ ≤ ∫ x, g x ∂rolls E)
    (hgrid : ∀ t : E → D → unitInterval, min (grid f t) (grid g t) ≤ c) :
    δ^2 ≤ 1 / (4 * Fintype.card D) + 1 / (4 * Fintype.card D) := by
  let a := ∫ x, f x ∂rolls E
  let b := ∫ x, g x ∂rolls E
  let μ := tables E D
  let F (u : E → D) (t : E → D → unitInterval) :=
    (diagonal f u t - a)^2 + (diagonal g u t - b)^2
  have hi (u : E → D) : Integrable (F u) μ :=
    (diagonal_error f hf hbf u).1.add (diagonal_error g hg hbg u).1
  have he (t : E → D → unitInterval) : δ^2 ≤ 𝔼 u, F u t := by
    have h : δ^2 ≤ (grid f t - a)^2 + (grid g t - b)^2 := by
      change c + δ ≤ a at ha
      change c + δ ≤ b at hb
      rcases min_le_iff.mp (hgrid t) with h|h
      · have h' : δ ≤ -(grid f t - a) := by linarith
        have hh := pow_le_pow_left₀ hδ.le h' 2
        nlinarith [sq_nonneg (grid g t - b)]
      · have h' : δ ≤ -(grid g t - b) := by linarith
        have hh := pow_le_pow_left₀ hδ.le h' 2
        nlinarith [sq_nonneg (grid f t - a)]
    unfold F
    rw [expect_add_distrib]
    exact h.trans (add_le_add (grid_error f a t) (grid_error g b t))
  calc
    δ^2 = (∫ _t, δ^2 ∂μ) := by simp [μ, integral_const]
    _ ≤ (∫ t, (𝔼 u, F u t) ∂μ) :=
      integral_mono (integrable_const _) (expect_integrable hi) he
    _ = 𝔼 u, ∫ t, F u t ∂μ := integral_expect hi
    _ ≤ _ := by
      apply Finset.expect_le univ_nonempty
      intro u _
      obtain ⟨hf₁,hf₂⟩ := diagonal_error f hf hbf u
      obtain ⟨hg₁,hg₂⟩ := diagonal_error g hg hbg u
      unfold F a b μ
      rw [integral_add hf₁ hg₁]
      exact add_le_add hf₂ hg₂

/-- A common upper bound on all finite uniform product grids is valid
for the original two measurable payoffs without a regularity assumption. -/
theorem bound (f g : (E → unitInterval) → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hbg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (c : ℝ)
    (hgrid : ∀ (k : ℕ) [NeZero k] (t : E → Fin k → unitInterval),
      min (grid f t) (grid g t) ≤ c) :
    min (∫ x, f x ∂rolls E) (∫ x, g x ∂rolls E) ≤ c := by
  by_contra! h
  let m := min (∫ x, f x ∂rolls E) (∫ x, g x ∂rolls E)
  let δ := m - c
  have hd : 0 < δ := sub_pos.mpr h
  have hm : c + δ = m := by unfold δ; ring
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / δ^2)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  haveI : NeZero k := ⟨by exact_mod_cast hk'.ne'⟩
  have h₁ : 1 < k * δ^2 := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hk
  have h₂ := gap_bound f g hf hg hbf hbg c δ hd
    (hm.le.trans (min_le_left _ _)) (hm.le.trans (min_le_right _ _)) (hgrid k)
  rw [Fintype.card_fin] at h₂
  field_simp at h₂
  nlinarith

end
end DiceSample

namespace DiceSample
open MeasureTheory Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped BigOperators Classical
noncomputable section

private abbrev FiniteProfile (n k : ℕ) :=
  (i : Fin n) → (SeenDie n i → Fin k) → unitInterval

private def finiteMean {E : Type} [Fintype E] {k : ℕ} (g : (E → Fin k) → ℝ) :=
  𝔼 u : E → Fin k, g u

private def finiteHeads {n k : ℕ} (f : FiniteProfile n k) :=
  finiteMean fun u : Die n → Fin k => ∏ i, ((f i fun d => u d.1 : unitInterval) : ℝ)

private def finiteTails {n k : ℕ} (f : FiniteProfile n k) :=
  finiteMean fun u : Die n → Fin k => ∏ i, (1 - ((f i fun d => u d.1 : unitInterval) : ℝ))

lemma profile_bound {n : ℕ} (c : ℝ)
    (hfinite : ∀ (k : ℕ) [NeZero k] (f : FiniteProfile n k),
      min (finiteHeads f) (finiteTails f) ≤ c)
    (f : Profile n) (hf : ∀ i, Measurable (f i)) :
    min (probAllHeads f) (probAllTails f) ≤ c := by
  let g (i : Fin n) (x : Die n → unitInterval) : ℝ :=
    ((f i fun d => x d.1 : unitInterval) : ℝ)
  have gm (i : Fin n) : Measurable (g i) :=
    measurable_subtype_coe.comp ((hf i).comp
      (measurable_pi_lambda (fun x : Die n → unitInterval => fun d : SeenDie n i => x d.1)
        (fun d => measurable_pi_apply d.1)))
  have gb (i : Fin n) (x : Die n → unitInterval) : g i x ∈ Set.Icc (0:ℝ) 1 :=
    (f i fun d => x d.1).property
  refine bound (fun x => ∏ i, g i x) (fun x => ∏ i, (1 - g i x))
    (measurable_fun_prod univ fun i _ => gm i)
    (measurable_fun_prod univ fun i _ => measurable_const.sub (gm i)) ?_ ?_ c ?_
  · intro x
    exact ⟨prod_nonneg (fun i _ => (gb i x).1),
      prod_le_one (fun i _ => (gb i x).1) (fun i _ => (gb i x).2)⟩
  · intro x
    have h₀ (i : Fin n) : 0 ≤ 1 - g i x := sub_nonneg.mpr (gb i x).2
    have h₁ (i : Fin n) : 1 - g i x ≤ 1 := sub_le_self _ (gb i x).1
    exact ⟨prod_nonneg (fun i _ => h₀ i),
      prod_le_one (fun i _ => h₀ i) (fun i _ => h₁ i)⟩
  · intro k hk t
    exact hfinite k (fun i z => f i (fun d => t d.1 (z d)))

/-- It suffices to bound the game for every finite common die size.
The strategy may still randomize privately at each player. -/
theorem value_le_of_finite {n : ℕ} (c : ℝ)
    (hfinite : ∀ (k : ℕ) [NeZero k] (f : FiniteProfile n k),
      min (finiteHeads f) (finiteTails f) ≤ c) :
    value n ≤ c := by
  apply csSup_le
  · let f : Profile n := fun _ _ => 0
    exact ⟨_, f, fun _ => measurable_const, rfl⟩
  · rintro w ⟨f,hf,rfl⟩
    exact profile_bound c hfinite f hf

end
end DiceSample

namespace DiceLower
open MeasureTheory ProbabilityTheory Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

private abbrev I := unitInterval
variable {m n : ℕ}
private abbrev V (m : ℕ) := Fin 3 ⊕ (Fin m × Bool)
private abbrev J (m : ℕ) := Fin 3 ⊕ Fin m

/-- A global response is implementable if changing unseen dice has no effect. -/
lemma realize (g : Fin n → (Die n → I) → I)
    (hm : ∀ i, Measurable (g i))
    (hl : ∀ i x y, (∀ d : Die n, i ∈ d.val → x d = y d) → g i x = g i y) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      ∀ i (x : Die n → I), f i (fun d => x d.val) = g i x := by
  let full (i : Fin n) (z : SeenDie n i → I) (d : Die n) :=
    if h : i ∈ d.val then z ⟨d,h⟩ else (0:I)
  refine ⟨fun i z => g i (full i z), ?_, ?_⟩
  · intro i
    apply (hm i).comp
    apply measurable_pi_lambda
    intro d
    by_cases h : i ∈ d.val
    · simp only [full, dif_pos h]
      exact measurable_pi_apply _
    · simp only [full, dif_neg h]
      exact measurable_const
  · intro i x
    apply hl
    intro d hd
    simp [full,hd]

lemma coord_prod {E K : Type} [Fintype E] [Fintype K] (d : K → E)
    (hd : Function.Injective d) (f : K → I → ℝ) (hf : ∀ i, Measurable (f i)) :
    (∫ x : E → I, ∏ i, f i (x (d i)) ∂Measure.pi (fun _ => volume)) =
      ∏ i, ∫ z : I, f i z := by
  have hind : iIndepFun (fun k (x : E → I) => x k) (Measure.pi fun _ => volume) :=
    iIndepFun_pi (μ := fun _ : E => (volume : Measure I))
      (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [(hind.precomp hd).integral_fun_prod_comp (f := f)
    (fun i => (measurable_pi_apply _).aemeasurable)
    (fun i => (hf i).aestronglyMeasurable)]
  apply prod_congr rfl
  intro i _
  have he := measurePreserving_eval (fun _ : E => (volume : Measure I)) (d i)
  exact (integral_map he.aemeasurable (hf i).aestronglyMeasurable).symm.trans
    (by rw [he.map_eq])

private def low (a x : I) : ℝ := if x < a then 1 else 0
private def high (a x : I) : ℝ := if x < a then 0 else 1

lemma low_m (a : I) : Measurable (low a) := by
  exact measurable_const.ite measurableSet_Iio measurable_const
lemma high_m (a : I) : Measurable (high a) := by
  exact measurable_const.ite measurableSet_Iio measurable_const

@[simp] lemma low_mean (a : I) : (∫ x : I, low a x) = a := by
  have h : low a = (Set.Iio a).indicator (1 : I → ℝ) := by ext x; simp [low, Set.indicator]
  rw [h,integral_indicator_one measurableSet_Iio]
  simp [Measure.real, a.property.1]

@[simp] lemma high_mean (a : I) : (∫ x : I, high a x) = 1-(a:ℝ) := by
  have h : high a = (Set.Ici a).indicator (1 : I → ℝ) := by
    ext x
    simp only [high, Set.indicator, Set.mem_Ici]
    split <;> split <;> first | rfl | order
  rw [h,integral_indicator_one measurableSet_Ici]
  simp [Measure.real, sub_nonneg.mpr a.property.2]

private def block (d : J m → Die n) (f g h k : I → ℝ) (u : Die n → I) : ℝ :=
  f (u (d (.inl 0))) * g (u (d (.inl 1))) * h (u (d (.inl 2))) *
    ∏ j : Fin m, k (u (d (.inr j)))

lemma block_mean (d : J m → Die n) (hd : Function.Injective d)
    {f g h k : I → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hk : Measurable k) :
    (∫ u, block d f g h k u ∂diceLaw n) =
      (∫ x, f x) * (∫ x, g x) * (∫ x, h x) * (∫ x, k x)^m := by
  let F : J m → I → ℝ := Sum.elim ![f,g,h] (fun _ => k)
  have hm : ∀ j, Measurable (F j) := by
    rintro (i|j)
    · fin_cases i <;> first | exact hf | exact hg | exact hh
    · exact hk
  have he := coord_prod d hd F hm
  simp only [Fintype.prod_sum_type, Fin.prod_univ_three, F, Sum.elim_inl, Sum.elim_inr,
    prod_const,card_univ,Fintype.card_fin] at he
  exact he

variable (e : V m ≃ Fin n)

private def edge (v w : V m) (h : v ≠ w) : Die n :=
  ⟨{e v, e w}, by simp [h]⟩

private def wire : J m → Die n := Sum.elim
  ![edge e (.inl 0) (.inl 1) (by simp), edge e (.inl 1) (.inl 2) (by simp),
    edge e (.inl 2) (.inl 0) (by simp)]
  (fun i => edge e (.inr (i,false)) (.inr (i,true)) (by simp))

lemma wire_inj : Function.Injective (wire e) := by
  rintro (i|i) (j|j) he
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have he' := congrArg Subtype.val he
      simp [wire, edge, Finset.ext_iff] at he'
      first | simpa using he' (e (.inl 0)) | simpa using he' (e (.inl 1))
  · fin_cases i <;>
      have he' := congrArg Subtype.val he <;>
      simp [wire,edge,Finset.ext_iff] at he' <;>
      simpa using he' (e (.inr (j,false)))
  · fin_cases j <;>
      have he' := congrArg Subtype.val he <;>
      simp [wire,edge,Finset.ext_iff] at he' <;>
      simpa using he' (e (.inr (i,false)))
  · have he' := congrArg Subtype.val he
    have h : e (.inr (i,false)) ∈ (wire e (.inr j)).val := by rw [← he']; simp [wire,edge]
    simpa [wire,edge] using h

private def two (a x y : I) : I := if x < a ∨ y < a then 0 else 1

private def response (d : J m → Die n) (a p : I) (u : Die n → I) : V m → I :=
  Sum.elim ![two a (u (d (.inl 0))) (u (d (.inl 2))),
            two a (u (d (.inl 0))) (u (d (.inl 1))),
            two a (u (d (.inl 1))) (u (d (.inl 2)))]
    (fun j => if u (d (.inr j.1)) < p then 1 else 0)

lemma feasible (a p : I) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ ∀ (v : V m) (u : Die n → I),
      f (e v) (fun d => u d.val) = response (wire e) a p u v := by
  let g (i : Fin n) (u : Die n → I) := response (wire e) a p u (e.symm i)
  have hm (i : Fin n) : Measurable (g i) := by
    obtain ⟨v,rfl⟩ := e.surjective i
    simp only [g,Equiv.symm_apply_apply]
    rcases v with v|⟨j,b⟩
    · fin_cases v <;> simp [response,two] <;> apply Measurable.ite _ measurable_const measurable_const <;>
        exact (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const).union
          (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const)
    · simp only [response,Sum.elim_inr]
      exact measurable_const.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
        measurable_const
  have hl (i : Fin n) (x y : Die n → I) (h : ∀ d : Die n, i ∈ d.val → x d = y d) :
      g i x = g i y := by
    obtain ⟨v,rfl⟩ := e.surjective i
    simp only [g,Equiv.symm_apply_apply]
    rcases v with v|⟨j,b⟩
    · fin_cases v <;> simp [response] <;> congr 1 <;> apply h <;> simp [wire,edge]
    · have hh := h (wire e (.inr j)) (by cases b <;> simp [wire,edge])
      simp [response,hh]
  obtain ⟨f,hf,ha⟩ := realize g hm hl
  exact ⟨f,hf,fun v u => by simpa [g] using ha (e v) u⟩

lemma block_int (d : J m → Die n) (a p : I) {f g h : I → ℝ}
    (hf : f = low a ∨ f = high a) (hg : g = low a ∨ g = high a)
    (hh : h = low a ∨ h = high a) :
    Integrable (block d f g h (high p)) (diceLaw n) := by
  let : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have c (t : I) (r : I → ℝ) (hr : r = low t ∨ r = high t) :
      Measurable r ∧ ∀ x, ‖r x‖ ≤ 1 := by
    rcases hr with rfl|rfl
    · exact ⟨low_m _,fun x => by unfold low; split <;> simp⟩
    · exact ⟨high_m _,fun x => by unfold high; split <;> simp⟩
  have hf' := c _ _ hf
  have hg' := c _ _ hg
  have hh' := c _ _ hh
  have hp' := c p (high p) (Or.inr rfl)
  apply Integrable.of_bound (C := 1)
  · unfold block
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · have mf := hf'.1
      have mg := hg'.1
      have mh := hh'.1
      fun_prop
    · exact measurable_fun_prod univ fun j _ =>
        hp'.1.comp (measurable_pi_apply (d (.inr j)))
  · filter_upwards with u
    simp only [block,norm_mul,norm_prod]
    exact mul_le_one₀ (mul_le_one₀
      (mul_le_one₀ (hf'.2 _) (norm_nonneg _) (hg'.2 _)) (norm_nonneg _) (hh'.2 _))
      (prod_nonneg fun i _ => norm_nonneg _)
      (prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hp'.2 _))

private def tailBlocks (d : J m → Die n) (a p : I) (u : Die n → I) : ℝ :=
  block d (low a) (low a) (low a) (high p) u +
  block d (high a) (low a) (low a) (high p) u +
  block d (low a) (high a) (low a) (high p) u +
  block d (low a) (low a) (high a) (high p) u

lemma tail_mean (d : J m → Die n) (hd : Function.Injective d) (a p : I) :
    (∫ u, tailBlocks d a p u ∂diceLaw n) =
    (3*(a:ℝ)^2 - 2*(a:ℝ)^3) * (1-(p:ℝ))^m := by
  have l : low a = low a ∨ low a = high a := Or.inl rfl
  have r : high a = low a ∨ high a = high a := Or.inr rfl
  have ix := block_int d a p l l l
  have iy := block_int d a p r l l
  have iz := block_int d a p l r l
  have iw := block_int d a p l l r
  have ixy : Integrable (fun u => block d (low a) (low a) (low a) (high p) u +
      block d (high a) (low a) (low a) (high p) u) (diceLaw n) := ix.add iy
  have ixyz : Integrable (fun u => block d (low a) (low a) (low a) (high p) u +
      block d (high a) (low a) (low a) (high p) u +
      block d (low a) (high a) (low a) (high p) u) (diceLaw n) := ixy.add iz
  unfold tailBlocks
  rw [integral_add ixyz iw,integral_add ixy iz,integral_add ix iy,
    block_mean d hd (low_m a) (low_m a) (low_m a) (high_m p),
    block_mean d hd (high_m a) (low_m a) (low_m a) (high_m p),
    block_mean d hd (low_m a) (high_m a) (low_m a) (high_m p),
    block_mean d hd (low_m a) (low_m a) (high_m a) (high_m p)]
  simp only [low_mean,high_mean]
  ring

lemma head_factor (d : J m → Die n) (a p : I) (u : Die n → I) :
    (∏ v, (response d a p u v : ℝ)) = block d (high a) (high a) (high a) (low p) u := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_three,Fintype.prod_prod_type,block]
  congr 1
  · by_cases hx : u (d (.inl 0)) < a <;>
      by_cases hy : u (d (.inl 1)) < a <;>
      by_cases hz : u (d (.inl 2)) < a <;>
      simp only [response,Sum.elim_inl, Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,two,high,hx,hy,hz] <;> norm_num
  · apply prod_congr rfl
    intro j _
    by_cases hp : u (d (.inr j)) < p <;>
      simp only [Fintype.prod_bool,response,Sum.elim_inr,low,hp] <;> norm_num

lemma tail_factor (d : J m → Die n) (a p : I) (u : Die n → I) :
    (∏ v, (1-(response d a p u v : ℝ))) = tailBlocks d a p u := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_three,Fintype.prod_prod_type]
  have hpairs : (∏ j : Fin m, ∏ b : Bool, (1-(response d a p u (.inr (j,b)) : ℝ))) =
      ∏ j : Fin m, high p (u (d (.inr j))) := by
    apply prod_congr rfl
    intro j _
    by_cases hp : u (d (.inr j)) < p <;>
      simp only [Fintype.prod_bool,response,Sum.elim_inr,high,hp] <;> norm_num
  rw [hpairs]
  unfold tailBlocks block
  rw [← add_mul,← add_mul,← add_mul]
  congr 1
  by_cases hx : u (d (.inl 0)) < a <;>
    by_cases hy : u (d (.inl 1)) < a <;>
    by_cases hz : u (d (.inl 2)) < a <;>
    simp only [response,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,two,low,high,hx,hy,hz] <;> norm_num

theorem attain (hn : n = 2*m+3) (a p : I) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      probAllHeads f = (1-(a:ℝ))^3 * (p:ℝ)^m ∧
      probAllTails f = (3*(a:ℝ)^2-2*(a:ℝ)^3) * (1-(p:ℝ))^m := by
  let E : V m ≃ Fin n := Fintype.equivOfCardEq (by
    simp [V,Fintype.card_sum,Fintype.card_prod]; omega)
  obtain ⟨f,hf,hr⟩ := feasible E a p
  refine ⟨f,hf,?_,?_⟩
  · have he := block_mean (wire E) (wire_inj E) (high_m a) (high_m a) (high_m a) (low_m p)
    simp only [high_mean,low_mean] at he
    rw [show (1-(a:ℝ))^3 = (1-(a:ℝ)) * (1-(a:ℝ)) * (1-(a:ℝ)) by ring,← he]
    apply integral_congr_ae
    filter_upwards with u
    rw [← head_factor,← Equiv.prod_comp E]
    simp only [hr]
  · rw [← tail_mean (wire E) (wire_inj E)]
    apply integral_congr_ae
    filter_upwards with u
    rw [← tail_factor,← Equiv.prod_comp E]
    simp only [hr]

theorem group_le (hn : n = 2*m+3) : value n ∈ upperBounds (groupPairsValues m) := by
  rintro w ⟨x,hx,y,hy,rfl⟩
  obtain ⟨f,hf,hP,hQ⟩ := attain hn ⟨x,hx⟩ ⟨y,hy⟩
  unfold value
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro w ⟨g,hg,rfl⟩
    refine (min_le_left _ _).trans ?_
    let : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
    let G (i : Fin n) (x : Die n → I) : ℝ := (g i fun d => x d.val : I)
    have hm (i : Fin n) : Measurable (G i) := measurable_subtype_coe.comp ((hg i).comp
      (measurable_pi_lambda _ (fun d => measurable_pi_apply d.val)))
    have hmem (i : Fin n) (x : Die n → I) : G i x ∈ Set.Icc (0:ℝ) 1 :=
      (g i fun d => x d.val).property
    have hprod (x : Die n → I) : ∏ i, G i x ≤ 1 :=
      prod_le_one (fun i _ => (hmem i x).1) (fun i _ => (hmem i x).2)
    have hint : Integrable (fun x => ∏ i, G i x) (diceLaw n) := by
      apply Integrable.of_bound (C := 1)
      · exact (measurable_fun_prod univ fun i _ => hm i).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hmem i x).1)]
        exact hprod x
    exact (integral_mono hint (integrable_const 1) hprod).trans (by simp)
  · exact ⟨f,hf,by rw [hP,hQ]⟩

theorem group_max (m : ℕ) : ∃ c, IsGreatest (groupPairsValues m) c := by
  let f (z : ℝ × ℝ) := min ((1-z.1)^3 * z.2^m) ((3*z.1^2-2*z.1^3)*(1-z.2)^m)
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨a,p⟩,⟨ha,hp⟩,hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) (by exact ⟨(0,0),by norm_num⟩) h.continuousOn
  refine ⟨f (a,p), ⟨a,ha,p,hp,rfl⟩, ?_⟩
  rintro w ⟨b,hb',q,hq,rfl⟩
  exact hb (a := (b,q)) ⟨hb',hq⟩

theorem maximum_of_upper (hn : n = 2*m+3)
    (h : ∀ c, IsGreatest (groupPairsValues m) c → value n ≤ c) :
    IsGreatest (groupPairsValues m) (value n) := by
  obtain ⟨c,hc⟩ := group_max m
  rwa [le_antisymm (h c hc) (group_le hn hc.1)]

end
end DiceLower

/-!
Two-face compression. Orient a single pair of faces on one die, and sort
the two corresponding conditional values of each player in every fiber.
The two unanimity probabilities both increase weakly. We keep track of
the ordered sum of the faces to detect every strict inversion.
-/
namespace DiceSort
open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] {k : ℕ}

lemma aligned (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∏ i, p i) + (∏ i, q i) ≤ (∏ i, min (p i) (q i)) + ∏ i, max (p i) (q i) := by
  let d := ∏ i, max (p i) (q i)
  have hp' : (∏ i, p i) ≤ d := prod_le_prod (fun i _ => hp i) (fun _ _ => le_max_left _ _)
  have hq' : (∏ i, q i) ≤ d := prod_le_prod (fun i _ => hq i) (fun _ _ => le_max_right _ _)
  have hd : 0 ≤ d := (prod_nonneg fun i _ => hp i).trans hp'
  have hprod : (∏ i, min (p i) (q i)) * d = (∏ i, p i) * ∏ i, q i := by
    unfold d
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    simp only [min_mul_max]
  change _ ≤ _ + d
  rcases hd.eq_or_lt with h|h
  · have hc : 0 ≤ ∏ i, min (p i) (q i) := prod_nonneg (fun i _ => le_min (hp i) (hq i))
    linarith
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')]

private def swapRoll (e : E) (a b : Fin k) : (E → Fin k) ≃ (E → Fin k) :=
  Equiv.piCongrRight fun j => if j = e then Equiv.swap a b else Equiv.refl _

variable (e : E) (a b : Fin k)

omit [Fintype E] in
lemma swap_at (x : E → Fin k) : swapRoll e a b x e = Equiv.swap a b (x e) := by
  simp [swapRoll]

omit [Fintype E] in
lemma swap_off (x : E → Fin k) {j : E} (hj : j ≠ e) : swapRoll e a b x j = x j := by
  simp [swapRoll, hj]

omit [Fintype E] in
lemma swap_twice (x : E → Fin k) : swapRoll e a b (swapRoll e a b x) = x := by
  funext j
  by_cases h : j = e
  · subst j
    simp [swap_at]
  · simp only [swap_off e a b _ h]

private def sorted (f : I → (E → Fin k) → ℝ) (i : I) (x : E → Fin k) :=
  if x e = a then min (f i x) (f i (swapRoll e a b x))
  else if x e = b then max (f i x) (f i (swapRoll e a b x))
  else f i x

omit [Fintype E] [Fintype I] in
lemma sort_pair (hab : a < b) (f : I → (E → Fin k) → ℝ) (i : I)
    (x : E → Fin k) (hx : x e = a) :
    sorted e a b f i x = min (f i x) (f i (swapRoll e a b x)) ∧
    sorted e a b f i (swapRoll e a b x) = max (f i x) (f i (swapRoll e a b x)) := by
  simp [sorted, swap_at, hx, hab.ne', swap_twice, max_comm]

private def Local (V : I → E → Prop) (f : I → (E → Fin k) → ℝ) : Prop :=
  ∀ i x y, (∀ j, V i j → x j = y j) → f i x = f i y

omit [Fintype I] [Fintype E] in
lemma sorted_local {V : I → E → Prop} {f : I → (E → Fin k) → ℝ}
    (hf : Local V f) : Local V (sorted e a b f) := by
  intro i x y h
  have hxy := hf i x y h
  by_cases hv : V i e
  · have hs : f i (swapRoll e a b x) = f i (swapRoll e a b y) := by
      apply hf
      intro j hj
      by_cases he : j = e
      · subst j
        rw [swap_at, swap_at, h e hv]
      · rw [swap_off e a b _ he, swap_off e a b _ he, h j hj]
    simp only [sorted, h e hv, hxy, hs]
  · have he (z : E → Fin k) : f i (swapRoll e a b z) = f i z :=
      hf i _ _ fun j hj => swap_off e a b z (by rintro rfl; exact hv hj)
    simp [sorted, he, hxy]

omit [Fintype I] [Fintype E] in
lemma sorted_range (f : I → (E → Fin k) → ℝ) (i : I) :
    Set.range (sorted e a b f i) ⊆ Set.range (f i) := by
  rintro _ ⟨x,rfl⟩
  unfold sorted
  rcases le_total (f i x) (f i (swapRoll e a b x)) with h|h
  · rw [min_eq_left h, max_eq_right h]
    split_ifs <;> exact Set.mem_range_self _
  · rw [min_eq_right h, max_eq_left h]
    split_ifs <;> exact Set.mem_range_self _

/-- It is enough to compare the sum on each affected two-point orbit. -/
lemma sum_pairwise (f g : (E → Fin k) → ℝ)
    (hs : ∀ x, x e = a → f x + f (swapRoll e a b x) ≤ g x + g (swapRoll e a b x))
    (hu : ∀ x, x e ≠ a → x e ≠ b → f x = g x) :
    (∑ x, f x) ≤ ∑ x, g x ∧
      (∀ x, x e = a → f x + f (swapRoll e a b x) < g x + g (swapRoll e a b x) →
        (∑ y, f y) < ∑ y, g y) := by
  have h (x : E → Fin k) (_ : x ∈ (univ : Finset (E → Fin k))) :
      f x + f (swapRoll e a b x) ≤ g x + g (swapRoll e a b x) := by
    by_cases ha : x e = a
    · exact hs x ha
    by_cases hb : x e = b
    · have h' := hs (swapRoll e a b x) (by simp [swap_at,hb])
      rw [swap_twice, add_comm, add_comm (g _)] at h'
      exact h'
    · have h' : swapRoll e a b x = x := by
        funext j
        by_cases hj : j = e
        · subst j
          rw [swap_at, Equiv.swap_apply_of_ne_of_ne ha hb]
        · exact swap_off e a b x hj
      rw [h', hu x ha hb]
  have hf := Equiv.sum_comp (swapRoll e a b) f
  have hg := Equiv.sum_comp (swapRoll e a b) g
  constructor
  · have hl := sum_le_sum h
    rw [sum_add_distrib, sum_add_distrib, hf, hg] at hl
    linarith
  · intro x _ hx
    have hl := sum_lt_sum h ⟨x, mem_univ x, hx⟩
    rw [sum_add_distrib, sum_add_distrib, hf, hg] at hl
    linarith

private def H (f : I → (E → Fin k) → ℝ) := ∑ x, ∏ i, f i x
private def T (f : I → (E → Fin k) → ℝ) := ∑ x, ∏ i, (1 - f i x)

lemma heads_sort (hab : a < b) (f : I → (E → Fin k) → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1) :
    H f ≤ H (sorted e a b f) := by
  refine (sum_pairwise e a b (fun x => ∏ i, f i x)
    (fun x => ∏ i, sorted e a b f i x) ?_ ?_).1
  · intro x hx
    simp only [(fun i => (sort_pair e a b hab f i x hx).1),
      (fun i => (sort_pair e a b hab f i x hx).2)]
    exact aligned (fun i => f i x) (fun i => f i (swapRoll e a b x))
      (fun i => (hf i _).1) (fun i => (hf i _).1)
  · intro x ha hb
    simp only [sorted, if_neg ha, if_neg hb]

lemma tails_sort (hab : a < b) (f : I → (E → Fin k) → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1) :
    T f ≤ T (sorted e a b f) := by
  refine (sum_pairwise e a b (fun x => ∏ i, (1 - f i x))
    (fun x => ∏ i, (1 - sorted e a b f i x)) ?_ ?_).1
  · intro x hx
    have h := aligned (fun i => 1 - f i x) (fun i => 1 - f i (swapRoll e a b x))
      (fun i => sub_nonneg.mpr (hf i _).2) (fun i => sub_nonneg.mpr (hf i _).2)
    simp only [min_sub_sub_left,max_sub_sub_left] at h
    simp only [(fun i => (sort_pair e a b hab f i x hx).1),
      (fun i => (sort_pair e a b hab f i x hx).2)]
    exact h.trans_eq (add_comm _ _)
  · intro x ha hb
    simp only [sorted, if_neg ha, if_neg hb]

end
end DiceSort

namespace DiceSort
open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] {k : ℕ}

private def rank (x : E → Fin k) : ℝ := ∑ j, ((x j).val : ℝ)

lemma rank_swap {e : E} {a b : Fin k} (hab : a < b) {x : E → Fin k} (hx : x e = a) :
    rank x < rank (swapRoll e a b x) := by
  have h : ((x e).val : ℝ) < ((swapRoll e a b x e).val : ℝ) := by
    rw [swap_at,hx,Equiv.swap_apply_left]
    exact_mod_cast (show a.val < b.val from hab)
  apply sum_lt_sum _ ⟨e, mem_univ e, h⟩
  intro j _
  by_cases hj : j = e
  · subst j
    exact h.le
  · rw [swap_off e a b _ hj]

private def score (f : I → (E → Fin k) → ℝ) := ∑ x, ∑ i, rank x * f i x

lemma score_swap {e : E} {a b : Fin k} (hab : a < b)
    (f : I → (E → Fin k) → ℝ) (x : E → Fin k) (hx : x e = a) (i : I) :
    let y := swapRoll e a b x
    let g := sorted e a b f
    rank x * f i x + rank y * f i y ≤ rank x * g i x + rank y * g i y ∧
      (f i y < f i x → rank x * f i x + rank y * f i y < rank x * g i x + rank y * g i y) := by
  dsimp only
  rw [(sort_pair e a b hab f i x hx).1, (sort_pair e a b hab f i x hx).2]
  rcases le_or_gt (f i x) (f i (swapRoll e a b x)) with h|h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨le_rfl, fun h' => (h.not_gt h').elim⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    have h' := mul_pos (sub_pos.mpr (rank_swap hab hx)) (sub_pos.mpr h)
    constructor
    · nlinarith only [h']
    · intro _
      nlinarith only [h']

lemma score_strict {e : E} {a b : Fin k} (hab : a < b)
    (f : I → (E → Fin k) → ℝ) (x : E → Fin k) (hx : x e = a)
    (i : I) (hi : f i (swapRoll e a b x) < f i x) :
    score f < score (sorted e a b f) := by
  let g := sorted e a b f
  let A := fun x => ∑ j, rank x * f j x
  let B := fun x => ∑ j, rank x * g j x
  have hs (z : E → Fin k) (hz : z e = a) :
      A z + A (swapRoll e a b z) ≤ B z + B (swapRoll e a b z) := by
    unfold A B
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => (score_swap hab f z hz j).1
  have hu (z : E → Fin k) (ha : z e ≠ a) (hb : z e ≠ b) : A z = B z := by
    simp only [A, B, g, sorted, if_neg ha, if_neg hb]
  apply (sum_pairwise e a b A B hs hu).2 x hx
  unfold A B
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_lt_sum (fun j _ => (score_swap hab f x hx j).1)
    ⟨i, mem_univ i, (score_swap hab f x hx i).2 hi⟩

lemma mono_of_swap (f : (E → Fin k) → ℝ)
    (h : ∀ (e : E) (a b : Fin k), a < b → ∀ x, x e = a → f x ≤ f (swapRoll e a b x)) :
    Monotone f := by
  have aux (s : Finset E) : ∀ x y : E → Fin k, x ≤ y → (∀ j, j ∉ s → x j = y j) →
      f x ≤ f y := by
    induction s using Finset.induction_on with
    | empty =>
      intro x y _ he
      exact (congrArg f (funext fun j => he j (notMem_empty j))).le
    | @insert e s _ ih =>
      intro x y hxy he
      rcases (hxy e).eq_or_lt with heq|hlt
      · refine ih x y hxy ?_
        intro j hj
        by_cases hje : j = e
        · subst j
          exact heq
        · exact he j (by simp [hje,hj])
      · refine (h e (x e) (y e) hlt x rfl).trans (ih _ y ?_ ?_)
        · intro j
          by_cases hje : j = e
          · subst j
            simp [swap_at]
          · rw [swap_off e _ _ _ hje]
            exact hxy j
        · intro j hj
          by_cases hje : j = e
          · subst j
            simp [swap_at]
          · rw [swap_off e _ _ _ hje]
            exact he j (by simp [hje,hj])
  exact fun x y hxy => aux univ x y hxy (by simp)

/-- Simultaneous monotone compression for finite independent dice. No
restriction on the visibility relation, or on private randomization. -/
theorem compress {V : I → E → Prop} (f : I → (E → Fin k) → ℝ)
    (hf : Local V f) (hb : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1) :
    ∃ g : I → (E → Fin k) → ℝ, Local V g ∧ (∀ i x, g i x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i, Monotone (g i)) ∧ H f ≤ H g ∧ T f ≤ T g := by
  let S : Set (I → (E → Fin k) → ℝ) := {g |
    (∀ i, Set.range (g i) ⊆ Set.range (f i)) ∧ Local V g ∧ H f ≤ H g ∧ T f ≤ T g}
  have hs : S.Finite := by
    let R (i : I) := {p : (E → Fin k) → ℝ | ∀ x, p x ∈ Set.range (f i)}
    have hr (i : I) : (R i).Finite :=
      Set.Finite.pi' (t := fun _ : E → Fin k => Set.range (f i)) (fun _ => Set.finite_range _)
    refine (Set.Finite.pi' (t := R) hr).subset ?_
    intro g hg i x
    exact hg.1 i (Set.mem_range_self x)
  have hs' : S.Nonempty := ⟨f, fun _ => Set.Subset.rfl, hf, le_rfl, le_rfl⟩
  obtain ⟨g,hg,hmax⟩ := S.exists_max_image score hs hs'
  obtain ⟨hr,hl,hH,hT⟩ := hg
  have hb' (i : I) (x : E → Fin k) : g i x ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨y,hy⟩ := hr i (Set.mem_range_self x)
    rw [← hy]
    exact hb i y
  refine ⟨g,hl,hb',?_,hH,hT⟩
  intro i
  apply mono_of_swap
  intro e a b hab x hx
  by_contra! hi
  have hs'' : sorted e a b g ∈ S :=
    ⟨fun j => (sorted_range e a b g j).trans (hr j), sorted_local e a b hl,
      hH.trans (heads_sort e a b hab g hb'), hT.trans (tails_sort e a b hab g hb')⟩
  exact (score_strict hab g x hx i hi).not_ge (hmax _ hs'')

end
end DiceSort

/-!
A uniform average of pairs of reals is coordinatewise dominated by a
convex combination of two of those pairs. The order on the index type
only determines how the two faces are labelled.
-/
namespace DiceChord
open Finset
open scoped Classical BigOperators
noncomputable section

variable {D : Type} [Fintype D] [Nonempty D]

lemma segment {a b x y u v r : ℝ} (hx : x < a) (hu : a ≤ u)
    (hy : y - b = r * (a - x)) (hv : b ≤ v + r * (u - a)) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, a ≤ (1-p)*x + p*u ∧ b ≤ (1-p)*y + p*v := by
  have hd : 0 < u - x := by linarith
  let p := (a-x)/(u-x)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hx.le) hd.le
  have hp' : p ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : p * (u-x) = a-x := div_mul_cancel₀ _ hd.ne'
  refine ⟨p, ⟨hp,hp'⟩, ?_, ?_⟩
  · linarith
  · have h₁ := mul_nonneg hp (sub_nonneg.mpr hv)
    have h₂ := congrArg (fun z : ℝ => (1-p)*z) hy
    have h₃ := congrArg (fun z : ℝ => r*z) he
    linarith only [h₁,h₂,h₃]

lemma chord (f g : D → ℝ) :
    ∃ i j : D, ∃ p ∈ Set.Icc (0:ℝ) 1,
      (𝔼 l, f l) ≤ (1-p)*f i + p*f j ∧
      (𝔼 l, g l) ≤ (1-p)*g i + p*g j := by
  let a := 𝔼 l, f l
  let b := 𝔼 l, g l
  let s := univ.filter (fun i => f i < a)
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => (g i-b)/(a-f i)) hs
    have hi' : f i < a := (mem_filter.mp hi).2
    let r := (g i-b)/(a-f i)
    let L (j : D) := g j + r*(f j - a)
    have hlow (j : D) (hj : f j < a) : L j ≤ b := by
      have h : (g j-b)/(a-f j) ≤ r := hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩)
      have h' := (div_le_iff₀ (sub_pos.mpr hj)).mp h
      unfold L
      linarith
    have hmean : (𝔼 j, L j) = b := by
      simp only [L, expect_add_distrib, ← mul_expect, expect_sub_distrib, Fintype.expect_const]
      change b + r*(a-a) = b
      ring
    have hhigh : ∃ j, a ≤ f j ∧ b ≤ L j := by
      by_contra! hc
      obtain ⟨j,_,hj⟩ := exists_le_of_le_expect (f := f) univ_nonempty (le_refl a)
      have hle (l : D) (_ : l ∈ (univ : Finset D)) : L l ≤ b := by
        rcases lt_or_ge (f l) a with h|h
        · exact hlow l h
        · exact (hc l h).le
      have hh := expect_lt_expect (g := fun _ => b) hle ⟨j,mem_univ j,hc j hj⟩
      rw [hmean, Fintype.expect_const] at hh
      exact lt_irrefl _ hh
    obtain ⟨j,hj,hj'⟩ := hhigh
    exact ⟨i,j,segment hi' hj
      (show g i-b = r*(a-f i) from (div_mul_cancel₀ _ (sub_pos.mpr hi').ne').symm) hj'⟩
  · obtain ⟨j,_,hj⟩ := exists_le_of_le_expect (f := g) univ_nonempty (le_refl b)
    have hj' : a ≤ f j := le_of_not_gt fun h => hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨j,j,0,⟨le_rfl,zero_le_one⟩, by simpa using hj', by simpa using hj⟩

theorem ordered_chord [LinearOrder D] (f g : D → ℝ) :
    ∃ i j : D, i ≤ j ∧ ∃ p ∈ Set.Icc (0:ℝ) 1,
      (𝔼 l, f l) ≤ (1-p)*f i + p*f j ∧
      (𝔼 l, g l) ≤ (1-p)*g i + p*g j := by
  obtain ⟨i,j,p,⟨hp,hp'⟩,hf,hg⟩ := chord f g
  rcases le_total i j with h|h
  · exact ⟨i,j,h,p,⟨hp,hp'⟩,hf,hg⟩
  · exact ⟨j,i,h,1-p,⟨by linarith,by linarith⟩, by linarith, by linarith⟩

end
end DiceChord

/-! Finite product weights and the effect of changing one marginal. -/
namespace DiceChord
open Finset
open scoped Classical BigOperators
noncomputable section
variable {E D B : Type} [Fintype E] [Fintype D] [Fintype B]

private def weighted (w : E → D → ℝ) (f : (E → D) → ℝ) : ℝ :=
  ∑ x, (∏ e, w e (x e)) * f x

private def flat (D : Type) [Fintype D] : D → ℝ := fun _ => 1 / (Fintype.card D : ℝ)

lemma weighted_flat (f : (E → D) → ℝ) :
    weighted (fun _ => flat D) f = 𝔼 x, f x := by
  simp only [weighted, flat, prod_const, card_univ, ← mul_sum, expect_eq_sum_div_card,
    Fintype.card_fun, Nat.cast_pow, one_mul, inv_pow, div_eq_mul_inv]
  rw [mul_comm]

private def slice (w : E → D → ℝ) (e : E) (f : (E → D) → ℝ) (a : D) : ℝ :=
  ∑ r : {j : E // j ≠ e} → D,
    let y := (Equiv.funSplitAt e D).symm (a,r)
    (∏ j ∈ univ.erase e, w j (y j)) * f y

lemma weighted_slice (w v : E → D → ℝ) (e : E) (f : (E → D) → ℝ)
    (h : ∀ j, j ≠ e → v j = w j) :
    weighted v f = ∑ a, v e a * slice w e f a := by
  unfold weighted
  rw [← Equiv.sum_comp (Equiv.funSplitAt e D).symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  unfold slice
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  let y := (Equiv.funSplitAt e D).symm (a,r)
  have he : y e = a := congrArg Prod.fst ((Equiv.funSplitAt e D).apply_symm_apply (a,r))
  have hv : (∏ j ∈ univ.erase e, v j (y j)) = ∏ j ∈ univ.erase e, w j (y j) := by
    apply prod_congr rfl
    intro j hj
    rw [h j (ne_of_mem_erase hj)]
  change (∏ j, v j (y j)) * f y = v e a * ((∏ j ∈ univ.erase e, w j (y j)) * f y)
  rw [← mul_prod_erase _ _ (mem_univ e),he,hv,mul_assoc]

lemma weighted_one_flat (w : E → D → ℝ) (e : E) (f : (E → D) → ℝ)
    (he : w e = flat D) : weighted w f = 𝔼 a, slice w e f a := by
  rw [weighted_slice w w e f (fun _ _ => rfl), he, expect_eq_sum_div_card, card_univ]
  unfold flat
  rw [← mul_sum]
  ring

private def push (r : B → D) (w : B → ℝ) (a : D) : ℝ :=
  ∑ b, if a = r b then w b else 0

lemma push_sum (r : B → D) (w : B → ℝ) (f : D → ℝ) :
    (∑ a, push r w a * f a) = ∑ b, w b * f (r b) := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma weighted_push (r : E → B → D) (w : E → B → ℝ) (f : (E → D) → ℝ) :
    weighted (fun e => push (r e) (w e)) f = weighted w (fun y => f (fun e => r e (y e))) := by
  have he (x : E → D) : (∏ e, push (r e) (w e) (x e)) * f x =
      ∑ y : E → B, if x = (fun e => r e (y e)) then (∏ e, w e (y e)) * f x else 0 := by
    unfold push
    rw [Fintype.prod_sum (fun e (b : B) => if x e = r e b then w e b else 0), sum_mul]
    apply sum_congr rfl
    intro y _
    rw [Fintype.prod_ite_zero (p := fun e => x e = r e (y e)) (f := fun e => w e (y e))]
    by_cases hx : x = fun e => r e (y e)
    · subst x
      simp
    · rw [if_neg (fun h => hx (funext h)), if_neg hx, zero_mul]
  unfold weighted
  simp_rw [he]
  rw [sum_comm]
  simp

private def coin (p : ℝ) (b : Fin 2) := if b = 0 then 1-p else p
private def faces (l h : D) (b : Fin 2) := if b = 0 then l else h

omit [Fintype D] in
lemma faces_mono [LinearOrder D] {l h : D} (hlh : l ≤ h) : Monotone (faces l h) := by
  intro i j hij
  unfold faces
  split_ifs with hi hj hj
  · exact le_rfl
  · exact hlh
  · omega
  · exact le_rfl

lemma weighted_replaced (w : E → D → ℝ) (e : E) (f : (E → D) → ℝ) (l h : D) (p : ℝ) :
    weighted (Function.update w e (push (faces l h) (coin p))) f =
      (1-p)*slice w e f l + p*slice w e f h := by
  rw [weighted_slice w _ e f (fun j hj => Function.update_of_ne hj _ _),
    Function.update_self, push_sum, Fin.sum_univ_two]
  simp [coin, faces]

end
end DiceChord

namespace DiceChord
open Finset
open scoped Classical BigOperators
noncomputable section
variable {E D : Type} [Fintype E] [Fintype D] [Nonempty D] [LinearOrder D]

/-- Eliminate one uniform coordinate at a time. Previously replaced
coordinates keep exactly their two face values and their probabilities. -/
lemma reduce_on (s : Finset E) (f g : (E → D) → ℝ) :
    ∃ w : E → D → ℝ,
      (∀ e ∈ s, ∃ (r : Fin 2 → D) (p : ℝ), Monotone r ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
        w e = push r (coin p)) ∧
      (∀ e ∉ s, w e = flat D) ∧
      (𝔼 x, f x) ≤ weighted w f ∧ (𝔼 x, g x) ≤ weighted w g := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => flat D, ?_, fun _ _ => rfl, (weighted_flat f).ge, (weighted_flat g).ge⟩
    simp
  | @insert e s hes ih =>
    obtain ⟨w,hb,hu,hf,hg⟩ := ih
    obtain ⟨l,h,hlh,p,hp,hf',hg'⟩ := ordered_chord (slice w e f) (slice w e g)
    let v := Function.update w e (push (faces l h) (coin p))
    refine ⟨v,?_,?_,hf.trans ?_,hg.trans ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hjs
      · exact ⟨faces l h,p,faces_mono hlh,hp,Function.update_self ..⟩
      · have hne : j ≠ e := by rintro rfl; exact hes hjs
        rw [show v j = w j from Function.update_of_ne hne _ _]
        exact hb j hjs
    · intro j hj
      have hne : j ≠ e := fun h => hj (mem_insert.mpr (Or.inl h))
      exact (show v j = w j from Function.update_of_ne hne _ _).trans
        (hu j (fun h => hj (mem_insert.mpr (Or.inr h))))
    · unfold v
      rw [weighted_one_flat w e f (hu e hes), weighted_replaced]
      exact hf'
    · unfold v
      rw [weighted_one_flat w e g (hu e hes), weighted_replaced]
      exact hg'

/-- A pair of arbitrary payoffs on a finite product is dominated by a
pair on a binary product, keeping the order of the faces in each coordinate. -/
theorem reduce_uniform (f g : (E → D) → ℝ) :
    ∃ (r : E → Fin 2 → D) (p : E → ℝ), (∀ e, Monotone (r e)) ∧
      (∀ e, p e ∈ Set.Icc (0:ℝ) 1) ∧
      (𝔼 x, f x) ≤ weighted (fun e => coin (p e)) (fun y => f (fun e => r e (y e))) ∧
      (𝔼 x, g x) ≤ weighted (fun e => coin (p e)) (fun y => g (fun e => r e (y e))) := by
  obtain ⟨w,h,_,hf,hg⟩ := reduce_on univ f g
  choose r p hm hp hw using fun e => h e (mem_univ e)
  have he : w = fun e => push (r e) (coin (p e)) := funext hw
  rw [he, weighted_push] at hf hg
  exact ⟨r,p,hm,hp,hf,hg⟩

end
end DiceChord

/-! Deterministic finite strategies with an arbitrary visibility relation. -/
namespace DiceSort
open Finset DiceChord
open scoped Classical BigOperators
noncomputable section

variable {I E D : Type} [Fintype I] [Fintype E] {k : ℕ}

private def Pure (f : I → (E → D) → ℝ) : Prop :=
  ∀ i x, f i x = 0 ∨ f i x = 1

private def Observable (V : I → E → Prop) (f : I → (E → D) → ℝ) : Prop :=
  ∀ i x y, (∀ e, V i e → x e = y e) → f i x = f i y

omit [Fintype I] [Fintype E] in
lemma Pure.bounded {f : I → (E → D) → ℝ} (h : Pure f) (i : I) (x : E → D) :
    f i x ∈ Set.Icc (0:ℝ) 1 := by
  rcases h i x with h|h <;> rw [h] <;> simp

/-- Maximize the same score as in compression, this time on the
finite set of deterministic profiles. -/
theorem compress_pure {V : I → E → Prop} (f : I → (E → Fin k) → ℝ)
    (hf : Local V f) (hb : Pure f) :
    ∃ g : I → (E → Fin k) → ℝ, Local V g ∧ Pure g ∧
      (∀ i, Monotone (g i)) ∧ H f ≤ H g ∧ T f ≤ T g := by
  let S : Set (I → (E → Fin k) → ℝ) := {g |
    Pure g ∧ Local V g ∧ H f ≤ H g ∧ T f ≤ T g}
  have hs : S.Finite := by
    let R := {p : (E → Fin k) → ℝ | ∀ x, p x ∈ ({0,1} : Set ℝ)}
    have hr : R.Finite :=
      Set.Finite.pi' (t := fun _ : E → Fin k => ({0,1} : Set ℝ))
        (fun _ => by simp)
    refine (Set.Finite.pi' (t := fun _ : I => R) (fun _ => hr)).subset ?_
    intro g hg i x
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1 i x
  have hs' : S.Nonempty := ⟨f,hb,hf,le_rfl,le_rfl⟩
  obtain ⟨g,hg,hmax⟩ := S.exists_max_image score hs hs'
  obtain ⟨hp,hl,hH,hT⟩ := hg
  refine ⟨g,hl,hp,?_,hH,hT⟩
  intro i
  apply mono_of_swap
  intro e a b hab x hx
  by_contra! hi
  have hg' : Pure (sorted e a b g) := by
    intro j y
    obtain ⟨z,hz⟩ := sorted_range e a b g j (Set.mem_range_self y)
    rw [← hz]
    exact hp j z
  have hs'' : sorted e a b g ∈ S :=
    ⟨hg', sorted_local e a b hl,
      hH.trans (heads_sort e a b hab g hp.bounded), hT.trans (tails_sort e a b hab g hp.bounded)⟩
  exact (score_strict hab g x hx i hi).not_ge (hmax _ hs'')

private def mean [Fintype D] (f : (E → D) → ℝ) : ℝ := 𝔼 x, f x

private def binaryHeads (p : E → ℝ) (f : I → (E → Fin 2) → ℝ) : ℝ :=
  weighted (fun e => coin (p e)) (fun x => ∏ i, f i x)

private def binaryTails (p : E → ℝ) (f : I → (E → Fin 2) → ℝ) : ℝ :=
  weighted (fun e => coin (p e)) (fun x => ∏ i, (1 - f i x))

private def BooleanBinaryBound (V : I → E → Prop) (c : ℝ) : Prop :=
  ∀ (p : E → ℝ) (g : I → (E → Fin 2) → ℝ),
    (∀ e, p e ∈ Set.Icc (0:ℝ) 1) → Local V g → Pure g → (∀ i, Monotone (g i)) →
    min (binaryHeads p g) (binaryTails p g) ≤ c

theorem boolean_domination [NeZero k] {V : I → E → Prop}
    (f : I → (E → Fin k) → ℝ) (hf : Local V f) (hb : Pure f) :
    ∃ (p : E → ℝ) (g : I → (E → Fin 2) → ℝ),
      (∀ e, p e ∈ Set.Icc (0:ℝ) 1) ∧ Local V g ∧ Pure g ∧ (∀ i, Monotone (g i)) ∧
      mean (fun x => ∏ i, f i x) ≤ binaryHeads p g ∧
      mean (fun x => ∏ i, (1 - f i x)) ≤ binaryTails p g := by
  obtain ⟨u,hu,hb',hm,hH,hT⟩ := compress_pure f hf hb
  obtain ⟨r,p,hr,hp,h₁,h₂⟩ := reduce_uniform (fun x => ∏ i, u i x)
    (fun x => ∏ i, (1 - u i x))
  let R := fun x : E → Fin 2 => fun e => r e (x e)
  have hR : Monotone R := fun _ _ h e => hr e (h e)
  let g (i : I) (x : E → Fin 2) := u i (R x)
  refine ⟨p,g,hp,?_,fun i x => hb' i (R x),fun i => (hm i).comp hR,?_,?_⟩
  · intro i x y h
    apply hu
    intro e he
    exact congrArg (r e) (h e he)
  · refine le_trans ?_ h₁
    rw [mean, expect_eq_sum_div_card, expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hH (by positivity)
  · refine le_trans ?_ h₂
    rw [mean, expect_eq_sum_div_card, expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hT (by positivity)

/-- The binary bound implies the same upper bound for all local
deterministic strategies with a common arbitrary finite uniform die. -/
theorem uniform_of_boolean_binary [Fintype D] [Nonempty D]
    {V : I → E → Prop} {c : ℝ} (h : BooleanBinaryBound V c)
    (f : I → (E → D) → ℝ) (hf : Observable V f) (hb : Pure f) :
    min (mean fun x => ∏ i, f i x) (mean fun x => ∏ i, (1 - f i x)) ≤ c := by
  let r := (Fintype.equivFin D).symm
  let R : (E → Fin (Fintype.card D)) ≃ (E → D) := Equiv.piCongrRight fun _ => r
  let F (i : I) (x : E → Fin (Fintype.card D)) := f i (R x)
  have hF : Local V F := by
    intro i x y hxy
    exact hf i _ _ fun e he => congrArg r (hxy e he)
  have hB : Pure F := fun i x => hb i (R x)
  have : NeZero (Fintype.card D) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨p,g,hp,hg,hg',hm,hH,hT⟩ := boolean_domination F hF hB
  have ht (A : (E → D) → ℝ) : mean A = mean (fun x => A (R x)) :=
    (Fintype.expect_equiv R _ _ fun _ => rfl).symm
  rw [ht (fun x => ∏ i, f i x), ht (fun x => ∏ i, (1 - f i x))]
  exact (min_le_min hH hT).trans (h p g hp hg hg' hm)

end
end DiceSort

namespace DiceSort
open Finset
open scoped BigOperators Classical
noncomputable section

variable {E I : Type} [Fintype E] [Fintype I] {k : ℕ}

private abbrev Packet (I : Type) (k : ℕ) := Fin k × (I → Fin k)

/-- The first component gives the public face. Player i reads its own
private component from the packet of the chosen incident die tip i. -/
private def project (tip : I → E) (x : E → Packet I k) : E ⊕ I → Fin k :=
  Sum.elim (fun e => (x e).1) (fun i => (x (tip i)).2 i)

private def liftRoll (y : E ⊕ I → Fin k) : E → Packet I k :=
  fun e => (y (.inl e), fun i => y (.inr i))

omit [Fintype E] [Fintype I] in
lemma project_add_lift [NeZero k] (tip : I → E)
    (x : E → Packet I k) (y : E ⊕ I → Fin k) :
    project tip (x + liftRoll y) = project tip x + y := by
  funext j
  cases j <;> rfl

lemma mean_translation {D B : Type} [Fintype D] [Fintype B]
    [AddCommGroup D] [AddCommGroup B]
    (P : (E → D) → I → B) (L : (I → B) → E → D)
    (hP : ∀ x y, P (x + L y) = P x + y) (f : (I → B) → ℝ) :
    mean f = mean (fun x => f (P x)) := by
  have h₁ (x : E → D) : (𝔼 y : I → B, f (P x + y)) = mean f :=
    Fintype.expect_equiv (Equiv.addLeft (P x)) _ f (fun _ => rfl)
  have h₂ (y : I → B) : (𝔼 x : E → D, f (P x + y)) = mean (fun x => f (P x)) := by
    refine Fintype.expect_equiv (Equiv.addRight (L y)) _ (fun x => f (P x)) ?_
    intro x
    change f (P x + y) = f (P (x + L y))
    rw [hP]
  have h := expect_comm univ univ (fun (x : E → D) (y : I → B) => f (P x + y))
  simp only [h₁, h₂, Fintype.expect_const] at h
  exact h

/-- Evaluating a payoff on uniform public and private faces is
equivalent to evaluating its projection on uniform packets. -/
theorem mean_project [NeZero k] (tip : I → E) (f : (E ⊕ I → Fin k) → ℝ) :
    mean f = mean (fun x => f (project tip x)) :=
  mean_translation (project tip) liftRoll (project_add_lift tip) f

end
end DiceSort

namespace DicePrivate
open MeasureTheory Finset DiceSample DiceLower OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

private abbrev E (n : ℕ) := Die n ⊕ Fin n
variable {n : ℕ}

private def choice (f : Profile n) (i : Fin n) (x : E n → I) : ℝ :=
  low (f i (fun d => x (.inl d.val))) (x (.inr i))

lemma choice_bit (f : Profile n) (i : Fin n) (x : E n → I) :
    choice f i x = 0 ∨ choice f i x = 1 := by
  unfold choice low
  split <;> simp

lemma choice_meas (f : Profile n) (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    Measurable (choice f i) := by
  unfold choice low
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_lt (measurable_pi_apply _)
  apply (hf i).comp
  apply measurable_pi_lambda
  intro d
  exact measurable_pi_apply _

lemma product_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : Fin n → X → ℝ} (hm : ∀ i, Measurable (g i))
    (hb : ∀ i x, g i x = 0 ∨ g i x = 1) :
    Measurable (fun x => ∏ i, g i x) ∧
    (∀ x, (∏ i, g i x) ∈ Set.Icc (0:ℝ) 1) ∧
    Integrable (fun x => ∏ i, g i x) μ := by
  have hm' : Measurable (fun x => ∏ i, g i x) := measurable_fun_prod univ fun i _ => hm i
  have h₀ (i) (x) : 0 ≤ g i x := by rcases hb i x with h|h <;> simp [h]
  have h₁ (i) (x) : g i x ≤ 1 := by rcases hb i x with h|h <;> simp [h]
  have h (x) : (∏ i, g i x) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨prod_nonneg (fun i _ => h₀ i x), prod_le_one (fun i _ => h₀ i x) (fun i _ => h₁ i x)⟩
  refine ⟨hm',h,Integrable.of_bound hm'.aestronglyMeasurable 1 ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (h x).1]
  exact (h x).2

lemma integrate (f : Profile n) (g : I → I → ℝ)
    (hb : ∀ a t, g a t = 0 ∨ g a t = 1)
    (hm : ∀ i, Measurable (fun x : E n → I =>
        g (f i (fun d => x (.inl d.val))) (x (.inr i)))) :
    (∫ x : E n → I, ∏ i, g (f i (fun d => x (.inl d.val))) (x (.inr i)) ∂rolls (E n)) =
    ∫ u : Die n → I, ∏ i, (∫ t : I, g (f i (fun d => u d.val)) t) ∂diceLaw n := by
  let mp := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : E n => (volume : Measure I))
  let C (y : (Die n → I) × (Fin n → I)) (i : Fin n) :=
    g (f i (fun d => y.1 d.val)) (y.2 i)
  have hc (i : Fin n) : Measurable (fun y => C y i) := (hm i).comp mp.measurable
  have h := (product_bound ((rolls (Die n)).prod (rolls (Fin n))) hc (fun i y => hb _ _)).2.2
  rw [← mp.integral_comp']
  change (∫ y, ∏ i, C y i ∂(rolls (Die n)).prod (rolls (Fin n))) = _
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards with u
  exact integral_fintype_prod_eq_prod (fun i t => g (f i (fun d => u d.val)) t)

lemma choice_law (f : Profile n) (hf : ∀ i, Measurable (f i)) :
    (∫ x : E n → I, ∏ i, choice f i x ∂rolls (E n)) = probAllHeads f ∧
    (∫ x : E n → I, ∏ i, (1-choice f i x) ∂rolls (E n)) = probAllTails f := by
  constructor
  · have he := integrate f low (fun a t => by unfold low; split <;> simp) (choice_meas f hf)
    simp only [low_mean] at he
    exact he
  · have hm (i : Fin n) : Measurable (fun x : E n → I =>
        high (f i (fun d => x (.inl d.val))) (x (.inr i))) := by
      unfold high
      apply Measurable.ite _ measurable_const measurable_const
      apply measurableSet_lt (measurable_pi_apply _)
      apply (hf i).comp
      apply measurable_pi_lambda
      intro d
      exact measurable_pi_apply _
    have he := integrate f high (fun a t => by unfold high; split <;> simp) hm
    have hh (a t : I) : 1-low a t = high a t := by unfold high low; split <;> simp
    simp only [high_mean] at he
    simp only [choice,hh]
    exact he

private def incidence (n : ℕ) (i : Fin n) (d : Die n) : Prop := i ∈ d.val

lemma tips (hn : 2 ≤ n) : ∃ tip : Fin n → Die n, ∀ i, i ∈ (tip i).val := by
  have hi (i : Fin n) : ∃ d : Die n, i ∈ d.val := by
    let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨⟨{j,i},by simp [hj]⟩, by simp⟩
  exact Classical.axiomOfChoice hi

lemma private_bound {A B : Type} [Fintype A] [Fintype B] {k : ℕ} [NeZero k]
    (V : A → B → Prop) (tip : A → B) (htip : ∀ i, V i (tip i))
    {c : ℝ} (h : DiceSort.BooleanBinaryBound V c)
    (F : A → (B ⊕ A → Fin k) → ℝ) (hb : DiceSort.Pure F)
    (hl : ∀ i x y, (∀ d, V i d → x (.inl d) = y (.inl d)) →
      x (.inr i) = y (.inr i) → F i x = F i y) :
    min (DiceSort.mean fun x => ∏ i, F i x) (DiceSort.mean fun x => ∏ i, (1-F i x)) ≤ c := by
  let G (i : A) (x : B → DiceSort.Packet A k) := F i (DiceSort.project tip x)
  have hg : DiceSort.Observable V G := by
    intro i x y hxy
    apply hl
    · intro d hd
      simp only [DiceSort.project, Sum.elim_inl, hxy d hd]
    · simp only [DiceSort.project, Sum.elim_inr, hxy (tip i) (htip i)]
  rw [DiceSort.mean_project tip (fun x => ∏ i, F i x),
      DiceSort.mean_project tip (fun x => ∏ i, (1-F i x))]
  exact DiceSort.uniform_of_boolean_binary h G hg (fun i x => hb i _)

lemma finite_boolean {k : ℕ} [NeZero k] {c : ℝ} (hn : 2 ≤ n)
    (h : DiceSort.BooleanBinaryBound (incidence n) c)
    (f : Profile n) (t : E n → Fin k → I) :
    min (grid (fun x => ∏ i, choice f i x) t)
        (grid (fun x => ∏ i, (1-choice f i x)) t) ≤ c := by
  obtain ⟨tip,htip⟩ := tips hn
  let F (i : Fin n) (x : E n → Fin k) := choice f i (row x t)
  have hb : DiceSort.Pure F := fun i x => choice_bit _ _ _
  refine private_bound (incidence n) tip htip h F hb ?_
  intro i x y hxy hi
  have hx : (fun d : SeenDie n i => t (.inl d.val) (x (.inl d.val))) =
      (fun d : SeenDie n i => t (.inl d.val) (y (.inl d.val))) := by
    funext d
    rw [hxy d.val d.property]
  simp only [F, choice, row, hi, hx]

theorem upper {c : ℝ} (hn : 2 ≤ n) (h : DiceSort.BooleanBinaryBound (incidence n) c) :
    value n ≤ c := by
  apply csSup_le
  · let f : Profile n := fun _ _ => 0
    exact ⟨_, f, fun _ => measurable_const, rfl⟩
  · rintro w ⟨f,hf,rfl⟩
    have hh := product_bound (rolls (E n)) (choice_meas f hf) (choice_bit f)
    have ht := product_bound (rolls (E n)) (g := fun i x => 1-choice f i x)
      (fun i => measurable_const.sub (choice_meas f hf i)) (fun i x => by
        rcases choice_bit f i x with hp|hp <;> simp [hp])
    rw [← (choice_law f hf).1,← (choice_law f hf).2]
    exact bound _ _ hh.1 ht.1 hh.2.1 ht.2.1 c (fun k _ => finite_boolean hn h f)

private def Sharp : Prop :=
  ∀ (m n : ℕ), n = 2*m+3 → 1 ≤ m →
    ∀ c, IsGreatest (groupPairsValues m) c → DiceSort.BooleanBinaryBound (incidence n) c

theorem sufficient (h : Sharp) :
    ∀ n : ℕ, Odd n → 5 ≤ n → IsGreatest (groupPairsValues ((n - 3) / 2)) (value n) := by
  intro n hodd hlarge
  rw [Nat.odd_iff] at hodd
  let m := (n-3)/2
  have hn : n = 2*m+3 := by unfold m; omega
  have hm : 1 ≤ m := by unfold m; omega
  refine maximum_of_upper hn ?_
  intro c hc
  exact upper (by omega) (h m n hn hm c hc)

end
end DicePrivate

/-! The sharp three-player frontier for monotone deterministic binary dice. -/
namespace DiceTriangle
open Finset
open scoped Classical
noncomputable section

private abbrev Bit := Fin 2
private abbrev Event := Bit → Bit → Bit → Prop

private def Dominates (P Q : ℝ) : Prop :=
  ∃ a ∈ Set.Icc (0:ℝ) 1, P ≤ (1-a)^3 ∧ Q ≤ 3*a^2-2*a^3

lemma cubic_amgm (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27*(u*v*w) ≤ (u+v+w)^3 := by
  have hs : 0 ≤ (u+v+w) * ((u-v)^2+(v-w)^2+(w-u)^2) := by positivity
  have ht : 0 ≤ u*(v-w)^2 + v*(w-u)^2 + w*(u-v)^2 := by positivity
  linarith only [hs,ht]

/-- The two-coordinate case follows by setting z to one. -/
lemma cubic_cap {x y z P Q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hp : P ≤ x*y*z) (hq : Q ≤ 1 - (x*y + y*z + z*x) + 2*(x*y*z)) :
    Dominates P Q := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hz,hz'⟩ := hz
  have h₀ : 0 ≤ x*y*z := by positivity
  have h₁ : x*y*z ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ hx' hy hy') hz hz'
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => t^3) zero_le_one (by fun_prop)
    (show x*y*z ∈ Set.Icc ((0:ℝ)^3) (1^3) by simpa using And.intro h₀ h₁)
  change s^3 = x*y*z at he
  have hsum : 3*s^2 ≤ x*y + y*z + z*x := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    calc
      (3*s^2)^3 = 27 * (s^3)^2 := by ring
      _ = 27 * ((x*y)*(y*z)*(z*x)) := by rw [he]; ring
      _ ≤ _ := cubic_amgm _ _ _ (by positivity) (by positivity) (by positivity)
  exact ⟨1-s,⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩,by linarith,by linarith⟩

lemma pair_cap {x y P Q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hp : P ≤ x*y) (hq : Q ≤ (1-x)*(1-y)) :
    Dominates P Q :=
  cubic_cap hx hy (show (1:ℝ) ∈ Set.Icc 0 1 by simp) (by linarith) (by linarith)

private def coin (p : ℝ) (b : Bit) := if b = 0 then 1-p else p

private def sum3 (p q r : ℝ) (f : Bit → Bit → Bit → ℝ) :=
  ∑ x, ∑ y, ∑ z, coin p x * coin q y * coin r z * f x y z

private def chance (p q r : ℝ) (A : Event) :=
  sum3 p q r (fun x y z => if A x y z then 1 else 0)

private def Valid (p : ℝ) := p ∈ Set.Icc (0:ℝ) 1

variable {p q r : ℝ} {A B : Event}

lemma Valid.flip (h : Valid p) : Valid (1-p) :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma Valid.coin_nonneg (h : Valid p) (x : Bit) : 0 ≤ coin p x := by
  unfold coin
  split
  · exact h.flip.1
  · exact h.1

lemma chance_mono (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h : ∀ x y z, A x y z → B x y z) :
    chance p q r A ≤ chance p q r B := by
  unfold chance sum3
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (hp.coin_nonneg x) (hq.coin_nonneg y)) (hr.coin_nonneg z))
  by_cases ha : A x y z
  · simp [ha,h x y z ha]
  · simp [ha]
    split <;> norm_num

lemma chance_le_one (hp : Valid p) (hq : Valid q) (hr : Valid r) :
    chance p q r A ≤ 1 := by
  refine (chance_mono hp hq hr (B := fun _ _ _ => True) (A := A)
    (fun _ _ _ _ => trivial)).trans_eq ?_
  simp [chance,sum3,coin,Fin.sum_univ_two]
  ring

lemma empty_bound (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (hA : ∀ x y z, ¬ A x y z) :
    Dominates (chance p q r A) (chance p q r B) := by
  refine ⟨1,by simp,by simp [chance,sum3,hA],?_⟩
  norm_num
  exact chance_le_one hp hq hr

private def Separated (A B : Event) : Prop :=
  ∀ x y z u v w, A x y z → B u v w →
    ¬ (x = u ∧ y = v) ∧ ¬ (y = v ∧ z = w) ∧ ¬ (z = w ∧ x = u)

lemma Separated.symm (h : Separated A B) : Separated B A := by
  intro u v w x y z hb ha
  simpa only [eq_comm] using h x y z u v w ha hb

private def OnlyHigh (A : Event) := ∀ x y z, A x y z → x=1 ∧ y=1 ∧ z=1
private def OnlyLow (B : Event) := ∀ x y z, B x y z → x=0 ∧ y=0 ∧ z=0

private def Sparse (x y z : Bit) : Prop := (x=0 ∧ y=0) ∨ (y=0 ∧ z=0) ∨ (z=0 ∧ x=0)
private def Dense (x y z : Bit) : Prop := (x=1 ∧ y=1) ∨ (y=1 ∧ z=1) ∨ (z=1 ∧ x=1)

lemma dense_of_bottom (h : Separated A B) (hb : B 0 0 0) :
    ∀ x y z, A x y z → Dense x y z := by
  intro x y z ha
  have h' := h x y z 0 0 0 ha hb
  have hc : ∀ x y z : Bit, (¬ (x = 0 ∧ y = 0) ∧ ¬ (y = 0 ∧ z = 0) ∧
      ¬ (z = 0 ∧ x = 0)) → Dense x y z := by unfold Dense; decide
  exact hc x y z h'

lemma sparse_of_top (h : Separated A B) (ha : A 1 1 1) :
    ∀ x y z, B x y z → Sparse x y z := by
  intro x y z hb
  have h' := h 1 1 1 x y z ha hb
  have hc : ∀ x y z : Bit, (¬ (1 = x ∧ 1 = y) ∧ ¬ (1 = y ∧ 1 = z) ∧
      ¬ (1 = z ∧ 1 = x)) → Sparse x y z := by unfold Sparse; decide
  exact hc x y z h'

lemma high_bound (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h : Separated A B) (ha : A 1 1 1) (hs : OnlyHigh A) :
    Dominates (chance p q r A) (chance p q r B) := by
  refine cubic_cap hp hq hr ?_ ?_
  · refine (chance_mono hp hq hr (A := A)
      (B := fun x y z => x=1 ∧ y=1 ∧ z=1) hs).trans_eq ?_
    simp [chance,sum3,coin,Fin.sum_univ_two]
  · refine (chance_mono hp hq hr (sparse_of_top h ha)).trans_eq ?_
    simp [chance,sum3,coin,Fin.sum_univ_two,Sparse]
    ring

lemma low_bound (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h : Separated A B) (hb : B 0 0 0) (hs : OnlyLow B) :
    Dominates (chance p q r B) (chance p q r A) := by
  refine cubic_cap hp.flip hq.flip hr.flip ?_ ?_
  · refine (chance_mono hp hq hr (A := B)
      (B := fun x y z => x=0 ∧ y=0 ∧ z=0) hs).trans_eq ?_
    simp [chance,sum3,coin,Fin.sum_univ_two]
  · refine (chance_mono hp hq hr (dense_of_bottom h hb)).trans_eq ?_
    simp [chance,sum3,coin,Fin.sum_univ_two,Dense]
    ring

/-- If 110 is a head configuration and Tails is not confined to 000,
then 001 must be a tail configuration. This forces the two common bits. -/
lemma two_bound (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h : Separated A B) (ha : A 1 1 1) (hb : B 0 0 0)
    (h110 : A 1 1 0) (hns : ¬ OnlyLow B) :
    Dominates (chance p q r A) (chance p q r B) := by
  have hB (x y z) (hxyz : B x y z) : x=0 ∧ y=0 := by
    have h' := h 1 1 0 x y z h110 hxyz
    have hs := sparse_of_top h ha x y z hxyz
    have hc : ∀ x y z : Bit, (¬ (1 = x ∧ 1 = y) ∧ ¬ (1 = y ∧ 0 = z) ∧
        ¬ (0 = z ∧ 1 = x)) → Sparse x y z → x = 0 ∧ y = 0 := by unfold Sparse; decide
    exact hc x y z h' hs
  have h001 : B 0 0 1 := by
    by_contra hn
    apply hns
    intro x y z hxyz
    obtain ⟨rfl,rfl⟩ := hB x y z hxyz
    have hz : z ≠ 1 := fun he => hn (he ▸ hxyz)
    exact ⟨rfl,rfl,(by decide : ∀ z : Bit, z ≠ 1 → z = 0) z hz⟩
  have hA (x y z) (hxyz : A x y z) : x=1 ∧ y=1 := by
    have h' := h x y z 0 0 1 hxyz h001
    have hd := dense_of_bottom h hb x y z hxyz
    have hc : ∀ x y z : Bit, (¬ (x = 0 ∧ y = 0) ∧ ¬ (y = 0 ∧ z = 1) ∧
        ¬ (z = 1 ∧ x = 0)) → Dense x y z → x = 1 ∧ y = 1 := by unfold Dense; decide
    exact hc x y z h' hd
  refine pair_cap hp hq ?_ ?_
  · refine (chance_mono hp hq hr (B := fun x y _ => x=1 ∧ y=1) hA).trans_eq ?_
    simp [chance,sum3,coin,Fin.sum_univ_two]
    ring
  · refine (chance_mono hp hq hr (B := fun x y _ => x=0 ∧ y=0) hB).trans_eq ?_
    simp [chance,sum3,coin,Fin.sum_univ_two]
    ring

private def rot (A : Event) : Event := fun x y z => A z x y

lemma rotate (A : Event) : chance q r p (rot A) = chance p q r A := by
  have h (f : Bit → Bit → Bit → ℝ) :
      sum3 q r p (fun x y z => f z x y) = sum3 p q r f := by
    simp only [sum3,Fin.sum_univ_two]
    ring
  exact h (fun x y z => if A x y z then 1 else 0)

lemma Separated.rotated (h : Separated A B) : Separated (rot A) (rot B) := by
  intro x y z u v w ha hb
  have h' := h z x y w u v ha hb
  exact ⟨h'.2.1,h'.2.2,h'.1⟩

lemma rotate_low (h : ¬ OnlyLow B) : ¬ OnlyLow (rot B) := by
  intro hh
  apply h
  intro x y z hxyz
  have h' := hh y z x hxyz
  exact ⟨h'.2.2,h'.1,h'.2.1⟩

lemma bit_one : ∀ z : Bit, z ≠ 0 → z = 1 := by decide

lemma weight_two (h : Separated A B) (hb : B 0 0 0) (hs : ¬ OnlyHigh A) :
    A 1 1 0 ∨ A 0 1 1 ∨ A 1 0 1 := by
  by_contra! h'
  apply hs
  intro x y z hxyz
  have hd := dense_of_bottom h hb x y z hxyz
  unfold Dense at hd
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hz : z ≠ 0 := fun he => h'.1 (he ▸ hxyz)
    exact ⟨rfl,rfl,bit_one z hz⟩
  · have hx : x ≠ 0 := fun he => h'.2.1 (he ▸ hxyz)
    exact ⟨bit_one x hx,rfl,rfl⟩
  · have hy : y ≠ 0 := fun he => h'.2.2 (he ▸ hxyz)
    exact ⟨rfl,bit_one y hy,rfl⟩

theorem frontier (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h : Separated A B)
    (htop : ∀ x y z, A x y z → A 1 1 1) (hbot : ∀ x y z, B x y z → B 0 0 0) :
    Dominates (chance p q r A) (chance p q r B) ∨
    Dominates (chance p q r B) (chance p q r A) := by
  by_cases ha : A 1 1 1
  · by_cases hb : B 0 0 0
    · by_cases hs : OnlyHigh A
      · exact Or.inl (high_bound hp hq hr h ha hs)
      by_cases ht : OnlyLow B
      · exact Or.inr (low_bound hp hq hr h hb ht)
      left
      rcases weight_two h hb hs with h₂|h₂|h₂
      · exact two_bound hp hq hr h ha hb h₂ ht
      · rw [← rotate A,← rotate B]
        exact two_bound hq hr hp h.rotated ha hb h₂ (rotate_low ht)
      · rw [← rotate A,← rotate B,← rotate (rot A),← rotate (rot B)]
        exact two_bound hr hp hq h.rotated.rotated ha hb h₂ (rotate_low (rotate_low ht))
    · exact Or.inr (empty_bound hp hq hr fun x y z h' => hb (hbot x y z h'))
  · exact Or.inl (empty_bound hp hq hr fun x y z h' => ha (htop x y z h'))

end
end DiceTriangle

namespace DiceStep
noncomputable section
private def top (m : ℕ) (a p : ℝ) := (1-a)^3 * p^m
private def bottom (m : ℕ) (a p : ℝ) := (3*a^2-2*a^3) * (1-p)^m
private def Cover (m : ℕ) (P Q : ℝ) : Prop :=
  ∃ a ∈ Set.Icc (0:ℝ) 1, ∃ p ∈ Set.Icc (0:ℝ) 1,
    (P ≤ top m a p ∧ Q ≤ bottom m a p) ∨ (Q ≤ top m a p ∧ P ≤ bottom m a p)

lemma power_tangent (m : ℕ) {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    p^m * ((m+1:ℝ)*x - m*p) ≤ x^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have he := mul_le_mul_of_nonneg_right ih hx
    have hh : 0 ≤ p^m * ((m:ℝ)+1) * (x-p)^2 := by positivity
    rw [pow_succ] at he
    simp only [pow_succ]
    linarith only [he,hh]

lemma pair_mean (m : ℕ) {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, p^m*r ≤ x^(m+1) ∧ (1-p)^m*(1-r) ≤ (1-x)^(m+1) := by
  let x := ((m:ℝ)*p + r)/(m+1)
  have hx : ((m:ℝ)+1)*x = (m:ℝ)*p+r := mul_div_cancel₀ _ (by positivity)
  have h₀ : 0 ≤ x := div_nonneg (add_nonneg (mul_nonneg (by positivity) hp.1) hr.1) (by positivity)
  have h₁ : x ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < m+1)).mpr
    exact add_le_add (mul_le_of_le_one_right (by positivity) hp.2) hr.2
  refine ⟨x,⟨h₀,h₁⟩,?_,?_⟩
  · have ht := power_tangent m hp.1 h₀
    rwa [show ((m:ℝ)+1)*x-m*p = r by linarith] at ht
  · have ht := power_tangent m (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h₁)
    rwa [show ((m:ℝ)+1)*(1-x)-m*(1-p) = 1-r by linarith] at ht
private def threshold : ℝ := 8*((278:ℝ)/1000)^2

lemma residual {n : ℕ} {P Q U V r : ℝ}
    (h : threshold ≤ 2^(n+2)*P*Q) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hp : P ≤ U*r) (hq : Q ≤ V*(1-r)) :
    0 ≤ U ∧ 0 ≤ V ∧ threshold ≤ 2^n*U*V := by
  have ht : 0 < threshold := by unfold threshold; norm_num
  have hP' : 0 < P := hP.lt_of_ne (by rintro h'; rw [← h'] at h; simp at h; linarith)
  have hQ' : 0 < Q := hQ.lt_of_ne (by rintro h'; rw [← h'] at h; simp at h; linarith)
  have hU : 0 ≤ U := by
    by_contra! hneg
    exact (hP'.trans_le hp).not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le hr.1)
  have hV : 0 ≤ V := by
    by_contra! hneg
    exact (hQ'.trans_le hq).not_ge
      (mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hr.2))
  refine ⟨hU,hV,h.trans ?_⟩
  calc
    _ ≤ 2^(n+2) * (U*r) * (V*(1-r)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq hQ
        (mul_nonneg (by positivity) (hP.trans hp))
    _ = 2^n*U*V*(4*r*(1-r)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg (2*r-1)])

end
end DiceStep

namespace DiceConnect
open OMA.S_matching_pennies_pairwise_shared_dice DiceSort DiceStep DicePrivate
open scoped Classical
noncomputable section
private abbrev Bit := Fin 2

private def legal (n : ℕ) (P Q : ℝ) : Prop :=
  ∃ (p : Die n → ℝ) (g : Fin n → (Die n → Bit) → ℝ),
    (∀ e, p e ∈ Set.Icc (0:ℝ) 1) ∧ Local (incidence n) g ∧ Pure g ∧
      (∀ i, Monotone (g i)) ∧ P = binaryHeads p g ∧ Q = binaryTails p g

private def d₀ : Die 3 := ⟨{0,2},by decide⟩
private def d₁ : Die 3 := ⟨{0,1},by decide⟩
private def d₂ : Die 3 := ⟨{1,2},by decide⟩

lemma all_dice (d : Die 3) : d = d₀ ∨ d = d₁ ∨ d = d₂ := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp d.property
  simp only [d₀,d₁,d₂, Subtype.ext_iff,he]
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

private def throw3 (x y z : Bit) (d : Die 3) := if d = d₀ then x else if d = d₁ then y else z
@[simp] lemma throw₀ (x y z : Bit) : throw3 x y z d₀ = x := if_pos rfl
@[simp] lemma throw₁ (x y z : Bit) : throw3 x y z d₁ = y := by
  rw [throw3,if_neg (by decide),if_pos rfl]
@[simp] lemma throw₂ (x y z : Bit) : throw3 x y z d₂ = z := by
  rw [throw3,if_neg (by decide),if_neg (by decide)]

private def triple : (Bit × Bit × Bit) ≃ (Die 3 → Bit) where
  toFun u := throw3 u.1 u.2.1 u.2.2
  invFun u := (u d₀, u d₁, u d₂)
  left_inv u := by simp
  right_inv u := by funext d; rcases all_dice d with rfl|rfl|rfl <;> simp

private def names : Fin 3 ≃ Die 3 where
  toFun := ![d₀,d₁,d₂]
  invFun d := if d = d₀ then 0 else if d = d₁ then 1 else 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro d; rcases all_dice d with rfl|rfl|rfl <;> decide

lemma triple_eval (p : Die 3 → ℝ) (f : (Die 3 → Bit) → ℝ) :
    DiceChord.weighted (fun e => DiceChord.coin (p e)) f =
    DiceTriangle.sum3 (p d₀) (p d₁) (p d₂) (fun x y z => f (throw3 x y z)) := by
  have hh (u : Die 3 → Bit) : (∏ e, DiceChord.coin (p e) (u e)) =
      DiceTriangle.coin (p d₀) (u d₀) * DiceTriangle.coin (p d₁) (u d₁) *
      DiceTriangle.coin (p d₂) (u d₂) := by
    rw [← Equiv.prod_comp names,Fin.prod_univ_three]
    rfl
  letI : DecidableEq (Die 3) := fun a b => Classical.propDecidable (a = b)
  unfold DiceChord.weighted
  refine (Equiv.sum_comp triple (fun u => (∏ e, DiceChord.coin (p e) (u e)) * f u)).symm.trans ?_
  simp only [Fintype.sum_prod_type,hh,triple,Equiv.coe_fn_mk,throw₀,throw₁,throw₂,
    DiceTriangle.sum3]

lemma events (g : Fin 3 → (Die 3 → Bit) → ℝ) (hl : Local (incidence 3) g) :
    DiceTriangle.Separated (fun x y z => ∀ i, g i (throw3 x y z) = 1)
      (fun x y z => ∀ i, g i (throw3 x y z) = 0) := by
  intro x y z u v w ha hb
  have ne (i : Fin 3) : ¬ (∀ d, incidence 3 i d → throw3 x y z d = throw3 u v w d) := by
    intro he
    have eq := hl i _ _ he
    rw [ha i,hb i] at eq
    norm_num at eq
  refine ⟨?_,?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    apply ne 0
    intro d hd
    rcases all_dice d with rfl|rfl|rfl <;> simp only [throw₀,throw₁,throw₂]
    exact absurd hd (by unfold incidence; decide)
  · rintro ⟨rfl,rfl⟩
    apply ne 1
    intro d hd
    rcases all_dice d with rfl|rfl|rfl <;> simp only [throw₀,throw₁,throw₂]
    exact absurd hd (by unfold incidence; decide)
  · rintro ⟨rfl,rfl⟩
    apply ne 2
    intro d hd
    rcases all_dice d with rfl|rfl|rfl <;> simp only [throw₀,throw₁,throw₂]
    exact absurd hd (by unfold incidence; decide)

lemma three {P Q : ℝ} (h : legal 3 P Q) : Cover 0 P Q := by
  obtain ⟨p,g,hp,hl,hg,hm,rfl,rfl⟩ := h
  let A := fun x y z => ∀ i, g i (throw3 x y z) = 1
  let B := fun x y z => ∀ i, g i (throw3 x y z) = 0
  have ha (x y z) (hA : A x y z) : A 1 1 1 := by
    intro i
    apply le_antisymm
    · rcases hg i (throw3 1 1 1) with he|he <;> simp [he]
    · rw [← hA i]
      apply hm i
      intro d
      rcases all_dice d with rfl|rfl|rfl <;> simp only [throw₀,throw₁,throw₂] <;>
        exact (by decide : ∀ a : Bit, a ≤ 1) _
  have hb (x y z) (hB : B x y z) : B 0 0 0 := by
    intro i
    apply le_antisymm
    · rw [← hB i]
      apply hm i
      intro d
      rcases all_dice d with rfl|rfl|rfl <;> simp only [throw₀,throw₁,throw₂] <;>
        exact (by decide : ∀ a : Bit, 0 ≤ a) _
    · rcases hg i (throw3 0 0 0) with he|he <;> simp [he]
  have hA : binaryHeads p g = DiceTriangle.chance (p d₀) (p d₁) (p d₂) A := by
    rw [binaryHeads,triple_eval,DiceTriangle.chance]
    apply congrArg (DiceTriangle.sum3 _ _ _)
    funext x y z
    split_ifs with hh
    · exact Finset.prod_eq_one (fun i _ => hh i)
    · unfold A at hh
      push Not at hh
      obtain ⟨i,hi⟩ := hh
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hg _ _).resolve_right hi)
  have hB : binaryTails p g = DiceTriangle.chance (p d₀) (p d₁) (p d₂) B := by
    rw [binaryTails,triple_eval,DiceTriangle.chance]
    apply congrArg (DiceTriangle.sum3 _ _ _)
    funext x y z
    split_ifs with hh
    · exact Finset.prod_eq_one (fun i _ => by simp [hh i])
    · unfold B at hh
      push Not at hh
      obtain ⟨i,hi⟩ := hh
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr ((hg _ _).resolve_left hi).symm)
  rw [hA,hB]
  rcases DiceTriangle.frontier (hp d₀) (hp d₁) (hp d₂) (events g hl) ha hb with
    ⟨a,hu,h₀,h₁⟩|⟨a,hu,h₀,h₁⟩
  · exact ⟨a,hu,0,by simp,Or.inl (by simpa [top,bottom,A,B] using And.intro h₀ h₁)⟩
  · exact ⟨a,hu,0,by simp,Or.inr (by simpa [top,bottom,A,B] using And.intro h₀ h₁)⟩

lemma competitive {m : ℕ} {c P Q : ℝ} (hc : IsGreatest (groupPairsValues m) c)
    (h : c < min P Q) : 0 ≤ P ∧ 0 ≤ Q ∧ threshold ≤ 2^(2*m+3)*P*Q := by
  have href : (278:ℝ)/1000 ≤ 2^m * min ((1-(3473:ℝ)/10000)^3 * (1/2)^m)
      ((3*((3473:ℝ)/10000)^2 - 2*(3473/10000)^3) * (1-1/2)^m) := by
    rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^m)]
    apply le_min <;> rw [mul_left_comm,← mul_pow] <;> norm_num
  have hw := (hc.2 (show min ((1-(3473:ℝ)/10000)^3 * (1/2)^m)
      ((3*((3473:ℝ)/10000)^2 - 2*(3473/10000)^3) * (1-1/2)^m) ∈ groupPairsValues m from
        ⟨3473/10000,by norm_num,1/2,by norm_num,rfl⟩)).trans h.le
  have ha := href.trans (mul_le_mul_of_nonneg_left (hw.trans (min_le_left _ _)) (by positivity))
  have hb := href.trans (mul_le_mul_of_nonneg_left (hw.trans (min_le_right _ _)) (by positivity))
  have ha' := (by norm_num : (0:ℝ) ≤ 278/1000).trans ha
  have hb' := (by norm_num : (0:ℝ) ≤ 278/1000).trans hb
  refine ⟨nonneg_of_mul_nonneg_right ha' (by positivity),
    nonneg_of_mul_nonneg_right hb' (by positivity),?_⟩
  calc
    _ ≤ 8*((2^m*P)*(2^m*Q)) := by
      rw [threshold,pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by norm_num) ha') (by norm_num)
    _ = _ := by rw [pow_add,Nat.mul_comm 2 m,pow_mul]; ring

end
end DiceConnect

namespace DiceOpt
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

private def box (p : E → ℝ) := p ∈ Set.Icc (0 : E → ℝ) 1

private def Active (p : E → ℝ) (e : E) := p e ∈ Set.Ioo (0:ℝ) 1

private def support (p : E → ℝ) : Finset E := univ.filter (Active p)

private def Opt (F G : (E → ℝ) → ℝ) (p : E → ℝ) : Prop :=
  box p ∧ ∀ q, box q → F p ≤ F q → G p ≤ G q →
    F p = F q ∧ G p = G q ∧ (support p).card ≤ (support q).card

theorem choose_opt (F G : (E → ℝ) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (p : E → ℝ) (hp : box p) : ∃ q, Opt F G q ∧ F p ≤ F q ∧ G p ≤ G q := by
  let C := {q : E → ℝ | box q ∧ F p ≤ F q ∧ G p ≤ G q}
  have hC : IsCompact C := by
    exact isCompact_Icc.inter_right ((isClosed_le continuous_const hF).inter
      (isClosed_le continuous_const hG))
  obtain ⟨a,ha,hmax⟩ := hC.exists_isMaxOn (show C.Nonempty from ⟨p,hp,le_rfl,le_rfl⟩)
    (hF.add hG).continuousOn
  let R := fun k => ∃ q ∈ C, F q + G q = F a + G a ∧ (support q).card = k
  have hr : ∃ k, R k := ⟨_,a,ha,rfl,rfl⟩
  obtain ⟨q,hq,heq,hk⟩ := Nat.find_spec hr
  refine ⟨q,⟨hq.1,?_⟩,hq.2⟩
  intro r hb hf hg
  have hrc : r ∈ C := ⟨hb,hq.2.1.trans hf,hq.2.2.trans hg⟩
  have hm : F r + G r ≤ F a + G a := hmax hrc
  have he : F r + G r = F a + G a := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  rw [hk]
  exact Nat.find_min' hr ⟨r,hrc,he,rfl⟩

private def move (p : E → ℝ) (e : E) (s : ℝ) : E → ℝ :=
  fun i => if i = e then p i + s else p i

omit [Fintype E] in
@[simp] lemma move_at (p : E → ℝ) (e : E) (s : ℝ) : move p e s e = p e + s := by
  simp [move]
omit [Fintype E] in
lemma move_of_ne (p : E → ℝ) {e i : E} (s : ℝ) (h : i ≠ e) :
    move p e s i = p i := if_neg h
omit [Fintype E] in
@[simp] lemma move_zero (p : E → ℝ) (e : E) : move p e 0 = p := by
  funext i
  simp [move]

omit [Fintype E] in
lemma move_box {p : E → ℝ} (hb : box p) (e : E) {s : ℝ}
    (hs : p e+s ∈ Set.Icc (0:ℝ) 1) : box (move p e s) := by
  constructor
  · intro i
    change 0 ≤ move p e s i
    by_cases h : i = e
    · subst i; rw [move_at]; exact hs.1
    · rw [move_of_ne _ _ h]; exact hb.1 i
  · intro i
    change move p e s i ≤ 1
    by_cases h : i = e
    · subst i; rw [move_at]; exact hs.2
    · rw [move_of_ne _ _ h]; exact hb.2 i

lemma Opt.no_boundary {p q : E → ℝ} {F G : (E → ℝ) → ℝ} (h : Opt F G p)
    (hb : box q) (hs : support q ⊆ support p) {e : E} (he : Active p e)
    (hq : ¬ Active q e) (hf : F p ≤ F q) (hg : G p ≤ G q) : False := by
  have hss : support q ⊂ support p := by
    refine ⟨hs,fun h' => hq (mem_filter.mp (h' ?_)).2⟩
    exact mem_filter.mpr ⟨mem_univ _,he⟩
  exact (card_lt_card hss).not_ge (h.2 q hb hf hg).2.2

private def slope (F : (E → ℝ) → ℝ) (p : E → ℝ) (e : E) : ℝ := F (move p e 1) - F p
private def Separate (F : (E → ℝ) → ℝ) : Prop :=
  ∀ p e s, F (move p e s) = F p + s*slope F p e

omit [Fintype E] in
lemma Separate.of_affine {F : (E → ℝ) → ℝ}
    (h : ∀ p e, ∃ a, ∀ s, F (move p e s) = F p + s*a) : Separate F := by
  intro p e s
  obtain ⟨a,ha⟩ := h p e
  rw [slope,ha,ha]
  ring

lemma support_move {p : E → ℝ} {e : E} (he : Active p e) (s : ℝ) :
    support (move p e s) ⊆ support p := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases h : i = e
  · exact h.symm ▸ he
  · have h' := (mem_filter.mp hi).2
    unfold Active at *
    rwa [move_of_ne _ _ h] at h'

lemma Opt.strict {F G : (E → ℝ) → ℝ} {p : E → ℝ} (h : Opt F G p)
    (hf : Separate F) (hg : Separate G) {e : E} (he : Active p e)
    (hm : 0 ≤ slope F p e) : 0 < slope F p e ∧ slope G p e < 0 := by
  have hg' : slope G p e < 0 := by
    by_contra! hn
    apply h.no_boundary (move_box h.1 e (s := 1-p e) (by simp))
      (support_move he _) he (by simp [Active])
    · rw [hf]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he.2.le) hm)
    · rw [hg]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he.2.le) hn)
  refine ⟨?_,hg'⟩
  by_contra! hn
  apply h.no_boundary (move_box h.1 e (s := -p e) (by simp))
    (support_move he _) he (by simp [Active])
  · rw [hf]
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he.1.le) hn)
  · rw [hg]
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he.1.le) hg'.le)

open Filter Topology

private def mixed (F : (E → ℝ) → ℝ) (p : E → ℝ) (e f : E) :=
  slope F (move p f 1) e - slope F p e

omit [Fintype E] in
lemma move_comm (p : E → ℝ) (e f : E) (s t : ℝ) :
    move (move p e s) f t = move (move p f t) e s := by
  funext i
  simp only [move]
  split_ifs <;> ring

omit [Fintype E] in
lemma Separate.two {F : (E → ℝ) → ℝ} (h : Separate F) (p : E → ℝ) (e f : E) (s t : ℝ) :
    F (move (move p e s) f t) = F p +
      (s * slope F p e + t * slope F p f + s*t*mixed F p e f) := by
  have h' : slope F (move p e s) f = slope F p f + s * mixed F p e f := by
    rw [slope,move_comm p e f,h,h p e s,mixed]
    conv_rhs => lhs; rw [slope]
    ring
  rw [h,h,h']
  ring

omit [Fintype E] in
lemma move_two_box {p : E → ℝ} (hb : box p) {e f : E} (hne : e ≠ f) {s t : ℝ}
    (hs : p e+s ∈ Set.Icc (0:ℝ) 1) (ht : p f+t ∈ Set.Icc (0:ℝ) 1) :
    box (move (move p e s) f t) := by
  exact move_box (move_box hb e hs) f (by rw [move_of_ne _ _ hne.symm]; exact ht)

lemma stationary {a b c d k l x y : ℝ} (hb : 0 < b)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (ho : ∀ s t, x+s ∈ Set.Icc (0:ℝ) 1 → y+t ∈ Set.Icc (0:ℝ) 1 →
      s*a + t*b + s*t*k = 0 → s*c + t*d + s*t*l ≤ 0) :
    b*c = a*d := by
  let T := fun s : ℝ => -s*a/(b+s*k)
  have hz : T 0 = 0 := by simp [T]
  have ht : ContinuousAt T 0 := by
    unfold T
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hb.ne')
  have hu : ∀ᶠ s : ℝ in 𝓝 0, x+s ∈ Set.Ioo (0:ℝ) 1 :=
    (show ContinuousAt (fun s : ℝ => x+s) 0 by fun_prop).eventually
      (isOpen_Ioo.mem_nhds (by simpa))
  have hv : ∀ᶠ s : ℝ in 𝓝 0, y+T s ∈ Set.Ioo (0:ℝ) 1 :=
    (continuousAt_const.add ht).eventually (isOpen_Ioo.mem_nhds (by simpa [hz]))
  have hw : ∀ᶠ s : ℝ in 𝓝 0, 0 < b+s*k :=
    (show ContinuousAt (fun s : ℝ => b+s*k) 0 by fun_prop).eventually
      (isOpen_Ioi.mem_nhds (by simpa))
  have hm : IsLocalMax (fun s : ℝ => s*(b*c-a*d) + s*s*(k*c-a*l)) 0 := by
    filter_upwards [hu,hv,hw] with s hs ht' hw'
    have hi : T s * (b+s*k) = -s*a := div_mul_cancel₀ _ hw'.ne'
    have hj := ho s (T s) (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht')
      (by linarith only [hi])
    change s*(b*c-a*d) + s*s*(k*c-a*l) ≤ 0*(b*c-a*d) + 0*0*(k*c-a*l)
    linarith only [mul_nonpos_of_nonpos_of_nonneg hj hw'.le,
      congrArg (fun z : ℝ => z*(d+s*l)) hi]
  have hd : HasDerivAt (fun s : ℝ => s*(b*c-a*d) + s*s*(k*c-a*l))
      (b*c-a*d) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (b*c-a*d)).add
      (((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).mul_const (k*c-a*l)))
  exact sub_eq_zero.mp (hd.deriv.symm.trans hm.deriv_eq_zero)

lemma hit_boundary {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) (k : ℝ) :
    ∃ s t, s ≤ 0 ∧ 0 ≤ t ∧ x+s ∈ Set.Icc (0:ℝ) 1 ∧ y+t ∈ Set.Icc (0:ℝ) 1 ∧
    (x+s = 0 ∨ y+t = 1) ∧ s*a+t*b+s*t*k = 0 := by
  have hn := neg_nonpos.mpr hx.1.le
  have hp := sub_nonneg.mpr hy.2.le
  rcases le_total 0 (-x*a+(1-y)*b+(-x)*(1-y)*k) with h|h
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp
      (show ContinuousOn (fun t : ℝ => -x*a+t*b+(-x)*t*k) _ by fun_prop)
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by simpa using mul_nonpos_of_nonpos_of_nonneg hn ha.le,h⟩)
    exact ⟨-x,t,hn,ht.1,by simp,⟨add_nonneg hy.1.le ht.1,by linarith [ht.2]⟩,
      Or.inl (by ring),he⟩
  · obtain ⟨s,hs,he⟩ := intermediate_value_Icc hn
      (show ContinuousOn (fun s : ℝ => s*a+(1-y)*b+s*(1-y)*k) _ by fun_prop)
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h,by simpa using mul_nonneg hp hb.le⟩)
    exact ⟨s,1-y,hs.2,hp,⟨by linarith [hs.1],by linarith [hx.2,hs.2]⟩,
      by simp,Or.inr (by ring),he⟩

lemma Opt.pair {F G : (E → ℝ) → ℝ} {p : E → ℝ} (h : Opt F G p)
    (hf : Separate F) (hg : Separate G) {e f : E} (he : Active p e) (hf' : Active p f)
    (hne : e ≠ f) (ha : 0 < slope F p e) (hb : 0 < slope F p f) :
    slope F p f * slope G p e = slope F p e * slope G p f ∧
    slope G p e * mixed F p e f < slope F p e * mixed G p e f := by
  have hst : slope F p f * slope G p e = slope F p e * slope G p f := by
    refine stationary (k := mixed F p e f) (l := mixed G p e f) hb he hf' ?_
    intro s t hs ht hzero
    have hp := move_two_box h.1 hne hs ht
    by_contra! hpos
    have hu : F p ≤ F (move (move p e s) f t) := by rw [hf.two,hzero,add_zero]
    have hv : G p < G (move (move p e s) f t) := by rw [hg.two]; exact lt_add_of_pos_right _ hpos
    exact hv.ne (h.2 _ hp hu hv.le).2.1
  refine ⟨hst,?_⟩
  by_contra! hneg
  obtain ⟨s,t,hs,ht,hs',ht',hend,h0⟩ := hit_boundary ha hb he hf' (mixed F p e f)
  have hf'' : Active (move p e s) f := by
    unfold Active at *
    rwa [move_of_ne _ _ hne.symm]
  have hsub := (support_move hf'' t).trans (support_move he s)
  have hp := move_two_box h.1 hne hs' ht'
  have hu : F p ≤ F (move (move p e s) f t) := by rw [hf.two,h0,add_zero]
  have hv : G p ≤ G (move (move p e s) f t) := by
    rw [hg.two]
    apply le_add_of_nonneg_right
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [congrArg (fun z => z * slope G p e) h0,
      congrArg (fun z => z * t) hst,
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs ht) (sub_nonpos.mpr hneg)]
  rcases hend with hh|hh
  · exact h.no_boundary hp hsub he (by simp [Active,move_of_ne _ _ hne,hh]) hu hv
  · exact h.no_boundary hp hsub hf' (by simp [Active,move_of_ne _ _ hne.symm,hh]) hu hv

end
end DiceOpt

/-!
Weighted Finner inequality for finite inputs each seen by at most two players.
Integrate a chosen input by Cauchy–Schwarz, replacing every player by its
conditional root-mean-square. Resampling preserves each squared mean.
-/
namespace DiceFinner
open Finset DiceChord DiceSort
open scoped Classical BigOperators
noncomputable section

variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D]

private def ReadTwice (V : I → E → Prop) : Prop :=
  ∀ e, (univ.filter (fun i => V i e)).card ≤ 2

lemma weighted_const (w : E → D → ℝ) (hn : ∀ e, ∑ a, w e a = 1) (c : ℝ) :
    weighted w (fun _ => c) = c := by
  unfold weighted
  rw [← sum_mul, ← Fintype.prod_sum w]
  simp [hn]

lemma weighted_nonneg (w : E → D → ℝ) (hw : ∀ e a, 0 ≤ w e a)
    (f : (E → D) → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ weighted w f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun e _ => hw e (x e)) (hf x)

lemma weighted_mono (w : E → D → ℝ) (hw : ∀ e a, 0 ≤ w e a)
    {f g : (E → D) → ℝ} (h : ∀ x, f x ≤ g x) :
    weighted w f ≤ weighted w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (prod_nonneg fun e _ => hw e (x e))

/-- A fresh independent copy may replace one input without changing the law. -/
lemma resample (w : E → D → ℝ) (e : E) (hn : ∑ a, w e a = 1)
    (f : (E → D) → ℝ) :
    weighted w (fun x => ∑ a, w e a * f (Function.update x e a)) = weighted w f := by
  let sw : ((E → D) × D) → ((E → D) × D) :=
    fun z => (Function.update z.1 e z.2, z.1 e)
  have inv : Function.Involutive sw := by
    rintro ⟨x,a⟩
    apply Prod.ext
    · funext j
      by_cases hj : j = e
      · subst j
        simp [sw]
      · simp [sw, Function.update_of_ne hj]
    · simp [sw]
  let σ : ((E → D) × D) ≃ ((E → D) × D) := ⟨sw, sw, inv, inv⟩
  let ρ (x : E → D) := ∏ j, w j (x j)
  have fac (x : E → D) : ρ x = w e (x e) * ∏ j ∈ univ.erase e, w j (x j) :=
    (mul_prod_erase univ (fun j => w j (x j)) (mem_univ e)).symm
  have exch (x : E → D) (a : D) :
      ρ (Function.update x e a) * w e (x e) = ρ x * w e a := by
    have he : (∏ j ∈ univ.erase e, w j (Function.update x e a j)) =
        ∏ j ∈ univ.erase e, w j (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [fac, fac x, Function.update_self, he]
    ring
  have hh := Equiv.sum_comp σ (fun z => ρ z.1 * w e z.2 * f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  change (∑ x, ∑ a, ρ (Function.update x e a) * w e (x e) * f (Function.update x e a)) =
    ∑ x, ∑ a, ρ x * w e a * f x at hh
  simp only [exch] at hh
  unfold weighted
  simp only [mul_sum, ← mul_assoc]
  refine hh.trans ?_
  apply sum_congr rfl
  intro x _
  simp only [← sum_mul, ← mul_sum, hn, mul_one, ρ]

lemma weighted_cs (w : D → ℝ) (hw : ∀ a, 0 ≤ w a) (f g : D → ℝ) :
    (∑ a, w a * (f a * g a))^2 ≤
      (∑ a, w a * (f a)^2) * (∑ a, w a * (g a)^2) := by
  have hs (a : D) : (Real.sqrt (w a))^2 = w a := Real.sq_sqrt (hw a)
  have he (a : D) :
      (Real.sqrt (w a) * f a) * (Real.sqrt (w a) * g a) = w a * (f a * g a) := by
    rw [mul_mul_mul_comm, ← pow_two, hs]
  simpa only [he, mul_pow, hs] using
    (sum_mul_sq_le_sq_mul_sq univ (fun a => Real.sqrt (w a) * f a)
      (fun a => Real.sqrt (w a) * g a))

omit [Fintype I] in
lemma small_slice (w : D → ℝ) (hw : ∀ a, 0 ≤ w a) (hn : ∑ a, w a = 1)
    (s : Finset I) (hs : s.card ≤ 2) (f : I → D → ℝ) :
    (∑ a, w a * ∏ i ∈ s, f i a) ≤
      ∏ i ∈ s, Real.sqrt (∑ a, w a * (f i a)^2) := by
  have he (i : I) : (Real.sqrt (∑ a, w a * (f i a)^2))^2 = ∑ a, w a * (f i a)^2 :=
    Real.sq_sqrt (sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _))
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [← prod_pow]
  simp only [he]
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
  · rw [card_eq_zero.mp h]
    simp [hn]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simpa only [prod_singleton, mul_one, one_pow, hn] using
      (weighted_cs w hw (f i) (fun _ => 1))
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
    have hne : i ∉ ({j} : Finset I) := fun hi => hij (mem_singleton.mp hi)
    simpa only [prod_insert hne, prod_singleton] using
      (weighted_cs w hw (f i) (f j))

lemma full_slice (w : D → ℝ) (hw : ∀ a, 0 ≤ w a) (hn : ∑ a, w a = 1)
    (s : Finset I) (hs : s.card ≤ 2) (f : I → D → ℝ)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hfix : ∀ i, i ∉ s → ∀ a, f i a = v i) :
    (∑ a, w a * ∏ i, f i a) ≤
      ∏ i, Real.sqrt (∑ a, w a * (f i a)^2) := by
  let C := ∏ i ∈ univ \ s, v i
  let g (i : I) := Real.sqrt (∑ a, w a * (f i a)^2)
  have split (k : I → ℝ) (hk : ∀ i, i ∉ s → k i = v i) :
      (∏ i, k i) = C * ∏ i ∈ s, k i := by
    have hc : (∏ i ∈ univ \ s, k i) = C :=
      prod_congr rfl fun i hi => hk i (mem_sdiff.mp hi).2
    rw [← prod_sdiff (subset_univ s), hc]
  have hf (a : D) : (∏ i, f i a) = C * ∏ i ∈ s, f i a :=
    split (fun i => f i a) (fun i hi => hfix i hi a)
  have hg (i : I) (hi : i ∉ s) : g i = v i := by
    simp only [g, hfix i hi, ← sum_mul, hn, one_mul, Real.sqrt_sq (hv i)]
  change _ ≤ ∏ i, g i
  rw [split g hg]
  calc
    _ = C * (∑ a, w a * ∏ i ∈ s, f i a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [hf a, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (small_slice w hw hn s hs f)
      (prod_nonneg fun i _ => hv i)

lemma on_set (w : E → D → ℝ) (hw : ∀ e a, 0 ≤ w e a)
    (hn : ∀ e, ∑ a, w e a = 1) {V : I → E → Prop} (hv : ReadTwice V)
    (s : Finset E) (f : I → (E → D) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hl : Observable (fun i j => j ∈ s ∧ V i j) f) :
    (weighted w (fun x => ∏ i, f i x))^2 ≤
      ∏ i, weighted w (fun x => (f i x)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have has (e : E) : ∃ a, w e a ≠ 0 := by
      by_contra! hh
      have hh' := hn e
      simp [hh] at hh'
    let u : E → D := fun e => Classical.choose (has e)
    have fixed (i : I) (x : E → D) : f i x = f i u :=
      hl i x u fun j hj => (notMem_empty j hj.1).elim
    have hp : weighted w (fun x => ∏ i, f i x) = ∏ i, f i u := by
      refine Eq.trans ?_ (weighted_const w hn _)
      exact congrArg (weighted w) (funext fun x => prod_congr rfl fun i _ => fixed i x)
    have hq (i : I) : weighted w (fun x => (f i x)^2) = (f i u)^2 := by
      refine Eq.trans ?_ (weighted_const w hn _)
      exact congrArg (weighted w) (funext fun x => congrArg (fun a : ℝ => a^2) (fixed i x))
    rw [hp]
    simp only [hq, prod_pow, le_refl]
  | @insert e s _ ih =>
    let g (i : I) (x : E → D) :=
      Real.sqrt (∑ a, w e a * (f i (Function.update x e a))^2)
    have hg (i : I) (x : E → D) : 0 ≤ g i x := Real.sqrt_nonneg _
    have gl : Observable (fun i j => j ∈ s ∧ V i j) g := by
      intro i x y h
      have hu (a : D) : f i (Function.update x e a) = f i (Function.update y e a) := by
        apply hl
        intro j hj
        by_cases he : j = e
        · subst j
          simp
        · rw [Function.update_of_ne he, Function.update_of_ne he]
          exact h j ⟨(mem_insert.mp hj.1).resolve_left he, hj.2⟩
      simp only [g, hu]
    have step (x : E → D) :
        (∑ a, w e a * ∏ i, f i (Function.update x e a)) ≤ ∏ i, g i x := by
      refine full_slice (w e) (hw e) (hn e) (univ.filter (fun i => V i e)) (hv e)
        (fun i a => f i (Function.update x e a)) (fun i => f i x) (fun i => hf i x) ?_
      intro i hi a
      apply hl
      intro j hj
      have he : j ≠ e := by
        rintro rfl
        exact hi (mem_filter.mpr ⟨mem_univ i, hj.2⟩)
      exact Function.update_of_ne he _ _
    have bound : weighted w (fun x => ∏ i, f i x) ≤ weighted w (fun x => ∏ i, g i x) :=
      (resample w e (hn e) (fun x => ∏ i, f i x)).symm.le.trans (weighted_mono w hw step)
    have hnn : 0 ≤ weighted w (fun x => ∏ i, f i x) :=
      weighted_nonneg w hw _ (fun x => prod_nonneg fun i _ => hf i x)
    have sq (i : I) : weighted w (fun x => (g i x)^2) =
        weighted w (fun x => (f i x)^2) := by
      refine Eq.trans ?_ (resample w e (hn e) (fun x => (f i x)^2))
      apply congrArg (weighted w)
      funext x
      exact Real.sq_sqrt (sum_nonneg fun a _ => mul_nonneg (hw e a) (sq_nonneg _))
    exact (pow_le_pow_left₀ hnn bound 2).trans
      ((ih g hg gl).trans_eq (prod_congr rfl fun i _ => sq i))

/-- Finite weighted Finner inequality for a read-twice profile. -/
theorem finner (w : E → D → ℝ) (hw : ∀ e a, 0 ≤ w e a)
    (hn : ∀ e, ∑ a, w e a = 1) {V : I → E → Prop} (hv : ReadTwice V)
    (f : I → (E → D) → ℝ) (hf : ∀ i x, 0 ≤ f i x) (hl : Observable V f) :
    (weighted w (fun x => ∏ i, f i x))^2 ≤
      ∏ i, weighted w (fun x => (f i x)^2) :=
  on_set w hw hn hv univ f hf (fun i x y h =>
    hl i x y fun e he => h e ⟨mem_univ e, he⟩)

/-- Boolean gates have complementary squared masses at every player. -/
theorem pure_bound (w : E → D → ℝ) (hw : ∀ e a, 0 ≤ w e a)
    (hn : ∀ e, ∑ a, w e a = 1) {V : I → E → Prop} (hv : ReadTwice V)
    (f : I → (E → D) → ℝ) (hl : Observable V f) (hf : Pure f) :
    2^(Fintype.card I) * weighted w (fun x => ∏ i, f i x) *
      weighted w (fun x => ∏ i, (1 - f i x)) ≤ 1 := by
  let A (i : I) := weighted w (fun x => (f i x)^2)
  let B (i : I) := weighted w (fun x => (1-f i x)^2)
  have ha (i : I) : 0 ≤ A i := weighted_nonneg w hw _ (fun _ => sq_nonneg _)
  have hb (i : I) : 0 ≤ B i := weighted_nonneg w hw _ (fun _ => sq_nonneg _)
  have hs (i : I) : A i + B i = 1 := by
    refine Eq.trans ?_ (weighted_const w hn 1)
    unfold A B weighted
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← mul_add]
    rcases hf i x with h|h <;> simp [h]
  have hp : (weighted w (fun x => ∏ i, f i x))^2 ≤ ∏ i, A i :=
    finner w hw hn hv f (fun i x => (hf.bounded i x).1) hl
  have hq : (weighted w (fun x => ∏ i, (1-f i x)))^2 ≤ ∏ i, B i :=
    finner w hw hn hv (fun i x => 1-f i x)
      (fun i x => sub_nonneg.mpr (hf.bounded i x).2)
      (fun i x y h => congrArg (fun a : ℝ => 1-a) (hl i x y h))
  apply le_of_sq_le_sq _ (by norm_num)
  rw [one_pow, mul_pow, mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hp hq (sq_nonneg _)
    (prod_nonneg fun i _ => ha i)) (sq_nonneg _)).trans ?_
  rw [← prod_mul_distrib, ← pow_mul, Nat.mul_comm (Fintype.card I) 2, pow_mul]
  have ht : ((2:ℝ)^2)^(Fintype.card I) = ∏ _ : I, (2:ℝ)^2 := by simp
  rw [ht, ← prod_mul_distrib]
  apply prod_le_one
  · intro i _
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (ha i) (hb i))
  · intro i _
    have eq : (A i + B i)^2 = 1 := by rw [hs i, one_pow]
    nlinarith only [eq, sq_nonneg (A i - B i)]

open OMA.S_matching_pennies_pairwise_shared_dice

lemma incidence_read_twice (n : ℕ) : ReadTwice (DicePrivate.incidence n) := by
  intro e
  have he : (univ.filter (fun i => DicePrivate.incidence n i e)) = e.val := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact le_of_eq (by rw [he, e.property])

theorem binary_bound {n : ℕ} (p : Die n → ℝ) (g : Fin n → (Die n → Fin 2) → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hl : Local (DicePrivate.incidence n) g)
    (hg : Pure g) : 2^n * binaryHeads p g * binaryTails p g ≤ 1 := by
  have hw (e : Die n) (a : Fin 2) : 0 ≤ coin (p e) a := by
    unfold coin
    split
    · exact sub_nonneg.mpr (hp e).2
    · exact (hp e).1
  have hn (e : Die n) : ∑ a, coin (p e) a = 1 := by
    simp [Fin.sum_univ_two, coin]
  simpa only [Fintype.card_fin, binaryHeads, binaryTails] using
    (pure_bound (fun e => coin (p e)) hw hn (incidence_read_twice n) g hl hg)

theorem legal_bound {n : ℕ} {P Q : ℝ} (h : DiceConnect.legal n P Q) :
    2^n * P * Q ≤ 1 := by
  obtain ⟨p,g,hp,hl,hg,_,rfl,rfl⟩ := h
  exact binary_bound p g hp hl hg

end
end DiceFinner

namespace DiceOpt
open DiceChord DiceSort Finset
open scoped Classical
noncomputable section
variable {E I : Type} [Fintype E] [Fintype I]
private abbrev bit := Fin 2
private def ev (f : (E → bit) → ℝ) (p : E → ℝ) : ℝ := weighted (fun e => coin (p e)) f

lemma continuous_ev (f : (E → bit) → ℝ) : Continuous (ev f) := by
  have hc (e : E) (b : bit) : Continuous (fun p : E → ℝ => coin (p e) b) := by
    unfold coin
    split_ifs <;> fun_prop
  unfold ev weighted
  exact continuous_finsetSum _ (fun x _ =>
    (continuous_finsetProd _ (fun e _ => hc e (x e))).mul continuous_const)

lemma line_ev (f : (E → bit) → ℝ) (p : E → ℝ) (e : E) (s : ℝ) :
    ev f (move p e s) = ev f p +
      s * (slice (fun i => coin (p i)) e f 1 - slice (fun i => coin (p i)) e f 0) := by
  let w := fun i => coin (p i)
  unfold ev
  rw [weighted_slice w _ e f (fun i hi => by rw [move_of_ne _ _ hi]),
    weighted_slice w w e f (fun _ _ => rfl)]
  simp [Fin.sum_univ_two,move_at,w,coin]
  ring

lemma separate_ev (f : (E → bit) → ℝ) : Separate (ev f) :=
  Separate.of_affine (fun p e => ⟨_,line_ev f p e⟩)

lemma slope_ev {f : (E → bit) → ℝ} (hf : Monotone f) {p : E → ℝ} (hp : box p) (e : E) :
    0 ≤ slope (ev f) p e := by
  rw [slope,line_ev,one_mul,add_sub_cancel_left,sub_nonneg]
  unfold DiceChord.slice
  refine sum_le_sum fun r _ => ?_
  let z := fun a : bit => (Equiv.funSplitAt e bit).symm (a,r)
  have he (a : bit) : z a e = a :=
    congrArg Prod.fst ((Equiv.funSplitAt e bit).apply_symm_apply (a,r))
  have ho (a : bit) (i : E) (hi : i ≠ e) : z a i = r ⟨i,hi⟩ :=
    congrFun (congrArg Prod.snd ((Equiv.funSplitAt e bit).apply_symm_apply (a,r))) ⟨i,hi⟩
  have hz : z 0 ≤ z 1 := by
    intro i
    by_cases hi : i = e
    · subst i; rw [he,he]; exact (by decide : (0 : Fin 2) ≤ 1)
    · rw [ho _ _ hi,ho _ _ hi]
  have hh : (∏ i ∈ univ.erase e, coin (p i) (z 0 i)) =
      ∏ i ∈ univ.erase e, coin (p i) (z 1 i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [ho _ _ (ne_of_mem_erase hi),ho _ _ (ne_of_mem_erase hi)]
  dsimp only
  rw [hh]
  apply mul_le_mul_of_nonneg_left (hf hz)
  exact prod_nonneg fun i _ => by
    unfold coin
    split_ifs
    · exact sub_nonneg.mpr (hp.2 i)
    · exact hp.1 i

private def Regular (F G : (E → ℝ) → ℝ) (p : E → ℝ) : Prop :=
  Opt F G p ∧
  (∀ e, Active p e → 0 < slope F p e ∧ slope G p e < 0) ∧
  (∀ e f, Active p e → Active p f → e ≠ f →
    slope F p f * slope G p e = slope F p e * slope G p f ∧
    slope G p e * mixed F p e f < slope F p e * mixed G p e f)

private abbrev H (g : I → (E → bit) → ℝ) (p : E → ℝ) := binaryHeads p g
private abbrev T (g : I → (E → bit) → ℝ) (p : E → ℝ) := binaryTails p g

theorem regularize {p : E → ℝ} {g : I → (E → bit) → ℝ}
    (hp : box p) (hg : Pure g) (hm : ∀ i, Monotone (g i)) :
    ∃ q, Regular (H g) (T g) q ∧ H g p ≤ H g q ∧ T g p ≤ T g q := by
  let X := fun x : E → bit => ∏ i, g i x
  let Y := fun x : E → bit => ∏ i, (1 - g i x)
  have hx : Monotone X := by
    intro x y he
    exact prod_le_prod (fun i _ => (hg.bounded i x).1) (fun i _ => hm i he)
  obtain ⟨q,hq,hh⟩ := choose_opt (ev X) (ev Y) (continuous_ev X) (continuous_ev Y) p hp
  have hu (e) (he : Active q e) :=
    hq.strict (separate_ev X) (separate_ev Y) he (slope_ev hx hq.1 e)
  refine ⟨q,⟨hq,hu,?_⟩,hh⟩
  intro e f he hf hne
  exact hq.pair (separate_ev X) (separate_ev Y) he hf hne (hu e he).1 (hu f hf).1

end
end DiceOpt

namespace DiceGlobal
open DiceOpt DiceChord DiceSort Finset
open scoped Classical
noncomputable section
variable {I E : Type} [Fintype I] [Fintype E]
private abbrev Gate (I E : Type) := I → (E → Fin 2) → ℝ

private def Valid (V : I → E → Prop) (g : Gate I E) :=
  Local V g ∧ Pure g ∧ ∀ i, Monotone (g i)

private def MaximalPayoffs (V : I → E → Prop) (g : Gate I E) (p : E → ℝ) :=
  Valid V g ∧ Regular (DiceOpt.H g) (DiceOpt.T g) p ∧
  ∀ (u : Gate I E) (q : E → ℝ), Valid V u → box q →
    binaryHeads p g ≤ binaryHeads q u → binaryTails p g ≤ binaryTails q u →
    binaryHeads p g = binaryHeads q u ∧ binaryTails p g = binaryTails q u

theorem maximize {V : I → E → Prop} {g : Gate I E} {p : E → ℝ}
    (hg : Valid V g) (hp : box p) :
    ∃ (u : Gate I E) (q : E → ℝ), MaximalPayoffs V u q ∧
      binaryHeads p g ≤ binaryHeads q u ∧ binaryTails p g ≤ binaryTails q u := by
  let D := {f : Gate I E | Valid V f}
  have hd : D.Finite := by
    let R := {f : (E → Fin 2) → ℝ | ∀ x, f x ∈ ({0,1} : Set ℝ)}
    have hr : R.Finite :=
      Set.Finite.pi' (t := fun _ : E → Fin 2 => ({0,1} : Set ℝ))
        (fun _ => by simp)
    refine (Set.Finite.pi' (t := fun _ : I => R) (fun _ => hr)).subset ?_
    intro f hf i x
    exact (show Valid V f from hf).2.1 i x
  let A := fun z : Gate I E × (E → ℝ) => binaryHeads z.2 z.1
  let B := fun z : Gate I E × (E → ℝ) => binaryTails z.2 z.1
  have hc (e : E) (b : Fin 2) :
      Continuous (fun z : Gate I E × (E → ℝ) => coin (z.2 e) b) := by
    unfold coin
    split_ifs <;> fun_prop
  have ha : Continuous A := by
    unfold A binaryHeads weighted
    exact continuous_finsetSum _ (fun x _ =>
      (continuous_finsetProd _ (fun e _ => hc e (x e))).mul (by fun_prop))
  have hb : Continuous B := by
    unfold B binaryTails weighted
    exact continuous_finsetSum _ (fun x _ =>
      (continuous_finsetProd _ (fun e _ => hc e (x e))).mul (by fun_prop))
  let S := {z : Gate I E × (E → ℝ) |
    (Valid V z.1 ∧ box z.2) ∧ binaryHeads p g ≤ A z ∧ binaryTails p g ≤ B z}
  have hs : IsCompact S := (hd.isCompact.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const ha).inter (isClosed_le continuous_const hb))
  obtain ⟨⟨u,r⟩,⟨⟨hu,hr⟩,h₁,h₂⟩,hmax⟩ := hs.exists_isMaxOn
    (show S.Nonempty from ⟨(g,p),⟨hg,hp⟩,le_rfl,le_rfl⟩) (ha.add hb).continuousOn
  obtain ⟨q,hq,h₃,h₄⟩ := regularize hr hu.2.1 hu.2.2
  change binaryHeads p g ≤ binaryHeads r u at h₁
  change binaryTails p g ≤ binaryTails r u at h₂
  change binaryHeads r u ≤ binaryHeads q u at h₃
  change binaryTails r u ≤ binaryTails q u at h₄
  refine ⟨u,q,⟨hu,hq,?_⟩,h₁.trans h₃,h₂.trans h₄⟩
  intro v s hv hh hx hy
  have hh' : (v,s) ∈ S := ⟨⟨hv,hh⟩,(h₁.trans h₃).trans hx,(h₂.trans h₄).trans hy⟩
  have hsum : binaryHeads s v + binaryTails s v ≤ binaryHeads r u + binaryTails r u :=
    hmax hh'
  constructor <;> linarith

private def force (V : I → E → Prop) (g : Gate I E) (e : E) (b : Fin 2) : Gate I E :=
  fun i x => if V i e ∧ x e = b then (b.val : ℝ) else g i x

omit [Fintype I] [Fintype E] in
lemma Valid.force_valid {V : I → E → Prop} {g : Gate I E} (hg : Valid V g)
    (e : E) (b : Fin 2) : Valid V (force V g e b) := by
  constructor
  · intro i x y he
    unfold force
    rw [hg.1 i x y he]
    by_cases h : V i e
    · rw [he e h]
    · simp [h]
  constructor
  · intro i x
    unfold force
    split_ifs
    · fin_cases b <;> norm_num
    · exact hg.2.1 i x
  intro i x y hxy
  unfold force
  split_ifs with hx hy hy
  · exact le_rfl
  · have hu := hxy e
    have hl : b = 0 := by
      have hn : y e ≠ b := fun h => hy ⟨hx.1,h⟩
      have h₀ := hx.2
      exact (by decide : ∀ a c b : Fin 2, a ≤ c → c ≠ b → a = b → b = 0) _ _ _ hu hn h₀
    rw [hl]
    simpa using (hg.2.1.bounded i y).1
  · have hu := hxy e
    have hl : b = 1 := by
      have hn : x e ≠ b := fun h => hx ⟨hy.1,h⟩
      have h₀ := hy.2
      exact (by decide : ∀ a c b : Fin 2, a ≤ c → a ≠ b → c = b → b = 1) _ _ _ hu hn h₀
    rw [hl]
    simpa using (hg.2.1.bounded i x).2
  · exact hg.2.2 i hxy

private def head (p : E → ℝ) (g : Gate I E) (e : E) (b : Fin 2) :=
  DiceChord.slice (fun j => coin (p j)) e (fun x => ∏ i, g i x) b

private def tail (p : E → ℝ) (g : Gate I E) (e : E) (b : Fin 2) :=
  DiceChord.slice (fun j => coin (p j)) e (fun x => ∏ i, (1 - g i x)) b

lemma head_line (p : E → ℝ) (g : Gate I E) (e : E) (r : ℝ) :
    binaryHeads (move p e (r-p e)) g =
      (1-r)*head p g e 0+r*head p g e 1 := by
  unfold binaryHeads
  rw [weighted_slice (fun j => coin (p j)) _ e _ (fun i hi => by rw [move_of_ne _ _ hi])]
  simp [Fin.sum_univ_two,head,coin]

lemma tail_line (p : E → ℝ) (g : Gate I E) (e : E) (r : ℝ) :
    binaryTails (move p e (r-p e)) g =
      (1-r)*tail p g e 0+r*tail p g e 1 := by
  unfold binaryTails
  rw [weighted_slice (fun j => coin (p j)) _ e _ (fun i hi => by rw [move_of_ne _ _ hi])]
  simp [Fin.sum_univ_two,tail,coin]

lemma neq_slice (p : E → ℝ) (g : Gate I E) (V : I → E → Prop) (e : E)
    (a b : Fin 2) (hne : a ≠ b) :
    head p (force V g e b) e a = head p g e a ∧
    tail p (force V g e b) e a = tail p g e a := by
  have hx (r : {j : E // j ≠ e} → Fin 2) :
      (Equiv.funSplitAt e (Fin 2)).symm (a,r) e = a :=
    congrArg Prod.fst ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (a,r))
  simp [head,tail,DiceChord.slice,force,hx,hne]

lemma line_head_slope (p : E → ℝ) (g : Gate I E) (e : E) :
    head p g e 1 = binaryHeads p g + (1-p e)*slope (DiceOpt.H g) p e := by
  have h : Separate (DiceOpt.H g) := separate_ev (fun x => ∏ i, g i x)
  have h' := h p e (1-p e)
  change binaryHeads (move p e (1-p e)) g = _ at h'
  rw [head_line] at h'
  simpa using h'

lemma line_tail_slope (p : E → ℝ) (g : Gate I E) (e : E) :
    tail p g e 0 = binaryTails p g + p e*(-slope (DiceOpt.T g) p e) := by
  have h : Separate (DiceOpt.T g) := separate_ev (fun x => ∏ i, (1 - g i x))
  have h' := h p e (0-p e)
  change binaryTails (move p e (0-p e)) g = _ at h'
  rw [tail_line] at h'
  simpa using h'

lemma line_other (p : E → ℝ) (g : Gate I E) (e : E) :
    head p g e 0 = binaryHeads p g - p e*slope (DiceOpt.H g) p e ∧
    tail p g e 1 = binaryTails p g - (1-p e)*(-slope (DiceOpt.T g) p e) := by
  have h : Separate (DiceOpt.H g) := separate_ev (fun x => ∏ i, g i x)
  have h' : Separate (DiceOpt.T g) := separate_ev (fun x => ∏ i, (1 - g i x))
  have hx := h p e (0-p e)
  have hy := h' p e (1-p e)
  change binaryHeads (move p e (0-p e)) g = _ at hx
  change binaryTails (move p e (1-p e)) g = _ at hy
  rw [head_line] at hx
  rw [tail_line] at hy
  exact ⟨by simpa [sub_eq_add_neg] using hx,by simpa using hy⟩

lemma forced_zero (p : E → ℝ) (g : Gate I E) (V : I → E → Prop) (e : E)
    (hi : ∃ i, V i e) :
    head p (force V g e 0) e 0 = 0 ∧ tail p (force V g e 1) e 1 = 0 := by
  obtain ⟨i,hi⟩ := hi
  have hx (a : Fin 2) (r : {j : E // j ≠ e} → Fin 2) :
      (Equiv.funSplitAt e (Fin 2)).symm (a,r) e = a :=
    congrArg Prod.fst ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (a,r))
  constructor
  · unfold head DiceChord.slice
    refine sum_eq_zero fun r _ => ?_
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ i) (by simp [force,hi,hx])
  · unfold tail DiceChord.slice
    refine sum_eq_zero fun r _ => ?_
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ i) (by simp [force,hi,hx])

lemma signal {P Q a d t V : ℝ} (hp : 0 ≤ P) (ha : 0 < a) (ht : 0 < t)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, s*(P+t*a)=P → (1-s)*V+s*(Q-t*d) ≤ Q) :
    a*V ≤ a*Q+d*P := by
  have hw : 0 < P+t*a := by positivity
  let s := P/(P+t*a)
  have hs : s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hp hw.le,(div_le_one hw).mpr (le_add_of_nonneg_right (by positivity))⟩
  have hh : s*(P+t*a)=P := div_mul_cancel₀ _ hw.ne'
  have he := h s hs hh
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_right he hw.le,
    congrArg (fun z : ℝ => z*(Q-t*d-V)) hh]

theorem MaximalPayoffs.outside {V : I → E → Prop} {g : Gate I E} {p : E → ℝ}
    (h : MaximalPayoffs V g p) {e : E} (he : Active p e) (hi : ∃ i, V i e)
    (hp : 0 ≤ binaryHeads p g) (hq : 0 ≤ binaryTails p g) :
    let a := slope (DiceOpt.H g) p e
    let d := -slope (DiceOpt.T g) p e
    a * tail p (force V g e 0) e 0 ≤ a * binaryTails p g + d * binaryHeads p g ∧
    d * head p (force V g e 1) e 1 ≤ d * binaryHeads p g + a * binaryTails p g := by
  obtain ⟨hz,hw⟩ := forced_zero p g V e hi
  obtain ⟨ha,hd⟩ := h.2.1.2.1 e he
  have hm (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) := move_box h.2.1.1.1 e
    (s := r-p e) (by simpa using hr)
  constructor
  · apply signal hp ha (sub_pos.mpr he.2)
    intro s hs hh
    have hx : binaryHeads (move p e (s-p e)) (force V g e 0) = binaryHeads p g := by
      rw [head_line,hz,(neq_slice p g V e 1 0 (by decide)).1,line_head_slope]
      simpa using hh
    have hy := h.2.2 _ _ (h.1.force_valid e 0) (hm s hs) hx.ge
    rw [tail_line,(neq_slice p g V e 1 0 (by decide)).2,(line_other p g e).2] at hy
    exact le_of_not_gt (fun hu => hu.ne (hy hu.le).2)
  · apply signal hq (neg_pos.mpr hd) he.1
    intro s hs hh
    have hs' : 1-s ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    have hy : binaryTails (move p e (1-s-p e)) (force V g e 1) = binaryTails p g := by
      rw [tail_line,hw,(neq_slice p g V e 0 1 (by decide)).2,line_tail_slope]
      simpa using hh
    have hx := h.2.2 _ _ (h.1.force_valid e 1) (hm (1-s) hs')
    rw [head_line,(neq_slice p g V e 0 1 (by decide)).1,(line_other p g e).1,
        sub_sub_cancel,add_comm (s * _)] at hx
    exact le_of_not_gt (fun hu => hu.ne (hx hu.le hy.ge).1)

end
end DiceGlobal

/-! Bundle independent finite dice into larger public dice, then compress.
Each source coordinate reads its own packet entry at its assigned target. -/
namespace DiceBundle
open DiceSort
open scoped Classical BigOperators
noncomputable section

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] {k : ℕ}

private def gather (u : E → J) (x : J → E → Fin k) : E → Fin k :=
  fun e => x (u e) e

lemma packet_law [NeZero k] (u : E → J) (F : (E → Fin k) → ℝ) :
    mean F = mean (fun x : J → E → Fin k => F (gather u x)) := by
  refine mean_translation (gather u) (fun y : E → Fin k => fun _ : J => y) ?_ F
  intro x y
  funext e
  rfl

/-- The assignment need not be injective. Distinct source coordinates
read independent entries even when they use the same public packet. -/
theorem bundle [NeZero k] {V : I → E → Prop} {W : I → J → Prop}
    (u : E → J) (hu : ∀ i e, V i e → W i (u e))
    (f : I → (E → Fin k) → ℝ) (hl : Local V f) (hf : Pure f) :
    ∃ (p : J → ℝ) (g : DiceGlobal.Gate I J), DiceGlobal.Valid W g ∧ DiceOpt.box p ∧
      mean (fun x => ∏ i, f i x) ≤ binaryHeads p g ∧
      mean (fun x => ∏ i, (1 - f i x)) ≤ binaryTails p g := by
  let r := (Fintype.equivFin (E → Fin k)).symm
  let R : (J → Fin (Fintype.card (E → Fin k))) ≃ (J → E → Fin k) :=
    Equiv.piCongrRight fun _ => r
  let F (i : I) (x : J → Fin (Fintype.card (E → Fin k))) :=
    f i (gather u (R x))
  have hF : Local W F := by
    intro i x y hxy
    apply hl
    intro e he
    exact congrArg (fun z => r z e) (hxy (u e) (hu i e he))
  have hB : Pure F := fun i x => hf i (gather u (R x))
  haveI : NeZero (Fintype.card (E → Fin k)) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨p,g,hp,hg,hb,hm,hH,hT⟩ := boolean_domination F hF hB
  have ht (A : (E → Fin k) → ℝ) : mean A = mean (fun x => A (gather u (R x))) := by
    refine (packet_law u A).trans ?_
    exact (Fintype.expect_equiv R _ _ fun _ => rfl).symm
  refine ⟨p,g,⟨hg,hb,hm⟩,⟨fun j => (hp j).1,fun j => (hp j).2⟩,?_,?_⟩
  · exact (ht (fun x => ∏ i, f i x)).le.trans hH
  · exact (ht (fun x => ∏ i, (1 - f i x))).le.trans hT

end
end DiceBundle
namespace DiceGlobal
open Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical

/-- Relabel the remaining players after deleting the endpoints of one die.
Each old die is assigned a new die containing all its surviving endpoints. -/
theorem relabel {n : ℕ} (hn : 2 ≤ n) (e : Die (n+2)) :
    ∃ (ι : Fin n → Fin (n+2)) (u : Die (n+2) → Die n),
      Function.Injective ι ∧
      (∀ j, (∃ i, ι i = j) ↔ j ∉ e.val) ∧
      (∀ (i : Fin n) (d : Die (n+2)), ι i ∈ d.val → i ∈ (u d).val) ∧
      ∀ f : Fin (n+2) → ℝ,
        (∏ i, f (ι i)) = ∏ j, if j ∈ e.val then 1 else f j := by
  let s : Finset (Fin (n+2)) := univ \ e.val
  have hs : s.card = n := by
    unfold s
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, e.property]
    omega
  let b : Fin n ≃ ↥s := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hs])
  let ι : Fin n → Fin (n+2) := fun i => (b i).val
  have hi : Function.Injective ι := fun _ _ h => b.injective (Subtype.ext h)
  have hm (j : Fin (n+2)) : (∃ i, ι i = j) ↔ j ∉ e.val := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (mem_sdiff.mp (b i).property).2
    · intro hj
      let x : ↥s := ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩
      exact ⟨b.symm x,congrArg Subtype.val (b.apply_symm_apply x)⟩
  let a (d : Die (n+2)) := univ.filter fun i : Fin n => ι i ∈ d.val
  have ha (d : Die (n+2)) : (a d).card ≤ 2 := by
    have hsub : (a d).image ι ⊆ d.val := by
      intro j hj
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hi').2
    calc
      (a d).card = ((a d).image ι).card := (card_image_of_injective _ hi).symm
      _ ≤ d.val.card := card_le_card hsub
      _ = 2 := d.property
  have hw (d : Die (n+2)) : ∃ w : Die n, a d ⊆ w.val := by
    have hn' : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
    obtain ⟨t,hat,_,ht⟩ := exists_subsuperset_card_eq (subset_univ (a d)) (ha d) hn'
    exact ⟨⟨t,ht⟩,hat⟩
  choose u hu using hw
  refine ⟨ι,u,hi,hm,?_,?_⟩
  · intro i d hd
    exact hu d (mem_filter.mpr ⟨mem_univ i,hd⟩)
  · intro f
    have him : univ.image ι = univ.filter (fun j => j ∉ e.val) := by
      ext j
      simp only [mem_image, mem_univ, true_and, mem_filter, hm]
    calc
      (∏ i, f (ι i)) = ∏ j ∈ univ.image ι, f j := by rw [prod_image hi.injOn]
      _ = ∏ j, if j ∈ e.val then 1 else f j := by
        rw [him, prod_filter]
        apply prod_congr rfl
        intro j _
        by_cases hj : j ∈ e.val <;> simp [hj]

end DiceGlobal

/-! Simultaneous approximation of binary laws by uniform dice. -/
namespace DiceRound
open Finset Filter DiceChord
open scoped Classical Topology BigOperators
noncomputable section

lemma push_count (k m : ℕ) (hm : m ≤ k+1) :
    ∃ f : Fin (k+1) → Fin 2,
      push f (flat _) = coin ((m : ℝ) / ((k : ℝ)+1)) := by
  let emb : Fin m ↪ Fin (k+1) :=
    ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt hm⟩,
      fun _ _ h => Fin.ext (congrArg (fun y : Fin (k+1) => y.val) h)⟩
  let s := (univ : Finset (Fin m)).map emb
  have hs : s.card = m := by simp [s]
  let f : Fin (k+1) → Fin 2 := fun i => if i ∈ s then 1 else 0
  have h₁ : push f (flat _) 1 = (m : ℝ) / ((k : ℝ)+1) := by
    have hf : univ.filter (fun i => i ∈ s) = s := by ext; simp
    calc
      push f (flat _) 1 =
          ∑ i : Fin (k+1), if i ∈ s then (1 : ℝ) / ((k : ℝ)+1) else 0 := by
        unfold push
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [f,hi,flat]
      _ = _ := by
        rw [← sum_filter,hf,sum_const,hs,nsmul_eq_mul]
        ring
  have hsum : push f (flat _) 0 + push f (flat _) 1 = 1 := by
    calc
      _ = ∑ a, push f (flat _) a * (1 : ℝ) := by simp [Fin.sum_univ_two]
      _ = ∑ i : Fin (k+1), flat _ i * (1 : ℝ) := push_sum f (flat _) (fun _ => 1)
      _ = 1 := by
        simp only [flat,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_add,Nat.cast_one]
        field_simp
  refine ⟨f,?_⟩
  funext a
  fin_cases a <;> simp [coin,h₁]
  linarith only [hsum,h₁]

private def count (k : ℕ) (x : ℝ) : ℕ := ⌊x * ((k : ℝ)+1)⌋₊

private def rounded (k : ℕ) (x : ℝ) : ℝ := (count k x : ℝ) / ((k : ℝ)+1)

lemma bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    count k x ≤ k+1 ∧ rounded k x ∈ Set.Icc (0 : ℝ) 1 ∧
      x - 1 / ((k : ℝ)+1) ≤ rounded k x ∧ rounded k x ≤ x := by
  have hk : 0 < (k : ℝ)+1 := by positivity
  have hfloor : (count k x : ℝ) ≤ x * ((k : ℝ)+1) :=
    Nat.floor_le (mul_nonneg hx.1 hk.le)
  have hcap : (count k x : ℝ) ≤ (k : ℝ)+1 :=
    hfloor.trans (mul_le_of_le_one_left hk.le hx.2)
  have hnear : x * ((k : ℝ)+1) < (count k x : ℝ)+1 := Nat.lt_floor_add_one _
  have ht : rounded k x ≤ x := (div_le_iff₀ hk).2 hfloor
  refine ⟨?_,⟨by unfold rounded; positivity,ht.trans hx.2⟩,?_,ht⟩
  · exact_mod_cast hcap
  · rw [rounded,le_div_iff₀ hk,sub_mul,div_mul_cancel₀ _ hk.ne']
    linarith only [hnear]

theorem approximate {E : Type} (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : ℕ → E → ℝ, Tendsto q atTop (𝓝 p) ∧
      ∀ k : ℕ, (∀ e, q k e ∈ Set.Icc (0 : ℝ) 1) ∧
        ∃ f : E → Fin (k+1) → Fin 2, ∀ e, push (f e) (flat _) = coin (q k e) := by
  refine ⟨fun k e => rounded k (p e),?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro e
    have hc : Tendsto (fun _ : ℕ => p e) atTop (𝓝 (p e)) := tendsto_const_nhds
    have hl : Tendsto (fun k : ℕ => p e - 1 / ((k : ℝ)+1)) atTop (𝓝 (p e)) := by
      simpa using hc.sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hc
      (fun k => (bounds (hp e) k).2.2.1) (fun k => (bounds (hp e) k).2.2.2)
  · intro k
    refine ⟨fun e => (bounds (hp e) k).2.1,?_⟩
    choose f hf using fun e => push_count k _ (bounds (hp e) k).1
    exact ⟨f,hf⟩

end
end DiceRound

namespace DiceGlobal
open DiceOpt DiceSort DiceChord Filter Topology
open scoped Classical
noncomputable section

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

private def region (W : I → J → Prop) : Set (ℝ × ℝ) :=
  {z | ∃ (g : Gate I J) (p : J → ℝ), Valid W g ∧ box p ∧
    z = (binaryHeads p g, binaryTails p g)}

lemma compact_region (W : I → J → Prop) : IsCompact (region W) := by
  let D := {f : Gate I J | Valid W f}
  have hd : D.Finite := by
    let R := {f : (J → Fin 2) → ℝ | ∀ x, f x ∈ ({0,1} : Set ℝ)}
    have hr : R.Finite := Set.Finite.pi' (t := fun _ : J → Fin 2 => ({0,1} : Set ℝ))
      (fun _ => by simp)
    refine (Set.Finite.pi' (t := fun _ : I => R) (fun _ => hr)).subset ?_
    intro f hf i x
    exact (show Valid W f from hf).2.1 i x
  let L := fun (g : Gate I J) (p : J → ℝ) => (binaryHeads p g, binaryTails p g)
  have hl (g) : Continuous (L g) :=
    Continuous.prodMk (continuous_ev (fun x => ∏ i, g i x))
      (continuous_ev (fun x => ∏ i, (1-g i x)))
  have hs : region W = ⋃ g ∈ D, L g '' (Set.Icc (0:J → ℝ) 1) := by
    ext z
    simp only [region,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_image]
    constructor
    · rintro ⟨g,p,hg,hp,he⟩
      exact ⟨g,hg,p,hp,he.symm⟩
    · rintro ⟨g,hg,p,hp,he⟩
      exact ⟨g,p,hg,hp,he.symm⟩
  rw [hs]
  exact hd.isCompact_biUnion (fun g _ => isCompact_Icc.image (hl g))

lemma compact_limit (W : I → J → Prop) (x y : ℕ → ℝ) (a b : ℝ)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, ∃ z ∈ region W, x k ≤ z.1 ∧ y k ≤ z.2) :
    ∃ (g : Gate I J) (p : J → ℝ), Valid W g ∧ box p ∧
      a ≤ binaryHeads p g ∧ b ≤ binaryTails p g := by
  choose z hz hb using h
  obtain ⟨t,ht,u,hu,hl⟩ := (compact_region W).tendsto_subseq hz
  obtain ⟨g,p,hg,hp,rfl⟩ := ht
  exact ⟨g,p,hg,hp,le_of_tendsto_of_tendsto' (hx.comp hu.tendsto_atTop) ((continuous_fst.tendsto _).comp hl)
    (fun k => (hb (u k)).1), le_of_tendsto_of_tendsto' (hy.comp hu.tendsto_atTop)
      ((continuous_snd.tendsto _).comp hl) (fun k => (hb (u k)).2)⟩

theorem bundle_binary {V : I → E → Prop} {W : I → J → Prop} (u : E → J)
    (hu : ∀ i e, V i e → W i (u e)) (f : Gate I E) (hl : Local V f) (hf : Pure f)
    {p : E → ℝ} (hp : box p) :
    ∃ (g : Gate I J) (r : J → ℝ), Valid W g ∧ box r ∧
      binaryHeads p f ≤ binaryHeads r g ∧ binaryTails p f ≤ binaryTails r g := by
  obtain ⟨q,hq,hq'⟩ := DiceRound.approximate p (fun e => ⟨hp.1 e,hp.2 e⟩)
  apply compact_limit W (fun k => binaryHeads (q k) f) (fun k => binaryTails (q k) f)
  · exact ((continuous_ev (fun x => ∏ i, f i x)).tendsto p).comp hq
  · exact ((continuous_ev (fun x => ∏ i, (1 - f i x))).tendsto p).comp hq
  intro k
  obtain ⟨_,F,hF⟩ := hq' k
  let R := fun x : E → Fin (k+1) => fun e => F e (x e)
  let v := fun i x => f i (R x)
  have hv : Local V v := by
    intro i x y hxy
    exact hl i (R x) (R y) (fun e he => congrArg (F e) (hxy e he))
  obtain ⟨r,g,hg,hr,h₁,h₂⟩ := DiceBundle.bundle u hu v hv (fun i x => hf i (R x))
  refine ⟨(binaryHeads r g,binaryTails r g),⟨g,r,hg,hr,rfl⟩,?_,?_⟩
  · have he := weighted_push F (fun _ => flat (Fin (k+1))) (fun x => ∏ i, f i x)
    rw [weighted_flat] at he
    simp only [hF] at he
    exact he.le.trans h₁
  · have he := weighted_push F (fun _ => flat (Fin (k+1))) (fun x => ∏ i, (1 - f i x))
    rw [weighted_flat] at he
    simp only [hF] at he
    exact he.le.trans h₂

lemma drop_input (p : E → ℝ) (e : E) (b : Fin 2) (F G : (E → Fin 2) → ℝ)
    (h : ∀ x y, y e = b → (∀ i, i ≠ e → x i = y i) → F x = G y) :
    DiceOpt.ev F p = DiceChord.slice (fun j => coin (p j)) e G b := by
  let w := fun j => coin (p j)
  have he (a : Fin 2) : DiceChord.slice w e F a = DiceChord.slice w e G b := by
    unfold DiceChord.slice
    apply Finset.sum_congr rfl
    intro r _
    let z := fun s : Fin 2 => (Equiv.funSplitAt e (Fin 2)).symm (s,r)
    have hb : z b e = b :=
      congrArg Prod.fst ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (b,r))
    have ho (s : Fin 2) (i : E) (hi : i ≠ e) : z s i = r ⟨i,hi⟩ :=
      congrFun (congrArg Prod.snd ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (s,r))) ⟨i,hi⟩
    have hv (i) (hi : i ≠ e) : z a i = z b i := (ho a i hi).trans (ho b i hi).symm
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (h _ _ hb hv)
    intro i hi
    exact congrArg (w i) (hv _ (Finset.ne_of_mem_erase hi))
  unfold DiceOpt.ev
  rw [weighted_slice w w e F (fun _ _ => rfl),Fin.sum_univ_two,he,he]
  simp [w,coin]
  ring

open DicePrivate DiceConnect OMA.S_matching_pennies_pairwise_shared_dice

private def extH {n : ℕ} (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) (e : Die n) :=
  head p (force (incidence n) g e 1) e 1
private def extT {n : ℕ} (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) (e : Die n) :=
  tail p (force (incidence n) g e 0) e 0

theorem remove_two {n : ℕ} (hn : 2 ≤ n) (p : Die (n+2) → ℝ)
    (g : Gate (Fin (n+2)) (Die (n+2))) (hp : box p)
    (hg : Valid (incidence (n+2)) g) (e : Die (n+2)) :
    ∃ U V, legal n U V ∧ extH p g e ≤ U ∧ extT p g e ≤ V := by
  obtain ⟨ι,u,_,_,hu,hι⟩ := relabel hn e
  let v := fun i : Fin n => g (ι i)
  let W := fun (i : Fin n) (d : Die (n+2)) => ι i ∈ d.val
  have hl : Local W v := fun i x y he => hg.1 (ι i) x y he
  obtain ⟨a,q,ha,hq,h₁,h₂⟩ := bundle_binary (W := incidence n) u hu v hl
    (fun i x => hg.2.1 (ι i) x) hp
  refine ⟨binaryHeads q a,binaryTails q a,
    ⟨q,a,fun i => ⟨hq.1 i,hq.2 i⟩,ha.1,ha.2.1,ha.2.2,rfl,rfl⟩,?_,?_⟩
  · refine le_trans (le_of_eq (Eq.symm ?_)) h₁
    refine drop_input p e 1 (fun x => ∏ i, v i x)
      (fun y => ∏ j, force (incidence _) g e 1 j y) ?_
    intro x y hy hxy
    rw [show (∏ i, v i x) = _ from hι (fun j => g j x)]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ e.val
    · simp [force,incidence,hi,hy]
    · simp only [force,incidence,hi,false_and,if_false]
      exact hg.1 i x y (fun d hd => hxy d (by rintro rfl; exact hi hd))
  · refine le_trans (le_of_eq (Eq.symm ?_)) h₂
    refine drop_input p e 0 (fun x => ∏ i, (1-v i x))
      (fun y => ∏ j, (1-force (incidence _) g e 0 j y)) ?_
    intro x y hy hxy
    rw [show (∏ i, (1-v i x)) = _ from hι (fun j => 1-g j x)]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ e.val
    · simp [force,incidence,hi,hy]
    · simp only [force,incidence,hi,false_and,if_false]
      exact congrArg (fun z : ℝ => 1-z) (hg.1 i x y
        (fun d hd => hxy d (by rintro rfl; exact hi hd)))

omit [Fintype I] [Fintype J] in
lemma slice_order (p : E → ℝ) (hp : box p) (e : E) (b : Fin 2)
    {F G : (E → Fin 2) → ℝ} (h : ∀ x, x e = b → F x ≤ G x) :
    DiceChord.slice (fun i => coin (p i)) e F b ≤
      DiceChord.slice (fun i => coin (p i)) e G b := by
  unfold DiceChord.slice
  refine Finset.sum_le_sum fun r _ => ?_
  refine mul_le_mul_of_nonneg_left (h _ ?_) (Finset.prod_nonneg ?_)
  · exact congrArg Prod.fst ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (b,r))
  · intro i _
    simp only [coin]
    split_ifs
    · exact sub_nonneg.mpr (hp.2 i)
    · exact hp.1 i

lemma external_domination {n : ℕ} (p : Die n → ℝ) (g : Gate (Fin n) (Die n))
    (hp : box p) (hg : Pure g) (e : Die n) :
    head p g e 1 ≤ extH p g e ∧ tail p g e 0 ≤ extT p g e := by
  constructor
  · unfold extH head
    apply slice_order _ hp
    intro x hx
    apply Finset.prod_le_prod (fun i _ => (hg.bounded i x).1)
    intro i _
    unfold force
    split_ifs
    · simpa using (hg.bounded i x).2
    · exact le_rfl
  · unfold extT tail
    apply slice_order _ hp
    intro x hx
    apply Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (hg.bounded i x).2)
    intro i _
    apply sub_le_sub_left
    unfold force
    split_ifs
    · simpa using (hg.bounded i x).1
    · exact le_rfl

private def Removable {n : ℕ} (p : Die (n+2) → ℝ) (g : Gate (Fin (n+2)) (Die (n+2))) :=
  ∃ U V r : ℝ, legal n U V ∧ r ∈ Set.Icc (0:ℝ) 1 ∧
    binaryHeads p g ≤ U*r ∧ binaryTails p g ≤ V*(1-r)

theorem remove_forced {n : ℕ} (hn : 2 ≤ n) (p : Die (n+2) → ℝ)
    (g : Gate (Fin (n+2)) (Die (n+2))) (hp : box p) (hg : Valid (incidence (n+2)) g)
    (e : Die (n+2)) (h₀ : head p g e 0 ≤ 0) (h₁ : tail p g e 1 ≤ 0) :
    Removable p g := by
  obtain ⟨U,V,hUV,ha,hb⟩ := remove_two hn p g hp hg e
  obtain ⟨hu,hv⟩ := external_domination p g hp hg.2.1 e
  have hx : 0 ≤ p e := hp.1 e
  have hy : 0 ≤ 1-p e := sub_nonneg.mpr (hp.2 e)
  refine ⟨U,V,p e,hUV,⟨hp.1 e,hp.2 e⟩,?_,?_⟩
  · have he := head_line p g e (p e)
    rw [sub_self,move_zero] at he
    rw [he,mul_comm U]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hy h₀)).trans
      (mul_le_mul_of_nonneg_left (hu.trans ha) hx)
  · have he := tail_line p g e (p e)
    rw [sub_self,move_zero] at he
    rw [he,mul_comm V]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hx h₁)).trans
      (mul_le_mul_of_nonneg_left (hv.trans hb) hy)

open DiceStep

private def NoCommon (n : ℕ) (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) :=
  ∀ e, 0 < head p g e 0 ∨ 0 < tail p g e 1

end
end DiceGlobal

namespace DiceDegree
open DiceGlobal DiceOpt DiceSort DiceChord DicePrivate DiceStep DiceConnect Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section
variable {I E : Type} [Fintype I] [Fintype E]
private def possible (p : E → ℝ) (x : E → Fin 2) := ∀ i, coin (p i) (x i) ≠ 0

lemma atoms (p : E → ℝ) (f : (E → Fin 2) → ℝ) (h : 0 < ev f p) :
    ∃ x, possible p x ∧ f x ≠ 0 := by
  have hh : ∃ x, (∏ i, coin (p i) (x i)) * f x ≠ 0 := by
    by_contra! hn
    apply h.ne'
    exact sum_eq_zero (fun x _ => hn x)
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,fun i hi => hx (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) hi) _),
    fun hf => hx (mul_eq_zero_of_right _ hf)⟩

lemma atom_face (p : E → ℝ) (f : (E → Fin 2) → ℝ) (e : E) (b : Fin 2)
    (h : 0 < DiceChord.slice (fun i => coin (p i)) e f b) :
    ∃ x, x e = b ∧ (∀ i, i ≠ e → coin (p i) (x i) ≠ 0) ∧ f x ≠ 0 := by
  let z := fun r : {i : E // i ≠ e} → Fin 2 => (Equiv.funSplitAt e (Fin 2)).symm (b,r)
  have hh : ∃ r, (∏ i ∈ univ.erase e, coin (p i) (z r i)) * f (z r) ≠ 0 := by
    by_contra! hn
    apply h.ne'
    exact sum_eq_zero (fun r _ => hn r)
  obtain ⟨r,hr⟩ := hh
  refine ⟨z r,congrArg Prod.fst ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (b,r)),
    ?_, fun hf => hr (mul_eq_zero_of_right _ hf)⟩
  exact fun i hi hf => hr (mul_eq_zero_of_left
    (prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ i⟩) hf) _)

omit [Fintype E] in
lemma active_diff {p : E → ℝ} (hp : box p) {j : E} {x y : Fin 2}
    (hx : coin (p j) x ≠ 0) (hy : coin (p j) y ≠ 0) (h : ¬ x ≤ y) : Active p j := by
  obtain ⟨rfl,rfl⟩ := (show ∀ a b : Fin 2, ¬ a ≤ b → a=1 ∧ b=0 by decide) x y h
  simp [coin] at hx hy
  exact ⟨lt_of_le_of_ne (hp.1 j) (Ne.symm hx),
    lt_of_le_of_ne (hp.2 j) (Ne.symm (sub_ne_zero.mp hy))⟩

lemma witness {p : E → ℝ} (hp : box p) {g : Gate I E} {V : I → E → Prop}
    (hg : Valid V g) (i : I) (e : E) {x y : E → Fin 2}
    (hx : ∀ j, j ≠ e → coin (p j) (x j) ≠ 0)
    (hy : ∀ j, j ≠ e → coin (p j) (y j) ≠ 0)
    (hxy : x e ≤ y e) (ha : (∏ j, g j x) ≠ 0) (hb : (∏ j, (1-g j y)) ≠ 0) :
    ∃ d, V i d ∧ Active p d ∧ d ≠ e := by
  have h1 := (hg.2.1 i x).resolve_left (fun hh => ha (prod_eq_zero (mem_univ i) hh))
  have h0 := (hg.2.1 i y).resolve_right (fun hh =>
    hb (prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hh.symm)))
  have hd : ∃ d, V i d ∧ ¬ x d ≤ y d := by
    by_contra! hn
    have h' : g i x = g i (x ⊓ y) := by
      apply hg.1 i
      exact fun d hd => (inf_eq_left.mpr (hn d hd)).symm
    have he := hg.2.2 i (show x ⊓ y ≤ y from inf_le_right)
    rw [← h',h1,h0] at he
    norm_num at he
  obtain ⟨d,hd,hne⟩ := hd
  have hde : d ≠ e := fun he => hne (he.symm ▸ hxy)
  exact ⟨d,hd,active_diff hp (hx d hde) (hy d hde) hne,hde⟩

private def many (V : I → E → Prop) (p : E → ℝ) :=
  ∀ i e, ∃ d, V i d ∧ Active p d ∧ d ≠ e

theorem degree {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}
    (hp : box p) (hg : Valid (incidence n) g)
    (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g) (h : NoCommon n p g) :
    many (incidence n) p := by
  intro i e
  rcases h e with h'|h'
  · obtain ⟨x,hx,h₁,h₂⟩ := atom_face p (fun x => ∏ j, g j x) e 0 h'
    obtain ⟨y,hy,h₃⟩ := atoms p (fun y => ∏ j, (1-g j y)) hb
    exact witness hp hg i e h₁ (fun j _ => hy j) (by rw [hx]; exact Fin.zero_le _) h₂ h₃
  · obtain ⟨x,hx,h₁⟩ := atoms p (fun x => ∏ j, g j x) ha
    obtain ⟨y,hy,h₂,h₃⟩ := atom_face p (fun y => ∏ j, (1-g j y)) e 1 h'
    exact witness hp hg i e (fun j _ => hx j) h₂
      (by rw [hy]; exact (by decide : ∀ z : Fin 2, z ≤ 1) _) h₁ h₃

private def star {n : ℕ} (p : Die n → ℝ) (i : Fin n) :=
  (DiceOpt.support p).filter (fun e => i ∈ e.val)

lemma degree_two {n : ℕ} (hn : 2 ≤ n) {p : Die n → ℝ}
    (h : many (incidence n) p) (i : Fin n) :
    2 ≤ (star p i).card := by
  obtain ⟨tip,_⟩ := DicePrivate.tips hn
  obtain ⟨e,he,ha,_⟩ := h i (tip i)
  obtain ⟨d,hd,hb,hne⟩ := h i e
  have hs : ({d,e} : Finset (Die n)) ⊆ star p i := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,hd⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,he⟩
  simpa [hne] using card_le_card hs

lemma degree_sum {n : ℕ} (p : Die n → ℝ) :
    ∑ i, (star p i).card = (DiceOpt.support p).card * 2 := by
  calc
    _ = ∑ i : Fin n, ∑ e ∈ DiceOpt.support p, if i ∈ e.val then (1:ℕ) else 0 := by
      simp [star,-sum_filter]
    _ = ∑ e ∈ DiceOpt.support p, (∑ i : Fin n, if i ∈ e.val then (1:ℕ) else 0) := sum_comm
    _ = ∑ _e ∈ DiceOpt.support p, (2:ℕ) := by
      apply sum_congr rfl
      intro e _
      have h : univ.filter (fun i => i ∈ e.val) = e.val := by ext; simp
      rw [← sum_filter,h,sum_const,nsmul_eq_mul,e.property,mul_one,Nat.cast_id]
    _ = _ := by simp

lemma many_count {n : ℕ} (hn : 2 ≤ n) {p : Die n → ℝ}
    (h : many (incidence n) p) : n ≤ (DiceOpt.support p).card := by
  have hh : ∑ _ : Fin n, (2:ℕ) ≤ ∑ i, (star p i).card :=
    sum_le_sum (fun i _ => degree_two hn h i)
  rw [degree_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  omega

lemma degree_cases {n : ℕ} (hn : 2 ≤ n) {p : Die n → ℝ}
    (h : many (incidence n) p) :
    (∀ i, (star p i).card = 2) ∨ n < (DiceOpt.support p).card := by
  by_cases hx : ∀ i, (star p i).card = 2
  · exact Or.inl hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hh : ∑ _ : Fin n, (2:ℕ) < ∑ j, (star p j).card :=
    sum_lt_sum (fun j _ => degree_two hn h j)
      ⟨i,mem_univ _,lt_of_le_of_ne (degree_two hn h i) hi.symm⟩
  rw [degree_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  exact Or.inr (by omega)

end
end DiceDegree

/-! Resampling a triangle of coordinates in a finite product of binary laws. -/
namespace DiceResample
open Finset DiceChord DiceOpt
open scoped Classical BigOperators
noncomputable section
variable {E : Type}

private def put (x : E → Fin 2) (e f h : E) (a b c : Fin 2) (i : E) :=
  if i = e then a else if i = f then b else if i = h then c else x i

private def roll (p : E → ℝ) (e : E) (F : (E → Fin 2) → ℝ) (x : E → Fin 2) : ℝ :=
  ∑ a, coin (p e) a * F (Function.update x e a)

variable [Fintype E]

lemma resample_one (p : E → ℝ) (e : E) (F : (E → Fin 2) → ℝ) :
    ev F p = ev (roll p e F) p := by
  let w := fun i => coin (p i)
  have hs (b : Fin 2) : slice w e (roll p e F) b = weighted w F := by
    rw [weighted_slice w w e F (fun _ _ => rfl)]
    simp only [DiceChord.slice,roll,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
    let z := fun s : Fin 2 => (Equiv.funSplitAt e (Fin 2)).symm (s,r)
    have he : z a e = a :=
      congrArg Prod.fst ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (a,r))
    have ho (s : Fin 2) (i : E) (hi : i ≠ e) : z s i = r ⟨i,hi⟩ :=
      congrFun (congrArg Prod.snd ((Equiv.funSplitAt e (Fin 2)).apply_symm_apply (s,r))) ⟨i,hi⟩
    have hu : Function.update (z b) e a = z a := by
      funext i
      by_cases hi : i = e
      · subst i
        rw [Function.update_self,he]
      · rw [Function.update_of_ne hi,ho _ _ hi,ho _ _ hi]
    have hw : (∏ i ∈ univ.erase e, w i (z b i)) =
        ∏ i ∈ univ.erase e, w i (z a i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [ho _ _ (ne_of_mem_erase hi),ho _ _ (ne_of_mem_erase hi)]
    change (∏ i ∈ univ.erase e, w i (z b i)) *
        (w e a * F (Function.update (z b) e a)) =
      w e a * ((∏ i ∈ univ.erase e, w i (z a i)) * F (z a))
    rw [hu,hw,mul_left_comm]
  change weighted w F = weighted w (roll p e F)
  rw [weighted_slice w w e (roll p e F) (fun _ _ => rfl)]
  simp_rw [hs]
  have hw : ∑ a, w e a = 1 := by simp [Fin.sum_univ_two,w,coin]
  rw [← sum_mul,hw,one_mul]

theorem resample (p : E → ℝ) (e f h : E) (hef : e ≠ f) (heh : e ≠ h)
    (hfh : f ≠ h) (F : (E → Fin 2) → ℝ) :
    ev F p = ev (fun x => DiceTriangle.sum3 (p e) (p f) (p h)
      (fun a b c => F (put x e f h a b c))) p := by
  calc
    ev F p = ev (roll p h F) p := resample_one p h _
    _ = ev (roll p f (roll p h F)) p := resample_one p f _
    _ = ev (roll p e (roll p f (roll p h F))) p := resample_one p e _
    _ = _ := by
      apply congrArg (fun G => ev G p)
      funext x
      simp only [roll,DiceTriangle.sum3,mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      have hu : Function.update (Function.update (Function.update x e a) f b) h c =
          put x e f h a b c := by
        funext i
        by_cases hi : i = e
        · subst i
          simp [put,hef,heh]
        by_cases hj : i = f
        · subst i
          simp [put,hi,hfh]
        by_cases hk : i = h
        · subst i
          simp [put,hi,hj]
        · simp [put,hi,hj,hk]
      rw [hu]
      simp only [DiceTriangle.coin,coin,mul_assoc]

end
end DiceResample

/-! A pointwise pair removal for two adjacent conjunctions. The two
outside tests see the same remaining bit after the replacement. -/
namespace DiceTelescope
open DiceTriangle
noncomputable section

variable {p x y : ℝ}

theorem heads (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y)
    (A : Fin 2 → Fin 2 → ℝ) (hA : ∀ b c, A b c = 0 ∨ A b c = 1) :
    sum3 p x y (fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then A b c else 0) ≤
      sum3 p x y (fun _ b _ => A b b) * (p*y) := by
  have h₀ : 0 ≤ A 0 0 := by
    rcases hA 0 0 with h|h <;> simp [h]
  apply sub_nonneg.mp
  calc
    (0:ℝ) ≤ (1-x) * A 0 0 * (p*y) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) h₀) (mul_nonneg hp.1 hy.1)
    _ = _ := by simp [sum3, coin, Fin.sum_univ_two] <;> ring

theorem tails (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y)
    (B : Fin 2 → Fin 2 → ℝ) (hB : ∀ b c, B b c = 0 ∨ B b c = 1)
    (hb : ∀ c, Antitone (fun b => B b c)) (hc : ∀ b, Antitone (B b))
    (hrect : B 0 1 = 1 → B 1 0 = 1 → B 1 1 = 1) :
    sum3 p x y (fun a b c => if a = 0 ∨ (b = 0 ∧ c = 0) then B b c else 0) ≤
      sum3 p x y (fun _ b _ => B b b) * (1-p*y) := by
  have h₀ : 0 ≤ B 1 1 := by
    rcases hB 1 1 with h|h <;> simp [h]
  have h₁ : B 1 0 ≤ B 0 0 := hb 0 (by decide : (0 : Fin 2) ≤ 1)
  have h₂ : B 0 1 ≤ B 0 0 := hc 0 (by decide : (0 : Fin 2) ≤ 1)
  have h₃ : 0 ≤ B 0 0 - B 0 1 - B 1 0 + B 1 1 := by
    rcases hB 0 1 with h|h
    · linarith only [h₀,h₁,h]
    rcases hB 1 0 with k|k
    · linarith only [h₀,h₂,k]
    · linarith only [h₁,h,k,hrect h k]
  have hp' := sub_nonneg.mpr hp.2
  have hy' := sub_nonneg.mpr hy.2
  apply sub_nonneg.mp
  calc
    (0:ℝ) ≤ (1-p)*(y-x)*(B 0 0 - B 0 1) +
        (1-p)*x*(1-y)*(B 0 0 - B 0 1 - B 1 0 + B 1 1) +
        p*x*(1-y)*B 1 1 :=
      add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hp' (sub_nonneg.mpr hxy)) (sub_nonneg.mpr h₂))
        (mul_nonneg (mul_nonneg (mul_nonneg hp' hx.1) hy') h₃))
        (mul_nonneg (mul_nonneg (mul_nonneg hp.1 hx.1) hy') h₀)
    _ = _ := by simp [sum3, coin, Fin.sum_univ_two] <;> ring

end
end DiceTelescope
namespace DiceGlobal
open Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical

/-- After deleting the endpoints of e, the surviving endpoints of f and h
fit on a single die. No surviving player observes both former inputs. -/
theorem redirect {n : ℕ} (hn : 2 ≤ n) (e f h : Die (n+2))
    (ι : Fin n → Fin (n+2)) (hi : Function.Injective ι)
    (hm : ∀ j, (∃ i, ι i = j) ↔ j ∉ e.val)
    (hef : (e.val ∩ f.val).Nonempty) (heh : (e.val ∩ h.val).Nonempty)
    (hfh : Disjoint f.val h.val) :
    ∃ u : Die (n+2) → Die n,
      (∀ (i : Fin n) (d : Die (n+2)), ι i ∈ d.val →
        i ∈ (u (if d = h then f else d)).val) ∧
      ∀ i, ¬ (ι i ∈ f.val ∧ ι i ∈ h.val) := by
  let a (d : Die (n+2)) := univ.filter fun i : Fin n => ι i ∈ d.val
  have hsub (d : Die (n+2)) : (a d).image ι ⊆ d.val := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi').2
  have ha (d : Die (n+2)) : (a d).card ≤ 2 := by
    calc
      (a d).card = ((a d).image ι).card := (card_image_of_injective _ hi).symm
      _ ≤ d.val.card := card_le_card (hsub d)
      _ = 2 := d.property
  have hb (d : Die (n+2)) (hed : (e.val ∩ d.val).Nonempty) :
      (a d).card ≤ 1 := by
    obtain ⟨j,hj⟩ := hed
    obtain ⟨hje,hjd⟩ := mem_inter.mp hj
    have hs : (a d).image ι ⊆ d.val.erase j := by
      intro k hk
      refine mem_erase.mpr ⟨?_,hsub d hk⟩
      intro hkj
      obtain ⟨i,_,hik⟩ := mem_image.mp hk
      exact (hm j).mp ⟨i,hik.trans hkj⟩ hje
    calc
      (a d).card = ((a d).image ι).card := (card_image_of_injective _ hi).symm
      _ ≤ (d.val.erase j).card := card_le_card hs
      _ = 1 := by rw [card_erase_of_mem hjd, d.property]
  let tgt (d : Die (n+2)) := if d = f then a f ∪ a h else a d
  have hsize (d : Die (n+2)) : (tgt d).card ≤ 2 := by
    unfold tgt
    split_ifs
    · exact (card_union_le _ _).trans (Nat.add_le_add (hb f hef) (hb h heh))
    · exact ha d
  have hw (d : Die (n+2)) : ∃ w : Die n, tgt d ⊆ w.val := by
    have hn' : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
    obtain ⟨t,hat,_,ht⟩ :=
      exists_subsuperset_card_eq (subset_univ (tgt d)) (hsize d) hn'
    exact ⟨⟨t,ht⟩,hat⟩
  choose u hu using hw
  refine ⟨u,?_,?_⟩
  · intro i d hd
    have hmem : i ∈ a d := mem_filter.mpr ⟨mem_univ i,hd⟩
    by_cases hdh : d = h
    · rw [if_pos hdh]
      apply hu f
      rw [hdh] at hmem
      simp only [tgt, if_pos rfl, mem_union]
      exact Or.inr hmem
    · rw [if_neg hdh]
      apply hu d
      by_cases hdf : d = f
      · rw [hdf] at hmem ⊢
        simp only [tgt, if_pos rfl, mem_union]
        exact Or.inl hmem
      · simpa only [tgt, if_neg hdf] using hmem
  · intro i hi'
    exact Finset.disjoint_left.mp hfh hi'.1 hi'.2

end DiceGlobal

namespace DiceChain
open DiceOpt DiceGlobal DiceSort DiceChord DiceResample DicePrivate DiceConnect Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section
private abbrev B := Fin 2
variable {I E : Type} [Fintype E] [Fintype I]

omit [Fintype E] in
lemma put_at (x : E → B) (e f h : E) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (a b c : B) : put x e f h a b c e = a ∧ put x e f h a b c f = b ∧
      put x e f h a b c h = c := by
  simp [put,hef.symm,heh.symm,hfh.symm]

lemma prod_pure {v : I → ℝ} (h : ∀ i, v i = 0 ∨ v i = 1) :
    (∏ i, v i) = 0 ∨ (∏ i, v i) = 1 := by
  by_cases hh : ∀ i, v i = 1
  · exact Or.inr (prod_eq_one fun i _ => hh i)
  · push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact Or.inl (prod_eq_zero (mem_univ i) ((h i).resolve_right hi))

lemma all_of_prod {v : I → ℝ} (h : ∀ i, v i = 0 ∨ v i = 1) (hh : (∏ i, v i) = 1) :
    ∀ i, v i = 1 := by
  intro i
  exact (h i).resolve_left (fun hi => one_ne_zero
    (hh.symm.trans (prod_eq_zero (mem_univ i) hi)))

omit [Fintype I] in
lemma pure_compl {v : I → ℝ} (h : ∀ i, v i = 0 ∨ v i = 1) :
    ∀ i, 1-v i = 0 ∨ 1-v i = 1 := by
  intro i
  rcases h i with hh|hh <;> simp [hh]

lemma sum3_le {x y z : ℝ} (hx : DiceTriangle.Valid x) (hy : DiceTriangle.Valid y)
    (hz : DiceTriangle.Valid z) (F G : B → B → B → ℝ) (h : ∀ a b c, F a b c ≤ G a b c) :
    DiceTriangle.sum3 x y z F ≤ DiceTriangle.sum3 x y z G := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  exact mul_le_mul_of_nonneg_left (h a b c)
    (mul_nonneg (mul_nonneg (hx.coin_nonneg a) (hy.coin_nonneg b)) (hz.coin_nonneg c))

lemma integrate (p : E → ℝ) (hp : box p) (e f h : E)
    (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (F G : (E → B) → ℝ) (r : ℝ)
    (hb : ∀ x : E → B,
      DiceTriangle.sum3 (p e) (p f) (p h) (fun a b c => F (put x e f h a b c)) ≤
      DiceTriangle.sum3 (p e) (p f) (p h) (fun a b c => G (put x e f h a b c)) * r) :
    ev F p ≤ ev G p * r := by
  rw [resample p e f h hef heh hfh F,resample p e f h hef heh hfh G]
  unfold ev weighted
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (hb x)
  exact prod_nonneg fun i _ => by
    simp only [coin]
    split_ifs
    · exact sub_nonneg.mpr (hp.2 i)
    · exact hp.1 i

private def tie (x : E → B) (f h : E) : E → B := fun d => x (if d = h then f else d)

omit [Fintype E] in
lemma tie_put (x : E → B) {e f h : E} (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (a b c : B) : tie (put x e f h a b c) f h = put x e f h a b b := by
  funext d
  by_cases hd : d = h
  · subst d
    simpa [tie] using
      ((put_at x e f h hef heh hfh a b c).2.1.trans (put_at x e f h hef heh hfh a b b).2.2.symm)
  · simp [tie,put,hd]

omit [Fintype I] [Fintype E] in
lemma ignores {W : I → E → Prop} {v : Gate I E} (hv : Valid W v)
    (x : E → B) {e f h : E} (he : ∀ i, ¬ W i e) (i : I) (a b c : B) :
    v i (put x e f h a b c) = v i (put x e f h 0 b c) := by
  apply hv.1
  intro d hd
  have hde : d ≠ e := by rintro rfl; exact he i hd
  simp [put,hde]

private def tests (v : Gate I E) (x : E → B) (e f h : E) (b c : B) :=
  ∏ i, (1-v i (put x e f h 0 b c))

omit [Fintype E] in
lemma test_pure {W : I → E → Prop} {v : Gate I E} (hv : Valid W v)
    (x : E → B) (e f h : E) (b c : B) :
    tests v x e f h b c = 0 ∨ tests v x e f h b c = 1 :=
  prod_pure (pure_compl (fun i => hv.2.1 i (put x e f h 0 b c)))

omit [Fintype E] in
lemma test_mono {W : I → E → Prop} {v : Gate I E} (hv : Valid W v)
    (x : E → B) (e f h : E) {b b' c c' : B} (hb : b ≤ b') (hc : c ≤ c') :
    tests v x e f h b' c' ≤ tests v x e f h b c := by
  refine prod_le_prod (fun i _ => sub_nonneg.mpr (hv.2.1.bounded i _).2) ?_
  intro i _
  apply sub_le_sub_left
  apply hv.2.2 i
  intro d
  unfold put
  split_ifs <;> first | exact le_rfl | exact hb | exact hc

omit [Fintype E] in
lemma test_rect {W : I → E → Prop} {v : Gate I E} (hv : Valid W v)
    (x : E → B) (e f h : E) (hfh : ∀ i, ¬ (W i f ∧ W i h))
    (h₁ : tests v x e f h 0 1 = 1) (h₂ : tests v x e f h 1 0 = 1) :
    tests v x e f h 1 1 = 1 := by
  have h₁' := all_of_prod (pure_compl (fun i => hv.2.1 i (put x e f h 0 0 1))) h₁
  have h₂' := all_of_prod (pure_compl (fun i => hv.2.1 i (put x e f h 0 1 0))) h₂
  refine prod_eq_one fun i _ => ?_
  by_cases hi : W i f
  · have hh : ¬W i h := fun hh => hfh i ⟨hi,hh⟩
    refine (congrArg (fun z : ℝ => 1-z) (hv.1 i _ _ ?_)).trans (h₂' i)
    intro d hd
    have hne : d ≠ h := by rintro rfl; exact hh hd
    simp [put,hne]
  · refine (congrArg (fun z : ℝ => 1-z) (hv.1 i _ _ ?_)).trans (h₁' i)
    intro d hd
    have hne : d ≠ f := by rintro rfl; exact hi hd
    simp [put,hne]

lemma heads_bound {W : I → E → Prop} {v : Gate I E} (hv : Valid W v)
    {p : E → ℝ} (hp : box p) (e f h : E) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (he : ∀ i, ¬ W i e) (hxy : p f ≤ p h) (F : (E → B) → ℝ)
    (hh : ∀ x, F x ≤ if x e = 1 ∧ x f = 1 ∧ x h = 1 then ∏ i, v i x else 0) :
    ev F p ≤ binaryHeads p (fun i x => v i (tie x f h)) * (p e * p h) := by
  have hp' (d : E) : p d ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1 d,hp.2 d⟩
  refine integrate p hp e f h hef heh hfh F (fun x => ∏ i, v i (tie x f h)) _ ?_
  intro x
  let A := fun b c => ∏ i, v i (put x e f h 0 b c)
  have hA (b c) : A b c = 0 ∨ A b c = 1 :=
    prod_pure (fun i => hv.2.1 i (put x e f h 0 b c))
  have hu (a b c : B) :
      (∏ i, v i (tie (put x e f h a b c) f h)) = A b b := by
    rw [tie_put x hef heh hfh]
    exact prod_congr rfl (fun i _ => ignores hv x he i a b b)
  simp only [hu]
  refine le_trans ?_ (DiceTelescope.heads (hp' e) (hp' f) (hp' h) hxy A hA)
  apply sum3_le (hp' e) (hp' f) (hp' h)
  intro a b c
  obtain ⟨ha,hb,hc⟩ := put_at x e f h hef heh hfh a b c
  have ht := hh (put x e f h a b c)
  have hA' : (∏ i, v i (put x e f h a b c)) = A b c :=
    prod_congr rfl (fun i _ => ignores hv x he i a b c)
  rwa [ha,hb,hc,hA'] at ht

lemma tails_bound {W : I → E → Prop} {v : Gate I E} (hv : Valid W v)
    {p : E → ℝ} (hp : box p) (e f h : E) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (he : ∀ i, ¬ W i e) (hw : ∀ i, ¬ (W i f ∧ W i h)) (hxy : p f ≤ p h)
    (F : (E → B) → ℝ)
    (hh : ∀ x, F x ≤ if x e = 0 ∨ (x f = 0 ∧ x h = 0) then ∏ i, (1-v i x) else 0) :
    ev F p ≤ binaryTails p (fun i x => v i (tie x f h)) * (1-p e * p h) := by
  have hp' (d : E) : p d ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1 d,hp.2 d⟩
  refine integrate p hp e f h hef heh hfh F (fun x => ∏ i, (1-v i (tie x f h))) _ ?_
  intro x
  have hu (a b c : B) :
      (∏ i, (1-v i (tie (put x e f h a b c) f h))) = tests v x e f h b b := by
    rw [tie_put x hef heh hfh]
    refine prod_congr rfl fun i _ => ?_
    rw [ignores hv x he i a b b]
  simp only [hu]
  refine le_trans ?_ (DiceTelescope.tails (hp' e) (hp' f) (hp' h) hxy
    (tests v x e f h) (test_pure hv x e f h)
    (fun _ _ _ hb => test_mono hv x e f h hb le_rfl)
    (fun _ _ _ hc => test_mono hv x e f h le_rfl hc) (test_rect hv x e f h hw))
  apply sum3_le (hp' e) (hp' f) (hp' h)
  intro a b c
  obtain ⟨ha,hb,hc⟩ := put_at x e f h hef heh hfh a b c
  have ht := hh (put x e f h a b c)
  have hv' : (∏ i, (1-v i (put x e f h a b c))) = tests v x e f h b c := by
    refine prod_congr rfl fun i _ => ?_
    rw [ignores hv x he i a b c]
  rwa [ha,hb,hc,hv'] at ht

variable {n : ℕ}

private def Series (g : Gate (Fin n) (Die n)) (e f h : Die n) :=
  (∀ x, (∀ i, g i x = 1) → x e = 1 ∧ x f = 1 ∧ x h = 1) ∧
  (∀ x, (∀ i, g i x = 0) → x e = 0 ∨ (x f = 0 ∧ x h = 0))

theorem remove_series (hn : 2 ≤ n) (p : Die (n+2) → ℝ)
    (g : Gate (Fin (n+2)) (Die (n+2))) (hp : box p) (hg : Valid (incidence _) g)
    (e f h : Die (n+2)) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (hf : (e.val ∩ f.val).Nonempty) (hh : (e.val ∩ h.val).Nonempty)
    (hd : Disjoint f.val h.val) (hxy : p f ≤ p h) (hs : Series g e f h) :
    Removable p g := by
  obtain ⟨ι,_,hi,hm,_,_⟩ := relabel hn e
  obtain ⟨u,hu,hu'⟩ := redirect hn e f h ι hi hm hf hh hd
  let v := fun i : Fin n => g (ι i)
  let W := fun (i : Fin n) (d : Die (n+2)) => ι i ∈ d.val
  have hv : Valid W v :=
    ⟨fun i x y he => hg.1 (ι i) x y he,fun i x => hg.2.1 (ι i) x,fun i => hg.2.2 (ι i)⟩
  have he (i) : ¬ W i e := (hm _).mp ⟨i,rfl⟩
  let w := fun i x => v i (tie x f h)
  let R := fun (i : Fin n) (d : Die (n+2)) => i ∈ (u d).val
  have hl : Local R w := by
    intro i x y heq
    apply hv.1 i
    intro d hd'
    have hu' := hu i d hd'
    by_cases hde : d = h
    · simp only [if_pos hde] at hu'
      simp [tie,hde,heq f hu']
    · simp only [if_neg hde] at hu'
      simp [tie,hde,heq d hu']
  obtain ⟨a,q,ha,hq,h₁,h₂⟩ := bundle_binary (W := incidence n) u
    (fun _ _ h => h) w hl (fun i x => hv.2.1 i _) hp
  have ht : p e * p h ≤ 1 :=
    (mul_le_of_le_one_right (show 0 ≤ p e from hp.1 e) (show p h ≤ 1 from hp.2 h)).trans (hp.2 e)
  have ht' : 0 ≤ p e * p h := mul_nonneg (hp.1 e) (hp.1 h)
  refine ⟨binaryHeads q a,binaryTails q a,p e * p h,
    ⟨q,a,fun i => ⟨hq.1 i,hq.2 i⟩,ha.1,ha.2.1,ha.2.2,rfl,rfl⟩,⟨ht',ht⟩,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ ht')
    refine heads_bound hv hp e f h hef heh hfh he hxy (fun x => ∏ i, g i x) ?_
    intro x
    rcases prod_pure (fun i => hg.2.1 i x) with hx|hx
    · rw [hx]
      split_ifs
      · exact prod_nonneg (fun i _ => (hv.2.1.bounded i x).1)
      · exact le_rfl
    · have h' := all_of_prod (fun i => hg.2.1 i x) hx
      rw [hx,if_pos (hs.1 x h'),prod_eq_one (fun i _ => h' (ι i))]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr ht))
    refine tails_bound hv hp e f h hef heh hfh he hu' hxy (fun x => ∏ i, (1-g i x)) ?_
    intro x
    rcases prod_pure (pure_compl (fun i => hg.2.1 i x)) with hx|hx
    · rw [hx]
      split_ifs
      · exact prod_nonneg (fun i _ => sub_nonneg.mpr (hv.2.1.bounded i x).2)
      · exact le_rfl
    · have h' := all_of_prod (pure_compl (fun i => hg.2.1 i x)) hx
      have h'' (i) : g i x = 0 := by linarith only [h' i]
      rw [hx,if_pos (hs.2 x h''),prod_eq_one (fun i _ => h' (ι i))]

theorem remove_path (hn : 2 ≤ n) (p : Die (n+2) → ℝ)
    (g : Gate (Fin (n+2)) (Die (n+2))) (hp : box p) (hg : Valid (incidence _) g)
    (e f h : Die (n+2)) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (hf : (e.val ∩ f.val).Nonempty) (hh : (e.val ∩ h.val).Nonempty)
    (hd : Disjoint f.val h.val) (hs : Series g e f h) : Removable p g := by
  rcases le_total (p f) (p h) with hu|hu
  · exact remove_series hn p g hp hg e f h hef heh hfh hf hh hd hu hs
  · refine remove_series hn p g hp hg e h f heh hef hfh.symm hh hf hd.symm hu ⟨?_,?_⟩
    · intro x hx
      exact ⟨(hs.1 x hx).1,(hs.1 x hx).2.symm⟩
    · intro x hx
      exact (hs.2 x hx).imp_right And.symm

end
end DiceChain

/-! Complement every input and output to exchange the two unanimous outcomes. -/
namespace DiceFlip
open DiceChord DiceOpt DiceSort DiceGlobal DiceConnect
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators
noncomputable section
variable {I E : Type}

private def flip (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

lemma flip_flip (x : Fin 2) : flip (flip x) = x := by
  fin_cases x <;> decide

lemma flip_anti : Antitone flip := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private def invert (g : Gate I E) : Gate I E :=
  fun i x => 1 - g i (fun e => flip (x e))

private def q (p : E → ℝ) : E → ℝ := fun e => 1 - p e

lemma box_q {p : E → ℝ} (hp : box p) : box (q p) :=
  ⟨fun e => sub_nonneg.mpr (hp.2 e),fun e => sub_le_self _ (hp.1 e)⟩

lemma valid_invert {V : I → E → Prop} {g : Gate I E} (hg : Valid V g) :
    Valid V (invert g) := by
  refine ⟨?_,?_,?_⟩
  · intro i x y h
    exact congrArg (fun z : ℝ => 1-z)
      (hg.1 i (fun e => flip (x e)) (fun e => flip (y e))
        (fun e he => congrArg flip (h e he)))
  · intro i x
    rcases hg.2.1 i (fun e => flip (x e)) with h|h <;> simp [invert,h]
  · intro i x y h
    have hr : (fun e => flip (y e)) ≤ (fun e => flip (x e)) :=
      fun e => flip_anti (h e)
    exact sub_le_sub_left (hg.2.2 i hr) 1

lemma coin_flip (p : ℝ) (x : Fin 2) : coin (1-p) x = coin p (flip x) := by
  fin_cases x <;> simp [coin,flip]

variable [Fintype E]

lemma weighted_flip (p : E → ℝ) (F : (E → Fin 2) → ℝ) :
    weighted (fun e => coin (q p e)) (fun x => F (fun e => flip (x e))) =
      weighted (fun e => coin (p e)) F := by
  let u : (E → Fin 2) ≃ (E → Fin 2) :=
    ⟨fun x e => flip (x e),fun x e => flip (x e),
      fun x => funext fun e => flip_flip (x e),
      fun x => funext fun e => flip_flip (x e)⟩
  unfold weighted
  simp only [q,coin_flip]
  exact Equiv.sum_comp u (fun x => (∏ e, coin (p e) (x e)) * F x)

variable [Fintype I]

lemma heads (p : E → ℝ) (g : Gate I E) :
    binaryHeads (q p) (invert g) = binaryTails p g :=
  weighted_flip p (fun x => ∏ i, (1 - g i x))

lemma tails (p : E → ℝ) (g : Gate I E) :
    binaryTails (q p) (invert g) = binaryHeads p g := by
  unfold binaryTails invert
  simp only [sub_sub_cancel]
  exact weighted_flip p (fun x => ∏ i, g i x)

lemma legal_swap {n : ℕ} {U V : ℝ} (h : legal n U V) : legal n V U := by
  obtain ⟨p,g,hp,hl,hg,hm,rfl,rfl⟩ := h
  have hb := box_q (show box p from ⟨fun e => (hp e).1,fun e => (hp e).2⟩)
  have hv := valid_invert (show Valid (DicePrivate.incidence n) g from ⟨hl,hg,hm⟩)
  exact ⟨q p,invert g,fun e => ⟨hb.1 e,hb.2 e⟩,hv.1,hv.2.1,hv.2.2,
    (heads p g).symm,(tails p g).symm⟩

theorem removable {n : ℕ} {p : Die (n+2) → ℝ} {g : Gate (Fin (n+2)) (Die (n+2))}
    (h : Removable (q p) (invert g)) : Removable p g := by
  obtain ⟨U,V,r,hL,hr,hH,hT⟩ := h
  rw [heads] at hH
  rw [tails] at hT
  exact ⟨V,U,1-r,legal_swap hL,⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩,hT,
    by simpa only [sub_sub_cancel] using hH⟩

end
end DiceFlip

/-! Freeze deterministic inputs, retaining the original payoffs on the
whole product and on both faces of any active input. -/
namespace DiceClamp
open DiceGlobal DiceOpt DiceSort DiceChord DiceDegree DicePrivate Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E]

private def pin (p : E → ℝ) (x : E → Fin 2) (e : E) : Fin 2 :=
  if Active p e then x e else if p e = 0 then 0 else 1

private def clamp (g : Gate I E) (p : E → ℝ) : Gate I E :=
  fun i x => g i (pin p x)

omit [Fintype I] [Fintype E] in
lemma valid {V : I → E → Prop} {g : Gate I E} (hg : Valid V g) (p : E → ℝ) :
    Valid V (clamp g p) := by
  refine ⟨?_,fun i x => hg.2.1 i (pin p x),?_⟩
  · intro i x y h
    apply hg.1
    intro e he
    simp only [pin,h e he]
  · intro i x y h
    apply hg.2.2 i
    intro e
    by_cases he : Active p e
    · simpa only [pin,if_pos he] using h e
    · simp [pin,he]

omit [Fintype E] in
lemma pin_eq {p : E → ℝ} (hp : box p) (x : E → Fin 2) (e : E)
    (hx : coin (p e) (x e) ≠ 0) : pin p x e = x e := by
  by_cases he : Active p e
  · exact if_pos he
  have hy : coin (p e) (pin p x e) ≠ 0 := by
    by_cases hz : p e = 0
    · simp [pin,he,hz,coin]
    · simp [pin,he,hz,coin]
  apply le_antisymm
  · by_contra hn
    exact he (active_diff hp hy hx hn)
  · by_contra hn
    exact he (active_diff hp hx hy hn)

lemma ev_pin {p : E → ℝ} (hp : box p) (F : (E → Fin 2) → ℝ) :
    ev (fun x => F (pin p x)) p = ev F p := by
  unfold ev weighted
  apply sum_congr rfl
  intro x _
  by_cases hx : possible p x
  · simp only [show pin p x = x from funext (fun e => pin_eq hp x e (hx e))]
  · unfold possible at hx
    push Not at hx
    obtain ⟨e,he⟩ := hx
    have hz : (∏ d, coin (p d) (x d)) = 0 := prod_eq_zero (mem_univ e) he
    rw [hz, zero_mul, zero_mul]

lemma heads {p : E → ℝ} (hp : box p) (g : Gate I E) :
    binaryHeads p (clamp g p) = binaryHeads p g :=
  ev_pin hp (fun x => ∏ i, g i x)

lemma tails {p : E → ℝ} (hp : box p) (g : Gate I E) :
    binaryTails p (clamp g p) = binaryTails p g :=
  ev_pin hp (fun x => ∏ i, (1-g i x))

lemma slice_pin {p : E → ℝ} (hp : box p) (F : (E → Fin 2) → ℝ)
    (e : E) (he : Active p e) (b : Fin 2) :
    DiceChord.slice (fun j => coin (p j)) e (fun x => F (pin p x)) b =
      DiceChord.slice (fun j => coin (p j)) e F b := by
  unfold DiceChord.slice
  apply sum_congr rfl
  intro r _
  let x := (Equiv.funSplitAt e (Fin 2)).symm (b,r)
  change (∏ j ∈ univ.erase e, coin (p j) (x j)) * F (pin p x) =
    (∏ j ∈ univ.erase e, coin (p j) (x j)) * F x
  by_cases hx : ∀ j, j ≠ e → coin (p j) (x j) ≠ 0
  · have h : pin p x = x := by
      funext j
      by_cases hj : j = e
      · subst j
        exact if_pos he
      · exact pin_eq hp x j (hx j hj)
    rw [h]
  · push Not at hx
    obtain ⟨j,hj,hz⟩ := hx
    have h : (∏ d ∈ univ.erase e, coin (p d) (x d)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) hz
    rw [h, zero_mul, zero_mul]

lemma head_face {p : E → ℝ} (hp : box p) (g : Gate I E) (e : E)
    (he : Active p e) (b : Fin 2) :
    head p (clamp g p) e b = head p g e b :=
  slice_pin hp (fun x => ∏ i, g i x) e he b

lemma tail_face {p : E → ℝ} (hp : box p) (g : Gate I E) (e : E)
    (he : Active p e) (b : Fin 2) :
    tail p (clamp g p) e b = tail p g e b :=
  slice_pin hp (fun x => ∏ i, (1-g i x)) e he b

variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

theorem noCommon (hp : box p) (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g)
    (h : NoCommon n p g) : NoCommon n p (clamp g p) := by
  intro e
  by_cases he : Active p e
  · rw [head_face hp g e he, tail_face hp g e he]
    exact h e
  by_cases hz : p e = 0
  · left
    have hh : binaryHeads p (clamp g p) = head p (clamp g p) e 0 := by
      simpa [hz] using head_line p (clamp g p) e 0
    rw [← hh, heads hp g]
    exact ha
  · right
    have hp' : 0 < p e := lt_of_le_of_ne (hp.1 e) (Ne.symm hz)
    have ho : p e = 1 :=
      le_antisymm (hp.2 e) (le_of_not_gt fun hlt => he ⟨hp',hlt⟩)
    have hh : binaryTails p (clamp g p) = tail p (clamp g p) e 1 := by
      simpa [ho] using tail_line p (clamp g p) e 1
    rw [← hh, tails hp g]
    exact hb

theorem on_star (hg : Valid (incidence n) g) (i : Fin n) (x y : Die n → Fin 2)
    (h : ∀ d ∈ DiceDegree.star p i, x d = y d) : clamp g p i x = clamp g p i y := by
  apply hg.1
  intro d hd
  by_cases ha : Active p d
  · have hm : d ∈ DiceDegree.star p i :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ d,ha⟩,hd⟩
    simpa only [pin,if_pos ha] using h d hm
  · simp [pin,ha]

end
end DiceClamp
namespace DicePaths
open DiceDegree Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical

variable {n : ℕ}

private def Path (p : Die n → ℝ) : Prop :=
  ∃ (i j : Fin n) (e f h : Die n), i ≠ j ∧ e.val = {i,j} ∧
    DiceDegree.star p i = {e,f} ∧ DiceDegree.star p j = {e,h} ∧ e ≠ f ∧ e ≠ h ∧ f ≠ h ∧
    Disjoint f.val h.val

private def Triangle (p : Die n → ℝ) (i j k : Fin n) : Prop :=
  ∃ e f h : Die n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ e.val = {i,j} ∧
    f.val = {i,k} ∧ h.val = {j,k} ∧ DiceDegree.star p i = {e,f} ∧
    DiceDegree.star p j = {e,h} ∧ DiceDegree.star p k = {f,h}

lemma pair_at {α : Type} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    {x : α} (hx : x ∈ s) : ∃ y, x ≠ y ∧ s = {x,y} := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hs
  rw [he] at hx ⊢
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,hab,rfl⟩
  · refine ⟨a,hab.symm,?_⟩
    ext z
    simp only [mem_insert, mem_singleton, or_comm]

lemma pair_from_two {α : Type} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    {x y : α} (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x,y} := by
  obtain ⟨z,_,he⟩ := pair_at hs hx
  rw [he] at hy ⊢
  have hyz : y = z := mem_singleton.mp ((mem_insert.mp hy).resolve_left hxy.symm)
  rw [hyz]

/-- In a degree-two support graph, any chosen vertex belongs to an
isolated triangle unless there is a path with two disjoint end edges. -/
theorem classify_at {p : Die n → ℝ} (hd : ∀ i, (DiceDegree.star p i).card = 2)
    (i : Fin n) : Path p ∨ ∃ j k, Triangle p i j k := by
  obtain ⟨e,f,hef,hsi⟩ := card_eq_two.mp (hd i)
  have hei : e ∈ DiceDegree.star p i := by rw [hsi]; simp
  have hfi : f ∈ DiceDegree.star p i := by rw [hsi]; simp
  have hie : i ∈ e.val := (mem_filter.mp hei).2
  have hif : i ∈ f.val := (mem_filter.mp hfi).2
  obtain ⟨j,hij,he⟩ := pair_at e.property hie
  have hje : j ∈ e.val := by rw [he]; simp
  have hej : e ∈ DiceDegree.star p j := mem_filter.mpr ⟨(mem_filter.mp hei).1,hje⟩
  obtain ⟨h,heh,hsj⟩ := pair_at (hd j) hej
  have hhj : h ∈ DiceDegree.star p j := by rw [hsj]; simp
  have hjh : j ∈ h.val := (mem_filter.mp hhj).2
  have hjf : j ∉ f.val := fun hj =>
    hef (Subtype.ext (he.trans (pair_from_two f.property hij hif hj).symm))
  have hih : i ∉ h.val := fun hi =>
    heh (Subtype.ext (he.trans (pair_from_two h.property hij hi hjh).symm))
  have hfh : f ≠ h := by
    intro hh
    exact hih (hh ▸ hif)
  by_cases hdis : Disjoint f.val h.val
  · exact Or.inl ⟨i,j,e,f,h,hij,he,hsi,hsj,hef,heh,hfh,hdis⟩
  have hex : ∃ k, k ∈ f.val ∧ k ∈ h.val := by
    by_contra hnone
    apply hdis
    exact Finset.disjoint_left.mpr fun k hk hk' => hnone ⟨k,hk,hk'⟩
  obtain ⟨k,hkf,hkh⟩ := hex
  have hik : i ≠ k := by intro heq; exact hih (heq.symm ▸ hkh)
  have hjk : j ≠ k := by intro heq; exact hjf (heq.symm ▸ hkf)
  have hfk : f ∈ DiceDegree.star p k := mem_filter.mpr ⟨(mem_filter.mp hfi).1,hkf⟩
  have hhk : h ∈ DiceDegree.star p k := mem_filter.mpr ⟨(mem_filter.mp hhj).1,hkh⟩
  exact Or.inr ⟨j,k,e,f,h,hij,hik,hjk,he,
    pair_from_two f.property hik hif hkf, pair_from_two h.property hjk hjh hkh,
    hsi,hsj,pair_from_two (hd k) hfh hfk hhk⟩

theorem classify (hn : 5 ≤ n) {p : Die n → ℝ} (hd : ∀ i, (DiceDegree.star p i).card = 2) :
    Path p ∨ ∃ i j k, Triangle p i j k := by
  let i : Fin n := ⟨0, by omega⟩
  rcases classify_at hd i with hp|⟨j,k,ht⟩
  · exact Or.inl hp
  · exact Or.inr ⟨i,j,k,ht⟩

lemma triangle_closed {p : Die n → ℝ} {i j k : Fin n} (ht : Triangle p i j k)
    {x : Fin n} (hx : x ∈ ({i,j,k} : Finset (Fin n)))
    {d : Die n} (hd : d ∈ DiceDegree.star p x) : d.val ⊆ ({i,j,k} : Finset (Fin n)) := by
  obtain ⟨e,f,h,_,_,_,he,hf,hh,hsi,hsj,hsk⟩ := ht
  have hmem : d = e ∨ d = f ∨ d = h := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rw [hsi] at hd
      simp only [mem_insert, mem_singleton] at hd
      tauto
    · rw [hsj] at hd
      simp only [mem_insert, mem_singleton] at hd
      tauto
    · rw [hsk] at hd
      exact Or.inr (by simpa only [mem_insert, mem_singleton] using hd)
  intro z hz
  rcases hmem with rfl|rfl|rfl
  · rw [he] at hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    tauto
  · rw [hf] at hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    tauto
  · rw [hh] at hz
    exact mem_insert.mpr (Or.inr hz)

theorem classify_two (hn : 5 ≤ n) {p : Die n → ℝ} (hd : ∀ i, (DiceDegree.star p i).card = 2) :
    Path p ∨ ∃ i j k x y z, Triangle p i j k ∧ Triangle p x y z ∧
      Disjoint ({i,j,k} : Finset (Fin n)) {x,y,z} := by
  rcases classify hn hd with hp|⟨i,j,k,ht⟩
  · exact Or.inl hp
  have hc : ({i,j,k} : Finset (Fin n)).card = 3 := by
    obtain ⟨_,_,_,hij,hik,hjk,_⟩ := ht
    simp [hij,hik,hjk]
  have hex : ∃ x : Fin n, x ∉ ({i,j,k} : Finset (Fin n)) := by
    by_contra! hall
    have hs : (univ : Finset (Fin n)) ⊆ {i,j,k} := fun x _ => hall x
    have hle := card_le_card hs
    rw [card_univ, Fintype.card_fin, hc] at hle
    omega
  obtain ⟨x,hx⟩ := hex
  rcases classify_at hd x with hp|⟨y,z,ht'⟩
  · exact Or.inl hp
  refine Or.inr ⟨i,j,k,x,y,z,ht,ht',?_⟩
  obtain ⟨e,f,h,_,_,_,he,hf,_,_,hsy,hsz⟩ := ht'
  have hy : y ∉ ({i,j,k} : Finset (Fin n)) := by
    intro hy'
    have hey : e ∈ DiceDegree.star p y := by rw [hsy]; simp
    exact hx (triangle_closed ht hy' hey (by rw [he]; simp))
  have hz : z ∉ ({i,j,k} : Finset (Fin n)) := by
    intro hz'
    have hfz : f ∈ DiceDegree.star p z := by rw [hsz]; simp
    exact hx (triangle_closed ht hz' hfz (by rw [hf]; simp))
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  simp only [mem_insert, mem_singleton] at hv'
  rcases hv' with rfl|rfl|rfl
  · exact hx hv
  · exact hy hv
  · exact hz hv

end DicePaths

namespace DiceStrip
open DiceOpt DiceSort DiceDegree DicePrivate DiceGlobal DiceChain DicePaths
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

private def Win (g : Gate (Fin n) (Die n)) (t : ℝ) (x : Die n → Fin 2) := ∀ i, g i x = t

private def crossing (g : Gate (Fin n) (Die n)) (e : Die n) :=
  (∃ x, Win g 1 x ∧ x e = 0) ∨ (∃ x, Win g 0 x ∧ x e = 1)

lemma crosses (hg : Pure g) (h : NoCommon n p g) (e : Die n) : crossing g e := by
  rcases h e with h'|h'
  · obtain ⟨x,he,_,hx⟩ := atom_face p (fun x => ∏ i, g i x) e 0 h'
    exact Or.inl ⟨x,fun i => (hg i x).resolve_left
      (fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)),he⟩
  · obtain ⟨x,he,_,hx⟩ := atom_face p (fun x => ∏ i, (1-g i x)) e 1 h'
    exact Or.inr ⟨x,fun i => (hg i x).resolve_right
      (fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm))),he⟩

private def conflict (g : Gate (Fin n) (Die n)) (e f : Die n) :=
  ∀ x y, Win g 1 x → Win g 0 y → x e ≤ y e → x f ≤ y f → False

lemma conflict_star (hg : Valid (incidence n) g) {i : Fin n} {e f : Die n}
    (h : DiceDegree.star p i = {e,f}) : conflict (DiceClamp.clamp g p) e f := by
  intro x y hx hy he hf
  have heq : DiceClamp.clamp g p i x = DiceClamp.clamp g p i (x ⊓ y) := by
    apply DiceClamp.on_star hg
    intro d hd
    rw [h,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact (inf_eq_left.mpr he).symm
    · exact (inf_eq_left.mpr hf).symm
  have hh := (DiceClamp.valid hg p).2.2 i (show x ⊓ y ≤ y from inf_le_right)
  rw [← heq,hx i,hy i] at hh
  norm_num at hh

lemma same_orientation {e f : Die n}
    (hc : conflict g e f) (hf : crossing g f)
    (he : ∃ y, Win g 0 y ∧ y e = 1) (hw : ∃ x, Win g 1 x) :
    (∀ x, Win g 1 x → x e = 1 ∧ x f = 1) ∧
    (∀ y, Win g 0 y → y e = 0 ∨ y f = 0) := by
  have topB : ∀ a : Fin 2, a ≤ 1 := by decide
  have hn : ∀ a b : Fin 2, ¬ a ≤ b → a = 1 := by decide
  obtain ⟨y,hy,he'⟩ := he
  have ht (x) (hx : Win g 1 x) : x f = 1 :=
    hn _ _ (hc x y hx hy (by rw [he']; exact topB _))
  rcases hf with ⟨x,hx,hf⟩|⟨z,hz,hz'⟩
  · exact absurd ((ht x hx).symm.trans hf) (by decide)
  constructor
  · intro x hx
    exact ⟨hn _ _ (fun h => hc x z hx hz h (by rw [hz']; exact topB _)),ht x hx⟩
  · intro t ht'
    by_contra! h
    obtain ⟨x,hx⟩ := hw
    have h₁ : ∀ a b : Fin 2, b ≠ 0 → a ≤ b := by decide
    exact hc x t hx ht' (h₁ _ _ h.1) (h₁ _ _ h.2)

open DiceFlip

private def opp (x : Die n → Fin 2) : Die n → Fin 2 := fun d => flip (x d)

lemma win_opp {x : Die n → Fin 2} {v : ℝ} (hw : Win g v x) :
    Win (invert g) (1-v) (opp x) := by
  intro i
  simp only [invert,opp,DiceFlip.flip_flip,hw i]

lemma cross_invert {e : Die n} (h : crossing g e) : crossing (invert g) e := by
  rcases h with ⟨x,hx,he⟩ | ⟨x,hx,he⟩
  · exact Or.inr ⟨opp x,by simpa using win_opp hx,by simp [opp,he,DiceFlip.flip]⟩
  · exact Or.inl ⟨opp x,by simpa using win_opp hx,by simp [opp,he,DiceFlip.flip]⟩

lemma conflict_invert {e f : Die n} (h : conflict g e f) :
    conflict (invert g) e f := by
  intro x y hx hy he hf
  have ha : Win g 1 (opp y) := by
    intro i
    have hh : 1-g i (opp y) = 0 := hy i
    linarith
  have hb : Win g 0 (opp x) := by
    intro i
    have hh : 1-g i (opp x) = 1 := hx i
    linarith
  exact h _ _ ha hb (flip_anti he) (flip_anti hf)

lemma heads_exist (hg : Pure g) (h : 0 < binaryHeads p g) : ∃ x, Win g 1 x := by
  obtain ⟨x,_,hx⟩ := atoms p (fun x => ∏ i, g i x) h
  exact ⟨x,fun i => (hg i x).resolve_left
    (fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) hi))⟩

lemma series_of_conflict {e f h : Die n}
    (h₁ : conflict g e f) (h₂ : conflict g e h) (h₃ : crossing g f) (h₄ : crossing g h)
    (he : ∃ y, Win g 0 y ∧ y e = 1) (hw : ∃ x, Win g 1 x) : Series g e f h := by
  obtain ⟨hu,hv⟩ := same_orientation h₁ h₃ he hw
  obtain ⟨hu',hv'⟩ := same_orientation h₂ h₄ he hw
  constructor
  · intro x hx
    exact ⟨(hu x hx).1,(hu x hx).2,(hu' x hx).2⟩
  · intro x hx
    exact or_iff_not_imp_left.mpr (fun hh =>
      ⟨(hv x hx).resolve_left hh,(hv' x hx).resolve_left hh⟩)

theorem remove_adjacent (hn : 2 ≤ n) {p : Die (n+2) → ℝ}
    {g : Gate (Fin (n+2)) (Die (n+2))} (hp : box p) (hg : Valid (incidence _) g)
    (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g)
    (hnc : NoCommon _ p g) (hpath : DicePaths.Path p) : Removable p g := by
  obtain ⟨i,j,e,f,h,_,he,hsi,hsj,hef,heh,hfh,hd⟩ := hpath
  have hif : (e.val ∩ f.val).Nonempty := by
    have hm : f ∈ DiceDegree.star p i := by rw [hsi]; simp
    exact ⟨i,Finset.mem_inter.mpr ⟨by simp [he],(Finset.mem_filter.mp hm).2⟩⟩
  have hjh : (e.val ∩ h.val).Nonempty := by
    have hm : h ∈ DiceDegree.star p j := by rw [hsj]; simp
    exact ⟨j,Finset.mem_inter.mpr ⟨by simp [he],(Finset.mem_filter.mp hm).2⟩⟩
  let c := DiceClamp.clamp g p
  have hc : Valid (incidence _) c := DiceClamp.valid hg p
  have h₁ := conflict_star hg hsi
  have h₂ := conflict_star hg hsj
  have ht := crosses hc.2.1 (DiceClamp.noCommon hp ha hb hnc)
  have heq : Removable p c = Removable p g := by
    unfold Removable c
    rw [DiceClamp.heads hp g,DiceClamp.tails hp g]
  rw [← heq]
  rcases ht e with ⟨x,hx,hxe⟩|he'
  · apply DiceFlip.removable
    apply remove_path hn _ _ (box_q hp) (valid_invert hc) e f h hef heh hfh hif hjh hd
    have hh : 0 < binaryHeads (q p) (invert c) := by
      rw [DiceFlip.heads,DiceClamp.tails hp g]
      exact hb
    refine series_of_conflict (conflict_invert h₁) (conflict_invert h₂)
      (cross_invert (ht f)) (cross_invert (ht h)) ?_ (heads_exist (valid_invert hc).2.1 hh)
    exact ⟨opp x,by simpa using win_opp hx,by simp [opp,hxe,DiceFlip.flip]⟩
  · apply remove_path hn _ _ hp hc e f h hef heh hfh hif hjh hd
    have hh : 0 < binaryHeads p c := by rw [DiceClamp.heads hp g]; exact ha
    exact series_of_conflict h₁ h₂ (ht f) (ht h) he' (heads_exist hc.2.1 hh)

end
end DiceStrip

/-! Unanimity among any subset of players, leaving the original dice in place. -/
namespace DicePart
open DiceGlobal DicePrivate DiceChord DiceSort Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

private def prob {n : ℕ} (p : Die n → ℝ) (g : Gate (Fin n) (Die n))
    (s : Finset (Fin n)) (b : Fin 2) :=
  DiceOpt.ev (fun x => ∏ i ∈ s, if b = 1 then g i x else (1-g i x)) p

variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

lemma weight_nonneg (hp : DiceOpt.box p) (e : Die n) (a : Fin 2) :
    0 ≤ coin (p e) a := by
  unfold coin
  split
  · exact sub_nonneg.mpr (hp.2 e)
  · exact hp.1 e

theorem nonneg (hp : DiceOpt.box p) (hg : Valid (incidence n) g)
    (s : Finset (Fin n)) (b : Fin 2) : 0 ≤ prob p g s b := by
  unfold prob DiceOpt.ev
  apply DiceFinner.weighted_nonneg _ (weight_nonneg hp)
  intro x
  apply prod_nonneg
  intro i _
  split
  · exact (hg.2.1.bounded i x).1
  · exact sub_nonneg.mpr (hg.2.1.bounded i x).2

theorem bound (hp : DiceOpt.box p) (hg : Valid (incidence n) g)
    (s : Finset (Fin n)) : 2^s.card * prob p g s 1 * prob p g s 0 ≤ 1 := by
  let ι : ↥s → Fin n := fun i => i.val
  have hi : Function.Injective ι := fun _ _ h => Subtype.ext h
  let V := fun (i : ↥s) (e : Die n) => incidence n (ι i) e
  let f : Gate (↥s) (Die n) := fun i x => g (ι i) x
  have hv : DiceFinner.ReadTwice V := by
    intro e
    let a := univ.filter (fun i : ↥s => V i e)
    have hsub : a.image ι ⊆ e.val := by
      intro j hj
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hi').2
    calc
      a.card = (a.image ι).card := (card_image_of_injective _ hi).symm
      _ ≤ e.val.card := card_le_card hsub
      _ = 2 := e.property
  have hl : Observable V f := fun i x y h => hg.1 (ι i) x y h
  have hf : Pure f := fun i x => hg.2.1 (ι i) x
  have hn (e : Die n) : ∑ a, coin (p e) a = 1 := by
    simp [Fin.sum_univ_two,coin]
  have h := DiceFinner.pure_bound (fun e => coin (p e)) (weight_nonneg hp) hn hv f hl hf
  rw [Fintype.card_coe] at h
  have him : univ.image ι = s := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact i.property
    · intro hj
      exact mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,rfl⟩
  have hprod (v : Fin n → ℝ) : (∏ i, v (ι i)) = ∏ j ∈ s, v j := by
    calc
      (∏ i, v (ι i)) = ∏ j ∈ univ.image ι, v j := by rw [prod_image hi.injOn]
      _ = ∏ j ∈ s, v j := by rw [him]
  have h₁ : prob p g s 1 = weighted (fun e => coin (p e)) (fun x => ∏ i, f i x) := by
    unfold prob DiceOpt.ev
    apply congrArg (weighted (fun e => coin (p e)))
    funext x
    simp only [if_pos (rfl : (1 : Fin 2) = 1)]
    exact (hprod (fun j => g j x)).symm
  have h₀ : prob p g s 0 = weighted (fun e => coin (p e)) (fun x => ∏ i, (1-f i x)) := by
    unfold prob DiceOpt.ev
    apply congrArg (weighted (fun e => coin (p e)))
    funext x
    simp only [if_neg (by decide : (0 : Fin 2) ≠ 1)]
    exact (hprod (fun j => 1-g j x)).symm
  rw [h₁,h₀]
  exact h

end
end DicePart
namespace DicePart
open DiceOpt DiceResample Finset
open scoped Classical BigOperators

/-- Split a product into the factors reading one triangle of bits and
the remaining factors, which are unchanged by resampling that triangle. -/
theorem factor {I E : Type} [Fintype E] [DecidableEq I]
    (S U : Finset I) (hSU : Disjoint S U)
    (F : I → (E → Fin 2) → ℝ) (p : E → ℝ)
    (e f h : E) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (hS : ∀ i ∈ S, ∀ x y : E → Fin 2,
      x e = y e → x f = y f → x h = y h → F i x = F i y)
    (hU : ∀ i ∈ U, ∀ x y : E → Fin 2,
      (∀ d, d ≠ e → d ≠ f → d ≠ h → x d = y d) → F i x = F i y) :
    ev (fun x => ∏ i ∈ S ∪ U, F i x) p =
      DiceTriangle.sum3 (p e) (p f) (p h)
        (fun a b c => ∏ i ∈ S, F i (put 0 e f h a b c)) *
      ev (fun x => ∏ i ∈ U, F i x) p := by
  have hp (x : E → Fin 2) (a b c : Fin 2) :
      (∏ i ∈ S ∪ U, F i (put x e f h a b c)) =
        (∏ i ∈ S, F i (put 0 e f h a b c)) * ∏ i ∈ U, F i x := by
    rw [prod_union hSU]
    apply congrArg₂ (· * ·)
    · refine prod_congr rfl fun i hi => ?_
      apply hS i hi
      · simp [put]
      · simp [put,hef.symm]
      · simp [put,heh.symm,hfh.symm]
    · refine prod_congr rfl fun i hi => ?_
      apply hU i hi
      intro d hde hdf hdh
      simp [put,hde,hdf,hdh]
  have hs (x : E → Fin 2) :
      DiceTriangle.sum3 (p e) (p f) (p h)
        (fun a b c => ∏ i ∈ S ∪ U, F i (put x e f h a b c)) =
      DiceTriangle.sum3 (p e) (p f) (p h)
        (fun a b c => ∏ i ∈ S, F i (put 0 e f h a b c)) *
        ∏ i ∈ U, F i x := by
    simp only [DiceTriangle.sum3, hp, sum_mul, mul_assoc]
  rw [resample p e f h hef heh hfh (fun x => ∏ i ∈ S ∪ U, F i x)]
  simp_rw [hs]
  unfold ev DiceChord.weighted
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact mul_left_comm _ _ _

end DicePart

/-! A bound on the normalized product of the two triangle payoffs. -/
namespace DiceTriangle
open Finset
open scoped Classical
noncomputable section

lemma chance_nonneg {p q r : ℝ} {A : Event} (hp : Valid p) (hq : Valid q) (hr : Valid r) :
    0 ≤ chance p q r A := by
  unfold chance sum3
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
  apply mul_nonneg (mul_nonneg (mul_nonneg (hp.coin_nonneg x) (hq.coin_nonneg y))
    (hr.coin_nonneg z))
  dsimp only
  split <;> norm_num

lemma product_cap {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    8 * (1-a)^3 * (3*a^2-2*a^3) ≤ (3 : ℝ)/4 := by
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have h₁ : a*(1-a)^2 ≤ 4/27 := by
    have h := mul_nonneg (show 0 ≤ 4/3-a by linarith only [hb]) (sq_nonneg (a-1/3))
    linarith only [h]
  have h₂ : a*(1-a)*(3-2*a) ≤ 5/8 := by
    have h := mul_nonneg hb (sq_nonneg (a-1/2))
    linarith only [h,sq_nonneg (a-1/4)]
  have h₃ : 0 ≤ a*(1-a)*(3-2*a) :=
    mul_nonneg (mul_nonneg ha.1 hb) (by linarith only [hb])
  calc
    8 * (1-a)^3 * (3*a^2-2*a^3) = 8 * ((a*(1-a)^2) * (a*(1-a)*(3-2*a))) := by ring
    _ ≤ 8 * ((4 : ℝ)/27 * (5/8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ h₃ (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

lemma Dominates.cap {P Q : ℝ} (h : Dominates P Q) (hq : 0 ≤ Q) :
    8 * P * Q ≤ (3 : ℝ)/4 := by
  obtain ⟨a,ha,hP,hQ⟩ := h
  refine le_trans ?_ (product_cap ha)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hQ hq
    (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr ha.2) _))

theorem cap {p q r : ℝ} {A B : Event} (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (h : Separated A B) (htop : ∀ x y z, A x y z → A 1 1 1)
    (hbot : ∀ x y z, B x y z → B 0 0 0) :
    8 * chance p q r A * chance p q r B ≤ (3 : ℝ)/4 := by
  rcases frontier hp hq hr h htop hbot with hf|hf
  · exact hf.cap (chance_nonneg hp hq hr)
  · rw [mul_right_comm]
    exact hf.cap (chance_nonneg hp hq hr)

end
end DiceTriangle

namespace DicePart
open DiceResample DiceChain DicePaths DiceGlobal DiceSort DiceOpt DicePrivate Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

private def score (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) (S : Finset (Fin n)) :=
  2^S.card * prob p g S 1 * prob p g S 0

lemma score_nonneg (hp : box p) (hg : Valid (incidence n) g) (S : Finset (Fin n)) :
    0 ≤ score p g S := mul_nonneg (mul_nonneg (by positivity)
      (nonneg hp hg S 1)) (nonneg hp hg S 0)

lemma tri_split {i j k : Fin n} (ht : Triangle p i j k)
    (hg : Valid (incidence n) g) (hp : box p)
    (U : Finset (Fin n)) (hd : Disjoint ({i,j,k} : Finset (Fin n)) U) :
    score p (DiceClamp.clamp g p) ({i,j,k} ∪ U) ≤
      (3:ℝ)/4 * score p (DiceClamp.clamp g p) U := by
  let S := ({i,j,k} : Finset (Fin n))
  obtain ⟨e,f,h,hij,hik,hjk,he,hf,hh,hsi,hsj,hsk⟩ := ht
  have hef : e ≠ f := by
    intro heq
    have hx : j ∈ f.val := by rw [← heq,he]; simp
    simp [hf,hij.symm,hjk] at hx
  have heh : e ≠ h := by
    intro heq
    have hx : i ∈ h.val := by rw [← heq,he]; simp
    simp [hh,hij,hik] at hx
  have hfh : f ≠ h := by
    intro heq
    have hx : i ∈ h.val := by rw [← heq,hf]; simp
    simp [hh,hij,hik] at hx
  let v := DiceClamp.clamp g p
  have hv : Valid (incidence _) v := DiceClamp.valid hg p
  let X := fun a b c : Fin 2 => put 0 e f h a b c
  let A := fun (t : Fin 2) (a b c : Fin 2) => ∀ l ∈ S, v l (X a b c) = (t.val : ℝ)
  have hS (l) (hl : l ∈ S) (x y : Die n → Fin 2)
      (h₁ : x e = y e) (h₂ : x f = y f) (h₃ : x h = y h) : v l x = v l y := by
    apply DiceClamp.on_star hg
    intro d hd'
    simp only [S,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · rw [hsi,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl <;> assumption
    · rw [hsj,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl <;> assumption
    · rw [hsk,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl <;> assumption
  have hU (l) (hl : l ∈ U) (x y : Die n → Fin 2)
      (hxy : ∀ d, d ≠ e → d ≠ f → d ≠ h → x d = y d) : v l x = v l y := by
    have hnl : l ∉ S := fun h' => disjoint_left.mp hd h' hl
    simp only [S,mem_insert,mem_singleton,not_or] at hnl
    apply hv.1 l
    intro d hmem
    unfold incidence at hmem
    apply hxy d
    · rintro rfl; simp [he,hnl.1,hnl.2.1] at hmem
    · rintro rfl; simp [hf,hnl.1,hnl.2.2] at hmem
    · rintro rfl; simp [hh,hnl.2.1,hnl.2.2] at hmem

  have sep : DiceTriangle.Separated (A 1) (A 0) := by
    intro a b c x y z ha hb
    have hsep (l) (hl : l ∈ S) (heq : v l (X a b c) = v l (X x y z)) : False := by
      rw [ha l hl,hb l hl] at heq
      norm_num at heq
    have hst (l) (hl : l ∈ S) :
        ¬ (∀ d ∈ DiceDegree.star p l, X a b c d = X x y z d) :=
      fun h' => hsep l hl (DiceClamp.on_star hg _ _ _ h')
    obtain ⟨ha₁,ha₂,ha₃⟩ := put_at (0 : Die n → Fin 2) e f h hef heh hfh a b c
    obtain ⟨hx₁,hx₂,hx₃⟩ := put_at (0 : Die n → Fin 2) e f h hef heh hfh x y z
    refine ⟨?_,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      apply hst i (by simp [S])
      intro d hd'
      rw [hsi,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl <;> simp only [X,ha₁,ha₂,hx₁,hx₂]
    · rintro ⟨rfl,rfl⟩
      apply hst k (by simp [S])
      intro d hd'
      rw [hsk,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl <;> simp only [X,ha₂,ha₃,hx₂,hx₃]
    · rintro ⟨rfl,rfl⟩
      apply hst j (by simp [S])
      intro d hd'
      rw [hsj,mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl <;> simp only [X,ha₁,ha₃,hx₁,hx₃]
  have ht' (a b c) (ha : A 1 a b c) : A 1 1 1 1 := by
    intro l hl
    have hm : X a b c ≤ X 1 1 1 := by
      intro d
      simp only [X,put]
      split_ifs <;> first | exact le_rfl | exact (by decide : ∀ t : Fin 2, t ≤ 1) _
    have hh' := (ha l hl).symm.le.trans (hv.2.2 l hm)
    exact le_antisymm (by simpa using (hv.2.1.bounded l (X 1 1 1)).2) hh'
  have hb' (a b c) (hb : A 0 a b c) : A 0 0 0 0 := by
    intro l hl
    have hm : X 0 0 0 ≤ X a b c := by
      intro d
      simp only [X,put]
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _
    exact le_antisymm ((hv.2.2 l hm).trans (hb l hl).le)
      (by simpa using (hv.2.1.bounded l (X 0 0 0)).1)
  have hp' (d) : DiceTriangle.Valid (p d) := ⟨hp.1 d,hp.2 d⟩
  have hcap := DiceTriangle.cap (hp' e) (hp' f) (hp' h) sep ht' hb'
  have hpr (t : Fin 2) :
      prob p v (S ∪ U) t = DiceTriangle.chance (p e) (p f) (p h) (A t) * prob p v U t := by
    let F := fun i x => if t = 1 then v i x else 1-v i x
    have hs' (l) (hl : l ∈ S) (x y : Die n → Fin 2)
        (h₁ : x e = y e) (h₂ : x f = y f) (h₃ : x h = y h) : F l x = F l y := by
      simp only [F,hS l hl x y h₁ h₂ h₃]
    have hu' (l) (hl : l ∈ U) (x y : Die n → Fin 2)
        (hxy : ∀ d, d ≠ e → d ≠ f → d ≠ h → x d = y d) : F l x = F l y := by
      simp only [F,hU l hl x y hxy]
    refine (factor S U hd F p e f h hef heh hfh hs' hu').trans ?_
    apply congrArg (fun r => r * prob p v U t)
    apply congrArg (DiceTriangle.sum3 (p e) (p f) (p h))
    funext a b c
    change (∏ l ∈ S, F l (X a b c)) = @ite ℝ (A t a b c) (Classical.propDecidable _) 1 0
    split_ifs with ht
    · apply prod_eq_one
      intro l hl
      have heq := ht l hl
      fin_cases t <;> simp [F,heq]
    · unfold A at ht
      push Not at ht
      obtain ⟨l,hl,hn⟩ := ht
      apply prod_eq_zero hl
      rcases hv.2.1 l (X a b c) with hz|hz <;> fin_cases t <;> simp [F,hz] at hn ⊢
  have hc : S.card = 3 := by simp [S,hij,hik,hjk]
  change score p v (S ∪ U) ≤ 3/4 * score p v U
  unfold score
  rw [hpr,hpr,card_union_of_disjoint hd,hc,pow_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcap (score_nonneg hp hv U))
  ring

lemma score_whole (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) :
    score p g univ = 2^n * binaryHeads p g * binaryTails p g := by
  simp [score,prob,ev,binaryHeads,binaryTails]

open DiceStep

theorem exclude_two {i j k a b c : Fin n}
    (ht : Triangle p i j k) (ht' : Triangle p a b c)
    (hd : Disjoint ({i,j,k} : Finset (Fin n)) {a,b,c})
    (hg : Valid (incidence n) g) (hp : box p) :
    2^n * binaryHeads p g * binaryTails p g < threshold := by
  let S := ({i,j,k} : Finset (Fin n))
  let T := ({a,b,c} : Finset (Fin n))
  let U := univ \ (S ∪ T)
  have hsu : Disjoint S (T ∪ U) := by
    apply disjoint_left.mpr
    intro x hx hu
    rcases mem_union.mp hu with he|he
    · exact disjoint_left.mp hd hx he
    · exact (mem_sdiff.mp he).2 (mem_union_left _ hx)
  have htu : Disjoint T U := disjoint_left.mpr (fun x hx hu =>
    (mem_sdiff.mp hu).2 (mem_union_right _ hx))
  have hall : S ∪ (T ∪ U) = univ := by
    ext x
    simp only [U,mem_union,mem_sdiff,mem_univ]
    tauto
  let v := DiceClamp.clamp g p
  have hw : score p v U ≤ 1 := bound hp (DiceClamp.valid hg p) U
  have huv : score p v (T ∪ U) ≤ 3/4 * score p v U := tri_split ht' hg hp U htu
  have hs : score p v (S ∪ (T ∪ U)) ≤ 3/4 * score p v (T ∪ U) :=
    tri_split ht hg hp _ hsu
  rw [hall,score_whole,DiceClamp.heads hp g,DiceClamp.tails hp g] at hs
  unfold threshold
  linarith only [hw,huv,hs]

end
end DicePart

/-! Resample the coordinates selected by a predicate from a fresh binary draw. -/
namespace DiceHub
open Finset DiceChord DiceOpt
open scoped Classical BigOperators
noncomputable section
variable {E : Type}

private def mask (D : E → Prop) (x y : E → Fin 2) : E → Fin 2 :=
  fun d => if D d then y d else x d

variable [Fintype E]

lemma scale (p : E → ℝ) (f : (E → Fin 2) → ℝ) (c : ℝ) :
    ev (fun x => c * f x) p = c * ev f p := by
  unfold ev weighted
  rw [mul_sum]
  exact sum_congr rfl (fun x _ => mul_left_comm _ c (f x))

theorem resample_mask (D : E → Prop) (p : E → ℝ) (f : (E → Fin 2) → ℝ) :
    ev f p = ev (fun x => ev (fun y => f (mask D x y)) p) p := by
  let sw : ((E → Fin 2) × (E → Fin 2)) → ((E → Fin 2) × (E → Fin 2)) :=
    fun z => (mask D z.1 z.2, mask D z.2 z.1)
  have hinv : Function.Involutive sw := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : D i <;> simp [sw,mask,hi]
  let σ : ((E → Fin 2) × (E → Fin 2)) ≃ ((E → Fin 2) × (E → Fin 2)) :=
    ⟨sw,sw,hinv,hinv⟩
  let w := fun e => coin (p e)
  let ρ (x : E → Fin 2) := ∏ e, w e (x e)
  have exch (x y : E → Fin 2) : ρ (mask D x y) * ρ (mask D y x) = ρ x * ρ y := by
    unfold ρ
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : D i <;> simp [mask,hi,mul_comm]
  have hh := Equiv.sum_comp σ (fun z => ρ z.1 * ρ z.2 * f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  change (∑ x, ∑ y, ρ (mask D x y) * ρ (mask D y x) * f (mask D x y)) =
    ∑ x, ∑ y, ρ x * ρ y * f x at hh
  simp only [exch] at hh
  have hc (x : E → Fin 2) : ev (fun _ => f x) p = f x :=
    DiceFinner.weighted_const w (fun e => by simp [Fin.sum_univ_two,w,coin]) _
  calc
    ev f p = ev (fun x => ev (fun _ => f x) p) p := by simp only [hc]
    _ = _ := by
      simp only [ev,weighted,mul_sum,← mul_assoc]
      exact hh.symm

end
end DiceHub

/-! Two nonnegative local amplitudes with complementary squared masses. -/
namespace DiceHub
open Finset DiceFinner DiceChord DiceSort DiceGlobal
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E]

theorem soft (p : E → ℝ) (hp : DiceOpt.box p) {V : I → E → Prop}
    (hv : ReadTwice V) (f g : Gate I E)
    (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x)
    (hl : Local V f) (hl' : Local V g)
    (hs : ∀ i x, (f i x)^2 + (g i x)^2 = 1) :
    2^(Fintype.card I) * binaryHeads p f * binaryHeads p g ≤ 1 := by
  let w (e : E) := coin (p e)
  have hw (e : E) (a : Fin 2) : 0 ≤ w e a := by
    unfold w coin
    split
    · exact sub_nonneg.mpr (hp.2 e)
    · exact hp.1 e
  have hn (e : E) : ∑ a, w e a = 1 := by
    simp [w,Fin.sum_univ_two,coin]
  let A (i : I) := weighted w (fun x => (f i x)^2)
  let B (i : I) := weighted w (fun x => (g i x)^2)
  have ha (i : I) : 0 ≤ A i := weighted_nonneg w hw _ (fun _ => sq_nonneg _)
  have hb (i : I) : 0 ≤ B i := weighted_nonneg w hw _ (fun _ => sq_nonneg _)
  have hab (i : I) : A i + B i = 1 := by
    refine Eq.trans ?_ (weighted_const w hn 1)
    unfold A B weighted
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← mul_add, hs i x]
  have hP : (binaryHeads p f)^2 ≤ ∏ i, A i := finner w hw hn hv f hf hl
  have hQ : (binaryHeads p g)^2 ≤ ∏ i, B i := finner w hw hn hv g hg hl'
  apply le_of_sq_le_sq _ (by norm_num)
  rw [one_pow, mul_pow, mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hP hQ (sq_nonneg _)
    (prod_nonneg fun i _ => ha i)) (sq_nonneg _)).trans ?_
  rw [← prod_mul_distrib, ← pow_mul, Nat.mul_comm (Fintype.card I) 2, pow_mul]
  have ht : ((2:ℝ)^2)^(Fintype.card I) = ∏ _ : I, (2:ℝ)^2 := by simp
  rw [ht, ← prod_mul_distrib]
  apply prod_le_one
  · intro i _
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (ha i) (hb i))
  · intro i _
    have eq : (A i + B i)^2 = 1 := by rw [hab i, one_pow]
    nlinarith only [eq, sq_nonneg (A i - B i)]

lemma restrict_read_twice {n : ℕ} {V : I → Die n → Prop}
    (ι : I → Fin n) (hi : Function.Injective ι)
    (h : ∀ j d, V j d → ι j ∈ d.val) : ReadTwice V := by
  intro d
  let a := univ.filter (fun j => V j d)
  have hsub : a.image ι ⊆ d.val := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact h j d (mem_filter.mp hj).2
  calc
    a.card = (a.image ι).card := (card_image_of_injective _ hi).symm
    _ ≤ d.val.card := card_le_card hsub
    _ = 2 := d.property

theorem hero_read_twice {n : ℕ} (i : Fin n) :
    ReadTwice (fun (j : {k : Fin n // k ≠ i}) (d : Die n) => j.val ∈ d.val) :=
  restrict_read_twice (fun j : {k : Fin n // k ≠ i} => j.val)
    (fun _ _ h => Subtype.ext h) (fun _ _ h => h)

end
end DiceHub
namespace DiceHub
open DiceSort Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators

variable {n : ℕ}

private abbrev other (i : Fin n) := {k : Fin n // k ≠ i}

private def wire (i : Fin n) (j : other i) : Die n :=
  ⟨{i,j.val}, by simp [j.property.symm]⟩

lemma wire_incident (i : Fin n) (j : other i) :
    i ∈ (wire i j).val ∧ j.val ∈ (wire i j).val := by
  simp [wire]

lemma wire_inj (i : Fin n) : Function.Injective (wire i) := by
  intro j k he
  have hj := (wire_incident i j).2
  rw [he] at hj
  have hm : j.val = i ∨ j.val = k.val := by
    simpa only [wire,mem_insert,mem_singleton] using hj
  exact Subtype.ext (hm.resolve_left j.property)

lemma wire_unique (i : Fin n) (j : other i) (d : Die n)
    (hi : i ∈ d.val) (hj : j.val ∈ d.val) : d = wire i j :=
  Subtype.ext (DicePaths.pair_from_two d.property j.property.symm hi hj)

lemma others_image (i : Fin n) :
    (univ : Finset (other i)).image Subtype.val = univ.erase i := by
  ext k
  constructor
  · intro hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_erase.mpr ⟨j.property,mem_univ _⟩
  · intro hk
    exact mem_image.mpr ⟨⟨k,ne_of_mem_erase hk⟩,mem_univ _,rfl⟩

lemma others_card (i : Fin n) : Fintype.card (other i) + 1 = n := by
  have he := congrArg Finset.card (others_image i)
  have hinj : Function.Injective (fun j : other i => j.val) := Subtype.val_injective
  rw [card_image_of_injective _ hinj, card_univ, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin] at he
  have hi := i.isLt
  omega

theorem spokes_prod (i : Fin n) (p : Die n → ℝ)
    (g : DiceGlobal.Gate (Fin n) (Die n)) :
    binaryHeads p g = DiceOpt.ev (fun x => g i x * ∏ j : other i, g j.val x) p := by
  change DiceOpt.ev (fun x => ∏ j, g j x) p = _
  apply congrArg (fun G => DiceOpt.ev G p)
  funext x
  have hinj : Function.Injective (fun j : other i => j.val) := Subtype.val_injective
  rw [← mul_prod_erase univ (fun j => g j x) (mem_univ i),
      ← others_image i, prod_image hinj.injOn]

end DiceHub

namespace DiceHub
open DiceOpt DiceSort DiceGlobal DicePrivate DiceChord Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

private abbrev Bit := Fin 2
private def pick (b : Bit) (u : ℝ) := if b = 1 then u else 1-u
private def pay (b : Bit) (c : ℝ) (F : Bit → ℝ) :=
  Real.sqrt (if F 0 = F 1 then pick b (F 0) else coin c b)

lemma pick_mem (b : Bit) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    pick b x = 0 ∨ pick b x = 1 := by
  unfold pick
  rcases hx with h|h <;> split_ifs <;> simp [h]

lemma pay_sq (F : Bit → ℝ) (hf : F 0 = 0 ∨ F 0 = 1) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    (pay 1 c F)^2 + (pay 0 c F)^2 = 1 := by
  unfold pay
  by_cases h : F 0 = F 1
  · simp only [if_pos h]
    rcases hf with hf|hf <;> norm_num [pick,hf]
  · simp only [if_neg h,coin,one_ne_zero,ite_false,ite_true]
    rw [Real.sq_sqrt hc.1,Real.sq_sqrt (sub_nonneg.mpr hc.2)]
    ring

variable {J E : Type} [Fintype J] [Fintype E]

private def Cert (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) (c : J → ℝ) (b : Bit) (A : ℝ) :=
  ∀ s : Finset J, ev (fun x => if ∀ j ∈ s, x (u j) = b then pick b (f x) else 0) p ≤
    A * ∏ j ∈ s, Real.sqrt (coin (c j) b)

omit [Fintype J] [Fintype E] in
lemma conjunction (F : J → Bit → ℝ) (hf : ∀ j a, F j a = 0 ∨ F j a = 1)
    (hm : ∀ j, Monotone (F j)) (b : Bit)
    (hgood : ∀ j, F j 0 = F j 1 → pick b (F j 0) = 1) (j : J) (a : Bit) :
    pick b (F j a) = if F j 0 ≠ F j 1 then (if a=b then 1 else 0) else 1 := by
  by_cases he : F j 0 = F j 1
  · have hh : F j a = F j 0 := by fin_cases a <;> first | rfl | exact he.symm
    rw [hh,hgood j he,if_neg (not_not.mpr he)]
  · have hu := hm j (by decide : (0:Bit) ≤ 1)
    have hv : F j 1 ≤ 1 := by rcases hf j 1 with h|h <;> simp [h]
    have h₀ : F j 0 = 0 :=
      (hf j 0).resolve_right (fun hi => by linarith only [hi,hv,lt_of_le_of_ne hu he])
    have h₁ : F j 1 = 1 := (hf j 1).resolve_left (fun hi => he (h₀.trans hi.symm))
    rw [if_pos he]
    fin_cases a <;> fin_cases b <;> norm_num [pick,h₀,h₁]

lemma apply_cert {p : E → ℝ} {u : J → E} {f : (E → Bit) → ℝ} {c : J → ℝ} {b : Bit} {A : ℝ}
    (h : Cert p u f c b A) (F : J → Bit → ℝ)
    (hf : ∀ j a, F j a = 0 ∨ F j a = 1)
    (hm : ∀ j, Monotone (F j)) :
    ev (fun x => pick b (f x) * ∏ j, pick b (F j (x (u j)))) p ≤
        A * ∏ j, pay b (c j) (F j) := by
  let s := univ.filter (fun j => F j 0 ≠ F j 1)
  by_cases hg : ∀ j, F j 0 = F j 1 → pick b (F j 0) = 1
  · have hleft (x : E → Bit) :
        pick b (f x) * (∏ j, pick b (F j (x (u j)))) =
        if ∀ j ∈ s, x (u j) = b then pick b (f x) else 0 := by
      split_ifs with hx
      · rw [prod_eq_one _,mul_one]
        intro j _
        rw [conjunction F hf hm b hg]
        split_ifs with h₁ h₂
        · rfl
        · exact absurd (hx j (mem_filter.mpr ⟨mem_univ _,h₁⟩)) h₂
        · rfl
      · push Not at hx
        obtain ⟨j,hj,he⟩ := hx
        rw [prod_eq_zero (mem_univ j),mul_zero]
        rw [conjunction F hf hm b hg,if_pos (mem_filter.mp hj).2,if_neg he]
    have hright : (∏ j, pay b (c j) (F j)) = ∏ j ∈ s, Real.sqrt (coin (c j) b) := by
      unfold s
      rw [prod_filter]
      apply prod_congr rfl
      intro j _
      by_cases hj : F j 0 = F j 1
      · simp only [pay,if_pos hj,hg j hj,Real.sqrt_one,if_neg (not_not.mpr hj)]
      · simp only [pay,if_neg hj,if_pos hj]
    simp only [hleft,hright]
    exact h s
  · push Not at hg
    obtain ⟨j,hj,hg⟩ := hg
    have hz := (pick_mem b (hf j 0)).resolve_right hg
    have hl (x : E → Bit) : (∏ i, pick b (F i (x (u i)))) = 0 := by
      apply prod_eq_zero (mem_univ j)
      have he : F j (x (u j)) = F j 0 :=
        ((by decide : ∀ a : Bit, a = 0 ∨ a = 1) (x (u j))).elim
          (fun h => congrArg (F j) h) (fun h => (congrArg (F j) h).trans hj.symm)
      rwa [he]
    have hr : (∏ i, pay b (c i) (F i)) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [pay,hj.symm,hz])
    simp only [ev,weighted,hl,hr,mul_zero,sum_const_zero,le_refl]

variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

private def side (i : Fin n) (g : Gate (Fin n) (Die n)) (j : other i)
    (x : Die n → Bit) (a : Bit) :=
  g j.val (mask (incidence n i) x (fun _ => a))

private def amp (i : Fin n) (g : Gate (Fin n) (Die n)) (c : other i → ℝ)
    (b : Bit) : Gate (other i) (Die n) :=
  fun j x => pay b (c j) (side i g j x)

lemma side_mono (i : Fin n) (hg : Valid (incidence n) g) (j : other i)
    (x : Die n → Bit) : Monotone (side i g j x) := by
  intro a b hab
  apply hg.2.2 j.val
  intro d
  simp only [mask]
  split_ifs <;> first | exact hab | exact le_rfl

lemma side_eq (i : Fin n) (hg : Valid (incidence n) g) (j : other i)
    (x y : Die n → Bit) :
    g j.val (mask (incidence n i) x y) = side i g j x (y (wire i j)) := by
  apply hg.1 j.val
  intro d hd
  unfold mask
  split_ifs with hi
  · exact congrArg y (wire_unique i j d hi hd)
  · rfl

lemma local_amp (i : Fin n) (hg : Valid (incidence n) g) (c : other i → ℝ)
    (b : Bit) : Local (fun (j : other i) d => incidence n j.val d) (amp i g c b) := by
  intro j x y he
  have hs : side i g j x = side i g j y := by
    funext a
    apply hg.1
    intro d hd
    unfold mask
    split_ifs
    · rfl
    · exact he d hd
  exact congrArg (pay b (c j)) hs

lemma hub_bound (i : Fin n) (hp : box p) (hg : Valid (incidence n) g)
    {c : other i → ℝ} {b : Bit} {A : ℝ} (h : Cert p (wire i) (g i) c b A) :
    binaryHeads p (fun j x => pick b (g j x)) ≤ A * binaryHeads p (amp i g c b) := by
  let F := fun x => pick b (g i x) * ∏ j : other i, pick b (g j.val x)
  rw [spokes_prod i]
  change ev F p ≤ A * ev (fun x => ∏ j, amp i g c b j x) p
  rw [resample_mask (incidence n i),← scale]
  have hw (e : Die n) (a : Bit) : 0 ≤ coin (p e) a := DicePart.weight_nonneg hp e a
  apply DiceFinner.weighted_mono _ hw
  intro x
  have hh (y : Die n → Bit) :
      F (mask (incidence n i) x y) =
      pick b (g i y) * ∏ j : other i, pick b (side i g j x (y (wire i j))) := by
    have he : g i (mask (incidence n i) x y) = g i y := by
      apply hg.1
      intro d hd
      simp [mask,hd]
    simp only [F,he,side_eq i hg _ x y]
  simp only [hh]
  exact apply_cert h (fun j => side i g j x)
    (fun j a => hg.2.1 j.val _) (fun j => side_mono i hg j x)

lemma product_bound (i : Fin n) (hp : box p) (hg : Valid (incidence n) g)
    {c : other i → ℝ} (hc : ∀ j, c j ∈ Set.Icc (0:ℝ) 1)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : Cert p (wire i) (g i) c 1 A) (hB : Cert p (wire i) (g i) c 0 B) :
    2^n * binaryHeads p g * binaryTails p g ≤ 2*A*B := by
  let F := amp i g c 1
  let G := amp i g c 0
  have hf (j x) : 0 ≤ F j x := Real.sqrt_nonneg _
  have hh (j x) : 0 ≤ G j x := Real.sqrt_nonneg _
  have hsum (j x) : (F j x)^2 + (G j x)^2 = 1 :=
    pay_sq (side i g j x) (hg.2.1 j.val _) (hc j)
  have ht := soft p hp (hero_read_twice i) F G hf hh
    (local_amp i hg c 1) (local_amp i hg c 0) hsum
  have h₁ : binaryHeads p g ≤ A * binaryHeads p F := by
    simpa [pick,F] using hub_bound i hp hg hA
  have h₂ : binaryTails p g ≤ B * binaryHeads p G := by
    simpa [pick,G,binaryTails,binaryHeads] using hub_bound i hp hg hB
  have hq : 0 ≤ binaryTails p g :=
    DiceFinner.weighted_nonneg _ (DicePart.weight_nonneg hp)
      (fun x => ∏ j, (1-g j x)) (fun x => prod_nonneg (fun j _ =>
        sub_nonneg.mpr (hg.2.1.bounded j x).2))
  have hu : 0 ≤ binaryHeads p F :=
    DiceFinner.weighted_nonneg _ (DicePart.weight_nonneg hp)
      (fun x => ∏ j, F j x) (fun x => prod_nonneg (fun j _ => hf j x))
  calc
    _ ≤ 2^n * (A*binaryHeads p F) * (B*binaryHeads p G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ hq (by positivity)
    _ = 2*A*B * (2^(Fintype.card (other i)) * binaryHeads p F * binaryHeads p G) := by
      rw [show (2:ℝ)^n = 2^(Fintype.card (other i))*2 by rw [← pow_succ,others_card i]]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

end
end DiceHub

/-! Coordinates ignored by the hub require no additional certificate checks. -/
namespace DiceHub
open Finset DiceChord DiceOpt
open scoped Classical BigOperators
noncomputable section

lemma coin_le_root {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : z ≤ Real.sqrt z := by
  have hr := Real.sqrt_le_sqrt hz.2
  rw [Real.sqrt_one] at hr
  calc
    z = (Real.sqrt z)^2 := (Real.sq_sqrt hz.1).symm
    _ ≤ Real.sqrt z := by
      rw [pow_two]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hr

theorem prune {J E : Type} [Fintype J] [Fintype E] {p : E → ℝ} {u : J → E}
    {f : (E → Bit) → ℝ} {b : Bit} {c : J → ℝ} {A : ℝ}
    (hp : box p) (hu : Function.Injective u) (s : Finset J)
    (hf : ∀ x y, (∀ j ∈ s, x (u j) = y (u j)) → f x = f y)
    (hc : ∀ j, j ∉ s → c j = p (u j)) (ha : 0 ≤ A)
    (h : ∀ t : Finset J, t ⊆ s →
      ev (fun x => if ∀ j ∈ t, x (u j) = b then pick b (f x) else 0) p ≤
        A * ∏ j ∈ t, Real.sqrt (coin (c j) b)) :
    Cert p u f c b A := by
  let G (t : Finset J) (x : E → Bit) :=
    if ∀ j ∈ t, x (u j) = b then pick b (f x) else 0
  intro t
  change ev (G t) p ≤ A * ∏ i ∈ t, Real.sqrt (coin (c i) b)
  refine Finset.strongInductionOn t ?_
  · intro t ih
    by_cases hs : t ⊆ s
    · exact h t hs
    have hex : ∃ j ∈ t, j ∉ s := by
      by_contra! hn
      exact hs (fun {_} hi => hn _ hi)
    obtain ⟨j,hjt,hjs⟩ := hex
    have hi := ih (t.erase j) (erase_ssubset hjt)
    have hw : coin (p (u j)) b ∈ Set.Icc (0 : ℝ) 1 := by
      unfold coin
      split
      · exact ⟨sub_nonneg.mpr (hp.2 _),sub_le_self _ (hp.1 _)⟩
      · exact ⟨hp.1 _,hp.2 _⟩
    have hroll (x : E → Bit) :
        DiceResample.roll p (u j) (G t) x = coin (p (u j)) b * G (t.erase j) x := by
      let y (a : Bit) := Function.update x (u j) a
      have hy (a : Bit) (i : J) (hn : i ≠ j) : y a (u i) = x (u i) :=
        Function.update_of_ne (hu.ne hn) _ _
      have hf' (a : Bit) : f (y a) = f x := by
        apply hf
        intro i his
        exact hy a i (fun he => hjs (he ▸ his))
      have he (a : Bit) : (∀ i ∈ t, y a (u i) = b) ↔
          a = b ∧ ∀ i ∈ t.erase j, x (u i) = b := by
        constructor
        · intro hall
          refine ⟨by simpa [y] using hall j hjt,?_⟩
          intro i hit
          rw [← hy a i (ne_of_mem_erase hit)]
          exact hall i (mem_of_mem_erase hit)
        · rintro ⟨hab,hall⟩ i hit
          by_cases hn : i = j
          · subst i
            simpa [y] using hab
          · rw [hy a i hn]
            exact hall i (mem_erase.mpr ⟨hn,hit⟩)
      have hg (a : Bit) : G t (y a) = if a = b then G (t.erase j) x else 0 := by
        simp only [G,he a,hf' a]
        by_cases hab : a = b <;> simp [hab]
      change (∑ a, coin (p (u j)) a * G t (y a)) = _
      simp [hg,mul_ite]
    calc
      ev (G t) p = coin (p (u j)) b * ev (G (t.erase j)) p := by
        rw [DiceResample.resample_one p (u j) (G t),← scale]
        exact congrArg (fun F => ev F p) (funext hroll)
      _ ≤ coin (p (u j)) b * (A * ∏ i ∈ t.erase j, Real.sqrt (coin (c i) b)) :=
        mul_le_mul_of_nonneg_left hi hw.1
      _ ≤ Real.sqrt (coin (p (u j)) b) * (A * ∏ i ∈ t.erase j, Real.sqrt (coin (c i) b)) :=
        mul_le_mul_of_nonneg_right (coin_le_root hw)
          (mul_nonneg ha (prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      _ = _ := by
        rw [← mul_prod_erase t (fun i => Real.sqrt (coin (c i) b)) hjt,
          hc j hjs,mul_left_comm]

end
end DiceHub

namespace DiceHub
open scoped Classical
noncomputable section

private def vote (x y z : Bit) : ℝ := if DiceTriangle.Dense x y z then 1 else 0

set_option maxHeartbeats 1200000 in
theorem vote_cost (b : Bit) (i j k : Prop) [Decidable i] [Decidable j] [Decidable k] :
    DiceTriangle.sum3 (1/2) (1/2) (1/2)
        (fun x y z => if (i → x=b) ∧ (j → y=b) ∧ (k → z=b)
          then pick b (vote x y z) else 0) ≤
      (54:ℝ)/100 * ((if i then Real.sqrt (1/2) else 1) *
        (if j then Real.sqrt (1/2) else 1) * (if k then Real.sqrt (1/2) else 1)) := by
  have hs : (7:ℝ)/10 ≤ Real.sqrt (1/2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have hl (q : Prop) [Decidable q] : (0:ℝ) ≤ (if q then 7/10 else 1) := by
    split <;> norm_num
  have hu (q : Prop) [Decidable q] :
      (if q then (7:ℝ)/10 else 1) ≤ (if q then Real.sqrt (1/2) else 1) := by
    split
    · exact hs
    · exact le_rfl
  have hn (q : Prop) [Decidable q] := (hl q).trans (hu q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (hu i) (hu j) (hl j) (hn i)) (hu k) (hl k)
      (mul_nonneg (hn i) (hn j))) (by norm_num : (0:ℝ) ≤ 54/100))
  rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) b with rfl | rfl <;>
    by_cases hi : i <;> by_cases hj : j <;> by_cases hk : k <;>
    norm_num [hi, hj, hk, DiceTriangle.sum3, Fin.sum_univ_two, DiceTriangle.coin,
      pick, vote, DiceTriangle.Dense]

end
end DiceHub

namespace DiceHub
open DiceOpt DiceSort DiceGlobal DicePrivate DiceChord DiceResample DiceChain Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section
variable {E J : Type} [Fintype E] [Fintype J]

theorem fair_vote {p : E → ℝ} {u : J → E} {f : (E → Bit) → ℝ} (hp : box p)
    (hu : Function.Injective u) (i j k : J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p (u i) = 1/2) (hj : p (u j) = 1/2) (hk : p (u k) = 1/2)
    (hf : ∀ x, f x = vote (x (u i)) (x (u j)) (x (u k))) (b : Bit) :
    Cert p u f (fun j => p (u j)) b (54/100) := by
  refine prune hp hu {i,j,k} ?_ (fun _ _ => rfl) (by norm_num) ?_
  · intro x y hh
    rw [hf,hf,hh i (by simp),hh j (by simp),hh k (by simp)]
  intro t ht
  let G := fun x : E → Bit =>
    if ∀ l ∈ t, x (u l) = b then pick b (f x) else 0
  let z : Finset J := {i,j,k}
  have hij' := hu.ne hij
  have hik' := hu.ne hik
  have hjk' := hu.ne hjk
  let L := fun a d c : Bit =>
    if (i ∈ t → a=b) ∧ (j ∈ t → d=b) ∧ (k ∈ t → c=b) then pick b (vote a d c) else 0
  have he (x : E → Bit) (a d c : Bit) :
      G (put x (u i) (u j) (u k) a d c) = L a d c := by
    obtain ⟨ha,hd,hc⟩ := put_at x _ _ _ hij' hik' hjk' a d c
    have hc' : (∀ l ∈ t, put x (u i) (u j) (u k) a d c (u l) = b) ↔
        (i ∈ t → a=b) ∧ (j ∈ t → d=b) ∧ (k ∈ t → c=b) := by
      constructor
      · intro hh
        exact ⟨fun h => ha.symm.trans (hh i h),fun h => hd.symm.trans (hh j h),
          fun h => hc.symm.trans (hh k h)⟩
      · rintro ⟨h₁,h₂,h₃⟩ l hl
        have hl' := ht hl
        simp only [mem_insert,mem_singleton] at hl'
        rcases hl' with rfl|rfl|rfl
        · exact ha.trans (h₁ hl)
        · exact hd.trans (h₂ hl)
        · exact hc.trans (h₃ hl)
    simp only [G,hc',L,hf,ha,hd,hc]
  have hcost : ev G p = DiceTriangle.sum3 (1/2) (1/2) (1/2) L := by
    rw [resample p _ _ _ hij' hik' hjk' G]
    simp only [he,hi,hj,hk]
    exact DiceFinner.weighted_const _ (fun d => by simp [Fin.sum_univ_two,coin]) _
  refine le_trans hcost.le ?_
  have hprod :
      (∏ l ∈ t, Real.sqrt (coin (p (u l)) b)) =
      (if i ∈ t then Real.sqrt (1/2) else 1) *
      (if j ∈ t then Real.sqrt (1/2) else 1) *
      (if k ∈ t then Real.sqrt (1/2) else 1) := by
    have hev : z.filter (fun l => l ∈ t) = t := by
      ext l
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨ht h,h⟩⟩
    have hh : coin (1/2) b = 1/2 := by unfold coin; split_ifs <;> norm_num
    conv_lhs => arg 1; rw [← hev]
    rw [prod_filter,show z = {i,j,k} from rfl,prod_insert (by simp [hij,hik]),
      prod_insert (by simp [hjk]),prod_singleton,hi,hj,hk,hh,mul_assoc]
  rw [hprod]
  exact vote_cost b (i ∈ t) (j ∈ t) (k ∈ t)

variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

private def Pass (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) : Prop :=
  ∀ (i : Fin n) (c : other i → ℝ), (∀ j, c j ∈ Set.Icc (0:ℝ) 1) →
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    Cert p (wire i) (g i) c 1 A → Cert p (wire i) (g i) c 0 B →
    DiceStep.threshold ≤ 2*A*B

lemma pass (hp : box p) (hg : Valid (incidence n) g)
    (ht : DiceStep.threshold ≤ 2^n * binaryHeads p g * binaryTails p g) :
    Pass p (DiceClamp.clamp g p) := by
  intro i c hc A B ha hb hA hB
  have h := product_bound i hp (DiceClamp.valid hg p) hc ha hb hA hB
  rw [DiceClamp.heads hp,DiceClamp.tails hp] at h
  exact ht.trans h

lemma no_fair_vote (hp : box p) (h : Pass p g) (i : Fin n) (j k l : other i)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : p (wire i j) = 1/2) (hk : p (wire i k) = 1/2) (hl : p (wire i l) = 1/2)
    (hv : ∀ x, g i x = vote (x (wire i j)) (x (wire i k)) (x (wire i l))) : False := by
  have hx := fair_vote hp (wire_inj i) j k l hjk hjl hkl hj hk hl hv
  have hh := h i (fun j => p (wire i j)) (fun j => ⟨hp.1 (wire i j),hp.2 _⟩) _ _ (by norm_num)
    (by norm_num) (hx 1) (hx 0)
  norm_num [DiceStep.threshold] at hh

end
end DiceHub

namespace DiceHub
open DiceChord DiceOpt Finset
open scoped Classical
noncomputable section

variable {E J : Type} [Fintype E]

private def mass (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) (b : Bit) (s : Finset J) :=
  ev (fun x => if ∀ j ∈ s, x (u j) = b then pick b (f x) else 0) p

private def vol (p : E → ℝ) (u : J → E) (b : Bit) (s : Finset J) :=
  ∏ j ∈ s, coin (p (u j)) b

private def infl (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) (b : Bit) (s : Finset J) (j : J) :=
  ev (fun x => if ∀ k ∈ s, x (u k) = b then
    f (Function.update x (u j) 1) - f (Function.update x (u j) 0) else 0) p

private def peak (a : ℝ) := 4/5 * Real.exp (5/4*a - 1)

lemma peak_pos (a : ℝ) : 0 < peak a := by unfold peak; positivity

lemma peak_small {a : ℝ} (ha : 0 ≤ a) : 1/12 ≤ (peak a)^2 := by
  have h := Real.exp_le_exp.mpr (show (-1:ℝ) ≤ 5/4*a - 1 by linarith)
  rw [Real.exp_neg] at h
  have he : (4:ℝ)/11 ≤ (Real.exp 1)⁻¹ := by
    rw [← one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  have hl : 16/55 ≤ peak a := by unfold peak; linarith
  nlinarith

lemma peak_pair (a : ℝ) : 2 * peak a * peak (1-a) < DiceStep.threshold := by
  have hh : (2071:ℝ)/1000 < Real.exp (3/4) := by
    have h1 : (1+(3/4:ℝ)/32)^32 ≤ (Real.exp ((3/4)/32))^32 := by
      gcongr
      linarith [Real.add_one_le_exp ((3/4)/32)]
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1
    linarith
  unfold peak DiceStep.threshold
  rw [show (2:ℝ)*(4/5*Real.exp (5/4*a-1))*(4/5*Real.exp (5/4*(1-a)-1)) =
      32/25*(Real.exp (5/4*a-1)*Real.exp (5/4*(1-a)-1)) by ring, ← Real.exp_add,
    show 5/4*a-1 + (5/4*(1-a)-1) = -(3/4) by ring,Real.exp_neg,
    ← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith

lemma tangent {a z : ℝ} (hz : 0 < z) :
    (a - 2/5 * Real.log z) * z ≤ peak a * Real.sqrt z := by
  have he : Real.exp (-(Real.log z/2)) * z = Real.sqrt z := by
    rw [← Real.exp_log hz] <;> simp only [Real.log_exp,← Real.exp_add]
    rw [Real.sqrt_eq_rpow,← Real.exp_mul]
    congr 1
    ring
  have h := Real.add_one_le_exp (5/4*a - 1 + -(Real.log z/2))
  rw [Real.exp_add] at h
  calc
    _ ≤ (4/5*(Real.exp (5/4*a-1)*Real.exp (-(Real.log z/2))))*z :=
      mul_le_mul_of_nonneg_right (by linarith) hz.le
    _ = _ := by unfold peak; rw [← he]; ring

end
end DiceHub

/-! Pinning one new input and the resulting pivotal correction. -/
namespace DiceHub
open DiceChord DiceOpt DiceResample Finset
open scoped Classical BigOperators
noncomputable section

lemma mass_step {E J : Type} [Fintype E] {p : E → ℝ} {u : J → E}
    (hu : Function.Injective u) (f : (E → Bit) → ℝ) (b : Bit)
    (s : Finset J) (j : J) (hj : j ∉ s) :
    mass p u f b (insert j s) =
      coin (p (u j)) b * (mass p u f b s + (1 - coin (p (u j)) b) *
        ev (fun x => if ∀ k ∈ s, x (u k) = b then
          f (Function.update x (u j) 1) - f (Function.update x (u j) 0) else 0) p) := by
  have raw (v : ℝ) (a₀ : Bit) (F : Bit → ℝ) :
      (∑ a, coin v a * (if a = a₀ then pick a₀ (F a) else 0)) =
        coin v a₀ * ((∑ a, coin v a * pick a₀ (F a)) +
          (1-coin v a₀) * (F 1 - F 0)) := by
    rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) a₀ with rfl|rfl <;> simp only [Fin.sum_univ_two,coin,pick,one_ne_zero,zero_ne_one,ite_true,ite_false] <;> ring
  let c := coin (p (u j)) b
  let g (t : Finset J) (x : E → Bit) :=
    if ∀ k ∈ t, x (u k) = b then pick b (f x) else 0
  let d (x : E → Bit) :=
    if ∀ k ∈ s, x (u k) = b then
      f (Function.update x (u j) 1) - f (Function.update x (u j) 0) else 0
  have hroll (x : E → Bit) :
      roll p (u j) (g (insert j s)) x = c * (roll p (u j) (g s) x + (1-c) * d x) := by
    have hs (a : Bit) : (∀ k ∈ s, Function.update x (u j) a (u k) = b) ↔
        ∀ k ∈ s, x (u k) = b := by
      have hne (k : J) (hk : k ∈ s) : u k ≠ u j :=
        hu.ne (fun he => hj (he ▸ hk))
      constructor
      · intro h k hk
        simpa only [Function.update_of_ne (hne k hk)] using h k hk
      · intro h k hk
        rw [Function.update_of_ne (hne k hk)]
        exact h k hk
    have hi (a : Bit) : (∀ k ∈ insert j s, Function.update x (u j) a (u k) = b) ↔
        a = b ∧ ∀ k ∈ s, x (u k) = b := by
      rw [forall_mem_insert,Function.update_self,hs]
    by_cases ht : ∀ k ∈ s, x (u k) = b
    · simp only [roll,g,hi,hs,d,c,eq_true ht,and_true,if_true]
      exact raw (p (u j)) b (fun a => f (Function.update x (u j) a))
    · simp [roll,g,hi,hs,d,c,ht]
  have hadd (F G : (E → Bit) → ℝ) :
      ev (fun x => F x + G x) p = ev F p + ev G p := by
    simp only [ev,weighted,mul_add,sum_add_distrib]
  change ev (g (insert j s)) p = c * (ev (g s) p + (1-c) * ev d p)
  rw [resample_one p (u j) (g (insert j s)),resample_one p (u j) (g s),
    ← scale p d (1-c),← hadd,← scale]
  exact congrArg (fun F => ev F p) (funext hroll)

end
end DiceHub

namespace DiceHub
open DiceChord DiceOpt DiceSort DiceGlobal DicePrivate Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

variable {J E : Type} [Fintype E] {p : E → ℝ} {u : J → E} {f : (E → Bit) → ℝ}

lemma coin_range (hp : box p) (e : E) (b : Bit) :
    coin (p e) b ∈ Set.Icc (0:ℝ) 1 := by
  unfold coin
  split
  · exact ⟨sub_nonneg.mpr (hp.2 e),sub_le_self _ (hp.1 e)⟩
  · exact ⟨hp.1 e,hp.2 e⟩

lemma vol_nonneg (hp : box p) (u : J → E) (b : Bit) (s : Finset J) : 0 ≤ vol p u b s :=
  prod_nonneg (fun j _ => (coin_range hp (u j) b).1)

lemma mass_empty (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) (b : Bit) :
    mass p u f b ∅ = pick b (ev f p) := by
  have h : ev (fun _ => 1) p = 1 :=
    DiceFinner.weighted_const _ (fun d => by simp [Fin.sum_univ_two,coin]) _
  simp only [mass,notMem_empty,IsEmpty.forall_iff,implies_true,ite_true]
  unfold pick
  split_ifs
  · rfl
  · conv_rhs => lhs; rw [← h]
    simp only [ev,weighted,mul_sub,mul_one,sum_sub_distrib]

lemma mass_le_vol (hp : box p) (hu : Function.Injective u) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (b : Bit) (s : Finset J) : mass p u f b s ≤ vol p u b s := by
  let v := if b = 1 then (1:ℝ) else 0
  have hc : pick b v = 1 := by unfold pick v; split <;> norm_num
  have he : mass p u (fun _ => v) b s = vol p u b s := by
    induction s using Finset.induction_on with
    | empty =>
      rw [mass_empty,show ev (fun _ => v) p = v from DiceFinner.weighted_const _
        (fun d => by simp [Fin.sum_univ_two,coin]) _,hc]
      simp [vol]
    | @insert j s hj ih =>
      rw [mass_step hu _ b s j hj,ih]
      simp [ev,weighted,vol,prod_insert hj]
  rw [← he]
  apply DiceFinner.weighted_mono (fun e => coin (p e)) (fun e b => (coin_range hp e b).1)
  intro x
  split
  · rw [hc]
    rcases pick_mem b (hf x) with h|h <;> simp [h]
  · exact le_rfl

private def Quiet (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) (b : Bit) :=
  ∀ (s : Finset J) (j : J), j ∉ s → 1/12 < vol p u b (insert j s) →
    (1-coin (p (u j)) b) * infl p u f b s j ≤
      -(2/5) * Real.log (coin (p (u j)) b) * vol p u b s

lemma mass_growth (hp : box p) (hu : Function.Injective u) {b : Bit}
    (hq : Quiet p u f b) (s : Finset J) (hs : 1/12 < vol p u b s) :
    mass p u f b s ≤ (pick b (ev f p) - 2/5 * Real.log (vol p u b s)) * vol p u b s := by
  induction s using Finset.induction_on with
  | empty => simp [mass_empty,vol]
  | @insert j s hj ih =>
    have hstep := hq s j hj hs
    have he : vol p u b (insert j s) = coin (p (u j)) b * vol p u b s :=
      prod_insert hj
    rw [he] at hs
    have hz := coin_range hp (u j) b
    have hh := vol_nonneg hp u b s
    have hs' := hs.trans_le (mul_le_of_le_one_left hh hz.2)
    have hv : 0 < vol p u b s := by linarith
    have hz' : 0 < coin (p (u j)) b := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg h hh
      linarith
    rw [he,Real.log_mul hz'.ne' hv.ne',mass_step hu _ b s j hj]
    refine (mul_le_mul_of_nonneg_left (add_le_add (ih hs') hstep) hz.1).trans ?_
    exact le_of_eq (by ring)

lemma quiet_cert [Fintype J] (hp : box p) (hu : Function.Injective u)
    (hf : ∀ x, f x = 0 ∨ f x = 1) {b : Bit} (hq : Quiet p u f b) :
    Cert p u f (fun j => p (u j)) b (peak (pick b (ev f p))) := by
  intro s
  have hr : (∏ j ∈ s, Real.sqrt (coin (p (u j)) b)) = Real.sqrt (vol p u b s) := by
    apply (sq_eq_sq₀ (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (vol_nonneg hp u b s),← prod_pow]
    exact prod_congr rfl fun j _ => Real.sq_sqrt (coin_range hp (u j) b).1
  rw [hr]
  suffices hx : mass p u f b s ≤ peak (pick b (ev f p)) * Real.sqrt (vol p u b s) by
    refine le_trans (le_of_eq ?_) hx
    unfold mass
    apply congrArg (fun F => ev F p)
    funext x
    split_ifs <;> rfl
  by_cases hs : 1/12 < vol p u b s
  · exact (mass_growth hp hu hq s hs).trans (tangent (by linarith))
  have hupp := mass_le_vol hp hu hf b s
  have ha : 0 ≤ pick b (ev f p) := by
    rw [← mass_empty p u f b]
    apply DiceFinner.weighted_nonneg (fun e => coin (p e)) (fun e b => (coin_range hp e b).1)
    intro x
    split
    · rcases pick_mem b (hf x) with h|h <;> simp [h]
    · exact le_rfl
  have hv := vol_nonneg hp u b s
  have hr' : Real.sqrt (vol p u b s) ≤ peak (pick b (ev f p)) := by
    apply (Real.sqrt_le_iff.mpr ⟨(peak_pos _).le,(not_lt.mp hs).trans (peak_small ha)⟩)
  exact hupp.trans (by
    calc
      _ = Real.sqrt (vol p u b s) * Real.sqrt (vol p u b s) := (Real.mul_self_sqrt hv).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hr' (Real.sqrt_nonneg _))

variable {n : ℕ} {q : Die n → ℝ} {g : Gate (Fin n) (Die n)}

lemma pivotal_raw (hp : box q) (hg : Valid (incidence n) g) (h : Pass q g) (i : Fin n) :
    ∃ b, ¬ Quiet q (wire i) (g i) b := by
  by_contra! he
  have hA := quiet_cert hp (wire_inj i) (hg.2.1 i) (he 1)
  have hB := quiet_cert hp (wire_inj i) (hg.2.1 i) (he 0)
  have hh := h i (fun j => q (wire i j)) (fun j => ⟨hp.1 _,hp.2 _⟩)
    _ _ (peak_pos _).le (peak_pos _).le hA hB
  simp only [pick,zero_ne_one,ite_true,ite_false] at hh
  exact (peak_pair (ev (g i) q)).not_ge hh

private def Signal (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) :=
  ∃ (b : Bit) (s : Finset J) (j : J), j ∉ s ∧ 1/12 < vol p u b (insert j s) ∧
    coin (p (u j)) b ∈ Set.Ioo (0:ℝ) 1 ∧
    (2/5) * vol p u b s < infl p u f b s j ∧
    -(2/5) * Real.log (coin (p (u j)) b) * vol p u b s <
      (1-coin (p (u j)) b) * infl p u f b s j

lemma signal (hp : box q) (hg : Valid (incidence n) g) (h : Pass q g) (i : Fin n) :
    Signal q (wire i) (g i) := by
  obtain ⟨b,hb⟩ := pivotal_raw hp hg h i
  unfold Quiet at hb
  push Not at hb
  obtain ⟨s,j,hj,hv,hhi⟩ := hb
  have hw := vol_nonneg hp (wire i) b s
  have hz := coin_range hp (wire i j) b
  have hz' : 0 < coin (q (wire i j)) b := by
    by_contra! ht
    have he := le_antisymm ht hz.1
    have lemmaZ (s : Finset (other i)) (hs : j ∈ s)
        (hh : 1/12 < vol q (wire i) b s) : False := by
      have hzero : vol q (wire i) b s = 0 := by
        unfold vol
        apply prod_eq_zero hs
        exact he
      rw [hzero] at hh
      norm_num at hh
    exact lemmaZ _ (by simp) hv
  have hz'' : coin (q (wire i j)) b < 1 := hz.2.lt_of_ne (by
    intro he
    simp [he] at hhi)
  refine ⟨b,s,j,hj,hv,⟨hz',hz''⟩,?_,hhi⟩
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hz'').le
  refine lt_of_le_of_lt ?_ hhi
  nlinarith only [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hz') hw]

end
end DiceHub

/-! Realize a finite network in which at most two players read each source. -/
namespace DiceReroute
open DiceGlobal DiceOpt DiceSort DiceChord DiceConnect DicePrivate DiceFinner Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators
noncomputable section

theorem realize {I E : Type} [Fintype I] [Fintype E] {V : I → E → Prop}
    (hv : ReadTwice V) (p : E → ℝ) (hp : box p) {g : Gate I E} (hg : Valid V g)
    {n : ℕ} (hcard : Fintype.card I = n) (hn : 2 ≤ n) :
    ∃ U V : ℝ, legal n U V ∧ binaryHeads p g ≤ U ∧ binaryTails p g ≤ V := by
  let σ : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcard])
  let readers (e : E) := (univ.filter (fun i => V i e)).image σ.symm
  have hsize (e : E) : (readers e).card ≤ 2 := card_image_le.trans (hv e)
  have hdie (e : E) : ∃ d : Die n, readers e ⊆ d.val := by
    have ht : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
    obtain ⟨t,hsub,_,hcard'⟩ :=
      exists_subsuperset_card_eq (subset_univ (readers e)) (hsize e) ht
    exact ⟨⟨t,hcard'⟩,hsub⟩
  choose u hu using hdie
  let W (i : Fin n) (e : E) := V (σ i) e
  let g' : Gate (Fin n) E := fun i => g (σ i)
  have hwire (i : Fin n) (e : E) (h : W i e) : incidence n i (u e) := by
    apply hu e
    exact mem_image.mpr ⟨σ i,mem_filter.mpr ⟨mem_univ _,h⟩,σ.symm_apply_apply i⟩
  have hl : Local W g' := fun i x y h => hg.1 (σ i) x y h
  have hf : Pure g' := fun i x => hg.2.1 (σ i) x
  obtain ⟨a,q,ha,hq,hH,hT⟩ :=
    bundle_binary (V := W) (W := incidence n) u hwire g' hl hf hp
  have he : binaryHeads p g' = binaryHeads p g := by
    unfold binaryHeads
    apply congrArg (weighted (fun e => coin (p e)))
    funext x
    exact Equiv.prod_comp σ (fun i => g i x)
  have ht : binaryTails p g' = binaryTails p g := by
    unfold binaryTails
    apply congrArg (weighted (fun e => coin (p e)))
    funext x
    exact Equiv.prod_comp σ (fun i => 1 - g i x)
  rw [he] at hH
  rw [ht] at hT
  exact ⟨binaryHeads q a,binaryTails q a,
    ⟨q,a,fun d => ⟨hq.1 d,hq.2 d⟩,ha.1,ha.2.1,ha.2.2,rfl,rfl⟩,hH,hT⟩

end
end DiceReroute
namespace DiceReroute
open Finset OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators

variable {n : ℕ}

private abbrev Outside (i j k : Fin n) := {l : Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k}

private def vis (i j k : Fin n) : Option (Outside i j k) → Die n → Prop
  | none, d => i ∈ d.val ∨ j ∈ d.val ∨ k ∈ d.val
  | some l, d => l.val ∈ d.val

/-- The readers of each old die are in the image of its two endpoints
under the map merging the three chosen vertices. -/
theorem vis_twice (i j k : Fin n) : DiceFinner.ReadTwice (vis i j k) := by
  intro d
  let r : Fin n → Option (Outside i j k) := fun l =>
    if hl : l ≠ i ∧ l ≠ j ∧ l ≠ k then some ⟨l,hl⟩ else none
  have hs : univ.filter (fun l => vis i j k l d) ⊆ d.val.image r := by
    intro l hl
    have hv := (mem_filter.mp hl).2
    cases l with
    | none =>
      change i ∈ d.val ∨ j ∈ d.val ∨ k ∈ d.val at hv
      rcases hv with hi|hj|hk
      · exact mem_image.mpr ⟨i,hi,by simp [r]⟩
      · exact mem_image.mpr ⟨j,hj,by simp [r]⟩
      · exact mem_image.mpr ⟨k,hk,by simp [r]⟩
    | some l =>
      exact mem_image.mpr ⟨l.val,hv,by simp [r,l.property.1,l.property.2.1,l.property.2.2]⟩
  exact (card_le_card hs).trans (card_image_le.trans d.property.le)

lemma outside_image (i j k : Fin n) :
    (univ : Finset (Outside i j k)).image Subtype.val =
      ((univ.erase i).erase j).erase k := by
  ext l
  constructor
  · intro hl
    obtain ⟨v,_,rfl⟩ := mem_image.mp hl
    exact mem_erase.mpr ⟨v.property.2.2,mem_erase.mpr ⟨v.property.2.1,
      mem_erase.mpr ⟨v.property.1,mem_univ _⟩⟩⟩
  · intro hl
    obtain ⟨hlk,hl'⟩ := mem_erase.mp hl
    obtain ⟨hlj,hl''⟩ := mem_erase.mp hl'
    exact mem_image.mpr ⟨⟨l,ne_of_mem_erase hl'',hlj,hlk⟩,mem_univ _,rfl⟩

theorem outside_card (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fintype.card (Outside i j k) + 3 = n := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hk : k ∈ (univ.erase i).erase j :=
    mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,mem_univ _⟩⟩
  have he := congrArg Finset.card (outside_image i j k)
  have hinj : Function.Injective (fun l : Outside i j k => l.val) := Subtype.val_injective
  rw [card_image_of_injective _ hinj,card_univ,card_erase_of_mem hk,
    card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at he
  have hc : ({i,j,k} : Finset (Fin n)).card = 3 := by simp [hij,hik,hjk]
  have hn := card_le_card (subset_univ ({i,j,k} : Finset (Fin n)))
  rw [hc,card_univ,Fintype.card_fin] at hn
  omega

theorem triple_prod (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Fin n → ℝ) :
    (∏ l, h l) = h i * h j * h k * ∏ l : Outside i j k, h l.val := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hk : k ∈ (univ.erase i).erase j :=
    mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,mem_univ _⟩⟩
  have hinj : Function.Injective (fun l : Outside i j k => l.val) := Subtype.val_injective
  rw [← mul_prod_erase univ h (mem_univ i),← mul_prod_erase _ h hj,
      ← mul_prod_erase _ h hk,← outside_image i j k,prod_image hinj.injOn]
  simp only [mul_assoc]

end DiceReroute

/-! Positive association for increasing functions and a conditional mixed bound. -/
namespace DiceReroute
open DiceOpt DiceChord DiceResample DiceHub Finset
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Fintype E] {p : E → ℝ} {F G H : (E → Fin 2) → ℝ}

omit [Fintype E] in
private lemma coin_nonnegative (hp : box p) (e : E) (a : Fin 2) :
    0 ≤ coin (p e) a := by
  unfold coin
  split
  · exact sub_nonneg.mpr (hp.2 e)
  · exact hp.1 e

private lemma ev_le (hp : box p) (h : ∀ x, F x ≤ G x) : ev F p ≤ ev G p :=
  DiceFinner.weighted_mono (fun e => coin (p e)) (coin_nonnegative hp) h

private lemma ev_constant (p : E → ℝ) (c : ℝ) : ev (fun _ => c) p = c :=
  DiceFinner.weighted_const (fun e => coin (p e))
    (fun _ => by simp [Fin.sum_univ_two,coin]) c

omit [Fintype E] in
private lemma roll_increasing (hp : box p) (hf : Monotone F) (e : E) :
    Monotone (roll p e F) := by
  intro x y hxy
  unfold roll
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf ?_) (coin_nonnegative hp e a)
  intro i
  by_cases hi : i = e
  · subst i
    simp
  · rw [Function.update_of_ne hi,Function.update_of_ne hi]
    exact hxy i

omit [Fintype E] in
private lemma roll_product (hp : box p) (hf : Monotone F) (hg : Monotone G)
    (e : E) (x : E → Fin 2) :
    roll p e F x * roll p e G x ≤ roll p e (fun y => F y * G y) x := by
  have hle : Function.update x e 0 ≤ Function.update x e 1 := by
    intro i
    by_cases hi : i = e
    · subst i
      rw [Function.update_self,Function.update_self]
      exact (by decide : (0 : Fin 2) ≤ 1)
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
  have hc := mul_nonneg
    (mul_nonneg (show 0 ≤ p e from hp.1 e) (show 0 ≤ 1-p e from sub_nonneg.mpr (hp.2 e)))
    (mul_nonneg (sub_nonneg.mpr (hf hle)) (sub_nonneg.mpr (hg hle)))
  simp [roll,Fin.sum_univ_two,coin]
  linarith only [hc]

private lemma harris_set (hp : box p) (s : Finset E) :
    ∀ {f g : (E → Fin 2) → ℝ}, Monotone f → Monotone g →
      (∀ x y, (∀ e ∈ s, x e = y e) → f x = f y) →
      ev f p * ev g p ≤ ev (fun x => f x * g x) p := by
  induction s using Finset.induction_on with
  | empty =>
    intro f g _ _ hs
    have he : f = fun _ => f (fun _ => 0) := by
      funext x
      exact hs x _ (by simp)
    rw [he,ev_constant]
    exact (scale p g _).symm.le
  | @insert e s _ ih =>
    intro f g hf hg hs
    have hr (x y : E → Fin 2) (hxy : ∀ i ∈ s, x i = y i) :
        roll p e f x = roll p e f y := by
      unfold roll
      refine sum_congr rfl fun a _ => congrArg (fun z => coin (p e) a * z)
        (hs (Function.update x e a) (Function.update y e a) ?_)
      intro i hi
      by_cases hie : i = e
      · subst i
        simp
      · rw [Function.update_of_ne hie,Function.update_of_ne hie]
        exact hxy i ((mem_insert.mp hi).resolve_left hie)
    rw [resample_one p e f,resample_one p e g,resample_one p e (fun x => f x * g x)]
    exact (ih (roll_increasing hp hf e) (roll_increasing hp hg e) hr).trans
      (ev_le hp (roll_product hp hf hg e))

theorem harris (hp : box p) (hf : Monotone F) (hg : Monotone G) :
    ev F p * ev G p ≤ ev (fun x => F x * G x) p := by
  refine harris_set hp univ hf hg ?_
  intro x y hxy
  exact congrArg F (funext fun e => hxy e (mem_univ e))

lemma harris_anti (hp : box p) (hf : Monotone F) (hg : Antitone G) :
    ev (fun x => F x * G x) p ≤ ev F p * ev G p := by
  have hm : Monotone (fun x => (-1 : ℝ) * G x) := by
    intro x y hxy
    exact mul_le_mul_of_nonpos_left (hg hxy) (by norm_num)
  have he := harris hp hf hm
  have hmul (x) : F x * (-1 * G x) = -1 * (F x * G x) := mul_left_comm _ _ _
  simp only [hmul,scale] at he
  linarith only [he]

theorem mixed (hp : box p) (D : E → Prop)
    (hF : ∀ x y, (∀ e, D e → x e = y e) → F x = F y)
    (hG : ∀ x y, (∀ e, ¬ D e → x e = y e) → G x = G y)
    (hf : Monotone F) (hh : Antitone H) (hg : ∀ x, 0 ≤ G x) :
    ev (fun x => F x * G x * H x) p ≤ ev F p * ev (fun x => G x * H x) p := by
  rw [resample_mask D p (fun x => F x * G x * H x),
    resample_mask D p (fun x => G x * H x),← scale]
  apply ev_le hp
  intro x
  have he (y : E → Fin 2) : F (mask D x y) = F y :=
    hF _ _ fun i hi => by simp [mask,hi]
  have ha : Antitone (fun y => G (mask D x y) * H (mask D x y)) := by
    intro y z hyz
    have hsame : G (mask D x z) = G (mask D x y) :=
      hG _ _ fun i hi => by simp [mask,hi]
    have hle : mask D x y ≤ mask D x z := by
      intro i
      by_cases hi : D i
      · simpa only [mask,if_pos hi] using hyz i
      · simp [mask,hi]
    dsimp only
    rw [hsame]
    exact mul_le_mul_of_nonneg_left (hh hle) (hg _)
  simp only [he,mul_assoc]
  exact harris_anti hp hf ha

end
end DiceReroute

namespace DiceReroute
noncomputable section

/-! After clearing the positive denominators, use homogeneous coordinates
    for the interval in x. The two substitutions for u split it at 5/3. -/

private def form (b U m T A : ℝ) : ℝ :=
  let Y := m*U^2 + 2*T*b
  let K := Y + m*b^2
  U^8*Y*(T*(T+2*b*m)*K + b^4*m^3) - 42*A^2*K*b^4*m

private def front (b U m T : ℝ) : ℝ :=
  (U-b)*((U+3*b)*T*U + b^2*(U-b)*m)

private def back (b U m T : ℝ) : ℝ :=
  (U^2-b^2)*(T*U + b*(U-b)*m)

private def cert (b k : ℝ) : Prop :=
  ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    0 ≤ form b (b+2*k) (r+s) (k*r) (front b (b+2*k) (r+s) (k*r)) ∧
    0 ≤ form b (b+2*k) (r+s) (k*(r+2*s)) (back b (b+2*k) (r+s) (k*(r+2*s)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma cert_low (z : ℝ) (hz : 0 ≤ z) : cert (3+z) 1 := by
  intro r s hr hs
  constructor <;> simp only [form, front, back] <;> ring_nf <;> positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma cert_high (z : ℝ) (hz : 0 ≤ z) : cert 3 (1+z) := by
  intro r s hr hs
  constructor <;> simp only [form, front, back] <;> ring_nf <;> positivity

private lemma choose_scale {u : ℝ} (hu : 1 < u) :
    ∃ b k : ℝ, 0 < b ∧ 0 < k ∧ b+2*k = b*u ∧ cert b k := by
  have hv : 0 < u-1 := by linarith
  by_cases h : 3*(u-1) ≤ 2
  · let z := 2/(u-1)-3
    have hz : 0 ≤ z := sub_nonneg.mpr ((le_div_iff₀ hv).2 h)
    refine ⟨3+z, 1, by positivity, by norm_num, ?_, cert_low z hz⟩
    unfold z
    field_simp
    <;> ring
  · let z := 3*(u-1)/2-1
    have hz : 0 ≤ z := by unfold z; linarith
    refine ⟨3, 1+z, by norm_num, by positivity, ?_, cert_high z hz⟩
    unfold z
    ring

private lemma decode {u b x a : ℝ} (hb : 0 < b) (hu : 0 < u) (hx : 0 ≤ x)
    (hp : 0 ≤ form b (b*u) 1 (b*x) (b^4*u^2*a)) :
    42*a^2 ≤ u^4 * (x*(x+2)*(u^2+2*x)+(u^2+2*x)/(u^2+2*x+1)) := by
  let Y := u^2 + 2*x
  let X := x*(x+2)
  have hy : 0 < Y+1 := by unfold Y; positivity
  have he : form b (b*u) 1 (b*x) (b^4*u^2*a) =
      b^14*u^4 * (u^4*Y*(X*(Y+1)+1) - 42*a^2*(Y+1)) := by
    simp only [form, Y, X]
    ring
  rw [he] at hp
  have he' : 0 ≤ u^4*Y*(X*(Y+1)+1) - 42*a^2*(Y+1) := by
    by_contra! hn
    exact (not_lt.mpr hp) (mul_neg_of_pos_of_neg (by positivity) hn)
  calc
    42*a^2 ≤ u^4*Y*(X*(Y+1)+1)/(Y+1) := (le_div_iff₀ hy).2 (sub_nonneg.mp he')
    _ = u^4 * (X*Y + Y/(Y+1)) := by field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem scalar {u x d : ℝ} (hu : 1 < u) (hd : 0 ≤ d) (hx : d ≤ x)
    (hb : x+d ≤ u-1) :
    42*(d*(u-1/u)+(1+x-1/u)^2-d^2)^2 ≤
      u^4 * (x*(x+2)*(u^2+2*x)+(u^2+2*x)/(u^2+2*x+1)) := by
  have hu0 : 0 < u := by linarith
  have hx0 := hd.trans hx
  have hrec : 1/u ≤ 1 := (div_le_iff₀ hu0).2 (by linarith)
  let m := min x (u-1-x)
  have hm : d ≤ m := le_min hx (by linarith)
  have hm0 := hd.trans hm
  have hmx : m ≤ x := min_le_left _ _
  have hmu : m ≤ u-1-x := min_le_right _ _
  let J (v : ℝ) := v*(u-1/u)+(1+x-1/u)^2-v^2
  have hj : 0 ≤ J d := by
    have h₁ : 0 ≤ d*(u-1/u) := mul_nonneg hd (by linarith)
    have h₂ := pow_le_pow_left₀ hd (show d ≤ 1+x-1/u by linarith) 2
    unfold J
    linarith only [h₁,h₂]
  have hjm : J d ≤ J m := by
    have h₁ : 0 ≤ (m-d)*(u-1/u-m-d) := mul_nonneg (sub_nonneg.mpr hm) (by linarith)
    unfold J
    nlinarith only [h₁]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj hjm 2)
    (by norm_num : (0:ℝ) ≤ 42)).trans ?_
  obtain ⟨b,k,hb0,hk,he,hcert⟩ := choose_scale hu
  let r := b*m/k
  let s := 1-r
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hk).2
    linarith only [he, mul_le_mul_of_nonneg_left (show 2*m ≤ u-1 by linarith) hb0.le]
  have hrs : r+s = 1 := by unfold s; ring
  have hkr : k*r = b*m := by unfold r; field_simp <;> ring
  obtain ⟨hA,hB⟩ := hcert r s hr hs
  apply decode hb0 hu0 hx0
  by_cases h : x ≤ u-1-x
  · have hm' : m = x := min_eq_left h
    have hf : front b (b*u) 1 (b*x) = b^4*u^2*J m := by
      simp only [front, J, hm']
      field_simp
      <;> ring
    rwa [he,hrs,hkr,hm',hf] at hA
  · have hm' : m = u-1-x := min_eq_right (le_of_not_ge h)
    have ht : k*(r+2*s) = b*x := by
      unfold s
      rw [hm'] at hkr
      linarith only [he,hkr]
    have hf : back b (b*u) 1 (b*x) = b^4*u^2*J m := by
      simp only [back, J, hm']
      field_simp
      <;> ring
    rwa [he,hrs,ht,hf] at hB

end
end DiceReroute

namespace DiceReroute

/-- Clearing r*s leaves a sum of three squares and a monotone remainder. -/
lemma middle_cost {r s M N d l X A : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hdl : d ≤ l) (hd2 : d^2 = M*N)
    (hrN : r ≤ N) (hsM : s ≤ M) (hA : A = M+N) (hX : X = A+d^2) :
    X*(l^2+A) ≤ (r+s+r*s)*((d*l)^2/(r*s)+M^2/s+N^2/r) := by
  have hgap : 0 ≤ (r+s+r*s)*d^2-r*s*X := by
    rw [hX,hA,hd2]
    nlinarith only [mul_nonneg (mul_pos hM hs).le (sub_nonneg.mpr hrN),
      mul_nonneg (mul_pos hN hr).le (sub_nonneg.mpr hsM)]
  have hl : 0 ≤ l^2-d^2 := by nlinarith
  have hclear : r*s*((d*l)^2/(r*s)+M^2/s+N^2/r) =
      (d*l)^2+r*M^2+s*N^2 := by field_simp <;> ring
  apply le_of_mul_le_mul_left _ (mul_pos hr hs)
  rw [mul_left_comm (r*s) (r+s+r*s),hclear]
  apply sub_nonneg.mp
  calc
    (0:ℝ) ≤ s*(d^2-M*r)^2 + r*(d^2-N*s)^2 + (M*r-N*s)^2 +
        ((r+s+r*s)*d^2-r*s*X)*(l^2-d^2) :=
      add_nonneg (by positivity) (mul_nonneg hgap hl)
    _ = _ := by rw [hX,hA]; ring

/-- The slope condition for the rational numerator. The variable z is
the reciprocal of u in the application. -/
lemma middle_slope {d D u z : ℝ} (hd : 0 < d) (hu : 0 < u)
    (hDlo : 1+d ≤ D) (huD : D+d ≤ u) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (1-z^2)*d*(D^2-d^2) ≤ u*((D-z)^2-d^2) := by
  let a := (1-z^2)*d
  let c := D-1-d
  have hc : 0 ≤ c := by unfold c; linarith
  have hw : 0 ≤ 1-z := sub_nonneg.mpr hz1
  have had : a ≤ d := by
    unfold a
    nlinarith only [mul_nonneg (sq_nonneg z) hd.le]
  have ha' : a ≤ 2*(1-z)*d := by
    unfold a
    nlinarith only [mul_nonneg (sq_nonneg (1-z)) hd.le]
  have hbase : a*(1+2*d) ≤ u*((1-z)*(2*d+(1-z))) := by
    calc
      a*(1+2*d) ≤ (2*(1-z)*d)*u :=
        mul_le_mul ha' (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hu.le (sq_nonneg (1-z))]
  have hstep : a*(2+2*d+c) ≤ u*(2*d+2*(1-z)+c) := by
    calc
      a*(2+2*d+c) ≤ d*(2+2*d+c) :=
        mul_le_mul_of_nonneg_right had (by positivity)
      _ ≤ _ := by
        have h₁ : 0 ≤ u-1-d := by linarith
        have h₂ : 0 ≤ u-d := by linarith
        nlinarith only [mul_nonneg hd.le h₁, mul_nonneg hc h₂, mul_nonneg hu.le hw]
  calc
    (1-z^2)*d*(D^2-d^2) = a*(1+2*d) + c*(a*(2+2*d+c)) := by
      unfold a c
      ring
    _ ≤ u*((1-z)*(2*d+(1-z))) + c*(u*(2*d+2*(1-z)+c)) :=
      add_le_add hbase (mul_le_mul_of_nonneg_left hstep hc)
    _ = _ := by unfold c; ring

/-- Compare the squared ratios directly, without differentiating. -/
lemma middle_ratio {u l a b K : ℝ} (hu : 0 < u) (hul : u ≤ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : a*K ≤ u*b) :
    (a*l+b)^2*(u^2+K) ≤ (a*u+b)^2*(l^2+K) := by
  have hl := hu.trans_le hul
  have hh : 0 ≤ l-u := sub_nonneg.mpr hul
  have hgap : 0 ≤ u*b-a*K := sub_nonneg.mpr hk
  apply sub_nonneg.mp
  calc
    (0:ℝ) ≤ (l-u)*((u*b-a*K)*((a*u+b)+(a*l+b))+(l-u)*b*(a*u+b)) :=
      mul_nonneg hh (add_nonneg (mul_nonneg hgap (by positivity)) (by positivity))
    _ = _ := by ring

lemma middle_square {X Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) (ht1 : t ≤ 1) :
    4*(X*Y+Y/(Y+1))*t ≤ (1+X*t)^2*(Y+t) := by
  have hh : 0 ≤ 1-t := sub_nonneg.mpr ht1
  apply sub_nonneg.mp
  calc
    (0:ℝ) ≤ (1-t)*Y*(1-X*t)^2+t/(Y+1)*((Y+1)*X*t+1-Y)^2 := by positivity
    _ = _ := by field_simp <;> ring

lemma middle_sqrt {B J V Z W t K l u : ℝ}
    (hJ : 0 ≤ J) (hV : 0 < V) (hZ : 0 < Z) (hW : 0 < W) (ht : 0 < t)
    (hcost : l^2+K ≤ t*Z)
    (hratio : B^2*(u^2+K) ≤ J^2*(l^2+K))
    (hsquare : 4*W*t ≤ V^2*(u^2+K)) :
    2*B*Real.sqrt W ≤ J*V*Real.sqrt Z := by
  have hbig : 4*B^2*W ≤ J^2*V^2*Z := by
    apply le_of_mul_le_mul_left _ ht
    calc
      t*(4*B^2*W) = B^2*(4*W*t) := by ring
      _ ≤ B^2*(V^2*(u^2+K)) := mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
      _ = V^2*(B^2*(u^2+K)) := by ring
      _ ≤ V^2*(J^2*(l^2+K)) := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
      _ ≤ V^2*(J^2*(t*Z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcost (sq_nonneg _)) (sq_nonneg _)
      _ = t*(J^2*V^2*Z) := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hW.le, mul_pow, mul_pow, Real.sq_sqrt hZ.le]
  nlinarith only [hbig]

/-- Scalar reduction from the four exterior cell masses to the
three-parameter bound. -/
theorem scalar_middle {r s M N u d D L : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hM : 0 < M) (hN : 0 < N)
    (hu : 0 < u) (hd : 0 < d) (hD : 0 < D) (hL : 0 < L)
    (hDlo : 1+d ≤ D) (huD : D+d ≤ u) (hLu : d*u ≤ L)
    (hd2 : d^2 = M*N) (hD2 : D^2 = (1+M)*(1+N)) (hrN : r ≤ N) (hsM : s ≤ M) :
    let X := D^2-1
    let Y := u^2+2*(D-1)
    let J := d*(u-1/u)+(D-1/u)^2-d^2
    (8*((1-1/u^2)*L+(D-1/u)^2-d^2)/u^2) /
      ((1+r)*(1+s)*Real.sqrt (L^2/(r*s)+M^2/s+N^2/r+1)) ≤
      4*J/(u^2*Real.sqrt (X*Y+Y/(Y+1))) := by
  let X := D^2-1
  let Y := u^2+2*(D-1)
  let J := d*(u-1/u)+(D-1/u)^2-d^2
  let A := M+N
  let t := (r+s+r*s)/X
  let l := L/d
  let z := 1/u
  let a := (1-z^2)*d
  let b := (D-z)^2-d^2
  let K := A+t
  let Z := L^2/(r*s)+M^2/s+N^2/r+1
  let V := (1+r)*(1+s)
  let W := X*Y+Y/(Y+1)
  have hXA : X = A+d^2 := by unfold X A; rw [hD2,hd2]; ring
  have hX : 0 < X := by rw [hXA]; unfold A; positivity
  have hY : 0 < Y := by
    have hm : 0 < D-1 := by linarith
    unfold Y
    positivity
  have hW : 0 < W := by unfold W; positivity
  have hV : 0 < V := by unfold V; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have ht : 0 < t := by unfold t; positivity
  have hxt : X*t = r+s+r*s := by unfold t; field_simp
  have ht1 : t ≤ 1 := by
    unfold t
    apply (div_le_one hX).mpr
    rw [hXA,hd2]
    unfold A
    nlinarith only [hrN,hsM,mul_le_mul hrN hsM hs.le hN.le]
  have hvt : V = 1+X*t := by rw [hxt]; unfold V; ring
  have hul : u ≤ l := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
  have hdl : d ≤ l := le_trans (by linarith : d ≤ u) hul
  have hcost : l^2+K ≤ t*Z := by
    have hc := middle_cost (A := A) (X := X) hr hs hM hN hd hdl hd2 hrN hsM rfl hXA
    have hdl' : d*l = L := by unfold l; field_simp
    rw [hdl'] at hc
    have hs' : l^2+A ≤ t*(L^2/(r*s)+M^2/s+N^2/r) := by
      apply le_of_mul_le_mul_left _ hX
      rw [← mul_assoc X t, hxt]
      exact hc
    unfold K Z
    nlinarith only [hs']
  have hz : 0 ≤ z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_one hu).mpr (by linarith)
  have ha : 0 ≤ a := mul_nonneg (by nlinarith) hd.le
  have hb : 0 ≤ b := by
    have hdz : d ≤ D-z := by linarith
    unfold b
    exact sub_nonneg.mpr (pow_le_pow_left₀ hd.le hdz 2)
  have hJu : J = a*u+b := by
    unfold J a b z
    field_simp <;> ring
  have hBl : (1-1/u^2)*L+(D-1/u)^2-d^2 = a*l+b := by
    unfold a b l z
    field_simp <;> ring
  have hJ : 0 ≤ a*u+b := by positivity
  have hk : a*K ≤ u*b := by
    have hK : K ≤ D^2-d^2 := by
      unfold K
      have he : D^2-1 = A+d^2 := hXA
      linarith only [he,ht1]
    exact (mul_le_mul_of_nonneg_left hK ha).trans (middle_slope hd hu hDlo huD hz hz1)
  have hYle : Y+t ≤ u^2+K := by
    have hs' : 0 ≤ (D-(1+d))*(D-1+d) :=
      mul_nonneg (sub_nonneg.mpr hDlo) (by linarith)
    have he : D^2-1 = A+d^2 := hXA
    unfold Y K
    nlinarith only [hs',he]
  have hsquare : 4*W*t ≤ V^2*(u^2+K) := by
    rw [hvt]
    exact (middle_square (X := X) hY ht ht1).trans
      (mul_le_mul_of_nonneg_left hYle (sq_nonneg _))
  have hsqrt := middle_sqrt hJ hV hZ hW ht hcost (middle_ratio hu hul ha hb hk) hsquare
  change (8*((1-1/u^2)*L+(D-1/u)^2-d^2)/u^2)/(V*Real.sqrt Z) ≤
    4*J/(u^2*Real.sqrt W)
  rw [hJu,hBl]
  apply (div_le_div_iff₀ (show 0 < V*Real.sqrt Z by positivity)
    (show 0 < u^2*Real.sqrt W by positivity)).mpr
  calc
    8*(a*l+b)/u^2*(u^2*Real.sqrt W) = 4*(2*(a*l+b)*Real.sqrt W) := by
      field_simp <;> ring
    _ ≤ 4*((a*u+b)*V*Real.sqrt Z) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = 4*(a*u+b)*(V*Real.sqrt Z) := by ring

end DiceReroute

namespace DiceReroute

set_option maxHeartbeats 1000000 in
/-- For a normalized exterior Tails table, failure of the pair replacement
and the two one-sided trigger comparisons give the geometric constraints
and a bound on the normalized Tails payoff. -/
theorem pareto {p a L M N S u d D : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hS : S = L+M+N+1)
    (h1 : p*(1-a)*M+(1-p)*a*N < (1-p)*(1-a))
    (h2 : 1+N ≤ p*S) (h3 : 1+M ≤ a*S)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hu2 : u^2*(p*a)=1) (hd2 : d^2=M*N) (hD2 : D^2=(1+M)*(1+N)) :
    1+d ≤ D ∧ 1 < u ∧ D+d ≤ u ∧ d*u ≤ L ∧ 0 < L ∧
      (1-p*a)*L+(1-p)*M+(1-a)*N+(1-p)*(1-a) ≤
        (1-1/u^2)*L+(D-1/u)^2-d^2 := by
  have hpq : 0 < 1-p := sub_pos.mpr hp'
  have hab : 0 < 1-a := sub_pos.mpr ha'
  have hpM : p*(1+M) < 1 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right h hab.le
    have hz : 0 ≤ (1-p)*a*N := by positivity
    nlinarith only [h1,h',hz]
  have haN : a*(1+N) < 1 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right h hpq.le
    have hz : 0 ≤ p*(1-a)*M := by positivity
    nlinarith only [h1,h',hz]
  have hsum : 2*d ≤ M+N := by
    apply le_of_sq_le_sq _ (add_nonneg hM hN)
    nlinarith only [hd2,sq_nonneg (M-N)]
  have hDd : 1+d ≤ D := by
    apply le_of_sq_le_sq _ hD
    nlinarith only [hD2,hd2,hsum]
  have hprod : p*(1+M)*(a*(1+N)) = D^2*(p*a) := by rw [hD2]; ring
  have hDu : D < u := by
    have hlt : p*(1+M)*(a*(1+N)) < 1 :=
      (mul_lt_mul_of_pos_right hpM (by positivity : 0 < a*(1+N))).trans
        (by simpa only [one_mul] using haN)
    by_contra! h
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h 2)
      (mul_nonneg hp.le ha.le)
    linarith only [he,hlt,hprod,hu2]
  have hu1 : 1 < u := by linarith only [hDd,hd,hDu]
  have hu0 : 0 < u := by linarith only [hu1]
  have hpa : p*a = 1/u^2 := by
    apply (eq_div_iff (by positivity : u^2 ≠ 0)).2
    rw [mul_comm]
    exact hu2
  -- The product of the two weighted row and column sums is fixed.
  have ham : 2*(D/u) ≤ p*(1+M)+a*(1+N) := by
    have he : (D/u)^2 = p*(1+M)*(a*(1+N)) := by
      rw [div_pow,hprod,hpa]
      ring
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [he,sq_nonneg (p*(1+M)-a*(1+N))]
  have hbeta : (1-p)*M+(1-a)*N+(1-p)*(1-a) ≤ (D-1/u)^2-d^2 := by
    have he : (D-1/u)^2-d^2 = 1+M+N-2*(D/u)+p*a := by
      rw [sub_sq,hD2,hd2,hpa]
      ring
    rw [he]
    linarith only [ham]
  have hstrict : (1-p*a)*(M+N) < (D-1/u)^2-d^2 := by
    apply lt_of_lt_of_le _ hbeta
    nlinarith only [h1]
  rw [hpa] at hstrict
  have hdiff : u^2 * ((D-1/u)^2-d^2 - (1-1/u^2)*(M+N)) =
      (u-D)^2-d^2 + (u^2-1)*(D^2-d^2-1-M-N) := by
    field_simp
    <;> ring
  have hz : D^2-d^2-1-M-N = 0 := by linarith only [hD2,hd2]
  rw [hz,mul_zero,add_zero] at hdiff
  have hsq : d^2 < (u-D)^2 := by
    apply sub_pos.mp
    rw [← hdiff]
    exact mul_pos (pow_pos hu0 2) (sub_pos.mpr hstrict)
  have hdu : d < u-D := by
    by_contra! h
    exact (not_lt.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hDu.le) h 2)) hsq
  -- Multiplying the two one-sided comparisons gives the lower bound on L.
  have hs0 : 0 ≤ S := by rw [hS]; positivity
  have hDS : D*u ≤ S := by
    have he : D^2 ≤ p*a*S^2 := by
      rw [hD2]
      have hmul := mul_le_mul h3 h2 (by positivity) (by positivity)
      linarith only [hmul]
    apply le_of_sq_le_sq _ hs0
    rw [mul_pow]
    calc
      D^2*u^2 ≤ p*a*S^2*u^2 := mul_le_mul_of_nonneg_right he (sq_nonneg u)
      _ = u^2*(p*a)*S^2 := by ring
      _ = S^2 := by rw [hu2,one_mul]
  have hlow : D*(u-D)+d^2 ≤ L := by linarith only [hDS,hD2,hd2,hS]
  have hLd : d*u < L := by
    have he := mul_pos (show 0 < D-d by linarith only [hDd])
      (show 0 < u-D-d by linarith only [hdu])
    nlinarith only [he,hlow]
  refine ⟨hDd,hu1,by linarith only [hdu],hLd.le,
    lt_of_le_of_lt (mul_nonneg hd hu) hLd,?_⟩
  rw [hpa]
  linarith only [hbeta]

end DiceReroute
namespace DiceReroute

private lemma scalar_threshold {J W u : ℝ}
    (hu : 0 < u) (hW : 0 < W) (h : 42*J^2 ≤ u^4*W) :
    4*J/(u^2*Real.sqrt W) < DiceStep.threshold := by
  have ht : 0 < DiceStep.threshold := by norm_num [DiceStep.threshold]
  have hc : (16:ℝ) < 42*DiceStep.threshold^2 := by norm_num [DiceStep.threshold]
  have hs := mul_lt_mul_of_pos_right hc (show 0 < u^4*W by positivity)
  rw [div_lt_iff₀ (show 0 < u^2*Real.sqrt W by positivity)]
  by_contra! hbad
  have hsq := pow_le_pow_left₀ (by positivity) hbad 2
  simp only [mul_pow,Real.sq_sqrt hW.le] at hsq
  linarith only [h,hs,hsq]

lemma scalar_strict {u D d : ℝ} (hu : 1 < u) (hd : 0 < d)
    (hDlo : 1+d ≤ D) (huD : D+d ≤ u) :
    let X := D^2-1
    let Y := u^2+2*(D-1)
    let J := d*(u-1/u)+(D-1/u)^2-d^2
    4*J/(u^2*Real.sqrt (X*Y+Y/(Y+1))) < DiceStep.threshold := by
  have h := scalar (x := D-1) hu hd.le (by linarith) (by linarith)
  rw [show 1+(D-1)=D by ring,show (D-1)*(D-1+2)=D^2-1 by ring] at h
  have hu0 : 0 < u := by linarith
  have hx : 0 < D^2-1 := by nlinarith only [hd,hDlo,sq_nonneg (D-1)]
  have hy : 0 < u^2+2*(D-1) := by linarith only [hd,hDlo,sq_nonneg u]
  exact scalar_threshold hu0 (by positivity) h

/-- Failure of the Pareto replacement forces the normalized bound below the threshold. -/
theorem scalar_end {r s L M N p a : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrN : r ≤ N) (hsM : s ≤ M)
    (hL : 0 ≤ L) (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1)
    (h1 : p*(1-a)*M+(1-p)*a*N < (1-p)*(1-a))
    (h2 : 1+N ≤ p*(L+M+N+1)) (h3 : 1+M ≤ a*(L+M+N+1)) :
    8*(p*a)*((1-p*a)*L+(1-p)*M+(1-a)*N+(1-p)*(1-a)) /
      ((1+r)*(1+s)*Real.sqrt (L^2/(r*s)+M^2/s+N^2/r+1)) < DiceStep.threshold := by
  have hM := hs.trans_le hsM
  have hN := hr.trans_le hrN
  let u := Real.sqrt (1/(p*a))
  let D := Real.sqrt ((1+M)*(1+N))
  let d := Real.sqrt (M*N)
  have hu : 0 < u := by unfold u; positivity
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 < d := by unfold d; positivity
  have hu2 : u^2*(p*a) = 1 := by
    unfold u
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hd2 : d^2 = M*N := Real.sq_sqrt (by positivity)
  have hD2 : D^2 = (1+M)*(1+N) := Real.sq_sqrt (by positivity)
  obtain ⟨hDlo,hu1,huD,hLu,hLp,hβ⟩ :=
    pareto (S := L+M+N+1) hp hp' ha ha' hL hM.le hN.le rfl h1 h2 h3
      hu.le hd.le hD.le hu2 hd2 hD2
  have hm := scalar_middle hr hs hM hN hu hd hD hLp hDlo huD hLu hd2 hD2 hrN hsM
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hm (scalar_strict hu1 hd hDlo huD))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 8*(u^2*(p*a))*((1-p*a)*L+(1-p)*M+(1-a)*N+(1-p)*(1-a)) := by ring
    _ ≤ _ := by
      rw [hu2,mul_one]
      exact mul_le_mul_of_nonneg_left hβ (by norm_num)

end DiceReroute

/-! Normalize the four exterior contributions before the scalar estimate. -/
namespace DiceReroute
noncomputable section

theorem repay {m : ℕ} {R H T P Q c u v L M N W : ℝ}
    (hc : 0 < c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hW : 0 < W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hHT : 4^m * (H*T) ≤ 1)
    (hPR : P ≤ c*R) (hR : R^2 ≤ (u*v)*H)
    (hB : L^2/((1-u)*(1-v)) + M^2/(u*(1-v)) + N^2/((1-u)*v) + W^2/(u*v) ≤ T) :
    let r := (1-u)/u
    let s := (1-v)/v
    2^(m+3)*P*Q ≤ 8*c*(Q/W) /
      ((1+r)*(1+s)*Real.sqrt ((L/W)^2/(r*s) + (M/W)^2/s + (N/W)^2/r + 1)) := by
  let r := (1-u)/u
  let s := (1-v)/v
  let B := (L/W)^2/(r*s) + (M/W)^2/s + (N/W)^2/r + 1
  change 2^(m+3)*P*Q ≤ 8*c*(Q/W) / ((1+r)*(1+s)*Real.sqrt B)
  have huv := mul_pos hu hv
  have hr : 0 < r := div_pos (sub_pos.mpr hu') hu
  have hs : 0 < s := div_pos (sub_pos.mpr hv') hv
  have hb : 0 < B := by unfold B; positivity
  have hru : u*r = 1-u := mul_div_cancel₀ _ hu.ne'
  have hsv : v*s = 1-v := mul_div_cancel₀ _ hv.ne'
  have hprod : (1+r)*(1+s) = 1/(u*v) := by
    apply mul_right_cancel₀ huv.ne'
    rw [div_mul_cancel₀ _ huv.ne']
    calc
      (1+r)*(1+s)*(u*v) = (u+u*r)*(v+v*s) := by ring
      _ = 1 := by rw [hru,hsv]; ring
  have hnorm : W^2 * B ≤ (u*v)*T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB huv.le)
    apply le_of_eq
    unfold B
    rw [← hru,← hsv]
    field_simp
    <;> ring
  have hPH : P^2 ≤ c^2 * ((u*v)*H) := by
    calc
      P^2 ≤ (c*R)^2 := pow_le_pow_left₀ hP hPR 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  have hmain : (2 : ℝ)^m * P * W * Real.sqrt B ≤ c * (u*v) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    have hpow : ((2 : ℝ)^m)^2 = (4 : ℝ)^m := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    calc
      ((2 : ℝ)^m * P * W * Real.sqrt B)^2 = 4^m * (P^2 * (W^2 * B)) := by
        rw [mul_pow,mul_pow,mul_pow,hpow,Real.sq_sqrt hb.le]
        ring
      _ ≤ 4^m * (c^2 * ((u*v)*H) * ((u*v)*T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPH hnorm (by positivity) (by positivity))
          (by positivity)
      _ = (c*(u*v))^2 * (4^m * (H*T)) := by ring
      _ ≤ (c*(u*v))^2 * 1 :=
        mul_le_mul le_rfl hHT (mul_nonneg (by positivity) (mul_nonneg hH hT)) (sq_nonneg _)
      _ = _ := mul_one _
  apply (le_div_iff₀ (show 0 < (1+r)*(1+s)*Real.sqrt B by positivity)).2
  rw [hprod]
  calc
    2^(m+3)*P*Q*(1/(u*v)*Real.sqrt B) =
        (2^m * P * W * Real.sqrt B) * (8*(Q/W)/(u*v)) := by
      rw [pow_add]
      field_simp
      <;> ring
    _ ≤ (c*(u*v)) * (8*(Q/W)/(u*v)) :=
      mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = 8*c*(Q/W) := by field_simp <;> ring

end
end DiceReroute

namespace DiceReroute
noncomputable section

private def payT (L M N W p a z : ℝ) :=
  (1-p*a)*L + ((1-p*a)-z*p*(1-a))*M + ((1-p*a)-z*(1-p)*a)*N +
    ((1-p*a)-z*(p*(1-a)+(1-p)*a))*W

private lemma near_one {p c t : ℝ} (hp : p < 1)
    (hc : ∀ z : ℝ, p < z → z < 1 → z*c ≤ t) : c ≤ t := by
  by_contra! hn
  by_cases h : 0 < c
  · have ht : t/c < 1 := (div_lt_iff₀ h).2 (by simpa only [one_mul] using hn)
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hp ht)
    obtain ⟨hpz,htz⟩ := max_lt_iff.mp hz
    exact (not_lt.mpr (hc z hpz hz')) ((div_lt_iff₀ h).1 htz)
  · obtain ⟨z,hz,hz'⟩ := exists_between hp
    have h' := mul_le_mul_of_nonpos_right hz'.le (le_of_not_gt h)
    linarith only [hn,h',hc z hz hz']

set_option maxHeartbeats 600000 in
theorem trigger {h L M N W p a : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1) (hh : 0 ≤ h)
    (hopt : ∀ x y z, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → p*a*h ≤ x*y*z*h →
      payT L M N W x y z ≤ payT L M N W p a 1) :
    W+N ≤ p*(L+M+N+W) ∧ W+M ≤ a*(L+M+N+W) := by
  constructor
  · apply near_one hp'
    intro z hpz hz
    have hz0 := hp.trans hpz
    have hx : p/z ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hp.le hz0.le, (div_le_iff₀ hz0).2 (by simpa using hpz.le)⟩
    have hH : p*a = p/z*a*z := by field_simp <;> ring
    have hT := hopt (p/z) a z hx ⟨ha.le,ha'.le⟩ ⟨hz0.le,hz.le⟩
      (mul_le_mul_of_nonneg_right hH.le hh)
    have he : z*(payT L M N W (p/z) a z - payT L M N W p a 1) =
        (1-z)*a*(z*(W+N)-p*(L+M+N+W)) := by
      unfold payT
      field_simp
      <;> ring
    have hle := mul_nonpos_of_nonneg_of_nonpos hz0.le (sub_nonpos.mpr hT)
    rw [he] at hle
    by_contra! hn
    exact (not_lt.mpr hle) (mul_pos (mul_pos (sub_pos.mpr hz) ha) (sub_pos.mpr hn))
  · apply near_one ha'
    intro z haz hz
    have hz0 := ha.trans haz
    have hy : a/z ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg ha.le hz0.le, (div_le_iff₀ hz0).2 (by simpa using haz.le)⟩
    have hH : p*a = p*(a/z)*z := by field_simp <;> ring
    have hT := hopt p (a/z) z ⟨hp.le,hp'.le⟩ hy ⟨hz0.le,hz.le⟩
      (mul_le_mul_of_nonneg_right hH.le hh)
    have he : z*(payT L M N W p (a/z) z - payT L M N W p a 1) =
        (1-z)*p*(z*(W+M)-a*(L+M+N+W)) := by
      unfold payT
      field_simp
      <;> ring
    have hle := mul_nonpos_of_nonneg_of_nonpos hz0.le (sub_nonpos.mpr hT)
    rw [he] at hle
    by_contra! hn
    exact (not_lt.mpr hle) (mul_pos (mul_pos (sub_pos.mpr hz) hp) (sub_pos.mpr hn))

theorem trigger_failure {L M N W p a : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ha : 0 < a) (ha' : a < 1)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hW : 0 ≤ W)
    (ht : W+N ≤ p*(L+M+N+W) ∧ W+M ≤ a*(L+M+N+W))
    (hf : (1-p*a)*(L+M+N) < payT L M N W p a 1) :
    0 < W ∧ 0 < L ∧ p*(1-a)*M+(1-p)*a*N < (1-p)*(1-a)*W := by
  have h₁ : 0 < 1-p := sub_pos.mpr hp'
  have h₂ : 0 < 1-a := sub_pos.mpr ha'
  have hfail : p*(1-a)*M+(1-p)*a*N < (1-p)*(1-a)*W := by
    unfold payT at hf
    linarith only [hf]
  refine ⟨lt_of_le_of_ne hW ?_,lt_of_le_of_ne hL ?_,hfail⟩
  · intro he
    rw [← he,mul_zero] at hfail
    exact (not_lt.mpr (by positivity)) hfail
  · intro he
    have h := mul_le_mul_of_nonneg_left ht.1 h₂.le
    rw [← he] at h
    have hnonneg := mul_nonneg h₁.le hN
    linarith only [h,hfail,hnonneg]

end
end DiceReroute

namespace DiceReroute
open DiceSort DiceOpt DiceChord DiceGlobal DicePrivate DiceHub DiceFinner Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}

private structure Tri (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k

namespace Tri

private abbrev Toss (n : ℕ) := Die n → Fin 2
private abbrev Fn (n : ℕ) := Toss n → ℝ
private abbrev Sheet (n : ℕ) := Gate (Fin n) (Die n)
private abbrev Out (t : Tri n) := Outside t.i t.j t.k

variable (t : Tri n) {p : Die n → ℝ} {g : Sheet n} {F G : Fn n}

private def sees (F : Fn n) : Prop :=
  ∀ x y : Toss n, (∀ e : Die n, vis t.i t.j t.k none e → x e = y e) → F x = F y

private def plug (g : Sheet n) (F : Fn n) : Gate (Option t.Out) (Die n)
  | none => F
  | some l => g l.val

private def ext (g : Sheet n) (b : Fin 2) (x : Toss n) : ℝ :=
  ∏ l : t.Out, pick b (g l.val x)

private def joint (p : Die n → ℝ) (g : Sheet n) (b : Fin 2) (F : Fn n) :=
  ev (fun x => F x * t.ext g b x) p

lemma card : Fintype.card t.Out + 3 = n :=
  outside_card _ _ _ t.hij t.hik t.hjk

lemma local_plug (hg : Valid (incidence n) g) (hF : t.sees F) :
    Local (vis t.i t.j t.k) (t.plug g F) := by
  rintro (_|l)
  · exact hF
  · exact hg.1 l.val

lemma plug_H (p : Die n → ℝ) (g : Sheet n) (F : Fn n) :
    binaryHeads p (t.plug g F) = t.joint p g 1 F := by
  apply congrArg (fun X => ev X p)
  funext x
  simp [Fintype.prod_option,plug,ext,pick]

lemma plug_T (p : Die n → ℝ) (g : Sheet n) (F : Fn n) :
    binaryTails p (t.plug g F) = t.joint p g 0 (fun x => 1-F x) := by
  apply congrArg (fun X => ev X p)
  funext x
  simp [Fintype.prod_option,plug,ext,pick]

lemma can_merge {m : ℕ} (t : Tri (m+2)) {p : Die (m+2) → ℝ} {g : Sheet (m+2)}
    {F : Fn (m+2)} (hm : 2 ≤ m) (hp : box p) (hg : Valid (incidence _) g)
    (hF : t.sees F) (hFp : ∀ x, F x = 0 ∨ F x = 1) (hFm : Monotone F)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hH : binaryHeads p g ≤ r * t.joint p g 1 F)
    (hT : binaryTails p g ≤ (1-r) * t.joint p g 0 (fun x => 1-F x)) : Removable p g := by
  have hv : Valid (vis t.i t.j t.k) (t.plug g F) := by
    refine ⟨t.local_plug hg hF,?_,?_⟩
    · rintro (_|l)
      · exact hFp
      · exact hg.2.1 l.val
    · rintro (_|l)
      · exact hFm
      · exact hg.2.2 l.val
  have hc : Fintype.card (Option t.Out) = m := by
    rw [Fintype.card_option]
    have := t.card
    omega
  obtain ⟨U,V,hleg,hu,hv'⟩ := realize (vis_twice _ _ _) p hp hv hc hm
  rw [t.plug_H] at hu
  rw [t.plug_T] at hv'
  exact ⟨U,V,r,hleg,hr,(hH.trans (mul_le_mul_of_nonneg_left hu hr.1)).trans_eq (mul_comm _ _),
    (hT.trans (mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hr.2))).trans_eq (mul_comm _ _)⟩

private def massSq (p : Die n → ℝ) (g : Sheet n) (b : Fin 2) (l : Fin n) :=
  ev (fun x => (pick b (g l x))^2) p

lemma massSq_nn (hp : box p) (g : Sheet n) (b : Fin 2) (l : Fin n) :
    0 ≤ massSq p g b l :=
  weighted_nonneg _ (DicePart.weight_nonneg hp) _ (fun _ => sq_nonneg _)

lemma massSq_add (p : Die n → ℝ) (hg : Valid (incidence n) g) (l : Fin n) :
    massSq p g 1 l + massSq p g 0 l = 1 := by
  refine Eq.trans ?_ (weighted_const (fun e => coin (p e))
    (fun e => by simp [Fin.sum_univ_two,coin]) 1)
  unfold massSq ev weighted
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_add]
  rcases hg.2.1 l x with h|h <;> norm_num [pick,h]

private def weight (p : Die n → ℝ) (g : Sheet n) (b : Fin 2) :=
  ∏ l : t.Out, massSq p g b l.val

lemma weight_nn (hp : box p) (g : Sheet n) (b : Fin 2) :
    0 ≤ t.weight p g b := prod_nonneg (fun l _ => massSq_nn hp g b l.val)

lemma weight_le (hp : box p) (hg : Valid (incidence n) g) :
    4^(Fintype.card t.Out) * (t.weight p g 1 * t.weight p g 0) ≤ 1 := by
  have hc : (4:ℝ)^(Fintype.card t.Out) = ∏ _ : t.Out, (4:ℝ) := by simp
  unfold weight
  rw [hc,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_one
  · intro l _
    exact mul_nonneg (by norm_num) (mul_nonneg (massSq_nn hp g 1 _) (massSq_nn hp g 0 _))
  · intro l _
    have h := massSq_add p hg l.val
    nlinarith only [congrArg (fun z : ℝ => z^2) h,
      sq_nonneg (massSq p g 1 l.val - massSq p g 0 l.val)]

lemma bound (hp : box p) (hg : Valid (incidence n) g) (hF : t.sees F)
    (hf : ∀ x, 0 ≤ F x) (b : Fin 2) :
    (t.joint p g b F)^2 ≤ ev (fun x => (F x)^2) p * t.weight p g b := by
  let v : Gate (Option t.Out) (Die n) := fun l x => match l with
    | none => F x
    | some l => pick b (g l.val x)
  have hn : ∀ l x, 0 ≤ v l x := by
    rintro (_|l) x
    · exact hf x
    · change 0 ≤ pick b (g l.val x)
      rcases pick_mem b (hg.2.1 l.val x) with he|he <;> simp [he]
  have hloc : Local (vis t.i t.j t.k) v := by
    rintro (_|l) x y h
    · exact hF x y h
    · exact congrArg (pick b) (hg.1 l.val x y h)
  have h := finner _ (DicePart.weight_nonneg hp) (fun e => by simp [Fin.sum_univ_two,coin])
    (vis_twice _ _ _) v hn hloc
  simp only [Fintype.prod_option,v] at h
  exact h

private def mask4 (F G : Fn n) (l m o w : ℝ) (x : Toss n) :=
  l*((1-F x)*(1-G x)) + m*(F x*(1-G x)) + o*((1-F x)*G x) + w*(F x*G x)

private def C00 (F G : Fn n) : Fn n := fun x => (1-F x)*(1-G x)
private def C10 (F G : Fn n) : Fn n := fun x => F x*(1-G x)
private def C01 (F G : Fn n) : Fn n := fun x => (1-F x)*G x
private def C11 (F G : Fn n) : Fn n := fun x => F x*G x

lemma ev_add (p : Die n → ℝ) (F G : Fn n) :
    ev (fun x => F x + G x) p = ev F p + ev G p := by
  simp only [ev,weighted,mul_add,sum_add_distrib]

lemma ev_mask (p : Die n → ℝ) (F G : Fn n) (l m o w : ℝ) :
    ev (mask4 F G l m o w) p =
      l*ev (C00 F G) p + m*ev (C10 F G) p + o*ev (C01 F G) p + w*ev (C11 F G) p := by
  unfold mask4 C00 C10 C01 C11
  rw [ev_add,ev_add,ev_add,scale,scale,scale,scale]

lemma ev_joint (p : Die n → ℝ) (g : Sheet n) (b : Fin 2) (F G : Fn n) (l m o w : ℝ) :
    t.joint p g b (mask4 F G l m o w) =
      l*t.joint p g b (C00 F G) + m*t.joint p g b (C10 F G) +
      o*t.joint p g b (C01 F G) + w*t.joint p g b (C11 F G) := by
  unfold joint mask4 C00 C10 C01 C11
  simp only [add_mul,mul_assoc]
  rw [ev_add,ev_add,ev_add,scale,scale,scale,scale]

private def IsBit (F : Fn n) := ∀ x, F x = 0 ∨ F x = 1

lemma mask_sq (hf : IsBit F) (hg : IsBit G) (l m o w : ℝ) :
    (fun x => (mask4 F G l m o w x)^2) = mask4 F G (l^2) (m^2) (o^2) (w^2) := by
  funext x
  rcases hf x with h|h <;> rcases hg x with h'|h' <;> simp [mask4,h,h']

lemma sees_mask (hf : t.sees F) (hg : t.sees G) (l m o w : ℝ) :
    t.sees (mask4 F G l m o w) := by
  intro x y h
  simp only [mask4,hf _ _ h,hg _ _ h]

lemma nn_mask (hf : IsBit F) (hg : IsBit G) {l m o w : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (ho : 0 ≤ o) (hw : 0 ≤ w) (x : Toss n) :
    0 ≤ mask4 F G l m o w x := by
  rcases hf x with h|h <;> rcases hg x with h'|h' <;> simp [mask4,h,h',hl,hm,ho,hw]

lemma mask_table (hp : box p) (hg : Valid (incidence n) g) (hF : t.sees F) (hG : t.sees G)
    (hf : IsBit F) (hj : IsBit G)
    {L M N W a b c d : ℝ}
    (hL : t.joint p g 0 (C00 F G) = L) (hM : t.joint p g 0 (C10 F G) = M)
    (hN : t.joint p g 0 (C01 F G) = N) (hW : t.joint p g 0 (C11 F G) = W)
    (ha : ev (C00 F G) p = a) (hb : ev (C10 F G) p = b)
    (hc : ev (C01 F G) p = c) (hd : ev (C11 F G) p = d)
    (ha' : 0 < a) (hb' : 0 < b) (hc' : 0 < c) (hd' : 0 < d)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (ho : 0 ≤ N) (hw : 0 ≤ W) :
    L^2/a + M^2/b + N^2/c + W^2/d ≤ t.weight p g 0 := by
  have h := t.bound hp hg (t.sees_mask hF hG (L/a) (M/b) (N/c) (W/d))
    (nn_mask hf hj (by positivity) (by positivity) (by positivity) (by positivity)) 0
  have h1 {x y : ℝ} : x/y*x = x^2/y := by ring
  have h2 (x : ℝ) {y : ℝ} (hy : 0 < y) : (x/y)^2*y = x^2/y := by field_simp
  rw [ev_joint,mask_sq hf hj,ev_mask,hL,hM,hN,hW,ha,hb,hc,hd,
    h1,h1,h1,h1,h2 _ ha',h2 _ hb',h2 _ hc',h2 _ hd',pow_two] at h
  have ht := t.weight_nn hp g 0
  by_contra! h'
  exact (not_lt.mpr h) (mul_lt_mul_of_pos_left h' (ht.trans_lt h'))

private def Apart (F G : Fn n) := ∃ D : Die n → Prop,
  (∀ x y, (∀ e, D e → x e = y e) → F x = F y) ∧
  (∀ x y, (∀ e, ¬ D e → x e = y e) → G x = G y)

lemma Apart.symm (h : Apart F G) : Apart G F := by
  obtain ⟨D,hf,hg⟩ := h
  exact ⟨fun e => ¬ D e,hg,fun x y he => hf x y fun e h => he e (not_not.mpr h)⟩

lemma IsBit.bounded (hf : IsBit F) (x : Toss n) : F x ∈ Set.Icc (0:ℝ) 1 := by
  rcases hf x with h|h <;> simp [h]

lemma IsBit.mul (hf : IsBit F) (hg : IsBit G) : IsBit (C11 F G) := by
  intro x
  rcases hf x with h|h <;> rcases hg x with k|k <;> simp [C11,h,k]

lemma IsBit.sq (hf : IsBit F) : (fun x => F x ^ 2) = F := by
  funext x
  rcases hf x with h|h <;> simp [h]

lemma ext_bit (hg : Valid (incidence n) g) (b : Fin 2) : IsBit (t.ext g b) := by
  intro x
  by_cases h : ∃ l : t.Out, pick b (g l.val x) = 0
  · obtain ⟨l,hl⟩ := h
    exact Or.inl (prod_eq_zero (mem_univ l) hl)
  · push Not at h
    exact Or.inr (prod_eq_one (fun l _ => (pick_mem b (hg.2.1 l.val x)).resolve_left (h l)))

lemma ext_anti (hg : Valid (incidence n) g) : Antitone (t.ext g 0) := by
  intro x y h
  apply prod_le_prod
  · intro l _
    exact sub_nonneg.mpr (hg.2.1.bounded l.val y).2
  · intro l _
    exact sub_le_sub_left (hg.2.2 l.val h) 1

lemma joint_bounds (hp : box p) (hg : Valid (incidence n) g) (b : Fin 2) (hf : IsBit F) :
    t.joint p g b F ∈ Set.Icc (0:ℝ) (ev F p) := by
  constructor
  · exact weighted_nonneg _ (DicePart.weight_nonneg hp) _
      (fun x => mul_nonneg (hf.bounded x).1 ((t.ext_bit hg b).bounded x).1)
  · exact weighted_mono _ (DicePart.weight_nonneg hp)
      (fun x => mul_le_of_le_one_right (hf.bounded x).1 ((t.ext_bit hg b).bounded x).2)

lemma independent (hp : box p) (h : Apart F G) (hf : Monotone F)
    (hg : Monotone G) (hb : IsBit G) :
    ev (C11 F G) p = ev F p * ev G p := by
  obtain ⟨D,hF,hG⟩ := h
  have hi := mixed hp D hF hG hf (show Antitone (fun _ => (1:ℝ)) from antitone_const)
    (fun x => (hb.bounded x).1)
  simp only [mul_one] at hi
  exact le_antisymm hi (harris hp hf hg)

lemma decorrelate (hp : box p) (hg : Valid (incidence n) g)
    (h : Apart F G) (hf : Monotone F) (hb : IsBit G) :
    t.joint p g 0 (C11 F G) ≤ ev F p * (t.joint p g 0 (C01 F G) + t.joint p g 0 (C11 F G)) := by
  obtain ⟨D,hF,hG⟩ := h
  have hi := mixed hp D hF hG hf (t.ext_anti hg) (fun x => (hb.bounded x).1)
  refine hi.trans_eq (congrArg (fun a => ev F p * a) ?_)
  unfold joint
  rw [← ev_add]
  apply congrArg (fun X => ev X p)
  funext x
  unfold C01 C11
  ring

end Tri
end
end DiceReroute

/-! Evaluate three changed marginal probabilities against the original outer law. -/
namespace DiceReroute
open DiceOpt DiceChord DiceResample
open scoped Classical BigOperators
noncomputable section

theorem three {E : Type} [Fintype E] (p q : E → ℝ) (e f h : E)
    (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (hpq : ∀ d, d ≠ e → d ≠ f → d ≠ h → q d = p d)
    (F : (E → Fin 2) → ℝ) :
    ev F q = ev (fun x => DiceTriangle.sum3 (q e) (q f) (q h)
      (fun a b c => F (put x e f h a b c))) p := by
  let G (x : E → Fin 2) := DiceTriangle.sum3 (q e) (q f) (q h)
    (fun a b c => F (put x e f h a b c))
  let R (d : E) (a : Fin 2) := if d = e ∨ d = f ∨ d = h then (0 : Fin 2) else a
  have hG : (fun x : E → Fin 2 => G (fun d => R d (x d))) = G := by
    funext x
    unfold G
    apply congrArg (DiceTriangle.sum3 (q e) (q f) (q h))
    funext a b c
    apply congrArg F
    funext d
    by_cases hd : d = e
    · simp [put,hd]
    by_cases hd' : d = f
    · simp [put,hd,hd']
    by_cases hd'' : d = h
    · simp [put,hd,hd',hd'']
    · simp [put,R,hd,hd',hd'']
  let law (v : E → ℝ) := fun d => push (R d) (coin (v d))
  have hlaw : law q = law p := by
    funext d a
    by_cases hd : d = e ∨ d = f ∨ d = h
    · simp only [law,push,Fin.sum_univ_two,R,if_pos hd]
      by_cases ha : a = 0 <;> simp [ha,coin]
    · have he := hpq d (fun h₁ => hd (Or.inl h₁))
        (fun h₂ => hd (Or.inr (Or.inl h₂))) (fun h₃ => hd (Or.inr (Or.inr h₃)))
      simp only [law,he]
  have houter (v : E → ℝ) : weighted (law v) G = ev G v := by
    unfold law ev
    rw [weighted_push R (fun d => coin (v d)) G,hG]
  calc
    ev F q = ev G q := resample q e f h hef heh hfh F
    _ = weighted (law q) G := (houter q).symm
    _ = weighted (law p) G := by rw [hlaw]
    _ = _ := houter p

theorem three_exists {E : Type} (p : E → ℝ) (e f h : E)
    (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (hp : box p)
    {x y z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : E → ℝ, box q ∧ q e = x ∧ q f = y ∧ q h = z ∧
      (∀ d, d ≠ e → d ≠ f → d ≠ h → q d = p d) := by
  let q (d : E) := if d = e then x else if d = f then y else if d = h then z else p d
  have hq (d : E) : q d ∈ Set.Icc (0 : ℝ) 1 := by
    unfold q
    split_ifs
    · exact hx
    · exact hy
    · exact hz
    · exact ⟨hp.1 d,hp.2 d⟩
  refine ⟨q,⟨fun d => (hq d).1,fun d => (hq d).2⟩,?_,?_,?_,?_⟩
  · simp [q]
  · simp [q,Ne.symm hef]
  · simp [q,Ne.symm heh,Ne.symm hfh]
  · intro d hd hd' hd''
    simp [q,hd,hd',hd'']

end
end DiceReroute
namespace DiceReroute.Tri
open DiceSort DiceOpt DiceChord DiceGlobal DicePrivate DiceHub DiceFinner Finset
open OMA.S_matching_pennies_pairwise_shared_dice
noncomputable section

variable {n : ℕ} (t : Tri n)

private def one (a : Fin 2) : ℝ := if a = 1 then 1 else 0

private def mul3 (g : Sheet n) (e f h : Die n) (F G : Fn n) : Sheet n :=
  fun l =>
    if l = t.i then fun x => one (x e) * one (x f)
    else if l = t.j then fun x => one (x e) * one (x h) * F x
    else if l = t.k then fun x => one (x f) * one (x h) * G x
    else g l

lemma mul3_i (g : Sheet n) (e f h : Die n) (F G : Fn n) (x : Toss n) :
    t.mul3 g e f h F G t.i x = one (x e) * one (x f) := by
  simp [mul3]

lemma mul3_j (g : Sheet n) (e f h : Die n) (F G : Fn n) (x : Toss n) :
    t.mul3 g e f h F G t.j x = one (x e) * one (x h) * F x := by
  simp [mul3,t.hij.symm]

lemma mul3_k (g : Sheet n) (e f h : Die n) (F G : Fn n) (x : Toss n) :
    t.mul3 g e f h F G t.k x = one (x f) * one (x h) * G x := by
  simp [mul3,t.hik.symm,t.hjk.symm]

lemma mul3_out (g : Sheet n) (e f h : Die n) (F G : Fn n) (l : t.Out) (x : Toss n) :
    t.mul3 g e f h F G l.val x = g l.val x := by
  simp [mul3,l.property.1,l.property.2.1,l.property.2.2]

private def Mul3Row (l : Fin n) (F : Fn n) : Prop :=
  (∀ x y : Toss n, (∀ d : Die n, l ∈ d.val → x d = y d) → F x = F y) ∧
    IsBit F ∧ Monotone F

private lemma mul3_row_mul {l : Fin n} {F G : Fn n} (hf : Mul3Row l F) (hg : Mul3Row l G) :
    Mul3Row l (C11 F G) := by
  refine ⟨?_,hf.2.1.mul hg.2.1,?_⟩
  · intro x y h
    simp only [C11,hf.1 x y h,hg.1 x y h]
  · intro x y h
    exact mul_le_mul (hf.2.2 h) (hg.2.2 h) (hg.2.1.bounded x).1 (hf.2.1.bounded y).1

private lemma mul3_edge (l : Fin n) (d : Die n) (hl : l ∈ d.val) :
    Mul3Row l (fun x => one (x d)) := by
  refine ⟨fun _ _ h => congrArg one (h d hl),?_,?_⟩
  · intro x
    change one (x d) = 0 ∨ one (x d) = 1
    unfold one
    split <;> simp
  · intro x y h
    change one (x d) ≤ one (y d)
    by_cases hx : x d = 1
    · have hle := h d
      have hy : y d = 1 := (by decide : ∀ a b : Fin 2, a = 1 → a ≤ b → b = 1) _ _ hx hle
      simp [hx,hy]
    · unfold one
      rw [if_neg hx]
      split <;> norm_num

lemma mul3_valid {g : Sheet n} {e f h : Die n} {F G : Fn n}
    (hg : Valid (incidence n) g)
    (he : e.val = {t.i,t.j}) (hf : f.val = {t.i,t.k}) (hh : h.val = {t.j,t.k})
    (hFb : IsBit F) (hGb : IsBit G) (hFm : Monotone F) (hGm : Monotone G)
    (hFl : ∀ x y : Toss n, (∀ d : Die n, t.j ∈ d.val → x d = y d) → F x = F y)
    (hGl : ∀ x y : Toss n, (∀ d : Die n, t.k ∈ d.val → x d = y d) → G x = G y) :
    Valid (incidence n) (t.mul3 g e f h F G) := by
  have rows (l : Fin n) : Mul3Row l (t.mul3 g e f h F G l) := by
    by_cases hi : l = t.i
    · subst l
      simp only [mul3,if_pos rfl]
      exact mul3_row_mul (mul3_edge t.i e (by simp [he])) (mul3_edge t.i f (by simp [hf]))
    by_cases hj : l = t.j
    · subst l
      simp only [mul3,if_neg hi,if_pos rfl]
      have hF : Mul3Row t.j F := ⟨hFl,hFb,hFm⟩
      exact mul3_row_mul (mul3_row_mul (mul3_edge t.j e (by simp [he]))
        (mul3_edge t.j h (by simp [hh]))) hF
    by_cases hk : l = t.k
    · subst l
      simp only [mul3,if_neg hi,if_neg hj,if_pos rfl]
      have hG : Mul3Row t.k G := ⟨hGl,hGb,hGm⟩
      exact mul3_row_mul (mul3_row_mul (mul3_edge t.k f (by simp [hf]))
        (mul3_edge t.k h (by simp [hh]))) hG
    simp only [mul3,if_neg hi,if_neg hj,if_neg hk]
    exact ⟨hg.1 l,hg.2.1 l,hg.2.2 l⟩
  exact ⟨fun l => (rows l).1,fun l => (rows l).2.1,fun l => (rows l).2.2⟩

end
end DiceReroute.Tri

namespace DiceReroute
open DiceGlobal DicePrivate DiceOpt DiceSort
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical
noncomputable section

private def Stable {n : ℕ} (p : Die n → ℝ) (g : Gate (Fin n) (Die n)) :=
  ∀ (u : Gate (Fin n) (Die n)) (q : Die n → ℝ), Valid (incidence n) u → box q →
    binaryHeads p g ≤ binaryHeads q u → binaryTails q u ≤ binaryTails p g

variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

lemma stable_clamp (hmax : MaximalPayoffs (incidence n) g p) :
    Stable p (DiceClamp.clamp g p) := by
  have hp : box p := hmax.2.1.1.1
  intro u q hu hq hH
  rw [DiceClamp.heads hp] at hH
  rw [DiceClamp.tails hp]
  by_contra! hT
  exact hT.ne (hmax.2.2 u q hu hq hH hT.le).2

lemma stable_invert_clamp (hmax : MaximalPayoffs (incidence n) g p) :
    Stable (DiceFlip.q p) (DiceFlip.invert (DiceClamp.clamp g p)) := by
  have hp : box p := hmax.2.1.1.1
  intro u q hu hq hH
  rw [DiceFlip.heads,DiceClamp.tails hp] at hH
  rw [DiceFlip.tails,DiceClamp.heads hp]
  by_contra! hT
  have he := hmax.2.2 (DiceFlip.invert u) (DiceFlip.q q)
    (DiceFlip.valid_invert hu) (DiceFlip.box_q hq)
  rw [DiceFlip.heads,DiceFlip.tails] at he
  exact hT.ne (he hT.le hH).1

lemma invert_star (p : Die n → ℝ) (i : Fin n) :
    DiceDegree.star (DiceFlip.q p) i = DiceDegree.star p i := by
  have h (e : Die n) : Active (DiceFlip.q p) e ↔ Active p e := by
    simp only [Active,DiceFlip.q,Set.mem_Ioo]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  ext e
  simp only [DiceDegree.star,DiceOpt.support,Finset.mem_filter,h]

end
end DiceReroute

namespace DiceReroute
open DiceSort DiceOpt DiceChord DiceGlobal DicePrivate DiceHub DiceFinner Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ}
namespace Tri
variable (t : Tri n) {p : Die n → ℝ} {g : Sheet n} {F G : Fn n}

lemma IsBit.comp (hf : IsBit F) : IsBit (fun x => 1-F x) := by
  intro x
  rcases hf x with h|h <;> simp [h]

lemma means (hp : box p) (h : Apart F G) (hf : Monotone F) (hg : Monotone G) (hb : IsBit G) :
    ev (C00 F G) p = (1-ev F p)*(1-ev G p) ∧
    ev (C10 F G) p = ev F p*(1-ev G p) ∧
    ev (C01 F G) p = (1-ev F p)*ev G p ∧
    ev (C11 F G) p = ev F p*ev G p := by
  have hd := independent hp h hf hg hb
  have h₁ := ev_add p (C10 F G) (C11 F G)
  have h₂ := ev_add p (C01 F G) (C11 F G)
  have h₃ := ev_mask p F G 1 1 1 1
  rw [show (fun x => C10 F G x + C11 F G x) = F by funext x; unfold C10 C11; ring] at h₁
  rw [show (fun x => C01 F G x + C11 F G x) = G by funext x; unfold C01 C11; ring] at h₂
  rw [show mask4 F G 1 1 1 1 = (fun _ => 1) by funext x; unfold mask4; ring,
    show ev (fun _ => 1) p = 1 from weighted_const _ (fun e => by simp [coin, Fin.sum_univ_two]) 1] at h₃
  exact ⟨by linarith only [hd,h₁,h₂,h₃],by linarith only [h₁,hd],by linarith only [h₂,hd],hd⟩

lemma merge_T (p : Die n → ℝ) (g : Sheet n) (F G : Fn n) :
    t.joint p g 0 (fun x => 1-C11 F G x) =
      t.joint p g 0 (C00 F G) + t.joint p g 0 (C10 F G) + t.joint p g 0 (C01 F G) := by
  rw [show (fun x => 1-C11 F G x) = mask4 F G 1 1 1 0 by
        funext x; unfold mask4 C11; ring,t.ev_joint]
  ring

lemma odds {W u N : ℝ} (hw : 0 < W) (hu : 0 < u) (hh : W ≤ u * (N + W)) :
    (1-u)/u ≤ N/W := by
  rw [div_le_div_iff₀ hu hw]
  linarith only [hh]

set_option maxHeartbeats 900000 in
lemma score_failure {P Q R H T u v x y L M N W : ℝ} {m : ℕ}
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hW : 0 < W) (hL : 0 ≤ L) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hHT : 4^m*(H*T) ≤ 1) (hPR : P ≤ x*y*R) (hR : R^2 ≤ (u*v)*H)
    (hB : L^2/((1-u)*(1-v))+M^2/(u*(1-v))+N^2/((1-u)*v)+W^2/(u*v) ≤ T)
    (hWU : W ≤ u*(N+W)) (hWV : W ≤ v*(M+W))
    (hQT : Q ≤ payT L M N W x y 1)
    (h1 : x*(1-y)*M + (1-x)*y*N < (1-x)*(1-y)*W)
    (h2 : W+N ≤ x*(L+M+N+W)) (h3 : W+M ≤ y*(L+M+N+W)) :
    2^(m+3)*P*Q < DiceStep.threshold := by
  have h2' : 1+N/W ≤ x*(L/W+M/W+N/W+1) := by
    field_simp
    linarith only [h2]
  have h3' : 1+M/W ≤ y*(L/W+M/W+N/W+1) := by
    field_simp
    linarith only [h3]
  have h1' : x*(1-y)*(M/W) + (1-x)*y*(N/W) < (1-x)*(1-y) := by
    field_simp
    linarith only [h1]
  have hq : Q/W ≤ (1-x*y)*(L/W)+(1-x)*(M/W)+(1-y)*(N/W)+(1-x)*(1-y) := by
    unfold payT at hQT
    field_simp
    linarith only [hQT]
  have hr := div_pos (sub_pos.mpr hu') hu
  have hs := div_pos (sub_pos.mpr hv') hv
  have hc := mul_pos hx hy
  have hlow := repay hc hP hQ hu hu' hv hv' hW hH hT hHT hPR hR hB
  have hhigh := scalar_end hr hs (odds hW hu hWU) (odds hW hv hWV)
    (div_nonneg hL hW.le) hx hx' hy hy' h1' h2' h3'
  exact hlow.trans_lt (lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity))
      (by positivity)) hhigh)

lemma unit_ev (hp : box p) (hf : IsBit F) : ev F p ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨weighted_nonneg _ (DicePart.weight_nonneg hp) _ (fun x => (hf.bounded x).1),?_⟩
  exact (weighted_mono _ (DicePart.weight_nonneg hp) (fun x => (hf.bounded x).2)).trans_eq
    (weighted_const _ (fun e => by simp [Fin.sum_univ_two,coin]) 1)

lemma interior {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hh : 0 < u*v) (ht : 0 < (1-u)*(1-v)) : 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 := by
  exact ⟨hu.1.lt_of_ne (by rintro he; rw [← he,zero_mul] at hh; exact lt_irrefl _ hh),
    hu.2.lt_of_ne (by rintro he; rw [he,sub_self,zero_mul] at ht; exact lt_irrefl _ ht),
    hv.1.lt_of_ne (by rintro he; rw [← he,mul_zero] at hh; exact lt_irrefl _ hh),
    hv.2.lt_of_ne (by rintro he; rw [he,sub_self,mul_zero] at ht; exact lt_irrefl _ ht)⟩

lemma score_forces (hp : box p) (hg : Valid (incidence n) g)
    (hF : t.sees F) (hG : t.sees G) (hf : IsBit F) (hj : IsBit G)
    (hm : Monotone F) (hn : Monotone G) (hd : Apart F G)
    {P Q L M N W x y : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hcrit : DiceStep.threshold ≤ 2^n*P*Q)
    (hL : t.joint p g 0 (C00 F G) = L) (hM : t.joint p g 0 (C10 F G) = M)
    (hN : t.joint p g 0 (C01 F G) = N) (hW : t.joint p g 0 (C11 F G) = W)
    (hPH : P ≤ x*y*t.joint p g 1 (C11 F G))
    (hQT : Q ≤ payT L M N W x y 1)
    (hopt : ∀ a b z, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 →
      x*y*t.joint p g 1 (C11 F G) ≤ a*b*z*t.joint p g 1 (C11 F G) →
      payT L M N W a b z ≤ payT L M N W x y 1) :
    Q ≤ (1-x*y)*(L+M+N) := by
  by_contra! hfail
  have hL' := t.joint_bounds hp hg 0 (hf.comp.mul hj.comp)
  have hM' := t.joint_bounds hp hg 0 (hf.mul hj.comp)
  have hN' := t.joint_bounds hp hg 0 (hf.comp.mul hj)
  have hW' := t.joint_bounds hp hg 0 (hf.mul hj)
  change t.joint p g 0 (C00 F G) ∈ Set.Icc (0:ℝ) (ev (C00 F G) p) at hL'
  change t.joint p g 0 (C10 F G) ∈ Set.Icc (0:ℝ) (ev (C10 F G) p) at hM'
  change t.joint p g 0 (C01 F G) ∈ Set.Icc (0:ℝ) (ev (C01 F G) p) at hN'
  obtain ⟨ha,hb,hc,hd'⟩ := means hp hd hm hn hj
  rw [hL,ha] at hL'
  rw [hM,hb] at hM'
  rw [hN,hc] at hN'
  rw [hW,hd'] at hW'
  have htr := trigger hx hx' hy hy' (t.joint_bounds hp hg 1 (hf.mul hj)).1 hopt
  obtain ⟨hw,hl,hloss⟩ := trigger_failure hx hx' hy hy' hL'.1 hM'.1 hN'.1 hW'.1 htr
    (hfail.trans_le hQT)
  obtain ⟨hu,hu',hv,hv'⟩ := interior (unit_ev hp hf) (unit_ev hp hj)
    (hw.trans_le hW'.2) (hl.trans_le hL'.2)
  have hr := t.bound hp hg (show t.sees (C11 F G) by
      intro a b h
      simp only [C11,hF _ _ h,hG _ _ h])
    (fun a => ((hf.mul hj).bounded a).1) 1
  rw [(hf.mul hj).sq,hd'] at hr
  have hB := t.mask_table hp hg hF hG hf hj hL hM hN hW ha hb hc hd'
    (hl.trans_le hL'.2) (mul_pos hu (sub_pos.mpr hv')) (mul_pos (sub_pos.mpr hu') hv)
    (hw.trans_le hW'.2) hL'.1 hM'.1 hN'.1 hW'.1
  have h1 := t.decorrelate hp hg hd hm hj
  have h2 := t.decorrelate hp hg hd.symm hn hf
  rw [hW,hN] at h1
  rw [show C11 G F = C11 F G by funext xx; exact mul_comm _ _,
      show C01 G F = C10 F G by funext xx; exact mul_comm _ _,hW,hM] at h2
  have h := score_failure hx hx' hy hy' hP hQ hu hu' hv hv' hw hl.le (t.weight_nn hp g 1)
    (t.weight_nn hp g 0) (t.weight_le hp hg) hPH hr hB h1 h2 hQT hloss htr.1 htr.2
  rw [t.card] at h
  exact h.not_ge hcrit

open DiceResample DiceChain

private structure Links (t : Tri n) where
  e : Die n
  f : Die n
  h : Die n
  he : e.val = {t.i,t.j}
  hf : f.val = {t.i,t.k}
  hh : h.val = {t.j,t.k}
  ef : e ≠ f
  eh : e ≠ h
  fh : f ≠ h

namespace Links
variable {t : Tri n} (l : t.Links)

private def top (x : Toss n) := put x l.e l.f l.h 1 1 1

private def left (g : Sheet n) : Fn n := fun x => g t.j (l.top x)
private def right (g : Sheet n) : Fn n := fun x => g t.k (l.top x)
private def acted (g : Sheet n) := t.mul3 g l.e l.f l.h (l.left g) (l.right g)

lemma top_ext (x y : Toss n) (d : Die n) (h : d ≠ l.e → d ≠ l.f → d ≠ l.h → x d = y d) :
    l.top x d = l.top y d := by
  unfold top put
  split_ifs <;> first | rfl | exact h (by assumption) (by assumption) (by assumption)

lemma top_mono : Monotone l.top := by
  intro x y h d
  unfold top put
  split_ifs <;> first | exact le_rfl | exact h d

lemma left_local (hg : Valid (incidence n) g)
    (x y : Toss n) (hx : ∀ d : Die n, t.j ∈ d.val → x d = y d) :
    l.left g x = l.left g y := by
  apply hg.1
  intro d h
  exact l.top_ext _ _ _ (fun _ _ _ => hx d h)

lemma right_local (hg : Valid (incidence n) g)
    (x y : Toss n) (hx : ∀ d : Die n, t.k ∈ d.val → x d = y d) :
    l.right g x = l.right g y := by
  apply hg.1
  intro d h
  exact l.top_ext _ _ _ (fun _ _ _ => hx d h)

lemma apart (hg : Valid (incidence n) g) : Apart (l.left g) (l.right g) := by
  refine ⟨fun d => t.j ∈ d.val,l.left_local hg,?_⟩
  intro x y hx
  apply hg.1
  intro d hd
  apply l.top_ext
  intro _ _ h
  apply hx
  intro hn
  exact h (Subtype.ext ((DicePaths.pair_from_two d.property t.hjk hn hd).trans l.hh.symm))

lemma act_valid (hg : Valid (incidence n) g) : Valid (incidence n) (l.acted g) :=
  t.mul3_valid hg l.he l.hf l.hh
    (fun x => hg.2.1 t.j (l.top x)) (fun x => hg.2.1 t.k (l.top x))
    ((hg.2.2 t.j).comp l.top_mono) ((hg.2.2 t.k).comp l.top_mono)
    (l.left_local hg) (l.right_local hg)

lemma fixed (x : Toss n) (a b c : Fin 2) :
    l.top (put x l.e l.f l.h a b c) = l.top x := by
  funext d
  apply l.top_ext
  intro he hf hh
  simp [put,he,hf,hh]

lemma out_fixed (hg : Valid (incidence n) g) (v : t.Out) (x : Toss n) (a b c : Fin 2) :
    g v.val (put x l.e l.f l.h a b c) = g v.val x := by
  apply hg.1
  intro d hd
  have hn : d ≠ l.e ∧ d ≠ l.f ∧ d ≠ l.h := by
    change v.val ∈ d.val at hd
    have h := v.property
    constructor
    · rintro rfl
      simp [l.he,h.1,h.2.1] at hd
    constructor
    · rintro rfl
      simp [l.hf,h.1,h.2.2] at hd
    · rintro rfl
      simp [l.hh,h.2.1,h.2.2] at hd
  simp [put,hn.1,hn.2.1,hn.2.2]

lemma pay_sum (x y z u v r : ℝ) :
    DiceTriangle.sum3 x y z (fun a b c =>
        (one a*one b)*(one a*one c*u)*(one b*one c*v)*r) =
        (x*y*z)*(u*v*r) ∧
    DiceTriangle.sum3 x y z (fun a b c =>
        (1-one a*one b)*(1-one a*one c*u)*(1-one b*one c*v)*r) =
        ((1-x*y)*((1-u)*(1-v)) +
          ((1-x*y)-z*x*(1-y))*(u*(1-v)) +
          ((1-x*y)-z*(1-x)*y)*((1-u)*v) +
          ((1-x*y)-z*(x*(1-y)+(1-x)*y))*(u*v))*r := by
  constructor <;> norm_num [DiceTriangle.sum3,Fin.sum_univ_two,DiceTriangle.coin,one] <;> ring

lemma act_pay (hg : Valid (incidence n) g) (p q : Die n → ℝ)
    (hpq : ∀ d, d ≠ l.e → d ≠ l.f → d ≠ l.h → q d = p d) :
    let F := l.left g
    let G := l.right g
    binaryHeads q (l.acted g) = q l.e * q l.f * q l.h * t.joint p g 1 (C11 F G) ∧
    binaryTails q (l.acted g) = payT (t.joint p g 0 (C00 F G)) (t.joint p g 0 (C10 F G))
      (t.joint p g 0 (C01 F G)) (t.joint p g 0 (C11 F G)) (q l.e) (q l.f) (q l.h) := by
  let F := l.left g
  let G := l.right g
  let x := q l.e
  let y := q l.f
  let z := q l.h
  have ha (w : Toss n) (a b c : Fin 2) :
      (∏ i, l.acted g i (put w l.e l.f l.h a b c)) =
        (one a * one b) * (one a * one c * F w) * (one b * one c * G w) * t.ext g 1 w := by
    obtain ⟨he,hf,hh⟩ := put_at w _ _ _ l.ef l.eh l.fh a b c
    rw [triple_prod _ _ _ t.hij t.hik t.hjk]
    simp only [acted,mul3_i,mul3_j,mul3_k,mul3_out,he,hf,hh,left,right,l.fixed,
      l.out_fixed hg,ext,pick,ite_true,F,G]
  have hb (w : Toss n) (a b c : Fin 2) :
      (∏ i, (1-l.acted g i (put w l.e l.f l.h a b c))) =
        (1-one a * one b) * (1-one a * one c * F w) * (1-one b * one c * G w) *
          t.ext g 0 w := by
    obtain ⟨he,hf,hh⟩ := put_at w _ _ _ l.ef l.eh l.fh a b c
    rw [triple_prod _ _ _ t.hij t.hik t.hjk]
    simp only [acted,mul3_i,mul3_j,mul3_k,mul3_out,he,hf,hh,left,right,l.fixed,
      l.out_fixed hg,ext,pick,zero_ne_one,ite_false,F,G]
  constructor
  · change ev (fun w => ∏ i, l.acted g i w) q = x*y*z*t.joint p g 1 (C11 F G)
    rw [three p q _ _ _ l.ef l.eh l.fh hpq]
    unfold joint
    rw [← scale]
    apply congrArg (fun X => ev X p)
    funext w
    simp only [ha]
    exact (pay_sum x y z (F w) (G w) (t.ext g 1 w)).1
  · let R := mask4 F G (1-x*y) ((1-x*y)-z*x*(1-y)) ((1-x*y)-z*(1-x)*y)
      ((1-x*y)-z*(x*(1-y)+(1-x)*y))
    refine Eq.trans (b := t.joint p g 0 R) ?_ (t.ev_joint p g 0 F G _ _ _ _)
    change ev (fun w => ∏ i, (1-l.acted g i w)) q = _
    rw [three p q _ _ _ l.ef l.eh l.fh hpq]
    apply congrArg (fun X => ev X p)
    funext w
    simp only [hb]
    exact (pay_sum x y z (F w) (G w) (t.ext g 0 w)).2

open DiceStrip

private def Upright (g : Sheet n) :=
  (∀ x, Win g 1 x → x l.e = 1 ∧ x l.f = 1) ∧
  (∀ x, Win g 0 x → x l.e = 0 ∨ x l.f = 0)

private def Free (g : Sheet n) :=
  ∀ x y : Toss n, (∀ d, d ≠ l.h → x d = y d) → ∀ i, g i x = g i y

lemma lift (hg : Valid (incidence n) g) (hh : l.Free g) (hv : l.Upright g)
    {x y : Toss n} (hy : y l.h = 1) (heq : ∀ d, d ≠ l.h → x d = y d)
    {b : ℝ} (hb : b = 0 ∨ b = 1) (hw : Win g b x) : Win (l.acted g) b y := by
  have hw' : Win g b y := fun i => (hh x y heq i).symm.trans (hw i)
  have hleft (he : y l.e = 1) : l.left g y = b := by
    refine Eq.trans (hg.1 t.j _ _ ?_) (hw' t.j)
    intro d hd
    have hn : d ≠ l.f := by
      intro h
      change t.j ∈ d.val at hd
      simp [h,l.hf,t.hij.symm,t.hjk] at hd
    by_cases he' : d = l.e
    · simp [top,put,he',he]
    by_cases hh' : d = l.h
    · simp [top,put,hh',hy,l.eh.symm,l.fh.symm]
    simp [top,put,he',hn,hh']
  have hright (hf : y l.f = 1) : l.right g y = b := by
    refine Eq.trans (hg.1 t.k _ _ ?_) (hw' t.k)
    intro d hd
    have hn : d ≠ l.e := by
      intro h
      change t.k ∈ d.val at hd
      simp [h,l.he,t.hik.symm,t.hjk.symm] at hd
    by_cases hf' : d = l.f
    · simp [top,put,hf',hf,l.ef.symm]
    by_cases hh' : d = l.h
    · simp [top,put,hh',hy,l.eh.symm,l.fh.symm]
    simp [top,put,hf',hn,hh']
  intro i
  by_cases hi : i = t.i
  · subst i
    rw [acted,mul3_i]
    rcases hb with rfl|rfl
    · rcases hv.2 y hw' with h|h <;> simp [one,h]
    · obtain ⟨he,hf⟩ := hv.1 y hw'
      simp [one,he,hf]
  by_cases hj : i = t.j
  · subst i
    rw [acted,mul3_j]
    by_cases he : y l.e = 1
    · simp [hleft he,hy,one,he]
    · have hb' := hb.resolve_right (by rintro rfl; exact he (hv.1 y hw').1)
      simp [one,he,hb']
  by_cases hk : i = t.k
  · subst i
    rw [acted,mul3_k]
    by_cases hf : y l.f = 1
    · simp [hright hf,hy,one,hf]
    · have hb' := hb.resolve_right (by rintro rfl; exact hf (hv.1 y hw').2)
      simp [one,hf,hb']
  exact (t.mul3_out g _ _ _ (l.left g) (l.right g) ⟨i,hi,hj,hk⟩ y).trans (hw' i)

private def up (p : Die n → ℝ) := move p l.h (1-p l.h)

lemma up_pay (hp : box p) (hg : Valid (incidence n) g) (hh : l.Free g) (hv : l.Upright g) :
    binaryHeads p g ≤ binaryHeads (l.up p) (l.acted g) ∧
    binaryTails p g ≤ binaryTails (l.up p) (l.acted g) := by
  let z := fun x : Toss n => Function.update x l.h 1
  have hz (x : Toss n) : z x l.h = 1 := by simp [z]
  have hout (x : Toss n) (d : Die n) (hd : d ≠ l.h) : x d = z x d :=
    (Function.update_of_ne hd _ _).symm
  have he (F : Fn n) :
      ev (fun x => F (z x)) p = DiceChord.slice (fun j => coin (p j)) l.h F 1 := by
    apply drop_input
    intro x y hy h
    apply congrArg F
    funext d
    by_cases hd : d = l.h
    · rw [hd,hz,hy]
    · exact (hout x d hd).symm.trans (h d hd)
  have hc := l.act_valid hg
  constructor
  · rw [up,head_line,sub_self,zero_mul,zero_add,one_mul,head,← he]
    refine weighted_mono _ (DicePart.weight_nonneg hp) ?_
    intro x
    have ht := fun i => hg.2.1 i x
    rcases prod_pure ht with h|h
    · exact h.le.trans (prod_nonneg (fun i _ => (hc.2.1.bounded i (z x)).1))
    · have hw := l.lift hg hh hv (hz x) (hout x) (Or.inr rfl) (all_of_prod ht h)
      exact (h.trans (prod_eq_one (fun i _ => hw i)).symm).le
  · rw [up,tail_line,sub_self,zero_mul,zero_add,one_mul,tail,← he]
    refine weighted_mono _ (DicePart.weight_nonneg hp) ?_
    intro x
    have ht := pure_compl (fun i => hg.2.1 i x)
    rcases prod_pure ht with h|h
    · exact h.le.trans (prod_nonneg (fun i _ => sub_nonneg.mpr (hc.2.1.bounded i (z x)).2))
    · have ho := all_of_prod ht h
      have hw := l.lift hg hh hv (hz x) (hout x) (Or.inl rfl)
        (show Win g 0 x from fun i => by linarith only [ho i])
      have heq : (∏ i, (1-l.acted g i (z x))) = 1 :=
        prod_eq_one (fun i _ => by rw [hw i,sub_zero])
      exact (h.trans heq.symm).le

lemma upright_remove {m : ℕ} {t : Tri (m+2)} (l : t.Links) {p : Die (m+2) → ℝ}
    {g : Sheet (m+2)} (hm : 2 ≤ m) (hp : box p) (hg : Valid (incidence _) g)
    (hs : Stable p g) (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g)
    (ht : DiceStep.threshold ≤ 2^(m+2)*binaryHeads p g*binaryTails p g)
    (he : Active p l.e) (hf : Active p l.f) (hh : l.Free g) (hv : l.Upright g) :
    Removable p g := by
  let F := l.left g
  let G := l.right g
  have hF : t.sees F := fun x y h => l.left_local hg x y fun d hd => h d (Or.inr (Or.inl hd))
  have hG : t.sees G := fun x y h => l.right_local hg x y fun d hd => h d (Or.inr (Or.inr hd))
  have hFi : IsBit F := fun x => hg.2.1 t.j (l.top x)
  have hGi : IsBit G := fun x => hg.2.1 t.k (l.top x)
  have hFm : Monotone F := (hg.2.2 t.j).comp l.top_mono
  have hGm : Monotone G := (hg.2.2 t.k).comp l.top_mono
  have hFG : t.sees (C11 F G) := by
    intro x y h
    simp only [C11,hF x y h,hG x y h]
  have hm' : Monotone (C11 F G) := by
    intro x y h
    exact mul_le_mul (hFm h) (hGm h) (hGi.bounded _).1 (hFi.bounded _).1
  have hr : p l.e * p l.f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg he.1.le hf.1.le,mul_le_one₀ he.2.le hf.1.le hf.2.le⟩
  have hu := l.up_pay hp hg hh hv
  obtain ⟨h₁,h₂⟩ := l.act_pay hg p (l.up p) (fun d _ _ hd => move_of_ne p _ hd)
  have hup : l.up p l.h = 1 := by simp [up]
  have hue : l.up p l.e = p l.e := move_of_ne p _ l.eh
  have huf : l.up p l.f = p l.f := move_of_ne p _ l.fh
  rw [hup,hue,huf,mul_one] at h₁
  rw [hup,hue,huf] at h₂
  have h₃ := hu.1.trans_eq h₁
  have h₄ := hu.2.trans_eq h₂
  apply t.can_merge hm hp hg hFG (hFi.mul hGi) hm' hr h₃
  rw [t.merge_T]
  apply t.score_forces hp hg hF hG hFi hGi hFm hGm (l.apart hg)
    he.1 he.2 hf.1 hf.2 ha.le hb.le ht rfl rfl rfl rfl h₃ h₄
  intro a b z haz hbz hz hscore
  obtain ⟨q,hq,heq,hfq,hhq,hpq⟩ :=
    three_exists p _ _ _ l.ef l.eh l.fh hp haz hbz hz
  obtain ⟨hH,hT⟩ := l.act_pay hg p q hpq
  rw [heq,hfq,hhq] at hH hT
  have hu' := hs _ q (l.act_valid hg) hq ((h₃.trans hscore).trans_eq hH.symm)
  exact hT.ge.trans (hu'.trans h₄)

lemma open_remove {m : ℕ} {t : Tri (m+2)} (l : t.Links) {p : Die (m+2) → ℝ}
    {g : Sheet (m+2)} (hm : 2 ≤ m) (hmax : MaximalPayoffs (incidence _) g p)
    (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g)
    (ht : DiceStep.threshold ≤ 2^(m+2)*binaryHeads p g*binaryTails p g)
    (hnc : NoCommon _ p g) (hs : DiceDegree.star p t.i = {l.e,l.f})
    (hfree : ¬ Active p l.h) : Removable p g := by
  have hp := hmax.2.1.1.1
  have hg := hmax.1
  let c := DiceClamp.clamp g p
  have hc : Valid (incidence _) c := DiceClamp.valid hg p
  have hh : l.Free c := by
    intro x y he i
    apply congrArg (g i)
    funext d
    by_cases hd : d = l.h
    · simp [DiceClamp.pin,hd,hfree]
    · simp only [DiceClamp.pin,he d hd]
  have has (d) (hd : d ∈ DiceDegree.star p t.i) : Active p d :=
    (mem_filter.mp (mem_filter.mp hd).1).2
  have he := has l.e (by rw [hs]; simp)
  have hf := has l.f (by rw [hs]; simp)
  have hv := conflict_star hg hs
  have hw := crosses hc.2.1 (DiceClamp.noCommon hp ha hb hnc)
  have ha' : 0 < binaryHeads p c := by rw [DiceClamp.heads hp]; exact ha
  have hb' : 0 < binaryTails p c := by rw [DiceClamp.tails hp]; exact hb
  have ht' : DiceStep.threshold ≤ 2^(m+2)*binaryHeads p c*binaryTails p c := by
    rw [DiceClamp.heads hp,DiceClamp.tails hp]
    exact ht
  have hrem : Removable p c = Removable p g := by
    unfold Removable c
    rw [DiceClamp.heads hp,DiceClamp.tails hp]
  rw [← hrem]
  rcases hw l.e with ⟨x,hx,hxe⟩|h
  · have hq {d} (h : Active p d) : Active (DiceFlip.q p) d :=
      ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
    have hg' := DiceFlip.valid_invert hc
    have hH : 0 < binaryHeads (DiceFlip.q p) (DiceFlip.invert c) := by
      rw [DiceFlip.heads]; exact hb'
    have hT : 0 < binaryTails (DiceFlip.q p) (DiceFlip.invert c) := by
      rw [DiceFlip.tails]; exact ha'
    apply DiceFlip.removable
    refine l.upright_remove hm (DiceFlip.box_q hp) hg' (stable_invert_clamp hmax)
      hH hT ?_ (hq he) (hq hf) ?_ ?_
    · rw [DiceFlip.heads,DiceFlip.tails,mul_right_comm]
      exact ht'
    · intro x y h i
      exact congrArg (fun v : ℝ => 1-v)
        (hh (opp x) (opp y) (fun d hd => congrArg DiceFlip.flip (h d hd)) i)
    · exact same_orientation (conflict_invert hv) (cross_invert (hw l.f))
        ⟨opp x,by simpa using win_opp hx,by simp [opp,hxe,DiceFlip.flip]⟩
        (heads_exist hg'.2.1 hH)
  · exact l.upright_remove hm hp hc (stable_clamp hmax) ha' hb' ht' he hf hh
      (same_orientation hv (hw l.f) h (heads_exist hc.2.1 ha'))

end Links
end Tri
end
end DiceReroute

namespace DiceReroute
open DiceSort DiceOpt DiceChord DiceGlobal DicePrivate DiceHub DiceFinner Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ}

private def Closed (p : Die n → ℝ) : Prop :=
  ∀ (i : Fin n), (DiceDegree.star p i).card = 2 →
    ∃ (j k : Fin n) (e f h : Die n), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      e.val = {i,j} ∧ f.val = {i,k} ∧ h.val = {j,k} ∧
      DiceDegree.star p i = {e,f} ∧ Active p h

lemma must_close {p : Die (n+2) → ℝ} {g : Tri.Sheet (n+2)} (hn : 2 ≤ n)
    (hmax : MaximalPayoffs (incidence _) g p)
    (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g)
    (ht : DiceStep.threshold ≤ 2^(n+2)*binaryHeads p g*binaryTails p g)
    (hnc : NoCommon _ p g) (hr : ¬ Removable p g) : Closed p := by
  intro i hi
  obtain ⟨e,f,hef,hsi⟩ := card_eq_two.mp hi
  have hei : e ∈ DiceDegree.star p i := by rw [hsi]; simp
  have hfi : f ∈ DiceDegree.star p i := by rw [hsi]; simp
  have hie : i ∈ e.val := (mem_filter.mp hei).2
  have hif : i ∈ f.val := (mem_filter.mp hfi).2
  obtain ⟨j,hij,he⟩ := DicePaths.pair_at e.property hie
  obtain ⟨k,hik,hf⟩ := DicePaths.pair_at f.property hif
  have hjk : j ≠ k := by
    rintro rfl
    exact hef (Subtype.ext (he.trans hf.symm))
  let h : Die (n+2) := ⟨{j,k},by simp [hjk]⟩
  have hih : i ∉ h.val := by simp [h,hij,hik]
  have heh : e ≠ h := fun he => hih (he ▸ hie)
  have hfh : f ≠ h := fun hf => hih (hf ▸ hif)
  let t : Tri (n+2) := ⟨i,j,k,hij,hik,hjk⟩
  let l : t.Links := ⟨e,f,h,he,hf,rfl,hef,heh,hfh⟩
  exact ⟨j,k,e,f,h,hij,hik,hjk,he,hf,rfl,hsi,by
    by_contra h'
    exact hr (l.open_remove hn hmax ha hb ht hnc hsi h')⟩

end
end DiceReroute

namespace DiceCut
open DiceSort DiceOpt DiceChord DiceGlobal DicePrivate DiceHub DiceFinner DiceReroute
open DiceConnect Finset
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical BigOperators
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E]

private def addLaw (p : E → ℝ) (r : ℝ) : Option E → ℝ
  | none => r
  | some e => p e

private def addView (V : I → E → Prop) : Fin 2 ⊕ I → Option E → Prop
  | .inl _, none => True
  | .inr i, some e => V i e
  | _, _ => False

lemma addTwice {V : I → E → Prop} (hv : ReadTwice V) : ReadTwice (addView V) := by
  intro d
  cases d with
  | none =>
    have hs : univ.filter (fun i => addView V i none) ⊆
        (univ : Finset (Fin 2)).image (Sum.inl : Fin 2 → Fin 2 ⊕ I) := by
      rintro (j|i) hj
      · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · exact False.elim (mem_filter.mp hj).2
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  | some d =>
    have hs : univ.filter (fun i => addView V i (some d)) ⊆
        (univ.filter (fun i => V i d)).image (Sum.inr : I → Fin 2 ⊕ I) := by
      rintro (j|i) hj
      · exact False.elim (mem_filter.mp hj).2
      · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (hv d))

private def addGate (g : Gate I E) : Gate (Fin 2 ⊕ I) (Option E)
  | .inl _, x => Tri.one (x none)
  | .inr i, x => g i (fun e => x (some e))

lemma addValid {V : I → E → Prop} {g : Gate I E} (hg : Valid V g) :
    Valid (addView V) (addGate g) := by
  refine ⟨?_,?_,?_⟩
  · rintro (j|i) x y h
    · exact congrArg Tri.one (h none trivial)
    · exact hg.1 i _ _ (fun d hd => h (some d) hd)
  · rintro (j|i) x
    · by_cases h : x none = 1 <;> simp [addGate,Tri.one,h]
    · exact hg.2.1 i _
  · rintro (j|i) x y h
    · change Tri.one (x none) ≤ Tri.one (y none)
      by_cases hx : x none = 1
      · have he := (by decide : ∀ a b : Fin 2, a = 1 → a ≤ b → b = 1) _ _ hx (h none)
        simp [hx,he]
      · unfold Tri.one
        rw [if_neg hx]
        split <;> norm_num
    · exact hg.2.2 i (show (fun e => x (some e)) ≤ (fun e => y (some e)) from fun e => h _)

lemma add_pay (p : E → ℝ) (g : Gate I E) (r : ℝ) (b : Fin 2) :
    ev (fun x => ∏ i, pick b (addGate g i x)) (addLaw p r) =
      ev (fun x => ∏ i, pick b (g i x)) p * coin r b := by
  letI : DecidableEq (Option E) := fun a b => Classical.propDecidable (a = b)
  let σ : (Fin 2 × (E → Fin 2)) ≃ (Option E → Fin 2) := {
    toFun := fun z d => d.elim z.1 z.2
    invFun := fun x => (x none, fun e => x (some e))
    left_inv := by rintro ⟨a,f⟩; rfl
    right_inv := by intro x; funext d; cases d <;> rfl }
  unfold ev weighted
  rw [← Equiv.sum_comp σ,Fintype.sum_prod_type]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) b with rfl|rfl <;>
    simp [σ,Fin.sum_univ_two,Fintype.prod_option,Fintype.prod_sum_type,Fin.prod_univ_two,
      addLaw,addGate,Tri.one,pick,coin,sum_mul,mul_sum,mul_assoc,mul_left_comm,mul_comm]
  all_goals rfl

lemma legal_more {m : ℕ} {U V r : ℝ} (h : legal m U V) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ A B, legal (m+2) A B ∧ U*r ≤ A ∧ V*(1-r) ≤ B := by
  obtain ⟨p,g,hp,hl,hg,hm,rfl,rfl⟩ := h
  have hb : box (addLaw p r) := by
    constructor <;> rintro (_|d)
    · exact hr.1
    · exact (hp d).1
    · exact hr.2
    · exact (hp d).2
  have hv := show Valid (incidence m) g from ⟨hl,hg,hm⟩
  obtain ⟨A,B,ha,hH,hT⟩ := realize (addTwice (incidence_read_twice m)) (addLaw p r)
    hb (addValid hv) (n := m+2) (by simp [Nat.add_comm]) (by omega)
  have he : binaryHeads (addLaw p r) (addGate g) = binaryHeads p g * r := by
    simpa only [ev,binaryHeads,binaryTails,pick,ite_true,coin,one_ne_zero,ite_false] using add_pay p g r 1
  have he' : binaryTails (addLaw p r) (addGate g) = binaryTails p g * (1-r) := by
    simpa only [ev,binaryHeads,binaryTails,pick,zero_ne_one,ite_false,coin,ite_true] using add_pay p g r 0
  exact ⟨A,B,ha,he.ge.trans hH,he'.ge.trans hT⟩

lemma legal_many {m : ℕ} {U V r : ℝ} (h : legal m U V) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) : ∃ A B, legal (m+2*k) A B ∧ U*r^k ≤ A ∧ V*(1-r)^k ≤ B := by
  induction k with
  | zero => exact ⟨U,V,by simpa using h,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨A,B,hl,ha,hb⟩ := ih
    obtain ⟨A',B',hl',ha',hb'⟩ := legal_more hl hr
    refine ⟨A',B',by rwa [show m+2*(k+1)=m+2*k+2 by omega],?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ha hr.1).trans ha'
    · rw [pow_succ,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr.2)).trans hb'

lemma choice_prod (a : I → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (s : Finset I) :
    ∃ r ∈ Set.Icc (0:ℝ) 1,
      (∏ i ∈ s, a i) ≤ r^s.card ∧ (∏ i ∈ s, (1-a i)) ≤ (1-r)^s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,hr₁,hr₂⟩ := ih
    obtain ⟨x,hx,hx₁,hx₂⟩ := DiceStep.pair_mean s.card hr (ha i)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    refine ⟨x,hx,?_,?_⟩
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hr₁ (ha i).1).trans hx₁
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hr₂ (sub_nonneg.mpr (ha i).2)).trans hx₂

lemma even_game {V : I → E → Prop} (hv : ReadTwice V) {p : E → ℝ} (hp : box p)
    {g : Gate I E} (hg : Valid V g) {k : ℕ} (hk : Fintype.card I = 2*k) :
    ∃ r ∈ Set.Icc (0:ℝ) 1,
      binaryHeads p g ≤ r^k ∧ binaryTails p g ≤ (1-r)^k := by
  let A i := ev (fun x => (g i x)^2) p
  let B i := ev (fun x => (1-g i x)^2) p
  have hw (e : E) (b : Fin 2) : 0 ≤ coin (p e) b := (coin_range hp e b).1
  have hn (e : E) : ∑ a, coin (p e) a = 1 := by simp [coin,Fin.sum_univ_two]
  have hA (i) : 0 ≤ A i := weighted_nonneg _ hw _ (fun _ => sq_nonneg _)
  have hB (i) : 0 ≤ B i := weighted_nonneg _ hw _ (fun _ => sq_nonneg _)
  have hAB (i) : B i = 1-A i := by
    apply eq_sub_of_add_eq
    refine Eq.trans ?_ (weighted_const _ hn 1)
    unfold A B ev weighted
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add]
    rcases hg.2.1 i x with h|h <;> simp [h]
  have hi (i) : A i ∈ Set.Icc (0:ℝ) 1 := ⟨hA i,sub_nonneg.mp ((hB i).trans_eq (hAB i))⟩
  obtain ⟨r,hr,hr₁,hr₂⟩ := choice_prod A hi univ
  rw [card_univ,hk,Nat.mul_comm,pow_mul] at hr₁ hr₂
  have h₁ : (binaryHeads p g)^2 ≤ ∏ i, A i :=
    finner _ hw hn hv g (fun i x => (hg.2.1.bounded i x).1) hg.1
  have h₂ : (binaryTails p g)^2 ≤ ∏ i, B i :=
    finner _ hw hn hv (fun i x => 1-g i x)
      (fun i x => sub_nonneg.mpr (hg.2.1.bounded i x).2)
      (fun i x y h => congrArg (fun a : ℝ => 1-a) (hg.1 i x y h))
  simp only [hAB] at h₂
  exact ⟨r,hr,le_of_sq_le_sq (h₁.trans hr₁) (pow_nonneg hr.1 k),
    le_of_sq_le_sq (h₂.trans hr₂) (pow_nonneg (sub_nonneg.mpr hr.2) k)⟩

variable {n : ℕ} {p : Die n → ℝ} {g : Gate (Fin n) (Die n)}

private def block (s : Finset (Fin n)) (g : Gate (Fin n) (Die n)) :
    Gate (↥s) (Die n) := fun i => g i.val

private def subView (s : Finset (Fin n)) (i : ↥s) (d : Die n) := i.val ∈ d.val

lemma subTwice (s : Finset (Fin n)) : ReadTwice (subView s) :=
  restrict_read_twice (fun i : ↥s => i.val) Subtype.val_injective (fun _ _ h => h)

lemma subValid (hg : Valid (incidence n) g) (s : Finset (Fin n)) :
    Valid (subView s) (block s g) :=
  ⟨fun i => hg.1 i.val,fun i => hg.2.1 i.val,fun i => hg.2.2 i.val⟩

private def Split (p : Die n → ℝ) (s : Finset (Fin n)) :=
  ∀ d, Active p d → ∀ i ∈ d.val, ∀ j ∈ d.val, i ∈ s → j ∈ s

lemma Split.compl {s : Finset (Fin n)} (h : Split p s) : Split p sᶜ := by
  intro d hd i hi j hj hm
  exact mem_compl.mpr (fun hh => mem_compl.mp hm (h d hd j hj i hi hh))

private def scoreB (s : Finset (Fin n)) (g : Gate (Fin n) (Die n)) (b : Fin 2) (x : Die n → Fin 2) :=
  ∏ i : ↥s, pick b (g i.val x)

lemma block_prod (s : Finset (Fin n)) (g : Gate (Fin n) (Die n)) (b : Fin 2) (x : Die n → Fin 2) :
    scoreB s g b x * scoreB sᶜ g b x = ∏ i, pick b (g i x) := by
  have he (t : Finset (Fin n)) : scoreB t g b x = ∏ i ∈ t, pick b (g i x) := by
    have hh : (univ : Finset (↥t)).image Subtype.val = t := by ext; simp
    calc
      _ = ∏ i ∈ (univ : Finset (↥t)).image Subtype.val, pick b (g i x) := by
          rw [prod_image Subtype.val_injective.injOn]
          rfl
      _ = _ := by rw [hh]
  rw [he,he,prod_mul_prod_compl]

lemma block_pay (p : Die n → ℝ) (s : Finset (Fin n)) (g : Gate (Fin n) (Die n)) :
    ev (scoreB s g 1) p = binaryHeads p (block s g) ∧
    ev (scoreB s g 0) p = binaryTails p (block s g) := by
  unfold scoreB
  simp [ev,binaryHeads,binaryTails,block,pick]

lemma separate (hg : Valid (incidence n) g) {s : Finset (Fin n)} (hs : Split p s) (b : Fin 2) :
    let c := DiceClamp.clamp g p
    ev (fun x => ∏ i, pick b (c i x)) p =
      ev (scoreB s c b) p * ev (scoreB sᶜ c b) p := by
  let c := DiceClamp.clamp g p
  let D := fun d : Die n => d.val ⊆ s
  have hl (x y : Die n → Fin 2) : scoreB s c b (mask D x y) = scoreB s c b y := by
    refine prod_congr rfl fun i _ => congrArg (pick b) (DiceClamp.on_star hg i.val _ _ ?_)
    intro d hd
    have hi := mem_filter.mp hd
    have ha : Active p d := (mem_filter.mp hi.1).2
    have hh : D d := fun j hj => hs d ha _ hi.2 j hj i.property
    exact if_pos hh
  have hr (x y : Die n → Fin 2) : scoreB sᶜ c b (mask D x y) = scoreB sᶜ c b x := by
    refine prod_congr rfl fun i _ => congrArg (pick b) (DiceClamp.on_star hg i.val _ _ ?_)
    intro d hd
    have hh : ¬ D d := fun h => mem_compl.mp i.property (h (mem_filter.mp hd).2)
    exact if_neg hh
  have hin (x) :
      ev (fun y => ∏ i, pick b (c i (mask D x y))) p = ev (scoreB s c b) p * scoreB sᶜ c b x := by
    simp_rw [← block_prod s c b,hl,hr]
    unfold ev weighted
    rw [sum_mul]
    exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  change ev (fun x => ∏ i, pick b (c i x)) p = _
  rw [resample_mask D p]
  simp_rw [hin]
  exact scale p _ _

lemma split_pay (hp : box p) (hg : Valid (incidence n) g)
    {s : Finset (Fin n)} (hs : Split p s) :
    let c := DiceClamp.clamp g p
    binaryHeads p g = binaryHeads p (block s c) * binaryHeads p (block sᶜ c) ∧
    binaryTails p g = binaryTails p (block s c) * binaryTails p (block sᶜ c) := by
  let c := DiceClamp.clamp g p
  have hH := separate hg hs 1
  have hT := separate hg hs 0
  change ev _ p = ev (scoreB s c 1) p * ev (scoreB sᶜ c 1) p at hH
  change ev _ p = ev (scoreB s c 0) p * ev (scoreB sᶜ c 0) p at hT
  rw [(block_pay p s c).1,(block_pay p sᶜ c).1] at hH
  rw [(block_pay p s c).2,(block_pay p sᶜ c).2] at hT
  constructor
  · rw [← DiceClamp.heads hp g]
    simpa only [binaryHeads,ev,pick,ite_true] using hH
  · rw [← DiceClamp.tails hp g]
    simpa only [binaryTails,ev,pick,zero_ne_one,ite_false] using hT

lemma attach_bound {e r v U A X : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hx : X = e*v) (he : e ≤ r^(k+1)) (hu : v ≤ U) (ha : U*r^k ≤ A) : X ≤ A*r := by
  rw [hx]
  calc
    _ ≤ r^(k+1)*U := mul_le_mul he hu hv (pow_nonneg hr _)
    _ = U*r^k*r := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hr

lemma peel_even {m : ℕ} {p : Die (m+2) → ℝ} {g : Gate (Fin (m+2)) (Die (m+2))}
    (hp : box p) (hg : Valid (incidence _) g)
    {s : Finset (Fin (m+2))} (hs : Split p s) {k : ℕ}
    (he : s.card = 2*(k+1)) (ho : 2 ≤ sᶜ.card) : Removable p g := by
  let c := DiceClamp.clamp g p
  have hc : Valid (incidence _) c := DiceClamp.valid hg p
  obtain ⟨hH,hT⟩ := split_pay hp hg hs
  obtain ⟨r,hr,h₁,h₂⟩ := even_game (subTwice s) hp (subValid hc s) (k := k+1)
    (by rwa [Fintype.card_coe])
  obtain ⟨U,V,hleg,hu,hv⟩ := realize (subTwice sᶜ) p hp (subValid hc sᶜ)
    (Fintype.card_coe _) ho
  obtain ⟨A,B,hnew,ha,hb⟩ := legal_many hleg hr k
  have hcard : sᶜ.card+2*k=m := by
    rw [card_compl,Fintype.card_fin]
    have hh := card_le_univ s
    rw [Fintype.card_fin] at hh
    omega
  rw [hcard] at hnew
  have h₃ : 0 ≤ binaryHeads p (block sᶜ c) :=
    weighted_nonneg _ (DicePart.weight_nonneg hp) _ (fun x =>
      prod_nonneg fun i _ => (hc.2.1.bounded i.val x).1)
  have h₄ : 0 ≤ binaryTails p (block sᶜ c) :=
    weighted_nonneg _ (DicePart.weight_nonneg hp) _ (fun x =>
      prod_nonneg fun i _ => sub_nonneg.mpr (hc.2.1.bounded i.val x).2)
  exact ⟨A,B,r,hnew,hr,attach_bound hr.1 h₃ hH h₁ hu ha,
    attach_bound (sub_nonneg.mpr hr.2) h₄ hT h₂ hv hb⟩

private def Connected (p : Die n → ℝ) :=
  ∀ (s : Finset (Fin n)), Split p s → s.Nonempty → sᶜ.Nonempty → False

lemma split_card {s : Finset (Fin n)} (hd : ∀ i, 2 ≤ (DiceDegree.star p i).card)
    (hs : Split p s) (h : s.Nonempty) : 2 ≤ s.card := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (DiceDegree.star p i).card by
    exact lt_of_lt_of_le (by norm_num) (hd i))
  have hh := mem_filter.mp hd
  exact d.property.ge.trans (card_le_card (show d.val ⊆ s from
    fun j hj => hs d (mem_filter.mp hh.1).2 i hh.2 j hj hi))

lemma split_remove {m : ℕ} {p : Die (2*m+3+2) → ℝ}
    {g : Gate (Fin (2*m+3+2)) (Die (2*m+3+2))} (hp : box p) (hg : Valid (incidence _) g)
    (hd : ∀ i, 2 ≤ (DiceDegree.star p i).card) (h : ¬ Connected p) :
    Removable p g := by
  unfold Connected at h
  push Not at h
  obtain ⟨s,hs,ha,hb,_⟩ := h
  have h₀ := split_card hd hs ha
  have h₁ := split_card hd hs.compl hb
  have he : s.card + sᶜ.card = 2*m+3+2 := by
    rw [card_add_card_compl,Fintype.card_fin]
  by_cases hc : s.card%2 = 0
  · exact peel_even hp hg hs (k := s.card/2-1) (by omega) h₁
  · exact peel_even hp hg hs.compl (k := sᶜ.card/2-1) (by omega)
      (by simpa using h₀)

end
end DiceCut
namespace DicePenalty

open scoped Classical
noncomputable section

private def weight (x : ℝ) := 2*x^2/(1+x)
private def high (m : ℕ) (x r : ℝ) := x^3 * r^m
private def low (m : ℕ) (x r : ℝ) := ((1-x)^2 * (1+2*x)) * (1-r)^m
private def val (P Q : ℝ) := min (P^13 * Q^12) (P^12 * Q^13)

lemma edge_range {x : ℝ} (hx : x ∈ Set.Icc (64/100:ℝ) (65/100)) :
    weight x ∈ Set.Icc (48/100:ℝ) (52/100) := by
  have hl := hx.1
  have hu := hx.2
  have ht : 0 < 1+x := by linarith
  refine ⟨(le_div_iff₀ ht).2 ?_,(div_le_iff₀ ht).2 ?_⟩
  · nlinarith
  · nlinarith

lemma crossing (m : ℕ) : ∃ x ∈ Set.Icc (64/100:ℝ) (65/100),
    high (m+1) x (weight x) = low (m+1) x (weight x) := by
  let D (x : ℝ) := high (m+1) x (weight x) - low (m+1) x (weight x)
  have hc : ContinuousOn D (Set.Icc (64/100:ℝ) (65/100)) := by
    have ht : ∀ x ∈ Set.Icc (64/100:ℝ) (65/100), 1+x ≠ 0 := by
      intro x hx
      linarith [hx.1]
    unfold D high low weight
    fun_prop (disch := exact ht)
  have ha : D (64/100) ≤ 0 := by
    apply sub_nonpos.mpr
    unfold high low
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num [weight])
      (by norm_num [weight]) _) (pow_nonneg (by norm_num [weight]) _) (by norm_num)
  have hb : 0 ≤ D (65/100) := by
    apply sub_nonneg.mpr
    unfold high low
    rw [pow_succ (1 - weight _),pow_succ (weight _),←mul_assoc,←mul_assoc]
    rw [mul_right_comm _ _ (1-weight _),mul_right_comm _ _ (weight _)]
    exact mul_le_mul (by norm_num [weight]) (pow_le_pow_left₀ (by norm_num [weight])
      (by norm_num [weight]) _) (pow_nonneg (by norm_num [weight]) _) (by norm_num [weight])
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (by norm_num) hc (show (0:ℝ) ∈ Set.Icc (D (64/100)) (D (65/100)) from ⟨ha,hb⟩)
  exact ⟨x,hx,sub_eq_zero.mp h⟩

lemma log_tan {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y-x)/x := by
  rw [←Real.log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

lemma pair_support {r p : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    r*(Real.log p-Real.log r) + (1-r)*(Real.log (1-p)-Real.log (1-r)) ≤ 0 := by
  have h := sub_pos.mpr hr.2
  have e := mul_le_mul_of_nonneg_left (log_tan hr.1 hp.1) hr.1.le
  have f := mul_le_mul_of_nonneg_left (log_tan h (sub_pos.mpr hp.2)) h.le
  rw [mul_div_cancel₀ _ hr.1.ne'] at e
  rw [mul_div_cancel₀ _ h.ne'] at f
  linarith

lemma tri_support {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    weight x * (3*(Real.log y-Real.log x)) + (1-weight x) *
    (2*(Real.log (1-y)-Real.log (1-x)) + (Real.log (1+2*y)-Real.log (1+2*x))) ≤ 0 := by
  have hx₀ := hx.1
  have hy₀ := hy.1
  have hr : 0 ≤ weight x := by unfold weight; positivity
  have hs : 0 ≤ 1 - weight x := by
    apply sub_nonneg.mpr
    unfold weight
    rw [div_le_iff₀ (by positivity : 0 < 1 + x)]
    nlinarith [hx.2]
  have ha := log_tan hx₀ hy₀
  have hb := log_tan (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
  have hc := log_tan (show 0 < 1 + 2*x by positivity) (show 0 < 1+2*y by positivity)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 3)) hr) (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) hc) hs))
  apply le_of_eq
  have hx₁ := sub_pos.mpr hx.2
  unfold weight
  field_simp
  ring

lemma log_high (m : ℕ) {x r : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Real.log (high m x r) = 3*Real.log x + m*Real.log r := by
  have := hx.1
  have := hr.1
  rw [high,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num

lemma log_low (m : ℕ) {x r : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Real.log (low m x r) = 2*Real.log (1-x) + Real.log (1+2*x) + m*Real.log (1-r) := by
  have := hx.1
  have := sub_pos.mpr hx.2
  have := sub_pos.mpr hr.2
  rw [low,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num

lemma support (m : ℕ) {x y p : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hr : weight x ∈ Set.Ioo (0:ℝ) 1)
    (he : high m x (weight x) = low m x (weight x)) :
    weight x * Real.log (high m y p) + (1-weight x)*Real.log (low m y p) ≤
      Real.log (high m x (weight x)) := by
  have hn := congrArg Real.log he
  rw [log_high m hx hr,log_low m hx hr] at hn
  rw [log_high m hy hp,log_low m hy hp,log_high m hx hr]
  have ha := tri_support hx hy
  have hb := mul_le_mul_of_nonneg_left (pair_support hr hp) (Nat.cast_nonneg (α := ℝ) m)
  linarith only [ha,hb,congrArg (fun a => (1-weight x)*a) hn]

lemma val_mono {P Q U V : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : P ≤ U) (hy : Q ≤ V) :
    val P Q ≤ val U V := by
  have hu := hp.trans hx
  have hv := hq.trans hy
  unfold val
  gcongr

lemma val_symm (P Q : ℝ) : val P Q = val Q P := by
  unfold val
  rw [mul_comm _ (Q^12),mul_comm _ (Q^13),min_comm]

lemma val_upper {P Q B r : ℝ} (hp : 0 < P) (hq : 0 < Q) (hb : 0 < B)
    (hr : r ∈ Set.Icc (48/100:ℝ) (52/100))
    (he : r*Real.log P + (1-r)*Real.log Q ≤ Real.log B) :
    val P Q ≤ B^25 := by
  rcases le_total (Real.log P) (Real.log Q) with h|h
  · apply le_trans (min_le_left _ _)
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]
  · apply le_trans (min_le_right _ _)
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr h)]

lemma penalty_family (m : ℕ) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, ∃ r ∈ Set.Ioo (0:ℝ) 1,
      high (m+1) x r = low (m+1) x r ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ p ∈ Set.Icc (0:ℝ) 1,
        val (high (m+1) y p) (low (m+1) y p) ≤ (high (m+1) x r)^25 := by
  obtain ⟨x,hx,he⟩ := crossing m
  have hr := edge_range hx
  have ha : x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hb : weight x ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have ht : 0 < high (m+1) x (weight x) := mul_pos (pow_pos ha.1 _) (pow_pos hb.1 _)
  refine ⟨x,ha,weight x,hb,he,?_⟩
  intro y hy p hp
  have hz : 0 ≤ high (m+1) x (weight x)^25 := by positivity
  rcases hy.1.eq_or_lt with h|hy₀
  · subst y
    simp only [high,val] at hz ⊢; simpa using hz
  rcases hy.2.eq_or_lt with h|hy₁
  · subst y
    simpa only [low,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_pow (Nat.succ_ne_zero m),mul_zero, val,min_self,zero_pow (by decide : (13:ℕ) ≠ 0),zero_pow (by decide : (12:ℕ) ≠ 0)] using hz
  rcases hp.1.eq_or_lt with h|hp₀
  · subst p
    simp only [high,val] at hz ⊢; simpa using hz
  rcases hp.2.eq_or_lt with h|hp₁
  · subst p
    simpa only [low,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_pow (Nat.succ_ne_zero m),mul_zero, val,min_self,zero_pow (by decide : (13:ℕ) ≠ 0),zero_pow (by decide : (12:ℕ) ≠ 0)] using hz
  apply val_upper _ _ ht hr (support (m+1) ha ⟨hy₀,hy₁⟩ ⟨hp₀,hp₁⟩ hb he)
  · unfold high; positivity
  · have := sub_pos.mpr hy₁
    have := sub_pos.mpr hp₁
    unfold low
    positivity

open Filter Topology

lemma deriv_grows {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f 0 < f s := by
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp h
  have hh := (ht.mono_left (nhdsGT_le_nhdsNE _)).eventually (isOpen_Ioi.mem_nhds hd)
  filter_upwards [hh,self_mem_nhdsWithin] with s hs hs'
  have hp : 0 < s := hs'
  change 0 < s⁻¹ • (f (0+s)-f 0) at hs
  simp only [zero_add,smul_eq_mul] at hs
  exact sub_pos.mp (pos_of_mul_pos_right hs (by positivity))

lemma min_rise {f g : ℝ → ℝ} {d e : ℝ}
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g e 0)
    (h : IsLocalMax (fun s => min (f s) (g s)) 0)
    (hd : 0 < d) (he : 0 < e) : False := by
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), min (f s) (g s) ≤ min (f 0) (g 0) :=
    (show ∀ᶠ s in 𝓝 (0:ℝ), min (f s) (g s) ≤ min (f 0) (g 0) from h).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,hs,hf',hg'⟩ := (hm.and ((deriv_grows hf hd).and (deriv_grows hg he))).exists
  exact (lt_min ((min_le_left _ _).trans_lt hf') ((min_le_right _ _).trans_lt hg')).not_ge hs

lemma rise_impossible {P Q x y : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hm : IsLocalMax (fun s => val (P+s*x) (Q+s*y)) 0)
    (ha : 0 < 13*x*Q + 12*y*P) (hb : 0 < 12*x*Q + 13*y*P) : False := by
  have hx := ((hasDerivAt_id' (0:ℝ)).mul_const x).const_add P
  have hy := ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add Q
  apply min_rise ((hx.pow 13).mul (hy.pow 12)) ((hx.pow 12).mul (hy.pow 13)) hm
  · norm_num
    linear_combination (P^12*Q^11)*ha
  · norm_num
    linear_combination (P^11*Q^12)*hb

private def multip (P Q x y : ℝ) : ℝ := -y*P / (x*Q-y*P)

lemma near_half {P Q x y a b : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hx : 0 < x) (hy : y < 0) (ha : 0 < a) (hb : 0 < b)
    (hm : IsLocalMax (fun s => val ((P+s*x)*a) ((Q+s*y)*b)) 0) :
    multip P Q x y ∈ Set.Icc (48/100:ℝ) (52/100) := by
  have hmp : IsLocalMax (fun s => val (P*a+s*(x*a)) (Q*b+s*(y*b))) 0 := by
    simpa only [add_mul,mul_assoc] using hm
  have hmn : IsLocalMax (fun s => val (P*a+s*(-x*a)) (Q*b+s*(-y*b))) 0 := by
    have hc : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    have h' : ∀ᶠ s in 𝓝 (0:ℝ), val (P*a + s*(x*a)) (Q*b + s*(y*b)) ≤
        val (P*a + 0*(x*a)) (Q*b + 0*(y*b)) := hmp
    filter_upwards [hc.eventually h'] with s hs
    simpa only [neg_mul,mul_neg,zero_mul,neg_zero,add_zero] using hs
  have hd : 0 < x*Q-y*P := sub_pos.mpr ((mul_neg_of_neg_of_pos hy hP).trans (mul_pos hx hQ))
  have ht : y*P < x*Q := sub_pos.mp hd
  have he {a' b' : ℝ} {c d : ℝ} (h : 0 < a'*c*Q + b'*d*P) :
      0 < a'*(c*a)*(Q*b) + b'*(d*b)*(P*a) := by
    linear_combination (a*b)*h
  refine ⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩
  · by_contra! hf
    exact rise_impossible (mul_pos hP ha) (mul_pos hQ hb) hmp
      (he (by linarith)) (he (by linarith))
  · by_contra! hf
    exact rise_impossible (mul_pos hP ha) (mul_pos hQ hb) hmn
      (he (by linarith)) (he (by linarith))

lemma scalar_lb {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (min P Q)^25 ≤ val P Q := by
  have h := le_min hP hQ
  calc
    _ = val (min P Q) (min P Q) := by
      unfold val
      rw [←pow_add,←pow_add]
      norm_num
    _ ≤ _ := val_mono h h (min_le_left _ _) (min_le_right _ _)

lemma prod_lb {P Q c : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : c^25 < val P Q) : c^2 < P*Q := by
  have hk : (c^2)^25 < (P*Q)^25 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,pow_two,mul_pow]
    obtain ⟨ha,hb⟩ := lt_min_iff.mp h
    calc
      _ ≤ (P^13*Q^12) * c^25 := mul_le_mul_of_nonneg_right ha.le (by positivity)
      _ < (P^13*Q^12) * (P^12*Q^13) := mul_lt_mul_of_pos_left hb
        ((pow_nonneg hc 25).trans_lt ha)
      _ = _ := by ring
  exact lt_of_not_ge (fun hn => hk.not_ge (pow_le_pow_left₀ (by positivity) hn _))

lemma tri_base (m : ℕ) {P Q : ℝ} (hc : 0 ≤ P) (hd : 0 ≤ Q)
    {x p : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : P ≤ high (m+1) x p) (hb : Q ≤ low (m+1) x p) :
    ∃ y ∈ Set.Icc (0:ℝ) 1, ∃ r ∈ Set.Icc (0:ℝ) 1,
      val P Q ≤ (min (high (m+1) y r) (low (m+1) y r))^25 := by
  obtain ⟨y,hy,r,hr,he,h⟩ := penalty_family m
  exact ⟨y,Set.Ioo_subset_Icc_self hy,r,Set.Ioo_subset_Icc_self hr,by
    rw [min_eq_left he.le]
    exact (val_mono hc hd ha hb).trans (h _ hx _ hp)⟩

end
end DicePenalty

namespace DicePenalty
open DiceSort DiceOpt DiceGlobal DiceConnect DicePrivate DiceStep DiceChord
open OMA.S_matching_pennies_pairwise_shared_dice
open Filter Topology
open scoped Classical
noncomputable section
variable {I E : Type} [Fintype I] [Fintype E]

private def Centered (p : E → ℝ) (g : Gate I E) : Prop :=
  ∀ e, Active p e → multip (binaryHeads p g) (binaryTails p g)
    (slope (DiceOpt.H g) p e) (slope (DiceOpt.T g) p e) ∈ Set.Icc (48/100:ℝ) (52/100)

private def award (a b : ℝ) (p : E → ℝ) (g : Gate I E) : ℝ :=
  val (binaryHeads p g * a) (binaryTails p g * b)

omit [Fintype I] [Fintype E] in
lemma coin_nn {p : E → ℝ} (hp : box p) (e : E) (x : Fin 2) : 0 ≤ coin (p e) x := by
  unfold coin
  split
  · exact sub_nonneg.mpr (hp.2 e)
  · exact hp.1 e

lemma nonneg {V : I → E → Prop} {g : Gate I E} {p : E → ℝ} (hg : Valid V g) (hp : box p) :
    0 ≤ binaryHeads p g ∧ 0 ≤ binaryTails p g :=
  ⟨DiceFinner.weighted_nonneg _ (coin_nn hp) _ (fun x =>
    Finset.prod_nonneg fun i _ => (hg.2.1.bounded i x).1),
   DiceFinner.weighted_nonneg _ (coin_nn hp) _ (fun x =>
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hg.2.1.bounded i x).2)⟩

lemma opt_cont {V : I → E → Prop} {g : Gate I E} {p : E → ℝ}
    (hg : Valid V g) (hp : box p) (F : ℝ → ℝ → ℝ)
    (hcF : Continuous (fun z : ℝ × ℝ => F z.1 z.2)) :
    ∃ (u : Gate I E) (r : E → ℝ), Valid V u ∧ box r ∧
      (∀ (v : Gate I E) (s : E → ℝ), Valid V v → box s →
         F (binaryHeads s v) (binaryTails s v) ≤ F (binaryHeads r u) (binaryTails r u)) := by
  let D := {f : Gate I E | Valid V f}
  have hd : D.Finite := by
    let R := {f : (E → Fin 2) → ℝ | ∀ x, f x ∈ ({0,1} : Set ℝ)}
    have hr : R.Finite :=
      Set.Finite.pi' (t := fun _ : E → Fin 2 => ({0,1} : Set ℝ))
        (fun _ => by simp)
    refine (Set.Finite.pi' (t := fun _ : I => R) (fun _ => hr)).subset ?_
    intro f hf i x
    exact (show Valid V f from hf).2.1 i x
  let A := fun z : Gate I E × (E → ℝ) => binaryHeads z.2 z.1
  let B := fun z : Gate I E × (E → ℝ) => binaryTails z.2 z.1
  have hc (e : E) (b : Fin 2) :
      Continuous (fun z : Gate I E × (E → ℝ) => coin (z.2 e) b) := by
    unfold coin
    split_ifs <;> fun_prop
  have ha : Continuous A := by
    unfold A binaryHeads weighted
    exact continuous_finsetSum _ (fun x _ =>
      (continuous_finsetProd _ (fun e _ => hc e (x e))).mul (by fun_prop))
  have hb : Continuous B := by
    unfold B binaryTails weighted
    exact continuous_finsetSum _ (fun x _ =>
      (continuous_finsetProd _ (fun e _ => hc e (x e))).mul (by fun_prop))
  let S := D ×ˢ Set.Icc (0:E → ℝ) 1
  have hs : IsCompact S := hd.isCompact.prod isCompact_Icc
  have hval : Continuous (fun z => F (A z) (B z)) := hcF.comp (ha.prodMk hb)
  obtain ⟨⟨u,r⟩,⟨hu,hr⟩,hm⟩ := hs.exists_isMaxOn (show S.Nonempty from
    ⟨(g,p),hg,hp⟩) hval.continuousOn
  exact ⟨u,r,hu,hr,fun v s hv hs => hm (show (v,s) ∈ S from ⟨hv,hs⟩)⟩

lemma val_cont (a b : ℝ) : Continuous (fun z : ℝ × ℝ => val (z.1*a) (z.2*b)) := by
  unfold val
  fun_prop

theorem best {V : I → E → Prop} {g : Gate I E} {p : E → ℝ}
    (hg : Valid V g) (hp : box p) {a b : ℝ} (h₀ : 0 < a) (h₀' : 0 < b) :
    ∃ (u : Gate I E) (q : E → ℝ), MaximalPayoffs V u q ∧
      (∀ (v : Gate I E) (s : E → ℝ), Valid V v → box s → award a b s v ≤ award a b q u) := by
  obtain ⟨u,r,hu,hr,hm⟩ := opt_cont hg hp (fun x y => val (x*a) (y*b)) (val_cont a b)
  obtain ⟨v,q,hq,h₁,h₂⟩ := maximize (show Valid V u from hu) (show box r from hr)
  obtain ⟨h₃,h₄⟩ := nonneg (show Valid V u from hu) (show box r from hr)
  refine ⟨v,q,hq,?_⟩
  intro f s hf hs
  have hh : award a b s f ≤ award a b r u := hm f s hf hs
  apply hh.trans
  unfold award
  exact (val_mono (mul_nonneg h₃ h₀.le) (mul_nonneg h₄ h₀'.le)
    (mul_le_mul_of_nonneg_right h₁ h₀.le) (mul_le_mul_of_nonneg_right h₂ h₀'.le))

theorem of_best {V : I → E → Prop} {g : Gate I E} {p : E → ℝ}
    (hg : MaximalPayoffs V g p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < binaryHeads p g) (ht : 0 < binaryTails p g)
    (h : ∀ v s, Valid V v → box s → award a b s v ≤ award a b p g) : Centered p g := by
  intro e he
  obtain ⟨hx,hy⟩ := hg.2.1.2.1 e he
  have h₁ : Separate (DiceOpt.H g) := separate_ev (fun x => ∏ i, g i x)
  have h₂ : Separate (DiceOpt.T g) := separate_ev (fun x => ∏ i, (1 - g i x))
  apply near_half hh ht hx hy ha hb
  have hm : ∀ᶠ s in 𝓝 (0:ℝ), p e + s ∈ Set.Ioo (0:ℝ) 1 := by
    exact (show ContinuousAt (fun s => p e+s) 0 by fun_prop).eventually
      (isOpen_Ioo.mem_nhds (by simpa [Active] using he))
  filter_upwards [hm] with s hs
  have hz := h g _ hg.1 (move_box hg.2.1.1.1 e (Set.Ioo_subset_Icc_self hs))
  change val (DiceOpt.H g (move p e s) * a) (DiceOpt.T g (move p e s) * b) ≤ _ at hz
  rw [h₁ p e s,h₂ p e s] at hz
  simpa only [zero_mul,add_zero,award,DiceOpt.H,DiceOpt.T] using! hz

lemma ranked {m : ℕ} {c : ℝ} (hc : IsGreatest (groupPairsValues m) c) :
    0 < c ∧ threshold ≤ 2^(2*m+3)*c*c := by
  have href : (278:ℝ)/1000 ≤ 2^m * min ((1-(3473:ℝ)/10000)^3 * (1/2)^m)
      ((3*((3473:ℝ)/10000)^2 - 2*(3473/10000)^3) * (1-1/2)^m) := by
    rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^m)]
    apply le_min <;> rw [mul_left_comm,← mul_pow] <;> norm_num
  have hw := hc.2 (show min ((1-(3473:ℝ)/10000)^3 * (1/2)^m)
      ((3*((3473:ℝ)/10000)^2 - 2*(3473/10000)^3) * (1-1/2)^m) ∈ groupPairsValues m from
        ⟨3473/10000,by norm_num,1/2,by norm_num,rfl⟩)
  have ha := href.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hh : 0 < 2^m*c := lt_of_lt_of_le (by norm_num) ha
  refine ⟨pos_of_mul_pos_right hh (by positivity),?_⟩
  calc
    _ ≤ 8*((2^m*c)*(2^m*c)) := by
      rw [threshold,pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha ha (by norm_num) hh.le) (by norm_num)
    _ = _ := by rw [pow_add,Nat.mul_comm 2 m,pow_mul]; ring

lemma above {n k : ℕ} {P Q c r : ℝ} (hc : 0 < c)
    (ht : threshold ≤ 2^(n+2*k)*c*c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (h : c^25 < val (P*r^k) (Q*(1-r)^k)) :
    0 < P ∧ 0 < Q ∧ 0 < r^k ∧ 0 < (1-r)^k ∧ threshold ≤ 2^n*P*Q := by
  have ha := pow_nonneg hr.1 k
  have hb := pow_nonneg (sub_nonneg.mpr hr.2) k
  have hm := prod_lb hc.le (mul_nonneg hP ha) (mul_nonneg hQ hb) h
  have hn : 0 < P*r^k * (Q*(1-r)^k) := lt_trans (by positivity) hm
  have h₁ := pos_of_mul_pos_left hn (mul_nonneg hQ hb)
  have h₂ := pos_of_mul_pos_right hn (mul_nonneg hP ha)
  refine ⟨pos_of_mul_pos_left h₁ ha,pos_of_mul_pos_left h₂ hb,pos_of_mul_pos_right h₁ hP,
    pos_of_mul_pos_right h₂ hQ,ht.trans ?_⟩
  calc
    _ = 2^(n+2*k) * c^2 := by ring
    _ ≤ 2^(n+2*k) * (P*r^k * (Q*(1-r)^k)) :=
      mul_le_mul_of_nonneg_left hm.le (by positivity)
    _ = 2^n*P*Q * (4*r*(1-r))^k := by
      rw [pow_add,pow_mul,show (2:ℝ)^2=4 by norm_num,mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀
      (mul_nonneg (by have := hr.1; positivity) (sub_nonneg.mpr hr.2))
      (by nlinarith [sq_nonneg (2*r-1)]))

lemma bound_cover {m : ℕ} (hm : 1 ≤ m) {P Q c : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hc : IsGreatest (groupPairsValues m) c) (h : Cover m P Q) : val P Q ≤ c^25 := by
  cases m with
  | zero => omega
  | succ m =>
    have h₀ {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) {a p : ℝ}
        (ha : a ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
        (hu' : U ≤ top (m+1) a p) (hv' : V ≤ bottom (m+1) a p) : val U V ≤ c^25 := by
      have hx : 1-a ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
      have hb : V ≤ low (m+1) (1-a) p := hv'.trans_eq (by unfold bottom low; ring)
      obtain ⟨y,hy,r,hr,hv⟩ := tri_base m hu hv hx hp hu' hb
      have hy' : 1-y ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
      have ht := hc.2 (show min (high (m+1) y r) (low (m+1) y r) ∈ groupPairsValues (m+1)
        from ⟨1-y,hy',r,hr,by unfold high low; congr 1 <;> ring⟩)
      refine hv.trans (pow_le_pow_left₀ (le_min ?_ ?_) ht _)
      · exact mul_nonneg (pow_nonneg hy.1 _) (pow_nonneg hr.1 _)
      · exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hy.1]))
          (pow_nonneg (sub_nonneg.mpr hr.2) _)
    obtain ⟨a,ha,p,hp,⟨hu,hv⟩|⟨hv,hu⟩⟩ := h
    · exact h₀ hP hQ ha hp hu hv
    · rw [val_symm]
      exact h₀ hQ hP ha hp hv hu

open DiceCut DiceReroute DiceHub DicePart

private def Focus : Prop :=
  ∀ (m : ℕ) (p : Die (2*m+3+2) → ℝ) (g : Tri.Sheet (2*m+3+2)),
    MaximalPayoffs (incidence _) g p → Centered p g →
    0 < binaryHeads p g → 0 < binaryTails p g →
    2^(2*m+3+2)*binaryHeads p g*binaryTails p g ∈ Set.Icc DiceStep.threshold 1 →
    NoCommon _ p g → (∀ i, 2 ≤ (DiceDegree.star p i).card) →
    2*m+3+2 < (DiceOpt.support p).card → ¬ DicePaths.Path p →
    Pass p (DiceClamp.clamp g p) →
    (∀ i, Signal p (wire i) (DiceClamp.clamp g p i)) → DiceReroute.Closed p →
    DiceCut.Connected p → Removable p g

lemma resolve (h : Focus) (m : ℕ) (p : Die (2*m+3+2) → ℝ) (g : Tri.Sheet (2*m+3+2))
    (hmax : MaximalPayoffs (incidence _) g p) (hctr : Centered p g)
    (ha : 0 < binaryHeads p g) (hb : 0 < binaryTails p g)
    (ht : DiceStep.threshold ≤ 2^(2*m+3+2)*binaryHeads p g*binaryTails p g) :
    Removable p g := by
  by_contra hno
  have hnc : NoCommon _ p g := by
    by_contra hc
    unfold NoCommon at hc
    push Not at hc
    obtain ⟨e,h₀,h₁⟩ := hc
    exact hno (remove_forced (by omega) p g hmax.2.1.1.1 hmax.1 e h₀ h₁)
  have hh := DiceDegree.degree hmax.2.1.1.1 hmax.1 ha hb hnc
  have hd := DiceDegree.degree_two (by omega) hh
  have hpath : ¬ DicePaths.Path p :=
    fun hp => hno (DiceStrip.remove_adjacent (by omega) hmax.2.1.1.1 hmax.1 ha hb hnc hp)
  rcases DiceDegree.degree_cases (by omega) hh with htwo|hmore
  · rcases DicePaths.classify_two (by omega) htwo with hyes|⟨i,j,k,a,b,c,hs,hs',hd'⟩
    · exact hpath hyes
    · exact (exclude_two hs hs' hd' hmax.1 hmax.2.1.1.1).not_ge ht
  · have hpass := DiceHub.pass hmax.2.1.1.1 hmax.1 ht
    have hc : ∀ e, p e ∈ Set.Icc (0:ℝ) 1 :=
      fun e => ⟨hmax.2.1.1.1.1 e,hmax.2.1.1.1.2 e⟩
    apply hno
    apply h m p g hmax hctr ha hb ⟨ht,DiceFinner.binary_bound p g hc hmax.1.1 hmax.1.2.1⟩
      hnc hd hmore hpath hpass
      (DiceHub.signal hmax.2.1.1.1 (DiceClamp.valid hmax.1 p) hpass)
      (must_close (by omega) hmax ha hb ht hnc hno)
    by_contra hh'
    exact hno (split_remove hmax.2.1.1.1 hmax.1 hd hh')

lemma triple_case {k : ℕ} (hk : 1 ≤ k)
    {P Q r c : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hc : IsGreatest (groupPairsValues k) c)
    (hl : legal 3 P Q) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    val (P*r^k) (Q*(1-r)^k) ≤ c^25 := by
  have hx := pow_nonneg hr.1 k
  have hy := pow_nonneg (sub_nonneg.mpr hr.2) k
  apply bound_cover hk (mul_nonneg hp hx) (mul_nonneg hq hy) hc
  obtain ⟨a,ha,t,_,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := DiceConnect.three hl
  · simp only [top,bottom,pow_zero,mul_one] at h₁ h₂
    exact ⟨a,ha,r,hr,Or.inl ⟨mul_le_mul_of_nonneg_right h₁ hx,
      mul_le_mul_of_nonneg_right h₂ hy⟩⟩
  · simp only [top,bottom,pow_zero,mul_one] at h₁ h₂
    refine ⟨a,ha,1-r,⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩,Or.inr ⟨
      mul_le_mul_of_nonneg_right h₁ hy,?_⟩⟩
    rw [bottom,sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right h₂ hx

lemma add_pair (k : ℕ) {P Q U V r t : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : P ≤ U*t) (hv : Q ≤ V*(1-t)) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, val (P*r^k) (Q*(1-r)^k) ≤ val (U*z^(k+1)) (V*(1-z)^(k+1)) := by
  obtain ⟨z,hz,hx,hy⟩ := pair_mean k hr ht
  have ha := pow_nonneg hr.1 k
  have hb := pow_nonneg (sub_nonneg.mpr hr.2) k
  refine ⟨z,hz,val_mono (mul_nonneg hP ha) (mul_nonneg hQ hb) ?_ ?_⟩
  · calc
      _ ≤ U*t*r^k := mul_le_mul_of_nonneg_right hu ha
      _ = U*(r^k*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hU
  · calc
      _ ≤ V*(1-t)*(1-r)^k := mul_le_mul_of_nonneg_right hv hb
      _ = V*((1-r)^k*(1-t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hV

lemma reduction (h : Focus) (m k : ℕ) (hm : 1 ≤ m+k)
    (P Q r c : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hc : IsGreatest (groupPairsValues (m+k)) c)
    (hl : legal (2*m+3) P Q) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    val (P*r^k) (Q*(1-r)^k) ≤ c^25 := by
  induction m generalizing k P Q r with
  | zero =>
    rw [zero_add] at hm hc
    exact triple_case hm hr hc hl hp hq
  | succ m ih =>
    rw [show 2*(m+1)+3=2*m+3+2 by omega] at hl
    by_contra! hwin
    obtain ⟨hcpos,hth⟩ := ranked hc
    rw [show 2*(m+1+k)+3 = 2*m+3+2+2*k by omega] at hth
    obtain ⟨_,_,ha,hb,_⟩ := above hcpos hth hp hq hr hwin
    obtain ⟨p,g,hp',hl,hg,hmono,rfl,rfl⟩ := hl
    have hbox : box p := ⟨fun e => (hp' e).1,fun e => (hp' e).2⟩
    have hg' : Valid (incidence _) g := ⟨hl,hg,hmono⟩
    obtain ⟨u,q,hmax,hbest⟩ := best hg' hbox ha hb
    have hs : c^25 < val (binaryHeads q u * r^k) (binaryTails q u * (1-r)^k) :=
      hwin.trans_le (hbest g p hg' hbox)
    obtain ⟨hu,hv⟩ := nonneg hmax.1 hmax.2.1.1.1
    obtain ⟨ha',hb',_,_,ht⟩ := above hcpos hth hu hv hr hs
    obtain ⟨U,V,t,hUV,ht',hU,hV⟩ :=
      resolve h m q u hmax (of_best hmax ha hb ha' hb' hbest) ha' hb' ht
    obtain ⟨hu',hv',_⟩ := DiceStep.residual ht hu hv ht' hU hV
    obtain ⟨z,hz,hz'⟩ := add_pair k hr ht' hu hv hu' hv' hU hV
    apply hs.not_ge
    exact hz'.trans (ih (k+1) (by omega) U V z hz
      (by rwa [show m+(k+1)=m+1+k by omega]) hUV hu' hv')

theorem from_focus (h : Focus) :
    ∀ n : ℕ, Odd n → 5 ≤ n → IsGreatest (groupPairsValues ((n - 3) / 2)) (value n) := by
  apply DicePrivate.sufficient
  intro m n hn hm c hc p g hp hl hg hu
  subst n
  by_contra! hwin
  obtain ⟨hP,hQ,_⟩ := competitive hc hwin
  have hr := reduction h m 0 hm _ _ 0 c (by norm_num) hc ⟨p,g,hp,hl,hg,hu,rfl,rfl⟩ hP hQ
  simp only [pow_zero,mul_one] at hr
  have hc0 := (ranked hc).1
  exact (pow_lt_pow_left₀ hwin hc0.le (by norm_num : (25:ℕ) ≠ 0)).not_ge
    ((scalar_lb hP hQ).trans hr)

end
end DicePenalty

open DiceSort DiceOpt DiceGlobal DicePrivate DiceStep DiceHub DicePenalty
open OMA.S_matching_pennies_pairwise_shared_dice
open scoped Classical

/-!
## The remaining finite problems

For n = 2m+5 vertices, p gives each bit's probability of being 1. A gate
g i is a real-valued table on all bit vectors. Validity requires it to be
local, {0,1}-valued and increasing. Only the pairs with 0 < p e < 1 count
toward degree and connectedness. P and Q are the two unanimity masses.

MaximalPayoffs includes regularity and Pareto maximality among all such
finite tables and biases. Centered bounds the common tangent multiplier.
The product test reads 0.618272 ≤ 2^n P Q ≤ 1. NoCommon forbids a single
wire from being necessary for both unanimous events. Pass and Signal are
the star tests proved above, after fixing the deterministic wires.
Closed requires the two neighbors of each degree-two vertex to be linked.

In each conclusion Removable asks for a legal network on two fewer
vertices with payoffs U,V and a number r in [0,1] such that P ≤ r U and
Q ≤ (1-r) V. The network can be completely rewired. All auxiliary
definitions are local to this file. To work with a step, unfold its H
and use the displayed definitions here to give names to the predicates
by definitional equality.
-/

/-- A degree-two vertex lies on an active triangle. -/
def H1 : Prop :=
  ∀ (m : ℕ) (p : Die (2*m+3+2) → ℝ) (g : Gate (Fin (2*m+3+2)) (Die (2*m+3+2))),
    MaximalPayoffs (incidence _) g p → Centered p g →
    0 < binaryHeads p g → 0 < binaryTails p g →
    2^(2*m+3+2)*binaryHeads p g*binaryTails p g ∈ Set.Icc DiceStep.threshold 1 →
    NoCommon _ p g → (∀ i, 2 ≤ (DiceDegree.star p i).card) →
    2*m+3+2 < (DiceOpt.support p).card → ¬ DicePaths.Path p →
    Pass p (DiceClamp.clamp g p) →
    (∀ i, Signal p (wire i) (DiceClamp.clamp g p i)) → DiceReroute.Closed p →
    DiceCut.Connected p →
    (∃ i, (DiceDegree.star p i).card = 2) → Removable p g

/-- Every degree is at least three. Some active bit must be high for
unanimous Heads or low for unanimous Tails. -/
def H2 : Prop :=
  ∀ (m : ℕ) (p : Die (2*m+3+2) → ℝ) (g : Gate (Fin (2*m+3+2)) (Die (2*m+3+2))),
    MaximalPayoffs (incidence _) g p → Centered p g →
    0 < binaryHeads p g → 0 < binaryTails p g →
    2^(2*m+3+2)*binaryHeads p g*binaryTails p g ∈ Set.Icc DiceStep.threshold 1 →
    NoCommon _ p g → (∀ i, 3 ≤ (DiceDegree.star p i).card) →
    2*m+3+2 < (DiceOpt.support p).card → ¬ DicePaths.Path p →
    Pass p (DiceClamp.clamp g p) →
    (∀ i, Signal p (wire i) (DiceClamp.clamp g p i)) → DiceReroute.Closed p →
    DiceCut.Connected p →
    (∃ e, Active p e ∧ (DiceGlobal.head p g e 0 ≤ 0 ∨ DiceGlobal.tail p g e 1 ≤ 0)) → Removable p g

/-- Every degree is at least three and neither sign needs a particular
outcome of any one active bit. -/
def H3 : Prop :=
  ∀ (m : ℕ) (p : Die (2*m+3+2) → ℝ) (g : Gate (Fin (2*m+3+2)) (Die (2*m+3+2))),
    MaximalPayoffs (incidence _) g p → Centered p g →
    0 < binaryHeads p g → 0 < binaryTails p g →
    2^(2*m+3+2)*binaryHeads p g*binaryTails p g ∈ Set.Icc DiceStep.threshold 1 →
    NoCommon _ p g → (∀ i, 3 ≤ (DiceDegree.star p i).card) →
    2*m+3+2 < (DiceOpt.support p).card → ¬ DicePaths.Path p →
    Pass p (DiceClamp.clamp g p) →
    (∀ i, Signal p (wire i) (DiceClamp.clamp g p i)) → DiceReroute.Closed p →
    DiceCut.Connected p →
    (∀ e, Active p e → 0 < DiceGlobal.head p g e 0 ∧ 0 < DiceGlobal.tail p g e 1) → Removable p g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_matching_pennies_pairwise_shared_dice.main := by
  intro h₁ h₂ h₃
  apply DicePenalty.from_focus
  intro m p g hmax hcent hp hq hscore hfree hdeg he hpath hpass hsignal hclosed hconn
  by_cases htwo : ∃ i, (DiceDegree.star p i).card = 2
  · exact h₁ m p g hmax hcent hp hq hscore hfree hdeg he hpath hpass hsignal hclosed hconn htwo
  have hd : ∀ i, 3 ≤ (DiceDegree.star p i).card := by
    intro i
    have h := hdeg i
    have hne : (DiceDegree.star p i).card ≠ 2 := fun hh => htwo ⟨i,hh⟩
    omega
  by_cases hforce : ∃ e, Active p e ∧ (DiceGlobal.head p g e 0 ≤ 0 ∨ DiceGlobal.tail p g e 1 ≤ 0)
  · exact h₂ m p g hmax hcent hp hq hscore hfree hd he hpath hpass hsignal hclosed hconn hforce
  · apply h₃ m p g hmax hcent hp hq hscore hfree hd he hpath hpass hsignal hclosed hconn
    exact fun e he => ⟨lt_of_not_ge (fun hh => hforce ⟨e,he,Or.inl hh⟩),
      lt_of_not_ge (fun hh => hforce ⟨e,he,Or.inr hh⟩)⟩

end OMA.R_matching_pennies_pairwise_shared_dice_R1
