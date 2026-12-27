import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-!
## From sign tests and one global count to a weighted zero bound

The endpoint and positive count are those of Platt and Trudgian,
Theorem 1 and Section 2 of https://arxiv.org/abs/2004.09765.
The count and the sign data remain obligations. We add a coarse
index check on the left endpoints so that no separate weighted
zero-counting estimate is needed.

The completed zeta function is real on the line. Continuity turns
the sign tests into distinct zeros, and reflection doubles their
number. Every strip zero contributes at least one to the count.
Saturation therefore certifies both completeness and simplicity.
For indices n starting at 1, each positive zero costs at most
log(n+1)/(5n). The telescoping estimate below gives 100 per sign.
-/

open Real Finset
open scoped ComplexConjugate

/-- An upper count alone, including multiplicities and both signs.
Turing's method can bound this from a short window above the endpoint. -/
def H1 : Prop := ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800) →
    (∑ z ∈ S, analyticOrderNatAt riemannZeta z) ≤ 24726306874276

/-- Rational sign tests on a real function. Each sample interval has
a lower endpoint satisfying a coarse growth check on its index. -/
def H2 : Prop := ∃ a b : ℕ → ℚ,
    (∀ i : ℕ, i < 12363153437138 →
      1 ≤ a i ∧ a i < b i ∧ b i ≤ 3000175332800 ∧
      5*((i:ℝ)+1) ≤ (a i:ℝ) * Real.log ((i:ℝ)+2) ∧
      (completedRiemannZeta (1/2 + (a i:ℂ)*Complex.I)).re *
        (completedRiemannZeta (1/2 + (b i:ℂ)*Complex.I)).re < 0) ∧
    ∀ i j : ℕ, i < j → j < 12363153437138 → b i < a j

lemma pt_re (t : ℝ) : ((1/2 + (t:ℂ)*Complex.I)).re = 1/2 := by simp
lemma pt_im (t : ℝ) : ((1/2 + (t:ℂ)*Complex.I)).im = t := by simp
lemma pt_ne (t : ℝ) : (1/2 + (t:ℂ)*Complex.I) ≠ 0 ∧ (1/2 + (t:ℂ)*Complex.I) ≠ 1 := by
  constructor <;> intro h <;> have e := congrArg Complex.re h <;> norm_num at e

lemma comp (t : ℝ) : completedRiemannZeta ((1/2 + (t:ℂ)*Complex.I)) =
    riemannZeta ((1/2 + (t:ℂ)*Complex.I)) * Complex.Gammaℝ ((1/2 + (t:ℂ)*Complex.I)) := by
  rw [riemannZeta_def_of_ne_zero (pt_ne t).1, div_mul_cancel₀]
  exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [pt_re];norm_num)

lemma conj_pt (t : ℝ) : conj ((1/2 + (t:ℂ)*Complex.I)) = (1/2 + ((-t:ℝ):ℂ)*Complex.I) := by
  apply Complex.ext <;> simp

lemma reflected (t : ℝ) : completedRiemannZeta ((1/2 + ((-t:ℝ):ℂ)*Complex.I)) = completedRiemannZeta ((1/2 + (t:ℂ)*Complex.I)) := by
  rw [show (1/2 + ((-t:ℝ):ℂ)*Complex.I) = 1 - (1/2 + (t:ℂ)*Complex.I) by push_cast; ring,completedRiemannZeta_one_sub]

lemma gamma_conj (s : ℂ) : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have e : (π:ℂ) ^ conj (-s/2) = conj ((π:ℂ)^(-s/2)) := by
    rw [Complex.cpow_conj,Complex.conj_ofReal]
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have f := Complex.Gamma_conj (s/2)
  simp only [map_div₀,map_neg,map_ofNat] at e f
  rw [Complex.Gammaℝ,Complex.Gammaℝ,e,f,map_mul]

lemma real_value (t : ℝ) : ((completedRiemannZeta ((1/2 + (t:ℂ)*Complex.I))).re : ℂ) = completedRiemannZeta ((1/2 + (t:ℂ)*Complex.I)) := by
  apply Complex.conj_eq_iff_re.mp
  conv_rhs => rw [← reflected t,comp,← conj_pt]
  rw [comp t,map_mul,riemannZeta_conj,gamma_conj]

lemma bracket {a b : ℝ} (h : a < b) (v : (completedRiemannZeta ((1/2 + (a:ℂ)*Complex.I))).re * (completedRiemannZeta ((1/2 + (b:ℂ)*Complex.I))).re < 0) :
    ∃ t ∈ Set.Icc a b, riemannZeta ((1/2 + (t:ℂ)*Complex.I)) = 0 ∧ riemannZeta ((1/2 + ((-t:ℝ):ℂ)*Complex.I)) = 0 := by
  have c : Continuous (fun x : ℝ => (completedRiemannZeta ((1/2 + (x:ℂ)*Complex.I))).re) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have y : Continuous (fun x : ℝ => (1/2 + (x:ℂ)*Complex.I)) := by fun_prop
    have yt := y.continuousAt (x:=t)
    have v := (differentiableAt_completedZeta (pt_ne t).1 (pt_ne t).2).continuousAt
    have z := v.comp (f:=fun x : ℝ => 1/2 + (x:ℂ)*Complex.I) (x:=t) yt
    exact Complex.continuous_re.continuousAt.comp z
  have e : 0 ∈ (fun x : ℝ => (completedRiemannZeta ((1/2 + (x:ℂ)*Complex.I))).re) '' Set.Icc a b := by
    rcases mul_neg_iff.mp v with s|s
    · exact intermediate_value_Icc' h.le c.continuousOn ⟨s.2.le,s.1.le⟩
    · exact intermediate_value_Icc h.le c.continuousOn ⟨s.1.le,s.2.le⟩
  obtain ⟨t,ht,w⟩ := e
  dsimp only at w
  have r : riemannZeta ((1/2 + (t:ℂ)*Complex.I)) = 0 := by
    rw [riemannZeta_def_of_ne_zero (pt_ne t).1,← real_value,w,Complex.ofReal_zero,zero_div]
  exact ⟨t,ht,r,by rw [← conj_pt,riemannZeta_conj,r,map_zero]⟩

lemma order_one {z : ℂ} (hz : riemannZeta z = 0) (v : z.re < 1) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  have u : AnalyticOnNhd ℂ riemannZeta {(1:ℂ)}ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ isClosed_singleton.isOpen_compl
    exact fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
  have r : z ∈ ({(1:ℂ)}ᶜ : Set ℂ) := by
    change z ≠ 1
    rintro rfl
    simp at v
  have c := (isPathConnected_compl_singleton_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) (1:ℂ)).isConnected.isPreconnected
  have q : analyticOrderAt riemannZeta 0 = 0 := analyticOrderAt_eq_zero.mpr
    (Or.inr (by rw [riemannZeta_zero]; norm_num))
  have a := u.analyticOrderAt_ne_top_of_isPreconnected c
    (show (0:ℂ) ∈ ({(1:ℂ)}ᶜ : Set ℂ) by simp) r (by rw [q];simp)
  obtain ⟨f,_,hf,eq⟩ := (u z r).analyticOrderAt_ne_top.mp a
  by_contra! t
  have e := eq.eq_of_nhds
  rw [show analyticOrderNatAt riemannZeta z = 0 by omega,pow_zero,one_smul,hz] at e
  exact hf e.symm

lemma log_bound {x : ℝ} (hx : 0 < x) (h : x ≤ 12363153437139) : log x ≤ 30.5 := by
  have i := log_le_log hx (show x ≤ (2:ℝ)^44 by linarith)
  rw [log_pow] at i
  norm_num at i
  linarith [Real.log_two_lt_d9]

-- A discrete antiderivative bounds the sum without rounding a logarithm
-- at every sample. The correction term is bounded by 33 in total.
lemma step_cost {n : ℝ} (h : 1 ≤ n) (t : n ≤ 12363153437139) :
    log (n+1)/n ≤ (log (n+1)^2/2 - 33/(n+1)) - (log n^2/2 - 33/n) := by
  have p : 0 < n := by linarith
  have a := log_le_sub_one_of_pos (show 0 < (n+1)/n by positivity)
  rw [log_div (by positivity) p.ne',add_div,div_self p.ne'] at a
  have b := log_le_sub_one_of_pos (show 0 < n/(n+1) by positivity)
  rw [log_div p.ne' (by positivity)] at b
  have d : 1/(n+1) ≤ log (n+1) - log n := by
    linarith [show n/(n+1) + 1/(n+1) = 1 by field_simp]
  have e : log n * (1/(n+1)) ≤ log (n+1)^2/2 - log n^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left d (log_nonneg h),sq_nonneg (log (n+1)-log n)]
  have f : (log n + 1/n)/n ≤ log n * (1/(n+1)) + 33/n - 33/(n+1) := by
    field_simp
    nlinarith [log_bound p t]
  linarith [div_le_div_of_nonneg_right (show log (n+1) ≤ log n + 1/n by linarith) p.le]

lemma cost (N : ℕ) (hN : N ≤ 12363153437138) (r : ℕ → ℝ)
    (h : ∀ i < N, 0 < r i ∧ 5*((i:ℝ)+1) ≤ r i * log ((i:ℝ)+2)) :
    ∑ i ∈ range N, (1:ℝ) / r i ≤ 100 := by
  have e : 5*(∑ i ∈ range N, (1:ℝ) / r i) ≤ ∑ i ∈ range N, ((log (((i+1:ℕ):ℝ)+1)^2 / 2 - 33 / (((i+1:ℕ):ℝ)+1)) - (log ((i:ℝ)+1)^2 / 2 - 33 / ((i:ℝ)+1))) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have v := mem_range.mp hi
    obtain ⟨p,q⟩ := h i v
    have b : (i:ℝ)+1 ≤ 12363153437139 := by exact_mod_cast (show i+1 ≤ 12363153437139 by omega)
    push_cast
    rw [add_assoc,one_add_one_eq_two]
    have m := step_cost (show 1 ≤ (i:ℝ)+1 by simp) b
    rw [add_assoc,one_add_one_eq_two] at m
    apply le_trans _ m
    field_simp
    nlinarith
  rw [sum_range_sub (fun i : ℕ => log ((i:ℝ)+1)^2 / 2 - 33 / ((i:ℝ)+1))] at e
  have f := log_bound (show 0 < (N:ℝ)+1 by positivity)
    (show (N:ℝ)+1 ≤ 12363153437139 by exact_mod_cast (show N+1 ≤ 12363153437139 by omega))
  norm_num at e ⊢
  nlinarith [log_nonneg (show 1 ≤ (N:ℝ)+1 by simp),
    show (0:ℝ) ≤ 33/((N:ℝ)+1) by positivity]

lemma unpack (h : H2) :
    ∃ t : ℕ → ℝ, StrictMonoOn t (↑(range 12363153437138) : Set ℕ) ∧
    ∀ i < 12363153437138, 1 ≤ t i ∧ t i ≤ 3000175332800 ∧
    5*((i:ℝ)+1) ≤ t i * log ((i:ℝ)+2) ∧
    riemannZeta ((1/2 + (t i:ℂ)*Complex.I)) = 0 ∧ riemannZeta ((1/2 + ((-t i:ℝ):ℂ)*Complex.I)) = 0 := by
  obtain ⟨a,b,d,sep⟩ := h
  have e (i : ℕ) (hi : i < 12363153437138) :
      ∃ t ∈ Set.Icc (a i:ℝ) (b i:ℝ), riemannZeta ((1/2 + (t:ℂ)*Complex.I)) = 0 ∧ riemannZeta ((1/2 + ((-t:ℝ):ℂ)*Complex.I)) = 0 := by
    obtain ⟨_,l,_,_,v⟩ := d i hi
    apply bracket (by exact_mod_cast l)
    simpa only [Complex.ofReal_ratCast] using v
  choose! t ht ht' using e
  refine ⟨t,?_,?_⟩
  · intro i hi j hj ij
    have m := mem_range.mp hi
    have n := mem_range.mp hj
    have g : (b i:ℝ) < (a j:ℝ) := by exact_mod_cast sep i j ij n
    exact lt_of_le_of_lt (ht i m).2 (g.trans_le (ht j n).1)
  · intro i hi
    obtain ⟨l,_,u,q,_⟩ := d i hi
    refine ⟨le_trans (by exact_mod_cast l) (ht i hi).1,
      le_trans (ht i hi).2 (by exact_mod_cast u),q.trans ?_,ht' i hi⟩
    exact mul_le_mul_of_nonneg_right (ht i hi).1
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i]))

-- Reflect the positive samples, keeping the two images disjoint.
lemma pack (N : ℕ) (hn : N ≤ 12363153437138) (t : ℕ → ℝ)
    (m : StrictMonoOn t (↑(range N) : Set ℕ))
    (q : ∀ i < N, 1 ≤ t i ∧ t i ≤ 3000175332800 ∧
      5*((i:ℝ)+1) ≤ t i * log ((i:ℝ)+2) ∧
      riemannZeta ((1/2 + (t i:ℂ)*Complex.I)) = 0 ∧ riemannZeta ((1/2 + ((-t i:ℝ):ℂ)*Complex.I)) = 0) :
    ∃ W : Finset ℂ, W.card = 2*N ∧
      (∀ z ∈ W, (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800) ∧ z.re = 1/2 ∧ 1 ≤ |z.im|) ∧
      ∑ z ∈ W, 1/|z.im| ≤ 200 := by
  classical
  let f (i : ℕ) := (1/2 + (t i:ℂ)*Complex.I)
  let g (i : ℕ) := (1/2 + ((-t i:ℝ):ℂ)*Complex.I)
  let A := (range N).image f
  let B := (range N).image g
  have fi : Set.InjOn f (↑(range N) : Set ℕ) := by
    intro i hi j hj h
    apply m.injOn hi hj
    simpa [f] using congrArg Complex.im h
  have gi : Set.InjOn g (↑(range N) : Set ℕ) := by
    intro i hi j hj h
    apply m.injOn hi hj
    simpa [g] using congrArg Complex.im h
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,e⟩ := mem_image.mp hz'
    have v := congrArg Complex.im e
    simp [f,g] at v
    linarith [(q i (mem_range.mp hi)).1,(q j (mem_range.mp hj)).1]
  refine ⟨A ∪ B,?_,?_,?_⟩
  · rw [card_union_of_disjoint d,card_image_of_injOn fi,card_image_of_injOn gi,card_range,two_mul]
  · intro z hz
    rcases mem_union.mp hz with v|v
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp v
      obtain ⟨l,u,_,e,_⟩ := q i (mem_range.mp hi)
      simp only [f,e,pt_im,pt_re,abs_of_pos (show 0 < t i by linarith),l,u]
      norm_num
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp v
      obtain ⟨l,u,_,_,e⟩ := q i (mem_range.mp hi)
      simp only [g,e,pt_im,pt_re,abs_neg,abs_of_pos (show 0 < t i by linarith),l,u]
      norm_num
  · rw [sum_union d,sum_image fi,sum_image gi]
    simp only [f,g,pt_im,abs_neg]
    have e : (∑ i ∈ range N, 1/|t i|) ≤ 100 := by
      apply cost N hn (fun i => |t i|)
      intro i hi
      have y : 0 < t i := by linarith [(q i hi).1]
      rw [abs_of_pos y]
      exact ⟨y,(q i hi).2.2.1⟩
    linarith

-- An additional zero would violate the count. An extra unit of
-- multiplicity at any represented zero would also violate it.
lemma exhaust (upper : H1) (W : Finset ℂ) (c : W.card = 24726306874276)
    (u : ∀ z ∈ W, (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800)) :
    (∀ z, (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800) → z ∈ W) ∧ ∀ z ∈ W, analyticOrderNatAt riemannZeta z = 1 := by
  classical
  have h (S : Finset ℂ) (v : ∀ z ∈ S, (riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800)) :
      S.card ≤ ∑ z ∈ S, analyticOrderNatAt riemannZeta z := by
    simpa using sum_le_sum (s:=S) (f:=fun _ => (1:ℕ))
      (g:=fun z => analyticOrderNatAt riemannZeta z)
      (fun z hz => order_one (v z hz).1 (v z hz).2.2.1)
  constructor
  · intro z hz
    by_contra m
    have t : ∀ y ∈ insert z W, (riemannZeta y = 0 ∧ 0 < y.re ∧ y.re < 1 ∧ |y.im| ≤ 3000175332800) := by
      rw [forall_mem_insert]
      exact ⟨hz,u⟩
    have e := (h _ t).trans (upper _ t)
    rw [card_insert_of_notMem m,c] at e
    omega
  · intro z hz
    have e := order_one (u z hz).1 (u z hz).2.2.1
    by_contra k
    have t : (∑ _y ∈ W, (1:ℕ)) < ∑ y ∈ W, analyticOrderNatAt riemannZeta y :=
      sum_lt_sum (fun y hy => order_one (u y hy).1 (u y hy).2.2.1) ⟨z,hz,by omega⟩
    simpa [c] using t.trans_le (upper W u)

lemma criterion (upper : H1) (samples : H2) :
    ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000000000000) →
    (∀ z ∈ S, z.re = 1/2 ∧ 1 ≤ |z.im|) ∧
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|) ≤ 200 := by
  obtain ⟨t,m,q⟩ := unpack samples
  obtain ⟨W,c,v,e⟩ := pack _ le_rfl t m q
  obtain ⟨u,r⟩ := exhaust upper W (by rw [c]) (fun z hz => (v z hz).1)
  intro S hs
  have s : S ⊆ W := by
    intro z hz
    obtain ⟨l,a,b,d⟩ := hs z hz
    exact u z ⟨l,a,b,by linarith⟩
  refine ⟨fun z hz => (v z (s hz)).2,le_trans ?_ e⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (by intros; positivity))
  apply sum_le_sum
  intro z hz
  rw [r z (s hz),Nat.cast_one]

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  exact criterion

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
