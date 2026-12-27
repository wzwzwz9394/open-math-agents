import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1_H2_R1

/-! Isolation of odd-square divisor ratios by limits of Euler factors. -/

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Topology

namespace OddIsolation

private lemma oddNz {d : ℕ} (h : Odd d) : d ≠ 0 := by
  rw [Nat.odd_iff] at h
  omega

private noncomputable def R (d : ℕ) : ℝ := (σ 1 (d^2) : ℝ) / (d:ℝ)^2

private def Good (u : Ultrafilter ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ a b : ℕ, Odd a ∧ 0 < b ∧ Tendsto f u (𝓝 ((a:ℝ)/b)) ∧
    (Odd b → ∀ᶠ i in (u : Filter ℕ), (a:ℝ)/b ≤ f i)

private lemma dich (u : Ultrafilter ℕ) (f : ℕ → ℕ) :
    Tendsto f u atTop ∨ ∃ a, ∀ᶠ i in (u : Filter ℕ), f i = a := by
  by_cases h : Tendsto f u atTop
  · exact Or.inl h
  right
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨b, hb⟩ := h
  have e : ∃ᶠ i in (u : Filter ℕ), ∃ j : Fin b, f i = j := by
    apply hb.frequently.mono
    intro i hi
    exact ⟨⟨_, hi⟩, rfl⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp e
  exact ⟨j, Ultrafilter.frequently_iff_eventually.mp hj⟩

private lemma formula (p a : ℕ) (hp : p.Prime) :
    R (p^a) = 1 + (1 - ((p:ℝ)^(a*2))⁻¹) / ((p:ℝ)-1) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  unfold R
  rw [← pow_mul, sigma_one_apply_prime_pow hp]
  push_cast
  rw [← pow_mul]
  have e := geom_sum_mul (p:ℝ) (a*2+1)
  rw [pow_succ] at e
  field_simp
  linarith

private lemma factor (u : Ultrafilter ℕ) (p a : ℕ → ℕ)
    (hp : ∀ i, (p i).Prime) (ho : ∀ i, Odd (p i)) :
    Good u (fun i => R (p i ^ a i)) := by
  rcases dich u p with h | ⟨q,hq⟩
  · have t : Tendsto (fun i => (p i : ℝ) - 1) u atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h)
    have bounds (i : ℕ) : 1 ≤ R (p i ^ a i) ∧
        R (p i ^ a i) ≤ 1 + ((p i:ℝ)-1)⁻¹ := by
      rw [formula _ _ (hp i)]
      have l : (1:ℝ) < p i := by exact_mod_cast (hp i).one_lt
      have m := pow_le_pow_right₀ l.le (Nat.zero_le (a i*2))
      rw [pow_zero] at m
      constructor
      · exact le_add_of_nonneg_right (div_nonneg
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ m)) (by linarith))
      · rw [← one_div ((p i:ℝ)-1)]
        exact add_le_add_right (div_le_div_of_nonneg_right
          (sub_le_self _ (by positivity)) (by linarith)) _
    refine ⟨1,1,odd_one,one_pos,?_,fun _ => ?_⟩
    · simp only [Nat.cast_one, div_one]
      have z := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp t)
      rw [add_zero] at z
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
        (Eventually.of_forall fun i => (bounds i).1) (Eventually.of_forall fun i => (bounds i).2)
    · simpa using (Eventually.of_forall (f := (u : Filter ℕ)) fun i => (bounds i).1)
  obtain ⟨j,hj⟩ := hq.exists
  have prime : q.Prime := hj ▸ hp j
  have odd : Odd q := hj ▸ ho j
  rcases dich u a with ha | ⟨n,hn⟩
  · have l : (1:ℝ) < q := by exact_mod_cast prime.one_lt
    have t := (tendsto_pow_atTop_atTop_of_one_lt l).comp
      (tendsto_atTop_mono (g := fun i => a i * 2) (fun i => by omega) ha)
    have z := (tendsto_const_nhds (x := (1:ℝ))).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_inv_atTop_zero.comp t)).div_const ((q:ℝ)-1))
    have q1 := prime.one_lt
    refine ⟨q,q-1,odd,by omega,?_,?_⟩
    · rw [Nat.cast_sub q1.le, Nat.cast_one,
        show (q:ℝ) / (q-1) = 1 + (1-0)/(q-1) by
          field_simp [show (q:ℝ)-1 ≠ 0 by linarith]; ring]
      apply z.congr'
      filter_upwards [hq] with i hi
      rw [hi, formula _ _ prime]
      rfl
    · simp only [Nat.odd_iff] at odd ⊢
      intro he
      omega
  · have s : Odd (σ 1 ((q^n)^2)) := by
      rw [← pow_mul, sigma_one_apply_prime_pow prime]
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (n+1)*2+1 = n*2+1+1+1 by omega, sum_range_succ, sum_range_succ]
        exact (ih.add_odd odd.pow).add_odd odd.pow
    refine ⟨_, (q^n)^2, s, pow_pos (pow_pos prime.pos _) _, ?_, fun _ => ?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [hq,hn] with i hi hni
      simp [hi,hni,R]
    · filter_upwards [hq,hn] with i hi hni
      simp [hi,hni,R]

private lemma split (d r : ℕ) (hd : Odd d) (hr : d.primeFactors.card ≤ r+1) :
    ∃ p a b : ℕ, p.Prime ∧ Odd p ∧ Odd b ∧ b.primeFactors.card ≤ r ∧
      R d = R (p^a) * R b := by
  by_cases h : d = 1
  · subst d
    exact ⟨3,0,1,by decide,by decide,odd_one,by simp,by simp [R]⟩
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have nz := oddNz hd
  let a := d.factorization p
  let b := d / p^a
  have e : p^a*b = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have db : b ∣ d := e ▸ dvd_mul_left b _
  have hc : p.Coprime b := Nat.coprime_ordCompl hp nz
  refine ⟨p,a,b,hp,hd.of_dvd_nat hpd,hd.of_dvd_nat db,?_,?_⟩
  · have sub := Nat.primeFactors_mono db nz
    have strict : b.primeFactors ⊂ d.primeFactors := by
      refine ⟨sub, fun rev => hp.coprime_iff_not_dvd.mp hc
        (Nat.dvd_of_mem_primeFactors (rev (Nat.mem_primeFactors.mpr ⟨hp,hpd,nz⟩)))⟩
    have := card_lt_card strict
    omega
  · unfold R
    rw [← e, mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((hc.pow_left a).pow_left 2).pow_right 2)]
    push_cast
    rw [mul_pow, div_mul_div_comm]

private lemma limit (u : Ultrafilter ℕ) (r : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, Odd (d i)) (hr : ∀ i, (d i).primeFactors.card ≤ r) :
    Good u (fun i => R (d i)) := by
  induction r generalizing d with
  | zero =>
    have e (i : ℕ) : d i = 1 :=
      (Nat.primeFactors_eq_empty.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero
        (hr i)))).resolve_left (oddNz (hd i))
    refine ⟨1,1,odd_one,one_pos,?_,?_⟩
    · simp [e,R]
    · simp [e,R]
  | succ r ih =>
    choose p a b h using fun i => split (d i) r (hd i) (hr i)
    obtain ⟨x,y,hx,hy,t,s⟩ := factor u p a (fun i => (h i).1) (fun i => (h i).2.1)
    obtain ⟨v,w,hv,hw,t',s'⟩ := ih b (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
    refine ⟨x*v,y*w,hx.mul hv,Nat.mul_pos hy hw,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]
      exact (t.mul t').congr' (Eventually.of_forall fun i => (h i).2.2.2.2.symm)
    · intro he
      obtain ⟨ey,ew⟩ := Nat.odd_mul.mp he
      filter_upwards [s ey,s' ew] with i hi hj
      rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm,(h i).2.2.2.2]
      exact mul_le_mul hi hj (by positivity) ((by positivity : (0:ℝ) ≤ x / (y:ℝ)).trans hi)

end OddIsolation

open OddIsolation

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1_H2_R1.H2 := by
  intro k r _ _
  by_contra h
  push Not at h
  choose d hd hr lt bad using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨x,y,hx,hy,t,s⟩ := limit u r d hd hr
  have upper (i : ℕ) : R (d i) < k := by
    have nz := (oddNz (hd i))
    apply (div_lt_iff₀ (by positivity : 0 < (d i:ℝ)^2)).mpr
    exact_mod_cast lt i
  have le : (x:ℝ)/y ≤ k := le_of_tendsto t (Eventually.of_forall fun i => (upper i).le)
  rcases le.eq_or_lt with eq | l
  · have e : x = k*y := by
      exact_mod_cast (div_eq_iff (by positivity : (y:ℝ) ≠ 0)).mp eq
    rw [e,Nat.odd_mul] at hx
    obtain ⟨i,hi⟩ := (s hx.2).exists
    rw [eq] at hi
    exact (upper i).not_ge hi
  · let m := ((x:ℝ)/y+k)/2
    have ml : (x:ℝ)/y < m := by unfold m; linarith
    have mk : 0 < (k:ℝ)-m := by unfold m; linarith
    have top : Tendsto (fun i : ℕ => (i:ℝ)) u atTop :=
      tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
    obtain ⟨i,hi,large⟩ := ((t.eventually (gt_mem_nhds ml)).and
      (top.eventually (eventually_ge_atTop ((k:ℝ)/(k-m))))).exists
    have nz := (oddNz (hd i))
    have b := bad i
    have br : (i:ℝ) * (k * (d i:ℝ)^2 - (σ 1 (d i ^ 2):ℝ)) < (σ 1 (d i ^ 2):ℝ) := by
      have bc := (Nat.cast_lt (α := ℝ)).mpr b
      rw [Nat.cast_mul, Nat.cast_sub (lt i).le] at bc
      push_cast at bc
      exact bc
    have small := (div_lt_iff₀ (by positivity : 0 < (d i:ℝ)^2)).mp hi
    have big := (div_le_iff₀ mk).mp large
    have up := (div_lt_iff₀ (by positivity : 0 < (d i:ℝ)^2)).mp (upper i)
    linarith [mul_le_mul_of_nonneg_right big (sq_nonneg (d i:ℝ)),
      mul_le_mul_of_nonneg_left small.le (Nat.cast_nonneg (α := ℝ) i)]
