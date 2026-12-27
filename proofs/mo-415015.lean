import OMAStatements.S_mo_415015
open OMA.S_mo_415015 MeasureTheory
namespace MirrorProof
noncomputable section

abbrev Cell := Fin 4 × Fin 10

lemma code (x : Obs → Pt) (h : ∀ i, cap (x i)) :
    ∃ f : Obs → Cell, ∀ i j, f i = f j → hit (x i) (x j) = 1 := by
  have bins (i : Obs) :
      ∃ c : Cell, (c.1.val:ℝ) ≤ 16*((x i).1-1/8) ∧
        16*((x i).1-1/8) ≤ (c.1.val:ℝ)+1 ∧
        3*(c.2.val:ℝ) ≤ 40*((x i).2+3/8) ∧
        40*((x i).2+3/8) ≤ 3*((c.2.val:ℝ)+1) := by
    obtain ⟨ha,hb⟩ := h i
    unfold dot at hb
    have ux : (x i).1 ≤ 3/8 := by nlinarith [sq_nonneg ((x i).1-3/8), sq_nonneg (x i).2]
    have uy : (x i).2 ≤ 3/8 := by nlinarith [sq_nonneg ((x i).2-3/8), sq_nonneg (x i).1]
    have ly : -(3/8) ≤ (x i).2 := by nlinarith [sq_nonneg ((x i).2+3/8), sq_nonneg (x i).1]
    have band (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ n) :
        ∃ k : Fin n, (k.val:ℝ) ≤ z ∧ z ≤ (k.val:ℝ)+1 := by
      by_cases hzn : z < n
      · exact ⟨⟨⌊z⌋₊, (Nat.floor_lt hz).2 hzn⟩, Nat.floor_le hz, (Nat.lt_floor_add_one z).le⟩
      · refine ⟨⟨n-1, by omega⟩, ?_⟩
        simp only [Nat.cast_sub hn, Nat.cast_one]
        constructor <;> linarith
    obtain ⟨r,hr,hr'⟩ := band 4 (by decide) (16*((x i).1-1/8)) (by linarith) (by norm_num; linarith)
    obtain ⟨s,hs,hs'⟩ := band 10 (by decide) (40*((x i).2+3/8)/3) (by linarith) (by norm_num; linarith)
    exact ⟨(r,s),hr,hr',by dsimp; linarith,by dsimp; linarith⟩
  choose f hf using bins
  refine ⟨f, fun i j hij => ?_⟩
  have hi := hf i
  rw [hij] at hi
  obtain ⟨a,b,c,d⟩ := hi
  obtain ⟨a',b',c',d'⟩ := hf j
  have xx : ((x i).1-(x j).1)^2 ≤ (1/16:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/16-((x i).1-(x j).1) by linarith)
      (show 0 ≤ 1/16+((x i).1-(x j).1) by linarith)]
  have yy : ((x i).2-(x j).2)^2 ≤ (3/40:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3/40-((x i).2-(x j).2) by linarith)
      (show 0 ≤ 3/40+((x i).2-(x j).2) by linarith)]
  exact if_pos (by linarith)

lemma count (x : Obs → Pt) (h : ∀ i, cap (x i)) :
    160 ≤ ∑ i, ∑ j, hit (x i) (x j) := by
  obtain ⟨f,hf⟩ := code x h
  let u := fun (c : Cell) (i : Obs) => if f i = c then (1:ℝ) else 0
  let w := fun c => ∑ i, u c i
  have hw : ∑ c, w c = 80 := by
    unfold w
    rw [Finset.sum_comm]
    simp [u,Obs]
  calc
    (160:ℝ) = ∑ c, (4*w c - 4) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
      norm_num [Cell]
    _ ≤ ∑ c, w c * w c := Finset.sum_le_sum fun c _ => by nlinarith [sq_nonneg (w c - 2)]
    _ = ∑ i, ∑ j, ∑ c, u c i * u c j := by
      simp only [w, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : f i = f j
      · simp [u, hf i j hij,hij]
      · have hn : 0 ≤ hit (x i) (x j) := by unfold hit; split <;> norm_num
        simpa [u,ite_mul,hij] using hn

lemma stationary (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Obs → Pt) (P : ℕ → ℝ) (hx : ∀ ω i, cap (X ω i))
    (hi : ∀ i j, Integrable (fun ω => hit (X ω i) (X ω j)) μ)
    (hp : ∀ i j, ∫ ω, hit (X ω i) (X ω j) ∂μ = P (gap i j)) :
    1/79 ≤ ((∑ i : Obs, ∑ j : Obs, P (gap i j)) - 80)/6320 := by
  have hr (i : Obs) := integrable_finsetSum Finset.univ (f := fun j ω =>
    hit (X ω i) (X ω j)) (μ := μ) (fun j _ => hi i j)
  have b := integral_mono (integrable_const (μ := μ) (160:ℝ))
    (integrable_finsetSum Finset.univ (fun i _ => hr i)) (fun ω => count (X ω) (hx ω))
  rw [integral_finsetSum _ (fun i _ => hr i)] at b
  have e (i : Obs) : (∫ ω, ∑ j, hit (X ω i) (X ω j) ∂μ) = ∑ j, P (gap i j) := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    simp_rw [hp]
  simp only [e, integral_const, probReal_univ, one_smul] at b
  linarith
end
end MirrorProof

open MirrorProof

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_415015.main := by
  refine ⟨?_, MirrorProof.count, stationary⟩
  let h := Real.sqrt (9/128)
  have hh : 2*h^2 = 9/64 := by
    unfold h
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 9/128 by norm_num)]
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have h1 : 1/8 < h := by nlinarith
  refine ⟨h,h1,hh,?_⟩
  dsimp only
  have between (r : ℝ) (hr : -h < r) (hr' : r < h) : r*r + h*h < 9/64 := by
    nlinarith [mul_pos (sub_pos.mpr hr') (sub_pos.mpr hr)]
  have hz := between (1/8) (by linarith) h1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨by linarith, by norm_num [dot], by ext <;> norm_num [move], Or.inr ?_, ?_⟩
    · norm_num [dot]
      repeat' first | constructor | nlinarith
    · intro t ht ht'
      norm_num [free,move,dot]
      have := between (1/8+t) (by linarith) (by linarith)
      constructor <;> linarith
  · refine ⟨by linarith, by norm_num [dot], by ext <;> norm_num [move] <;> ring, Or.inr ?_, ?_⟩
    · norm_num [dot]
      repeat' first | constructor | nlinarith
    · intro t ht ht'
      norm_num [free,move,dot]
      have := between (h-t) (by linarith) (by linarith)
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], by ext <;> norm_num [move] <;> ring, Or.inl ?_, ?_⟩
    · norm_num [dot]; nlinarith
    · intro t ht ht'
      norm_num [free,move,dot]
      have := between (h-t) (by linarith) (by linarith)
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], by ext <;> norm_num [move], Or.inr ?_, ?_⟩
    · norm_num [dot]
      repeat' first | constructor | nlinarith
    · intro t ht ht'
      norm_num [free,move,dot]
      have := between (1/8+t) (by linarith) (by linarith)
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], by ext <;> norm_num [move] <;> ring, Or.inr ?_, ?_⟩
    · norm_num [dot]
      repeat' first | constructor | nlinarith
    · intro t ht ht'
      norm_num [free,move,dot]
      have := between (-h+t) (by linarith) (by linarith)
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], by ext <;> norm_num [move] <;> ring, Or.inl ?_, ?_⟩
    · norm_num [dot]; nlinarith
    · intro t ht ht'
      norm_num [free,move,dot]
      have := between (h-t) (by linarith) (by linarith)
      constructor <;> nlinarith
  · intro k
    let a := h-1/8
    have ha : 0 < a := by unfold a; linarith
    refine ⟨a+h,a/2,(h,0),(1/8+a/2,h),(1/8+a/2,-h),?_,?_,?_,?_,?_,?_⟩
    · exact ⟨0,h,by linarith,Or.inr (Or.inl ⟨by linarith,by unfold a; push_cast; ring,by simp [move]⟩)⟩
    · exact ⟨k,h,by linarith,Or.inr (Or.inr (Or.inr ⟨by linarith,by unfold a; ring,by simp [move]⟩))⟩
    · norm_num [hit]
    · exact ⟨0,a/2,by linarith,Or.inl ⟨by unfold a; linarith,by push_cast; ring,by simp [move]⟩⟩
    · exact ⟨k,a/2,by linarith,Or.inr (Or.inr (Or.inl ⟨by unfold a; linarith,by ring,by simp [move]⟩))⟩
    · apply if_neg
      dsimp only
      nlinarith

