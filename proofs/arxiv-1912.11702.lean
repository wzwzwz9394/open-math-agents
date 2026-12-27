import OMAStatements.S_arxiv_1912_11702
import Mathlib

-- Problem: arxiv-1912.11702
-- Upstream: https://arxiv.org/abs/1912.11702
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux
open OMA.S_arxiv_1912_11702 Finset

lemma sum_close {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, |a i - b i| ≤ c * b i) : |∑ i ∈ s, a i - ∑ i ∈ s, b i| ≤ c * ∑ i ∈ s, b i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

lemma ratio_close (V1 V2 A1 A2 δ : ℝ) (h1 : 0 < A1) (h2 : 0 < A2) (hδ : δ ≤ 1/4)
    (h3 : |V1 / A1 - 1| < δ) (h4 : |V2 / A2 - 1| < δ) :
    |V1 / V2 - A1 / A2| ≤ 4 * δ * (A1 / A2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = V1 / A1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = V2 / A2 := ⟨_, rfl⟩
  have e1 : V1 = A1 * u := by rw [hu]; field_simp
  have e2 : V2 = A2 * v := by rw [hv]; field_simp
  rw [← hu] at h3
  rw [← hv] at h4
  rw [abs_lt] at h3 h4
  have hvp : 0 < v := by linarith
  have e3 : V1 / V2 - A1 / A2 = ((u - v) / v) * (A1 / A2) := by
    rw [e1, e2]; field_simp
  have hp : 0 < A1 / A2 := div_pos h1 h2
  rw [e3, abs_mul, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [abs_div, abs_of_pos hvp, div_le_iff₀ hvp, abs_le]
  constructor <;> nlinarith

noncomputable def f (m : ℤ) : ℝ := (2 : ℝ) ^ (m + 2).toNat / ((m + 2 : ℤ) : ℝ)

lemma f_pos (m : ℤ) (h : -1 ≤ m) : 0 < f m := by
  unfold f
  have : (0 : ℝ) < ((m + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2)
  positivity

lemma asymp_pos {n : ℕ} (d : Fin n → ℤ) (h : ∀ i, -1 ≤ d i) : 0 < asympVol d := by
  have h1 : 0 < ∏ i, f (d i) := Finset.prod_pos (fun i _ => f_pos _ (h i))
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) h1

lemma asymp_update {n : ℕ} (d : Fin n → ℤ) (i : Fin n) (a : ℤ) :
    asympVol (Function.update d i a) * f (d i) = asympVol d * f a := by
  have e : ∀ d : Fin n → ℤ, asympVol d = (4 / Real.pi) * ∏ i, f (d i) := fun _ => rfl
  rw [e, e, ← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun i => f (d i)) (mem_univ i)]
  have : ∏ x ∈ univ.erase i, f (Function.update d i a x) = ∏ x ∈ univ.erase i, f (d x) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring

lemma sum_update' {n : ℕ} (d : Fin n → ℤ) (i : Fin n) (a : ℤ) :
    ∑ x, Function.update d i a x = ∑ x, d x - d i + a := by
  rw [← Finset.add_sum_erase univ _ (mem_univ i), ← Finset.add_sum_erase univ d (mem_univ i)]
  have : ∑ x ∈ univ.erase i, (Function.update d i a x) = ∑ x ∈ univ.erase i, (d x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring

lemma f_two (m : ℤ) (h : 1 ≤ m) : f (m - 2) = f m * (((m : ℝ) + 2) / (4 * m)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
  unfold f
  have e1 : ((k : ℤ) + 1 - 2 + 2).toNat = k + 1 := by omega
  have e2 : ((k : ℤ) + 1 + 2).toNat = k + 3 := by omega
  rw [e1, e2]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 - 2 + 2 = k + 1 := by ring
  rw [h3]
  field_simp
  ring

lemma f_four (m : ℤ) (h : 3 ≤ m) : f (m - 4) = f m * (((m : ℝ) + 2) / (16 * (m - 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨(m - 3).toNat, by omega⟩
  unfold f
  have e1 : ((k : ℤ) + 3 - 4 + 2).toNat = k + 1 := by omega
  have e2 : ((k : ℤ) + 3 + 2).toNat = k + 5 := by omega
  rw [e1, e2]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 3 + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 - 4 + 2 = k + 1 := by ring
  have h4 : (k : ℝ) + 3 - 2 = k + 1 := by ring
  rw [h3, h4]
  field_simp
  ring

lemma ratio_two {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, -1 ≤ d i) (i j : Fin n) (hij : i ≠ j)
    (hi : 1 ≤ d i) (hj : 1 ≤ d j) :
    asympVol (dropTwo d i j) / asympVol d
      = (((d i : ℝ) + 2) / (4 * d i)) * (((d j : ℝ) + 2) / (4 * d j)) := by
  have h1 := asymp_update d i (d i - 2)
  have h2 := asymp_update (Function.update d i (d i - 2)) j (d j - 2)
  rw [Function.update_of_ne hij.symm, f_two _ hj] at h2
  rw [f_two _ hi] at h1
  have p1 := (f_pos _ (hd i)).ne'
  have p2 := (f_pos _ (hd j)).ne'
  have h1' : asympVol (Function.update d i (d i - 2))
      = asympVol d * (((d i : ℝ) + 2) / (4 * d i)) :=
    mul_right_cancel₀ p1 (h1.trans (by ring))
  have h2' : asympVol (Function.update (Function.update d i (d i - 2)) j (d j - 2))
      = asympVol (Function.update d i (d i - 2)) * (((d j : ℝ) + 2) / (4 * d j)) :=
    mul_right_cancel₀ p2 (h2.trans (by ring))
  unfold dropTwo
  rw [h2', h1', div_eq_iff (asymp_pos d hd).ne']
  ring

lemma ratio_four {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, -1 ≤ d i) (i : Fin n) (hi : 3 ≤ d i) :
    asympVol (dropFour d i) / asympVol d = ((d i : ℝ) + 2) / (16 * (d i - 2)) := by
  have h1 := asymp_update d i (d i - 4)
  rw [f_four _ hi] at h1
  have p1 := (f_pos _ (hd i)).ne'
  have h1' : asympVol (Function.update d i (d i - 4))
      = asympVol d * (((d i : ℝ) + 2) / (16 * (d i - 2))) :=
    mul_right_cancel₀ p1 (h1.trans (by ring))
  unfold dropFour
  rw [h1', div_eq_iff (asymp_pos d hd).ne']
  ring

lemma strat_two {g n : ℕ} (hg : 1 ≤ g) (d : Fin n → ℤ) (hd : IsStratum g d) (i j : Fin n)
    (hij : i ≠ j) (hi : 1 ≤ d i) (hj : 1 ≤ d j) : IsStratum (g - 1) (dropTwo d i j) := by
  constructor
  · intro k
    have := hd.1 k
    unfold dropTwo
    simp only [Function.update_apply]
    split_ifs <;> omega
  · unfold dropTwo
    rw [sum_update', sum_update', Function.update_of_ne hij.symm, hd.2]
    omega

lemma strat_four {g n : ℕ} (hg : 1 ≤ g) (d : Fin n → ℤ) (hd : IsStratum g d) (i : Fin n)
    (hi : 3 ≤ d i) : IsStratum (g - 1) (dropFour d i) := by
  constructor
  · intro k
    have := hd.1 k
    unfold dropFour
    simp only [Function.update_apply]
    split_ifs <;> omega
  · unfold dropFour
    rw [sum_update', hd.2]
    omega

lemma scale_close (c a b δ B : ℝ) (hc : 0 ≤ c) (h : |a - b| ≤ δ * b) (hB : c * b = B) :
    |c * a - B| ≤ δ * B := by
  rw [← hB, ← mul_sub, abs_mul, abs_of_nonneg hc]
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- combinatorial main term -/
noncomputable def M {n : ℕ} (d : Fin n → ℤ) : ℝ :=
  2 * (∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), ((d p.1 : ℝ) + 2) * ((d p.2 : ℝ) + 2)) +
  ∑ i ∈ univ.filter (fun i : Fin n => 3 ≤ d i), ((d i : ℝ) + 2) * ((d i : ℝ) - 1)

lemma M_bounds {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, -1 ≤ d i) (S : ℝ)
    (hS : ∑ i, ((d i : ℝ) + 2) = S) : S ^ 2 - 4 * n * S ≤ M d ∧ M d ≤ S ^ 2 := by
  let h : Fin n → Fin n → ℝ := fun i j =>
    if i < j ∧ 1 ≤ d i ∧ 1 ≤ d j then ((d i : ℝ) + 2) * ((d j : ℝ) + 2) else 0
  let q : Fin n → ℝ := fun i => if 3 ≤ d i then ((d i : ℝ) + 2) * ((d i : ℝ) - 1) else 0
  have eM : M d = ∑ i, ∑ j, (h i j + h j i + if i = j then q i else 0) := by
    have e1 : ∑ i, ∑ j, (h i j + h j i + if i = j then q i else 0)
        = ∑ i, ∑ j, h i j + ∑ i, ∑ j, h j i + ∑ i, q i := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e2 : ∑ i, ∑ j, h j i = ∑ i, ∑ j, h i j := Finset.sum_comm
    rw [e1, e2]
    unfold M
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product, two_mul]
  have eS : S ^ 2 = ∑ i, ∑ j, ((d i : ℝ) + 2) * ((d j : ℝ) + 2) := by
    rw [← hS, sq, Finset.sum_mul_sum]
  have eN : 4 * n * S = ∑ i, ∑ j, 2 * (((d i : ℝ) + 2) + ((d j : ℝ) + 2)) := by
    have a : ∀ i : Fin n, ∑ j : Fin n, 2 * (((d i : ℝ) + 2) + ((d j : ℝ) + 2))
        = 2 * (n * ((d i : ℝ) + 2) + S) := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hS, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ => a i), ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have key : ∀ i j, ((d i : ℝ) + 2) * ((d j : ℝ) + 2) - 2 * (((d i : ℝ) + 2) + ((d j : ℝ) + 2))
      ≤ h i j + h j i + (if i = j then q i else 0) ∧
      h i j + h j i + (if i = j then q i else 0) ≤ ((d i : ℝ) + 2) * ((d j : ℝ) + 2) := by
    have off : ∀ a b : ℤ, -1 ≤ a → -1 ≤ b →
        ((a : ℝ) + 2) * ((b : ℝ) + 2) - 2 * (((a : ℝ) + 2) + ((b : ℝ) + 2))
          ≤ (if 1 ≤ a ∧ 1 ≤ b then ((a : ℝ) + 2) * ((b : ℝ) + 2) else 0) ∧
        (if 1 ≤ a ∧ 1 ≤ b then ((a : ℝ) + 2) * ((b : ℝ) + 2) else 0)
          ≤ ((a : ℝ) + 2) * ((b : ℝ) + 2) := by
      intro a b ha hb
      have ha' : (-1 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (-1 : ℝ) ≤ b := by exact_mod_cast hb
      split_ifs with hc
      · constructor <;> nlinarith
      · refine ⟨?_, by nlinarith⟩
        by_cases h1 : 1 ≤ a
        · have : (b : ℝ) ≤ 0 := by exact_mod_cast (by omega : b ≤ 0)
          nlinarith
        · have : (a : ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
          nlinarith
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · have := off (d i) (d j) (hd i) (hd j)
      simpa only [h, hij, hij.not_gt, hij.ne, true_and, false_and, if_false, add_zero] using this
    · subst hij
      have h1 : (-1 : ℝ) ≤ d i := by exact_mod_cast hd i
      simp only [h, q, lt_irrefl, false_and, if_false, if_true, zero_add]
      split_ifs with h3
      · constructor <;> nlinarith
      · have : (d i : ℝ) ≤ 2 := by exact_mod_cast (by omega : d i ≤ 2)
        constructor <;> nlinarith
    · have := off (d j) (d i) (hd j) (hd i)
      have e : ((d i : ℝ) + 2) * ((d j : ℝ) + 2) = ((d j : ℝ) + 2) * ((d i : ℝ) + 2) := by ring
      have e2 : ((d i : ℝ) + 2) + ((d j : ℝ) + 2) = ((d j : ℝ) + 2) + ((d i : ℝ) + 2) := by ring
      rw [e, e2]
      simpa only [h, hij, hij.not_gt, hij.ne', true_and, false_and, if_false, add_zero,
        zero_add] using this
  constructor
  · rw [eM, eS, eN, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun j _ => (key i j).1)
  · rw [eM, eS]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (key i j).2))

lemma config_close (Vol : ∀ {n : ℕ}, ℕ → (Fin n → ℤ) → ℝ) (g n : ℕ) (hg : 1 ≤ g)
    (d : Fin n → ℤ) (hd : IsStratum g d) (δ F : ℝ) (hδ : δ ≤ 1 / 4)
    (hF : F = (Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ))
    (h0 : |Vol g d / asympVol d - 1| < δ)
    (h1 : ∀ d' : Fin n → ℤ, IsStratum (g - 1) d' → |Vol (g - 1) d' / asympVol d' - 1| < δ) :
    |configSum Vol g d - F / 16 * M d| ≤ 4 * δ * (F / 16 * M d) := by
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hA := asymp_pos d hd.1
  have t1 : ∀ p ∈ (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2),
      |cI Vol g d p.1 p.2 - F / 8 * (((d p.1 : ℝ) + 2) * ((d p.2 : ℝ) + 2))|
        ≤ 4 * δ * (F / 8 * (((d p.1 : ℝ) + 2) * ((d p.2 : ℝ) + 2))) := by
    intro p hp
    obtain ⟨-, hlt, hi, hj⟩ := Finset.mem_filter.1 hp
    have hs := strat_two hg d hd p.1 p.2 hlt.ne hi hj
    have hr := ratio_close _ _ _ _ δ (asymp_pos _ hs.1) hA hδ (h1 _ hs) h0
    have hi' : (1 : ℝ) ≤ d p.1 := by exact_mod_cast hi
    have hj' : (1 : ℝ) ≤ d p.2 := by exact_mod_cast hj
    have z1 : (0 : ℝ) < d p.1 := by linarith
    have z2 : (0 : ℝ) < d p.2 := by linarith
    unfold cI
    rw [← hF]
    refine scale_close _ _ _ _ _ (by positivity) hr ?_
    rw [ratio_two d hd.1 _ _ hlt.ne hi hj]
    field_simp
    ring
  have t2 : ∀ i ∈ univ.filter (fun i : Fin n => 3 ≤ d i),
      |∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), cII Vol g d i a₁ ((d i - 2).toNat - a₁)
        - F / 8 * (((d i : ℝ) + 2) * ((d i : ℝ) - 1))|
      ≤ 4 * δ * (F / 8 * (((d i : ℝ) + 2) * ((d i : ℝ) - 1))) := by
    intro i hi
    have hi := (Finset.mem_filter.1 hi).2
    have hs := strat_four hg d hd i hi
    have hr := ratio_close _ _ _ _ δ (asymp_pos _ hs.1) hA hδ (h1 _ hs) h0
    have hi' : (3 : ℝ) ≤ d i := by exact_mod_cast hi
    have hc : (((d i - 2).toNat : ℕ) : ℝ) = d i - 2 := by
      have : (((d i - 2).toNat : ℕ) : ℤ) = d i - 2 := by omega
      exact_mod_cast this
    have e : F / 8 * (((d i : ℝ) + 2) * ((d i : ℝ) - 1))
        = ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), F / 8 * ((d i : ℝ) + 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, hc]
      push_cast
      ring
    rw [e]
    apply sum_close
    intro a ha
    have ha := Finset.mem_range.1 ha
    unfold cII
    rw [← hF, Nat.add_sub_cancel' (by omega), hc]
    have hpos : (0 : ℝ) < d i - 2 := by linarith
    refine scale_close _ _ _ _ _ (by positivity) hr ?_
    rw [ratio_four d hd.1 _ hi]
    have := hpos.ne'
    field_simp
    ring
  have s1 := sum_close _ _ _ _ t1
  have s2 := sum_close _ _ _ _ t2
  rw [← Finset.mul_sum] at s1 s2
  unfold configSum M
  rw [abs_le] at *
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2]

lemma main_term (g n : ℕ) (d : Fin n → ℤ) (hd : IsStratum g d) (δ F T : ℝ)
    (hT : T = 2 * g + n - 2) (hg : 5 ≤ g) (hs : δ ≤ 1 / 16)
    (hF : F = (Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ))
    (hn : (n : ℝ) ≤ δ * T) (hT2 : 6 ≤ δ * T) :
    |4 * (F / 16 * M d) - 1| ≤ 2 * δ := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * g + n = k + 5 := ⟨2 * g + n - 5, by omega⟩
  have hTk : T = k + 3 := by
    have : (2 * g + n : ℝ) = k + 5 := by exact_mod_cast hk
    rw [hT]; linarith
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
  have hF2 : F = 1 / ((T - 1) * (T - 2)) := by
    rw [hF, hk, show k + 5 - 5 = k by omega, show k + 5 - 3 = k + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, hTk]
    have := Nat.factorial_pos k
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h1 : (k : ℝ) + 3 - 1 = k + 1 + 1 := by ring
    have h2 : (k : ℝ) + 3 - 2 = k + 1 := by ring
    rw [h1, h2]
    push_cast
    field_simp
  have hS : ∑ i, ((d i : ℝ) + 2) = 2 * T := by
    have := hd.2
    have h2 : ∑ i, (d i : ℝ) = 4 * g - 4 := by exact_mod_cast this
    rw [Finset.sum_add_distrib, h2, hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  obtain ⟨b1, b2⟩ := M_bounds d hd.1 _ hS
  have hT8 : 8 ≤ T := by linarith
  have hD : 0 < (T - 1) * (T - 2) := mul_pos (by linarith) (by linarith)
  have e : 4 * (F / 16 * M d) - 1 = (M d / 4 - (T - 1) * (T - 2)) / ((T - 1) * (T - 2)) := by
    rw [hF2]
    have h1 : T - 1 ≠ 0 := by linarith
    have h2 : T - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hδ : 0 < δ := by
    by_contra hc
    nlinarith
  have q1 : (n : ℝ) * T ≤ δ * T * T := mul_le_mul_of_nonneg_right hn (by linarith)
  have q2 : 6 * T ≤ δ * T * T := mul_le_mul_of_nonneg_right hT2 (by linarith)
  have q4 : δ * T ≤ 1 / 16 * T := mul_le_mul_of_nonneg_right hs (by linarith)
  rw [e, abs_le, le_div_iff₀ hD, div_le_iff₀ hD]
  constructor
  · nlinarith
  · nlinarith

end OMA.Aux

open OMA.S_arxiv_1912_11702 OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_11702.main := by
  intro Vol cArea hV hC ε hε
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ 12 * δ ≤ ε :=
    ⟨min (1 / 16) (ε / 12), by positivity, min_le_left _ _, by
      have := min_le_right (1 / 16) (ε / 12)
      linarith⟩
  obtain ⟨G1, hG1⟩ := hV δ hδ0
  obtain ⟨G2, hG2⟩ := hC δ hδ0
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 (Real.isLittleO_log_id_atTop.bound hδ0)
  obtain ⟨G3, hG3⟩ := exists_nat_ge (max (Y + 1) (6 / δ))
  refine ⟨G1 + G2 + G3 + 5, ?_⟩
  intro g hg n d hd hn
  have hgr : ((G3 : ℝ) + 5) ≤ g := by exact_mod_cast (by omega : G3 + 5 ≤ g)
  have h3a := (le_max_left _ _).trans hG3
  have h3b := (le_max_right _ _).trans hG3
  have hG30 : (0 : ℝ) ≤ G3 := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hl := hY ((g : ℝ) - 1) (by linarith)
  simp only [id, Real.norm_eq_abs] at hl
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (g : ℝ) - 1)] at hl
  have hl2 := (le_abs_self _).trans hl
  have hT1 : (g : ℝ) ≤ 2 * g + n - 2 := by linarith
  have p1 := main_term g n d hd δ _ _ rfl (by omega) hδ1 rfl
    (by nlinarith [mul_le_mul_of_nonneg_left hT1 hδ0.le])
    (by
      have : 6 / δ ≤ 2 * g + n - 2 := by linarith
      rw [div_le_iff₀ hδ0] at this
      linarith)
  have p2 := config_close Vol g n (by omega) d hd δ _ (by linarith) rfl
    (hG1 g (by omega) d hd) (fun d' h' => hG1 (g - 1) (by omega) d' h')
  have p3 := hG2 g (by omega) d hd hn
  generalize (Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ) / 16 * M d
    = P at p1 p2
  generalize configSum Vol g d = Q at p2 p3
  generalize cArea g d = c at p3 ⊢
  rw [abs_le] at p1 p2
  have hQ1 : 4 * Q - 1 ≤ 8 * δ := by nlinarith
  have hQ2 : -(8 * δ) ≤ 4 * Q - 1 := by nlinarith
  have hQ : 0 < Q := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = c / Q := ⟨_, rfl⟩
  have hc : c = Q * r := by rw [hr]; field_simp
  rw [← hr, abs_lt] at p3
  rw [hc, abs_lt]
  constructor <;> nlinarith
