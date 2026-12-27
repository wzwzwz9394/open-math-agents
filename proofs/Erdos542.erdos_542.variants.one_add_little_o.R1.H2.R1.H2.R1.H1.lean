import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1

-- Credit: @trnrhx
-- Credit: @Matrikzin
/-! Erdős 542 with 8 in A: every other member is a nonmultiple of 8 above n/8, n/4 or n/2 according to its 2-adic valuation. Weights indexed by m mod 8 and n/m bound the remaining sum by 0.86 for n at least 10^6. -/

open Finset

namespace OMA.S8

lemma inv_le_log_sub {c : ℕ} (hc : 2 ≤ c) :
    (1 : ℝ) / c ≤ Real.log c - Real.log ((c : ℝ) - 1) := by
  have hc1 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((c : ℝ) - 1) / c by positivity)
  rw [Real.log_div hpos.ne' hcpos.ne'] at h
  have e : ((c : ℝ) - 1) / c - 1 = -(1 / c) := by field_simp; ring
  linarith

lemma tail_le_log (m : ℕ) (_hm : 1 ≤ m) (n : ℕ) (hmn : m ≤ n) :
    ∑ c ∈ Ioc m n, (1 : ℝ) / c ≤ Real.log n - Real.log m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn]
    have h := inv_le_log_sub (c := n + 1) (by omega)
    push_cast at h ⊢
    have e : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e] at h
    linarith

lemma log_succ_sub_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
  rw [Real.log_div (by linarith) hkpos.ne'] at h
  have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

lemma log_div_bound (x y : ℕ) (c : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 < c)
    (hxy : (x : ℝ) ≤ c * ((y : ℝ) + 1)) :
    Real.log x - Real.log y ≤ Real.log c + 1 / y := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : Real.log x ≤ Real.log c + Real.log ((y : ℝ) + 1) := by
    rw [← Real.log_mul hc.ne' (by positivity)]
    exact Real.log_le_log hxpos hxy
  have h2 := log_succ_sub_le_inv hy
  linarith

lemma piece (N p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ N) :
    Real.log ((N / p : ℕ) : ℝ) - Real.log ((N / q : ℕ) : ℝ) ≤
      Real.log ((q : ℝ) / p) + 1 / ((N / q : ℕ) : ℝ) := by
  have hy : 1 ≤ N / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hx : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  apply log_div_bound (N / p) (N / q) _ hx hy
    (div_pos (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hp))
  have h1 : p * (N / p) ≤ N := Nat.mul_div_le N p
  have h2 : N < q * (N / q + 1) := Nat.lt_mul_div_succ N (by omega)
  have h3 : (p : ℝ) * ((N / p : ℕ) : ℝ) < q * (((N / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast (by omega : p * (N / p) < q * (N / q + 1))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpR]
  linarith


lemma log_sub_le (X : ℕ) (hX : 9 ≤ X) :
    Real.log (X : ℝ) - Real.log ((X - 8 : ℕ) : ℝ) ≤ 8 / ((X - 8 : ℕ) : ℝ) := by
  have hcast : ((X - 8 : ℕ) : ℝ) = (X : ℝ) - 8 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hX' : (9 : ℝ) ≤ X := by exact_mod_cast hX
  have hpos : (0 : ℝ) < (X : ℝ) - 8 := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  rw [hcast]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X : ℝ) / ((X : ℝ) - 8) by positivity)
  rw [Real.log_div hXpos.ne' hpos.ne'] at h
  have e : (X : ℝ) / ((X : ℝ) - 8) - 1 = 8 / ((X : ℝ) - 8) := by field_simp; ring
  linarith

lemma res_sum (r X Y : ℕ) (hX : 9 ≤ X) (hXY : X ≤ Y) :
    ∑ m ∈ (Ioc X Y).filter (fun m => m % 8 = r), (1 : ℝ) / m ≤
      (1 / 8) * (Real.log (Y : ℝ) - Real.log ((X - 8 : ℕ) : ℝ)) := by
  set S := (Ioc X Y).filter (fun m => m % 8 = r) with hS
  have hblock : ∀ m ∈ S, (1 : ℝ) / m ≤ (1 / 8) * ∑ i ∈ Ioc (m - 8) m, (1 : ℝ) / i := by
    intro m hm
    have hm' := mem_filter.mp hm
    have hmX := (mem_Ioc.mp hm'.1).1
    have hcard : (Ioc (m - 8) m).card = 8 := by rw [Nat.card_Ioc]; omega
    have h := Finset.card_nsmul_le_sum (Ioc (m - 8) m) (fun i => (1 : ℝ) / i) ((1 : ℝ) / m) (by
      intro i hi
      have hi' := mem_Ioc.mp hi
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast hi'.2))
    rw [hcard, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun m => Ioc (m - 8) m) := by
    intro a ha b hb hab
    change Disjoint (Ioc (a - 8) a) (Ioc (b - 8) b)
    rw [Finset.disjoint_left]
    intro i hia hib
    have ha' := mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := mem_filter.mp (Finset.mem_coe.mp hb)
    have h1 := mem_Ioc.mp hia
    have h2 := mem_Ioc.mp hib
    have h3 := (mem_Ioc.mp ha'.1).1
    have h4 := (mem_Ioc.mp hb'.1).1
    have h5 := ha'.2
    have h6 := hb'.2
    omega
  have hsub : S.biUnion (fun m => Ioc (m - 8) m) ⊆ Ioc (X - 8) Y := by
    intro i hi
    rw [mem_biUnion] at hi
    obtain ⟨m, hm, hi⟩ := hi
    have hm' := mem_filter.mp hm
    have h1 := mem_Ioc.mp hm'.1
    have h2 := mem_Ioc.mp hi
    rw [mem_Ioc]; omega
  calc ∑ m ∈ S, (1 : ℝ) / m
      ≤ ∑ m ∈ S, (1 / 8) * ∑ i ∈ Ioc (m - 8) m, (1 : ℝ) / i := Finset.sum_le_sum hblock
    _ = (1 / 8) * ∑ i ∈ S.biUnion (fun m => Ioc (m - 8) m), (1 : ℝ) / i := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
    _ ≤ (1 / 8) * ∑ i ∈ Ioc (X - 8) Y, (1 : ℝ) / i := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ (1 / 8) * (Real.log (Y : ℝ) - Real.log ((X - 8 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (tail_le_log (X - 8) (by omega) Y (by omega)) (by norm_num)

lemma log_3_2 : Real.log (3 / 2 : ℝ) < 40547 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 40547 / 100000 by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_4_3 : Real.log (4 / 3 : ℝ) < 28769 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 28769 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_5_4 : Real.log (5 / 4 : ℝ) < 22315 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 22315 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_7_6 : Real.log (7 / 6 : ℝ) < 15416 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 15416 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Weight coefficient, indexed by the residue `r = m % 8` and by `k = n / m`. -/
noncomputable def cw (r k : ℕ) : ℝ :=
  if r % 2 = 1 then
    (if k = 1 then 1 else if k = 2 then 1 / 2 else if k = 3 then 1 / 6
      else if k = 4 then 1 / 6 else if k = 6 then 1 / 6 else 0)
  else if r % 4 = 2 then (if k = 1 then 1 else if k = 2 then 1 / 2 else 0)
  else if r % 8 = 4 then (if k = 1 then 3 / 2 else 0) else 0

lemma cw_nonneg (r k : ℕ) : 0 ≤ cw r k := by
  unfold cw; positivity

lemma cw_zero (r k : ℕ) (hk : k = 0 ∨ 7 ≤ k ∨ k = 5) : cw r k = 0 := by
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  have h4 : k ≠ 4 := by omega
  have h6 : k ≠ 6 := by omega
  simp only [cw, h1, h2, h3, h4, h6, if_false, ite_self]

lemma cover_rk (r k : ℕ) (hr : r < 8) (hr0 : r ≠ 0) (hk1 : 1 ≤ k) (hk8 : k < 8)
    (h2 : r % 4 = 2 → k < 4) (h4 : r = 4 → k < 2) :
    1 ≤ ∑ j ∈ Icc 1 7, (if j ≤ k then cw ((j * r) % 8) (k / j) / j else 0) := by
  rw [show (Icc 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7} from rfl]
  interval_cases r <;> interval_cases k <;> first | omega | norm_num [cw]

set_option maxHeartbeats 2000000 in
lemma main_bound (n : ℕ) (hn : 1000000 ≤ n) (A : Finset ℕ)
    (hA : Erdos542.IsLcmFree n A) (h8 : 8 ∈ A) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  set B := A.erase 8 with hB
  have hsplit : ∑ a ∈ A, (1 : ℝ) / a = 1 / 8 + ∑ a ∈ B, (1 : ℝ) / a := by
    rw [hB, ← Finset.add_sum_erase A _ h8]; norm_num
  let w : ℕ → ℝ := fun m => cw (m % 8) (n / m) / m
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m => div_nonneg (cw_nonneg _ _) (Nat.cast_nonneg _)
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 7).filter (fun j => j * a ≤ n)).image (fun j => j * a)
  have hM_sub : ∀ a ∈ B, M a ⊆ Icc 1 n := by
    intro a ha m hm
    have ha1 := (hmem a (Finset.mem_of_mem_erase ha)).1
    simp only [M, mem_image, mem_filter, mem_Icc] at hm
    obtain ⟨j, ⟨⟨hj1, _⟩, hjn⟩, rfl⟩ := hm
    exact mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hjn⟩
  have hM_disj : (B : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    have haA := Finset.mem_of_mem_erase (Finset.mem_coe.mp ha)
    have hbA := Finset.mem_of_mem_erase (Finset.mem_coe.mp hb)
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_image, mem_filter, mem_Icc] at hma hmb
    obtain ⟨ja, ⟨⟨hja1, _⟩, hjan⟩, rfl⟩ := hma
    obtain ⟨jb, ⟨⟨hjb1, _⟩, _⟩, hjb⟩ := hmb
    have hpos : 0 < ja * a := Nat.mul_pos (by omega) (hmem a haA).1
    have hd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hd
    have hlcm := hpair haA hbA hab
    omega
  have hM_cover : ∀ b ∈ B, (1 : ℝ) / b ≤ ∑ m ∈ M b, w m := by
    intro b hb
    have hb8 : b ≠ 8 := Finset.ne_of_mem_erase hb
    have hbA := Finset.mem_of_mem_erase hb
    obtain ⟨hb1, hbN⟩ := hmem b hbA
    have hl : n < Nat.lcm 8 b := hpair h8 hbA (Ne.symm hb8)
    set r := b % 8 with hr
    set k := n / b with hk
    have hr8 : r < 8 := Nat.mod_lt b (by norm_num)
    have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hr0 : r ≠ 0 := by
      intro h0
      have hd : Nat.lcm 8 b ∣ b := Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hk8 : k < 8 := by
      have hd : Nat.lcm 8 b ∣ 8 * b := Nat.lcm_dvd (dvd_mul_right 8 b) (dvd_mul_left b 8)
      have := Nat.le_of_dvd (by omega) hd
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hk4 : r % 4 = 2 → k < 4 := by
      intro h
      have h8d : 8 ∣ 4 * b := Nat.dvd_of_mod_eq_zero (by omega)
      have hd : Nat.lcm 8 b ∣ 4 * b := Nat.lcm_dvd h8d (dvd_mul_left b 4)
      have := Nat.le_of_dvd (by omega) hd
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hk2 : r = 4 → k < 2 := by
      intro h
      have h8d : 8 ∣ 2 * b := Nat.dvd_of_mod_eq_zero (by omega)
      have hd : Nat.lcm 8 b ∣ 2 * b := Nat.lcm_dvd h8d (dvd_mul_left b 2)
      have := Nat.le_of_dvd (by omega) hd
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hsum : ∑ m ∈ M b, w m = ∑ j ∈ (Icc 1 7).filter (fun j => j * b ≤ n), w (j * b) :=
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)
    rw [hsum, Finset.sum_filter]
    have hterm : ∀ j ∈ Icc 1 7, (if j * b ≤ n then w (j * b) else 0) =
        (1 / (b : ℝ)) * (if j ≤ k then cw ((j * r) % 8) (k / j) / j else 0) := by
      intro j hj
      have hj17 := mem_Icc.mp hj
      have hiff : j * b ≤ n ↔ j ≤ k := by
        rw [hk, Nat.le_div_iff_mul_le (by omega)]
      by_cases h : j * b ≤ n
      · rw [if_pos h, if_pos (hiff.mp h)]
        have hdiv : n / (j * b) = k / j := by
          rw [hk, Nat.div_div_eq_div_mul, mul_comm b j]
        have hmod : (j * b) % 8 = (j * r) % 8 := by
          obtain ⟨hj1, hj7⟩ := hj17
          interval_cases j <;> omega
        simp only [w, hdiv, hmod]
        rw [Nat.cast_mul, div_mul_div_comm, one_mul, mul_comm ((b : ℕ) : ℝ)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact le_mul_of_one_le_right (by positivity) (cover_rk r k hr8 hr0 hk1 hk8 hk4 hk2)
  have hbiUnion : B.biUnion M ⊆ Icc 1 n := Finset.biUnion_subset.mpr hM_sub
  have hsum_B : ∑ a ∈ B, (1 : ℝ) / a ≤ ∑ m ∈ Icc 1 n, w m := by
    calc ∑ a ∈ B, (1 : ℝ) / a
        ≤ ∑ a ∈ B, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ B.biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ Icc 1 n, w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  have hfib : ∑ m ∈ Icc 1 n, w m =
      ∑ k ∈ range (n + 1), ∑ m ∈ (Icc 1 n).filter (fun m => n / m = k), w m :=
    (Finset.sum_fiberwise_of_maps_to
      (fun m _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n m))) w).symm
  let C : ℕ → ℝ := fun k => ∑ r ∈ range 8, cw r k
  set R : ℕ → ℝ := fun k =>
    (1 / 8) * (Real.log ((n / k : ℕ) : ℝ) - Real.log ((n / (k + 1) - 8 : ℕ) : ℝ)) with hR
  have hfiber : ∀ k ∈ range (n + 1),
      ∑ m ∈ (Icc 1 n).filter (fun m => n / m = k), w m ≤ C k * R k := by
    intro k _
    by_cases hk : 1 ≤ k ∧ k < 7
    · obtain ⟨hk1, hk7⟩ := hk
      set F := (Icc 1 n).filter (fun m => n / m = k) with hF
      have hres : ∑ m ∈ F, w m = ∑ r ∈ range 8, ∑ m ∈ F.filter (fun m => m % 8 = r), w m :=
        (Finset.sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m (by norm_num))) w).symm
      rw [hres]
      simp only [C]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r _
      have heq : ∑ m ∈ F.filter (fun m => m % 8 = r), w m =
          cw r k * ∑ m ∈ F.filter (fun m => m % 8 = r), (1 : ℝ) / m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have h1 := (mem_filter.mp hm).2
        have h2 := (mem_filter.mp (mem_filter.mp hm).1).2
        simp only [w, h1, h2]
        ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (cw_nonneg r k)
      have hX : 9 ≤ n / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hXY : n / (k + 1) ≤ n / k := Nat.div_le_div_left (by omega) (by omega)
      have hsub : F.filter (fun m => m % 8 = r) ⊆
          (Ioc (n / (k + 1)) (n / k)).filter (fun m => m % 8 = r) := by
        intro m hm
        rw [mem_filter] at hm ⊢
        obtain ⟨hmF, hmr⟩ := hm
        rw [hF, mem_filter, mem_Icc] at hmF
        obtain ⟨⟨hm1, _⟩, hmk⟩ := hmF
        refine ⟨?_, hmr⟩
        rw [mem_Ioc]
        constructor
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          have h1 := Nat.lt_mul_div_succ n (show 0 < m by omega)
          rw [hmk] at h1
          exact h1
        · rw [Nat.le_div_iff_mul_le (by omega)]
          have h1 := Nat.div_mul_le_self n m
          rw [hmk] at h1
          rw [mul_comm]
          exact h1
      calc ∑ m ∈ F.filter (fun m => m % 8 = r), (1 : ℝ) / m
          ≤ ∑ m ∈ (Ioc (n / (k + 1)) (n / k)).filter (fun m => m % 8 = r), (1 : ℝ) / m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
        _ ≤ R k := res_sum r _ _ hX hXY
    · have hc0 : ∀ r, cw r k = 0 := fun r => cw_zero r k (by omega)
      have hC : C k = 0 := by simp only [C, hc0, Finset.sum_const_zero]
      rw [hC, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro m hm
      simp only [w, (mem_filter.mp hm).2, hc0, zero_div]
  have hrange : ∑ k ∈ range (n + 1), C k * R k = ∑ k ∈ Ico 1 7, C k * R k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [mem_Ico] at hk
      rw [mem_range]
      omega
    · intro k _ hk
      rw [mem_Ico] at hk
      have hc0 : ∀ r, cw r k = 0 := fun r => cw_zero r k (by omega)
      have hC : C k = 0 := by simp only [C, hc0, Finset.sum_const_zero]
      rw [hC, zero_mul]
  have hC1 : C 1 = 15 / 2 := by
    simp only [C, Finset.sum_range_succ, Finset.sum_range_zero, cw]; norm_num
  have hC2 : C 2 = 3 := by
    simp only [C, Finset.sum_range_succ, Finset.sum_range_zero, cw]; norm_num
  have hC3 : C 3 = 2 / 3 := by
    simp only [C, Finset.sum_range_succ, Finset.sum_range_zero, cw]; norm_num
  have hC4 : C 4 = 2 / 3 := by
    simp only [C, Finset.sum_range_succ, Finset.sum_range_zero, cw]; norm_num
  have hC5 : C 5 = 0 := by
    simp only [C, Finset.sum_range_succ, Finset.sum_range_zero, cw]; norm_num
  have hC6 : C 6 = 2 / 3 := by
    simp only [C, Finset.sum_range_succ, Finset.sum_range_zero, cw]; norm_num
  have hRb : ∀ k, 1 ≤ k → k < 7 →
      R k ≤ (1 / 8) * (Real.log (((k + 1 : ℕ) : ℝ) / ((k : ℕ) : ℝ)) + 1 / 100000 + 8 / 100000) := by
    intro k hk1 hk7
    have hp := piece n k (k + 1) (by omega) (by omega) (by omega)
    have hX9 : 100008 ≤ n / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hls := log_sub_le (n / (k + 1)) (by omega)
    have he1 : 1 / ((n / (k + 1) : ℕ) : ℝ) ≤ 1 / 100000 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 100000 ≤ n / (k + 1)))
    have he2 : 8 / ((n / (k + 1) - 8 : ℕ) : ℝ) ≤ 8 / 100000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by exact_mod_cast (by omega : 100000 ≤ n / (k + 1) - 8))
    simp only [R]
    linarith
  have hR1 := hRb 1 (by norm_num) (by norm_num)
  have hR2 := hRb 2 (by norm_num) (by norm_num)
  have hR3 := hRb 3 (by norm_num) (by norm_num)
  have hR4 := hRb 4 (by norm_num) (by norm_num)
  have hR6 := hRb 6 (by norm_num) (by norm_num)
  have q1 : Real.log (((1 + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) < 693148 / 1000000 := by
    norm_num; linarith [Real.log_two_lt_d9]
  have q2 : Real.log (((2 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) < 40547 / 100000 := by
    norm_num; linarith [log_3_2]
  have q3 : Real.log (((3 + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) < 28769 / 100000 := by
    norm_num; linarith [log_4_3]
  have q4 : Real.log (((4 + 1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) < 22315 / 100000 := by
    norm_num; linarith [log_5_4]
  have q6 : Real.log (((6 + 1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have hR5nn : 0 ≤ C 5 * R 5 := by rw [hC5, zero_mul]
  have hle := Finset.sum_le_sum hfiber
  rw [← hfib, hrange, Finset.sum_Ico_eq_sum_range] at hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, add_zero] at hle
  rw [hC1, hC2, hC3, hC4, hC5, hC6] at hle
  rw [hsplit]
  linarith

end OMA.S8

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun n => if n < 1000000 then (n : ℝ) else 0, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 1000000] with n hn
    simp [not_lt.mpr hn]
  · intro n A hA h8
    by_cases hn : n < 1000000
    · simp only [hn, if_true]
      have h1 : ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ a ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun a ha => by
        have := (mem_Icc.mp (hA.1 ha)).1
        rw [div_le_one (by exact_mod_cast this)]
        exact_mod_cast this)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hcard : A.card ≤ n := by
        have := Finset.card_le_card hA.1
        simpa using this
      have hcardR : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
    · simp only [hn, if_false, add_zero]
      exact OMA.S8.main_bound n (by omega) A hA h8
