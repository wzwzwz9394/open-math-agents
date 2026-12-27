import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R2_H2_R1

/-!
We double count divisors with von Mangoldt weights. The harmonic weight
between y and y^8 is at least log y. Multiplying by divisors in this
interval extends a density bound from y^k to y^(k+1).
-/

open Finset ArithmeticFunction
namespace SmoothDensity

noncomputable def W (x : ℕ) : ℝ :=
  ∑ i ∈ Ioc 0 x, vonMangoldt i / (i : ℝ)

lemma count (x : ℕ) (S : Finset ℕ) (hs : S ⊆ Ioc 0 x) :
    (∑ i ∈ Ioc 0 x, vonMangoldt i * ((S.filter fun n => i ∣ n).card : ℝ)) =
    ∑ n ∈ S, Real.log n := by
  simp_rw [show ∀ i : ℕ, vonMangoldt i * ((S.filter fun n => i ∣ n).card : ℝ) =
      ∑ n ∈ S, if i ∣ n then vonMangoldt i else 0 from fun i => by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hp,hl⟩ := mem_Ioc.mp (hs hn)
  rw [← sum_filter, ← vonMangoldt_sum]
  congr 1
  ext i
  simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,hp.ne'⟩, fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp, (Nat.le_of_dvd hp h.1).trans hl⟩,h.1⟩⟩

lemma upper (x : ℕ) (S : Finset ℕ) (hs : S ⊆ Ioc 0 x) :
    (∑ n ∈ S, Real.log n) ≤ S.card * Real.log x := by
  simpa using sum_le_sum (s := S) (f := fun n : ℕ => Real.log n)
    (g := fun _ => Real.log x) (fun n hn => by
      obtain ⟨a,b⟩ := mem_Ioc.mp (hs hn)
      exact Real.log_le_log (by exact_mod_cast a) (by exact_mod_cast b))

lemma halfDiv (x i : ℕ) (hi : 0 < i) (h : i ≤ x) :
    (x : ℝ) / i ≤ 2 * ↑(x / i) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < i), mul_assoc]
  have a := Nat.lt_div_mul_self hi h
  have b := Nat.mul_le_mul_right i (show 1 ≤ x / i from (Nat.le_div_iff_mul_le hi).mpr (by simpa))
  exact_mod_cast (show x ≤ 2 * (x / i * i) by omega)

lemma full (x : ℕ) :
    (∑ i ∈ Ioc 0 x, vonMangoldt i * ↑(x / i)) =
    ∑ n ∈ Ioc 0 x, Real.log n := by
  simpa only [Nat.Ioc_filter_dvd_card_eq_div] using count x (Ioc 0 x) (by rfl)

lemma Wupper (x : ℕ) (hx : 0 < x) : W x ≤ 2 * Real.log x := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < x by exact_mod_cast hx)
  calc
    _ = ∑ i ∈ Ioc 0 x, vonMangoldt i * ((x : ℝ) / i) := by
      unfold W
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ 2 * ∑ i ∈ Ioc 0 x, vonMangoldt i * ↑(x / i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (halfDiv x i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)
        vonMangoldt_nonneg
    _ ≤ _ := by
      rw [full, mul_left_comm]
      have h := upper x (Ioc 0 x) (by rfl)
      simp at h
      linarith

lemma Wlower (y : ℕ) (hy : 2 ≤ y) : 3 * Real.log y ≤ W (y^8) := by
  let x := y^8
  have hx : 2 * y^6 ≤ x := by
    unfold x
    rw [show 8 = 2+6 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (hy.trans (Nat.le_self_pow (by decide) _))
  have hp : 0 < x := by unfold x; positivity
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < x by positivity)
  calc
    _ ≤ ((Ioc (y^6) x).card : ℝ) * (6 * Real.log y) := by
      rw [Nat.card_Ioc]
      have h : (x : ℝ) ≤ 2 * ↑(x - y^6) := by exact_mod_cast (show x ≤ 2*(x-y^6) by omega)
      nlinarith
    _ ≤ ∑ n ∈ Ioc (y^6) x, Real.log n := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro n hn
      have h := Real.log_le_log (show (0:ℝ) < ↑(y^6 : ℕ) by positivity)
        (show (↑(y^6 : ℕ) : ℝ) ≤ n by exact_mod_cast (mem_Ioc.mp hn).1.le)
      simpa [Real.log_pow] using h
    _ ≤ ∑ n ∈ Ioc 0 x, Real.log n := by
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      exact fun n hn _ => Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hn).1)
    _ ≤ (x : ℝ) * W x := by
      rw [← full, W, mul_sum]
      apply sum_le_sum
      intro i hi
      have a := (mem_Ioc.mp hi).1
      rw [← mul_div_assoc, mul_comm (x : ℝ), mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      rw [le_div_iff₀ (by positivity : (0:ℝ) < i)]
      exact_mod_cast Nat.div_mul_le_self x i

lemma window (y : ℕ) (hy : 2 ≤ y) :
    Real.log y ≤ ∑ i ∈ Ioc y (y^8), vonMangoldt i / (i : ℝ) := by
  have h := Wlower y hy
  unfold W at h
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) (Nat.le_self_pow (by decide : 8 ≠ 0) y),
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl)] at h
  have b := Wupper y (by omega)
  unfold W at b
  linarith

def smooth (y x : ℕ) := (Ioc 0 x).filter fun n => ∀ p ∈ n.primeFactors, p ≤ y^8

lemma small (y x : ℕ) (h : x ≤ y^8) : (smooth y x).card = x := by
  unfold smooth
  rw [filter_eq_self.mpr, Nat.card_Ioc, Nat.sub_zero]
  exact fun n hn p hp => (Nat.le_of_mem_primeFactors hp).trans ((mem_Ioc.mp hn).2.trans h)

lemma inject (x y i : ℕ) (hi : 0 < i) (hl : i ≤ y^8) :
    (smooth y (x/i)).card ≤ ((smooth y x).filter fun n => i ∣ n).card := by
  apply card_le_card_of_injOn (fun n => n * i)
  · intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos ha hi,
      (Nat.le_div_iff_mul_le hi).mp hb⟩, ?_⟩, dvd_mul_left _ _⟩
    intro p h
    rw [Nat.primeFactors_mul ha.ne' hi.ne'] at h
    exact (mem_union.mp h).elim (hp p) fun a => (Nat.le_of_mem_primeFactors a).trans hl
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hi h

lemma step (k A y x : ℕ) (hy : 2 ≤ y) (hx : x ≤ y^(k+1)) (hl : y^8 ≤ x)
    (ih : ∀ z ≤ y^k, z ≤ A * (smooth y z).card) :
    x ≤ (2*A*(k+1)) * (smooth y x).card := by
  let S := smooth y x
  have hs : S ⊆ Ioc 0 x := filter_subset _ _
  have hlog := Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)
  have hxy : Real.log x ≤ ((k:ℝ)+1) * Real.log y := by
    have hxp : 0 < x := lt_of_lt_of_le (by positivity) hl
    have h := Real.log_le_log (show (0:ℝ) < x by positivity)
      (show (x:ℝ) ≤ ↑(y^(k+1) : ℕ) by exact_mod_cast hx)
    simpa [Real.log_pow] using h
  suffices (x:ℝ) * Real.log y ≤ (2*A*((k:ℝ)+1)) * S.card * Real.log y by
    exact_mod_cast (le_of_mul_le_mul_right this hlog)
  calc
    _ ≤ (x:ℝ) * ∑ i ∈ Ioc y (y^8), vonMangoldt i / (i : ℝ) :=
      mul_le_mul_of_nonneg_left (window y hy) (by positivity)
    _ ≤ 2*(A:ℝ) * ∑ i ∈ Ioc y (y^8), vonMangoldt i *
        ((S.filter fun n => i ∣ n).card : ℝ) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨a,b⟩ := mem_Ioc.mp hi
      have ip : 0 < i := by omega
      have hz : x/i ≤ y^k := by
        apply Nat.le_of_mul_le_mul_right _ ip
        exact (Nat.div_mul_le_self x i).trans (hx.trans (by rw [pow_succ]; gcongr))
      have hd : x/i ≤ A * (S.filter fun n => i ∣ n).card :=
        (ih _ hz).trans (Nat.mul_le_mul_left _ (inject x y i ip b))
      rw [← mul_div_assoc, mul_comm (x : ℝ), mul_div_assoc, mul_left_comm (2*(A:ℝ))]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply (halfDiv x i ip (b.trans hl)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num)
    _ ≤ 2*(A:ℝ) * ∑ i ∈ Ioc 0 x, vonMangoldt i *
        ((S.filter fun n => i ∣ n).card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) hl)
      exact fun _ _ _ => mul_nonneg vonMangoldt_nonneg (by positivity)
    _ ≤ 2*(A:ℝ) * (S.card * (((k:ℝ)+1) * Real.log y)) := by
      rw [count x S hs]
      exact mul_le_mul_of_nonneg_left ((upper x S hs).trans
        (mul_le_mul_of_nonneg_left hxy (by positivity))) (by positivity)
    _ = _ := by ring

lemma density (k : ℕ) : ∃ A : ℕ, 1 ≤ A ∧ ∀ y : ℕ, 2 ≤ y →
    ∀ x ≤ y^k, x ≤ A * (smooth y x).card := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun y hy x hx => ?_⟩
    rw [small y x (hx.trans (pow_le_pow_right₀ (by omega) (by decide))), one_mul]
  | succ k ih =>
    obtain ⟨A,ha,h⟩ := ih
    have hp : 1 ≤ 2*A*(k+1) := by exact Nat.succ_le_of_lt (by positivity)
    refine ⟨2*A*(k+1), hp, fun y hy x hx => ?_⟩
    rcases le_total x (y^8) with hl|hl
    · rw [small y x hl]
      simpa using Nat.mul_le_mul_right x hp
    exact step k A y x hy hx hl (h y hy)

end SmoothDensity

open SmoothDensity

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_wooley_R2_H2_R1.H1 := by
  intro d hd
  obtain ⟨A,_,h⟩ := density (2*(8*d))
  refine ⟨A, 2^(8*d), fun P hP => ?_⟩
  let F := fun n : ℕ => n^(8*d) ≤ P
  let y := Nat.findGreatest F (P+2)
  have hy : 2 ≤ y := Nat.le_findGreatest (P := F) (by omega) hP
  have hl : y^(8*d) ≤ P := Nat.findGreatest_spec (P := F) (m := 2) (by omega) hP
  have yp : y ≤ P := (Nat.le_self_pow (by positivity) y).trans hl
  have hn : ¬ F (y+1) := Nat.findGreatest_is_greatest (P := F)
    (n := P+2) (show y < y+1 by omega) (by omega)
  have hu : P ≤ y^(2*(8*d)) := by
    rw [pow_mul]
    exact (le_of_not_ge hn).trans (Nat.pow_le_pow_left (by nlinarith) _)
  apply (h y hy P hu).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn'
  obtain ⟨hn',hs⟩ := mem_filter.mp hn'
  obtain ⟨a,b⟩ := mem_Ioc.mp hn'
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩, fun p hp => ?_⟩
  rw [pow_mul] at hl
  exact (Nat.pow_le_pow_left (hs p hp) d).trans hl
