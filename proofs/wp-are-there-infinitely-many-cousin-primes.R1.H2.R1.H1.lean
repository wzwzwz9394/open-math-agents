import OMAReductions.R_wp_are_there_infinitely_many_cousin_primes_R1_H2_R1
import Mathlib

-- Step wp-are-there-infinitely-many-cousin-primes.R1.H2.R1.H1
-- Credit: @kumagi

/-!
# A complete-period estimate for the gap four sieve

CRT and Möbius inversion give a signed sum of squares (diagonal). Suppose
it stays below 3. Dropping signs defines an energy E. Each block for r > 1
can be expanded at the smaller cutoff t/r (block_recur). Cauchy-Schwarz
and a weighted square inequality give a recursion for E (energy_step).
Its main kernel has mass at most 3/5 by a telescoping bound on the
sum of inverse squares coprime to 6 (kernel_mass).

First use the elementary bound |M| ≤ 2 to bound E uniformly. Then each
log-weighted sum L is bounded by L_sq, forcing the corresponding M to
tend to zero by harmonic convolution. The error in the recursion vanishes
by dominated convergence, so the infimum of eventual bounds on E is
small enough to give E ≤ 8 eventually. In particular L 6 ≥ -2.9 eventually.

The contradiction (large_L) comes from convolving L 6 twice with the
harmonic weights coprime to 6. The main terms for the resulting negative
log-weighted harmonic sum and for the double harmonic sum have ratio 3.
This argument concerns only the complete periods in H1.
-/

namespace LocalCousins
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

noncomputable def w (R d : ℕ) : ℝ := if d.Coprime R then (μ d : ℝ) / d else 0
noncomputable def f (d : ℕ) : ℝ := w 6 d * Real.log d
noncomputable def block (t r : ℕ) : ℝ := ∑ d ∈ Icc 1 t, if r ∣ d then f d else 0
noncomputable def corr (t : ℕ) : ℝ := ∑ r ∈ Icc 1 t, (μ r : ℝ) * block t r ^ 2
noncomputable def energy (t : ℕ) : ℝ := ∑ r ∈ Icc 1 t, block t r ^ 2

lemma residue_count {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ((range (d*e)).filter fun k => d ∣ 6*k+1 ∧ e ∣ 6*k+5).card =
      if d.Coprime 6 ∧ e.Coprime 6 ∧ d.Coprime e then 1 else 0 := by
  split
  · next h =>
    obtain ⟨hd6,he6,hde⟩ := h
    let g : Fin (d*e) → Fin d × Fin e := fun k =>
      (⟨(6*k.val+1)%d,Nat.mod_lt _ hd⟩,⟨(6*k.val+5)%e,Nat.mod_lt _ he⟩)
    have hg : Function.Injective g := by
      intro k l h
      apply Fin.ext
      apply Nat.ModEq.eq_of_lt_of_lt _ k.isLt l.isLt
      apply (Nat.modEq_and_modEq_iff_modEq_mul hde).mp
      constructor
      · exact Nat.ModEq.cancel_left_of_coprime hd6 (Nat.ModEq.add_right_cancel
          (Nat.ModEq.refl 1) (show (6*k.val+1)%d = (6*l.val+1)%d from congrArg (fun x => x.1.val) h))
      · exact Nat.ModEq.cancel_left_of_coprime he6 (Nat.ModEq.add_right_cancel
          (Nat.ModEq.refl 5) (show (6*k.val+5)%e = (6*l.val+5)%e from congrArg (fun x => x.2.val) h))
    let z : Fin d × Fin e := (⟨0,hd⟩,⟨0,he⟩)
    obtain ⟨k,hk⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,by simp⟩).2 z
    rw [card_eq_one]
    refine ⟨k.val, ?_⟩
    ext j
    rw [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hj,h₁,h₂⟩
      have hh : g ⟨j,hj⟩ = z := Prod.ext (Fin.ext (Nat.mod_eq_zero_of_dvd h₁))
        (Fin.ext (Nat.mod_eq_zero_of_dvd h₂))
      exact congrArg Fin.val (hg (hh.trans hk.symm))
    · rintro rfl
      exact ⟨k.isLt,Nat.dvd_of_mod_eq_zero (congrArg (fun a => a.1.val) hk),
        Nat.dvd_of_mod_eq_zero (congrArg (fun a => a.2.val) hk)⟩
  · next h =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hk
    have h₁ : d.Coprime 6 := Nat.Coprime.of_dvd_left ha
      ((Nat.coprime_mul_left_add_left 1 6 k).mpr (by decide))
    have h₂ : e.Coprime 6 := Nat.Coprime.of_dvd_left hb
      ((Nat.coprime_mul_left_add_left 5 6 k).mpr (by decide))
    have hg : d.gcd e ∣ 4 := by
      rw [show 4 = (6*k+5)-(6*k+1) by omega]
      exact Nat.dvd_sub ((Nat.gcd_dvd_right _ _).trans hb) ((Nat.gcd_dvd_left _ _).trans ha)
    have hc : (d.gcd e).Coprime 2 := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _)
      (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) h₁)
    exact h ⟨h₁,h₂,(hc.pow_right 2).eq_one_of_dvd hg⟩

lemma local_pair {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    let a := fun d n : ℕ => if d ∣ n then (μ d : ℝ) * Real.log d else 0
    (∑ k ∈ range (d*e), a d (6*k+1) * a e (6*k+5)) / ↑(d*e) =
      if d.Coprime e then f d * f e else 0 := by
  dsimp only
  rw [show (∑ k ∈ range (d*e),
      (if d ∣ 6*k+1 then (μ d : ℝ) * Real.log d else 0) *
      (if e ∣ 6*k+5 then (μ e : ℝ) * Real.log e else 0)) =
      ∑ _k ∈ (range (d*e)).filter (fun k => d ∣ 6*k+1 ∧ e ∣ 6*k+5),
          (μ d : ℝ)*Real.log d*((μ e : ℝ)*Real.log e) by
        rw [sum_filter]; apply sum_congr rfl; intro k _; split_ifs <;> simp_all,
      sum_const,nsmul_eq_mul,residue_count hd he,Nat.cast_mul]
  unfold f w
  split_ifs <;> first | (exfalso; tauto) | (push_cast; ring)

lemma mu_sum (n : ℕ) : ∑ r ∈ n.divisors, (μ r : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℤ => g n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,one_apply] at h
  exact_mod_cast h

lemma coprime_sum {d e t : ℕ} (hd : d ∈ Icc 1 t) :
    ∑ r ∈ Icc 1 t, (μ r : ℝ) * ((if r ∣ d then f d else 0) * (if r ∣ e then f e else 0)) =
    if d.Coprime e then f d * f e else 0 := by
  obtain ⟨hpos,hle⟩ := mem_Icc.mp hd
  have hdiv : (Icc 1 t).filter (fun r => r ∣ d.gcd e) = (d.gcd e).divisors := by
    ext r
    rw [mem_filter,Nat.mem_divisors]
    have hp := Nat.gcd_pos_of_pos_left e hpos
    exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans
        ((Nat.gcd_le_left e hpos).trans hle)⟩,h.1⟩⟩
  calc
    _ = ∑ r ∈ (Icc 1 t).filter (fun r => r ∣ d.gcd e), (μ r : ℝ) * (f d * f e) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      simp only [Nat.dvd_gcd_iff]
      split_ifs <;> first | (exfalso; tauto) | ring
    _ = _ := by rw [hdiv,← sum_mul,mu_sum]; simp only [Nat.coprime_iff_gcd_eq_one]; split <;> simp

lemma diagonal (t : ℕ) :
    let a := fun d n : ℕ => if d ∣ n then (μ d : ℝ) * Real.log d else 0
    (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
      (∑ k ∈ range (d * e), a d (6*k+1) * a e (6*k+5)) / ↑(d * e)) = corr t := by
  dsimp only
  unfold corr block
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := Icc 1 t) (t := Icc 1 t) (f := fun r d =>
    ∑ e ∈ Icc 1 t, (μ r : ℝ) * ((if r ∣ d then f d else 0) * (if r ∣ e then f e else 0)))]
  apply sum_congr rfl
  intro d hd
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [coprime_sum hd]
  exact local_pair (mem_Icc.mp hd).1 (mem_Icc.mp he).1

noncomputable def M (R t : ℕ) : ℝ := ∑ d ∈ Icc 1 t, w R d
noncomputable def L (R t : ℕ) : ℝ := ∑ d ∈ Icc 1 t, w R d * Real.log d
noncomputable def h (R d : ℕ) : ℝ := if d.Coprime R then 1 / (d:ℝ) else 0
noncomputable def H (R t : ℕ) : ℝ := ∑ d ∈ Icc 1 t, h R d

lemma mu_abs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

lemma mult_sum (t r : ℕ) (hr : 0 < r) (g : ℕ → ℝ) :
    (∑ d ∈ Icc 1 t, if r ∣ d then g d else 0) = ∑ d ∈ Icc 1 (t/r), g (r*d) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun d _ => r*d)
  · intro d hd
    obtain ⟨hd,hdt⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hd,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp hdt⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he
  · intro d hd
    obtain ⟨hd,hdiv⟩ := mem_filter.mp hd
    obtain ⟨a,rfl⟩ := hdiv
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    refine ⟨a,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm])⟩,rfl⟩
    by_contra! h
    simp [show a = 0 by omega] at h1
  · intros; rfl

lemma triangle (t : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 (t/d), g d e) =
      ∑ n ∈ Icc 1 t, ∑ d ∈ n.divisors, g d (n/d) := by
  rw [sum_sigma' (f := g), sum_sigma' (f := fun n d => g d (n/d))]
  apply sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩)
  · rintro ⟨d,e⟩ hz
    obtain ⟨hd,he⟩ := mem_sigma.mp hz
    obtain ⟨hd,_⟩ := mem_Icc.mp hd
    obtain ⟨he,h⟩ := mem_Icc.mp he
    have hp := Nat.mul_pos hd he
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
  · rintro ⟨d,e⟩ hx ⟨a,b⟩ _ he
    change (⟨d*e,d⟩ : Σ _ : ℕ, ℕ) = ⟨a*b,a⟩ at he
    have hd := (mem_Icc.mp (mem_sigma.mp hx).1).1
    have hda : d = a := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst a
    have heb := Nat.eq_of_mul_eq_mul_left hd (congrArg Sigma.fst he)
    rw [heb]
  · rintro ⟨n,d⟩ hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    obtain ⟨_,hnt⟩ := mem_Icc.mp hn
    have hdp := Nat.pos_of_mem_divisors hd
    have hdn := Nat.divisor_le hd
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    refine ⟨⟨d,n/d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdp,hdn.trans hnt⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdn hdp,Nat.div_le_div_right hnt⟩⟩,?_⟩
    change (⟨d*(n/d),d⟩ : Σ _ : ℕ, ℕ) = ⟨n,d⟩
    rw [he]
  · rintro ⟨d,e⟩ hx
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hx).1).1
    change g d e = g d (d*e/d)
    rw [Nat.mul_div_cancel_left _ hd]

lemma swap (t : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 (t/d), g d e) =
      ∑ e ∈ Icc 1 t, ∑ d ∈ Icc 1 (t/e), g d e := by
  rw [triangle t g,triangle t (fun e d => g d e)]
  apply sum_congr rfl
  intro n _
  rw [← Nat.sum_divisorsAntidiagonal g,← Nat.sum_divisorsAntidiagonal' g]

lemma excluded_div (n R : ℕ) (hn : 0 < n) :
    |∑ d ∈ n.divisors, (if d.Coprime R then (μ d : ℝ) else 0)| ≤ 1 := by
  let s := n.divisors.filter fun d => d.Coprime R
  have hs : s.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,
    Nat.coprime_one_left _⟩⟩
  let m := s.max' hs
  obtain ⟨hm,hc⟩ := mem_filter.mp (show m ∈ s from max'_mem s hs)
  have hp := Nat.pos_of_mem_divisors hm
  have heq : s = m.divisors := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd,hcop⟩ := mem_filter.mp hd
      have hdm : d.lcm m ∈ s := mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.lcm_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hm).1,hn.ne'⟩,
        Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (hcop.mul_left hc)⟩
      have eq : d.lcm m = m := le_antisymm (le_max' _ _ hdm)
        (Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_mem_divisors hd) hp) (Nat.dvd_lcm_right _ _))
      exact Nat.mem_divisors.mpr ⟨eq ▸ Nat.dvd_lcm_left d m,hp.ne'⟩
    · intro hd
      have hdm := (Nat.mem_divisors.mp hd).1
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm.trans (Nat.mem_divisors.mp hm).1,hn.ne'⟩,
        Nat.Coprime.of_dvd_left hdm hc⟩
  rw [← sum_filter]
  change |∑ d ∈ s, (μ d : ℝ)| ≤ 1
  rw [heq,mu_sum]
  split <;> norm_num

lemma w_le {d : ℕ} (hd : 0 < d) (R : ℕ) : |w R d| * d ≤ 1 := by
  unfold w
  split
  · rw [abs_div,Nat.abs_cast,div_mul_cancel₀ _ (by positivity)]
    exact mu_abs d
  · simp

lemma M_bound (R t : ℕ) : |M R t| ≤ 2 := by
  by_cases ht : t = 0
  · simp [M,ht]
  let c (d : ℕ) := if d.Coprime R then (μ d : ℝ) else 0
  let s := ∑ d ∈ Icc 1 t, ∑ _e ∈ Icc 1 (t/d), c d
  have hs : |s| ≤ (t : ℝ) := by
    unfold s
    rw [triangle t (fun d _ => c d)]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [Nat.card_Icc] using sum_le_sum (s := Icc 1 t) (fun n hn =>
      excluded_div n R (mem_Icc.mp hn).1)
  have he : |M R t * (t : ℝ) - s| ≤ (t : ℝ) := by
    unfold M s
    rw [sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d ∈ Icc 1 t, (1 : ℝ) := by
        apply sum_le_sum
        intro d hd
        have hp : 0 < d := (mem_Icc.mp hd).1
        have hc : c d = w R d * d := by
          unfold c w
          split <;> simp [hp.ne']
        rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,hc,
          show w R d * (t : ℝ) - ↑(t/d) * (w R d * d) = w R d * (↑(t%d) : ℝ) by
            have hn : (↑(t%d) : ℝ) + d * (↑(t/d) : ℝ) = t := by exact_mod_cast Nat.mod_add_div t d
            linear_combination -(w R d) * hn,abs_mul,Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt t hp).le)
          (abs_nonneg _)).trans (w_le hp R)
      _ = _ := by simp [Nat.card_Icc]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < t by positivity)
  have hv := abs_add_le (M R t * (t : ℝ)-s) s
  rw [sub_add_cancel,abs_mul,Nat.abs_cast] at hv
  linarith

lemma restrict_sum (R t : ℕ) (hR : 0 < R) (g : ℕ → ℝ) :
    (∑ n ∈ Icc 1 t, if n.Coprime R then g n else 0) =
      ∑ r ∈ R.divisors, (μ r : ℝ) * ∑ n ∈ Icc 1 t, if r ∣ n then g n else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := R.divisors)]
  apply sum_congr rfl
  intro n _
  have he : R.divisors.filter (fun d => d ∣ n) = (n.gcd R).divisors := by
    ext d
    have hp := Nat.gcd_pos_of_pos_right n hR
    simp [Nat.mem_divisors,hR.ne',hp.ne',Nat.dvd_gcd_iff,and_comm]
  calc
    _ = (∑ d ∈ (n.gcd R).divisors, (μ d : ℝ)) * g n := by
      rw [mu_sum]
      simp only [Nat.coprime_iff_gcd_eq_one]
      split <;> simp
    _ = _ := by rw [← he,sum_filter,sum_mul]; simp [ite_mul,mul_ite]

noncomputable def op (g u : ℕ → ℝ) (t : ℕ) := ∑ d ∈ Icc 1 t, g d * u (t/d)

lemma op_swap (a b u : ℕ → ℝ) (t : ℕ) :
    op a (op b u) t = op b (op a u) t := by
  simp only [op,mul_sum,Nat.div_div_eq_div_mul]
  rw [swap t (fun d e => a d * (b e * u (t/(d*e))))]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro d _
  rw [mul_comm d e,mul_left_comm]

lemma inv_sum (R t : ℕ) (ht : 0 < t) (g : ℕ → ℝ) :
    (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 (t/d), w R d * h R e * g (d*e)) = g 1 := by
  rw [triangle t (fun d e => w R d * h R e * g (d*e))]
  have he (n : ℕ) (hn : n ∈ Icc 1 t) :
      ∑ d ∈ n.divisors, w R d * h R (n/d) * g (d*(n/d)) =
        (∑ d ∈ n.divisors, (μ d : ℝ)) * (h R n * g n) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    have heq := Nat.mul_div_cancel' hdv
    have hc : n.Coprime R ↔ d.Coprime R ∧ (n/d).Coprime R := by
      rw [← Nat.coprime_mul_iff_left,heq]
    have hcast : (n : ℝ) = (d : ℝ)*↑(n/d) := by exact_mod_cast heq.symm
    rw [heq]
    unfold w h
    simp only [hc]
    split_ifs <;> first | (exfalso; tauto) | ((try simp only [hcast,div_eq_mul_inv,mul_inv_rev]); ring)
  rw [sum_congr rfl he,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,ht⟩)]
  · simp [h]
  · intro n _ hn
    rw [mu_sum,if_neg hn,zero_mul]

lemma inv_basic (R t : ℕ) (ht : 0 < t) : op (w R) (H R) t = 1 := by
  simpa only [op,H,mul_sum,mul_one] using inv_sum R t ht (fun _ => 1)

lemma inv_log (t : ℕ) (_ht : 0 < t) :
    op (h 6) (op (h 6) (L 6)) t = -∑ d ∈ Icc 1 t, h 6 d * Real.log d := by
  let g := fun d : ℕ => h 6 d * Real.log d
  have aux (s : ℕ) (hs : 0 < s) : op (h 6) (L 6) s = -op g (M 6) s := by
    have eq : op (h 6) (L 6) s + op g (M 6) s = 0 := by
      unfold op L M g
      simp only [mul_sum, ← sum_add_distrib]
      conv_rhs => rw [← Real.log_one,← Nat.cast_one (R := ℝ)]
      refine Eq.trans ?_ (inv_sum 6 s hs (fun d => Real.log d))
      rw [swap s (fun d e => w 6 d * h 6 e * Real.log ↑(d*e))]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      have hdp : 0 < d := (mem_Icc.mp hd).1
      have hep : 0 < e := (mem_Icc.mp he).1
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      ring
    exact eq_neg_of_add_eq_zero_left eq
  have hind : op (h 6) (op (h 6) (L 6)) t = -op (h 6) (op g (M 6)) t := by
    unfold op at *
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    rw [aux _ (Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1),mul_neg]
  rw [hind,op_swap]
  congr 1
  unfold op
  apply sum_congr rfl
  intro d hd
  have hi : op (h 6) (M 6) (t/d) = 1 := by
    have e := op_swap (h 6) (w 6) (fun _ => 1) (t/d)
    simpa only [op,M,H,mul_one] using e.trans (by
      simpa only [op,mul_one,H] using inv_basic 6 (t/d)
        (Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1))
  exact (congrArg (g d * ·) hi).trans (mul_one _)

open Real (eulerMascheroniConstant)

lemma harmonic_est (k : ℕ) (x : ℝ) (hx : 0 < x) (h₁ : k ≤ x) (h₂ : x < k+1) :
    |(harmonic k : ℝ) - (Real.log x + eulerMascheroniConstant)| ≤ 2/x := by
  rw [abs_le]
  constructor
  · by_cases hk : k = 0
    · subst k
      norm_num at h₂ ⊢
      have hh := Real.log_nonpos hx.le h₂.le
      have hh' : 1 ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
      linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    have kp : (0 : ℝ) < k := by positivity
    have hl := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
    rw [Real.eulerMascheroniSeq',if_neg hk] at hl
    have hd := Real.log_le_sub_one_of_pos (div_pos hx kp)
    rw [Real.log_div hx.ne' kp.ne'] at hd
    have hu : x / k - 1 ≤ 1 / (k : ℝ) := by
      rw [sub_le_iff_le_add,div_le_iff₀ kp,add_mul,div_mul_cancel₀ _ kp.ne']
      linarith
    have hh : 1/(k : ℝ) ≤ 2/x := (div_le_div_iff₀ kp hx).mpr (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      linarith)
    linarith
  · have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
    unfold Real.eulerMascheroniSeq at hl
    have hd := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < k+1 by positivity) hx)
    rw [Real.log_div (by positivity) hx.ne'] at hd
    have hu : ((k:ℝ)+1) / x - 1 ≤ 2/x := by
      rw [sub_le_iff_le_add,div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
      linarith
    linarith

lemma harmonic_scaled {t n : ℕ} (ht : 0 < t) (hn : 0 < n) :
    |(harmonic (t/n) : ℝ) - (Real.log t - Real.log n + eulerMascheroniConstant)| ≤
      2*(n:ℝ)/t := by
  have hn' : (0:ℝ) < n := by positivity
  rw [← Real.log_div (by positivity) hn'.ne', ← div_div_eq_mul_div]
  apply harmonic_est _ _ (by positivity)
  · rw [le_div_iff₀ hn']; exact_mod_cast Nat.div_mul_le_self t n
  · rw [div_lt_iff₀ hn']
    exact_mod_cast (show t < (t/n+1)*n by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hn)

noncomputable def dens (R : ℕ) : ℝ := ∑ r ∈ R.divisors, (μ r : ℝ) / r
noncomputable def bias (R : ℕ) : ℝ := ∑ r ∈ R.divisors,
  (μ r : ℝ) / r * (eulerMascheroniConstant - Real.log r)

lemma dens_eq (R : ℕ) (hR : 0 < R) :
    dens R * R = ((Icc 1 R).filter (fun n => n.Coprime R)).card := by
  have hh := restrict_sum R R hR (fun _ => 1)
  rw [sum_boole] at hh
  rw [hh,dens,sum_mul]
  apply sum_congr rfl
  intro r hr
  have hp := Nat.pos_of_mem_divisors hr
  rw [mult_sum _ _ hp (fun _ => 1),sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
    mul_one, Nat.cast_div (Nat.mem_divisors.mp hr).1 (by positivity)]
  ring

lemma dens_pos (R : ℕ) (hR : 0 < R) : 0 < dens R := by
  have hp : 0 < ((Icc 1 R).filter (fun n => n.Coprime R)).card :=
    card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hR⟩,Nat.coprime_one_left _⟩⟩
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg (α := ℝ) R)
  rw [dens_eq R hR]
  exact_mod_cast hp

lemma dens6 : dens 6 = 1/3 := by
  have h := dens_eq 6 (by decide)
  rw [show ((Icc 1 6).filter (fun n : ℕ => n.Coprime 6)).card = 2 by decide] at h
  norm_num at h
  linarith

lemma H_approx {R t n : ℕ} (hR : 0 < R) (ht : 0 < t) (hn : 0 < n) :
    |H R (t/n) - (dens R * (Real.log t - Real.log n) + bias R)| ≤
      R.divisors.card * (2 * (n:ℝ)/t) := by
  unfold H h dens bias
  rw [restrict_sum R _ hR (fun d => 1 / (d : ℝ)),sum_mul,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r hr
  have hp := Nat.pos_of_mem_divisors hr
  have he : (∑ d ∈ Icc 1 (t/n), if r ∣ d then 1/(d:ℝ) else 0) =
      (harmonic (t/(n*r)) : ℝ)/r := by
    rw [mult_sum _ _ hp (fun d => 1/(d:ℝ)),Nat.div_div_eq_div_mul,harmonic_eq_sum_Icc]
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro d _
    simp [div_eq_mul_inv,mul_comm]
  rw [he]
  have ha := harmonic_scaled ht (Nat.mul_pos hn hp)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at ha
  let v := (harmonic (t/(n*r)) : ℝ) -
    (Real.log t - (Real.log n + Real.log r) + eulerMascheroniConstant)
  have hb : |(μ r : ℝ)/r * v| ≤ 2 * (n:ℝ)/t := by
    rw [abs_mul,abs_div,Nat.abs_cast]
    calc
      _ ≤ 1/(r:ℝ) * (2*((n:ℝ)*r)/t) := mul_le_mul
        (div_le_div_of_nonneg_right (mu_abs r) (by positivity)) ha (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  apply le_trans _ hb
  apply le_of_eq
  congr 1
  unfold v
  ring

lemma conv_approx (g : ℕ → ℝ) (hg : ∀ d, 0 < d → |g d| * d ≤ 1)
    {R t : ℕ} (hR : 0 < R) (ht : 0 < t) :
    |op g (H R) t - ((dens R * Real.log t + bias R) * (∑ d ∈ Icc 1 t, g d)
      - dens R * (∑ d ∈ Icc 1 t, g d * Real.log d))| ≤ 2*R.divisors.card := by
  rw [op,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 t, (2 * (R.divisors.card : ℝ)/t) := by
      apply sum_le_sum
      intro d hd
      have hp : 0 < d := (mem_Icc.mp hd).1
      rw [show g d * H R (t/d) - ((dens R * Real.log t + bias R) * g d -
        dens R * (g d * Real.log d)) =
        g d * (H R (t/d) - (dens R * (Real.log t - Real.log d) + bias R)) by ring,abs_mul]
      apply (mul_le_mul_of_nonneg_left (H_approx hR ht hp) (abs_nonneg (g d))).trans
      calc
        _ = (|g d| * d) * (2*(R.divisors.card : ℝ)/t) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (hg d hp)
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; field_simp

lemma M_tends_zero {R : ℕ} (hR : 0 < R) (B : ℝ) (hB : ∀ t, |L R t| ≤ B) :
    Tendsto (M R) atTop (𝓝 0) := by
  have hp := dens_pos R hR
  let C := (2*(R.divisors.card:ℝ)+1+|bias R| * 2+dens R*B)/dens R
  have hlim : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 : 0 < t := by omega
  have h := conv_approx (w R) (fun _ hd => w_le hd R) hR ht0
  rw [inv_basic _ _ ht0] at h
  change |1 - ((dens R * Real.log t + bias R) * M R t - dens R * L R t)| ≤ _ at h
  have hl : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht)
  change |M R t| ≤ C / Real.log t
  rw [le_div_iff₀ hl]
  unfold C
  rw [le_div_iff₀ hp]
  have h1 := mul_le_mul_of_nonneg_left (hB t) hp.le
  have h2 := mul_le_mul_of_nonneg_left (M_bound R t) (abs_nonneg (bias R))
  have h3 : |bias R * M R t| ≤ |bias R| * 2 := by rwa [abs_mul]
  have h4 : |dens R * L R t| ≤ dens R * B := by rwa [abs_mul,abs_of_pos hp]
  rcases le_total 0 (M R t) with hz|hz
  · rw [abs_of_nonneg hz]
    linarith [(abs_le.mp h).1,(abs_le.mp h3).1,(abs_le.mp h4).2]
  · rw [abs_of_nonpos hz]
    linarith [(abs_le.mp h).2,(abs_le.mp h3).2,(abs_le.mp h4).1]

lemma h_nonneg (R d : ℕ) : 0 ≤ h R d := by unfold h; split <;> positivity

lemma triangle_mass (t : ℕ) :
    H 6 t ^ 2 ≤ 2 * ∑ d ∈ Icc 1 t, h 6 d * H 6 d := by
  let a (i j : ℕ) := if j ≤ i then h 6 i * h 6 j else 0
  have he : (∑ i ∈ Icc 1 t, ∑ j ∈ Icc 1 t, a i j) =
      ∑ i ∈ Icc 1 t, h 6 i * H 6 i := by
    apply sum_congr rfl
    intro i hi
    have hs : (Icc 1 t).filter (fun j => j ≤ i) = Icc 1 i := by
      have := (mem_Icc.mp hi).2
      ext
      simp only [mem_filter,mem_Icc]
      omega
    unfold a H
    rw [← sum_filter,hs,mul_sum]
  rw [sq]
  unfold H
  rw [sum_mul_sum]
  calc
    _ ≤ ∑ i ∈ Icc 1 t, ∑ j ∈ Icc 1 t, (a i j + a j i) := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      have := mul_nonneg (h_nonneg 6 i) (h_nonneg 6 j)
      unfold a
      split_ifs <;> first | omega | linarith
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => a j i),he,two_mul]
      rfl

noncomputable def err : ℝ := |bias 6| + 2*(Nat.divisors 6).card

lemma err_nonneg : 0 ≤ err := by unfold err; positivity

lemma H6 {t : ℕ} (ht : 0 < t) : |H 6 t - Real.log t / 3| ≤ err := by
  have h := H_approx (by decide : 0 < 6) ht (by decide : 0 < 1)
  simp only [Nat.div_one,dens6,Nat.cast_one, Real.log_one,sub_zero,mul_one] at h
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hb : 2/(t:ℝ) ≤ 2 := div_le_self (by norm_num) hp
  have hu := h.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  unfold err
  rw [abs_le] at hu ⊢
  constructor <;> linarith [le_abs_self (bias 6),neg_le_abs (bias 6)]

lemma log_lower (t : ℕ) :
    3/2 * H 6 t ^ 2 - 3*err*H 6 t ≤ ∑ d ∈ Icc 1 t, h 6 d * Real.log d := by
  have he : (∑ d ∈ Icc 1 t, h 6 d * H 6 d) ≤
      ∑ d ∈ Icc 1 t, h 6 d * (Real.log d/3 + err) := by
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (H6 (mem_Icc.mp hd).1)).2]) (h_nonneg _ _)
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul] at he
  have hu := (triangle_mass t).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  unfold H at *
  linarith

lemma conv_upper {t : ℕ} (ht : 0 < t) :
    op (h 6) (H 6) t ≤ H 6 t ^ 2 / 2 + 3*err*H 6 t + err := by
  have h0 : 0 ≤ H 6 t := sum_nonneg fun _ _ => h_nonneg _ _
  have hx (d : ℕ) (hd : 0 < d) : |h 6 d| * d ≤ 1 := by
    rw [abs_of_nonneg (h_nonneg _ _)]
    unfold h
    split <;> simp [hd.ne']
  have hh := (abs_le.mp (conv_approx (h 6) hx (by decide : 0 < 6) ht)).2
  rw [dens6] at hh
  have h1 : Real.log t / 3 + bias 6 ≤ H 6 t + 2 * err := by
    have he : bias 6 ≤ err := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    linarith [(abs_le.mp (H6 ht)).1]
  have h2 : 2 * ((Nat.divisors 6).card : ℝ) ≤ err := le_add_of_nonneg_left (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right h1 h0
  have h4 := log_lower t
  unfold H at *
  linarith

lemma large_L (A : ℝ) (ha : 0 ≤ A) (hb : ∀ t, |L 6 t| ≤ A)
    (hl : ∀ᶠ t in atTop, L 6 t ≥ -(29/10)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  have inner (s : ℕ) (hs : 0 < s) : -(op (h 6) (L 6) s) ≤
      (29/10)*H 6 s + A*N := by
    calc
      _ ≤ ∑ d ∈ Icc 1 s, ((29/10)*h 6 d + A*N/s) := by
        rw [op,← sum_neg_distrib]
        apply sum_le_sum
        intro d hd
        have dp : 0 < d := (mem_Icc.mp hd).1
        have hp := h_nonneg 6 d
        by_cases hh : N ≤ s/d
        · have hu := mul_le_mul_of_nonneg_left (hN _ hh) hp
          have hz : 0 ≤ A*N/s := by positivity
          linarith
        have hn : (s:ℝ) ≤ (N:ℝ)*d := by
          exact_mod_cast ((Nat.div_lt_iff_lt_mul dp).mp (lt_of_not_ge hh)).le
        have hle : h 6 d ≤ (N:ℝ)/s := by
          unfold h
          split
          · rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          · positivity
        have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hb (s/d))).1 hp
        have hv := mul_le_mul_of_nonneg_left hle ha
        rw [← mul_div_assoc] at hv
        linarith
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
          mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)]
        rfl
  let B := 20*(12*err+A*N+3)
  obtain ⟨t,ht,hlg⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (3*(B+err))))).exists
  change 3*(B+err) < Real.log t at hlg
  have hbig : B < H 6 t := by linarith [(abs_le.mp (H6 ht)).1]
  have hu : (∑ d ∈ Icc 1 t, h 6 d * Real.log d) ≤
      29/10 * op (h 6) (H 6) t + A*N*H 6 t := by
    rw [← neg_neg (∑ d ∈ Icc 1 t, h 6 d * Real.log d),← inv_log _ ht]
    unfold op
    conv_rhs => rhs; rw [H]
    rw [← sum_neg_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have he := mul_le_mul_of_nonneg_left
      (inner (t/d) (Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1)) (h_nonneg 6 d)
    unfold op at he
    linarith
  have hh : err ≤ H 6 t := by
    unfold B at hbig
    linarith [err_nonneg,show 0 ≤ A*N by positivity]
  have hm := mul_lt_mul_of_pos_right hbig (show 0 < H 6 t by
    unfold B at hbig
    linarith [err_nonneg,show 0 ≤ A*N by positivity])
  unfold B at hm
  linarith only [hm,hu,hh,err_nonneg,log_lower t, conv_upper ht,mul_le_mul_of_nonneg_right err_nonneg (err_nonneg.trans hh)]


lemma block_large {t r : ℕ} (htr : t < r) : block t r = 0 := by
  apply sum_eq_zero
  intro d hd
  exact if_neg fun h => htr.not_ge ((Nat.le_of_dvd (mem_Icc.mp hd).1 h).trans (mem_Icc.mp hd).2)

lemma w_mul (r d : ℕ) : w 6 (r*d) = w 6 r * w (6*r) d := by
  unfold w
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  by_cases hc : r.Coprime d
  · rw [isMultiplicative_moebius.map_mul_of_coprime hc]
    push_cast
    have hcd := hc.symm
    split_ifs <;> first | ring1 | tauto
  · rw [moebius_eq_zero_of_not_squarefree (fun h => hc (Nat.coprime_of_squarefree_mul h))]
    have hcd : ¬d.Coprime r := fun h => hc h.symm
    simp only [hcd,and_false,if_false,Int.cast_zero,zero_div,ite_self,mul_zero]

lemma block_recur {r : ℕ} (hr : 0 < r) (t : ℕ) :
    block t r = w 6 r * (L (6*r) (t/r) + Real.log r * M (6*r) (t/r)) := by
  rw [block,mult_sum _ _ hr,L,M,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hp : 0 < d := (mem_Icc.mp hd).1
  rw [f,w_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring

lemma energy_nonneg (t : ℕ) : 0 ≤ energy t := sum_nonneg fun _ _ => sq_nonneg _

lemma L_sq {r : ℕ} (hr : 0 < r) (t : ℕ) :
    L (6*r) t ^ 2 ≤ (r.divisors.card : ℝ) * energy t := by
  have eq : L (6*r) t = ∑ d ∈ r.divisors, (μ d : ℝ)*block t d := by
    unfold block
    rw [← restrict_sum r t hr f]
    apply sum_congr rfl
    intro d _
    simp only [f,w,Nat.coprime_mul_iff_right]
    split_ifs <;> first | ring1 | tauto
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun d => (μ d : ℝ)) (block t)).trans ?_
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · calc
      _ ≤ ∑ _ ∈ r.divisors, (1:ℝ) := by
        apply sum_le_sum
        intro d _
        nlinarith [mu_abs d, sq_abs (μ d : ℝ), abs_nonneg (μ d : ℝ)]
      _ = _ := by simp
  · let s := r.divisors.filter fun d => d ≤ t
    have eqs : ∑ d ∈ s, block t d ^ 2 = ∑ d ∈ r.divisors, block t d ^ 2 := by
      apply sum_subset (filter_subset _ _)
      intro d hd h
      have htd : t < d := lt_of_not_ge fun h' => h (mem_filter.mpr ⟨hd,h'⟩)
      simp [block_large htd]
    rw [← eqs]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1,h2⟩

lemma L6_sq (t : ℕ) : L 6 t ^ 2 ≤ energy t := by
  simpa using L_sq (show 0 < 1 by decide) t
noncomputable def kernel (r : ℕ) : ℝ :=
  if 1 < r ∧ r.Coprime 6 then (9/4)*r.divisors.card/(r:ℝ)^2 else 0
noncomputable def noise (r : ℕ) : ℝ := 18 * (Real.log r)^2/(r:ℝ)^2

lemma kernel_pos (r : ℕ) : 0 ≤ kernel r := by unfold kernel; split <;> positivity
lemma noise_pos (r : ℕ) : 0 ≤ noise r := by unfold noise; positivity

lemma block_sq {r : ℕ} (hr : 1 < r) (hc : r.Coprime 6) (t : ℕ) :
    2 * block t r ^ 2 ≤ kernel r * energy (t/r) + noise r * M (6*r) (t/r)^2 := by
  have hp : 0 < r := by omega
  rw [block_recur hp,w,if_pos hc,kernel,if_pos ⟨hr,hc⟩,noise,mul_pow,div_pow]
  let x := L (6*r) (t/r)
  let y := Real.log r * M (6*r) (t/r)
  have hu : (μ r : ℝ)^2 ≤ 1 := by
    nlinarith [mu_abs r, sq_abs (μ r : ℝ), abs_nonneg (μ r : ℝ)]
  have hy : 2*(μ r : ℝ)^2*(x+y)^2 ≤ 9/4 * r.divisors.card * energy (t/r) + 18*y^2 := by
    have he : x^2 ≤ r.divisors.card * energy (t/r) := L_sq hp _
    nlinarith only [he,sq_nonneg (x-8*y),mul_le_mul_of_nonneg_right hu (sq_nonneg (x+y))]
  unfold x y at hy
  field_simp
  linarith only [hy]

lemma energy_step {t : ℕ} (ht : corr t < 3) :
    energy t ≤ 3 + ∑ r ∈ Icc 1 t, (kernel r * energy (t/r) + noise r * M (6*r) (t/r)^2) := by
  refine le_trans ?_ (add_le_add_left ht.le _)
  rw [corr,energy,← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have hp : 0 < r := (mem_Icc.mp hr).1
  have hz := add_nonneg (mul_nonneg (kernel_pos r) (energy_nonneg (t/r)))
    (mul_nonneg (noise_pos r) (sq_nonneg (M (6*r) (t/r))))
  by_cases h1 : r = 1
  · subst r
    simpa using add_le_add_right hz (block t 1 ^ 2)
  by_cases hc : r.Coprime 6
  · have hu := mul_le_mul_of_nonneg_right (abs_le.mp (mu_abs r)).1 (sq_nonneg (block t r))
    linarith only [hu,block_sq (show 1 < r by omega) hc t]
  have hb : block t r = 0 := by rw [block_recur hp,w,if_neg hc,zero_mul]
  simpa [hb] using hz
noncomputable def g (r : ℕ) : ℝ := if r.Coprime 6 then 1/(r:ℝ)^2 else 0
lemma g_pos (r : ℕ) : 0 ≤ g r := by unfold g; split <;> positivity

lemma telescope (x : ℝ) (hx : 0 < x) :
    1/(x+6)^2 + 1/(6*(x+6)) ≤ 1/(6*x) := by
  field_simp
  nlinarith

lemma g_step (k : ℕ) :
    (∑ r ∈ Icc 1 (6*k+7), g r) + 1/(6*(6*(k:ℝ)+5)) + 1/(6*(6*(k:ℝ)+7)) ≤ 9/8 := by
  induction k with
  | zero =>
    norm_num [show Icc 1 (7:ℕ) = {1,2,3,4,5,6,7} by decide, g, Nat.Coprime]
  | succ k ih =>
    rw [show 6*(k+1)+7 = 6*k+7+1+1+1+1+1+1 by omega]
    iterate 6 rw [sum_Icc_succ_top (by omega)]
    have hg (i : ℕ) : g (6*k+i) = if i.Coprime 6 then 1/((6:ℝ)*k+i)^2 else 0 := by
      simp only [g,Nat.coprime_mul_left_add_left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    simp only [add_assoc (6*k)]
    norm_num only [hg,Nat.cast_succ,Nat.cast_ofNat,show ¬(8:ℕ).Coprime 6 by decide,
      show ¬(9:ℕ).Coprime 6 by decide, show ¬(10:ℕ).Coprime 6 by decide,
      show (11:ℕ).Coprime 6 by decide, show ¬(12:ℕ).Coprime 6 by decide,
      show (13:ℕ).Coprime 6 by decide,if_true,if_false,add_zero]
    have ha := telescope (6*k+5) (by positivity)
    have hb := telescope (6*k+7) (by positivity)
    ring_nf at ha hb ih ⊢
    linarith

lemma g_sum (t : ℕ) : ∑ r ∈ Icc 1 t, g r ≤ 9/8 := by
  refine le_trans (b := ∑ r ∈ Icc 1 (6*t+7), g r) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) (fun _ _ _ => g_pos _)
  · have hu := g_step t
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) hu

lemma div_mass (t : ℕ) :
    ∑ r ∈ Icc 1 t, (r.divisors.card:ℝ) * g r ≤ (9/8)^2 := by
  have hg (d e : ℕ) : g d * g e = g (d*e) := by
    simp only [g,Nat.coprime_mul_iff_left,Nat.cast_mul]
    split_ifs <;> first | ring1 | tauto
  calc
    _ = ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 (t/d), g d*g e := by
      rw [triangle t (fun d e => g d*g e)]
      apply sum_congr rfl
      intro n _
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro d hd
      rw [hg,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ ≤ ∑ d ∈ Icc 1 t, g d * (9/8) := by
      apply sum_le_sum
      intro d _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (g_sum _) (g_pos _)
    _ ≤ _ := by rw [← sum_mul,sq]; exact mul_le_mul_of_nonneg_right (g_sum _) (by norm_num)

lemma kernel_mass (t : ℕ) : ∑ r ∈ Icc 1 t, kernel r ≤ 3/5 := by
  by_cases ht : t = 0
  · norm_num [ht]
  have hu : (∑ r ∈ Icc 1 t, kernel r) + 9/4 =
      9/4 * ∑ r ∈ Icc 1 t, (r.divisors.card:ℝ)*g r := by
    have he : ∑ r ∈ Icc 1 t, (if r = 1 then (9:ℝ)/4 else 0) = 9/4 := by
      rw [sum_ite_eq' _ 1,if_pos (mem_Icc.mpr ⟨le_rfl,by omega⟩)]
    rw [← he,← sum_add_distrib,he,mul_sum]
    apply sum_congr rfl
    intro r hr
    have hp := (mem_Icc.mp hr).1
    by_cases h : r = 1
    · norm_num [h,kernel,g]
    have h1 : 1 < r := by omega
    simp only [kernel,g,h1,true_and,if_neg h,add_zero]
    split <;> ring
  linarith [div_mass t]

lemma kernel_sum : Summable kernel := by
  refine summable_of_sum_le (c := 3/5) kernel_pos fun s => ?_
  let t := s.sup id
  refine le_trans (b := ∑ r ∈ insert 0 (Icc 1 t), kernel r) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernel_pos _)
    intro r hr
    have h : r ≤ t := le_sup (f := id) hr
    simp only [mem_insert,mem_Icc]
    omega
  · rw [sum_insert (by simp),show kernel 0 = 0 by simp [kernel],zero_add]
    exact kernel_mass _

lemma noise_sum : Summable noise := by
  refine Summable.of_nonneg_of_le noise_pos ?_
    ((Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)).mul_left 288)
  intro r
  by_cases hr : r = 0
  · norm_num [hr,noise]
  have hp : (0:ℝ) < r := by positivity
  have hl := Real.log_le_rpow_div hp.le (show (0:ℝ) < 1/4 by norm_num)
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)
  have he : (r:ℝ)^2 = ((r:ℝ)^(1/4:ℝ))^2 * (r:ℝ)^(3/2:ℝ) := by
    rw [sq ((r:ℝ)^(1/4:ℝ)),← Real.rpow_add hp,← Real.rpow_add hp]
    norm_num
  have hs := pow_le_pow_left₀ h0 hl 2
  unfold noise
  rw [he]
  field_simp
  linarith
lemma M_sq (R t : ℕ) : M R t ^ 2 ≤ 4 := by
  nlinarith [M_bound R t,sq_abs (M R t),abs_nonneg (M R t)]

lemma energy_bound {B : ℕ} (hc : ∀ t ≥ B, corr t < 3) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, energy t ≤ D := by
  let P := ∑ t ∈ range (B+1), energy t
  let T := ∑' r, noise r
  let D := P + 10 + 10*T
  have hp : 0 ≤ P := sum_nonneg fun _ _ => energy_nonneg _
  have ht : 0 ≤ T := tsum_nonneg noise_pos
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t ≤ B
    · have he : energy t ≤ P := single_le_sum (f := energy) (fun _ _ => energy_nonneg _)
        (mem_range.mpr (by omega : t < B+1))
      unfold D
      linarith
    refine (energy_step (hc t (by omega))).trans ?_
    calc
      _ ≤ 3 + ∑ r ∈ Icc 1 t, (kernel r * D + noise r * 4) := by
        apply add_le_add_right
        apply sum_le_sum
        intro r _
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (M_sq _ _) (noise_pos _))
        by_cases hr : 1 < r
        · exact mul_le_mul_of_nonneg_left (ih _ (Nat.div_lt_self (by omega) hr)) (kernel_pos _)
        simp [kernel,hr]
      _ ≤ 3 + 3/5*D + T*4 := by
        rw [sum_add_distrib,← sum_mul,← sum_mul,← add_assoc]
        exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right (kernel_mass _) hd) _)
          (mul_le_mul_of_nonneg_right
            (noise_sum.sum_le_tsum _ (fun _ _ => noise_pos _)) (by norm_num))
      _ ≤ D := by unfold D; linarith

lemma decay_all {D : ℝ} (hd : ∀ t, energy t ≤ D) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun t : ℕ => M (6*r) (t/r)) atTop (𝓝 0) := by
  have lim : Tendsto (fun t : ℕ => t/r) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n*r)] with t ht
    exact (Nat.le_div_iff_mul_le hr).2 ht
  refine (M_tends_zero (show 0 < 6*r by positivity) (r.divisors.card*D+1) ?_).comp lim
  intro t
  have hu := (L_sq hr t).trans (mul_le_mul_of_nonneg_left (hd t) (by positivity))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (L (6*r) t - 1),sq_nonneg (L (6*r) t + 1)]
noncomputable def remainder (D : ℝ) (N t r : ℕ) : ℝ :=
  kernel r * (if t/r < N then D else 0) + noise r * M (6*r) (t/r)^2

lemma rem_nonneg {D : ℝ} (hD : 0 ≤ D) (N t r : ℕ) : 0 ≤ remainder D N t r :=
  add_nonneg (mul_nonneg (kernel_pos _) (by split <;> trivial))
    (mul_nonneg (noise_pos _) (sq_nonneg _))

lemma rem_bound {D : ℝ} (hD : 0 ≤ D) (N t r : ℕ) :
    remainder D N t r ≤ kernel r * D + noise r * 4 :=
  add_le_add (mul_le_mul_of_nonneg_left (by split <;> trivial) (kernel_pos _))
    (mul_le_mul_of_nonneg_left (M_sq _ _) (noise_pos _))

lemma rem_vanish {D : ℝ} (hD : 0 ≤ D) (hd : ∀ t, energy t ≤ D) (N : ℕ) :
    Tendsto (fun t => ∑' r, remainder D N t r) atTop (𝓝 0) := by
  have hs := (kernel_sum.mul_right D).add (noise_sum.mul_right 4)
  suffices ∀ r, Tendsto (fun t => remainder D N t r) atTop (𝓝 0) by
    have h := tendsto_tsum_of_dominated_convergence (f := remainder D N)
      (g := fun _ => 0) hs this (Eventually.of_forall fun t r => by
        rw [Real.norm_eq_abs,abs_of_nonneg (rem_nonneg hD N t r)]
        exact rem_bound hD N t r)
    simpa using h
  intro r
  by_cases hr : r = 0
  · simp [hr,remainder,noise,kernel]
  have hp : 0 < r := Nat.pos_of_ne_zero hr
  have hm := ((decay_all hd hp).pow 2).const_mul (noise r)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (N*r)] with t ht
  have h := (Nat.le_div_iff_mul_le hp).2 ht
  simp [remainder,not_lt.mpr h]

lemma improve {B : ℕ} (hc : ∀ t ≥ B, corr t < 3)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ t, energy t ≤ D)
    {A : ℝ} (ha : 0 ≤ A) (he : ∀ᶠ t in atTop, energy t ≤ A) :
    ∀ᶠ t in atTop, energy t ≤ 61/20 + 3/5*A := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop B,
    (rem_vanish hD hd N).eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num))] with t ht hr
  have hs : Summable (remainder D N t) :=
    Summable.of_nonneg_of_le (rem_nonneg hD N t) (rem_bound hD N t)
      ((kernel_sum.mul_right D).add (noise_sum.mul_right 4))
  have herr : ∑ r ∈ Icc 1 t, remainder D N t r ≤ 1/20 :=
    (hs.sum_le_tsum _ (fun _ _ => rem_nonneg hD _ _ _)).trans (le_of_lt hr)
  refine (energy_step (hc t ht)).trans ?_
  calc
    _ ≤ 3 + ∑ r ∈ Icc 1 t, (kernel r*A + remainder D N t r) := by
      apply add_le_add_right
      apply sum_le_sum
      intro r _
      rw [remainder,← add_assoc,← mul_add]
      refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (kernel_pos r)) _
      split
      · exact (hd _).trans (le_add_of_nonneg_left ha)
      · rw [add_zero]; exact hN _ (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      linarith only [herr,mul_le_mul_of_nonneg_right (kernel_mass t) ha]
lemma unbounded_hits (B : ℕ) : ∃ t ≥ B, 3 ≤ corr t := by
  by_contra! hc
  obtain ⟨D,hD,hd⟩ := energy_bound hc
  let S : Set ℝ := {A | 0 ≤ A ∧ ∀ᶠ t in atTop, energy t ≤ A}
  have hs : S.Nonempty := ⟨D,hD,Eventually.of_forall hd⟩
  have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
  obtain ⟨A,hA,hlt⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S + 1/10 by norm_num)
  have hnew : 61/20 + 3/5*A ∈ S :=
    ⟨by linarith [show 0 ≤ A from hA.1],improve hc hD hd hA.1 hA.2⟩
  have hu : A ≤ 8 := by linarith [csInf_le hb hnew]
  apply large_L (D+1) (by linarith)
  · intro t
    have hsq := (L6_sq t).trans (hd t)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (L 6 t - 1),sq_nonneg (L 6 t + 1)]
  · filter_upwards [hA.2] with t ht
    nlinarith [L6_sq t]
end LocalCousins
open LocalCousins

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_cousin_primes_R1_H2_R1.H1 := by
  intro B
  obtain ⟨t,ht,hc⟩ := unbounded_hits B
  refine ⟨t,ht,?_⟩
  rw [← diagonal t] at hc
  exact hc
