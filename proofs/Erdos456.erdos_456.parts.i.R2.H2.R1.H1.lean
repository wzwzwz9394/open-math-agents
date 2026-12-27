import OMAReductions.R_Erdos456_erdos_456_parts_i_R2_H2_R1
/-! A second moment estimate for primes in linear progressions. -/
open Nat Finset ArithmeticFunction
open scoped Classical

noncomputable section
namespace LinearBound
private def mu (n : ℕ) : ℝ := moebius n
private lemma invG (b d : ℕ) (hd : 0 < d) :
    ∑ x ∈ d.divisorsAntidiagonal, mu x.1 * (Nat.gcd x.2 b : ℝ) =
      if d ∣ b then (φ d : ℝ) else 0 := by
  apply (sum_eq_iff_sum_mul_moebius_eq (f := fun i ↦ if i ∣ b then (φ i : ℝ) else 0)
    (g := fun i ↦ (Nat.gcd i b : ℝ))).mp _ d hd
  intro n hn
  rw [← sum_filter]
  have e : n.divisors.filter (· ∣ b) = (Nat.gcd n b).divisors := by
    ext i
    simp [mem_divisors, Nat.dvd_gcd_iff, hn.ne', (gcd_pos_of_pos_left b hn).ne']
  rw [e, ← Nat.cast_sum, Nat.sum_totient]

-- Two Möbius inversions diagonalize the gcd kernel.
private lemma diag (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∑ x ∈ d.divisorsAntidiagonal, ∑ y ∈ e.divisorsAntidiagonal,
      mu x.1 * mu y.1 * (Nat.gcd x.2 y.2 : ℝ) = if e = d then (φ d : ℝ) else 0 := by
  rw [sum_comm]
  have h : ∀ n > 0, ∑ i ∈ n.divisors, (if i = d then (φ d : ℝ) else 0) =
      if d ∣ n then (φ d : ℝ) else 0 := by
    intro n hn
    simp [mem_divisors, hn.ne']
  refine Eq.trans ?_ (sum_eq_iff_sum_mul_moebius_eq.mp h e he)
  apply sum_congr rfl
  intro y _
  rw [← invG y.2 d hd, mul_sum]
  apply sum_congr rfl
  intro x _
  unfold mu
  ring

private lemma block (k d t : ℕ) (hd : 0 < d) (hc : Coprime d k) :
    ∑ n ∈ range d, (if d ∣ (t+n)*k+1 then (1:ℝ) else 0) = 1 := by
  let f := fun n ↦ ((t+n)*k+1) % d
  have hi : Set.InjOn f (range d) := by
    intro a ha b hb hab
    have h : (t+a)*k+1 ≡ (t+b)*k+1 [MOD d] := hab
    exact (ModEq.add_left_cancel (ModEq.refl t)
      (ModEq.cancel_right_of_coprime hc (ModEq.add_right_cancel (ModEq.refl 1) h))).eq_of_lt_of_lt
        (mem_range.mp ha) (mem_range.mp hb)
  have he : (range d).image f = range d := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun n _ ↦ mem_range.mpr (mod_lt _ hd)
    rw [Finset.card_image_of_injOn hi]
  have h := sum_image (f := fun i ↦ if i = 0 then (1:ℝ) else 0) hi
  rw [he] at h
  simpa [f, dvd_iff_mod_eq_zero, hd] using h.symm

private lemma discrepancy (k d N : ℕ) (hd : 0 < d) (hc : Coprime d k) :
    |(∑ n ∈ range N, (if d ∣ n*k+1 then (1:ℝ) else 0)) - N / (d:ℝ)| ≤ d := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < d
    · have hl : (0:ℝ) ≤ ∑ n ∈ range N, (if d ∣ n*k+1 then (1:ℝ) else 0) :=
        sum_nonneg fun _ _ ↦ by split <;> norm_num
      have hu : (∑ n ∈ range N, (if d ∣ n*k+1 then (1:ℝ) else 0)) ≤ N := by
        simpa using sum_le_sum (s := range N) (f := fun n ↦ if d ∣ n*k+1 then (1:ℝ) else 0)
          (g := fun _ ↦ (1:ℝ)) (fun _ _ ↦ by split <;> norm_num)
      have h' : (N:ℝ) < d := by exact_mod_cast h
      have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
      exact abs_le.mpr ⟨by linarith [div_le_self (Nat.cast_nonneg (α := ℝ) N) h1],
        by linarith [show (0:ℝ) ≤ N / (d:ℝ) by positivity]⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    rw [sum_range_add, block k d m hd hc, Nat.cast_add, add_div, div_self (by positivity : (d:ℝ) ≠ 0),
      add_sub_add_right_eq_sub]
    exact ih m (by omega)

private def term (x : ℕ × ℕ) (m : ℕ) : ℝ :=
  if x.2 ∣ m then mu x.1 * x.2 else 0

private lemma factor {d k z : ℕ} {x : ℕ × ℕ} (hx : x ∈ d.divisorsAntidiagonal)
    (hc : Coprime d k) (hz : d ≤ z) :
    0 < x.2 ∧ x.2 ≤ z ∧ Coprime x.2 k := by
  obtain ⟨e,h⟩ := mem_divisorsAntidiagonal.mp hx
  have ha : x.2 ∣ d := ⟨x.1, by rw [← e, mul_comm]⟩
  exact ⟨pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero h),
    (le_of_dvd (Nat.pos_of_ne_zero h) ha).trans hz, hc.of_dvd_left ha⟩

private lemma pair (N k z : ℕ) (x y : ℕ × ℕ)
    (hx : 0 < x.2 ∧ x.2 ≤ z ∧ Coprime x.2 k)
    (hy : 0 < y.2 ∧ y.2 ≤ z ∧ Coprime y.2 k) :
    |(∑ n ∈ range N, term x (n*k+1) * term y (n*k+1)) -
      (N:ℝ) * (mu x.1 * mu y.1 * (Nat.gcd x.2 y.2 : ℝ))| ≤ (z:ℝ)^4 := by
  let l := Nat.lcm x.2 y.2
  have hl : 0 < l := Nat.lcm_pos hx.1 hy.1
  have hc : Coprime l k :=
    (hx.2.2.mul_left hy.2.2).of_dvd_left (Nat.lcm_dvd_mul _ _)
  let c : ℝ := mu x.1 * mu y.1 * (x.2 * (y.2:ℝ))
  have eq : ∀ m, term x m * term y m = c * (if l ∣ m then 1 else 0) := by
    intro m
    unfold term c l
    simp only [Nat.lcm_dvd_iff]
    split_ifs <;> first | ring1 | tauto
  have eg : (Nat.gcd x.2 y.2 : ℝ) * l = x.2 * (y.2:ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm x.2 y.2
  have em : (N:ℝ) * (mu x.1 * mu y.1 * (Nat.gcd x.2 y.2 : ℝ)) = c * (N / (l:ℝ)) := by
    unfold c
    rw [← eg]
    field_simp
  have hm (a : ℕ) : |mu a| ≤ 1 := by unfold mu; exact_mod_cast abs_moebius_le_one
  have hz : (x.2:ℝ) * y.2 ≤ (z:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hx.2.1 hy.2.1
  have hL : (l:ℝ) ≤ (x.2:ℝ)*y.2 := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hx.1 hy.1) (Nat.lcm_dvd_mul _ _)
  simp_rw [eq, ← mul_sum, em, ← mul_sub, abs_mul]
  have hC : |c| ≤ (z:ℝ)^2 := by
    simp only [c, abs_mul, Nat.abs_cast]
    simpa using mul_le_mul (mul_le_mul (hm x.1) (hm y.1) (abs_nonneg _) zero_le_one)
      hz (by positivity) (by norm_num)
  rw [show (z:ℝ)^4 = (z:ℝ)^2 * z^2 by ring]
  exact mul_le_mul hC ((discrepancy k l N hl hc).trans (hL.trans hz)) (abs_nonneg _) (by positivity)

private lemma combine {α : Type} (s t : Finset α) (f : α → ℕ → ℝ) (g : α → α → ℝ)
    (N : ℕ) (B : ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ t, |(∑ n ∈ range N, f x n * f y n) - N * g x y| ≤ B) :
    |(∑ n ∈ range N, (∑ x ∈ s, f x n) * ∑ y ∈ t, f y n) -
      N * (∑ x ∈ s, ∑ y ∈ t, g x y)| ≤ s.card * (t.card * B) := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ x, (∑ n ∈ range N, ∑ y ∈ t, f x n * f y n) =
    ∑ y ∈ t, ∑ n ∈ range N, f x n * f y n from fun _ ↦ sum_comm, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ ((t.card:ℝ) * B) ?_).trans (by simp)
  intro x hx
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (h x hx)

private def good (z k : ℕ) := (Icc 1 z).filter fun d ↦ Squarefree d ∧ Coprime d k
private def w (d : ℕ) := mu d / (d:ℝ)
-- For a prime m > d the only contributing pair is (d,1), giving 1/d.
private def F (d m : ℕ) := w d * ∑ x ∈ d.divisorsAntidiagonal, term x m
private def G (d e : ℕ) : ℝ := w d * w e * (if e = d then (φ d : ℝ) else 0)

private lemma wt {d : ℕ} (hd : 0 < d) : |w d| ≤ 1 := by
  rw [w, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), one_mul]
  unfold mu
  exact_mod_cast (abs_moebius_le_one.trans (show (1:ℤ) ≤ d by exact_mod_cast hd) :
    |moebius d| ≤ (d:ℤ))

private lemma corr (N k z d e : ℕ) (hd : d ∈ good z k) (he : e ∈ good z k) :
    |(∑ n ∈ range N, F d (n*k+1) * F e (n*k+1)) - N * G d e| ≤ (z:ℝ)^6 := by
  obtain ⟨hd,_,hc⟩ := mem_filter.mp hd
  obtain ⟨he,_,hb⟩ := mem_filter.mp he
  obtain ⟨hd,hz⟩ := mem_Icc.mp hd
  obtain ⟨he,hu⟩ := mem_Icc.mp he
  have h := combine d.divisorsAntidiagonal e.divisorsAntidiagonal
    (fun x n ↦ term x (n*k+1)) (fun x y ↦ mu x.1 * mu y.1 * (Nat.gcd x.2 y.2 : ℝ))
    N ((z:ℝ)^4) (fun x hx y hy ↦ pair N k z x y (factor hx hc hz) (factor hy hb hu))
  have ca (a : ℕ) : a.divisorsAntidiagonal.card = a.divisors.card := by rw [← map_div_left_divisors, card_map]
  rw [diag d e hd he, ca, ca] at h
  have hh := mul_le_mul (wt hd) (wt he) (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at hh
  unfold F G
  simp_rw [mul_mul_mul_comm (w d) _ (w e), ← mul_sum]
  rw [mul_left_comm (N:ℝ), ← mul_sub, abs_mul]
  apply (mul_le_mul hh h (abs_nonneg _) zero_le_one).trans
  rw [one_mul, show (z:ℝ)^6 = z * (z * (z:ℝ)^4) by ring]
  gcongr
  · exact (card_divisors_le_self d).trans hz
  · exact (card_divisors_le_self e).trans hu

private def H (s : Finset ℕ) : ℝ := ∑ d ∈ s, (d:ℝ)⁻¹

private lemma moment (N k z : ℕ) :
    (∑ n ∈ range N, (∑ d ∈ good z k, F d (n*k+1))^2) ≤
      N * H (good z k) + (z:ℝ)^8 := by
  have h := (abs_le.mp (combine (good z k) (good z k) (fun d n ↦ F d (n*k+1))
    G N ((z:ℝ)^6) (fun d hd e he ↦ corr N k z d e hd he))).2
  simp only [← sq] at h
  apply (sub_le_iff_le_add'.mp h).trans
  have hc : (good z k).card ≤ z := (card_filter_le _ _).trans (by simp)
  apply _root_.add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro d hd
    have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [sum_eq_single_of_mem d hd]
    · simp only [G, if_true, w, _root_.div_mul_div_comm]
      have hs : mu d * mu d = 1 := by
        unfold mu
        rw [← sq]
        exact_mod_cast moebius_sq_eq_one_of_squarefree (mem_filter.mp hd).2.1
      rw [hs, _root_.div_mul_eq_mul_div, one_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      gcongr
      exact totient_le d
    · intro e _ he
      simp [G, he]
  · rw [show (z:ℝ)^8 = z * (z * (z:ℝ)^6) by ring]
    gcongr

private lemma large {m z k d : ℕ} (hm : m.Prime) (hz : z < m) (hd : d ∈ good z k) :
    F d m = (d:ℝ)⁻¹ := by
  obtain ⟨h,hs,hc⟩ := mem_filter.mp hd
  obtain ⟨hp,hu⟩ := mem_Icc.mp h
  unfold F
  rw [sum_eq_single_of_mem (d,1) (by simp [mem_divisorsAntidiagonal, show d ≠ 0 by omega])]
  · simp [term, w, _root_.div_mul_eq_mul_div, ← sq, show mu d ^ 2 = 1 by
      unfold mu; exact_mod_cast moebius_sq_eq_one_of_squarefree hs]
  intro x hx hne
  have hlt := (factor hx hc hu).2.1.trans_lt hz
  rw [term, if_neg]
  intro ha
  have he := (hm.eq_one_or_self_of_dvd _ ha).resolve_right hlt.ne
  have := (mem_divisorsAntidiagonal.mp hx).1
  simp [he] at this
  exact hne (Prod.ext this he)

private lemma oneH {s : Finset ℕ} (h : 1 ∈ s) : 1 ≤ H s := by
  simpa [H] using single_le_sum (f := fun d : ℕ ↦ (d:ℝ)⁻¹)
    (fun _ _ ↦ by positivity) h

private lemma bound (N k z : ℕ) (hz : 1 ≤ z) (hN : z^8 ≤ N) :
    (count (fun n ↦ (n*k+1).Prime) N : ℝ) * H (good z k) ≤ 3 * N := by
  let s := good z k
  have hlo : 1 ≤ H s := oneH (by simp [s, good, hz])
  have hu : H s ≤ z := by
    have hc : s.card ≤ z := (card_filter_le _ _).trans (by simp)
    apply le_trans _ (Nat.cast_le.mpr hc)
    simpa [H] using sum_le_sum (s := s) (f := fun d : ℕ ↦ (d:ℝ)⁻¹) (g := fun _ ↦ (1:ℝ))
      (fun d hd ↦ inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1))
  have hn : z ≤ N := (Nat.le_self_pow (by decide : 8 ≠ 0) z).trans hN
  have hz8 : (z:ℝ)^8 ≤ N := by exact_mod_cast hN
  have hz3 : (z:ℝ)^3 ≤ N := by
    exact (pow_le_pow_right₀ (by exact_mod_cast hz : (1:ℝ) ≤ z) (by decide : 3 ≤ 8)).trans hz8
  by_cases hk : k = 0
  · subst k
    simp [count_eq_card_filter_range]
  let p := fun n ↦ (n*k+1).Prime
  have h : (count p N : ℝ) * H s ^ 2 ≤
      (∑ n ∈ range N, (∑ d ∈ s, F d (n*k+1))^2) + z * H s ^ 2 := by
    rw [count_eq_card_filter_range, ← nsmul_eq_mul, ← sum_const, sum_filter]
    have e : (z:ℝ) * H s ^ 2 = ∑ n ∈ range N, if n < z then H s ^ 2 else 0 := by
      rw [← sum_filter, show (range N).filter (· < z) = range z by ext; simp; omega,
        sum_const, card_range, nsmul_eq_mul]
    rw [e, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    by_cases h : n < z
    · rw [if_pos h]; split <;> nlinarith [sq_nonneg (∑ d ∈ s, F d (n*k+1))]
    rw [if_neg h, add_zero]
    split
    · next hp =>
        have he : z < n*k+1 := by have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hk); omega
        exact le_of_eq (congrArg (· ^ 2) (sum_congr rfl (fun d hd ↦ (large hp he hd).symm)))
    exact sq_nonneg _
  have ht : (z:ℝ) * H s ^ 2 ≤ N := by
    apply le_trans _ hz3
    rw [show (z:ℝ)^3 = z * (z:ℝ)^2 by ring]
    have : 0 ≤ H s := by linarith
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < H s by linarith)
  change (count p N : ℝ) * H s * H s ≤ 3 * N * H s
  rw [mul_assoc, ← sq]
  have hm := moment N k z
  change _ ≤ (N:ℝ) * H s + _ at hm
  nlinarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) N)]

private lemma cover {α β : Type} [Nonempty β] (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (p : β → α) (hg : ∀ b ∈ t, 0 ≤ g b)
    (h : ∀ a ∈ s, ∃ b ∈ t, p b = a ∧ f a ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  choose! u hu he hf using h
  have hi : Set.InjOn u s := by
    intro a ha b hb hab
    rw [← he a ha, hab, he b hb]
  apply (sum_le_sum hf).trans
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hu) (fun b hb _ ↦ hg b hb)

private def Q (z : ℕ) : ℝ := ∑ i ∈ Icc 1 z, ((i:ℝ)⁻¹)^2

private lemma Qle (z : ℕ) : Q z ≤ 2 := by
  suffices Q z ≤ 2 - 2 / ((z:ℝ)+1) by linarith [show 0 ≤ 2 / ((z:ℝ)+1) by positivity]
  induction z with
  | zero => norm_num [Q]
  | succ z ih =>
    have he : Q (z+1) = Q z + (((z:ℝ)+1)⁻¹)^2 := by
      unfold Q
      rw [show Icc 1 (z+1) = insert (z+1) (Icc 1 z) by ext; simp; omega,
        sum_insert (by simp)]
      push_cast
      ring
    rw [he, Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    linarith

private lemma dyad (r : ℕ) : (r:ℝ) ≤ 2 * H (Icc 1 (2^r)) := by
  induction r with
  | zero => norm_num [H]
  | succ r ih =>
    let a : ℕ := 2^r
    have ha : 0 < a := by unfold a; positivity
    have he : Icc 1 (2^(r+1)) = Icc 1 a ∪ Icc (a+1) (2*a) := by
      rw [pow_succ', ← show a = 2^r from rfl]
      ext; simp; omega
    have hb : (1:ℝ)/2 ≤ H (Icc (a+1) (2*a)) := by
      have h := sum_le_sum (s := Icc (a+1) (2*a)) (f := fun _ ↦ ((2:ℝ)*a)⁻¹)
        (g := fun i : ℕ ↦ (i:ℝ)⁻¹) (fun i hi ↦ by
          obtain ⟨h1,h2⟩ := mem_Icc.mp hi
          simpa only [one_div] using one_div_le_one_div_of_le (by exact_mod_cast (show 0 < i by omega) : (0:ℝ) < i)
            (by exact_mod_cast h2 : (i:ℝ) ≤ 2*a))
      rw [sum_const, Nat.card_Icc, show 2*a+1-(a+1) = a by omega, nsmul_eq_mul] at h
      apply le_trans _ h
      field_simp
      exact le_rfl
    unfold H at *
    rw [he, sum_union (by rw [Finset.disjoint_left]; simp; omega), Nat.cast_succ]
    change (r:ℝ) ≤ 2 * ∑ d ∈ Icc 1 a, (d:ℝ)⁻¹ at ih
    linarith

-- Write n = b² g d with g dividing k and d squarefree and coprime to k.
private lemma lower (r k : ℕ) (hk : 0 < k) :
    (r:ℝ) ≤ 4 * H k.divisors * H (good (2^r) k) := by
  let z : ℕ := 2^r
  have h : H (Icc 1 z) ≤ Q z * (H k.divisors * H (good z k)) := by
    unfold H Q
    have hcov := cover (Icc 1 z) ((Icc 1 z) ×ˢ (k.divisors ×ˢ good z k))
      (fun n : ℕ ↦ (n:ℝ)⁻¹) (fun x : ℕ × ℕ × ℕ ↦ ((x.1:ℝ)⁻¹)^2 *
        ((x.2.1:ℝ)⁻¹ * (x.2.2:ℝ)⁻¹)) (fun x ↦ x.1^2 * (x.2.1 * x.2.2))
        (fun _ _ ↦ by positivity)
    refine (hcov ?_).trans (le_of_eq (by simp only [sum_product, ← sum_mul, ← mul_sum]))
    intro n hn
    obtain ⟨hn,hz⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := sq_mul_squarefree_of_pos hn
    let g := Nat.gcd a k
    have hg : g ∣ a := Nat.gcd_dvd_left _ _
    obtain ⟨d,hd⟩ := hg
    have hd' : 0 < d := Nat.pos_of_dvd_of_pos (show d ∣ a from ⟨g, by rw [hd,mul_comm]⟩) ha
    have hgd : Coprime g d := coprime_of_squarefree_mul (hd ▸ hs : Squarefree (g*d))
    have hc : Coprime d k := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpk
      have hpg : p ∣ g := Nat.dvd_gcd (hd.symm ▸ dvd_mul_of_dvd_right hpd g) hpk
      exact hp.not_dvd_one (hgd.gcd_eq_one ▸ Nat.dvd_gcd hpg hpd)
    rw [hd] at he hs
    have hbz : b ≤ z := (Nat.le_of_dvd hn (show b ∣ n by rw [← he, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hz
    have hdz : d ≤ z := (Nat.le_of_dvd hn (show d ∣ n by rw [← he]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).trans hz
    refine ⟨(b,g,d), mem_product.mpr ⟨mem_Icc.mpr ⟨hb,hbz⟩, mem_product.mpr
      ⟨mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hk.ne'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd',hdz⟩,hs.of_mul_right,hc⟩⟩⟩, he, ?_⟩
    simp [← he, inv_pow, mul_assoc, mul_left_comm, mul_comm]
  have hh : 0 ≤ H k.divisors * H (good z k) := by unfold H; positivity
  have ht := dyad r
  change (r:ℝ) ≤ 2 * H (Icc 1 z) at ht
  change (r:ℝ) ≤ 4 * H k.divisors * H (good z k)
  linarith [mul_le_mul_of_nonneg_right (Qle z) hh]

-- Each divisor d occurs at most K/d times, so its average contribution is at most 1/d².
private lemma average (K : ℕ) : ∑ k ∈ range K, H k.divisors ≤ 2 * (K:ℝ) := by
  have eq (k : ℕ) (hk : k ∈ range K) : H k.divisors =
      ∑ d ∈ Icc 1 K, if d ∈ k.divisors then (d:ℝ)⁻¹ else 0 := by
    rw [← sum_filter, show (Icc 1 K).filter (· ∈ k.divisors) = k.divisors by
      ext d
      rw [mem_filter, and_iff_right_iff_imp]
      intro hd
      exact mem_Icc.mpr ⟨pos_of_mem_divisors hd,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_divisors.mp hd).2) (mem_divisors.mp hd).1).trans (mem_range.mp hk).le⟩]
    rfl
  rw [sum_congr rfl eq, sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Qle K) (Nat.cast_nonneg K))
  unfold Q
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have hp : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  have h := cover ((range K).filter fun k ↦ d ∈ k.divisors) (Icc 1 (K/d))
    (fun _ ↦ (d:ℝ)⁻¹) (fun _ ↦ (d:ℝ)⁻¹) (fun m ↦ d*m)
    (fun _ _ ↦ by positivity) (by
      intro k hk
      obtain ⟨hk,hd⟩ := mem_filter.mp hk
      obtain ⟨⟨m,hm⟩,hn⟩ := mem_divisors.mp hd
      subst k
      exact ⟨m, mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by intro e; simp [e] at hn),
        (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact (mem_range.mp hk).le)⟩,rfl,le_rfl⟩)
  apply h.trans
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have ht : ((K/d:ℕ):ℝ) * d ≤ K := by exact_mod_cast Nat.div_mul_le_self K d
  calc
    _ = ((K/d:ℕ):ℝ) * d * ((d:ℝ)⁻¹)^2 := by field_simp
    _ ≤ _ := by rw [mul_comm _ (K:ℝ)]; gcongr

private lemma total (N r K : ℕ) (hN : (2^r)^8 ≤ N) :
    (∑ k ∈ range K, count (fun n ↦ (n*k+1).Prime) N) * r ≤ 24 * K * N := by
  have h : ∀ k ∈ range K, (count (fun n ↦ (n*k+1).Prime) N : ℝ) * r ≤
      H k.divisors * (12 * N) := by
    intro k _
    by_cases hk : k = 0
    · subst k; simp [H, count_eq_card_filter_range]
    have hh : 0 ≤ H k.divisors := by unfold H; positivity
    apply (mul_le_mul_of_nonneg_left (lower r k (Nat.pos_of_ne_zero hk))
      (Nat.cast_nonneg _)).trans
    have hb := bound N k (2^r) (show 0 < (2:ℕ)^r by positivity) hN
    linarith [mul_le_mul_of_nonneg_left hb hh]
  have ht := sum_le_sum h
  rw [← sum_mul, ← sum_mul] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_right (average K) (by positivity))
  rw [show (2:ℝ) * K * (12 * N) = 24 * K * (N:ℝ) by ring] at hu
  exact_mod_cast hu

end LinearBound

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R2_H2_R1.H1 := by
  intro M
  let C := 8 * (24*M+1)
  refine ⟨C, by unfold C; positivity, 256, ?_⟩
  intro N hn
  let L := Nat.log 2 N
  let r := L / 8
  let K := L / C
  have hr : 0 < r := by
    have hl : 8 ≤ L := Nat.le_log_of_pow_le (by decide) hn
    unfold r
    omega
  have hN : (2^r)^8 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self L 8)).trans
      (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
  have hK : M * (24*K) ≤ r := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    have h := Nat.div_mul_le_self L C
    change K * (8 * (24*M+1)) ≤ L at h
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left M (LinearBound.total N r K hN)).trans
  rw [← Nat.mul_assoc, Nat.mul_comm N]
  exact Nat.mul_le_mul_right N hK

end
