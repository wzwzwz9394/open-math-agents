import OMAReductions.R_OeisA92243_conjecture4_R1_H2_R2

-- Reduction OeisA92243.conjecture4.R1.H2.R2.H2.R1 of step OeisA92243.conjecture4.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA92243_conjecture4_R1_H2_R2_H2_R1

open Nat Finset

/-- Positive second moment along arbitrarily late groups of short intervals. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧ a ≤
    ∑ m ∈ Ico n (n+n), ∑ k ∈ Ico (4^m) (2*4^m),
      (∑ t ∈ Icc (k+1) (k+4^m/n),
        (((OeisA92243.primeGap t : ℤ) - OeisA92243.primeGap (t-1)).sign : ℝ))^2 / ((4^m:ℕ):ℝ)^2

/-- A uniform upper bound on the corresponding fourth moment. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n →
    ∑ m ∈ Ico n (n+n), ∑ k ∈ Ico (4^m) (2*4^m),
      (∑ t ∈ Icc (k+1) (k+4^m/n),
        (((OeisA92243.primeGap t : ℤ) - OeisA92243.primeGap (t-1)).sign : ℝ))^4 / ((4^m:ℕ):ℝ)^3 ≤ b

lemma step_control (S : ℕ → ℝ) (hs : ∀ j, 1 ≤ j → |S (j+1) - S j| ≤ 1)
    (k r : ℕ) (hk : 1 ≤ k) : |S (k+r) - S k| ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith [abs_sub_le (S (k+r+1)) (S (k+r)) (S k), hs (k+r) (by omega)]

lemma scale_control (S : ℕ → ℝ) (hs : ∀ j, 1 ≤ j → |S (j+1) - S j| ≤ 1)
    (k r : ℕ) (hk : 2 ≤ k) (hr : r < 4) :
    (|S (4*k+r)|+6) / ((4*k+r : ℕ) * Real.sqrt (4*k+r : ℕ)) ≤
      (3/16)*((|S k|+6) / ((k:ℝ)*Real.sqrt k)) +
      (1/8)*(|S (4*k) - S k| / ((k:ℝ)*Real.sqrt k)) := by
  have kp : 0 < (k:ℝ) := by positivity
  have a : (r:ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
  have b : |S (4*k+r)| + 6 ≤ 3/2*(|S k|+6)+|S (4*k)-S k| := by
    linarith [abs_sub_le (S (4*k+r)) (S (4*k)) (S k), abs_nonneg (S k),
      step_control S hs (4*k) r (by omega), abs_sub_abs_le_abs_sub (S (4*k+r)) (S k)]
  have t : 2*Real.sqrt k ≤ Real.sqrt (4*k+r : ℕ) := by
    rw [show (2:ℝ) = Real.sqrt 4 by norm_num]
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have h : 8*((k:ℝ)*Real.sqrt k) ≤ ((4*k+r:ℕ):ℝ)*Real.sqrt (4*k+r:ℕ) := by
    rw [show 8*((k:ℝ)*Real.sqrt k) = (4*k)*(2*Real.sqrt k) by ring]
    apply mul_le_mul _ t (by positivity) (by positivity)
    push_cast
    linarith
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h) ?_
  refine le_trans (div_le_div_of_nonneg_right b (by positivity)) ?_
  exact le_of_eq (by ring)


lemma fourfold (u : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Ico 8 (4*n), u k = ∑ j ∈ Ico 2 n, ∑ r ∈ range 4, u (4*j+r) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ← ih, ← sum_Ico_consecutive u
      (show 8 ≤ 4*n by omega) (show 4*n ≤ 4*(n+1) by omega)]
    congr 1
    rw [sum_Ico_eq_sum_range]
    rw [show 4*(n+1)-4*n = 4 by omega]

lemma prefix_bound (S : ℕ → ℝ) (hs : ∀ j, 1 ≤ j → |S (j+1) - S j| ≤ 1)
    (C : ℝ) (hw : ∀ n, ∑ k ∈ Icc 2 n, |S (4*k) - S k| / ((k:ℝ)*Real.sqrt k) ≤ C) :
    ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Ico 2 n, (|S k|+6) / ((k:ℝ)*Real.sqrt k) ≤ B := by
  let u := fun k : ℕ => (|S k|+6) / ((k:ℝ)*Real.sqrt k)
  let v := fun k : ℕ => |S (4*k) - S k| / ((k:ℝ)*Real.sqrt k)
  refine ⟨4*(∑ k ∈ Ico 2 8, u k) + 2*C, ?_⟩
  intro n hn
  have hstep : ∀ k ∈ Ico 2 n, ∑ r ∈ range 4, u (4*k+r) ≤
      (3/4)*u k + (1/2)*v k := by
    intro k hk
    calc
      _ ≤ ∑ _r ∈ range 4, ((3/16)*u k + (1/8)*v k) := by
        apply sum_le_sum
        intro r hr
        exact scale_control S hs k r (mem_Ico.mp hk).1 (mem_range.mp hr)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num; ring
  have hv : ∑ k ∈ Ico 2 n, v k ≤ C := by
    refine le_trans ?_ (hw n)
    apply sum_le_sum_of_subset_of_nonneg
    · exact Ico_subset_Icc_self
    · intro k _ _
      exact div_nonneg (abs_nonneg _) (by positivity)
  have htop : ∑ k ∈ Ico 2 n, u k ≤ ∑ k ∈ Ico 2 (4*n), u k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k _ _
      dsimp [u]
      positivity
  rw [← sum_Ico_consecutive u (show 2 ≤ 8 by decide) (show 8 ≤ 4*n by omega),
    fourfold u n hn] at htop
  have hh := sum_le_sum hstep
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  change ∑ k ∈ Ico 2 n, u k ≤ _
  linarith


lemma score_diff (s : ℕ → ℝ) (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ t ∈ Icc 2 n, s t) - ∑ t ∈ Icc 2 k, s t = ∑ t ∈ Icc (k+1) n, s t := by
  have hc (j l : ℕ) : Icc j l = Ico j (l+1) := by
    ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [hc, hc, hc, sub_eq_iff_eq_add, add_comm (∑ t ∈ Ico (k+1) (n+1), s t)]
  exact (sum_Ico_consecutive s (show 2 ≤ k+1 by omega) (show k+1 ≤ n+1 by omega)).symm

lemma score_unit (s : ℕ → ℝ) (hs : ∀ k, |s k| ≤ 1)
    (j : ℕ) (hj : 1 ≤ j) :
    |(∑ t ∈ Icc 2 (j+1), s t) - ∑ t ∈ Icc 2 j, s t| ≤ 1 := by
  rw [score_diff s j (j+1) hj (by omega), Icc_self, sum_singleton]
  exact hs _

lemma sign_unit (z : ℤ) : |(z.sign : ℝ)| ≤ 1 := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · subst z; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

lemma short_cost (S : ℕ → ℝ) (N h : ℕ) (hN : 2 ≤ N) (hh : h ≤ N) :
    ∑ k ∈ Ico N (2*N), |S (k+h) - S k| ≤
      16*((N:ℝ)*Real.sqrt N)*(∑ k ∈ Ico N (4*N), (|S k|+6)/((k:ℝ)*Real.sqrt k)) := by
  let u := fun k : ℕ => (|S k|+6)/((k:ℝ)*Real.sqrt k)
  have portion (a b : ℕ) (ha : N ≤ a) (hb : b ≤ 4*N) :
      ∑ k ∈ Ico a b, |S k| ≤
        8*((N:ℝ)*Real.sqrt N)*(∑ k ∈ Ico N (4*N), u k) := by
    calc
      _ ≤ ∑ k ∈ Ico N (4*N), |S k| := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [mem_Ico] at hk ⊢; omega
        · exact fun k _ _ => abs_nonneg _
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro k hk
        obtain ⟨kn,kn'⟩ := mem_Ico.mp hk
        have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
        have h' : (k:ℝ) ≤ 4*N := by exact_mod_cast kn'.le
        have t : Real.sqrt k ≤ 2 * Real.sqrt N := by
          rw [show (2:ℝ) = Real.sqrt 4 by norm_num, ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt h'
        have e : (k:ℝ)*Real.sqrt k ≤ 8*(N*Real.sqrt N) := by
          rw [show 8*((N:ℝ)*Real.sqrt N) = (4*N)*(2*Real.sqrt N) by ring]
          exact mul_le_mul h' t (by positivity) (by positivity)
        calc
          _ ≤ |S k| + 6 := by linarith
          _ = (k:ℝ)*Real.sqrt k * u k := by
            dsimp [u]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right e (by dsimp [u]; positivity)
  calc
    _ ≤ ∑ k ∈ Ico N (2*N), (|S (k+h)| + |S k|) :=
      sum_le_sum (fun k _ => abs_sub _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_Ico_add' (fun k => |S k|)]
      have a := portion (N+h) (2*N+h) (by omega) (by omega)
      have b := portion N (2*N) (by omega) (by omega)
      dsimp [u] at a b
      linarith


lemma moment_cut (x N L : ℝ) (hn : 0 < N) (hl : 0 < L) :
    x^2 / N^2 ≤ L*(|x|/(N * Real.sqrt N)) + (1/L^2)*(x^4/N^3) := by
  have eqsq := Real.sq_sqrt hn.le
  have hp : 0 < Real.sqrt N := by positivity
  rcases le_total |x| (L*Real.sqrt N) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ = |x| * |x| / N^2 := by rw [← pow_two, sq_abs]
      _ ≤ L * Real.sqrt N * |x| / N^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg x)) (by positivity)
      _ = _ := by field_simp; nlinarith [congrArg (fun z => z*|x|) eqsq]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have t := pow_le_pow_left₀ (by positivity : 0 ≤ L * Real.sqrt N) h 2
    rw [mul_pow, sq_abs, eqsq] at t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right t (sq_nonneg x)]

lemma scale_moment (S : ℕ → ℝ) (N h : ℕ) (hN : 2 ≤ N) (hh : h ≤ N)
    (L : ℝ) (hl : 0 < L) :
    ∑ k ∈ Ico N (2*N), (S (k+h) - S k)^2 / (N:ℝ)^2 ≤
      (16*L)*(∑ k ∈ Ico N (4*N), (|S k|+6)/((k:ℝ)*Real.sqrt k)) +
      (1/L^2)*(∑ k ∈ Ico N (2*N), (S (k+h) - S k)^4 / (N:ℝ)^3) := by
  have np : 0 < (N:ℝ) := by positivity
  have t := sum_le_sum (s := Ico N (2*N))
    (fun k _ => moment_cut (S (k+h) - S k) (N:ℝ) L np hl)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at t
  refine t.trans (add_le_add_left ?_ _)
  rw [← sum_div]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (short_cost S N h hN hh) (by positivity)) hl.le)
  exact le_of_eq (by field_simp)

lemma concatenate (u : ℕ → ℝ) (n l : ℕ) :
    ∑ m ∈ Ico n (n+l), ∑ k ∈ Ico (4^m) (4*(4^m)), u k =
    ∑ k ∈ Ico (4^n) (4^(n+l)), u k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega), ih,
        pow_succ, mul_comm (4^(n+l)) 4]
    exact sum_Ico_consecutive u
      (Nat.pow_le_pow_right (by decide) (by omega))
      (by omega)

lemma tail_limit (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (B : ℝ) (hb : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Ico 2 n, u k ≤ B)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ n : ℕ, j ≤ n →
      ∑ k ∈ Ico (4^n) (4^(n+n)), u k < δ := by
  let s : Set ℝ := {x | ∃ m : ℕ, 2 ≤ m ∧ x = ∑ k ∈ Ico 2 m, u k}
  have hs : s.Nonempty := ⟨_, 2, le_rfl, rfl⟩
  have bd : BddAbove s := by
    refine ⟨B, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hb m hm
  obtain ⟨x, ⟨m, hm, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup hs (show sSup s - δ < sSup s by linarith)
  refine ⟨m, by omega, ?_⟩
  intro n hn
  have hmn : m ≤ 4^n := calc
    m ≤ n := hn
    _ ≤ 2^n := (Nat.lt_two_pow_self).le
    _ ≤ 4^n := Nat.pow_le_pow_left (by decide) _
  have hnn : (4:ℕ)^n ≤ 4^(n+n) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : ∑ k ∈ Ico 2 (4^(n+n)), u k ≤ sSup s :=
    le_csSup bd ⟨4^(n+n), by omega, rfl⟩
  have a : ∑ k ∈ Ico 2 m, u k ≤ ∑ k ∈ Ico 2 (4^n), u k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_Ico] at hk ⊢; omega
    · exact fun k _ _ => hu _
  rw [← sum_Ico_consecutive u (show 2 ≤ 4^n by omega) hnn] at b
  linarith

lemma group_moment (S : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hl : 0 < L) :
    ∑ m ∈ Ico n (n+n), ∑ k ∈ Ico (4^m) (2*4^m),
      (S (k+4^m/n) - S k)^2 / ((4^m:ℕ):ℝ)^2 ≤
    (16*L)*(∑ k ∈ Ico (4^n) (4^(n+n)), (|S k|+6)/((k:ℝ)*Real.sqrt k)) +
    (1/L^2)*(∑ m ∈ Ico n (n+n), ∑ k ∈ Ico (4^m) (2*4^m),
      (S (k+4^m/n) - S k)^4 / ((4^m:ℕ):ℝ)^3) := by
  let u := fun k : ℕ => (|S k|+6)/((k:ℝ)*Real.sqrt k)
  rw [← concatenate u n n, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hm' : 1 ≤ m := le_trans hn (mem_Ico.mp hm).1
  have b : 2 ≤ (4:ℕ)^m :=
    le_trans (by norm_num : 2 ≤ (4:ℕ)^1) (Nat.pow_le_pow_right (by decide) hm')
  exact scale_moment S _ _ b (Nat.div_le_self _ _) L hl

lemma exclude_bound (S : ℕ → ℝ) (hs : ∀ j, 1 ≤ j → |S (j+1) - S j| ≤ 1)
    (ha : ∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧ a ≤
      ∑ m ∈ Ico n (n+n), ∑ k ∈ Ico (4^m) (2*4^m),
      (S (k+4^m/n) - S k)^2 / ((4^m:ℕ):ℝ)^2)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Ico n (n+n), ∑ k ∈ Ico (4^m) (2*4^m),
      (S (k+4^m/n) - S k)^4 / ((4^m:ℕ):ℝ)^3 ≤ b)
    (C : ℝ) (hw : ∀ n, ∑ k ∈ Icc 2 n, |S (4*k) - S k| / ((k:ℝ)*Real.sqrt k) ≤ C) :
    False := by
  obtain ⟨a, ap, low⟩ := ha
  obtain ⟨b, bp, high⟩ := hb
  obtain ⟨B, hB⟩ := prefix_bound S hs C hw
  let L := 1+2*b/a
  have lp : 0 < L := by dsimp [L]; positivity
  have hb' : 1 / L^2 * b < a / 2 := by
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have eq : L*a = a+2*b := by dsimp [L]; field_simp
    have ge : 1 ≤ L := by dsimp [L]; linarith [show 0 < 2*b/a by positivity]
    nlinarith [mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) ap.le]
  let u := fun k : ℕ => (|S k|+6)/((k:ℝ)*Real.sqrt k)
  obtain ⟨j, hj, htail⟩ := tail_limit u (fun k => by dsimp [u]; positivity) B hB
    (a / 2 / (16*L)) (by positivity)
  obtain ⟨n, hn, en⟩ := low j
  have np := le_trans hj hn
  have et := (lt_div_iff₀' (show 0 < 16*L by positivity)).mp (htail n hn)
  have eu := mul_le_mul_of_nonneg_left (high n np) (show 0 ≤ 1/L^2 by positivity)
  have es := group_moment S n np L lp
  dsimp [u] at et
  linarith only [et, eu, es, en, hb']

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture4_R1_H2_R2.H2 := by
  intro ha hb C
  by_contra! hw
  let s := fun t : ℕ => (((OeisA92243.primeGap t : ℤ) - OeisA92243.primeGap (t-1)).sign : ℝ)
  let S := fun n : ℕ => ∑ t ∈ Icc 2 n, s t
  have hs : ∀ j, 1 ≤ j → |S (j+1) - S j| ≤ 1 :=
    score_unit s (fun _ => sign_unit _)
  have sub (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
      S n - S k = ∑ t ∈ Icc (k+1) n, s t := score_diff s k n hk hkn
  have off (m n k : ℕ) (hk : k ∈ Ico (4^m) (2*4^m)) :
      S (k+4^m/n) - S k = ∑ t ∈ Icc (k+1) (k+4^m/n), s t :=
    sub k _ (le_trans (show 1 ≤ (4:ℕ)^m by exact Nat.one_le_pow _ _ (by decide)) (mem_Ico.mp hk).1)
      (Nat.le_add_right _ _)
  apply exclude_bound S hs _ _ C
  · intro n
    refine le_trans (le_of_eq ?_) (hw n)
    apply sum_congr rfl
    intro k hk
    rw [sub k (4*k) (by have h := (mem_Icc.mp hk).1; omega) (by omega)]
  · obtain ⟨a, ap, low⟩ := ha
    refine ⟨a, ap, ?_⟩
    intro j
    obtain ⟨n, hn, en⟩ := low j
    refine ⟨n, hn, en.trans_eq ?_⟩
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro k hk
    rw [off m n k hk]
  · obtain ⟨b, bp, high⟩ := hb
    refine ⟨b, bp, ?_⟩
    intro n hn
    refine le_trans (le_of_eq ?_) (high n hn)
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro k hk
    rw [off m n k hk]

end OMA.R_OeisA92243_conjecture4_R1_H2_R2_H2_R1
