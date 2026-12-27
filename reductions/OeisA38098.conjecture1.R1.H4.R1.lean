import OMAReductions.R_OeisA38098_conjecture1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cubic prime densities on the remaining finite interval

For 141 ≤ n < 10⁷ we derive the strict density comparison from four explicit
estimates for prime counting. For smaller cubes the logarithmic-integral
comparison only needs a lower estimate at the left endpoint and a sign at the
right endpoint. For n ≥ 4,640,000 a short-interval upper estimate is compared to
a three-term lower estimate for the density at the left endpoint.

The analytic estimates are hypotheses. The five numerical bands for the
short-interval comparison are certified by exact rational arithmetic.

Büthe, An analytic method for bounding ψ(x), Theorem 2.
https://doi.org/10.1090/mcom/3264
Johnston, Improving bounds on prime counting functions by partial verification
of the Riemann hypothesis. https://arxiv.org/abs/2109.02249
Dusart, Estimates of the kth prime under the Riemann hypothesis, Lemma 2.2.
https://doi.org/10.1007/s11139-017-9984-4
Dusart, Explicit estimates of some functions over primes, Corollary 5.2.
https://doi.org/10.1007/s11139-016-9839-4
Lee, The error in the prime number theorem in short intervals, Theorem 1.1
under the Riemann hypothesis. https://arxiv.org/abs/2403.11814

Credit: @rongou
-/

namespace OMA.R_OeisA38098_conjecture1_R1_H4_R1
open Real

/-- Büthe's one-sided bounds, weakened on the indicated range. -/
def H1 : Prop := ∀ x : ℕ, 141^3 ≤ x → x ≤ 10^19 →
    Real.logIntegral x - 2.31 * √(x:ℝ) / Real.log x ≤ (x.primeCounting:ℝ) ∧
    (x.primeCounting:ℝ) ≤ Real.logIntegral x

/-- The lower estimate is implied by Schoenfeld's error bound on this finite range.
The upper estimate is the finite-range sign assertion attributed to Dusart,
Lemma 2.2, by Axler, Integers 24 (2024), A34, Remark 7. It is an input here. -/
def H2 : Prop := ∀ x : ℕ, 10^19 ≤ x → x ≤ 10^20 →
    Real.logIntegral x - √(x:ℝ) * Real.log x / 25 ≤ (x.primeCounting:ℝ) ∧
    (x.primeCounting:ℝ) ≤ Real.logIntegral x

/-- The three-term lower bound for the prime-counting function, from Dusart. -/
def H3 : Prop := ∀ x : ℕ, 10^19 ≤ x → x ≤ 10^21 →
    let L := Real.log x
    1 / L + 1 / L^2 + 2 / L^3 ≤ (x.primeCounting:ℝ) / x

/-- An upper bound for primes in short intervals. Lee's Theorem 1.1, applied to
the Chebyshev psi function, yields this bound by assigning weight at least log x
to each prime in the interval. The constant 1.543 rounds his L upwards. -/
def H4 : Prop := ∀ x y : ℕ, 10^19 ≤ x → y ≤ 10^21 →
    let L := Real.log x
    let h := (y:ℝ) - x
    √(x:ℝ) * L ≤ h → h^4 ≤ (x:ℝ)^3 →
    (y.primeCounting:ℝ) - x.primeCounting ≤ h/L +
      √(x:ℝ) * (Real.log (h / (√(x:ℝ)*L)) / Real.pi + 1.543 + 1.022/L)

theorem log_upper {z : ℝ} (b k : ℕ) (hz : 0 < z) (hb : z ≤ b)
    (cert : b ^ 100 ≤ 2 ^ k) : log z ≤ k * 0.693148 / 100 := by
  have hb0 : (0 : ℝ) < b := hz.trans_le hb
  have h : (b : ℝ)^100 ≤ (2 : ℝ)^k := by exact_mod_cast cert
  have hlog := Real.log_le_log (pow_pos hb0 _) h
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num1 at hlog
  have htwo : Real.log 2 ≤ 0.693148 := by linarith [Real.log_two_lt_d9]
  have ku := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k)
  linarith [Real.log_le_log hz hb]

theorem cube_root (n : ℝ) (hn : 0 ≤ n) : √(n^3) = n * √n := by
  rw [show n^3=n^2*n by ring,Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq hn]

theorem large_band {n : ℝ} (a b d e k r j : ℕ)
    (lower : 4640000 ≤ n) (ha : (a:ℝ) ≤ n) (hb : n ≤ b)
    (lowS : d ^ 2 ≤ a) (hiS : b ≤ e ^ 2)
    (base : b ^ 100 ≤ 2 ^ k) (ratio : r ^ 100 ≤ 2 ^ j)
    (dist : (3.001:ℝ) * e ≤ r * 45)
    (numeric : (j * (0.693148:ℝ) / 100 / 3.14 + 1.543 + 1.022 / 45) <
      (3 * d) * (1 / (3 * (k * 0.693148 / 100))^2 +
                    2 / (3 * (k * 0.693148 / 100))^3)) :
    let x := n^3
    let h := (n+1)^3 - x
    let L := log x
    √x * (log (h / (√x * L)) / Real.pi + 1.543 + 1.022 / L) <
        h * (1 / L^2 + 2 / L^3) := by
  dsimp only
  let L := log (n^3)
  let h := (n+1)^3-n^3
  have hn : 0 < n := by linarith
  have sn := Real.sqrt_pos.mpr hn
  have sqn := Real.sq_sqrt hn.le
  have s3 := cube_root n hn.le
  have lbound : (45:ℝ) ≤ L := by
    have p : (2:ℝ)^22 ≤ n := by norm_num; linarith
    have q := Real.log_le_log (by positivity : (0:ℝ) < 2^22) p
    rw [Real.log_pow] at q
    dsimp [L]; rw [Real.log_pow]
    norm_num1 at q ⊢
    linarith [Real.log_two_gt_d9]
  have lu : L ≤ 3 * (k * 0.693148 / 100) := by
    dsimp [L]; rw [Real.log_pow]
    norm_num1
    linarith [log_upper b k hn hb base]
  have lp : 0 < L := by linarith
  have hpos : 0 < h := by dsimp [h]; nlinarith [sq_nonneg n]
  have hslo : (d:ℝ) ≤ √n := by
    apply Real.le_sqrt_of_sq_le
    exact (show (d:ℝ)^2 ≤ a by exact_mod_cast lowS).trans ha
  have hshi : √n ≤ (e:ℝ) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨Nat.cast_nonneg _, hb.trans (by exact_mod_cast hiS)⟩
  have hhi : h ≤ 3.001 * n^2 := by
    have q := mul_nonneg (sub_nonneg.mpr lower) hn.le
    dsimp [h]; nlinarith
  have hlo : 3 * n^2 ≤ h := by dsimp [h]; nlinarith
  have hfac : n^2 = (n * √n) * √n := by nlinarith [congrArg (n * ·) sqn]
  have rq : h / (√(n^3) * L) ≤ r := by
    rw [s3,div_le_iff₀ (by positivity)]
    have s : 3.001 * √n ≤ (r:ℝ) * L := calc
      _ ≤ 3.001 * (e:ℝ) := by gcongr
      _ ≤ r * 45 := dist
      _ ≤ r * L := by gcongr
    calc
      h ≤ 3.001 * n^2 := hhi
      _ = (n * √n) * (3.001 * √n) := by rw [hfac];ring
      _ ≤ (n * √n) * (r * L) := by gcongr
      _ = _ := by ring
  have rp : 0 < h / (√(n^3) * L) := by positivity
  have gv := log_upper r j rp rq ratio
  let f := 1 / L^2 + 2 / L^3
  have fpos : 0 ≤ f := by dsimp [f]; positivity
  have estimate : log (h / (√(n^3) * L)) / Real.pi + 1.543 + 1.022 / L <
      3 * (d:ℝ) * f := calc
    _ ≤ (j * (0.693148:ℝ) / 100) / 3.14 + 1.543 + 1.022 / 45 := by
      have piL : (3.14:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
      gcongr
    _ < _ := numeric
    _ ≤ 3 * (d:ℝ) * f := by dsimp [f]; gcongr
  change √(n^3) * _ < h * f
  rw [s3] at *
  calc
    _ < (n * √n) * (3 * d * f) := mul_lt_mul_of_pos_left estimate (by positivity)
    _ ≤ (n * √n) * (3 * √n * f) := by gcongr
    _ = (3 * n^2) * f := by rw [hfac]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo fpos

theorem large_margin {n : ℕ} (hn : 4640000 ≤ n) (he : n ≤ 10000000) :
    let N : ℝ := n
    let x := N ^ 3
    let h := (N+1)^3 - x
    let L := log x
    √x * (log (h / (√x * L)) / Real.pi + 1.543 + 1.022 / L) <
        h * (1 / L^2 + 2 / L^3) := by
  have hbase : (4640000:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hi0 : n ≤ 4700000
  · apply large_band 4640000 4700000 2154 2168 2217 145 718 hbase
    · exact_mod_cast (by omega : 4640000 ≤ n)
    · exact_mod_cast (by omega : n ≤ 4700000)
    all_goals first | decide +kernel | norm_num1
  by_cases hi1 : n ≤ 4900000
  · apply large_band 4700000 4900000 2167 2214 2223 148 721 hbase
    · exact_mod_cast (by omega : 4700000 ≤ n)
    · exact_mod_cast (by omega : n ≤ 4900000)
    all_goals first | decide +kernel | norm_num1
  by_cases hi2 : n ≤ 5400000
  · apply large_band 4900000 5400000 2213 2324 2237 155 728 hbase
    · exact_mod_cast (by omega : 4900000 ≤ n)
    · exact_mod_cast (by omega : n ≤ 5400000)
    all_goals first | decide +kernel | norm_num1
  by_cases hi3 : n ≤ 6500000
  · apply large_band 5400000 6500000 2323 2550 2264 171 742 hbase
    · exact_mod_cast (by omega : 5400000 ≤ n)
    · exact_mod_cast (by omega : n ≤ 6500000)
    all_goals first | decide +kernel | norm_num1
  apply large_band 6500000 10000000 2549 3163 2326 211 773 hbase
  · exact_mod_cast (by omega : 6500000 ≤ n)
  · exact_mod_cast (by omega : n ≤ 10000000)
  all_goals first | decide +kernel | norm_num1


theorem ratio_one_side {x y P Q E : ℝ} (hx : 2 ≤ x) (hy : x < y)
    (lower : logIntegral x - E ≤ P) (upper : Q ≤ logIntegral y)
    (gap : E < (1-x/y) * (logIntegral x - x / log x)) : Q / y < P / x := by
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  have hsub := OMA.R_OeisA38098_conjecture1_R1.logIntegral_sub_le hx hy.le
  let A := logIntegral x - x / log x
  have ux : x / log x + A - E ≤ P := by dsimp [A]; linarith
  have uy : Q ≤ y / log x + A := by
    dsimp [A]
    rw [sub_div] at hsub
    linarith
  have gm : y*E < (y-x)*A := by
    have h := mul_lt_mul_of_pos_left gap ypos
    change y*E < y*((1-x/y)*A) at h
    convert h using 1 <;> field_simp <;> ring
  rw [div_lt_div_iff₀ ypos xpos]
  calc
    _ ≤ (y / log x + A) * x := mul_le_mul_of_nonneg_right uy xpos.le
    _ < (x / log x + A - E) * y := by linear_combination gm
    _ ≤ _ := mul_le_mul_of_nonneg_right ux ypos.le

theorem small_margin {n E : ℝ} (hn : 141 ≤ n)
    (hx : (141:ℝ)^3 ≤ n^3) (hu : log (n^3) ≤ 47)
    (err : E < 2.9 * n^2 / log (n^3)^2) :
    E < (1-n^3/(n+1)^3) * (logIntegral (n^3) - n^3 / log (n^3)) := by
  let L := log (n^3)
  have np : 0 < n := by linarith
  have xpos : 2 ≤ n^3 := by linarith
  have lp : 0 < L := log_pos (by linarith)
  have lhi : L^2 ≤ 47^2 := by
    exact pow_le_pow_left₀ lp.le hu 2
  have li : 0.99 * n^3 / L^2 ≤ logIntegral (n^3) - n^3 / L := calc
    _ ≤ (n^3-2)/L^2 - 2.886 := by
      rw [le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos lp),add_mul,div_mul_cancel₀ _ (sq_pos_of_pos lp).ne']
      linarith
    _ ≤ _ := OMA.R_OeisA38098_conjecture1_R1.logIntegral_sub_ge xpos
  have bern : 2.93 / n ≤ 1 - n^3/(n+1)^3 := by
    have k : 3 / (n+3) ≤ 1 - n^3/(n+1)^3 := by
      rw [le_sub_iff_add_le]
      field_simp [show n+3 ≠ 0 by linarith,show n+1 ≠ 0 by linarith]
      nlinarith [sq_nonneg n,show 0 ≤ n^3 by positivity]
    apply le_trans _ k
    rw [div_le_div_iff₀ np (by linarith)]
    linarith
  have p : 0 ≤ 0.99 * n^3 / L^2 := by positivity
  calc
    E < 2.9 * n^2 / L^2 := err
    _ ≤ 2.93 / n * (0.99 * n^3 / L^2) := by
      field_simp [np.ne',lp.ne']
      nlinarith [show 0 ≤ n^3 by positivity]
    _ ≤ _ := mul_le_mul bern li p ((div_nonneg (by norm_num) np.le).trans bern)

theorem lower_range (h1 : H1) (h2 : H2) (n : ℕ) (hn0 : 141 ≤ n) (hn : n < 4640000) :
    (Nat.primeCounting ((n+1)^3):ℝ) / ((n:ℝ)+1)^3 < (Nat.primeCounting (n^3):ℝ) / (n:ℝ)^3 := by
  let N : ℝ := n
  let L := log (N^3)
  have hx := Nat.pow_le_pow_left hn0 3
  have nlo : 141 ≤ N := by dsimp [N]; exact_mod_cast hn0
  have np : 0 < N := by linarith
  have xlo : (141:ℝ)^3 ≤ N^3 := by dsimp [N]; exact_mod_cast hx
  have xp : 2 ≤ N^3 := by linarith
  have yx : N^3 < (N+1)^3 := by gcongr <;> linarith
  have lp : 0 < L := log_pos (by linarith)
  have lu : L ≤ 47 := by
    have bound := log_upper 4640000 2250 np (by dsimp [N]; exact_mod_cast hn.le) (by decide +kernel)
    dsimp [L]; rw [Real.log_pow]; norm_num1 at bound ⊢; linarith
  have endN : (n+1)^3 ≤ 10^20 := by
    exact (Nat.pow_le_pow_left (by omega : n+1 ≤ 4640000) 3).trans (by decide)
  have order := Nat.pow_le_pow_left (Nat.le_succ n) 3
  have upper : (Nat.primeCounting ((n+1)^3):ℝ) ≤ Real.logIntegral ((N+1)^3) := by
    by_cases small : (n+1)^3 ≤ 10^19
    · simpa [N] using (h1 _ (hx.trans order) small).2
    · simpa [N] using (h2 _ (by omega) endN).2
  let E := if n^3 ≤ 10^19 then 2.31 * √(N^3)/L else √(N^3)*L/25
  have lower : Real.logIntegral (N^3) - E ≤ (Nat.primeCounting (n^3):ℝ) := by
    by_cases small : n^3 ≤ 10^19
    · simpa only [E,if_pos small,L,N,Nat.cast_pow] using (h1 _ hx small).1
    · simpa only [E,if_neg small,L,N,Nat.cast_pow] using (h2 _ (by omega) (order.trans endN)).1
  have factor : N^2 = (N * √N) * √N := by
    nlinarith [congrArg (N * ·) (Real.sq_sqrt np.le)]
  have sn := Real.sqrt_pos.mpr np
  have error : E < 2.9 * N^2 / L^2 := by
    by_cases small : n^3 ≤ 10^19
    · have log141 : log (141:ℝ) ≤ 4.95 := by
        have z := log_upper 141 714 (by norm_num : (0:ℝ)<141) le_rfl (by decide +kernel)
        norm_num1 at z ⊢
        linarith
      have logbase : 2 ≤ log (141:ℝ) := by
        have q := Real.log_le_log (by positivity : (0:ℝ)<2^7) (by norm_num : (2:ℝ)^7 ≤ 141)
        rw [Real.log_pow] at q
        norm_num1 at q
        linarith [Real.log_two_gt_d9]
      have initial : log (141:ℝ) / √141 < 2.9/(2.31*3) := by
        rw [div_lt_iff₀ (by positivity : (0:ℝ)<√141)]
        have lo : (11.87:ℝ) ≤ √141 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith
      have ant := OMA.R_OeisA38098_conjecture1_R1.log_div_sqrt_anti (by norm_num : (0:ℝ)<141) logbase nlo
      have bound : 2.31*L < 2.9*√N := by
        have z := (div_lt_iff₀ sn).mp (ant.trans_lt initial)
        dsimp [L]; rw [Real.log_pow]; norm_num1; linarith
      rw [show E = 2.31 * √(N^3) / L by exact if_pos small,cube_root N np.le,
        div_lt_div_iff₀ lp (sq_pos_of_pos lp)]
      calc
        _ = ((N*√N)*L) * (2.31*L) := by ring
        _ < ((N*√N)*L) * (2.9*√N) := mul_lt_mul_of_pos_left bound (by positivity)
        _ = _ := by rw [factor]; ring
    · have ng : 2150000 ≤ n := by
        by_contra! t
        have q := Nat.pow_le_pow_left (by omega : n ≤ 2150000) 3
        omega
      have nr : 2150000 ≤ N := by dsimp [N]; exact_mod_cast ng
      have snlo : 1460 ≤ √N := Real.le_sqrt_of_sq_le (by nlinarith)
      have u3 : L^3 ≤ 47^3 := pow_le_pow_left₀ lp.le lu 3
      rw [show E = √(N^3)*L/25 by exact if_neg small,cube_root N np.le,
        div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos lp)]
      calc
        _ = (N*√N)*L^3 := by ring
        _ < (N*√N)*(2.9*25*√N) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = _ := by rw [factor]; ring
  exact ratio_one_side xp yx lower upper (small_margin nlo xlo lu error)

theorem higher_range (h3 : H3) (h4 : H4) (n : ℕ) (hn : 4640000 ≤ n) (hend : n < 10^7) :
    (Nat.primeCounting ((n+1)^3):ℝ) / ((n:ℝ)+1)^3 < (Nat.primeCounting (n^3):ℝ) / (n:ℝ)^3 := by
  let N : ℝ := n
  let X := N^3
  let Y := (N+1)^3
  let h := Y-X
  let L := log X
  let P : ℝ := Nat.primeCounting (n^3)
  let Q : ℝ := Nat.primeCounting ((n+1)^3)
  have low : 4640000 ≤ N := by dsimp [N]; exact_mod_cast hn
  have np : 0 < N := by linarith
  have xp : 0 < X := pow_pos np _
  have yp : 0 < Y := by dsimp [Y]; positivity
  have hp : 0 < h := by dsimp [h,Y,X]; nlinarith [sq_nonneg N]
  have nx : 10^19 ≤ n^3 := (by decide : 10^19 ≤ 4640000^3).trans (Nat.pow_le_pow_left hn 3)
  have ny : (n+1)^3 ≤ 10^21 := (Nat.pow_le_pow_left (by omega : n+1 ≤ 10^7) 3).trans (by decide)
  have nxy := Nat.pow_le_pow_left (Nat.le_succ n) 3
  have lower : 1/L + 1/L^2 + 2/L^3 ≤ P/X := by
    simpa only [L,X,P,N,Nat.cast_pow] using h3 _ nx (nxy.trans ny)
  have lu : L ≤ 50 := by
    have bound := log_upper 10000000 2326 np (by dsimp [N]; exact_mod_cast hend.le) (by decide +kernel)
    dsimp [L,X]; rw [Real.log_pow]; norm_num1 at bound ⊢; linarith
  have hs := Real.sqrt_pos.mpr np
  have hslo : 2000 ≤ √N := Real.le_sqrt_of_sq_le (by nlinarith)
  have eq : N^2 = (N*√N)*√N := by nlinarith [congrArg (N * ·) (Real.sq_sqrt np.le)]
  have hl : √X * L ≤ h := calc
    _ = (N*√N) * L := by rw [show √X = N*√N from cube_root N np.le]
    _ ≤ (N*√N) * (3*√N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 3*N^2 := by rw [eq]; ring
    _ ≤ h := by dsimp [h,X,Y]; nlinarith
  have hu : h^4 ≤ X^3 := calc
    h^4 ≤ (4*N^2)^4 := by
      apply pow_le_pow_left₀ hp.le
      dsimp [h,X,Y]
      nlinarith [mul_nonneg (sub_nonneg.mpr low) np.le]
    _ = 256*N^8 := by ring
    _ ≤ N*N^8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = X^3 := by dsimp [X]; ring
  have upper : Q-P ≤ h/L + √X*(log (h/(√X*L))/Real.pi + 1.543 + 1.022/L) := by
    have claim := h4 (n^3) ((n+1)^3) nx ny
    push_cast at claim
    exact claim hl hu
  have numerical := large_margin hn (by omega : n ≤ 10000000)
  have key : Q-P < h * (P/X) := calc
    _ ≤ _ := upper
    _ < h/L + h*(1/L^2+2/L^3) := add_lt_add_right numerical _
    _ = h*(1/L+1/L^2+2/L^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower hp.le
  have m : (Q-P)*X < h*P := (lt_div_iff₀ xp).mp (by simpa only [←mul_div_assoc] using key)
  change Q/Y < P/X
  rw [div_lt_div_iff₀ yp xp]
  dsimp [h] at m
  linarith only [m]

theorem cubic_range (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) (hn : 141 ≤ n) (he : n < 10^7) :
    (Nat.primeCounting ((n+1)^3) : ℚ) / ((n:ℚ)+1)^3 <
      (Nat.primeCounting (n^3) : ℚ) / (n:ℚ)^3 := by
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  by_cases low : n < 4640000
  · exact lower_range h1 h2 n hn low
  · exact higher_range h3 h4 n (by omega) he

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA38098_conjecture1_R1.H4 := by
  intro h1 h2 h3 h4 n hx he
  apply cubic_range h1 h2 h3 h4 n _ he
  by_contra! small
  have bound := Nat.pow_le_pow_left (by omega : n ≤ 140) 3
  omega

end OMA.R_OeisA38098_conjecture1_R1_H4_R1
