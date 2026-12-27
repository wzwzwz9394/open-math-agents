import OMAReductions.R_oeis_a377027_R1_H2_R3
-- SPDX-License-Identifier: Apache-2.0
-- Khaled Albasha (@khaledm115), AI-assisted with OpenAI ChatGPT / Codex.
-- This proves step R1.H2.R3.H2, not the entire conjecture.
-- The variable-density sieve and the distinct-source ladder below adapt
-- @gaogentleman-beep's R1.H2.R3. The parent statements are by @vick33
-- and @mradon1337. The bound for twos is from @czm111111's R1.H1.R1
-- and @istamenkovic's notes. See https://oeis.org/A377027 .
/-
Assume a late linear peak at u and charge arrivals from other sources to
a multiplicative tree. A smooth-part sieve forces a high rank inside any
dense tree with sparse roots, contradicting the two-source ladder. First
apply this to nonmultiples of u, then to labels other than unique direct
outputs of u. The remaining occurrences force u to divide two. The
initial spacing inequality for twos completes that exceptional case.
-/

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
private lemma sr_period {n d j k : ℕ} (hj : j ≤ k)
    (hd : d ∣ Nat.factorial (2^k)) (hn : (Nat.factorial (2^k))^2 ∣ n) :
    (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^j)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) = ((n/d : ℕ) : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^j)).filter Nat.Prime)), (1 - 1 / (q:ℝ))) := by
  have hprod : (∏ p ∈ ((Icc 2 ((2:ℕ)^j)).filter Nat.Prime), p) ∣ Nat.factorial (2^k) := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    apply Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    have hp₃ := hp₂.trans (Nat.pow_le_pow_right (by decide) hj)
    exact mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le hp₃⟩
  have hdp : d * (∏ p ∈ ((Icc 2 ((2:ℕ)^j)).filter Nat.Prime), p) ∣ n := by
    rw [pow_two] at hn
    exact dvd_trans (mul_dvd_mul hd hprod) hn
  exact raw_exact (fun _ hp => (mem_filter.mp hp).2) (Nat.dvd_div_of_mul_dvd hdp)

lemma ratio_fiber {Q : ℕ} (hQ : 1 ≤ Q) {n m h d : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hd : 1 ≤ d) (hp : d ≤ 2^((8*Q)*m))
    (hdv : d ∣ (Nat.factorial (2^m))^n)
    (hn : (Nat.factorial (2^((8*Q)*m*h)))^2 ∣ n) :
    #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} ≤
    ((36*(8*Q))*h) * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^((8*Q)*m*h)))^n) = d} := by
  let k := (8*Q)*m*h
  have hbk : (8*Q)*m ≤ k := Nat.le_mul_of_pos_right _ hh
  have Qm := Nat.le_mul_of_pos_left m (by omega : 0 < 8*Q)
  have hmk : m ≤ k := (show m ≤ (8*Q)*m by omega).trans hbk
  have hf : d ∣ Nat.factorial (2^k) :=
    Nat.dvd_factorial hd (hp.trans (Nat.pow_le_pow_right (by decide) hbk))
  have hdvk : d ∣ (Nat.factorial (2^k))^n :=
    dvd_trans hdv (pow_dvd_pow_of_dvd
      (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by decide) hmk)) n)
  rw [fiber_count n m d hd hdv, fiber_count n k d hd hdvk]
  have hq : (0 : ℝ) ≤ ((n/d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (m : ℝ) * (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) ≤
      (32*(k : ℝ)+4) * (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^k)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) := by
    rw [sr_period hmk hf hn, sr_period (le_refl k) hf hn]
    have hs := mul_le_mul_of_nonneg_left (dens_upper m hm) hq
    have ht := mul_le_mul_of_nonneg_left (dens_lower k (hm.trans hmk)) hq
    linarith only [hs, ht]
  have hr' : m * ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) ≤ (32*k+4) * ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^k)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) := by
    exact_mod_cast hr
  have hc : 32*k+4 ≤ m*((36*(8*Q))*h) := by
    have hmh : 0 < m*h := Nat.mul_pos hm hh
    dsimp [k]
    have A : 0 < Q*m*h := by positivity
    linarith only [A]
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← Nat.mul_assoc m ((36*(8*Q))*h)]
  exact hr'.trans (Nat.mul_le_mul_right _ hc)



/-! ## A positive fraction succeeds at a new scale -/




/-- The new fibre retains every old failure and succeeds at the last threshold. -/
lemma gain_fiber {Q : ℕ} (hQ : 1 ≤ Q) {n m h w V d : ℕ} (hh : 1 ≤ h) (hm : V*h ≤ m)
    (hw : w ≤ (8*Q)*m) (hp : d ≤ 2^((8*Q)*m))
    (hd : ∃ x ∈ {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}, Nat.gcd x ((Nat.factorial (2^m))^n) = d) :
    {x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^((8*Q)*m*h)))^n) = d} ⊆
      ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) \ (((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) ((8*Q)*m))) := by
  have restrict (z s t : ℕ) (hst : s ≤ t) :
      Nat.gcd (Nat.gcd z ((Nat.factorial (2^t))^n)) ((Nat.factorial (2^s))^n) = Nat.gcd z ((Nat.factorial (2^s))^n) := by
    have hf : Nat.factorial (2^s) ∣ Nat.factorial (2^t) :=
      Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by decide) hst)
    have hdv : (Nat.factorial (2^s))^n ∣ (Nat.factorial (2^t))^n :=
      pow_dvd_pow_of_dvd_of_le hf le_rfl
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hdv]
  obtain ⟨y, hy, hyd⟩ := hd
  intro x hx
  obtain ⟨hxn, hxd⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxn, ?_⟩, ?_⟩
  · intro v hv
    have hvm : v*h ≤ m := (Nat.mul_le_mul_right h (mem_Icc.mp hv).2).trans hm
    have hmt : m ≤ (8*Q)*m*h :=
      le_trans (Nat.le_mul_of_pos_left m (by omega : 0 < 8*Q)) (Nat.le_mul_of_pos_right _ hh)
    have he : Nat.gcd x ((Nat.factorial (2^(v*h)))^n) = Nat.gcd y ((Nat.factorial (2^(v*h)))^n) := by
      rw [← restrict x _ _ (hvm.trans hmt), hxd, ← hyd, restrict y _ _ hvm]
    rw [he]
    exact (mem_filter.mp hy).2 v hv
  · intro hbad
    have hlt := (mem_filter.mp hbad).2 ((8*Q)*m) (mem_Icc.mpr ⟨hw, le_rfl⟩)
    rw [hxd] at hlt
    exact (not_lt_of_ge hp) hlt






lemma quota_gain {Q : ℕ} (hQ : 1 ≤ Q) {n m h w V : ℕ} (hh : 1 ≤ h) (hm : V*h ≤ m)
    (hw : w ≤ (8*Q)*m) (hm' : 1 ≤ m)
    (hn : (Nat.factorial (2^((8*Q)*m*h)))^2 ∣ n)
    (he : n ≤ Q * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card) :
    n ≤ ((2*Q)*((36*(8*Q))*h)) * (({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card - (((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) ((8*Q)*m))).card) := by
  let E := {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}
  let F := ((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) ((8*Q)*m))
  let W := {x ∈ Icc 1 n | 2^((8*Q)*m) < Nat.gcd x ((Nat.factorial (2^m))^n)}
  let E' := E \ W
  let D := E'.image (fun x => Nat.gcd x ((Nat.factorial (2^m))^n))
  have htail : (8*Q) * W.card ≤ 4*n := by
    have hz : 2 ≤ 2^m := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hm'
    have ht := smooth_tail n (2^m) (8*Q) hz
    rw [← pow_mul, Nat.mul_comm m (8*Q)] at ht
    exact ht
  have hkeep : n ≤ (2*Q) * E'.card := by
    have hc : E.card ≤ E'.card + W.card := card_le_card_sdiff_add_card
    change n ≤ Q * E.card at he
    have H := Nat.mul_le_mul_left Q hc
    rw [Nat.mul_add] at H
    rw [Nat.mul_assoc] at htail ⊢
    omega
  have hFE : F ⊆ E := by
    have mq := Nat.le_mul_of_pos_left m (by omega : 0 < 8*Q)
    have hV : V ≤ V*h := by simpa only [mul_one] using Nat.mul_le_mul_left V hh
    intro x hx
    obtain ⟨hi, hall⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hi, fun v hv => hall v ?_⟩
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hv
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  have hD (d : ℕ) (hd : d ∈ D) :
      1 ≤ d ∧ d ≤ 2^((8*Q)*m) ∧ d ∣ (Nat.factorial (2^m))^n ∧
      ∃ x ∈ E, Nat.gcd x ((Nat.factorial (2^m))^n) = d := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨hxE, hxW⟩ := mem_sdiff.mp hx
    have hi : x ∈ Icc 1 n := (mem_filter.mp hxE).1
    have hp : Nat.gcd x ((Nat.factorial (2^m))^n) ≤ 2^((8*Q)*m) :=
      le_of_not_gt fun hgt => hxW (mem_filter.mpr ⟨hi, hgt⟩)
    exact ⟨Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hi).1, hp, Nat.gcd_dvd_right _ _,
      x, hxE, rfl⟩
  have hsum : E'.card ≤ ((36*(8*Q))*h) * (E.card - F.card) := by
    calc
      E'.card ≤ #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) ∈ D} := by
        apply card_le_card
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, mem_image_of_mem _ hx⟩
      _ = ∑ d ∈ D, #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} :=
        (sum_card_fiberwise_eq_card_filter _ _ _).symm
      _ ≤ ∑ d ∈ D, ((36*(8*Q))*h) * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^((8*Q)*m*h)))^n) = d} := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hpos, hp, hdv, _⟩ := hD d hd
        exact ratio_fiber hQ hm' hh hpos hp hdv hn
      _ = ((36*(8*Q))*h) * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^((8*Q)*m*h)))^n) ∈ D} := by
        rw [← Finset.mul_sum, sum_card_fiberwise_eq_card_filter]
      _ ≤ ((36*(8*Q))*h) * (E \ F).card := by
        refine Nat.mul_le_mul_left _ (card_le_card ?_)
        intro x hx
        obtain ⟨hi, hd⟩ := mem_filter.mp hx
        obtain ⟨_, hp, _, hwit⟩ := hD _ hd
        exact gain_fiber hQ hh hm hw hp hwit (mem_filter.mpr ⟨hi, rfl⟩)
      _ = _ := by rw [card_sdiff_of_subset hFE]
  rw [Nat.mul_assoc]
  exact hkeep.trans (Nat.mul_le_mul_left (2*Q) hsum)





/-- As long as at least a fraction 1/Q of the interval is lost, each extension
removes at least one fixed fraction of the original interval. -/
lemma thin_lost {Q : ℕ} (hQ : 1 ≤ Q) (h w : ℕ) (hh : 1 ≤ h) :
    ∃ V L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → L ∣ n → Q * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card < n := by
  let C := (2*Q) * ((36*(8*Q)) * h)
  have bound (j : ℕ) : ∃ V L : ℕ, 0 < L ∧ ∀ n : ℕ, L ∣ n →
      n ≤ Q * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card →
      j * n + C * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card ≤ C * n := by
    induction j with
    | zero =>
      refine ⟨w, 1, by decide, ?_⟩
      intro n _ _
      have hc : ({x ∈ Icc 1 n | ∀ j ∈ Icc w w, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card ≤ n := by
        calc
          _ ≤ (Icc 1 n).card := Finset.card_le_card (filter_subset _ _)
          _ = n := by simp
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left C hc
    | succ j ih =>
      obtain ⟨V, L, hL, prev⟩ := ih
      let m := V*h + w + 1
      let F := (Nat.factorial (2^((8*Q)*m*h)))^2
      have hF : 0 < F := pow_pos (Nat.factorial_pos _) _
      have hm : V*h ≤ m := by omega
      have hm' : 1 ≤ m := by omega
      have mq := Nat.le_mul_of_pos_left m (by omega : 0 < 8*Q)
      have hw : w ≤ (8*Q)*m := by omega
      have hv : V ≤ (8*Q)*m := by
        have := Nat.le_mul_of_pos_right V hh
        omega
      refine ⟨(8*Q)*m, L*F, Nat.mul_pos hL hF, ?_⟩
      intro n hdiv he
      have sub : ((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) ((8*Q)*m)) ⊆ {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)} := by
        intro x hx
        obtain ⟨hxn, hparts⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨hxn, ?_⟩
        intro v hin
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp hin
        exact hparts v (mem_Icc.mpr ⟨hlo, hhi.trans hv⟩)
      have hc := Finset.card_le_card sub
      have he' := he.trans (Nat.mul_le_mul_left Q hc)
      have old := prev n (dvd_trans (Nat.dvd_mul_right L F) hdiv) he'
      have gain : n ≤ C * (({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card - (((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) ((8*Q)*m))).card) :=
        quota_gain hQ hh hm hw hm' (dvd_trans (Nat.dvd_mul_left F L) hdiv) he'
      rw [Nat.succ_mul, Nat.add_assoc]
      refine (Nat.add_le_add_left (Nat.add_le_add_right gain _) _).trans ?_
      rw [← Nat.mul_add, Nat.sub_add_cancel hc]
      exact old
  obtain ⟨V, L, hL, last⟩ := bound (C+1)
  refine ⟨V, L, hL, ?_⟩
  intro n hn hdiv
  by_contra! he
  have absurdBound := last n hdiv he
  rw [Nat.add_mul, Nat.one_mul] at absurdBound
  omega




end Peaks

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
lemma multi_arrive {a : ℕ → ℕ} {T N m v k u : ℕ} (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hm : T < m) (hu : u < m) (hv : u ≠ v) (hdm : u ∣ m) (hu0 : 1 ≤ u)
    (ru : m ≤ count a N u) (rv : ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = v ∧ a (i+1) = m)
    (hk : 1 ≤ k)
    (extra : ∀ j ∈ Icc 2 k, j ∣ m ∧ u < m/j ∧ m/j ≠ v ∧ j ≤ count a N (m/j)) :
    k+1 ≤ count a (N+1) m := by
  have hm0 : 0 < m := by omega
  have facts (j : ℕ) (hj : j ∈ Icc 2 k) :
      m / j < m ∧ m / j ∣ m ∧ m ≤ count a N (m/j) * (m/j) := by
    obtain ⟨hd, _, _, hc⟩ := extra j hj
    obtain ⟨h2,hk'⟩ := mem_Icc.mp hj
    exact ⟨Nat.div_lt_self hm0 h2, ⟨j, (Nat.div_mul_cancel hd).symm⟩,
      (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_right _ hc)⟩
  let S := (Icc 2 k).image (m / ·)
  have hinj : Set.InjOn (m / ·) ↑(Icc 2 k) := by
    intro i hi j hj he
    change m/i = m/j at he
    have ei := Nat.mul_div_cancel' (extra i hi).1
    have ej := Nat.mul_div_cancel' (extra j hj).1
    rw [he] at ei
    exact Nat.eq_of_mul_eq_mul_right (by have := (extra j hj).2.1; omega : 0 < m/j)
      (ei.trans ej.symm)
  have hcard : #(insert u (insert v S)) = k+1 := by
    have hu' : u ∉ S := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (ne_of_gt (extra j hj).2.1) he
    have hv' : v ∉ S := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (extra j hj).2.2.1 he
    rw [card_insert_of_notMem (by simp [hv,hu']), card_insert_of_notMem hv']
    unfold S
    rw [card_image_of_injOn hinj, Nat.card_Icc]
    omega
  rw [← hcard]
  apply card_le_card_of_surjOn (fun i => a (i-1))
  intro x hx
  have hx' : ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = x ∧ a (i+1) = m := by
    simp only [mem_coe, mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact send ha hs hm hu hdm (ru.trans (Nat.le_mul_of_pos_right _ hu0))
    · exact rv
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hlt,hd,hr⟩ := facts j hj
      exact send ha hs hm hlt hd hr
  obtain ⟨i,hi,hiN,he,he'⟩ := hx'
  exact ⟨i+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,he'⟩, by simpa using he⟩


lemma ladder_base {a : ℕ → ℕ} {T N y k u : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hu0 : 1 ≤ u) (hne : u ≠ y) (hy : 1 ≤ y) (hk : 3 ≤ k)
    (b : ℕ) (hb : 0 < b) (hd : ((T+k+u+2)*u) * k.factorial^k ∣ b)
    (hr : b ≤ count a N y) (hm : y*b ≤ count a N u) :
    k ≤ count a (N+k) (y*b) := by
  have launch : ∀ t : ℕ, 2 ≤ t → t ≤ k → ∀ x : ℕ, 0 < x →
      ((T+k+u+2)*u) * k.factorial^(t-2) ∣ x →
      x ≤ count a N y → y*x ≤ count a N u →
      t ≤ count a (N+t) (y*x) := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
      intro ht htk x hx hdx hrx hmx
      have hsize : (T+k+u+2)*u ≤ x :=
        Nat.le_of_dvd hx (dvd_trans (dvd_mul_right _ _) hdx)
      have hxlo := Nat.le_mul_of_pos_right (T+k+u+2) hu0
      have hxy : x ≤ y*x := Nat.le_mul_of_pos_left x hy
      have hlt : y < y*x := by
        simpa only [Nat.mul_one] using
          Nat.mul_lt_mul_of_pos_left (show 1 < x by omega) (show 0 < y from hy)
      have hbnd := Nat.le_mul_of_pos_right (T+k+u+2) hu0
      have hdu : u ∣ x := dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hdx)
      have hsrc : y*x ≤ count a N y * y := by
        rw [Nat.mul_comm y x]
        exact Nat.mul_le_mul_right y hrx
      have rv := send ha hs (by omega : T < y*x) hlt (dvd_mul_right y x)
        (hsrc.trans (Nat.mul_le_mul_right _ (count_mono (Nat.le_add_right N t))))
      refine multi_arrive (N := N+t) (k := t) ha hs (by omega : T < y*x)
        (by omega) hne (dvd_mul_of_dvd_right hdu y) hu0 (hmx.trans (count_mono (Nat.le_add_right N t))) rv (by omega) ?_
      intro j hj
      obtain ⟨hj2,hjt⟩ := mem_Icc.mp hj
      have hfac : j ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
      have hjmul : j * (((T+k+u+2)*u) * k.factorial^(t-2)) ∣ x := by
        rw [Nat.mul_comm j]
        rw [show t.succ-2 = t-2+1 by omega, pow_succ, ← Nat.mul_assoc] at hdx
        exact dvd_trans (Nat.mul_dvd_mul_left _ hfac) hdx
      have hjx : j ∣ x := dvd_trans (dvd_mul_right _ _) hjmul
      have hdq := (Nat.dvd_div_iff_mul_dvd hjx).mpr hjmul
      have hq : 0 < x/j := Nat.div_pos (Nat.le_of_dvd hx hjx) (by omega)
      have hlarge : (T+k+u+2)*u ≤ x/j :=
        Nat.le_of_dvd hq (dvd_trans (dvd_mul_right _ _) hdq)
      have hlow : y < y*(x/j) := by
        simpa only [Nat.mul_one] using
          Nat.mul_lt_mul_of_pos_left (show 1 < x/j by omega) (show 0 < y from hy)
      have hhigh := Nat.mul_le_mul_left y (Nat.div_le_self x j)
      have hcount := ih (by omega) (by omega) (x/j) hq hdq
        ((Nat.div_le_self x j).trans hrx) (hhigh.trans hmx)
      refine ⟨dvd_mul_of_dvd_right hjx y, ?_⟩
      rw [Nat.mul_div_assoc y hjx]
      have := Nat.le_mul_of_pos_left (x/j) hy
      exact ⟨by omega, by omega, hjt.trans hcount⟩
  exact launch k (by omega) le_rfl b hb
    (dvd_trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.sub_le k 2))) hd) hr hm






/-- Each new level uses the direct arrival from u and the k-1 quotients
with indices 2 through k. The largest index supplies the second predecessor. -/
lemma ladder_up {a : ℕ → ℕ} {T N y k u : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hu0 : 1 ≤ u) (hne : u ≠ y) (hy : 1 ≤ y) (hk : 3 ≤ k)
    (s b : ℕ) (hb : 0 < b) (hd : ((T+k+u+2)*u) * k.factorial^k * k.factorial^s ∣ b)
    (hr : b ≤ 2^s * count a N y) (hm : y*b ≤ count a N u) :
    k ≤ count a (N+k+s) (y*b) := by
  have hbnd := Nat.le_mul_of_pos_right (T+k+u+2) hu0
  induction s generalizing b with
  | zero =>
    rw [pow_zero, mul_one] at hd
    rw [pow_zero, one_mul] at hr
    exact ladder_base ha hs hu0 hne hy hk b hb hd hr hm
  | succ s ih =>
    have facts (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
        j ∣ y*b ∧ (T+k+u+2)*u ≤ y*b/j ∧ k ≤ count a (N+k+s) (y*b/j) := by
      have hj0 : 0 < j := by omega
      have hdj : ((T+k+u+2)*u) * k.factorial^k * k.factorial^s * j ∣ b := by
        rw [pow_succ, ← Nat.mul_assoc] at hd
        exact dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hj0 hjk)) hd
      have hjb : j ∣ b := dvd_trans (dvd_mul_left _ _) hdj
      have hb' : 0 < b/j := Nat.div_pos (Nat.le_of_dvd hb hjb) hj0
      have hd' : ((T+k+u+2)*u) * k.factorial^k * k.factorial^s ∣ b/j := by
        obtain ⟨d, hd⟩ := hdj
        exact ⟨d, by rw [hd, Nat.mul_right_comm _ j d, Nat.mul_div_cancel _ hj0]⟩
      have hlo : (T+k+u+2)*u ≤ b/j := by
        apply Nat.le_of_dvd hb'
        exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd'
      have hr' : b/j ≤ 2^s * count a N y := by
        apply Nat.le_of_mul_le_mul_right _ hj0
        rw [Nat.div_mul_cancel hjb]
        rw [pow_succ, Nat.mul_right_comm] at hr
        exact hr.trans (Nat.mul_le_mul_left _ hj)
      have hm' := (Nat.mul_le_mul_left y (Nat.div_le_self b j)).trans hm
      rw [Nat.mul_div_assoc y hjb]
      exact ⟨dvd_mul_of_dvd_right hjb y, hlo.trans (Nat.le_mul_of_pos_left _ hy),
        ih (b/j) hb' hd' hr' hm'⟩
    obtain ⟨hdk, hv, hck⟩ := facts k (by omega) le_rfl
    have hdu : u ∣ b := dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd)
    have hv' : u < y*b/k := by omega
    have hm0 : 0 < y*b := Nat.mul_pos hy hb
    have hsmall : y*b/k < y*b := Nat.div_lt_self hm0 (by omega)
    have ht : T < y*b := by omega
    have hsend := send ha hs ht hsmall
      ⟨k, (Nat.div_mul_cancel hdk).symm⟩
      ((Nat.mul_div_cancel' hdk).symm.le.trans (Nat.mul_le_mul_right _ hck))
    have hu : y*b ≤ count a (N+k+s) u := hm.trans (count_mono (by omega))
    rw [show N+k+s.succ = (N+k+s)+1 by omega]
    refine le_trans (show k ≤ k-1+1 by omega)
      (multi_arrive (k := k-1) ha hs ht (hv'.trans hsmall) (ne_of_lt hv') (dvd_mul_of_dvd_right hdu y) hu0 hu hsend (by omega) ?_)
    intro j hj
    obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    obtain ⟨hdj, hvj, hcj⟩ := facts j hj2 (by omega)
    refine ⟨hdj, by omega, ?_, (show j ≤ k by omega).trans hcj⟩
    intro he
    have eq := Nat.mul_div_cancel' hdj
    rw [he] at eq
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y*b/k)
      (eq.trans (Nat.mul_div_cancel' hdk).symm)
    omega






lemma peak_absurd {a : ℕ → ℕ} {T N y k u : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hu0 : 1 ≤ u) (hne : u ≠ y) (hy : 1 ≤ y) (hk : 3 ≤ k)
    (s r : ℕ) (hr : r ≤ count a N y)
    (hm : 2*(((T+k+u+2)*u) * k.factorial^k * k.factorial^s)*y < count a N u) (ht : count a N u ≤ 2^s*(y*r))
    (hN : k+s ≤ N) (hM : 4*N < k * count a N u) : False := by
  let M := count a N u
  let D := ((T+k+u+2)*u) * k.factorial^k * k.factorial^s
  let b := D * (M / (y*D))
  have hD : 0 < D := by
    have hf := Nat.factorial_pos k
    unfold D
    positivity
  have hd : D ∣ b := dvd_mul_right _ _
  have htop : y*b ≤ M := by
    unfold b
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  -- Rounding M down to a multiple of y*D loses less than half of M.
  have hhalf : M < 2*(y*b) := by
    have hsize : 2*(y*D) < M := by rwa [Nat.mul_comm y D, ← Nat.mul_assoc]
    have hrem := Nat.mod_lt M (Nat.mul_pos hy hD)
    have he : M % (y*D) + y*b = M := by
      unfold b
      rw [← Nat.mul_assoc y D (M / (y*D))]
      exact Nat.mod_add_div M (y*D)
    omega
  have hb : 0 < b := by
    by_contra! hz
    rw [show b = 0 by omega, Nat.mul_zero] at hhalf
    omega
  have hreach : b ≤ 2^s * count a N y := by
    apply Nat.le_of_mul_le_mul_left _ hy
    rw [Nat.mul_left_comm y (2^s)]
    exact (htop.trans ht).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))
  have hu := ladder_up ha hs hu0 hne hy hk s b hb hd hreach htop
  obtain ⟨i, hi, hiN, he, hc⟩ := A377Sieve.rank (by omega : 1 ≤ k) hu
  have hc' : count a i (a i) = k := by rw [he, hc]
  have hlarge : T < k*(y*b) := by
    have hd' : (T+k+u+2)*u ∣ D := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hbnd := Nat.le_mul_of_pos_right (T+k+u+2) hu0
    have htb := Nat.le_of_dvd hb (hd'.trans hd)
    exact (lt_of_lt_of_le (by omega : T < b) (Nat.le_mul_of_pos_left b hy)).trans_le
      (Nat.le_mul_of_pos_left (y*b) (by omega : 0 < k))
  have hlim := hs i hi (by omega) (by rw [hc', he]; exact hlarge)
  rw [hc', he] at hlim
  have hscale : k*M < 2*(k*(y*b)) := by
    rw [Nat.mul_left_comm 2 k]
    exact Nat.mul_lt_mul_of_pos_left hhalf (by omega)
  change 4*N < k*M at hM
  omega


end Peaks

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
variable {a : ℕ → ℕ} {i j k v N M : ℕ}
theorem rk_step (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    count a i (a i) = count a (i-1) (a i) + 1 := by
  have h := count_succ a (i-1) (a i)
  rw [Nat.sub_add_cancel hi, if_pos rfl] at h
  exact h

theorem rk_lt (hi : 1 ≤ i) (hij : i < j) (e : a i = a j) :
    count a i (a i) < count a j (a j) := by
  rw [rk_step a (by omega : 1 ≤ j), e]
  exact Nat.lt_succ_of_le (count_mono (by omega))

/-- A source and its occurrence rank determine the time uniquely. -/
theorem rk_unique (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j)
    (r : count a i (a i) = count a j (a j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rk_lt hi h e).ne r)
  · exact h
  · exact False.elim ((rk_lt hj h e.symm).ne r.symm)

theorem first_distinct (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ri : count a i (a i) = 1) (rj : count a j (a j) = 1)
    (e : a i = a j) : i = j :=
  rk_unique hi hj e (ri.trans rj.symm)

theorem rk_bounded (hk : 1 ≤ k) (h : k ≤ count a N v) :
    ∃ i ∈ Icc 1 N, a i = v ∧ count a i (a i) = k := by
  obtain ⟨i, ⟨hi, hiv⟩, r⟩ := count_reaches hk ⟨N, h⟩
  have e : a i = v := hiv
  have hi' : 1 ≤ i := hi
  have lt : i ≤ N := by
    by_contra! hn
    have h' := count_mono (a := a) (v := v) (show N ≤ i-1 by omega)
    have q := rk_step a hi'
    rw [e] at q
    omega
  exact ⟨i, mem_Icc.mpr ⟨hi', lt⟩, e, by rw [e, r]⟩

theorem rules (ha : IsA377027 a) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using
    ha.2 (i+1) (by omega)

theorem makes_repeat (ha : IsA377027 a) (hi : 1 ≤ i) (r : count a i (a i) = 1) :
    2 ≤ count a (i+1) (a (i+1)) := by
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have l := rk_lt (a := a) hp (show a i < i+1 by omega) ((rules ha hi).1 r).symm
  have h := count_pos (a := a) hp
  omega

theorem product_of_new (ha : IsA377027 a) (hi : 1 ≤ i)
    (r : count a (i+1) (a (i+1)) = 1) :
    2 ≤ count a i (a i) ∧ count a i (a i) * a i ≤ i ∧
      a (i+1) = count a i (a i) * a i := by
  have l : 2 ≤ count a i (a i) := by
    have h := count_pos (a := a) hi
    by_contra! hl
    have := makes_repeat ha hi (by omega)
    omega
  have b : count a i (a i) * a i ≤ i := by
    by_contra! hb
    have e := ha.1.trans ((rules ha hi).2.2 l hb).symm
    have s := rk_lt le_rfl (by omega : 1 < i+1) e
    have := count_pos (a := a) (by decide : 1 ≤ 1)
    omega
  exact ⟨l, b, (rules ha hi).2.1 l b⟩

theorem product_source (ha : IsA377027 a) (hv : 1 < v)
    (h : v ∈ (Icc 1 N).image a) :
    ∃ i ∈ Icc 1 N, 2 ≤ count a i (a i) ∧ count a i (a i) * a i = v := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp h
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have c : 1 ≤ count a N (a j) :=
    (count_pos (a := a) hj1).trans_le (count_mono hj2)
  obtain ⟨i, hi, hval, ri⟩ := rk_bounded (by decide : 1 ≤ 1) c
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  have h1 := ha.1
  cases i with
  | zero => omega
  | succ i =>
    have l : 1 ≤ i := by
      by_contra! ht
      have : i = 0 := by omega
      subst i
      exact hv.ne (h1.symm.trans hval)
    obtain ⟨r,_,e⟩ := product_of_new ha l ri
    exact ⟨i,mem_Icc.mpr ⟨l,by omega⟩, r, e.symm.trans hval⟩

theorem ncard_cover {α : Type*} [DecidableEq α] {s t u : Finset α}
    (h : ∀ i ∈ s, i ∈ t ∨ i ∈ u) : #s ≤ #t + #u :=
  (card_le_card (show s ⊆ t ∪ u from fun i hi => mem_union.mpr (h i hi))).trans
    (card_union_le _ _)

/-! ## Holes amongst the even labels -/

theorem second_one (ha : IsA377027 a) :
    a 2 = 1 ∧ count a 2 (a 2) = 2 := by
  have first : count a 1 (a 1) = 1 := by
    have := count_le a 1 (a 1)
    have := count_pos (a := a) (show 1 ≤ 1 by decide)
    omega
  have e : a 2 = 1 := by simpa [ha.1] using (rules ha le_rfl).1 first
  have h : count a 1 (a 2) = 1 := by rw [show a 2 = a 1 from e.trans ha.1.symm]; exact first
  exact ⟨e, (rk_step a (by decide : 1 ≤ 2)).trans (congrArg Nat.succ h)⟩

theorem copy_two (ha : IsA377027 a) (hi : 1 ≤ i) (e : a i = 2) (hne : i ≠ 3) :
    1 ≤ i-1 ∧ count a (i-1) (a (i-1)) = 1 ∧ a (a (i-1)) = 2 := by
  have h2 : 2 ≤ i := by have := (term_bounds ha i hi).2.1; omega
  have hi' : 1 ≤ i-1 := by omega
  have h := rules ha hi'
  rw [Nat.sub_add_cancel hi, e] at h
  by_cases hc : count a (i-1) (a (i-1)) = 1
  · exact ⟨hi',hc,(h.1 hc).symm⟩
  have r : 2 ≤ count a (i-1) (a (i-1)) := by
    have := count_pos (a := a) hi'
    omega
  have b : count a (i-1) (a (i-1)) * a (i-1) ≤ i-1 :=
    le_of_not_gt (fun hl => (by decide : (2:ℕ) ≠ 1) (h.2.2 r hl))
  have f := h.2.1 r b
  have v : a (i-1) = 1 := by
    have := (term_bounds ha (i-1) hi').1
    nlinarith
  rw [v, mul_one] at f
  obtain ⟨hval,hrank⟩ := second_one ha
  have t := rk_unique hi' (by decide : 1 ≤ 2) (v.trans hval.symm)
    (by rw [hrank,v,← f])
  omega

/-- Twos have gaps at least three in the aggregate. Apart from the initial
product, each two consumes a distinct earlier two-position. We rule out
consuming the position two time steps back by strong induction. -/
theorem twos_bound (ha : IsA377027 a) (N : ℕ) : 3 * count a N 2 ≤ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let T := {i ∈ Icc 1 N | a i = 2}
    change 3 * #T ≤ N
    by_cases hN : N < 3
    · have emp : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        obtain ⟨hl,hr⟩ := mem_Icc.mp hi
        have := (term_bounds ha i hl).2.2 (by have := (term_bounds ha i hl).2.1; omega)
        omega
      simp [emp]
    let U := {i ∈ T | i ≠ 3}
    have hb : #T ≤ 1 + #U := by
      calc
        #T ≤ #({3} : Finset ℕ) + #U := by
          apply ncard_cover
          intro i hi
          by_cases h3 : i = 3
          · exact .inl (mem_singleton.mpr h3)
          · exact .inr (mem_filter.mpr ⟨hi,h3⟩)
        _ = 1 + #U := by simp
    have props (i : ℕ) (hi : i ∈ U) :
        1 ≤ i-1 ∧ count a (i-1) (a (i-1)) = 1 ∧
        a (i-1) ∈ Icc 1 (N-3) ∧ a (a (i-1)) = 2 := by
      obtain ⟨hit,hne⟩ := mem_filter.mp hi
      obtain ⟨hil,he⟩ := mem_filter.mp hit
      obtain ⟨hl,hr⟩ := mem_Icc.mp hil
      obtain ⟨hj,r,ec⟩ := copy_two ha hl he hne
      obtain ⟨hpos,hle,hlt⟩ := term_bounds ha (i-1) hj
      let v := a (i-1)
      have hv : 2 ≤ v := by
        have := (term_bounds ha v hpos).2.1
        change a v = 2 at ec
        omega
      have hv' : v < i-1 := hlt (by omega)
      have hfar : v+1 < i-1 := by
        by_contra! hn
        have e : a (v+1) = v := congrArg a (show v+1 = i-1 by omega)
        have hv1 : a v = 2 := ec
        have z := rules ha (show 1 ≤ v by omega)
        rw [hv1, e] at z
        have hc := count_pos (a := a) (show 1 ≤ v by omega)
        rw [hv1] at hc
        have hq := ih v (by omega)
        by_cases hc1 : count a v 2 = 1
        · have := z.1 hc1
          have := (second_one ha).1
          omega
        · have := z.2.1 (by omega) (by omega)
          omega
      exact ⟨hj,r,mem_Icc.mpr ⟨hpos,show v ≤ N-3 by omega⟩,ec⟩
    have hu : #U ≤ count a (N-3) 2 := by
      apply card_le_card_of_injOn (fun i => a (i-1))
      · intro i hi
        exact mem_filter.mpr (props i hi).2.2
      · intro i hi j hj eq
        have := first_distinct (props i hi).1 (props j hj).1
          (props i hi).2.1 (props j hj).2.1 eq
        have := (props i hi).1
        have := (props j hj).1
        omega
    have := ih (N-3) (by omega)
    omega
end Peaks

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
variable {a : ℕ → ℕ} {u H T N : ℕ}

def Safe (a : ℕ → ℕ) (T : ℕ) : Prop :=
  ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
    count a i (a i) * a i ≤ i

def Sparse (a : ℕ → ℕ) (u H : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ Q : ℕ, ∃ B : ℕ, ∀ N ≥ B, N ≤ H * count a N u → Q * f N < N

lemma combine {f g l : ℕ → ℕ} (hf : Sparse a u H f) (hg : Sparse a u H g)
    (hl : ∀ N, l N ≤ f N + g N) : Sparse a u H l := by
  intro Q
  obtain ⟨B,hB⟩ := hf (2*Q)
  obtain ⟨C,hC⟩ := hg (2*Q)
  refine ⟨B+C, fun N hN h => ?_⟩
  have t := Nat.mul_le_mul_left Q (hl N)
  rw [Nat.mul_add] at t
  have b := hB N (by omega) h
  have c := hC N (by omega) h
  rw [Nat.mul_assoc] at b c
  omega

lemma finiteCost {f : ℕ → ℕ} (c : ℕ) (hc : ∀ N, f N ≤ c) : Sparse a u H f :=
  fun Q => ⟨Q*c+1, fun N hN _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (hc N)) hN⟩

def Feeds (a : ℕ → ℕ) (u N : ℕ) (S B : Finset ℕ) : Prop :=
  ∀ x ∈ S, x ∈ B ∨ ∃ y ∈ S, u ≠ y ∧ ∃ r : ℕ, 2 ≤ r ∧ r ≤ count a N y ∧ x = y*r

-- At each division the removed multiplier consumes one factorial power.
lemma back {S B : Finset ℕ} (hf : Feeds a u N S B) {x n m : ℕ} (hx : x ∈ S)
    (hp : 0 < x) (hxn : x ≤ n) :
    (∃ z ∈ B, ∃ q ≤ Nat.gcd x ((Nat.factorial (2^m))^n), x = q*z) ∨
    (∃ y r : ℕ, 1 ≤ y ∧ u ≠ y ∧ 2^m < r ∧ r ≤ count a N y ∧ y*r ≤ x ∧
      x ≤ Nat.gcd x ((Nat.factorial (2^m))^n)*(y*r)) := by
  suffices h : ∀ i ∈ S, i ≤ n → ∀ q : ℕ, x = q*i → q ∣ (Nat.factorial (2^m))^(n-i) →
      (∃ z ∈ B, ∃ b ≤ Nat.gcd x ((Nat.factorial (2^m))^n), x = b*z) ∨
      (∃ y r : ℕ, 1 ≤ y ∧ u ≠ y ∧ 2^m < r ∧ r ≤ count a N y ∧ y*r ≤ x ∧
        x ≤ Nat.gcd x ((Nat.factorial (2^m))^n)*(y*r)) from
    h x hx hxn 1 (one_mul _).symm (one_dvd _)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hin q he hd
    have hq : q ≤ Nat.gcd x ((Nat.factorial (2^m))^n) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp)
        (Nat.dvd_gcd ⟨i,he⟩ (hd.trans (pow_dvd_pow _ (Nat.sub_le _ _))))
    rcases hf i hi with h|⟨y,hy,hu,r,hr,hc,hi'⟩
    · exact Or.inl ⟨i,h,q,hq,he⟩
    have hy' : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [hi',h] at he; omega)
    rw [hi'] at he
    by_cases hbig : 2^m < r
    · exact Or.inr ⟨y,r,hy',hu,hbig,hc,Nat.le_of_dvd hp ⟨q,he.trans (mul_comm _ _)⟩,
        he.le.trans (Nat.mul_le_mul_right _ hq)⟩
    have hlt : y < i := by
      rw [hi']
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r by omega) hy'
    apply ih y hlt hy (by omega) (q*r) (by rw [he]; ring)
    have hdiv := mul_dvd_mul hd (Nat.dvd_factorial (show 0 < r by omega) (le_of_not_gt hbig))
    rw [← pow_succ] at hdiv
    exact hdiv.trans (pow_dvd_pow _ (by omega))

theorem small_tree (ha : IsA377027 a) (hs : Safe a T) (hu : 1 ≤ u) (hH : 1 ≤ H)
    (S B : ℕ → Finset ℕ) (sub : ∀ N, S N ⊆ Icc 1 N)
    (hf : ∀ N, Feeds a u N (S N) (B N)) (hb : Sparse a u H (fun N => #(B N))) :
    Sparse a u H (fun N => #(S N)) := by
  intro P
  let Q := 4*P+1
  let k := 4*H+3
  let F := k.factorial
  let D := (T+k+u+2)*u*F^k
  let w := H * (2*(D*F^Q))
  let h := F+1
  obtain ⟨V,L,hL,hthin⟩ := Peaks.thin_lost (Q := Q) (by unfold Q; omega) h w (Nat.succ_pos _)
  obtain ⟨C,hC⟩ := hb (Q*(2^V+1))
  refine ⟨C+L+k+V+Q+1, ?_⟩
  intro N hN hm
  let M := count a N u
  let n := L*(N/L+1)
  have nx : N ≤ n ∧ n ≤ 2*N := by
    have := Nat.mod_lt N hL
    have := Nat.mod_add_div N L
    dsimp [n]
    rw [mul_add,mul_one]
    omega
  let E := {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}
  let W := ((range (2^V+1)) ×ˢ B N).image (fun z => z.1*z.2)
  have cover : S N ⊆ Icc 1 (N/Q) ∪ E ∪ W := by
    intro x hx
    obtain ⟨hp,hx'⟩ := mem_Icc.mp (sub N hx)
    by_cases ht : x ≤ N/Q
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp,ht⟩))
    by_cases he : x ∈ E
    · exact mem_union_left _ (mem_union_right _ he)
    have bad : ¬ ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n) :=
      fun h' => he (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩,h'⟩)
    push Not at bad
    obtain ⟨v,hv,hg⟩ := bad
    obtain ⟨hvw,hvV⟩ := mem_Icc.mp hv
    rcases back (m:=v*h) (hf N) hx hp (show x ≤ n by omega) with ⟨z,hz,q,hq,hxq⟩|⟨y,r,hy,hne,hr,hrc,hyr,hxr⟩
    · have hq' := hq.trans (hg.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hvV))
      exact mem_union_right _ (mem_image.mpr ⟨(q,z),mem_product.mpr ⟨mem_range.mpr (by simpa using hq'),hz⟩,hxq.symm⟩)
    have hlo : N ≤ Q*x := by
      have hh := Nat.mul_div_le N Q
      have : N/Q*Q + N%Q = N := Nat.div_add_mod' N Q
      have hl := Nat.mod_lt N (show 0 < Q by unfold Q; omega)
      have := Nat.mul_le_mul_left Q (show N/Q+1 ≤ x by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm Q (N/Q)] at this
      omega
    have ht' : M ≤ 2^(v+Q)*(y*r) := by
      calc
        M ≤ Q*x := (count_le a N u).trans hlo
        _ ≤ 2^Q*(2^v*(y*r)) := Nat.mul_le_mul (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
          (hxr.trans (Nat.mul_le_mul_right _ hg))
        _ = _ := by rw [pow_add]; ring
    have hw : H*(2*(D*F^(v+Q))) < r := by
      have hw2 := hvw.trans (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
      have hF : F ≤ (2:ℕ)^F := (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
      calc
        H*(2*(D*F^(v+Q))) = w*F^v := by dsimp [w]; rw [pow_add]; ring
        _ ≤ 2^v*(2^F)^v := Nat.mul_le_mul hw2 (Nat.pow_le_pow_left hF _)
        _ = 2^(v*h) := by dsimp [h]; rw [← pow_mul, ← pow_add]; congr 1; ring
        _ < r := hr
    have hw' : 2*(D*F^(v+Q))*y < M := by
      apply Nat.lt_of_mul_lt_mul_left (a := H)
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right hw hy).trans_le ((mul_comm r y).le.trans (hyr.trans (hx'.trans hm)))
    have h4 : 4*N < k*M := by
      have hm' : N ≤ H*M := hm
      have mp : 0 < M := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm'; omega)
      dsimp [k]
      rw [add_mul, mul_assoc]
      omega
    exact (Peaks.peak_absurd ha hs hu hne hy (show 3 ≤ k by dsimp [k]; omega)
      (v+Q) r hrc hw' ht' (by omega) h4).elim
  have ce : Q*E.card < n := hthin n (by omega) (dvd_mul_right _ _)
  have cw : Q*W.card < N := by
    have hw : W.card ≤ (2^V+1) * (B N).card :=
      card_image_le.trans (by rw [card_product,card_range])
    have hc := hC N (by omega) hm
    rw [mul_assoc] at hc
    exact (Nat.mul_le_mul_left Q hw).trans_lt hc
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at bound
  have b := Nat.mul_le_mul_left Q bound
  rw [Nat.mul_add, Nat.mul_add] at b
  have := Nat.mul_div_le N Q
  change P * (S N).card < N
  rw [show Q * (S N).card = 4 * (P * (S N).card) + (S N).card by unfold Q; ring] at b
  omega
end Peaks

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
variable {a : ℕ → ℕ} {u H T N : ℕ}

def occ (a : ℕ → ℕ) (u N : ℕ) := {i ∈ Icc 1 N | a i = u}
def seen (a : ℕ → ℕ) (N : ℕ) := (Icc 1 N).image a
def off (a : ℕ → ℕ) (u N : ℕ) := {x ∈ seen a N | ¬u ∣ x}
def wrong (a : ℕ → ℕ) (u N : ℕ) := {i ∈ occ a u N | ¬u ∣ i}
def holes (a : ℕ → ℕ) (u N : ℕ) := occ a u N \ seen a N

lemma seenSub (ha : IsA377027 a) : seen a N ⊆ Icc 1 N := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨l,r⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨(term_bounds ha i l).1, (term_bounds ha i l).2.1.trans r⟩

lemma offSmall (ha : IsA377027 a) (hs : Safe a T) (hu : 2 ≤ u) (hH : 1 ≤ H) :
    Sparse a u H (fun N => #(off a u N)) := by
  apply small_tree ha hs (by omega) hH _ (fun _ => {1})
    (fun N => (filter_subset _ _).trans (seenSub ha)) _ (finiteCost 1 (by simp))
  intro N x hx
  obtain ⟨hx,hnd⟩ := mem_filter.mp hx
  have hp := (mem_Icc.mp (seenSub ha hx)).1
  by_cases h : x = 1
  · exact Or.inl (mem_singleton.mpr h)
  obtain ⟨i,hi,hr,he⟩ := product_source ha (by omega : 1 < x) hx
  have hn : ¬ u ∣ a i := fun hd => hnd (he ▸ dvd_mul_of_dvd_right hd _)
  exact Or.inr ⟨a i,mem_filter.mpr ⟨mem_image_of_mem a hi,hn⟩,
    fun he => hn (he ▸ dvd_refl _),_,hr,count_mono (mem_Icc.mp hi).2,he.symm.trans (mul_comm _ _)⟩

-- There are at most u productive (as opposed to copied) arrivals of u:
-- their predecessors divide u, and the rank of each is determined.
lemma holeBound (ha : IsA377027 a) (hu : 2 ≤ u) : #(holes a u N) ≤ u := by
  let C := {i ∈ occ a u N | count a (i-1) (a (i-1)) = 1}
  have props : ∀ i ∈ occ a u N, 1 ≤ i-1 ∧ i ≤ N ∧ a i = u := by
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := mem_Icc.mp h
    have := (term_bounds ha i l).2.1
    exact ⟨by omega,r,e⟩
  have copy : C.card ≤ #(occ a u N ∩ seen a N) := by
    apply card_le_card_of_injOn (fun i => a (i-1))
    · intro i hi
      obtain ⟨h,r⟩ := mem_filter.mp hi
      obtain ⟨l,b,e⟩ := props i h
      have eq := (rules ha l).1 r
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at eq
      obtain ⟨hp,hq,_⟩ := term_bounds ha _ l
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hq.trans (by omega)⟩,eq.symm.trans e⟩,
        mem_image_of_mem _ (mem_Icc.mpr ⟨l,by omega⟩)⟩
    · intro i hi j hj eq
      obtain ⟨li,_,_⟩ := props i (mem_filter.mp hi).1
      obtain ⟨lj,_,_⟩ := props j (mem_filter.mp hj).1
      have := first_distinct li lj (mem_filter.mp hi).2 (mem_filter.mp hj).2 eq
      omega
  have prod (i : ℕ) (hi : i ∈ occ a u N \ C) :
      1 ≤ i-1 ∧ 0 < a (i-1) ∧ count a (i-1) (a (i-1)) * a (i-1) = u := by
    obtain ⟨h,n⟩ := mem_sdiff.mp hi
    obtain ⟨l,_,e⟩ := props i h
    have r : 2 ≤ count a (i-1) (a (i-1)) := by
      have := count_pos (a:=a) l
      have hn : count a (i-1) (a (i-1)) ≠ 1 := fun h' => n (mem_filter.mpr ⟨h,h'⟩)
      omega
    have t := (rules ha l).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),e] at t
    exact ⟨l,(term_bounds ha _ l).1,(t.1 r (le_of_not_gt (fun b => by have := t.2 r b; omega))).symm⟩
  have bound : #(occ a u N \ C) ≤ #(Icc 1 u) := by
    apply card_le_card_of_injOn (fun i => a (i-1))
    · intro i hi
      obtain ⟨_,p,e⟩ := prod i hi
      exact mem_Icc.mpr ⟨p,Nat.le_of_dvd (by omega) ⟨_,e.symm.trans (mul_comm _ _)⟩⟩
    · intro i hi j hj eq
      obtain ⟨li,pi,ei⟩ := prod i hi
      obtain ⟨lj,pj,ej⟩ := prod j hj
      change a (i-1) = a (j-1) at eq
      have ec : count a (i-1) (a (i-1)) = count a (j-1) (a (j-1)) := by
        apply Nat.eq_of_mul_eq_mul_right pj
        exact (congrArg (count a (i-1) (a (i-1)) * ·) eq.symm).trans (ei.trans ej.symm)
      have := rk_unique li lj eq ec
      omega
  rw [card_sdiff_of_subset (show C ⊆ occ a u N from filter_subset _ _),Nat.card_Icc] at bound
  unfold holes
  have := card_sdiff_add_card_inter (occ a u N) (seen a N)
  omega

lemma wrongSmall (ha : IsA377027 a) (hs : Safe a T) (hu : 2 ≤ u) (hH : 1 ≤ H) :
    Sparse a u H (fun N => #(wrong a u N)) := by
  apply combine (offSmall ha hs hu hH) (finiteCost u (fun N => holeBound (N:=N) ha hu))
  intro N
  refine ncard_cover fun i hi => ?_
  obtain ⟨h,hn⟩ := mem_filter.mp hi
  by_cases hm : i ∈ seen a N
  · exact Or.inl (mem_filter.mpr ⟨hm,hn⟩)
  · exact Or.inr (mem_sdiff.mpr ⟨h,hm⟩)
end Peaks

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
variable {a : ℕ → ℕ} {u H T N : ℕ}

def seeds (a : ℕ → ℕ) (u N : ℕ) :=
  insert 1 (((wrong a u N) ∪ ((off a u N).image (fun i => i-1))).image (fun j => a (j+1)))

def Clean (a : ℕ → ℕ) (u N x : ℕ) : Prop :=
  count a N x = 1 ∧ ∃ i : ℕ, 1 ≤ i ∧ i+1 ≤ N ∧ a i = u ∧ a (i+1) = x

open Classical
noncomputable def dirty (a : ℕ → ℕ) (u N : ℕ) :=
  {x ∈ seen a N | ¬ Clean a u N x}

lemma dirtyMem {x : ℕ} (hm : x ∈ seen a N) (hn : ¬Clean a u N x) : x ∈ dirty a u N :=
  mem_filter.mpr ⟨hm,hn⟩

lemma cleanOf {x : ℕ} (hm : x ∈ seen a N) (hn : x ∉ dirty a u N) : Clean a u N x :=
  by_contra fun h => hn (dirtyMem hm h)

lemma prodFeed {i x : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N)
    (h : a i ≠ u) (hr : 2 ≤ count a i (a i)) (he : x = count a i (a i) * a i) :
    ∃ y ∈ dirty a u N, u ≠ y ∧ ∃ r : ℕ, 2 ≤ r ∧ r ≤ count a N y ∧ x = y*r := by
  have hc : 2 ≤ count a N (a i) := hr.trans (count_mono hiN)
  have hy : a i ∈ dirty a u N := dirtyMem
    (mem_image_of_mem a (mem_Icc.mpr ⟨hi,hiN⟩)) (fun clean => by have := clean.1; omega)
  exact ⟨a i,hy,Ne.symm h,_,hr,count_mono hiN,he.trans (mul_comm _ _)⟩

lemma seed_hit (hu : 2 ≤ u) {i : ℕ} (hi : 1 ≤ i) (hb : i ≤ N)
    (hv : a i = u) (hseen : i+1 ∈ seen a N) : a (i+1) ∈ seeds a u N := by
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨i,?_,rfl⟩
  by_cases hd : u ∣ i
  · have hn : ¬ u ∣ i+1 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right hd).mp h)
      omega
    exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_filter.mpr ⟨hseen,hn⟩,rfl⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hb⟩,hv⟩,hd⟩)

-- Trace a duplicate from the second arrival. A copied first arrival
-- consumes its index, and two distinct productive arrivals cannot both
-- have predecessor u, since their ranks would agree.
lemma feedDirty (ha : IsA377027 a) (hu : 2 ≤ u) :
    Feeds a u N (dirty a u N) (seeds a u N) := by
  intro x hx
  obtain ⟨hm,hn⟩ := mem_filter.mp hx
  by_cases h : x=1
  · exact Or.inl (mem_insert.mpr (.inl h))
  have hc : 1 ≤ count a N x := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact (count_pos (a:=a) (mem_Icc.mp hj).1).trans_le (count_mono (mem_Icc.mp hj).2)
  obtain ⟨l,hl,e1,r1⟩ := rk_bounded (by decide : 1 ≤ 1) hc
  obtain ⟨hl1,hlN⟩ := mem_Icc.mp hl
  have hlo : 1 ≤ l-1 := by
    have := ha.1
    by_contra! hlow
    rw [show l = 1 by omega] at e1
    omega
  have hp := product_of_new ha hlo
  rw [Nat.sub_add_cancel hl1] at hp
  obtain ⟨hr,_,he⟩ := hp r1
  by_cases hv : a (l-1) = u
  case neg => exact Or.inr (prodFeed hlo (by omega : l-1 ≤ N) hv hr (e1.symm.trans he))
  have hc2 : 2 ≤ count a N x := by
    by_contra! hlt
    exact hn ⟨by omega,l-1,hlo,by omega,hv,by rwa [Nat.sub_add_cancel hl1]⟩
  obtain ⟨j,hj,e2,r2⟩ := rk_bounded (by decide : 1 ≤ 2) hc2
  obtain ⟨hj1,hjN⟩ := mem_Icc.mp hj
  have hjlo : 1 ≤ j-1 := by
    by_contra! hlow
    rw [show j = 1 by omega] at e2
    exact h (e2.symm.trans ha.1)
  have rule := rules ha hjlo
  rw [Nat.sub_add_cancel hj1,e2] at rule
  by_cases hf : count a (j-1) (a (j-1)) = 1
  · have hax := rule.1 hf
    obtain ⟨hp',hb',_⟩ := term_bounds ha _ hjlo
    have rr : count a (a (j-1)) (a (a (j-1))) = 1 := by
      have hlt := rk_lt hp' (show a (j-1) < j by omega) (hax.symm.trans e2.symm)
      have := count_pos (a:=a) hp'
      omega
    have eql := first_distinct hp' hl1 rr r1 (hax.symm.trans e1.symm)
    have hseen : l-1+1 ∈ seen a N := mem_image.mpr ⟨j-1,mem_Icc.mpr ⟨hjlo,by omega⟩,by omega⟩
    have hit := seed_hit hu hlo (by omega) hv hseen
    rw [Nat.sub_add_cancel hl1,e1] at hit
    exact Or.inl hit
  have hr' : 2 ≤ count a (j-1) (a (j-1)) := by
    have := count_pos (a:=a) hjlo
    omega
  have eq := rule.2.1 hr' (le_of_not_gt (fun b => h (rule.2.2 hr' b)))
  have hn' : a (j-1) ≠ u := by
    intro ht
    have e : a (j-1) = a (l-1) := ht.trans hv.symm
    have hmul := eq.symm.trans (e1.symm.trans he)
    have ee : count a (j-1) (a (j-1)) = count a (l-1) (a (l-1)) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < a (l-1) by omega)
      exact (congrArg (count a (j-1) (a (j-1)) * ·) e.symm).trans hmul
    have := rk_unique hjlo hlo e ee
    rw [show j = l by omega] at r2
    omega
  exact Or.inr (prodFeed hjlo (by omega : j-1 ≤ N) hn' hr' eq)

lemma dirtySmall (ha : IsA377027 a) (hs : Safe a T) (hu : 2 ≤ u) (hH : 1 ≤ H) :
    Sparse a u H (fun N => #(dirty a u N)) := by
  apply small_tree ha hs (by omega) hH _ (seeds a u)
    (fun N => (filter_subset _ _).trans (seenSub ha)) (fun N => feedDirty ha hu)
  have aux : Sparse a u H (fun N => #(wrong a u N)+ #(off a u N)) :=
    combine (wrongSmall ha hs hu hH) (offSmall ha hs hu hH) (fun _ => le_rfl)
  apply combine aux (finiteCost (f:=fun _ => 1) 1 (fun _ => le_rfl))
  intro N
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))) _)
end Peaks

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset A377Sieve
namespace Peaks
variable {a : ℕ → ℕ} {u H T N : ℕ}

-- If x is a position carrying u and is introduced cleanly from u at
-- i+1, the copy rule puts u at i+2. Both i and i+2 cannot be divisible
-- by u unless u is two. In that case the shorter prefix suffices.
noncomputable def cost (a : ℕ → ℕ) (u N : ℕ) :=
  holes a u N ∪ dirty a u N ∪
  insert (a N) (((wrong a u N).image (fun i => a (i+1))) ∪
    ((wrong a u N).image (fun i => a (i-1))))

lemma cheap (ha : IsA377027 a) (hs : Safe a T) (hu : 2 ≤ u) (hH : 1 ≤ H) :
    Sparse a u H (fun N => #(cost a u N)) := by
  have hw := wrongSmall ha hs hu hH
  have hd := dirtySmall ha hs hu hH
  have hc : Sparse a u H (fun N => #(holes a u N ∪ dirty a u N)) :=
    combine (finiteCost u (fun N => holeBound (N:=N) ha hu)) hd (fun _ => card_union_le _ _)
  have hw2 : Sparse a u H (fun N => #(wrong a u N)+ #(wrong a u N)) :=
    combine hw hw (fun _ => le_rfl)
  have hw3 : Sparse a u H (fun N => #(wrong a u N)+ #(wrong a u N)+1) :=
    combine hw2 (finiteCost (f:=fun _ => 1) 1 (fun _ => le_rfl)) (fun _ => le_rfl)
  refine combine hc hw3 ?_
  intro N
  exact (card_union_le _ _).trans (Nat.add_le_add_left ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) _)) _)

lemma paired (ha : IsA377027 a) (hu : 2 ≤ u) {x : ℕ}
    (hx : x ∈ occ a u N) (hn : x ∉ cost a u N) :
    u = 2 ∧ x ≤ 2 * count a N u := by
  obtain ⟨hl,hr⟩ := not_or.mp (mt mem_union.mpr hn)
  obtain ⟨hh,hd⟩ := not_or.mp (mt mem_union.mpr hl)
  have hm : x ∈ seen a N := by_contra (fun he => hh (mem_sdiff.mpr ⟨hx,he⟩))
  obtain ⟨h1,i,hi,hiN,hv,he⟩ := cleanOf hm hd
  have rr : count a (i+1) (a (i+1)) = 1 := by
    have := count_pos (a:=a) (show 1 ≤ i+1 by omega)
    have h := count_mono (a:=a) (v:=a (i+1)) hiN
    rw [he] at h this ⊢
    omega
  have hlt : i+1 < N := by
    by_contra! h
    exact hr (mem_insert.mpr (.inl (he.symm.trans (congrArg a (by omega)))))
  have ha2 : a (i+1+1) = u :=
    ((rules ha (by omega : 1 ≤ i+1)).1 rr).trans
      ((congrArg a he).trans (mem_filter.mp hx).2)
  have di : u ∣ i := by
    by_contra h
    have wi : i ∈ wrong a u N :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,hv⟩,h⟩
    exact hr (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,wi,he⟩)))
  have di2 : u ∣ i + 2 := by
    by_contra h
    have wi : i+2 ∈ wrong a u N :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ha2⟩,h⟩
    exact hr (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i+2,wi,he⟩)))
  have h2 := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right di).mp di2)
  have hu2 : u = 2 := by omega
  have e := (product_of_new ha hi rr).2.2
  rw [hv,he] at e
  have := count_mono (a:=a) (v:=u) (show i ≤ N by omega)
  rw [hu2] at e this ⊢
  omega

lemma density (ha : IsA377027 a) (hs : Safe a T) (hu : 2 ≤ u) (D : ℕ) :
    ∃ B, ∀ N ≥ B, D * count a N u < N := by
  obtain ⟨B,hB⟩ := cheap ha hs hu (show 1 ≤ D+1 by omega) (3*D)
  refine ⟨B, fun N hN => ?_⟩
  by_contra! high
  have hsmall := hB N hN (high.trans (Nat.mul_le_mul_right _ (by omega : D ≤ D+1)))
  have aux : 3 * count a N u ≤ 3 * #(cost a u N) + 2 * count a N u := by
    by_cases h : u = 2
    · subst u
      have hcover : #(occ a 2 N) ≤ #(cost a 2 N) + #(occ a 2 (2 * count a N 2)) := by
        refine ncard_cover fun i hi => ?_
        by_cases hc : i ∈ cost a 2 N
        · exact Or.inl hc
        obtain ⟨h,he⟩ := mem_filter.mp hi
        exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(paired ha hu hi hc).2⟩,he⟩)
      change count a N 2 ≤ #(cost a 2 N) + count a (2 * count a N 2) 2 at hcover
      have := twos_bound ha (2 * count a N 2)
      omega
    · have hcover : occ a u N ⊆ cost a u N :=
        fun _ hi => by_contra (fun hno => h (paired ha hu hi hno).1)
      have hh : count a N u ≤ #(cost a u N) := card_le_card hcover
      omega
  have hh := Nat.mul_le_mul_left D (show count a N u ≤ 3 * #(cost a u N) by omega)
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hh
  exact (not_lt_of_ge (high.trans hh)) hsmall
end Peaks

theorem OMA.solution : OMA.R_oeis_a377027_R1_H2_R3.H2 := by
  intro a ha T hs u hu D
  exact Peaks.density ha hs hu D
