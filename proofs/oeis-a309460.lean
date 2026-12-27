import OMAStatements.S_oeis_a309460
import Mathlib

/-!
# A309460 的同时增量

对任意上界 B，可以选择同一个大于 B 的乘数 n，使所有 1 ≤ m ≤ B
都满足 count (m*n) = count m + 1。我们对前缀与后缀的额外素数
分开计费，并且只对实际含有两个自由因子的部分使用二重调和和。
迭代该结论即可在整个有限区间上同时平移任意正整数次。
另由 n 与 3 互素可知素数 10*n+1 模 3 余 2，故它本身给出计数 1。

题目来源 https://oeis.org/A309460
本文件基于 @czm111111 的公开草稿，沿用其筛法思路、估计及下方注明的引理。
Source: https://github.com/lefttosolve2/open-math-agents/pull/273229
Source: https://github.com/czm111111/open-math-agents/blob/c5a97b15cb4d0d98a620f79c8cc79010292d31f3/proofs/oeis-a309460.lean
下方保留了 Erdős 6 及其所用解析数论结果的原始归属。
-/

-- 以下的三个估计的表述和十进制分段估计来自 @czm111111，PR #273229。
namespace DivisorConcatenation

open Finset Filter OMA.S_oeis_a309460

/-- Many rough integers whose tenfold successor is prime. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let Y := ((2 : ℕ) ^ (k ^ 20)) ^ (32 * k)
    let X := Y ^ (32 * k)
    X ≤ k ^ 44 * ((Ioc Y X).filter fun n =>
      n.Coprime Y.factorial ∧ (10 * n + 1).Prime).card

/-- Upper bound uniform in the two linear forms and in the endpoint. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let Y := ((2 : ℕ) ^ (k ^ 20)) ^ (32 * k)
    let X := Y ^ (32 * k)
    ∀ D u a b : ℕ, D ≤ X → 0 < u → 0 < a → 0 < b →
      u ≤ 100 * X ^ 4 → a ≤ 100 * X ^ 4 → b ≤ 100 * X ^ 4 → a ≠ u * b →
      k ^ 54 * ((Ioc Y D).filter fun t =>
        t.Coprime Y.factorial ∧ (u * t + 1).Prime ∧ (a * t + b).Prime).card ≤ D

/-- Harmonic mass above the roughness cutoff, including the unit. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let Y := ((2 : ℕ) ^ (k ^ 20)) ^ (32 * k)
    let X := Y ^ (32 * k)
    (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime Y.factorial), (n : ℝ)⁻¹) ≤ (k : ℝ) ^ 2


theorem decimal_bounds {v : ℕ} (hv : 0 < v) :
    v < 10 ^ (Nat.digits 10 v).length ∧ 10 ^ (Nat.digits 10 v).length ≤ 10 * v := by
  have hl := (Nat.digits_length_le_iff (b := 10) (by decide) v).mp le_rfl
  refine ⟨hl, ?_⟩
  generalize hc : (Nat.digits 10 v).length = l
  cases l with
  | zero => simp only [pow_zero]; omega
  | succ j =>
    rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 10)]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) v).mp (by omega)

private theorem coeff_bound {a X : ℕ} (hx : 1 ≤ X) (ha : a ≤ 10 * X * X * X) :
    a ≤ 100 * X ^ 4 := by
  calc
    _ ≤ 10 * X * X * X := ha
    _ = 10 * X ^ 3 := by ring
    _ ≤ 100 * X ^ 4 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right hx (by decide))

/-- When only the suffix takes a new factor, each decade of the argument
meets at most two decimal lengths. The cost sums geometrically. -/
private theorem suffix_bound {X Y K d e h : ℕ}
    (upper : ∀ D u a b : ℕ, D ≤ X → 0 < u → 0 < a → 0 < b →
      u ≤ 100 * X ^ 4 → a ≤ 100 * X ^ 4 → b ≤ 100 * X ^ 4 → a ≠ u * b →
      K * ((Ioc Y D).filter fun t =>
        t.Coprime Y.factorial ∧ (u * t + 1).Prime ∧ (a * t + b).Prime).card ≤ D)
    (hd : 0 < d) (hdX : d ≤ X) (he : 0 < e) (heX : e ≤ X) (hh : 0 < h)
    (hX : h ≤ X) (D : ℕ) (hD : D ≤ X) :
    K * ((Ioc Y D).filter fun t => t.Coprime Y.factorial ∧
      (10*h*t+1).Prime ∧ (concat d (e*t)).Prime).card ≤ 3*D := by
  let good := fun t : ℕ => t.Coprime Y.factorial ∧
    (10*h*t+1).Prime ∧ (concat d (e*t)).Prime
  let _ : DecidablePred good := fun t => by unfold good; infer_instance
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases hz : D = 0
    · subst D; simp
    let part (j : ℕ) := ((Ioc Y D).filter good).filter fun t =>
      (Nat.digits 10 (e*t)).length = j
    have hpart (j : ℕ) : K * (part j).card ≤ D := by
      by_cases hn : (part j).Nonempty
      · obtain ⟨t,ht⟩ := hn
        obtain ⟨ht,hlen⟩ := mem_filter.mp ht
        obtain ⟨ht,_⟩ := mem_filter.mp ht
        obtain ⟨ht0,htD⟩ := mem_Ioc.mp ht
        have ht' : 0 < t := by omega
        have hx : 1 ≤ X := hd.trans_le hdX
        have hv := decimal_bounds (Nat.mul_pos he ht')
        rw [hlen] at hv
        have hne : e ≠ 10*h*(d*10^j) := by
          have h1 : e < 10^j := (Nat.le_mul_of_pos_right _ ht').trans_lt hv.1
          have h2 : 10^j ≤ d*10^j := Nat.le_mul_of_pos_left _ hd
          exact ne_of_lt ((h1.trans_le h2).trans_le (Nat.le_mul_of_pos_left _ (by positivity)))
        have hu : 10*h ≤ 100*X^4 := by
          apply coeff_bound hx
          exact (Nat.mul_le_mul_left 10 hX).trans
            ((Nat.le_mul_of_pos_right _ hx).trans (Nat.le_mul_of_pos_right _ hx))
        have ha : e ≤ 100*X^4 := by
          apply coeff_bound hx
          exact heX.trans ((Nat.le_mul_of_pos_left X (by decide : 0 < 10)).trans
            ((Nat.le_mul_of_pos_right _ hx).trans (Nat.le_mul_of_pos_right _ hx)))
        have hb : d*10^j ≤ 100*X^4 := by
          apply coeff_bound hx
          calc
            _ ≤ d*(10*(e*t)) := Nat.mul_le_mul_left _ hv.2
            _ ≤ X*(10*(X*X)) := Nat.mul_le_mul hdX
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul heX (htD.trans hD)))
            _ = _ := by ring
        refine le_trans (Nat.mul_le_mul_left K (card_le_card ?_))
          (upper D (10*h) e (d*10^j) hD (by positivity) he (by positivity) hu ha hb hne)
        intro r hr
        obtain ⟨hr,hl⟩ := mem_filter.mp hr
        obtain ⟨hr,hc,hp,hq⟩ := mem_filter.mp hr
        unfold concat at hq
        rw [hl, add_comm] at hq
        exact mem_filter.mpr ⟨hr,hc,hp,hq⟩
      · simp [not_nonempty_iff_eq_empty.mp hn]
    let L := (Nat.digits 10 (e*D)).length
    have sub : (Ioc Y D).filter good ⊆
        (Ioc Y (D/10)).filter good ∪ (part L ∪ part (L-1)) := by
      intro t ht
      obtain ⟨ht',hg⟩ := mem_filter.mp ht
      obtain ⟨htY,htD⟩ := mem_Ioc.mp ht'
      by_cases hlo : t ≤ D/10
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨htY,hlo⟩,hg⟩))
      have hle := Nat.le_length_digits_le 10 (e*t) (e*D) (Nat.mul_le_mul_left _ htD)
      have hge : L ≤ (Nat.digits 10 (e*t)).length + 1 := by
        apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
        rw [pow_succ]
        calc
          e*D < e*(t*10) := Nat.mul_lt_mul_of_pos_left (by omega) he
          _ = (e*t)*10 := by ring
          _ < _ := Nat.mul_lt_mul_of_pos_right
            (decimal_bounds (Nat.mul_pos he (by omega : 0 < t))).1 (by decide)
      change (Nat.digits 10 (e*t)).length ≤ L at hle
      refine mem_union.mpr (Or.inr (mem_union.mpr ?_))
      by_cases heq : (Nat.digits 10 (e*t)).length = L
      · exact Or.inl (mem_filter.mpr ⟨ht,heq⟩)
      · exact Or.inr (mem_filter.mpr ⟨ht,by omega⟩)
    have hind := ih (D/10) (by omega) (by omega)
    change K * ((Ioc Y (D/10)).filter good).card ≤ _ at hind
    apply le_trans (Nat.mul_le_mul_left K ((card_le_card sub).trans
      ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))))
    rw [mul_add, mul_add]
    have := hpart L
    have := hpart (L-1)
    omega

/-- If the prefix takes a new factor, keep the suffix and cofactor fixed. -/
private theorem prefix_bound {X Y K d e s h : ℕ}
    (upper : ∀ D u a b : ℕ, D ≤ X → 0 < u → 0 < a → 0 < b →
      u ≤ 100 * X ^ 4 → a ≤ 100 * X ^ 4 → b ≤ 100 * X ^ 4 → a ≠ u * b →
      K * ((Ioc Y D).filter fun t =>
        t.Coprime Y.factorial ∧ (u * t + 1).Prime ∧ (a * t + b).Prime).card ≤ D)
    (hYX : Y ≤ X) (hd : 0 < d) (hdY : d ≤ Y) (he : 0 < e) (heX : e ≤ X)
    (hs : 0 < s) (hsX : s ≤ X) (hh : 0 < h) :
    K * ((Ioc Y (X/h)).filter fun t => t.Coprime Y.factorial ∧
      (10*h*t+1).Prime ∧ (concat (d*t) (e*s)).Prime ∧
      ¬ (d*t = h*t ∧ e*s = 1)).card ≤ X/h := by
  by_cases hX : h ≤ X
  · let v := e*s
    let a := d*10^(Nat.digits 10 v).length
    have hv : 0 < v := Nat.mul_pos he hs
    have ha : 0 < a := by unfold a; positivity
    have heq (t : ℕ) : concat (d*t) (e*s) = a*t+v := by
      change d*t*10^(Nat.digits 10 v).length + v = _
      unfold a
      ring
    have hx : 1 ≤ X := he.trans_le heX
    have hdX := hdY.trans hYX
    have hvX : v ≤ X*X := Nat.mul_le_mul heX hsX
    by_cases hpar : a = 10*h*v
    · suffices (Ioc Y (X/h)).filter (fun t => t.Coprime Y.factorial ∧
          (10*h*t+1).Prime ∧ (concat (d*t) (e*s)).Prime ∧
          ¬ (d*t = h*t ∧ e*s = 1)) = ∅ by rw [this]; simp
      refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
      obtain ⟨_,_,hp,hp',hne⟩ := mem_filter.mp ht
      rw [heq, hpar, show 10*h*v*t+v = v*(10*h*t+1) by ring] at hp'
      have hv1 : v = 1 := by
        by_contra hbad
        exact Nat.not_prime_mul hbad hp.ne_one hp'
      have hd1 : d = h := by
        change d*10^(Nat.digits 10 v).length = _ at hpar
        rw [hv1] at hpar
        change d*10 = 10*h*1 at hpar
        omega
      exact hne ⟨by rw [hd1],hv1⟩
    have hu : 10*h ≤ 100*X^4 := by
      apply coeff_bound hx
      exact (Nat.mul_le_mul_left 10 hX).trans
        ((Nat.le_mul_of_pos_right _ hx).trans (Nat.le_mul_of_pos_right _ hx))
    have haX : a ≤ 100*X^4 := by
      apply coeff_bound hx
      calc
        a ≤ d*(10*v) := Nat.mul_le_mul_left _ (decimal_bounds hv).2
        _ ≤ X*(10*(X*X)) := by gcongr
        _ = _ := by ring
    have hv' : v ≤ 100*X^4 := by
      apply coeff_bound hx
      exact hvX.trans (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left X
        (by decide : 0 < 10)).trans (Nat.le_mul_of_pos_right _ hx)))
    refine le_trans (Nat.mul_le_mul_left K (card_le_card ?_))
      (upper (X/h) (10*h) a v (Nat.div_le_self ..) (by positivity) ha hv hu haX hv' hpar)
    intro t ht
    obtain ⟨ht,hr,hp,hq,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,hr,hp,(heq t) ▸ hq⟩
  · have hz : X/h = 0 := Nat.div_eq_of_lt (by omega)
    simp [hz]


/-! ## 同时控制所有小因子

对于每对旧因子 (d,e)，坏乘数分为两类。前缀含新因子时记 n = c*s*r，
以 r 为筛变量。只有后缀含新因子时直接写 n = c*s，以 s 为筛变量。
后者只需对 c 求和。
-/

private def rough (Y X : ℕ) :=
  (Ioc 0 X).filter fun n => n.Coprime Y.factorial

private def leftRows (Y X d e s c : ℕ) :=
  let h := c*s
  ((Ioc Y (X/h)).filter fun r => r.Coprime Y.factorial ∧
    (10*h*r+1).Prime ∧ (concat (d*r) (e*s)).Prime ∧
    ¬ (d*r = h*r ∧ e*s = 1)).image (h * ·)

private def rightRows (Y X d e c : ℕ) :=
  ((Ioc Y (X/c)).filter fun s => s.Coprime Y.factorial ∧
    (10*c*s+1).Prime ∧ (concat d (e*s)).Prime).image (c * ·)

private def exceptions (Y X d e : ℕ) :=
  let T := rough Y X
  ((T ×ˢ T).biUnion fun z => leftRows Y X d e z.1 z.2) ∪
    (T.biUnion fun c => rightRows Y X d e c)

private lemma sumBudget {α : Type} {K : ℕ} (I : Finset α)
    (f : α → Finset ℕ) (w : α → ℝ)
    (hf : ∀ i ∈ I, (K : ℝ) * (f i).card ≤ w i) :
    (K : ℝ) * (I.biUnion f).card ≤ ∑ i ∈ I, w i := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_biUnion_le (s := I) (t := f))) (Nat.cast_nonneg K)) ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  exact sum_le_sum hf

private lemma rowCost {K X h C : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (hb : K * S.card ≤ C * (X/h)) :
    (K : ℝ) * (S.image (h * ·)).card ≤ C * (X : ℝ) * (h : ℝ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  norm_cast
  exact (Nat.mul_le_mul_right h ((Nat.mul_le_mul_left K card_image_le).trans hb)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (Nat.div_mul_le_self ..))

private abbrev Upper (Y X K : ℕ) : Prop :=
  ∀ D u a b : ℕ, D ≤ X → 0 < u → 0 < a → 0 < b →
    u ≤ 100 * X ^ 4 → a ≤ 100 * X ^ 4 → b ≤ 100 * X ^ 4 → a ≠ u * b →
    K * ((Ioc Y D).filter fun t =>
      t.Coprime Y.factorial ∧ (u*t+1).Prime ∧ (a*t+b).Prime).card ≤ D

set_option maxHeartbeats 800000 in
private lemma budget {Y X K d e : ℕ} (hu : Upper Y X K) (hy : Y ≤ X)
    (hd : d ∈ Ioc 0 Y) (he : e ∈ Ioc 0 Y) :
    let W := ∑ i ∈ rough Y X, (i : ℝ)⁻¹
    (K : ℝ) * (exceptions Y X d e).card ≤ X * (W^2 + 3*W) := by
  obtain ⟨hd,hd'⟩ := mem_Ioc.mp hd
  obtain ⟨he,he'⟩ := mem_Ioc.mp he
  let T := rough Y X
  let W := ∑ i ∈ T, (i : ℝ)⁻¹
  have hT {i : ℕ} (hi : i ∈ T) : 0 < i ∧ i ≤ X := mem_Ioc.mp (mem_filter.mp hi).1
  have l : (K : ℝ) * ((T ×ˢ T).biUnion fun z => leftRows Y X d e z.1 z.2).card ≤
      X * W^2 := by
    refine (sumBudget (T ×ˢ T) (fun z => leftRows Y X d e z.1 z.2) (fun z => (X : ℝ) * ((z.1 : ℝ)⁻¹ * (z.2 : ℝ)⁻¹)) ?_).trans ?_
    · rintro ⟨s,c⟩ hz
      obtain ⟨hs,hc⟩ := mem_product.mp hz
      have b := prefix_bound hu hy hd hd' he (he'.trans hy) (hT hs).1 (hT hs).2
        (Nat.mul_pos (hT hc).1 (hT hs).1)
      simpa only [leftRows, Nat.cast_mul, Nat.cast_one, one_mul, mul_inv_rev] using
        (rowCost (C := 1) (Nat.mul_pos (hT hc).1 (hT hs).1) (by rw [one_mul]; exact b)
          (K := K) (X := X) (S := (Ioc Y (X/(c*s))).filter fun r =>
            r.Coprime Y.factorial ∧ (10*(c*s)*r+1).Prime ∧
            (concat (d*r) (e*s)).Prime ∧ ¬ (d*r = c*s*r ∧ e*s = 1)))
    · rw [← mul_sum, sum_product, sq]
      simp only [W, ← mul_sum, ← sum_mul]
      exact le_rfl
  have r : (K : ℝ) * (T.biUnion fun c => rightRows Y X d e c).card ≤ 3 * X * W := by
    refine (sumBudget T (rightRows Y X d e) (fun c : ℕ => 3 * (X : ℝ) * (c : ℝ)⁻¹) ?_).trans ?_
    · intro c hc
      simpa only [rightRows, Nat.cast_ofNat] using rowCost (hT hc).1
        (suffix_bound hu hd (hd'.trans hy) he (he'.trans hy) (hT hc).1 (hT hc).2
          (X/c) (Nat.div_le_self ..))
    · rw [← mul_sum]
  dsimp only [exceptions]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le ..))
    (Nat.cast_nonneg K)).trans ?_
  rw [Nat.cast_add, mul_add]
  exact (add_le_add l r).trans_eq (by change _ = (X : ℝ) * (W^2 + 3*W); ring)


-- 互素性与插入单个有序对的引理来源同上，@czm111111，PR #273229。
private theorem prime_cop {d e r s : ℕ} (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hs : 0 < s) (hp : (concat (d*r) (e*s)).Prime) : r.Coprime s := by
  have hc : r.gcd s ∣ concat (d*r) (e*s) :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left r s) d) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right r s) e)
  rcases (Nat.dvd_prime hp).mp hc with h|h
  · exact h
  have hlo := Nat.le_of_dvd hs (Nat.gcd_dvd_right r s)
  have hz : s ≤ e*s := Nat.le_mul_of_pos_left _ he
  have : 0 < d*r*10^(Nat.digits 10 (e*s)).length := by positivity
  unfold concat at h
  omega

private theorem beyond {t Y : ℕ} (ht : 0 < t) (h : t.Coprime Y.factorial) (hne : t ≠ 1) :
    Y < t :=
  lt_of_not_ge fun hle => hne (h.eq_one_of_dvd (Nat.dvd_factorial ht hle))

private theorem exact_extension {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hp : (10*n+1).Prime)
    (only : ∀ d ∈ m.divisors, ∀ e ∈ m.divisors, ∀ r s : ℕ,
      r*s ∣ n → (r ≠ 1 ∨ s ≠ 1) → (concat (d*r) (e*s)).Prime →
      d*r = n ∧ e*s = 1) :
    count (m*n) = count m + 1 := by
  let old := (m.divisors ×ˢ m.divisors).filter fun z => (concat z.1 z.2).Prime
  have hn : 0 < n := by omega
  have hmn' := Nat.mul_pos hm hn
  have hnold : (n,1) ∉ old := by
    intro h
    have := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (mem_product.mp (mem_filter.mp h).1).1)
    omega
  have he : (((m*n).divisors ×ˢ (m*n).divisors).filter fun z =>
      (concat z.1 z.2).Prime) = insert (n,1) old := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hmem,hp'⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hmem
      obtain ⟨d,r,hd,hr,rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors ha)
      obtain ⟨e,s,he,hs,rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hb)
      have hdm := Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩
      have hem := Nat.mem_divisors.mpr ⟨he,hm.ne'⟩
      by_cases hnew : r ≠ 1 ∨ s ≠ 1
      · have hc := prime_cop (Nat.pos_of_mem_divisors hdm) (Nat.pos_of_mem_divisors hem)
          (Nat.pos_of_dvd_of_pos hr hn) (Nat.pos_of_dvd_of_pos hs hn) hp'
        exact mem_insert.mpr (Or.inl (Prod.ext_iff.mpr
          (only d hdm e hem r s (hc.mul_dvd_of_dvd_of_dvd hr hs) hnew hp')))
      · push Not at hnew
        obtain ⟨rfl,rfl⟩ := hnew
        simp only [mul_one] at hp' ⊢
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_product.mpr ⟨hdm,hem⟩,hp'⟩)
    · intro h
      rcases mem_insert.mp h with hh | hh
      · obtain ⟨ha,hb⟩ := Prod.mk.inj hh
        subst a b
        refine mem_filter.mpr ⟨mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left ..,hmn'.ne'⟩,
            Nat.mem_divisors.mpr ⟨one_dvd _,hmn'.ne'⟩⟩,?_⟩
        change (n*10+1).Prime
        rwa [mul_comm]
      · obtain ⟨hmem,hp'⟩ := mem_filter.mp hh
        obtain ⟨ha,hb⟩ := mem_product.mp hmem
        have sub (x : ℕ) (hx : x ∈ m.divisors) : x ∈ (m*n).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _,hmn'.ne'⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a ha, sub b hb⟩,hp'⟩
  unfold count
  rw [he, card_insert_of_notMem hnold]


/-- 一个乘数若避开了给定 d,e 的例外集，则不论旧整数为何，
这两个因子只可能给出指定的新对。 -/
private lemma uniqueNew {Y X n d e : ℕ} (hn : n ∈ Ioc Y X) (hc : n.Coprime Y.factorial)
    (hp : (10*n+1).Prime) (hout : n ∉ exceptions Y X d e)
    (r s : ℕ) (hrs : r*s ∣ n) (h : r ≠ 1 ∨ s ≠ 1)
    (hq : (concat (d*r) (e*s)).Prime) : d*r = n ∧ e*s = 1 := by
  obtain ⟨hnY,hnX⟩ := mem_Ioc.mp hn
  have hn0 := Nat.zero_lt_of_lt hnY
  have factor {t : ℕ} (ht : t ∣ n) : t ∈ rough Y X :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos ht hn0,
      (Nat.le_of_dvd hn0 ht).trans hnX⟩,hc.of_dvd_left ht⟩
  have split {t u : ℕ} (ht : t ≠ 1) (heq : u*t = n) :
      t ∈ Ioc Y (X/u) ∧ t.Coprime Y.factorial ∧ (10*u*t+1).Prime := by
    have ht' : t ∣ n := heq ▸ dvd_mul_left t u
    have hu : u ∣ n := heq ▸ dvd_mul_right u t
    have htc := hc.of_dvd_left ht'
    refine ⟨mem_Ioc.mpr ⟨beyond (Nat.pos_of_dvd_of_pos ht' hn0) htc ht, ?_⟩, htc, ?_⟩
    · rwa [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hu hn0), mul_comm, heq]
    · rwa [mul_assoc, heq]
  obtain ⟨c,hc'⟩ := hrs
  have cc := factor (show c ∣ n from ⟨r*s, hc'.trans (mul_comm ..)⟩)
  by_contra hn'
  apply hout
  apply mem_union.mpr
  by_cases hr : r = 1
  · subst r
    rw [one_mul, mul_comm] at hc'
    rw [mul_one] at hq
    obtain ⟨ha,hb,hp'⟩ := split (h.resolve_left (by simp)) hc'.symm
    exact Or.inr (mem_biUnion.mpr ⟨c,cc,mem_image.mpr
      ⟨s,mem_filter.mpr ⟨ha,hb,hp',hq⟩,hc'.symm⟩⟩)
  · have hh : c*s*r = n := by rw [hc']; ac_rfl
    have ss := factor (show s ∣ n from ⟨c*r, by rw [← hh]; ac_rfl⟩)
    obtain ⟨ha,hb,hp'⟩ := split hr hh
    exact Or.inl (mem_biUnion.mpr ⟨(s,c),mem_product.mpr ⟨ss,cc⟩,mem_image.mpr
      ⟨r,mem_filter.mpr ⟨ha,hb,hp',hq,by change ¬ (d*r = c*s*r ∧ e*s = 1); rwa [hh]⟩,hh⟩⟩)


/-- 由筛得到的素数 p = 10*n+1 模 3 必余 2。 -/
private lemma unitCount {n : ℕ} (hn : 3 < n) (hc : n.Coprime 3) (hp : (10*n+1).Prime) :
    count (10*n+1) = 1 := by
  let p := 10*n+1
  have h3 : 3 < p := by unfold p; omega
  have h2 : p % 3 = 2 := by
    have hna : ¬ 3 ∣ n := fun h => by
      have := hc.symm.eq_one_of_dvd h
      omega
    have hpa : ¬ 3 ∣ p := fun h => by
      have := (Nat.dvd_prime hp).mp h
      unfold p at *
      omega
    unfold p at *
    omega
  have mixed (a b : ℕ) (ha : 3 < a ∨ 3 < b) (hab : (a+b)%3 = 0) :
      ¬(concat a b).Prime := by
    intro h
    have dvd : 3 ∣ concat a b := by
      apply Nat.dvd_of_mod_eq_zero
      unfold concat
      rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [show 10 % 3 = 1 by decide, one_pow, show 1 % 3 = 1 by decide,
        mul_one, Nat.mod_mod, ← Nat.add_mod]
      exact hab
    have hle := Nat.le_mul_of_pos_right a (show 0 < 10 ^ (Nat.digits 10 b).length by positivity)
    have := (Nat.dvd_prime h).mp dvd
    unfold concat at this
    omega
  have h1 := mixed p 1 (Or.inl h3) (by omega)
  have h2' := mixed 1 p (Or.inr h3) (by omega)
  have hpp : ¬ (concat p p).Prime := by
    intro h
    have := (Nat.dvd_prime h).mp (show p ∣ concat p p from dvd_add (dvd_mul_right ..) dvd_rfl)
    have : 0 < p * 10 ^ (Nat.digits 10 p).length := by positivity
    unfold concat at *
    omega
  change count p = 1
  have he : ((p.divisors ×ˢ p.divisors).filter fun z => (concat z.1 z.2).Prime) = {(1,1)} := by
    have hpp' : p.Prime := hp
    have h11 : (concat 1 1).Prime := by decide
    ext ⟨a,b⟩
    simp only [hpp'.divisors, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    grind
  unfold count
  rw [he, card_singleton]

/-- 对所有不超过 B 的整数，一次排除全部可能产生干扰的因子对。 -/
private lemma chooseStep (lower : H1) (upper : H2) (harm : H3) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ count (10*n+1) = 1 ∧
      ∀ m : ℕ, 0 < m → m ≤ B → count (m*n) = count m + 1 := by
  obtain ⟨k,hk,hl,hu,hw⟩ := ((eventually_ge_atTop (B+5)).and
    (lower.and (upper.and harm))).exists
  let Y := ((2 : ℕ) ^ (k ^ 20)) ^ (32*k)
  let X := Y ^ (32*k)
  let A := (Ioc Y X).filter fun n => n.Coprime Y.factorial ∧ (10*n+1).Prime
  let D := Ioc 0 B
  let E := (D ×ˢ D).biUnion fun z => exceptions Y X z.1 z.2
  let W := ∑ i ∈ rough Y X, (i : ℝ)⁻¹
  have hk0 : 0 < k := by omega
  have hky : k ≤ Y := (Nat.lt_two_pow_self (n := k)).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_self_pow (by decide : 20 ≠ 0) k)).trans
      (Nat.le_self_pow (by omega : 32*k ≠ 0) _))
  have hyx : Y ≤ X := Nat.le_self_pow (by omega) _
  have hx : 0 < X := hk0.trans_le (hky.trans hyx)
  have hb : B ≤ Y := by omega
  change X ≤ k^44 * A.card at hl
  change Upper Y X (k^54) at hu
  change W ≤ (k : ℝ)^2 at hw
  have hw0 : 0 ≤ W := sum_nonneg fun i _ => by positivity
  have hD {d : ℕ} (hd : d ∈ D) : d ∈ Ioc 0 Y :=
    mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hb⟩
  have he : ((k^54 : ℕ) : ℝ) * E.card ≤ (B : ℝ)^2 * (X * (W^2 + 3*W)) := by
    refine (sumBudget (D ×ˢ D) (fun z => exceptions Y X z.1 z.2)
      (fun _ => (X : ℝ) * (W^2 + 3*W)) ?_).trans ?_
    · intro z hz
      obtain ⟨hd,he⟩ := mem_product.mp hz
      exact budget hu hyx (hD hd) (hD he)
    · simp [D, sq]
  have he' : k^54 * E.card ≤ B^2 * (X * (k^4 + 3*k^2)) := by
    have hw' : W^2 + 3*W ≤ (k : ℝ)^4 + 3*k^2 := by
      rw [show (k : ℝ)^4 = ((k : ℝ)^2)^2 by ring]
      gcongr
    have : ((k^54 : ℕ) : ℝ) * E.card ≤ (B : ℝ)^2 * (X * ((k : ℝ)^4 + 3*k^2)) :=
      he.trans (by gcongr)
    exact_mod_cast this
  have smaller : E.card < A.card := by
    have ht : k^54 * E.card < k^54 * A.card := by
      calc
        _ ≤ B^2 * (X * (k^4 + 3*k^2)) := he'
        _ ≤ k^2 * (X * (k^4 + 3*k^4)) := by
          have : B ≤ k := by omega
          gcongr
          omega
        _ = 4 * k^6 * X := by ring
        _ < k^4 * k^6 * X := by
          have : 4 < k^4 := lt_of_lt_of_le (by omega : 4 < k) (Nat.le_self_pow (by decide) k)
          gcongr
        _ ≤ k^4 * k^6 * (k^44 * A.card) := Nat.mul_le_mul_left _ hl
        _ = _ := by ring
    exact lt_of_not_ge fun h => ht.not_ge (Nat.mul_le_mul_left _ h)
  obtain ⟨n,hn,hout⟩ := exists_mem_notMem_of_card_lt_card smaller
  obtain ⟨hn,hc,hp⟩ := mem_filter.mp hn
  have hnY := (mem_Ioc.mp hn).1
  refine ⟨n,hb.trans_lt hnY,unitCount (by omega)
    (hc.of_dvd_right (Nat.dvd_factorial (by decide) (by omega))) hp,?_⟩
  intro m hm hmB
  apply exact_extension hm (hmB.trans_lt (hb.trans_lt hnY)) hp
  intro d hd e he
  have hdiv {z : ℕ} (hz : z ∈ m.divisors) : z ∈ D :=
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hz,
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hz)).trans hmB⟩
  exact uniqueNew hn hc hp (fun h => hout (mem_biUnion.mpr
    ⟨(d,e),mem_product.mpr ⟨hdiv hd,hdiv he⟩,h⟩))

/-- 迭代时把上界改成 B*n，从而保留整个区间上的等式。 -/
theorem translate (lower : H1) (upper : H2) (harm : H3) (j B : ℕ) :
    ∃ n : ℕ, B < n ∧ ∀ m : ℕ, 0 < m → m ≤ B →
      count (m*n) = count m + (j+1) := by
  induction j with
  | zero =>
    obtain ⟨n,hn,_,h⟩ := chooseStep lower upper harm B
    exact ⟨n,hn,h⟩
  | succ j ih =>
    obtain ⟨n,hn,h⟩ := ih
    obtain ⟨q,hq,_,h'⟩ := chooseStep lower upper harm (B*n)
    have hq0 := Nat.zero_lt_of_lt hq
    refine ⟨n*q, hn.trans_le (Nat.le_mul_of_pos_right n hq0), ?_⟩
    intro m hm hB
    rw [← mul_assoc, h' _ (Nat.mul_pos hm (Nat.zero_lt_of_lt hn)) (Nat.mul_le_mul_right _ hB),
      h _ hm hB, Nat.add_assoc]

theorem solve (lower : H1) (upper : H2) (harm : H3) :
    type_of% @OMA.S_oeis_a309460.main := by
  have big (n : ℕ) (hn : 1 ≤ n) (B : ℕ) : ∃ m : ℕ, B < m ∧ count m = n := by
    match n with
    | 0 => omega
    | 1 =>
      obtain ⟨m,hm,h,_⟩ := chooseStep lower upper harm B
      exact ⟨10*m+1, by omega, h⟩
    | j+2 =>
      obtain ⟨m,hm,h⟩ := translate lower upper harm j (B+1)
      have h1 := h 1 (by decide) (by omega)
      rw [one_mul, show count 1 = 1 by decide] at h1
      exact ⟨m,by omega,by omega⟩
  refine ⟨fun n hn => big n hn 0,fun n hn => Set.infinite_of_forall_exists_gt ?_⟩
  intro B
  obtain ⟨m,hm,h⟩ := big n hn B
  exact ⟨m,⟨Nat.zero_lt_of_lt hm,h⟩,hm⟩

end DivisorConcatenation

-- 以下调和和估计和 RoughSieve 各节沿用 @czm111111 的证明。
-- Source: https://github.com/czm111111/open-math-agents/blob/c5a97b15cb4d0d98a620f79c8cc79010292d31f3/proofs/oeis-a309460.lean#L545-L9351
namespace DivisorConcatenation

/-!
Pair a rough number with an integer up to the cutoff. These products are
distinct, since the rough number is coprime to every possible small factor.
Their reciprocal sum is bounded by a single harmonic number.
-/

open Finset Filter Real

private theorem harmonic_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem mass_bound (Y X : ℕ) :
    (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime Y.factorial), (n : ℝ)⁻¹) *
      harmonic Y ≤ harmonic (X*Y) := by
  let S := (Ioc 0 X).filter fun n => n.Coprime Y.factorial
  let T := S ×ˢ Icc 1 Y
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hdiv {r s t u : ℕ} (hr : r ∈ S) (hu : u ∈ Icc 1 Y)
      (he : r*s=t*u) : r ∣ t := by
    have hc : r.Coprime u := (mem_filter.mp hr).2.of_dvd_right
      (Nat.dvd_factorial (mem_Icc.mp hu).1 (mem_Icc.mp hu).2)
    exact hc.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_right ..)
  have inj : Set.InjOn f T := by
    rintro ⟨r,s⟩ hrs ⟨t,u⟩ htu he
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    obtain ⟨ht,hu⟩ := mem_product.mp htu
    have hrt := Nat.dvd_antisymm (hdiv hr hu he) (hdiv ht hs he.symm)
    change r*s = t*u at he
    change r = t at hrt
    subst t
    exact Prod.ext rfl ((Nat.mul_left_cancel (mem_Ioc.mp (mem_filter.mp hr).1).1) he)
  have sub : T.image f ⊆ Icc 1 (X*Y) := by
    intro z hz
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hr,hs⟩ := mem_product.mp h
    obtain ⟨hr0,hrX⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    obtain ⟨hs1,hsY⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨Nat.mul_pos hr0 hs1,Nat.mul_le_mul hrX hsY⟩
  rw [harmonic_real, harmonic_real]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  rw [sum_image inj]
  unfold T f
  rw [sum_product, sum_mul]
  exact le_of_eq (sum_congr rfl fun r hr => by
    rw [mul_sum]; simp [mul_inv_rev,mul_comm])

theorem harmonic_estimate : H3 := by
  filter_upwards [eventually_ge_atTop 34] with k hk
  let Y := ((2 : ℕ) ^ (k ^ 20)) ^ (32 * k)
  let X := Y ^ (32 * k)
  have hy : 1 ≤ Y := by change 0 < Y; unfold Y; positivity
  have hp : 0 < (Y : ℝ) := by exact_mod_cast hy
  have h1 : (1 : ℝ) ≤ harmonic Y := by
    rw [harmonic_real]
    simpa using (single_le_sum (f := fun i : ℕ => (i : ℝ)⁻¹) (by intros; positivity)
      (mem_Icc.mpr ⟨le_rfl, hy⟩ : 1 ∈ Icc 1 Y))
  have hl : log Y ≤ harmonic Y :=
    (log_le_log hp (Nat.cast_le.mpr (Nat.le_succ Y))).trans (log_add_one_le_harmonic Y)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < harmonic Y by linarith)
  refine (mass_bound Y X).trans ((harmonic_le_one_add_log _).trans ?_)
  have he : X*Y = Y^(32*k+1) := (pow_succ _ _).symm
  rw [he, Nat.cast_pow, Real.log_pow]
  have hs : (32 * k + 2 : ℝ) ≤ (k : ℝ)^2 := by
    have hk' : (34:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  push_cast
  calc
    _ ≤ (32 * k + 2 : ℝ) * harmonic Y := by
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by linarith)

end DivisorConcatenation

/-! ## Analytic background and the upper Mertens estimate -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43aa0d268e8256e65eeed6e6f847c61ab7e0a836/proofs/Erdos6.erdos_6.variants.increasing.lean
-- We reuse its proof of Bombieri–Vinogradov through PrimeCluster.primeBV,
-- and its upper Mertens estimate MaynardH2.sifted_euler_product_le.
--
-- Attribution:
-- * Bombieri-Vinogradov and Maynard-Tao affine cluster sieve adapted from merged
--   proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean (shortened from
--   Kay0k1), using merged proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H1.lean
--   (adapted from OpenAI OAI.NumberTheory.PrimeGaps, commit
--   3344da59991ed94f9ba711217b29c1d760badfa6, Apache 2.0), merged
--   proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (by mucoucah), and merged
--   reductions/Erdos427.erdos_427.variants.shiu.R2.H1.R1.lean.
-- * Exponentially spaced k! * 2^i offsets and CRT covering deduction adapted from
--   merged reductions/Erdos6.erdos_6.variants.increasing.R1.lean (by Need17Bread).

noncomputable section

open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le

abbrev DirChar (q : ℕ) := DirichletCharacter ℂ q

variable {ι : Type*}
variable {E : Type*}
variable {β : Type*}
variable {α : Type*}
variable {Q X q n N L k r p W d ν : ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l : ℝ}
variable {T : Finset ℕ}
variable {s : ℂ}
variable [NeZero q]
variable [Fintype ι]
variable [DecidableEq ι]
variable [Fintype E]
variable [DecidableEq E]
variable [Fintype β]
variable [DecidableEq β]
variable [Fintype α]
variable [DecidableEq α]

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divMult (k n:ℕ):ℕ:= (arithZeta^k) n
lemma divMult_succ (k n:ℕ) :
   divMult (k+1) n = ∑ d ∈ n.divisors, divMult k d:= by
 simp only [divMult, pow_succ, ArithmeticFunction.mul_zeta_apply]
-- Both divisor estimates use the same injection (q,d) ↦ (d,q/d).
lemma divisorPair_embedding (Q : ℕ) :
    let s := (IccF 1 Q).sigma fun q => q.divisors
    let e := fun x : (a : ℕ) × ℕ => (x.2, x.1/x.2)
    (∀ x ∈ s, e x ∈ (IccF 1 Q) ×ˢ (IccF 1 Q)) ∧ Set.InjOn e s := by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 constructor
 ·
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩:= mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
    obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
    have hd0:0 < d:= pos_of_dvd_of_pos hdq hq1
    have hdle:d ≤ q:= le_of_dvdN hq1 hdq
    have hdivpos:0 < q/d:= Nat.div_pos hdle hd0
    exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0, hdle.trans hqQ⟩,
      memIccF.mpr ⟨hdivpos, (div_le_selfN q d).trans hqQ⟩⟩
 ·
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:= mem_sigma.mp hx
    obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
    have hed:d = d':= congrArg Prod.fst he
    have heq:q/d = q'/d':= congrArg Prod.snd he
    have hdq:d ∣ q:= (mem_divisors.mp hd).1
    have hdq':d' ∣ q':= (mem_divisors.mp hd').1
    have hqq:q = q':= by rw [← div_mul_cancelN hdq, ← div_mul_cancelN hdq', heq, hed]
    subst d'
    subst q'
    rfl
lemma recip_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 obtain ⟨he_mem, he_inj⟩ := divisorPair_embedding Q
 have hsum:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) =
     ∑ x ∈ s, f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div, ← cast_mul, Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _ ≤ ∑ x ∈ t, f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _ = _:= by
     simp only [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum,
       harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     rw [sum_comm]
lemma sum_divMult_recip_le (k Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (divMult k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have hQ1 := one_le_iff_ne_zeroN.mpr hQ
     simp [divMult, ArithmeticFunction.one_apply, ite_div, hQ1]
 | succ k ih =>
   have h:= recip_div_sum_le (fun n => (divMult k n:ℝ))
     (fun n => cast_nonneg _) Q
   simp [divMult_succ] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     exact sum_nonneg fun _ _ => inv_nonneg.mpr (cast_nonneg _))
def residueSlice (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n ∈ (IocF L U).filter (fun n => n % q = c), f n
def residuePrefix (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 residueSlice f 0 Y q c

def endptError (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c => if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma endptClassError_le (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:Nat.Coprime c q) :
   |residuePrefix mangoldt X q c-(X:ℝ)/q.totient| ≤
     (endptError X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c => if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop, NNReal.coe_mk, floor_natCast, endptError] using hr
def BombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ b:ℝ, 0 < b ∧ ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x →
     (∑ q ∈ IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (endptError x q:ℝ)) ≤ M*x*(realLog x)^(-A)
lemma harm_le_twice_log (hQX:Q ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   (harmonic Q:ℝ) ≤ 2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):= by
   simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith

open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def primeCharPrefix (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, χ (n:ZMod q)*(mangoldt n:ℂ)
def primeCharError (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ :=
 primeCharPrefix x χ-if χ=1 then (x:ℂ) else 0
lemma char_prefix_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharPrefix x χ=
     (q.totient:ℂ)*(residuePrefix mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu := (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold primeCharPrefix
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp [residuePrefix, residueSlice, sum_filter, mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma char_error_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharError x χ=
     (q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu := (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [primeCharError,mul_sub,sum_sub_distrib]
 rw [char_prefix_orthogonality x hq hc hcop]
 simp [Finset.sum_ite_eq', MulChar.one_apply huinv]
 push_cast
 field_simp
lemma endptClassError_le_char_sum (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:DirChar q, ‖primeCharError x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= char_error_orthogonality x hq hc hcop
 calc
   _ = ‖(q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharError x χ‖:= congrArg norm hh.symm
   _ ≤ ∑ χ:DirChar q, ‖χ (c:ZMod q)⁻¹*primeCharError x χ‖:= norm_sum_le _ _
   _ ≤ _:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def charMeanError (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:DirChar q, ‖primeCharError x χ‖)/(q.totient:ℝ)
lemma charMeanError_nonneg (x:ℝ) (q:ℕ):0≤charMeanError x q:= by
 unfold charMeanError
 positivity
lemma endptError_le_charMeanError (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤charMeanError x q:= by
 change (endptError x q:ℝ)≤(⟨charMeanError x q,charMeanError_nonneg x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (endptClassError_le_char_sum x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma mangoldt_noncoprime_sum_le (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n => ¬Nat.Coprime n q ∧ mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:= by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:= mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp' := Nat.prime_iff.mpr hp
   have hdp:p∣q:= by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= Nat.pow_le_pow_left hp'.two_le k
       _ = n:= hpkn
       _ ≤ X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
   _ = realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _ = _:= by rw [cast_pow,log_powR]
lemma primChar_eq_one_iff {q:ℕ} (hq:0<q) (χ:DirChar q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma primeCharPrefix_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [primeCharPrefix,sub_mul,sum_sub_distrib]
   _ ≤ ∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _ ≤ ∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp [if_pos hn, hzero n hn, norm_mul, norm_neg, norm_real, norm_eq_absR, abs_of_nonneg vonMangoldt_nonneg]

       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _ ≤ _:= mangoldt_noncoprime_sum_le _ hq
lemma primeCharError_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharError x χ-primeCharError x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:primeCharError x χ-primeCharError x χ.primitiveCharacter=
     primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter:= by
   simp only [primeCharError,primChar_eq_one_iff hq χ]
   ring
 rw [he]
 exact primeCharPrefix_prim_difference x hq χ
lemma primeCharError_le_prim (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharError x χ‖≤‖primeCharError x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (primeCharError x χ.primitiveCharacter)
   (primeCharError x χ-primeCharError x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (primeCharError_prim_difference x hq χ) _)
lemma charMeanError_le_prim_average (x:ℝ) {q:ℕ} (hq:0<q) :
   charMeanError x q≤
     (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (DirChar q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold charMeanError
 calc
   _ ≤ (∑ χ:DirChar q,(‖primeCharError x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _ => primeCharError_le_prim x hq χ)) hphi.le
   _ = _:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
def primErrorMass (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive,
   ‖primeCharError x χ‖
lemma primErrorMass_nonneg (x:ℝ) (d:ℕ):0≤primErrorMass x d:= by
 unfold primErrorMass
 positivity
lemma induced_prim_sum_le (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,primErrorMass x d:= by
 classical
 let i:DirChar q → Sigma (DirChar) :=
   fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (DirChar) → DirChar q :=
   fun p => if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:DirChar q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈univF.image i,‖primeCharError x p.2‖:= by rw [sum_image (fun _ _ _ _ h => hi h)]
   _ ≤ ∑ p∈S,‖primeCharError x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
   _ = _:= by rw [Finset.sum_sigma]; rfl
lemma endptError_le_prim_conds (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤(∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (endptError_le_charMeanError x hq).trans
 apply (charMeanError_le_prim_average x hq).trans
 exact add_le_add_left (divRight_le (induced_prim_sum_le x hq) (cast_nonneg _)) _
lemma nat_le_card_divs_mul_phi (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q = ∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _ ≤ ∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _ = _:= by simp
lemma divMult_two (q:ℕ):divMult 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,divMult_succ]
 calc
   _ = ∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [divMult,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _ = _:= by simp
lemma sum_phi_recip_le (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q => (divMult 2 q:ℝ)/(q:ℝ)) ?_)
   (sum_divMult_recip_le 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [divMult_two,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast nat_le_card_divs_mul_phi q
lemma recip_phi_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 obtain ⟨he_mem, he_inj⟩ := divisorPair_embedding Q
 have hsum:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     ∑ x ∈ s, f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq0
   have hk0 := Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _ ≤ ∑ x ∈ t, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _ = (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum]
     rw [sum_comm]
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q)
     (sum_nonneg (fun _ _ => div_nonneg (hf _) (cast_nonneg _)))
lemma endptErrors_le_prim_wted_sum (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ))≤
     (∑ d∈IccF 1 Q,primErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _ ≤ ∑ q∈IccF 1 Q,((∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq => endptError_le_prim_conds x (memIccF.mp hq).1)
   _ = (∑ q∈IccF 1 Q,(∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _ ≤ _:= by
     apply add_le_add (recip_phi_div_sum_le _ (primErrorMass_nonneg x) Q)
     calc
       _ ≤ ∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _ = _:= by simp [mul_assoc]
def arithCutoff (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   arithCutoff T f n=if n≤T then f n else 0:= rfl
lemma vaughan_identity (U V:ℕ) :
   mangoldt =
     arithCutoff U mangoldt+
     arithCutoff V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     arithCutoff V (moebius:ArithmeticFunction ℝ)*
       arithCutoff U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-arithCutoff V moebius)*
       (mangoldt-arithCutoff U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (arithCutoff U mangoldt-mangoldt)*hmu
def vaughanSecondCoeff (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-arithCutoff U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma vaughanSecondCoeff_eq (U n:ℕ) :
   vaughanSecondCoeff U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [vaughanSecondCoeff,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma vaughanSecondCoeff_nonneg (U n:ℕ) :
   0≤vaughanSecondCoeff U n:= by
 rw [vaughanSecondCoeff_eq]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma vaughanSecondCoeff_le_log (U n:ℕ) :
   vaughanSecondCoeff U n≤realLog n:= by
 rw [vaughanSecondCoeff_eq,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma vaughanSecondCoeff_zero_of_le {U n:ℕ} (hn:n≤U) :
   vaughanSecondCoeff U n=0:= by
 rw [vaughanSecondCoeff_eq]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)

open scoped ComplexConjugate
lemma symmetric_kernel_quad_le {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:= mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   nlinarith
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _ ≤ _:= hh
   _ = _:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re = _
     congr 1
     ring
   _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _ ≤ _:= symmetric_kernel_quad_le s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _ ≤ ∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi => mulLeft_le (hrows i hi) (sq_nonneg _))
     _ = B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith [norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A = A^2:= by ring
     _ ≤ _:= hn2.trans hprod
     _ = _:= by ring
def bvExp (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:= by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:= by simp [bvExp,Complex.norm_exp]
lemma bvExp_add (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:= by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma conj_bvExp (x:ℝ):conj (bvExp x)=bvExp (-x):= by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
 push_cast
 ring
lemma bvExp_nat_mul (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:= by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma bvExp_sub_one_lower (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:= by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha := abs_pos.mpr hx0
 have hden:= bvExp_sub_one_lower hx
 have hn := lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (bvExp x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖bvExp x^N-1‖≤2:= by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,bvExp x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma recip_sum_le_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i ∧ t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i => ⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra hij
   have h:= hsep i hi j hj hij
   have hil:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:= lt_floor_add_one (t i)
   have hju:= lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _ ≤ ∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _ = ∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ => (1:ℝ)/k) hinj).symm
   _ ≤ ∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _ => by positivity)
   _ = _:= by simp [harmonic_eq_sum_Icc]
lemma recip_sum_le_scaled_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= recip_sum_le_harm s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     nlinarith)
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:= by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma bvExp_sub_int (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:= by
 rw [sub_eq_add_neg,bvExp_add]
 have h:bvExp (-(m:ℝ))=1:= by simpa using bvExp_int (-m)
 rw [h,mul_one]
def bvCentered (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma abs_bvCentered_le (x:ℝ):|bvCentered x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [bvCentered]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:= bvExp_sub_int _ _
lemma exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*x):= by
 simp_rw [bvExp_nat_mul,bvExp_centered]
lemma centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
lemma exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j => bvCentered (θ j-θ i)
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj hj0
   have h:= hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk hjk
   exact centered_difference_separated s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply recip_sum_le_scaled_harm _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:= hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= hhalf true
   have hm:= hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|)
   linarith
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _ ≤ ∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←exponential_sum_centered]
       exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
     _ = (∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _ ≤ _:= by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith
def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
lemma inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,←bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => bvExp ((n:ℝ)*(θ-η))) N
lemma inner_bvExponentialVector_coeffs (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
 apply sum_congr rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
lemma additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
     (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [inner_bvExponentialVector]
   have hh:= exponential_kernel_row_bound s (fun i => -θ i) hD
     (fun j hj k hk hjk m => by
       have h:= hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):= by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:= gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [inner_bvExponentialVector_coeffs,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma rat_abs_lower (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma rational_frequency_separation {r t:ℚ} {Q:ℕ} (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith [hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast hlo
     have h2:m<1:= by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul hrQ htQ
     _ = _:= by ring
 have hl:= rat_abs_lower (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h

lemma conj_stdAddChar (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma conj_gaussSum_eq_dft_inverse (χ:DirChar q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DirChar q) 1:= by
 simp [gaussSum, map_sum, map_mul, ZMod.dft_apply, smul_eq_mul]
 apply sum_congr rfl
 intro a _
 rw [conj_stdAddChar]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma prim_gauss_mul_conjugate {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 simp [smul_eq_mul] at hh
 rw [conj_gaussSum_eq_dft_inverse,mul_comm]
 exact hh
lemma prim_gauss_norm_sq {χ:DirChar q} (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= prim_gauss_mul_conjugate hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def charUnitVector {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (DirChar q):= WithLp.toLp 2 (fun χ => χ u)
lemma conj_char_unit (χ:DirChar q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma inner_charUnitVector (u v:(ZMod q)ˣ) :
   inner ℂ (charUnitVector u) (charUnitVector v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,charUnitVector]
 simp_rw [conj_char_unit]
 have he:(∑ χ:DirChar q,χ v*χ (u.val⁻¹))=
     ∑ χ:DirChar q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma char_transf_bound {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ, f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (charUnitVector u) (charUnitVector v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [inner_charUnitVector]
   simp_rw [apply_ite norm]
   simp
 have h:= norm_sum_smul_sq_le_gram univF (fun u:(ZMod q)ˣ => charUnitVector u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,charUnitVector,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def seqCharSum {q N:ℕ} (a:Fin N→ℂ) (χ:DirChar q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def modularFourierSum (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma prim_inverse {q:ℕ} {χ:DirChar q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma multiply_sum_units (χ:DirChar q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma prim_char_gauss_expansion (a:Fin N→ℂ) {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*seqCharSum a χ=
     ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (prim_inverse hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold seqCharSum
 rw [mul_sum]
 calc
   _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,modularFourierSum]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q):= multiply_sum_units _ _
   _ = _:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma prim_char_energy_le (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (fun χ => χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (fun χ => χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _ = ∑ χ∈(univF:Finset (DirChar q)).filter (fun χ => χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ => ‖z‖^2) (prim_char_gauss_expansion a hp)
       rwa [norm_mul,mul_pow,prim_gauss_norm_sq (prim_inverse hp)] at h
     _ ≤ ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
     _ = ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:DirChar q => χ⁻¹)
         inv_involutive.bijective _ _ (fun _ => rfl)
     _ ≤ _:= char_transf_bound _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def unitFrequency (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma unitFrequency_den (u:(ZMod q)ˣ):(unitFrequency u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [unitFrequency,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma unitFrequency_bounds (u:(ZMod q)ˣ) :
   0≤unitFrequency u ∧ unitFrequency u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def fareyFrequency (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= unitFrequency x.2
lemma fareyFrequency_injective (Q:ℕ) :
   Injective (fareyFrequency (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [fareyFrequency,unitFrequency_den] at hd
 have hqr:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Units.val_injective
   apply ZMod.val_injective
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma modularFourierSum_eq_bvExp (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   modularFourierSum (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)):= by
 unfold modularFourierSum
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp unitFrequency
 push_cast
 congr 1
 ring
lemma multiplicative_large_sieve (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (fun χ => χ.IsPrimitive),
       ‖seqCharSum a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp [zero_pow (by decide:2≠0)]

   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (fareyFrequency (Q:=Q))
 have hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
     rw [fareyFrequency,unitFrequency_den]
     omega⟩
 calc
   _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _ => prim_char_energy_le a)
   _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (fareyFrequency_injective Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [modularFourierSum_eq_bvExp]
     rfl
   _ ≤ _:= rational_additive_large_sieve s hQpos hs N a
lemma wted_sum_mul_sq_le {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
def primCharMean (Q:ℕ)
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma primCharMean_nonneg (f:(q:Fin Q)→DirChar (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤primCharMean Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _ => hf q χ))
lemma primCharMean_cauchy (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   (primCharMean Q (fun q χ=>f q χ*g q χ))^2≤
     primCharMean Q (fun q χ=>f q χ^2)*
     primCharMean Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,DirChar (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DirChar (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,DirChar (q.val+1),w x*a x.1 x.2)=
       primCharMean Q a:= by
   rw [Fintype.sum_sigma]
   unfold primCharMean
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=wted_sum_mul_sq_le univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _ => hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
lemma bilinear_multiplicative_large_sieve (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (primCharMean Q (fun _ χ=>‖seqCharSum a χ*seqCharSum b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=primCharMean_cauchy (Q:=Q)
   (fun _ χ=>‖seqCharSum a χ‖) (fun _ χ=>‖seqCharSum b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
   (primCharMean_nonneg _ (fun _ _ => sq_nonneg _))
   ((primCharMean_nonneg _ (fun _ _ => sq_nonneg _)).trans (multiplicative_large_sieve Q M a)))
lemma exponential_kernel_offdiagonal_bound {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=exponential_kernel_row_bound s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith
lemma residue_frequency_separation {a b:ZMod q} (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma modularFourierSum_one (u:ZMod q) :
   modularFourierSum (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold modularFourierSum
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
lemma prim_polya_vinogradov {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=exponential_kernel_offdiagonal_bound univF θ (by omega:0<q)
     (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=prim_char_gauss_expansion (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,seqCharSum,one_mul] using congrArg norm hg
     _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,modularFourierSum_one]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _ ≤ ∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
     _ ≤ _:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=prim_gauss_norm_sq (prim_inverse hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _ = (sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _ = _:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm

lemma monotone_wted_prefix_bound (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _ ≤ w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _ ≤ _:= by nlinarith
lemma log_nat_monotone:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma prim_log_char_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=monotone_wted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   log_nat_monotone (by simp) hB N (fun n _ => by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact prim_polya_vinogradov hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (log_nat_monotone (sub_leN N 1)) (by norm_num)) hB)
lemma prim_typeI_log_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (prim_log_char_bound hq hχ _).trans
         (mulRight_le
           (mulLeft_le (log_nat_monotone (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
lemma prim_typeI_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact prim_polya_vinogradov hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
def seqSize (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma seqSize_nonneg (a:Fin N→ℂ):0 ≤ seqSize a:= sqrt_nonneg _
lemma seqSize_sq (a:Fin N→ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
def seqMask (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
lemma seqMask_size_le (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a) ≤ seqSize a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [seqMask]
 split <;> simp
lemma seqMask_size_partition (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a)^2+seqSize (seqMask (fun n=>¬p n) a)^2=
     seqSize a^2:= by
 rw [seqSize_sq,seqSize_sq,seqSize_sq,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [seqMask,h]
lemma seqMask_cauchy {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   seqSize (seqMask p a)*seqSize (seqMask r b)+
     seqSize (seqMask (fun m=>¬p m) a)*seqSize (seqMask (fun n=>¬r n) b) ≤
     seqSize a*seqSize b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then seqSize (seqMask p a) else seqSize (seqMask (fun m=>¬p m) a))
   (fun z=>if z then seqSize (seqMask r b) else seqSize (seqMask (fun n=>¬r n) b))
 simp at h
 rw [seqMask_size_partition,seqMask_size_partition,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (seqSize_nonneg _) (seqSize_nonneg _))
   (mul_nonneg (seqSize_nonneg _) (seqSize_nonneg _))) (mul_nonneg (seqSize_nonneg a) (seqSize_nonneg b))).mp h
def sieveBilinearConst (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma sieveBilinearConst_nonneg (Q M N:ℕ):0 ≤ sieveBilinearConst Q M N:= by
 unfold sieveBilinearConst
 positivity
lemma bilinear_prim_mean_le (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   primCharMean Q (fun _ χ=>‖seqCharSum a χ*seqCharSum b χ‖) ≤
     sieveBilinearConst Q M N*seqSize a*seqSize b:= by
 have h:=bilinear_multiplicative_large_sieve Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(sieveBilinearConst Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,seqSize_sq,seqSize_sq]
   unfold sieveBilinearConst
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (primCharMean_nonneg _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (sieveBilinearConst_nonneg _ _ _) (seqSize_nonneg _))
     (seqSize_nonneg _))).mp h
lemma primCharMean_mono {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ} (h:∀ q χ,f q χ ≤ g q χ):primCharMean Q f ≤ primCharMean Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
lemma primCharMean_add (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   primCharMean Q (fun q χ=>f q χ+g q χ)=
     primCharMean Q f+primCharMean Q g:= by
 simp only [primCharMean,sum_add_distrib,mul_add]
def triCharSum {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma triCharSum_split {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (H:ℕ) :
   triCharSum a b t χ=
     triCharSum (seqMask (fun m=>t m ≤ H) a) (seqMask (fun n=>n.val<H) b) t χ+
     seqCharSum (seqMask (fun m=>¬t m ≤ H) a) χ*
       seqCharSum (seqMask (fun n=>n.val<H) b) χ+
     triCharSum (seqMask (fun m=>¬t m ≤ H) a) (seqMask (fun n=>¬n.val<H) b) t χ:= by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [seqMask,hm,hn,ht] <;> (try omega) ; ring
lemma triCharSum_single {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (hb:∀ n,b n≠0→n.val=L) :
   triCharSum a b t χ=
     seqCharSum (seqMask (fun m=>L<t m) a) χ*seqCharSum b χ:= by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,seqMask]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [seqMask,he,ht] ; ring
lemma tri_prim_mean_dyadic (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   primCharMean Q (fun _ χ=>‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*seqSize a*seqSize b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:DirChar (q.val+1)) :=
     triCharSum_single a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (bilinear_prim_mean_le Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (seqMask_size_le _ _) (sieveBilinearConst_nonneg _ _ _))
       (seqSize_nonneg _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=seqMask p a
   let a₁:=seqMask (fun m=>¬p m) a
   let b₀:=seqMask r b
   let b₁:=seqMask (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= primCharMean_mono (Q:=Q)
     (f:=fun _ χ=>‖triCharSum a b t χ‖)
     (g:=fun _ χ=>‖triCharSum a₀ b₀ t χ‖+
       ‖seqCharSum a₁ χ*seqCharSum b₀ χ‖+
       ‖triCharSum a₁ b₁ t χ‖) (fun _ χ=>by
         rw [triCharSum_split a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [primCharMean_add,primCharMean_add] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=bilinear_prim_mean_le Q M N a₁ b₀
   have hpair:=seqMask_cauchy p r a b
   have hcross:seqSize a₁*seqSize b₀ ≤ seqSize a*seqSize b :=
     mul_le_mul (seqMask_size_le _ _) (seqMask_size_le _ _)
       (seqSize_nonneg _) (seqSize_nonneg _)
   have hC:=sieveBilinearConst_nonneg Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   push_cast
   nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma tri_prim_mean_le (Q M N k:ℕ) (hk:N ≤ 2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   primCharMean Q (fun _ χ=>‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*seqSize a*seqSize b:= by
 apply tri_prim_mean_dyadic Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma sum_divsAntidiagonal_hyperbola (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp [he] at hdm
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp [he] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def arithCharSum {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:DirChar q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma arithCharSum_convolution {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold arithCharSum
 calc
   _ = ∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):= by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he := (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _ = _:= by
     rw [sum_divsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f+g) χ=arithCharSum X f χ+arithCharSum X g χ:= by
 simp [arithCharSum,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f-g) χ=arithCharSum X f χ-arithCharSum X g χ:= by
 unfold arithCharSum
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma vaughan_char_identity {q:ℕ} (X U V:ℕ) (χ:DirChar q) :
   arithCharSum X mangoldt χ=
     arithCharSum X (arithCutoff U mangoldt) χ+
     arithCharSum X (arithCutoff V moebius*ArithmeticFunction.log) χ-
     arithCharSum X (arithCutoff V moebius*
       arithCutoff U mangoldt*arithZeta) χ+
     arithCharSum X ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ:= by
 have h:=congrArg (fun f=>arithCharSum X f χ) (vaughan_identity U V)
 simpa only [arithCharSum_add,arithCharSum_sub,vaughanSecondCoeff,mul_assoc] using h

lemma seqSize_le_of_norm_le (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):seqSize a ≤ sqrtR N*A:= by
 have hh:seqSize a^2 ≤ (N:ℝ)*A^2:= by
   rw [seqSize_sq]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (seqSize_nonneg _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def vaughanFirstSeq (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def vaughanSecondSeq (U N:ℕ):Fin N→ℂ :=
 fun n=>(vaughanSecondCoeff U n.val:ℂ)
lemma vaughanFirstSeq_norm_le (V M:ℕ) (m:Fin M) :
   ‖vaughanFirstSeq V M m‖ ≤ 1:= by
 unfold vaughanFirstSeq
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma vaughanFirstSeq_size_le (V M:ℕ) :
   seqSize (vaughanFirstSeq V M) ≤ sqrtR M:= by
 simpa only [mul_one] using seqSize_le_of_norm_le (vaughanFirstSeq V M)
   zero_le_one (vaughanFirstSeq_norm_le V M)
lemma vaughanSecondSeq_norm_le (U N:ℕ) (n:Fin N) :
   ‖vaughanSecondSeq U N n‖ ≤ realLog N:= by
 rw [vaughanSecondSeq,norm_real,norm_eq_absR,
   abs_of_nonneg (vaughanSecondCoeff_nonneg _ _)]
 exact (vaughanSecondCoeff_le_log _ _).trans (log_nat_monotone n.isLt.le)
lemma vaughanSecondSeq_size_le (U N:ℕ) :
   seqSize (vaughanSecondSeq U N) ≤ sqrtR N*realLog N:= by
 apply seqSize_le_of_norm_le _ _ (vaughanSecondSeq_norm_le U N)
 simpa using log_nat_monotone (zero_leN N)
lemma vaughan_typeII_block_mean (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   primCharMean Q (fun _ χ=>‖triCharSum
     (seqMask p (vaughanFirstSeq V M))
     (seqMask r (vaughanSecondSeq U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=tri_prim_mean_le Q M N k hk
   (seqMask p (vaughanFirstSeq V M))
   (seqMask r (vaughanSecondSeq U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*sieveBilinearConst Q M N :=
   mul_nonneg (by positivity) (sieveBilinearConst_nonneg _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((seqMask_size_le _ _).trans (vaughanFirstSeq_size_le _ _)) hC
 · exact (seqMask_size_le _ _).trans (vaughanSecondSeq_size_le _ _)
 · exact seqSize_nonneg _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma sum_Icc_one_eq_range_of_zero {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma sum_range_filter_prefix {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K ≤ N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp
 omega
lemma arithCharSum_convolution_tri {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     triCharSum (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [arithCharSum_convolution]
 rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:triCharSum (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold triCharSum
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma vaughan_typeII_exact {q:ℕ} (X U V:ℕ) (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [arithCharSum_convolution_tri]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [vaughanFirstSeq,hm,not_lt_of_ge hm]
 · simp [vaughanFirstSeq,hm,lt_of_not_ge hm]
def arithL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma arithCharSum_le_l1 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:DirChar q) :
   ‖arithCharSum X f χ‖ ≤ arithL1 X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma arithL1_cutoff_le (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0 ≤ A) (hf:∀ n∈IccF 1 D,|f n| ≤ A) :
   arithL1 X (arithCutoff D f) ≤ (D:ℝ)*A:= by
 have he:arithL1 X (arithCutoff D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n ≤ D),|f n|:= by
   simp only [arithL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n ≤ D) ⊆ IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _ ≤ ∑ _n∈(IccF 1 X).filter (fun n=>n ≤ D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _ = (((IccF 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A:= by simp
   _ ≤ (D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma arithCharSum_log_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖arithCharSum X (f*ArithmeticFunction.log) χ‖ ≤
     arithL1 X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact sum_Icc_one_eq_range_of_zero _ (by simp) _
 simp only [he]
 have h:=prim_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCharSum_zeta_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖arithCharSum X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     arithL1 X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=prim_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(arithCutoff U f*arithCutoff V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he :=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1 ≤ U
 · by_cases h2:p.2 ≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma vaughanShortCoeff_abs_le (U V n:ℕ) :
   |(arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt) n| ≤ realLog n:= by
 rw [mul_apply]
 calc
   _ ≤ ∑ p∈n.divisorsAntidiagonal,
       |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1*
         arithCutoff U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |arithCutoff U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [arithCutoff_apply]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _ = _:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma arithCutoff_eq_of_support (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):arithCutoff D f=f:= by
 ext n
 by_cases hn:n ≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma mangoldt_cutoff_l1 (X U:ℕ) :
   arithL1 X (arithCutoff U mangoldt) ≤ (U:ℝ)*realLog U:= by
 apply arithL1_cutoff_le
 · simpa using log_nat_monotone (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_monotone (memIccF.mp hn).2)
lemma moebius_cutoff_l1 (X V:ℕ) :
   arithL1 X (arithCutoff V (moebius:ArithmeticFunction ℝ)) ≤ V:= by
 have h:=arithL1_cutoff_le X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma vaughanShortCoeff_l1 (X U V:ℕ) :
   arithL1 X (arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt) ≤ (V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=arithCutoff V (moebius:ArithmeticFunction ℝ)*
   arithCutoff U mangoldt
 have he:arithCutoff (V*U) f=f :=
   arithCutoff_eq_of_support _ _ (fun n hn=>arithCutoff_mul_support V U n _ _ hn)
 change arithL1 X f ≤ _
 rw [←he]
 apply arithL1_cutoff_le
 · simpa using log_nat_monotone (zero_leN (V*U))
 · intro n hn
   exact (vaughanShortCoeff_abs_le U V n).trans (log_nat_monotone (memIccF.mp hn).2)
lemma prim_vaughan_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖arithCharSum X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (arithCharSum_le_l1 X (arithCutoff U mangoldt) χ).trans
   (mangoldt_cutoff_l1 X U)
 have h1:= (arithCharSum_log_convolution_bound hq hχ X
   (arithCutoff V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (moebius_cutoff_l1 X V) hL)
 have h2:= (arithCharSum_zeta_convolution_bound hq hχ X
   (arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt)).trans
     (mulRight_le (vaughanShortCoeff_l1 X U V) hK)
 rw [vaughan_char_identity,vaughan_typeII_exact]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def hyperbolaBlock {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:DirChar q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma hyperbolaBlock_eq_triangle {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:DirChar q) :
   hyperbolaBlock X D E a b χ=
     triCharSum (seqMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:triCharSum
     (seqMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold triCharSum seqMask
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold hyperbolaBlock
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma sum_Ico_one_pow_two {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma vaughan_hyperbolaBlock_mean (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   primCharMean Q (fun _ χ=>‖hyperbolaBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanSecondCoeff U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:seqMask (fun _:Fin (X/D+1)=>True)
     (vaughanSecondSeq U (X/D+1))=vaughanSecondSeq U (X/D+1):= by
   funext n
   simp [seqMask]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:DirChar (_q.val+1))=>‖hyperbolaBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanSecondCoeff U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:DirChar (_q.val+1))=>‖triCharSum
       (seqMask (fun m:Fin E=>D ≤ m.val) (vaughanFirstSeq V E))
       (vaughanSecondSeq U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [hyperbolaBlock_eq_triangle X D E hD]
   rfl
 rw [he]
 exact h
lemma hyperbolaBlock_extend {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:DirChar q) :
   hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ:= by
 unfold hyperbolaBlock
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma arithCharSum_convolution_dyadic {q:ℕ} (X k:ℕ)
   (hk:X+1 ≤ 2^k) (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     ∑ j∈rangeF k,hyperbolaBlock X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [arithCharSum_convolution]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     hyperbolaBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold hyperbolaBlock
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
 exact sum_Ico_one_pow_two _ k
lemma vaughan_typeII_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     ∑ j∈rangeF k,hyperbolaBlock X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(vaughanSecondCoeff U n:ℂ)) χ:= by
 rw [arithCharSum_convolution_dyadic X k hk]
 have hf:(fun m=>(((moebius-
       arithCutoff V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]

lemma primCharMean_sum {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   primCharMean Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,primCharMean Q (f i):= by
 induction s using Finset.cons_induction with
 | empty => simp [primCharMean]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,primCharMean_add,ih]
lemma vaughan_hyperbolaBlock_zero_left {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:DirChar q) :
   hyperbolaBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanSecondCoeff U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma vaughan_hyperbolaBlock_zero_right {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:DirChar q) :
   hyperbolaBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanSecondCoeff U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD :=(mem_IcoF.mp hm).1
 have hnU :=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(vaughanSecondCoeff U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [vaughanSecondCoeff_zero_of_le hnle]
 rw [hz,mul_zero]
lemma vaughan_typeII_active_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       hyperbolaBlock X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(vaughanSecondCoeff U n:ℂ)) χ:= by
 rw [vaughan_typeII_dyadic X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1 < 2^(j+1)
 · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
lemma vaughan_typeII_active_mean (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (fun _ χ=>‖arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=primCharMean_mono (Q:=Q)
   (f:=fun _ χ=>‖arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖hyperbolaBlock X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(vaughanSecondCoeff U n:ℂ)) χ‖) (fun _ χ=>by
         rw [vaughan_typeII_active_dyadic X U V k hk]
         exact norm_sum_le _ _)
 rw [primCharMean_sum] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma sqrt_add_le_sqrt_add_sqrt (ha:0 ≤ a) (hb:0 ≤ b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma sqrt_bilinear_expansion {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _ ≤ ((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _ = _:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma sqrt_product_le_twice (ha:0 ≤ a) (hb:0 ≤ b)
   (hx:0 ≤ x) (hab:a*b ≤ 4*x) :
   sqrtR a*sqrtR b ≤ 2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma sqrt_bilinear_hyperbolic_bound {m n x t z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n ≤ 4*x) (hmt:m*t ≤ 4*x) (hnt:n*t ≤ 4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= sqrt_product_le_twice hm hn hx hmn
 have hmt':= sqrt_product_le_twice hm ht.le hx hmt
 have hnt':= sqrt_product_le_twice hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t ≤ 8*x:= by
   calc
     _ = (sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _ = ((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _ = _:= by ring
     _ ≤ (2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
     _ = _:= by nlinarith [sq_sqrt hx]
 have hc :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (sqrt_bilinear_expansion hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma vaughan_active_dimensions (X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
   (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X:= by
 have hD:0 < 2^j:= pow_pos (by omega) _
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1) ≤ 4*X:= by rw [hpow]; nlinarith
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   nlinarith
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def vaughanBilinearBound (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma harm_real_nonneg (n:ℕ):0 ≤ (harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma vaughanBilinearBound_nonneg (Q X T:ℕ):0 ≤ vaughanBilinearBound Q X T:= by
 have hh:=harm_real_nonneg (Q^2)
 unfold vaughanBilinearBound
 positivity
lemma vaughan_active_bilinear_bound (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       vaughanBilinearBound Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
 apply sqrt_bilinear_hyperbolic_bound (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (harm_real_nonneg _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma vaughan_typeII_equal_cutoff_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (fun _ χ=>‖arithCharSum X
     ((moebius-arithCutoff T moebius)*
       vaughanSecondCoeff T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 apply (vaughan_typeII_active_mean Q X T T k hk).trans
 let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ)
 have hK:0 ≤ K:= mul_nonneg
   (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=vaughan_active_bilinear_bound Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ) ≤ realLog (X+1:ℕ) :=
     log_nat_monotone (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0 ≤ realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _ ≤ K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
lemma primCharMean_mono_prim {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ} (h:∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
   primCharMean Q f ≤ primCharMean Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
lemma primCharMean_const_le (Q:ℕ) {A:ℝ} (hA:0 ≤ A) :
   primCharMean Q (fun _ _=>A) ≤ (Q:ℝ)^2*A:= by
 classical
 calc
   _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hcard:Fintype.card (DirChar d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (DirChar d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (DirChar d)) _).trans_eq
         (by rw [card_univ,hcard])
     rw [sum_const,nsmul_eq_mul]
     calc
       _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _ = (d:ℝ)*A:= by field_simp
       _ ≤ (Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
   _ = _:= by simp; ring
def vaughanShortBound (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma log_nat_nonneg (n:ℕ):0 ≤ realLog (n:ℝ):= by simpa using log_nat_monotone (zero_leN n)
lemma vaughanShortBound_nonneg (Q X T:ℕ):0 ≤ vaughanShortBound Q X T:= by
 have hQ:=log_nat_nonneg Q
 have hT:=log_nat_nonneg T
 have hX:=log_nat_nonneg (X+1)
 have hTT:=log_nat_nonneg (T*T)
 unfold vaughanShortBound
 positivity
lemma polya_const_le {q Q:ℕ} (hqQ:q ≤ Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
   (harm_real_nonneg _) (sqrt_nonneg _)
lemma prim_vaughan_bound_uniform {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖arithCharSum X mangoldt χ‖ ≤
     vaughanShortBound Q X T+
     ‖arithCharSum X
       ((moebius-arithCutoff T moebius)*
         vaughanSecondCoeff T) χ‖:= by
 rw [vaughan_typeII_exact]
 apply (prim_vaughan_bound hq hχ X T T).trans
 apply add_le_add_left
 unfold vaughanShortBound
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (polya_const_le hqQ)
     (mul_nonneg (by norm_num) (log_nat_nonneg _))) (cast_nonneg _)
 · exact mulLeft_le (polya_const_le hqQ)
     (mul_nonneg (cast_nonneg _) (log_nat_nonneg _))
lemma finite_vaughan_prim_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (fun q χ=>if 1 < q.val+1 then
     ‖arithCharSum X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 have h:=primCharMean_mono_prim (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖arithCharSum X mangoldt χ‖ else 0)
   (g:=fun _ χ=>vaughanShortBound Q X T+
     ‖arithCharSum X
       ((moebius-arithCutoff T moebius)*
         vaughanSecondCoeff T) χ‖) (fun q χ hχ=>by
     by_cases hq:1 < q.val+1
     · rw [if_pos hq]
       exact prim_vaughan_bound_uniform hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
 rw [primCharMean_add] at h
 exact h.trans (add_le_add (primCharMean_const_le _ (vaughanShortBound_nonneg _ _ _))
   (vaughan_typeII_equal_cutoff_mean Q X T k hk))
lemma prim_ne_one {q:ℕ} (hq:1 < q) {χ:DirChar q}
   (hχ:χ.IsPrimitive):χ ≠ 1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma primeCharPrefix_nat {q:ℕ} (X:ℕ) (χ:DirChar q) :
   primeCharPrefix (X:ℝ) χ=arithCharSum X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [primeCharPrefix,arithCharSum,floor_natCast,he,mul_comm]
lemma primErrorMass_eq_mangoldt_sum (X:ℕ) {q:ℕ} (hq:1 < q) :
   primErrorMass (X:ℝ) q=
     ∑ χ∈(univF:Finset (DirChar q)).filter DirichletCharacter.IsPrimitive,
       ‖arithCharSum X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [primeCharError,if_neg (prim_ne_one hq (mem_filter.mp hχ).2),
   sub_zero,primeCharPrefix_nat]
lemma sum_Icc_one_eq_sum_fin {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
lemma cond_interval_error_le_vaughan (Q X T k R:ℕ) (hR:1 ≤ R)
   (hk:X+1 ≤ 2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R < d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,primErrorMass (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,sum_Icc_one_eq_sum_fin]
 rw [he,mul_sum]
 apply le_trans (b:=primCharMean Q (fun q χ=>if 1 < q.val+1 then
   ‖arithCharSum X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R < q.val+1
   · have hq1:1 < q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←primErrorMass_eq_mangoldt_sum X hq1]
     calc
       _ ≤ ((q.val+1:ℕ):ℝ)*(primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (primErrorMass_nonneg _ _) (cast_nonneg _))
       _ = _:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact finite_vaughan_prim_mean Q X T k hk
lemma vaughanShortBound_mono {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   vaughanShortBound Q X T ≤ vaughanShortBound P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (log_nat_monotone hQP))
     (by have h:=log_nat_nonneg Q; positivity) (sqrt_nonneg _)
 unfold vaughanShortBound
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (log_nat_nonneg _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (log_nat_nonneg _)))
def condHarmBound (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma condHarmBound_pos (Q:ℕ):0 < condHarmBound Q:= by
 unfold condHarmBound
 have h:=log_nat_nonneg (Q^2)
 linarith
lemma cond_harm_le {q Q:ℕ} (hqQ:q ≤ Q) :
   (harmonic (q^2):ℝ) ≤ condHarmBound Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (log_nat_monotone (Nat.pow_le_pow_left hqQ 2)))
def highCondBlockBound (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*vaughanShortBound Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X)
lemma highCondBlockBound_nonneg (Q X T R k:ℕ) :
   0 ≤ highCondBlockBound Q X T R k:= by
 have hs:=vaughanShortBound_nonneg Q X T
 have hh:=(condHarmBound_pos Q).le
 have hl:=log_nat_nonneg (X+1)
 unfold highCondBlockBound
 positivity
lemma vaughanBilinearBound_doubling (Q X T D:ℕ) (hD:1 ≤ D) (hQ:2*D ≤ Q) :
   vaughanBilinearBound (2*D) X T ≤ (D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X):= by
 let H:=condHarmBound Q
 have hH:0 ≤ H:= (condHarmBound_pos Q).le
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hQr:2*(D:ℝ) ≤ Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (cond_harm_le hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _ = (2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _ = _:= by ring
 unfold vaughanBilinearBound
 calc
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _ = _:= by
     push_cast
     field_simp
     ring

lemma cond_doubling_error_le (Q X T k D:ℕ) (hD:1 ≤ D)
   (hQ:2*D ≤ Q) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF D (2*D),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     highCondBlockBound Q X T D k:= by
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hdq:((2*D:ℕ):ℝ) ≤ Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*vaughanShortBound (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T):= by
   calc
     _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
       mulLeft_le (vaughanShortBound_mono hQ X T) (sq_nonneg _)
     _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
       mulRight_le hsq (vaughanShortBound_nonneg _ _ _)
     _ = _:= by push_cast; ring
 have hbilin:=vaughanBilinearBound_doubling Q X T D hD hQ
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 have h:=(cond_interval_error_le_vaughan (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold highCondBlockBound
 ring
lemma highCondBlockBound_antitone_radius (Q X T k:ℕ) {R D:ℕ}
   (hR:1 ≤ R) (hRD:R ≤ D) :
   highCondBlockBound Q X T D k ≤ highCondBlockBound Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast hRD)
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 unfold highCondBlockBound
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma sum_Ioc_dyadic {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r ≤ 2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma high_cond_error_le (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k:= by
 rw [sum_Ioc_dyadic]
 calc
   _ ≤ ∑ _j∈rangeF n,highCondBlockBound (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1 ≤ 2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (cond_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact highCondBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:= by simp
lemma endpt_errors_finite_vaughan_reduction (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r ≤ 2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1 ≤ 2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=endptErrors_le_prim_wted_sum (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (high_cond_error_le X T k r n hk)) (sq_nonneg _)) le_rfl
lemma endpt_errors_finite_vaughan_reduction_of_le (X T k r n Q:ℕ)
   (hk:X+1 ≤ 2^k) (hQ:Q ≤ 2^(r+n)) :
   (∑ q∈IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (endpt_errors_finite_vaughan_reduction X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma endptError_le_floor (x:ℝ) (q:ℕ) :
   (endptError x q:ℝ) ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0 ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (endptError x q:ℝ) ≤
   ((⟨(endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   calc
     _ ≤ |residuePrefix mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _ ≤ _:= by
       apply add_le_add (endptClassError_le ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma sum_endptError_le_floor (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _ => endptError_le_floor x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q) (abs_nonneg _)
lemma sum_endptError_le_floor_add_harm (hx:0 ≤ x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (sum_endptError_le_floor x Q).trans
 apply add_le_add le_rfl
 have h1 := sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz:Prop :=
 ∀ A B:ℝ, 0 < A → 0 < B → ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x → ∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog x)^B →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError x χ‖ ≤ M*x*(realLog x)^(-A)
lemma primErrorMass_div_le (hM:0 ≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:DirChar d, χ.IsPrimitive → ‖primeCharError x χ‖ ≤ M) :
   primErrorMass x d/(d.totient:ℝ) ≤ M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0 < (d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (DirChar d) = d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _ ≤ ∑ _χ ∈ (univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive, M:= by
     exact sum_le_sum (fun χ hχ => h χ (mem_filter.mp hχ).2)
   _ ≤ ∑ _χ:DirChar d, M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hM)
   _ = _:= by simp [hcard, mul_comm]
lemma small_cond_mass_le (hM:0 ≤ M) (R:ℕ)
   (h:∀ d:ℕ, 0 < d → d ≤ R → ∀ χ:DirChar d,
     χ.IsPrimitive → ‖primeCharError x χ‖ ≤ M) :
   (∑ d ∈ IccF 1 R, primErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M:= by
 calc
   _ ≤ ∑ _d ∈ IccF 1 R, M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0, hdR⟩:= memIccF.mp hd
     exact primErrorMass_div_le hM (by omega) (h d (by omega) hdR)
   _ = _:= by simp
def dyadicExponent (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma dyadicExponent_mono:Monotone dyadicExponent:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma dyadicUpper_bounds (hx:1 ≤ x) :
   x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x:= by
 have hf := Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊ ≠ 0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold dyadicExponent
   rw [pow_succ]
   push_cast
   have hh :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (floor_le (by linarith))
   push_cast at hh
   nlinarith
lemma log_add_one_le_twice (hX:2 ≤ X) :
   realLog (X+1:ℕ) ≤ 2*realLog (X:ℝ):= by
 have hx:(2:ℝ) ≤ X:= by exact_mod_cast hX
 calc
   _ ≤ realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith)
   _ = _:= by rw [log_powR]; ring
lemma vaughanBinaryExponent_bounds (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
     (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega:1 ≤ X+1))).1.le
 · rw [dyadicExponent, floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2 ≤ realLog 2:= by linarith [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2 ≤ 4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= log_add_one_le_twice hX
     nlinarith
   norm_num only [Real.logb, Nat.cast_ofNat] at hn
   linarith
lemma vaughanShortBound_power_le {Q X T:ℕ} (hX:2 ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
   vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0 ≤ L:= by dsimp [L,x]; linarith
 have htX:(T:ℝ) ≤ x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ) ≤ 1))
 have htL:realLog (T:ℝ) ≤ L:= log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ) ≤ L:= log_nat_monotone hQX
 have hxxL:realLog (X+1:ℕ) ≤ 2*L:= log_add_one_le_twice hX
 have hqroot:sqrtR Q ≤ 2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4), sqrt_eq_rpow,
     sqrt_eq_rpow, ←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q) ≤ 4*x^(1/4:ℝ)*L:= by
   calc
     _ ≤ (2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
       (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
     _ = _:= by ring
 have ht2:((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ):= by
   calc
     _ = (T:ℝ)^2:= by push_cast; ring
     _ ≤ (x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _ = _:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ) ≤ 2*L:= by
   calc
     _ = 2*realLog (T:ℝ):= by rw [cast_mul, ←pow_two,log_powR]; norm_num
     _ ≤ _:= by linarith
 have he1:x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T ≤ x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
     _ ≤ _:= mulLeft_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _ = 16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _ ≤ _:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _ = _:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold vaughanShortBound
 dsimp only
 change _ ≤ 32*x^(3/8:ℝ)*L^2
 nlinarith [mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma condHarmBound_le (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   condHarmBound Q ≤ 3*realLog (X:ℝ):= by
 unfold condHarmBound
 rw [cast_pow,log_powR]
 have h:= log_nat_monotone hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma sqrt_condHarmBound_le (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   sqrtR (condHarmBound Q) ≤ 2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (condHarmBound_le hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma rpow_absorption {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a ≤ x^b):x^(1-b)*L^c ≤ x*L^(c-a):= by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _ ≤ (x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _ = _:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma rpow_absorption_of_exponents {x L a b a' b' c:ℝ} (hx:1 ≤ x) (hL:1 ≤ L) (h:L^a ≤ x^b) (ha:a' ≤ a) (hb:b ≤ b') :
   x^(1-b')*L^c ≤ x*L^(c-a') :=
 rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop, (realLog x)^a ≤ x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR, abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith:0≤x) _),one_mul] using h
lemma highCondBlockBound_log_le {Q X T R k:ℕ} {A:ℝ} (hA:0 < A) (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10) ≤ (R:ℝ))
   (hk:(k:ℝ) ≤ 6*realLog (X:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   highCondBlockBound Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= hL
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith)
 have hQweak:(Q:ℝ) ≤ 4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= vaughanShortBound_nonneg Q X T
 have hHnonneg:= (condHarmBound_pos Q).le
 have hshort:= vaughanShortBound_power_le hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3):= by
   convert rpow_absorption_of_exponents (c:=2) hx1 hL1 hpower
     (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3):= by
   calc
     _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num, rpow_add hx]; ring
     _ ≤ _:= by nlinarith [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ) ≤ 84*L^3:= by
   calc
     _ ≤ (6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact log_add_one_le_twice hX
     _ = _:= by ring
 have hRpos:0 < (R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ) ≤ 4*x*L^(-A-6):= by
   calc
     _ ≤ 4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _ = 4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have habs2:x^(31/32:ℝ)*L ≤ x*L^(-A-6):= by
   convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
     (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _ ≤ 16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact sqrt_condHarmBound_le hQX hL
     _ = 32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _ ≤ _:= by nlinarith [habs2]
 have hb3:4*(Q:ℝ)*condHarmBound Q*sqrtR X ≤ 48*x*L^(-A-6):= by
   calc
     _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact condHarmBound_le hQX hL
     _ = 48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _ = _:= by rw [hh]
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X) ≤ 7056*x*L^(-A-3):= by
   calc
     _ ≤ (84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
     _ = _:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold highCondBlockBound
 change _ ≤ 8000*x*L^(-A-3)
 nlinarith [mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]

open Filter Topology
lemma exists_vaughan_log_parameters (hA:0 < A) {X:ℕ}
   (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1 ≤ 2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
     2^(r+n) ≤ X ∧
     ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ) ≤ 2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (k:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= dyadicExponent (X+1:ℕ)
 let r:ℕ:= dyadicExponent (L^B)
 let m:ℕ:= dyadicExponent y
 have hx16:(16:ℝ) ≤ x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1 ≤ x:= by linarith
 have hx:0 < x:= by linarith
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith
 have hL0:0 < L:= by linarith
 have hB:0 < B:= by dsimp [B]; linarith
 have hLB:1 ≤ L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B) ≤ 1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B ≤ x^(1/2:ℝ):= by
   calc
     _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _ = x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _ ≤ _:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B = -A-10:= by dsimp [B]; ring
 have hyeq:y = 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B ≤ y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _ = (L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _ ≤ x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _ ≤ y:= by dsimp [y]; nlinarith [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1 ≤ y:= hLB.trans hLy
 have hry:r ≤ m:= dyadicExponent_mono hLy
 have hrbounds:= dyadicUpper_bounds hLB
 have hmbounds:= dyadicUpper_bounds hy1
 have hsqrt:4*x^(1/2:ℝ) ≤ x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x ≤ x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith
   linarith
 have hymX:2*y ≤ x:= by
   calc
     _ = 4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _ ≤ 4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _ ≤ _:= hsqrt
 have hmX:2^m ≤ X:= by
   have hh:((2^m:ℕ):ℝ) ≤ (X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y ≤ (X+1:ℕ):= by
   push_cast
   linarith
 have hmk:m ≤ k:= dyadicExponent_mono hymk
 have hkbounds:= vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ realLog (X:ℝ) by linarith)
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _ ≤ 2*y:= hmbounds.2
     _ = _:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma endpt_errors_nat_log_bound (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   exists_vaughan_log_parameters hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx := lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith
 have hL0 := lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   exact_mod_cast hQ.trans hcover
 have hH := harm_le_twice_log hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg P]
 have hsmallR:(∑ d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply small_cond_mass_le (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = _:= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (hsmallR.trans (mulRight_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hhi:= highCondBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*highCondBlockBound P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (highCondBlockBound_nonneg _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ dyadicExponent (X+1:ℕ):= by
     unfold dyadicExponent
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
     (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) hL1).2
 have hlogP := log_nat_monotone hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _ ≤ _:= by
       have hsx:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le hsx (by norm_num:(0:ℝ) ≤ 24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity) (by positivity)
 have hfinite:= endpt_errors_finite_vaughan_reduction_of_le X T k r n Q hk hQP
 apply hfinite.trans
 rw [add_mul]
 nlinarith [hsmallTotal,hhighTotal,hcost]
lemma endpt_errors_real_log_bound (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith
 have hX0:(0:ℝ) < X:= by linarith
 have hfloor := floor_le hx
 have hceil := lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith
 have hL0:0 < L:= by linarith
 have hloglo := log_le_log hX0 hfloor
 have hlogx0 := hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
     _ ≤ _:= log_add_one_le_twice (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith)
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith)
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith
     linarith
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh := hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= endpt_errors_nat_log_bound hA hM hX hL hpower hQ hsmall
 have hH := harm_le_twice_log hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert rpow_absorption_of_exponents (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= sum_endptError_le_floor_add_harm hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg Q]
   nlinarith [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith)
       (by linarith) (by linarith)
     _ = _:= by
       rw [Real.div_rpow (by linarith:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma bombieriVinogradov_of_siegelWalfisz (hs:SiegelWalfisz):BombieriVinogradov:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply endpt_errors_real_log_bound hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def poleRemovedL (χ:DirChar q):ℂ → ℂ :=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def primeLogDerivativeRegular (χ:DirChar q) (s:ℂ):ℂ :=
 -deriv (poleRemovedL χ) s/poleRemovedL χ s
lemma poleRemovedL_diff (χ:DirChar q):Differentiable ℂ (poleRemovedL χ):= by
 unfold poleRemovedL
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma poleRemovedL_ne_zero (χ:DirChar q) {s:ℂ} (hs:1 ≤ s.re) :
   poleRemovedL χ s ≠ 0:= by
 unfold poleRemovedL
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁, update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma primeLogDerivativeRegular_analytAt (χ:DirChar q) {s:ℂ} (hs:poleRemovedL χ s ≠ 0) :
   AnalyticAt ℂ (primeLogDerivativeRegular χ) s:= by
 have h:= (poleRemovedL_diff χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma primeLogDerivativeRegular_eq (χ:DirChar q) {s:ℂ} (hs:1 < s.re) :
   primeLogDerivativeRegular χ s =
     LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ = 1 then 1/(s-1) else 0):= by
 have hs1:s ≠ 1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ => χ (n:ZMod q))) s /
     LSeries (fun n:ℕ => χ (n:ZMod q)) s at hL
 rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ = 1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:DirChar q) (.inr hs1) hs.le
   simp [primeLogDerivativeRegular, poleRemovedL]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁, update_of_ne hs1]
   field_simp
   ring
 · simp [primeLogDerivativeRegular, poleRemovedL, hχ]

open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp [neg_re, add_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp [neg_re, add_re, neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = fun z => mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he := Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {χ:DirChar q} (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {χ:DirChar q} (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
def seriesDiscr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (seriesDiscr f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (seriesDiscr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regularSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regularSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     seriesDiscr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [seriesDiscr]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [regularSeries,discrTail]
 field_simp [hs0]
 ring
lemma sum_Icc_zero_eq {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
   ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma wted_sum_abel {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
   {s:ℂ} (hs:0 < s.re) :
   ∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s) =
     (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hs0:s ≠ 0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ) = IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ => (t:ℂ)^(-s)) t*∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
     (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
   ring
 simp at ha
 rw [hint] at ha
 simp [sum_Icc_zero_eq hf] at ha
 conv_lhs => rw [←he,sum_insert (by simp)]
 simp
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma cpow_sub_eq_mul_intervalInt {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
   (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 by_cases hs:s = 1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp
   have he:-s+1 = 1-s:= by ring
   rw [he]
   field_simp
lemma regularSeries_cutoff {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
   (hD:0 ≤ D) (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D)
   {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
   regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
     seriesDiscr f c N*(N:ℂ)^(-s) +
     s*discrTail (seriesDiscr f c) N s -
     c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hn0:(N:ℂ) ≠ 0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
 have hiA:IntervalIntegrable (fun t:ℝ => seriesDiscr f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N, seriesDiscr f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [seriesDiscr]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= wted_sum_abel hf hN hs
 rw [hint, ←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= cpow_sub_eq_mul_intervalInt hNR s
 simp at hc
 dsimp [regularSeries,discrTail]
 rw [hab]
 simp [seriesDiscr, floor_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma sum_cpow_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith)
 calc
   _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ) ≤ n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ) ≤ N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ) = ((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _ ≤ (n:ℝ)^(-s.re):= by simpa using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith)
       _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _ ≤ _:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _ ≤ _:= mulRight_le (hsumm.sum_le_tsum _ (fun n _ => rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma norm_intervalInt_cpow_le {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ} (hf0:f 0 = 0) (hf:∀ n, ‖f n‖ ≤ 1) (hc:‖c‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D)
   (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖regularSeries f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith
 have hhalf:1/2 ≤ s.re:= by linarith
 have htail:= discrTail_norm_le hNP hD (measurable_seriesDiscr f c)
   (fun t ht => hb t (hNR.trans ht.le)) hs0
 have hboundary:‖seriesDiscr f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):= by
   rw [norm_mul, ←ofReal_natCast N, norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖seriesDiscr f c N*(N:ℂ)^(-s)‖ +
     ‖s*discrTail (seriesDiscr f c) N s‖ ≤ 2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith
   calc
     _ ≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D ≤ 2*(N:ℝ):= by nlinarith
       nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _ ≤ _:= by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa using norm_intervalInt_cpow_le hε hNR hs)
 have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith)
 rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
 calc
   _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
       (‖seriesDiscr f c N*(N:ℂ)^(-s)‖ +
       ‖s*discrTail (seriesDiscr f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= by
     calc
       _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s) +
            s*discrTail (seriesDiscr f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= norm_sub_le _ _
       _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s)‖ +
            ‖s*discrTail (seriesDiscr f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _ ≤ _:= by
         have htri:= norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscr f c N*(N:ℂ)^(-s))
         linarith
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith [divRight_le hp hε.le]
   _ = _:= by ring
lemma regularSeries_norm_small_power (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN := le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   linarith
 have hcut:= regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def positiveCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):positiveCoeffs f 0 = 0:= by simp [positiveCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖positiveCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [positiveCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, positiveCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [positiveCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (positiveCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [positiveCoeffs,hn]
lemma discr_char_bound {χ:DirChar q} (hχ:χ ≠ 1) (t:ℝ) :
   ‖seriesDiscr (positiveCoeffs (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [seriesDiscr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound (ht:1 ≤ t) :
   ‖seriesDiscr (positiveCoeffs (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp [seriesDiscr, sum_positiveCoeffs, sum_const, nsmul_eq_mul, Nat.card_Icc, add_sub_cancelN]

 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma regularSeries_char_eq {χ:DirChar q} (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regularSeries (positiveCoeffs (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= positiveCoeffs (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => discr_char_bound hχ t) hz]
   simp
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => discr_char_bound hχ t) s hs
 rw [regularSeries_char_eq hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma regularSeries_deriv_norm_small_power (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (regularSeries f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (regularSeries_diffAt hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     nlinarith [norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring

open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ → ℝ} {M r z:ℝ} (_hM:0 ≤ M)
   (hr:0 < r) (hz:0 ≤ z) (hzr:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):= by
 have hρ := div_nonneg hz hr.le
 have hρ1 := (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _ ≤ (M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _ = M*(z/r)^(n+N):= by rw [div_pow]; ring
     _ = _:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
 calc
   _ = ‖∑' n:ℕ, a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _ ≤ ∑' n:ℕ, ‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _ ≤ ∑' n:ℕ, (M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _ = _:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma residue_lower_bound_of_taylor {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ} (hM:0 ≤ M) (hr:0 < r) (hz:1 < z) (hzr:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (ha0:1-R ≤ a 0)
   (ha:∀ n, -R ≤ a n) (hN:1 ≤ N)
   (hvalue:(∑' n:ℕ, a n*z^n) ≤ R/(z-1))
   (htail:M*(z/r)^N/(1-z/r) ≤ 1/2) :
   (z-1)/2 ≤ R*z^N:= by
 have heach:∀ n, (if n=0 then 1 else (0:ℝ))-R*z^n ≤ a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp [hn]
     nlinarith [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _ => heach n)
 have hzero:(∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1:= by simp [show 0 < N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ) ≤ ∑' n:ℕ, a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith
 have hs:Summable (fun n:ℕ => a n*z^n):= by
   have hρ:0 ≤ z/r:= by positivity
   have hρ1 := (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _ ≤ (M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _ = _:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n):= by linarith
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N:= by
   rw [mul_assoc R, hgeom]
   ring
 rw [hid] at hv
 linarith
def signedTaylorCoeff (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H:ℂ → ℂ} {r z:ℝ} (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ) ∈ ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [signedTaylorCoeff]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
 rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp [←Complex.ofReal_pow, mul_re]

lemma signedTaylorCoeff_norm_bound {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n:ℕ) :
   |signedTaylorCoeff H n| ≤ M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp [norm_pow]
   _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _ = _:= by field_simp
lemma signedTaylorCoeff_pole (R:ℝ) (n:ℕ) :
   signedTaylorCoeff (fun s:ℂ => (R:ℂ)/(s-1)) n = R:= by
 unfold signedTaylorCoeff
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ) ≠ 0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n = 1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R:= by
   calc
     _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _ = _:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma signedTaylorCoeff_sub {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n:= by
 unfold signedTaylorCoeff
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0 ≤ signedTaylorCoeff (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ) ≤ (n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold signedTaylorCoeff
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (ha1:1 ≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1 ≤ (LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1 = a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ} (ha:∀ n, 0 ≤ a n) (ha1:1 ≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= LSeries_two_re_ge_one ha ha1 hc
   simp [show (2:ℂ)-1=1 by norm_num, sub_re]
   linarith
 · intro n
   unfold signedTaylorCoeff
   rw [he.iteratedDeriv_eq]
   change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
   linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_poly_lower {a:ℕ → ℝ} {R A Q z ε:ℝ} (hA:0 ≤ A) (hQ:2 ≤ Q) (hQA:12*A ≤ Q)
   (hz:1 < z) (hz1:z ≤ 5/4) (hzε:60*(z-1) ≤ ε)
   (hb:∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
   (ha0:1-R ≤ a 0) (ha:∀ n, -R ≤ a n)
   (hv:(∑' n:ℕ, a n*z^n) ≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε) ≤ R:= by
 have hQ0:0 < Q:= by linarith
 have hQ1:1 ≤ Q:= by linarith
 have hlogQ:0 < realLog Q:= log_posR (by linarith)
 have hz0:0 < z:= by linarith
 have hlogz:0 < realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q ≤ (N:ℝ):= le_ceil _
 have hNhi:(N:ℝ) < 60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1 ≤ N:= by
   have:0 < (N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1 ≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0 ≤ z/(3/2):= by positivity
 have hρ1:z/(3/2) ≤ 5/6:= by linarith
 have hlogρ:realLog (5/6:ℝ) ≤ -(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 5/6)
   linarith
 have hdecay:(z/(3/2))^N ≤ Q^(-10:ℝ):= by
   calc
     _ ≤ (5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _ = Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ) < 5/6)]
     _ ≤ Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ) ≤ N:= cast_nonneg N
       nlinarith [mulRight_le hlogρ hN0]
     _ = _:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2:= by
   have hden:0 < 1-z/(3/2):= by linarith
   have hpow:Q^4*Q^(-10:ℝ) ≤ Q⁻¹:= by
     calc
       _ = Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _ ≤ Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _ = Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N ≤ A/Q:= by
     calc
       _ ≤ (A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _ ≤ A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _ = _:= by rw [div_eq_mul_inv]
   have hAQ:A/Q ≤ 1/12:= (div_le_iff₀ hQ0).mpr (by linarith)
   apply (div_le_iff₀ hden).mpr
   nlinarith
 have hres:= residue_lower_bound_of_taylor (by positivity:(0:ℝ) ≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb ha0 ha hN hv htail
 have hzpow:z^N ≤ z*Q^ε:= by
   have hlogz':60*realLog z ≤ ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith
   calc
     _ = Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _ ≤ Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       nlinarith
     _ = _:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0 ≤ R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def zetaRegular:ℂ → ℂ :=
 regularSeries (positiveCoeffs (fun _ => 1)) 1
lemma zetaRegular_diffAt (hs:0 < s.re) :
   DifferentiableAt ℂ zetaRegular s :=
 regularSeries_diffAt zero_le_one (fun _ ht => discr_const_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re (hs:1 < s.re) :
   zetaRegular s = riemannZeta s-1/(s-1):= by
 rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (by simp))
   zero_le_one (fun _ ht => discr_const_bound ht.le) hs,LSeries_positiveCoeffs]
 rw [show (fun _:ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq (hs:0 < s.re) :
   LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re} :=
   fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*zetaRegular s+1) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_diffAt hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ => (s-1)*zetaRegular s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have hz1:z ≠ 1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     zetaRegular_eq_of_one_lt_re hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq (hs:0 < s.re) (hs1:s ≠ 1) :
   zetaRegular s = riemannZeta s-1/(s-1):= by
 have h:= poleRemovedZeta_eq hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn := sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (seriesDiscr f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
lemma closedBall_two_re_norm (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zetaRegular_norm_le_seventeen (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖zetaRegular s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have h:= regularSeries_norm_simple zero_le_one (fun _ ht => discr_const_bound ht.le) hp
 change ‖zetaRegular s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma LFunction_norm_poly {χ:DirChar q} (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have hb:= regularSeries_norm_simple (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => discr_char_bound hχ t) hp
 rw [regularSeries_char_eq hχ hp] at hb
 simp at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [cast_nonneg (α:=ℝ) q]
def regularizedZetaProduct (P:ℂ → ℂ) (s:ℂ):ℂ :=
 zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_diffOn {P:ℂ → ℂ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (regularizedZetaProduct P) {s:ℂ | 0 < s.re}:= by
 have hs:{s:ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ zetaRegular {s:ℂ | 0 < s.re} :=
   fun s hs => (zetaRegular_diffAt hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1):= by
 rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma regularizedZetaProduct_bound {P:ℂ → ℂ} {B:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (regularizedZetaProduct P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (closedBall_two_re_norm hs).1
   linarith
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases hs1:s = 1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (regularizedZetaProduct_diffOn hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:= fun _ => rfl
lemma PrimePowerEq.mul (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma primePower_zeta (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:= by
 simp [hp.ne_zero]
lemma primePower_one (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:= by
 cases k with
 | zero => simp
 | succ k =>
   simp [hp.ne_one]
lemma primePower_char {q p:ℕ} (χ:DirChar q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma arith_convolution_nonneg {f g:ArithmeticFunction ℂ} (hf:∀ n, 0 ≤ f n) (hg:∀ n, 0 ≤ g n) (n:ℕ):0 ≤ (f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
def biquadCoeffs {q r:ℕ} (χ:DirChar q) (ψ:DirChar r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadCoeffs_multiplicative {q r:ℕ} (χ:DirChar q) (ψ:DirChar r) :
   (biquadCoeffs χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma biquadCoeffs_comm {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r) :
   biquadCoeffs χ ψ = biquadCoeffs ψ χ:= by
 unfold biquadCoeffs
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma biquad_prime_zero {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 0) :
   PrimePowerEq p (biquadCoeffs χ ψ) ψ.zetaMul:= by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [primePower_char χ hp, hχ,primePower_one hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,primePower_char χ hp,primePower_char ψ hp,
     hχ,←mul_pow,zero_mul,primePower_one hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,biquadCoeffs,zetaMul] using h
lemma biquad_prime_one {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [primePower_char χ hp,hχ,one_pow,primePower_zeta hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,primePower_char χ hp,hχ,one_pow,one_mul]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquad_prime_neg_one {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [primePower_char ψ hp,primePower_char χ hp,hχ,hψ]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,primePower_char χ hp,primePower_char ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta = χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquadCoeffs_nonneg {q r:ℕ} {χ:DirChar q}
   {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0 ≤ biquadCoeffs χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0 ≤ biquadCoeffs χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [biquad_prime_zero χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [biquad_prime_one χ ψ hp h1 k]
     exact arith_convolution_nonneg (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_zero ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_one ψ χ hp h1 k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [biquad_prime_neg_one χ ψ hp hm hm' k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(biquadCoeffs_multiplicative χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod, Nat.support_factorization] using
     prod_nonneg (fun p hp' => hp p (prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quad_char_im {q:ℕ} {χ:DirChar q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n, (f n).im=0) (hc:c.im=0) (hD:0 ≤ D)
   (hb:∀ t, 1<t → ‖seriesDiscr f c t‖ ≤ D) {x:ℝ} (hx:0<x) :
   (regularSeries f c x).im=0:= by
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(discrTail (seriesDiscr f c) 1 x).im=0:= by
   unfold discrTail
   change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscr f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (seriesDiscr f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(seriesDiscr f c t).im=0:= by simp [seriesDiscr,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [regularSeries,mul_im,hc,he]
lemma quad_LFunction_im {χ:DirChar q} (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←regularSeries_char_eq hχ hx]
 apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _ => discr_char_bound hχ t) hx
 intro n
 simp only [positiveCoeffs]
 split_ifs <;> simp [quad_char_im hχ2]
lemma LSeries_char_summ (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_char_eq (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s = χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma LSeries_zetaMul_eq (χ:DirChar q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (LSeries_char_summ χ hs),LSeries_char_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quad_LFunction_re_pos_of_one_lt {χ:DirChar q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [LSeries_zetaMul_eq χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quad_LFunction_re_pos_one {χ:DirChar q} (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (quad_LFunction_re_pos_of_one_lt hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using quad_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quad_LFunction_re_pos_of_no_root {χ:DirChar q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(quad_LFunction_re_pos_one hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using quad_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def productChar {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r):DirChar (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:DirChar q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma productChar_apply {q r n:ℕ} (χ:DirChar q)
   (ψ:DirChar r):productChar χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [productChar,MulChar.mul_apply,changeLevel_natCast _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma productChar_quad {q r:ℕ} {χ:DirChar q} {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (productChar χ ψ)^2=1:= by
 simp [productChar,mul_pow,←map_pow,hχ,hψ]
lemma productChar_ne_one_of_levels_ne [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   productChar χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _ = _:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma productChar_toArithFunction {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r) :
   toArithmeticFunction (productChar χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,productChar_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= regularizedZetaProduct P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= regularizedZetaProduct_bound hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= signedTaylorCoeff_regular_nonneg ha ha1 hac he
 have hz:1<2-β:= by linarith
 have hz0:0<2-β:= by linarith
 have hzr:2-β<(3/2:ℝ):= by linarith
 have hv:(∑' n:ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   rw [regularizedZetaProduct_eq hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n:= by
   apply (signedTaylorCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= residue_poly_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
   (by simpa [signedTaylorCoeff] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hmem:(β:ℂ) ∈ closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:= (re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
 rw [zetaRegular_eq hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summ (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma biquadCoeffs_summ [NeZero r] (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (biquadCoeffs χ ψ) s:= by
 rw [biquadCoeffs,←productChar_toArithFunction]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (LSeries_zeta_complex_summ hs) (LSeries_char_summ χ hs))
     (LSeries_char_summ ψ hs)) (LSeries_char_summ (productChar χ ψ) hs)
lemma LSeries_biquad_eq [NeZero r] (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeries (biquadCoeffs χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s):= by
 have hz:= LSeries_zeta_complex_summ hs
 have hχ:= LSeries_char_summ χ hs
 have hψ:= LSeries_char_summ ψ hs
 have hp:= LSeries_char_summ (productChar χ ψ) hs
 rw [biquadCoeffs,←productChar_toArithFunction,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
   LSeries_char_eq χ hs,LSeries_char_eq ψ hs,
   LSeries_char_eq (productChar χ ψ) hs]
 ring
lemma quad_residue_lower_of_no_root {χ:DirChar q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,quad_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
     (quad_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs => LFunction_norm_poly hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp [χ.isMultiplicative_zetaMul.map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
   (fun s hs => LSeries_zetaMul_eq χ hs) hv
   (by simpa using quad_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquad_norm_bound [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ≠1) (hψ:ψ≠1) (hp:productChar χ ψ≠1)
   {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= LFunction_norm_poly hp hs
 simp at hp'
 calc
   _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact LFunction_norm_poly hχ hs
     · exact LFunction_norm_poly hψ hs
   _ ≤ _:= by nlinarith [mul_nonneg hq0 hr0]
lemma biquad_residue_lower_of_root [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:productChar ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖:= by
 let P:= fun s => ψ.LFunction s*χ.LFunction s*(productChar ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs => biquad_norm_bound hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using quad_LFunction_im hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using quad_LFunction_im hχ hχ2 (x:=1) zero_lt_one
 have hip:((productChar ψ χ).LFunction 1).im=0:= by
   simpa using quad_LFunction_im hp (productChar_quad hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= zeta_product_residue_lower (P:=P) (a:=biquadCoeffs ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by nlinarith [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (biquadCoeffs_nonneg hψ2 hχ2)
   (by simp [(biquadCoeffs_multiplicative ψ χ).map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => biquadCoeffs_summ ψ χ hs))
   (fun s hs => LSeries_biquad_eq ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma quad_siegel_eventual (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ, ∃ ψ:DirChar (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith [hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= LFunction_norm_small_power (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:productChar ψ χ≠1 :=
     productChar_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
   have hl:= biquad_residue_lower_of_root hχ hχ2 hψ hψ2 hp
     (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (productChar ψ χ) hp 1 (by simp; linarith)
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; nlinarith [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(productChar ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have hlow:= hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):= rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply quad_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ, 0<c ∧ ∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi => hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N:ℕ) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= finite_positive_lower
     ((univF:Finset (DirChar (N+1))).filter (·≠1))
     (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma quad_siegel (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= quad_siegel_eventual hε hε1
 obtain ⟨d,hd,hdb⟩:= LFunction_one_finite_lower ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith) (by linarith)
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _ ≤ ∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n∈range N,D:= sum_le_sum (fun n _ => hb n)
       _ = N*D:= by simp
       _ ≤ q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he := Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def charMean {q:ℕ} (χ:DirChar q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma charMean_norm_le (χ:DirChar q) :
   ‖charMean χ‖≤1:= by
 rw [charMean,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _ => χ.norm_le_one _)
   _ = q:= by simp
lemma charMean_eq_zero {χ:DirChar q} (hχ:χ≠1) :
   charMean χ=0:= by simp [charMean,char_sum_range_zero hχ]
lemma discr_charMean_bound (χ:DirChar q)
   {t:ℝ} (ht:1≤t) :
   ‖seriesDiscr (positiveCoeffs (fun n => χ (n:ZMod q))) (charMean χ) t‖≤2*q+3:= by
 let c:= charMean χ
 have hc := charMean_norm_le χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,charMean]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have ht0:0≤t:= by linarith
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith
 have heq:seriesDiscr (positiveCoeffs (fun n => χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [seriesDiscr,sum_positiveCoeffs,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _ ≤ (q:ℝ)*2+2+1:= by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _ = _:= by ring
lemma LFunction_regularSeries_charMean (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = regularSeries (positiveCoeffs (fun n => χ (n:ZMod q))) (charMean χ) s+
     charMean χ/(s-1):= by
 rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht => discr_charMean_bound χ ht.le) hs,
   sub_add_cancel,LSeries_positiveCoeffs,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_deriv_norm_small_power hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:regularSeries (positiveCoeffs (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
   exact regularSeries_char_eq hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => discr_char_bound hχ t) s hs
 convert hb using 1
 congr 3
 ring
def charRegular {q:ℕ} (χ:DirChar q):ℂ → ℂ :=
 regularSeries (positiveCoeffs (fun n => χ (n:ZMod q))) (charMean χ)
lemma char_line_bounds (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖charRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= regularSeries_norm_small_power hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= LFunction_deriv_norm_small_power hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (charMean χ) (2*q+3) (positiveCoeffs_zero _)
     (positiveCoeffs_norm_le (fun n => χ.norm_le_one _)) (charMean_norm_le χ)
     (by positivity) (fun t ht => discr_charMean_bound χ ht) s (by linarith)
   change ‖charRegular χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith)
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith
 have hE0:0<E:= by linarith
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp [add_re, mul_re, I_re, I_im, add_im, mul_im]

 at h
 rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖charRegular χ s‖+1/‖s-1‖:= by
 rw [LFunction_regularSeries_charMean χ hs]
 apply (norm_add_le _ _).trans
 dsimp [charRegular]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (charMean_norm_le χ) (norm_nonneg _)
lemma charRegular_eq_nonprincipal {χ:DirChar q} (hχ:χ≠1) {s:ℂ} (hs:0<s.re):charRegular χ s=χ.LFunction s:= by
 rw [charRegular,charMean_eq_zero hχ,regularSeries_char_eq hχ hs]
lemma nonprincipal_line_lower_aux {χ:DirChar q} (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 have hhc:0<K+K/c:= by positivity
 have hKP := one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     simp
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= hdiff
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hsmall.2 (by positivity)
       _ = _:= by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have htri:= norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):= by ring
     have hsi':= hsi hsmall.1
     rw [he] at hsi'
     linarith
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply three_four_one_lower (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
       have hreg:= hr (1:DirChar q) (1+δ) (by simp; linarith) hn
       have hp:= LFunction_norm_le_regular_add_pole (1:DirChar q)
         (s:=1+δ) (by simp; linarith)
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd := mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       nlinarith
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= line_growth_lipschitz (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0 := (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         have hP2:P≤P^2:= by nlinarith
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         rw [charRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
         have hP2:P≤P^2:= by nlinarith
         exact hreg.trans (by nlinarith [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma nonprincipal_line_lower (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= char_line_bounds (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= quad_siegel (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= nonprincipal_line_lower_aux hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma char_interior_lower (χ:DirChar q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith
 have hb (ψ:DirChar q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:DirChar q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:= by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):= hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:= by convert hu using 1 <;> ring
 have hv:= le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:= by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {χ:DirChar q} (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hdif:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (char_interior_lower χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= char_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= regularSeries_norm_small_power hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= regularSeries_deriv_norm_small_power hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) zero_le_one (fun t ht => discr_const_bound ht) s (by linarith)
 have hb₁:= h₁ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) zero_le_one (fun t ht => discr_const_bound ht) s hs
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_deriv_eq_regular (hs:0 < s.re) (hs1:s≠1) :
   deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [zetaRegular_eq hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (zetaRegular_diffAt hs).hasDerivAt.add hd
 simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2 ≤ 4*(|t|+2)) (hwn:‖w‖+2 ≤ 4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,hzt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖charRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= char_line_bounds hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= zetaRegular_bounds hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith
 have hK₁':0 < K₁:= by linarith
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [zeta_deriv_eq_regular (by linarith) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_high_line_lower_aux (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖charRegular ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith
 have hP0:0 < P:= by linarith
 have hKP := one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith) hn
     have hp:= LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ) (by simp; linarith)
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     nlinarith
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have hfrac := div_le_one_of_le₀ hden (norm_nonneg _)
     linarith
   have hprod:= (1:DirChar 1).norm_LFunction_product_ge_one hδ t
   simp [LFunction_modOne_eq, norm_mul, norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zeta_high_line_lower (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ t:ℝ, 1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0 < ε/14) (by linarith:ε/14 ≤ 1/2)
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1 ≤ P:= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= zeta_high_line_lower_aux ht hK hP
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:DirChar 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= horizontal_growth_lipschitz hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= char_interior_lower (1:DirChar 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular (hs:0 < s.re) :
   deriv (poleRemovedL (1:DirChar 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s:= by
 have he:poleRemovedL (1:DirChar 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_diffAt hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (poleRemovedL (1:DirChar 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= zetaRegular_bounds (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [principal_deriv_eq_regular (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _ = _:= by ring
lemma principal_strip_lower (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= zeta_high_strip_lower hε hε1
 let F:= poleRemovedL (1:DirChar 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [abs_le,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((poleRemovedL_diff 1).continuous.continuousAt).inv₀
     (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp [F, poleRemovedL, LFunctionTrivChar₁, update_of_ne hz1, LFunctionTrivChar, LFunction_modOne_eq]

   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith
   have hlow:= hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t| ≤ 1:= le_of_not_ge ht
   have hzS:z∈S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _ = 1/D:= by ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
def logRiesz (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma near_line_denominator {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r ≤ 1/4)
   (hw:w∈closedBall z r) :
   w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4 ≤ w.re:= by linarith
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hna := hwre.trans (re_le_norm w)
 have hnb:3/4 ≤ ‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp [add_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith [abs_im_le_norm z]
 have hb:|z.im| ≤ ‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp [add_im] at hi
   linarith
 have ha':|z.im|+2 ≤ 4*‖w‖:= by linarith
 have hb':|z.im|+2 ≤ 4*‖w+1‖:= by linarith
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0 ≤ |z.im|+2) (by positivity:0 ≤ 4*‖w‖)
 nlinarith
lemma logRiesz_local {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (logRiesz f) (ball z r) ∧
     ∀ w∈closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= near_line_denominator hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= near_line_denominator hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     nlinarith
   simp only [logRiesz,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= logRiesz_local hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= logRiesz_iteratedDeriv_bound n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1 ≤ σ) (hσ2:σ ≤ 2)
   (hP:1 ≤ P) (hd:0 ≤ d) (hd1:d ≤ 1/4) (hdη:d ≤ η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2):= by
 have hr:d/P^2 ≤ d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp [sub_re, add_re, mul_re, I_re, I_im, norm_sub_rev]
 at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp [add_re, add_im, mul_re, mul_im, I_re, I_im, abs_of_nonneg (by linarith:0 ≤ σ)]

 at hnz
 constructor <;> linarith [abs_nonneg t]
lemma nonprincipal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= nonprincipal_strip_lower hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= LFunction_deriv_norm_small_power (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0 < X:= by linarith
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε) ≤ _ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2) ≤ 3*X:= by
     dsimp [X]
     nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _ ≤ K₀*((q+2)*(‖w‖+2))^ε:= h
     _ ≤ K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _ = K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp [add_im, mul_im, I_re, I_im]
 at hh
 change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def rieszKernel:ℝ → ℂ:= (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma hasMellin_rieszKernel (hs:0<s.re) :
   HasMellin rieszKernel s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ => (Ioc 0 1).indicator (fun _:ℝ => (1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma rieszKernel_eq_max (hx:0<x):rieszKernel x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
 · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt (hx:0<x):ContinuousAt rieszKernel x:= by
 have he:rieszKernel =ᶠ[𝓝 x] (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact rieszKernel_eq_max hy
 exact (show ContinuousAt (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha := hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith
 have hai := abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp := one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma rieszDenominator_verticalIntegrable (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ => 1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ => 1/(s*(s+1))) x=rieszKernel x:= by
 have hσ0:(0:ℝ)<σ:= by linarith
 have hm (t:ℝ):mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_rieszKernel (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin rieszKernel) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact rieszDenominator_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
   (rieszKernel_continuousAt hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= principal_strip_lower hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= principal_deriv_growth hε hε1
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0 < X:= by linarith
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (poleRemovedL (1:DirChar 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= logRiesz_power_bound n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (poleRemovedL_diff (1:DirChar 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp [add_im, mul_im, I_re, I_im]
 at hh
 change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma prim_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= nonprincipal_logRiesz_bound n
 obtain ⟨D₁,hD₁,h₁⟩:= principal_logRiesz_bound n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1 ≤ ((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1 ≤ ((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0 ≤ (|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [poleRemovedL,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analytAt (χ:DirChar q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith
 exact (primeLogDerivativeRegular_analytAt χ (poleRemovedL_ne_zero χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analytAt_iteratedDeriv_local {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ => f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ => (t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ => f (z+a*t)) =
     fun t:ℝ => a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ => z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((analytAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def decayMajorant (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:= by
 change Integrable (fun t:ℝ => (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t):Integrable g:= by
 exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma int_norm_le_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t) :
   ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t):= by
 rw [←integral_const_mul]
 exact integral_mono (integrable_of_decay_bound hg hb).norm
   (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ, Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖ ≤ M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ) ≤ 2*Real.pi:= by linarith [Real.pi_gt_three]
 have hpow:|u|^n ≤ (2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:= rieszKernel_mellinInv hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma riesz_inverse_integrand_norm (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma riesz_inverse_integrand_summ (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ, Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ => ∫ t:ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (fun t:ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ => (0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [riesz_inverse_integrand_norm hy]
   exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
 refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
 simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= riesz_inverse_integrand_summ hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact mellinInv_term_riesz hσ hy a n
def rieszSum (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx' := (le_floor_iff hx.le).mp hnx
   have hm0 := mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),rieszKernel,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h => hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,rieszKernel,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma rieszSum_mellinInv (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:= by
 rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
def poleRieszKernel (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel (hs:1<s.re) :
   HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):= by
 have h₀:= hasMellin_rieszKernel (s:=s) (by linarith)
 have h₁:= hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
 have hshift :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul rieszKernel s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma poleRieszKernel_continuousAt (hy:0<y) :
   ContinuousAt poleRieszKernel y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
 apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ => (t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ => 1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
   · intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:= by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have hh:1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1):= one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y:= by
 have hm (t:ℝ):mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_poleRieszKernel (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin poleRieszKernel) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact poleRiesz_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ poleRieszKernel hy
   (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
 simp only [mellinInv,hm]
lemma poleRieszKernel_inv (hx:1≤x) :
   poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith
 have hy := one_div_pos.mpr hx0
 have hy1 := (div_le_one hx0).mpr hx
 rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn := ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma mellinInv_integrable (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, neg_re, add_re, mul_re, I_re, I_im]

lemma mellinInv_add_of_verticalIntegrable (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def logRieszVertical (χ:DirChar q)
   (σ t:ℝ):ℂ:= logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (logRieszVertical χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 convert vertical_contDiff h using 1
 ext t
 dsimp [logRieszVertical]
 congr 1
 ring
lemma logRieszVertical_iteratedDeriv (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (logRieszVertical χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 have he:logRieszVertical χ σ=(fun t:ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ t:ℝ, 1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t:= by
 obtain ⟨D,hD,hb⟩:= prim_logRiesz_bound n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t:= by
   dsimp [decayMajorant]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):= by gcongr
   _ = _:= by ring
lemma logRieszVertical_integrable (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (logRieszVertical χ σ)):= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 exact integrable_of_decay_bound
   ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma logRiesz_mellinInv_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 let J:ℝ:= ∫ t, decayMajorant t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith
 have hlog := log_posR hx
 have hi:= logRieszVertical_integrable χ hp hσ hσ2
 have hg:= logRieszVertical_contDiff χ hσ
 have hb' :=
   int_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= fourierInv_decay hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (realLog x)‖ ≤ _
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J ≤ |J|+1:= by linarith [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _ = _:= by ring
open Complex Real Set MeasureTheory Filter Topology
def primeCoeffs {q:ℕ} (χ:DirChar q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def charMain {q:ℕ} (χ:DirChar q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma charMain_norm_le {q:ℕ} (χ:DirChar q):‖charMain χ‖≤1:= by
 unfold charMain
 split_ifs <;> norm_num
lemma primeCoeffs_summ {q:ℕ} (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (primeCoeffs χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoeffs_norm_le (χ:DirChar q) (n:ℕ) :
   ‖primeCoeffs χ n‖≤realLog n:= by
 rw [primeCoeffs,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeries (primeCoeffs χ) s/(s*(s+1))=
     logRiesz (poleRemovedL χ) s+charMain χ*(1/((s-1)*s*(s+1))):= by
 have he:= primeLogDerivativeRegular_eq χ hs
 change primeLogDerivativeRegular χ s=LSeries (primeCoeffs χ) s-_ at he
 have hlog:logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 rw [hlog,he,charMain]
 split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (logRiesz (poleRemovedL χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ => logRiesz (poleRemovedL χ) (σ+t*I)):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma primeRiesz_mellinInv (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
     rieszSum (primeCoeffs χ) x-charMain χ*poleRieszKernel (1/x):= by
 have he:rieszSum (primeCoeffs χ) x=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*poleRieszKernel (1/x):= by
   rw [←rieszSum_mellinInv hσ.le hx _ (primeCoeffs_summ χ (by simpa using hσ))]
   calc
     _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
         charMain χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [primeRiesz_identity χ (by simpa using hσ)]
     _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
         mellinInv σ (fun s => charMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
         (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
     _ = _:= by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma primeRiesz_error_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1<σ → σ≤2 → 1<x →
       ‖rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= logRiesz_mellinInv_bound n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= primeRiesz_mellinInv χ hp hσ hσ2 (by linarith:0<x)
 rw [poleRieszKernel_inv hx.le] at he
 have he':rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (charMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def wtedPrefix (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma wtedPrefix_difference (hh:0≤h) (a:ℕ → ℂ) :
   wtedPrefix a (x+h)-wtedPrefix a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold wtedPrefix
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma wtedPrefix_tail_bound {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith)
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith [lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith:0≤x+h)
   linarith
 calc
   _ ≤ ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _ = ((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp
   _ ≤ _:= mulRight_le hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖wtedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖wtedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= wtedPrefix a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= wtedPrefix_difference (x:=x) hh.le a
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _ = ‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _ ≤ _:= by
       have hT := wtedPrefix_tail_bound hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h, mul_comm _ h, hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma wtedPrefix_eq_mul_rieszSum (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   wtedPrefix a x=(x:ℂ)*rieszSum a x:= by
 unfold wtedPrefix rieszSum
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma rpow_one_add_inv_log (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith
 have hlog := (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma primeWted_error_bound (a:ℝ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 1<x → 1≤realLog x →
       ‖wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= primeRiesz_error_bound ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith
 have hlog := log_posR hx
 have hσ:1<1+1/realLog x:= by linarith [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith
 have he:wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2=
     (x:ℂ)*(rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2):= by
   rw [wtedPrefix_eq_mul_rieszSum _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [rpow_one_add_inv_log hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _ ≤ _:= by
     have hn := le_ceil a
     gcongr
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharError_log_bound (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ, 0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖primeCharError x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= primeWted_error_bound (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith
 have hx1:1<x:= by linarith
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith
 have ha:0<a:= by dsimp [a]; linarith
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith
 have hy:1<x+h:= by linarith
 have hy2:x+h≤2*x:= by linarith
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _ ≤ realLog (x^2):= log_le_log (by linarith) (by nlinarith)
     _ = _:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):= ‖wtedPrefix (primeCoeffs χ) y-charMain χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _ ≤ D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _ ≤ D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _ = _:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖primeCoeffs χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith:0≤x+h)).mp (memIocF.mp hn).2
   exact (primeCoeffs_norm_le χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:primeCharError x χ=
     (∑ n∈IocF 0 ⌊x⌋₊, primeCoeffs χ n)-charMain χ*(x:ℂ):= by
   classical
   simp only [primeCharError,primeCharPrefix,primeCoeffs,charMain]
   split_ifs <;> simp
 rw [heq]
 have hu:= prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
   (primeCoeffs χ) (charMain χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2 at hu
 have hδ:‖charMain χ‖*h/2≤h:= by
   have:= mulRight_le (charMain_norm_le χ) hh0.le
   linarith
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith
 have herr:(E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith
     _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _ = (15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _ = 15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _ ≤ _:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _ = L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _ ≤ _:= mulRight_le hpower (by positivity)
       nlinarith [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _ = 4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2:= hu
   _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _ = _:= by ring
lemma siegelWalfisz:SiegelWalfisz:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= primeCharError_log_bound A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop, 2≤x ∧ 1≤realLog x ∧ (realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma bombieriVinogradov:BombieriVinogradov :=
 bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end LargePrimeGaps
end OAI

open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster

lemma classError (hx:2 ≤ x) {q c:ℕ} (hc:c < q)
   (hcop:c.Coprime q) :
   |(∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = c), realLog p) -
       x/q.totient| ≤ (endptError x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = c)
 have hP:s.filter Nat.Prime = P:= by
   ext n
   simp [s, P]
   constructor
   · rintro ⟨⟨⟨_, hb⟩, hm⟩, hp⟩
     exact ⟨by omega, hp, hm⟩
   · rintro ⟨hb, hp, hm⟩
     exact ⟨⟨⟨hp.pos, by omega⟩, hm⟩, hp⟩
 have hsum:∑ n ∈ s.filter Nat.Prime, mangoldt n =
     ∑ p ∈ P, realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n ∈ s.filter (fun n => ¬ n.Prime), mangoldt n
 have hD:D ≤ 2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
     (fun n _ _ => vonMangoldt_nonneg)
 have hD0:0 ≤ D:= sum_nonneg fun n _ => vonMangoldt_nonneg
 have hsplit:(∑ p ∈ P, realLog p)+D =
     residuePrefix mangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (endptError x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r => if Nat.Coprime r q then
     NNReal.mk |residuePrefix mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop, NNReal.coe_mk, endptError] using NNReal.coe_le_coe.mpr h
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1, hsup.2, hsplit, hD, hD0]

end PrimeCluster

namespace PrimeCluster
open Finset Real Filter
lemma bounded_range {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
   ∃ C:ℝ, 0≤C ∧ ∀ x:ℝ, 2≤x → x≤X → ∀ a:ℕ→ℕ,
     (∑ q ∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q),
         log p-x/(totient q:ℝ)|) ≤ C*x/(log x)^A:= by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:= by linarith
 have l2:0<log 2:= log_pos (by norm_num)
 have lX:0<log X:= log_pos (by linarith)
 have T0:0≤T:= by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0<x:= by linarith
 have lx:0<log x:= log_pos (by linarith)
 have lp:= rpow_pos_of_pos lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= floor_mono (div_le_div₀ (sqrt_nonneg _)
   (sqrt_le_sqrt hxX) (rpow_pos_of_pos l2 B)
   (rpow_le_rpow l2.le (log_le_log (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q)).card ≤ ⌊X⌋₊+1 :=
   (card_filter_le _ _).trans (by simpa using add_le_add_rightN (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q),
       log p-x/(totient q:ℝ)| ≤ T:= by
   let S:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q)
   have su:(∑ p ∈ S, log p) ≤ ((⌊X⌋₊:ℝ)+1)*X:= by
     calc _ ≤ ∑ p ∈ S, X:= by
            apply sum_le_sum; intro p hp
            have pp:= (mem_filter.mp hp).2.1
            have pn:= mem_range.mp (mem_filter.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (floor_le xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _ ≤ _:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p ∈ S, log p:= sum_nonneg (fun p hp =>
     log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast totient_pos.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p ∈ S, log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [abs_le]
   constructor <;> nlinarith [div_nonneg xp.le (by positivity:(0:ℝ)≤totient q),
     mul_nonneg (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q ∈ Icc 1 Q, |∑ p ∈ (range (⌊x⌋₊+1)).filter
     (fun p => p.Prime ∧ p%q=a q%q), log p-x/(totient q:ℝ)|) ≤ K*T:= by
   calc _ ≤ ∑ _q ∈ Icc 1 Q, T:= sum_le_sum each
        _ ≤ _:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _ ≤ K*T*(log X)^A:= mul_le_mul est (rpow_le_rpow lx.le (log_le_log xp hxX) hA.le) lp.le (by positivity)
      _ ≤ _:= le_mul_of_one_le_right (by positivity) (by linarith)

end PrimeCluster

namespace PrimeCluster

open OAI.LargePrimeGaps Finset Real Filter

lemma primeBV (hbv:BombieriVinogradov) :
   ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ a:ℕ → ℕ,
     (∀ q, (a q).Coprime q) →
     (∑ q ∈ Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = a q % q),
         log p-x/q.totient|) ≤ C*x/(log x)^A:= by
 intro A hA
 obtain ⟨b, hb, M, hM, X, _, h⟩:= hbv A hA
 let B:= max b (A+1)
 let T:= max (max X (exp 1)) 3
 have hT:3 ≤ T:= le_max_right _ _
 obtain ⟨D, hD, small⟩:= bounded_range hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B, max D (M+2), ?_⟩
 intro x hx a ha
 have hx0:0 < x:= by linarith
 have hl:0 < log x:= log_pos (by linarith)
 by_cases hxT:x ≤ T
 · exact (small x hx hxT a).trans (by gcongr; exact le_max_left _ _)
 have hXT:X ≤ T:= (le_max_left _ _).trans (le_max_left _ _)
 have heT:exp 1 ≤ T:= (le_max_right _ _).trans (le_max_left _ _)
 have hl1:1 ≤ log x:= (le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:= ⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ) ≤ √x/log x^B:= floor_le (by positivity)
 have hB:log x^b ≤ log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
 have hBA:log x^(A+1) ≤ log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_right _ _)
 have hQ:Q ≤ ⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow, rpow_neg hl.le, ← div_eq_mul_inv]
   exact floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB)
 have herr:= h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at herr => rw [rpow_neg hl.le, ← div_eq_mul_inv]
 have hmain:(∑ q ∈ Icc 1 Q, (endptError x q:ℝ)) ≤ M*x/log x^A:= by
   refine le_trans ?_ herr
   exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _ => NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x) ≤ √x:= by
   have hq:= (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
   rw [rpow_add hl, rpow_one] at hBA
   exact (mulLeft_le hBA (cast_nonneg _)).trans hq
 have hprimepow:(Q:ℝ)*(2*√x*log x) ≤ 2*x/log x^A:= by
   apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
   nlinarith only [mulRight_le hQ' (sqrt_nonneg x), sq_sqrt hx0.le]
 calc
   _ ≤ ∑ q ∈ Icc 1 Q, ((endptError x q:ℝ)+2*√x*log x):= by
     apply sum_le_sum
     intro q hq
     exact classError hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _ = (∑ q ∈ Icc 1 Q, (endptError x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _ ≤ M*x/log x^A+2*x/log x^A:= add_le_add hmain hprimepow
   _ ≤ _:= by rw [← add_div, ← add_mul]; gcongr; exact le_max_right _ _

end PrimeCluster

namespace PrimeCluster
def PrimeClusters : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ (H : Finset ℕ) (M b : ℕ), k ≤ H.card → 0 < M →
    (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M * x + b + a) →
    ∀ N : ℕ, ∃ x, N < x ∧ r ≤ (H.filter fun a => (M * x + b + a).Prime).card
end PrimeCluster

namespace MaynardH2

open scoped BigOperators

lemma sum_inv_sq_bounds (B:ℕ) (hB:1 ≤ B) :
   1 ≤ ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ≤ 2-1/(B:ℝ):= by
 induction B with
 | zero => omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1 ≤ m+1:= by omega
     obtain ⟨hlo, hhi⟩:= ih hm
     rw [sum_range_succ]
     constructor
     · have hnn:(0:ℝ) ≤ (1:ℝ)/((m+1+1:ℕ):ℝ)^2:= by positivity
       linarith
     · have hstep:(1:ℝ)/((m+1+1:ℕ):ℝ)^2 ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):= by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):= by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):= by positivity
         have hdiff:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):= by
           field_simp
           push_cast
           ring
         rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
         have hle:((m+1:ℕ):ℝ) ≤ ((m+1+1:ℕ):ℝ):= by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith

lemma pi_sum_wt_factor (hL:1 ≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
     ∏ i ∈ univF.erase m, w i (a i) =
   ∏ i ∈ univF.erase m, ∑ b:Fin L, w i b:= by
 let S:Finset (Fin k):= univF.erase m
 have hprod:∏ i ∈ S, ∑ b:Fin L, w i b =
     ∑ f ∈ (univF:Finset (Fin k → Fin L)).filter (fun f => f m = ⟨0, hL⟩),
       ∏ i ∈ S, w i (f i):= by
   rw [Finset.prod_sum]
   symm
   refine sum_nbij'
     (fun f => fun i _ => f i)
     (fun g => fun i => if hi:i ∈ S then g i hi else ⟨0, hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (fun i _ => mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _, by simp [S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i ∈ S
     · simp [hi]
     · have him:i = m:= by
         by_contra hne
         exact hi (mem_eraseF.mpr ⟨hne, mem_univF i⟩)
       subst him
       simp [hi, hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (fun i => w i (f i))).symm
 exact hprod.symm

lemma maynard_wts_from_params (M_target:ℝ) (B k L:ℕ)
   (hB4:4 ≤ B) (hkB:k = 4*B)
   (hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ))
   (hL_def:L = ceil (2*(k:ℝ) *
     ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 have hB1:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have hS0_bounds:= sum_inv_sq_bounds B hB1
 have hS0_ge:1 ≤ S0:= hS0_bounds.1
 have hS0_lt:S0 < 2:= by
   have hpos:(0:ℝ) < 1/(B:ℝ):= by positivity
   linarith [hS0_bounds.2]
 have hS1_gt16:16 < S1:= by
   have:0 ≤ max M_target 0:= le_max_right _ _
   linarith
 set mu:ℝ:= S1/S0 with hmu_def
 have hmu_gt8:8 < mu:= by
   rw [hmu_def, lt_div_iff₀ (by linarith)]
   linarith
 have hmu_ge1:1 ≤ mu:= by linarith
 have hk1:1 ≤ k:= by omega
 have hL_eq:L = ceil (2*(k:ℝ)*mu)+B:= hL_def
 have hL_ge_2kmu:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have hsub:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [hsub]
   exact le_ceil _
 have hL_gt_k:k < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have hkpos:(0:ℝ) < (k:ℝ):= by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= le_ceil _
       _ ≤ (L:ℝ):= by
         have hle:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast hle
   exact_mod_cast lt_of_lt_of_le h1 h2
 have hL1:1 ≤ L:= by omega
 have hBL:B ≤ L:= by omega
 have hL_le:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have hceil:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     Nat.ceil_lt_add_one (by positivity)
   have hLcast:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [hL_eq]; push_cast; ring
   have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
   have hBpos:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast hB4
   nlinarith
 let g:Fin L → ℝ:= fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have hg_nonneg:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have hg_sum_sq:∑ b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Fin.sum_univ_eq_sum_range (fun j => (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (fun j _ => ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [sum_filter]
     _ = S0:= by rw [hS0_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_sum:∑ b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [sum_filter]
     _ = S1:= by rw [hS1_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_mean:∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact hg_sum
 have hS0_ne:S0 ≠ 0:= by linarith
 have hS1_eq_mu_S0:S1 = mu*S0:= by rw [hmu_def, div_mul_cancel₀ _ hS0_ne]
 let c:(Fin k → Fin L) → ℝ:= fun a =>
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨hk1, hL1, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact prod_nonneg (fun i _ => hg_nonneg (a i))
   · linarith
 · intro a hgt
   dsimp [c]
   rw [if_neg (not_le.mpr hgt)]
 · let a0:Fin k → Fin L:= fun _ => ⟨0, hL1⟩
   have ha0:c a0 = 1:= by
     dsimp [c, a0]
     have hsum:∑ _i:Fin k, (0+1) = k:= by simp
     rw [hsum, if_pos (by omega)]
     refine Finset.prod_eq_one (fun i _ => ?_)
     dsimp [g]; rw [if_pos (by omega)]; norm_num
   have hge:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     Finset.single_le_sum (f:= fun a => (c a)^2) (fun a _ => sq_nonneg _) (mem_univF a0)
   rw [ha0] at hge
   linarith
 · have hI_le:∑ a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine sum_le_sum (fun a _ => ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact prod_nonneg (fun i _ => sq_nonneg _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [prod_sumT]
       _ = S0^k:= by simp [hg_sum_sq]
   have hJm_ge:∀ m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
         (∑ b:Fin L, c (update a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩)
     let Sm:Finset (Fin k):= univF.erase m
     have hSm_card:Sm.card = k-1:= by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:= fun a => ∏ i ∈ Sm, (g (a i))^2
     have hW_nonneg:∀ a, 0 ≤ W a:= fun a => prod_nonneg (fun i _ => sq_nonneg _)
     have hW_sum:∑ a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= pi_sum_wt_factor hL1 m (fun _ b => (g b)^2)
         _ = S0^(k-1):= by simp [hg_sum_sq, hSm_card]
     let Y:(Fin k → Fin L) → ℕ:= fun a => ∑ i ∈ Sm, ((a i).val+1)
     have hgood:∀ a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (update a m b))^2 = S1^2*W a:= by
       intro a _ hYa
       have hterm:∀ b:Fin L, c (update a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have hsum_le:∑ i:Fin k, ((update a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have heq:∑ i ∈ Sm, ((update a m b i).val+1) = Y a:= by
               refine sum_congr rfl (fun i hi => ?_)
               have hne:i ≠ m:= (mem_eraseF.mp hi).1
               simp [update_of_ne hne]
             simp only [Function.update_self]
             rw [heq]
             omega
           dsimp [c]
           rw [if_pos hsum_le, ← mul_prod_erase _ _ (mem_univF m)]
           simp only [Function.update_self]
           congr 1
           refine prod_congr rfl (fun i hi => ?_)
           have hne:i ≠ m:= (mem_eraseF.mp hi).1
           simp [update_of_ne hne]
         · have hgb:g b = 0:= by dsimp [g]; rw [if_neg hb]
           rw [hgb, zero_mul]
           dsimp [c]
           split_ifs with hle
           · rw [← mul_prod_erase _ _ (mem_univF m)]
             simp [Function.update_self, hgb]
           · rfl
       simp_rw [hterm]
       rw [← sum_mul, hg_sum, mul_pow, ← prod_pow]
     have hJm_good:S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= by
       rw [mul_sum]
       calc ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (fun a => Y a ≤ L-B),
               (∑ b:Fin L, c (update a m b))^2:= by
             refine sum_congr rfl (fun a ha => ?_)
             rw [mem_filter] at ha
             exact (hgood a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2 :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
               (fun _ _ _ => sq_nonneg _)
     -- Markov's inequality at twice the mean controls the discarded mass.
     have hmoment (i : Fin k) (hi : i ∈ Sm) :
         ∑ a ∈ Um, (((a i).val+1:ℕ):ℝ)*W a = mu*S0^(k-1) := by
       let w (r : Fin k) (b : Fin L) := if r = i then ((b.val+1:ℕ):ℝ)*(g b)^2 else (g b)^2
       have split (a : Fin k → Fin L) : (((a i).val+1:ℕ):ℝ)*W a = ∏ r ∈ Sm, w r (a r) := by
         unfold W
         rw [← mul_prod_erase Sm _ hi, ← mul_prod_erase Sm (fun r => w r (a r)) hi]
         have rest := prod_congr (s₁ := Sm.erase i) (s₂ := Sm.erase i) rfl
           (f := fun r => w r (a r)) (g := fun r => (g (a r))^2)
           (fun r hr => by simp [w, (mem_eraseF.mp hr).1])
         rw [rest]; simp [w, mul_assoc]
       simp_rw [split]
       rw [pi_sum_wt_factor hL1 m w, ← mul_prod_erase Sm _ hi]
       have rest : (∏ r ∈ Sm.erase i, ∑ b, w r b) = S0^((Sm.erase i).card) := by
         rw [← prod_const]
         exact prod_congr rfl (fun r hr => by simp [w, (mem_eraseF.mp hr).1, hg_sum_sq])
       rw [rest, Finset.card_erase_of_mem hi, hSm_card]
       simp only [w, ↓reduceIte, hg_mean, hS1_eq_mu_S0]
       rw [mul_assoc, ← pow_succ']
       congr 2
       omega
     have hbad:∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       let bad := Um.filter (fun a => ¬ Y a ≤ L-B)
       have hkpos : 0 < (k:ℝ)*mu := mul_pos (by positivity) (by linarith)
       have bound : (2*(k:ℝ)*mu)*(∑ a ∈ bad, W a) ≤ (k:ℝ)*(mu*S0^(k-1)) := by
         rw [mul_sum]
         calc
           _ ≤ ∑ a ∈ bad, (Y a:ℝ)*W a := by
             apply sum_le_sum
             intro a ha
             have hlt : L-B < Y a := lt_of_not_ge (mem_filter.mp ha).2
             exact mulRight_le (hL_ge_2kmu.trans (by exact_mod_cast hlt.le)) (hW_nonneg a)
           _ ≤ ∑ a ∈ Um, (Y a:ℝ)*W a := sum_le_sum_of_subset_of_nonneg
             (filter_subset _ _) (fun a _ _ => mul_nonneg (cast_nonneg _) (hW_nonneg a))
           _ = ∑ i ∈ Sm, ∑ a ∈ Um, (((a i).val+1:ℕ):ℝ)*W a := by simp only [Y, Nat.cast_sum, sum_mul]; rw [sum_comm]
           _ = ((k-1:ℕ):ℝ)*(mu*S0^(k-1)) := by rw [sum_congr rfl hmoment, sum_const, hSm_card, nsmul_eq_mul]
           _ ≤ _ := mulRight_le (by exact_mod_cast Nat.sub_le k 1) (mul_nonneg (by linarith : 0 ≤ mu) (pow_nonneg (by linarith : 0 ≤ S0) _))
       change (∑ a ∈ bad, W a) ≤ _
       apply le_of_mul_le_mul_left (a := 2*(k:ℝ)*mu) _ (by linarith only [hkpos])
       linarith only [bound]
     have hsplit:∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, hW_sum]
     have hgood_ge:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a:= by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a :=
           mulLeft_le hgood_ge (sq_nonneg S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= hJm_good
   have hsum_Jm:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)) ≤
       ∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       _ ≤ _:= sum_le_sum (fun m _ => hJm_ge m)
   have hS0_pow:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
   have hLHS:M_target*(∑ a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have hInn:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       sum_nonneg (fun a _ => sq_nonneg _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           mulRight_le (le_max_left _ _) hInn
       _ ≤ (max M_target 0)*S0^k :=
           mulLeft_le hI_le (le_max_right _ _)
   have hmid:(max M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have hLpos:(0:ℝ) < (L:ℝ):= cast_posN.mpr hL1
     rw [one_div_mul_eq_div, lt_div_iff₀' hLpos]
     have hS0pos:0 < S0^(k-1):= pow_pos (by linarith) (k-1)
     have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
     have hfac:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       mul_pos (mul_pos (mul_pos hkpos (by linarith)) (by linarith)) hS0pos
     have hkey:(L:ℝ)*((max M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             mulRight_le hL_le
               (mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [hS0_pow]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith) hfac
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [hS1_eq_mu_S0]; ring
     exact hkey
   have hRHS:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))) ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2 :=
     mulLeft_le hsum_Jm (one_div_nonneg.mpr (cast_nonneg L))
   linarith

lemma exists_maynard_wts (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 -- Only existence of a sufficiently large harmonic sum is required.
 have large := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (8*max M_target 0+16)
 obtain ⟨B, hB4, hlarge⟩ := ((Filter.eventually_ge_atTop (4:ℕ)).and large).exists
 have hS1_gt : 8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) := by
   simpa only [Nat.cast_add, Nat.cast_one] using hlarge
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1, hL1, c, hc⟩:= maynard_wts_from_params M_target B k L hB4 rfl hS1_gt rfl
 exact ⟨k, L, hk1, hL1, c, hc⟩

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

def recip:ArithmeticFunction ℝ :=
 ⟨fun n => (n:ℝ)⁻¹, by simp⟩

lemma recip_mul (a b:ℕ) :
   recip (a*b) = recip a*recip b:= by
 change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul, mul_inv]

lemma recip_mult:recip.IsMultiplicative :=
 ⟨by simp [recip], fun {_ _} _ => recip_mul _ _⟩

lemma recip_pmul_convolution (f g:ArithmeticFunction ℝ) :
   (f*g).pmul recip = f.pmul recip*g.pmul recip:= by
 ext n
 simp only [pmul_apply, mul_apply, sum_mul]
 refine sum_congr rfl (fun x hx => ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1, recip_mul]
 ring

def sqfreePhi (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0, by simp⟩

lemma sqfreePhi_mult (W:ℕ):(sqfreePhi W).IsMultiplicative:= by
 classical
 refine ⟨by simp [sqfreePhi], ?_⟩
 intro a b hab
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):= by
   rw [Nat.squarefree_mul hab, Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul hab, cast_mul, mul_inv]
 by_cases ha:Squarefree a ∧ a.Coprime W
 · by_cases hb:Squarefree b ∧ b.Coprime W
   · rw [if_pos (hc.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]
   · rw [if_neg (fun h => hb (hc.mp h).2), if_pos ha, if_neg hb, mul_zero]
 · rw [if_neg (fun h => ha (hc.mp h).1), if_neg ha, zero_mul]

def phiCorr (W:ℕ):ArithmeticFunction ℝ :=
 ((μ:ArithmeticFunction ℝ).pmul recip)*sqfreePhi W

lemma phiCorr_mult (W:ℕ):(phiCorr W).IsMultiplicative :=
 (isMultiplicative_moebius.intCast.pmul recip_mult).mul (sqfreePhi_mult W)

lemma phiCorr_convolution (W:ℕ) :
   phiCorr W*recip = sqfreePhi W:= by
 have hzeta:(ζ:ArithmeticFunction ℝ).pmul recip = recip:= zeta_pmul _
 have hone:(1:ArithmeticFunction ℝ).pmul recip = 1:= by
   ext n
   rw [pmul_apply]
   by_cases hn:n = 1 <;> simp [hn, one_apply, recip]
 have hinv:(μ:ArithmeticFunction ℝ).pmul recip*recip = 1:= by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:= by rw [hzeta]
     _ = 1:= by rw [← recip_pmul_convolution, coe_moebius_mul_coe_zeta, hone]
 rw [phiCorr, mul_right_comm, hinv, one_mul]

lemma convolution_prime_pow_succ (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (hf₁:f 1 = 1) (hf:∀ j:ℕ, 2 ≤ j → f (p^j) = 0) :
   (f*g) (p^(k+1)) = g (p^(k+1))+f p*g (p^k):= by
 rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a*g b), Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ', Finset.sum_range_succ']
 simp only [pow_zero, hf₁, one_mul, Nat.div_one, zero_add]
 have hzero:∑ j ∈ rangeF k, f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1)) = 0:= by
   exact sum_eq_zero (fun j _ => by rw [hf _ (by omega), zero_mul])
 rw [hzero, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
 ac_rfl

lemma phiCorr_prime_pow_succ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   phiCorr W (p^(k+1)) =
     sqfreePhi W (p^(k+1))-recip p*sqfreePhi W (p^k):= by
 unfold phiCorr
 rw [convolution_prime_pow_succ _ _ hp k]
 · rw [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
   ring
 · rw [pmul_apply]
   simp [recip]
 · intro j hj
   rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
     Int.cast_zero, zero_mul]

lemma sqfreePhi_one (W:ℕ):sqfreePhi W 1 = 1 :=
 (sqfreePhi_mult W).1

lemma sqfreePhi_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   sqfreePhi W p = if p ∣ W then 0 else ((p:ℝ)-1)⁻¹:= by
 classical
 unfold sqfreePhi
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0) = _
 rw [Nat.totient_prime hp, cast_subN hp.one_le, cast_one]
 by_cases h:p ∣ W
 · simp only [if_pos h, if_neg (fun hc:Squarefree p ∧ p.Coprime W =>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h, if_pos ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]

lemma sqfreePhi_prime_pow (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2 ≤ k) :
   sqfreePhi W (p^k) = 0:= by
 have hsf:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h => by omega
 simp [sqfreePhi, hsf]

lemma phiCorr_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W p =
     if p ∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= phiCorr_prime_pow_succ W hp 0
 simp at h
 rw [h, sqfreePhi_one, mul_one, sqfreePhi_prime W hp]
 change (if p ∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p ∣ W
 · simp [hd]
 · rw [if_neg hd, if_neg hd]
   have hp':(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
   have ha:(p:ℝ) ≠ 0:= by linarith
   have hb:(p:ℝ)-1 ≠ 0:= by linarith
   field_simp
   ring

lemma phiCorr_prime_sq (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W (p^2) =
     if p ∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 rw [show (2:ℕ) = 1+1 by rfl, phiCorr_prime_pow_succ W hp,
   sqfreePhi_prime_pow W hp (by decide), pow_one, sqfreePhi_prime W hp]
 change 0-(p:ℝ)⁻¹*(if p ∣ W then 0 else ((p:ℝ)-1)⁻¹) = _
 by_cases hd:p ∣ W <;> simp [hd, mul_comm]

lemma phiCorr_prime_pow_ge_three (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3 ≤ k):phiCorr W (p^k) = 0:= by
 obtain ⟨j, rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega:k ≠ 0)
 rw [phiCorr_prime_pow_succ W hp, sqfreePhi_prime_pow W hp (by omega),
   sqfreePhi_prime_pow W hp (by omega), mul_zero, sub_zero]

lemma tsum_prime_pow_of_vanish {f:ℕ → ℝ} {p:ℕ} (hf:∀ k, 3 ≤ k → f (p^k) = 0) :
   Summable (fun k:ℕ => f (p^k)) ∧
   (∑' k:ℕ, f (p^k)) = f 1+f p+f (p^2):= by
 have hzero:∀ k ∉ rangeF 3, f (p^k) = 0 :=
   fun k hk => hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
 rw [tsum_eq_sum hzero]
 simp [sum_range_succ]

lemma phiCorr_local_mass (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, phiCorr W (p^k)) =
     if p ∣ W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(tsum_prime_pow_of_vanish (fun _ hk => phiCorr_prime_pow_ge_three W hp hk)).2,
   (phiCorr_mult W).1, phiCorr_prime W hp, phiCorr_prime_sq W hp]
 by_cases hd:p ∣ W <;> simp [hd, sub_eq_add_neg]

lemma summ_of_local_mass_bound {f:ℕ → ℝ} (hf₀:f 0 = 0) (hf₁:f 1 = 1)
   (hf:∀ n, 0 ≤ f n) (hmul:∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
   {b:ℕ → ℝ} (hb:∀ n, 0 ≤ b n) (hbs:Summable b)
   (hs:∀ p:ℕ, p.Prime → Summable (fun k:ℕ => f (p^k)))
   (hle:∀ p:ℕ, p.Prime → (∑' k:ℕ, f (p^k)) ≤ 1+b p) :
   Summable f:= by
 classical
 refine summable_of_sum_range_le hf (c:= Real.exp (∑' p, b p)) fun N => ?_
 obtain ⟨hsm, hsum⟩:= EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf₁ (fun {m n} h => hmul h) (fun {p} hp => by simpa only [norm_eq_absR, abs_of_nonneg (hf _)] using hs p hp) N
 have hsub := hsm.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n ∈ S} ↪ N.smoothNumbers :=
   ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Finset.mem_of_mem_erase n.2))⟩,
     fun _ _ h => Subtype.ext (congrArg (fun z:N.smoothNumbers => (z:ℕ)) h)⟩
 have hS:∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n:= by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n ∈ rangeF N, f n = ∑ n ∈ S, f n:= by
   change _ = ∑ n ∈ (rangeF N).erase 0, f n
   by_cases hN:0 ∈ rangeF N
   · rw [← Finset.sum_erase_add _ f hN, hf₀, add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he, hS]
 calc
   ∑ n ∈ S.attach.map e, f n ≤ ∑' n:N.smoothNumbers, f n :=
     hsub.sum_le_tsum _ (fun n _ => hf n)
   _ = ∏ p ∈ N.primesBelow, ∑' k:ℕ, f (p^k):= hsum.tsum_eq
   _ ≤ ∏ p ∈ N.primesBelow, Real.exp (b p):= by
     refine prod_le_prod (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
     exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Real.add_one_le_exp (b p))
   _ = Real.exp (∑ p ∈ N.primesBelow, b p):= by rw [Real.exp_sum]
   _ ≤ _:= exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _ => hb p)

def wtedCorr (W n:ℕ):ℝ :=
 |phiCorr W n| *(n:ℝ)^(1/4:ℝ)

lemma wtedCorr_nonneg (W n:ℕ):0 ≤ wtedCorr W n :=
 mul_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg n) _)

lemma wtedCorr_one (W:ℕ):wtedCorr W 1 = 1:= by simp [wtedCorr, (phiCorr_mult W).1]

lemma wtedCorr_mul (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   wtedCorr W (a*b) = wtedCorr W a*wtedCorr W b:= by
 rw [wtedCorr, wtedCorr, wtedCorr,
   (phiCorr_mult W).2 h, abs_mul, cast_mul,
   mul_rpow (cast_nonneg a) (cast_nonneg b)]
 ring

lemma wtedCorr_pow_ge_three (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3 ≤ k) :
   wtedCorr W (p^k) = 0:= by
 simp [wtedCorr, phiCorr_prime_pow_ge_three W hp hk]

lemma wtedCorr_local_mass_le (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, wtedCorr W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(tsum_prime_pow_of_vanish (fun _ hk => wtedCorr_pow_ge_three W hp hk)).2,
   wtedCorr_one]
 have hp2:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 have hp0:(0:ℝ) < p:= by linarith
 have hp1:(1:ℝ) ≤ p:= by linarith
 have ha:(0:ℝ) < p-1:= by linarith
 have hpow:(p:ℝ)^(1/4:ℝ) ≤ (p:ℝ)^(1/2:ℝ) :=
   rpow_le_rpow_of_exponent_le hp1 (by norm_num)
 have hsq:(((p^2:ℕ):ℝ))^(1/4:ℝ) = (p:ℝ)^(1/2:ℝ):= by
   rw [cast_pow, ← rpow_natCast, ← rpow_mul hp0.le]
   norm_num
 have hnn:0 ≤ (p:ℝ)^(-3/2:ℝ):= rpow_nonneg hp0.le _
 by_cases hd:p ∣ W
 · simp [wtedCorr, phiCorr_prime W hp, phiCorr_prime_sq W hp, if_pos hd, abs_neg, abs_of_pos (inv_pos.mpr hp0)]

   have hpW:(p:ℝ) ≤ W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs => rw [← Real.rpow_neg_one, ← rpow_add hp0]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num, rpow_add hp0, rpow_one]
   have h:= (mulLeft_le hpow (inv_nonneg.mpr hp0.le)).trans
     (he.trans_le (mulRight_le (hpW.trans (le_max_right (4:ℝ) _)) hnn))
   linarith
 · rw [show wtedCorr W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [wtedCorr, phiCorr_prime W hp, if_neg hd,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
   rw [show wtedCorr W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [wtedCorr, phiCorr_prime_sq W hp, if_neg hd, abs_neg,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)), hsq]]
   have hden:((p:ℝ)*((p:ℝ)-1))⁻¹ ≤ 2*((p:ℝ)^2)⁻¹:= by
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
     nlinarith [mul_nonneg hp0.le (show 0 ≤ (p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)^(-3/2:ℝ):= by
     rw [← rpow_natCast, ← rpow_neg hp0.le, ← rpow_add hp0]
     norm_num
   have key:= mulRight_le hden (rpow_nonneg hp0.le (1/2:ℝ))
   rw [mul_assoc, he] at key
   have hsmall:= mulLeft_le hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
   have hmax:= mulRight_le (le_max_left (4:ℝ) (W:ℝ)) hnn
   linarith

lemma wtedCorr_summ (hW:0 < W) :
   Summable (wtedCorr W):= by
 apply summ_of_local_mass_bound (by simp [wtedCorr]) (wtedCorr_one W)
   (wtedCorr_nonneg W) (fun h => wtedCorr_mul W h)
   (b:= fun p:ℕ => max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
     (rpow_nonneg (cast_nonneg n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp => (tsum_prime_pow_of_vanish
     (fun _ hk => wtedCorr_pow_ge_three W hp hk)).1
 · exact fun _ hp => wtedCorr_local_mass_le hW hp

lemma phiCorr_norm_moment (hW:0 < W) :
   Summable (fun n:ℕ => |phiCorr W n| *(1+realLog n)):= by
 refine ((wtedCorr_summ hW).mul_left 5).of_nonneg_of_le
   (fun n => mul_nonneg (abs_nonneg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [wtedCorr]
 have hn1:(1:ℝ) ≤ n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= rpow_le_rpow_of_exponent_le hn1 (show (0:ℝ) ≤ 1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold wtedCorr
 rw [mul_left_comm]
 exact mulLeft_le (by linarith) (abs_nonneg _)

lemma phiCorr_norm_summ (hW:0 < W) :
   Summable (fun n:ℕ => ‖phiCorr W n‖):= by
 refine (phiCorr_norm_moment hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |phiCorr W n|]
 exact mulLeft_le (by linarith [log_natCast_nonneg n]) (abs_nonneg _)

lemma phi_prime_factor_product (hW:0 < W) :
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) = (W.totient:ℝ)/W:= by
 have hprod:(0:ℝ) < ∏ p ∈ W.primeFactors, (p:ℝ) :=
   prod_pos (fun p hp => cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have hcast:(W.totient:ℝ)*(∏ p ∈ W.primeFactors, (p:ℝ)) =
     W*∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ):= by
   rw [← cast_prod, ← cast_prod, ← cast_mul, ← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) =
       ∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ)/(p:ℝ):= by
     refine prod_congr rfl (fun p hp => ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le, cast_one]
     have hp0:(p:ℝ) ≠ 0:= cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _ = (W.totient:ℝ)/W:= by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff hprod.ne' (cast_ne_zero.mpr hW.ne')).mpr (by linarith only [hcast])

open Filter
open scoped Topology

lemma phiCorr_mass (hW:0 < W) :
   (∑' n:ℕ, phiCorr W n) = (W.totient:ℝ)/W:= by
 have ht:= (phiCorr_mult W).eulerProduct (phiCorr_norm_summ hW)
 have he:(fun N:ℕ => ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k))
     =ᶠ[atTop] (fun _ => (W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← phi_prime_factor_product hW]
   have hsub:W.primeFactors ⊆ N.primesBelow:= by
     intro p hp
     obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN, hpp⟩
   calc
     ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k) =
         ∏ p ∈ W.primeFactors, ∑' k:ℕ, phiCorr W (p^k):= by
       symm
       refine Finset.prod_subset hsub (fun p hp hpW => ?_)
       have hpp:= Nat.prime_of_mem_primesBelow hp
       rw [phiCorr_local_mass W hpp,
         if_neg (fun hd => hpW (mem_primeFactors.mpr ⟨hpp, hd, hW.ne'⟩))]
     _ = _:= prod_congr rfl (fun p hp => by
       obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
       rw [phiCorr_local_mass W hpp, if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

lemma harm_recip (N:ℕ) :
   ∑ n ∈ IocF 0 N, recip n = (harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
 rfl

lemma harm_div_log_error (hx:1 ≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-realLog x| ≤ 1+realLog n:= by
 have hn':(0:ℝ) < n:= cast_posN.mpr hn
 by_cases h:1 ≤ x/(n:ℝ)
 · have hlo:= log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have hhi:= harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x ≠ 0 by positivity) hn'.ne'] at hlo hhi
   rw [abs_le]
   constructor <;> linarith [log_natCast_nonneg n]
 · have hdiv:x/(n:ℝ) < 1:= lt_of_not_ge h
   have hfloor:⌊x/(n:ℝ)⌋₊ = 0:= Nat.floor_eq_zero.mpr hdiv
   have hle:x ≤ (n:ℝ):= by
     have:= (div_lt_iff₀ hn').mp hdiv
     linarith
   simp [hfloor, Rat.cast_zero, abs_neg]
   rw [abs_of_nonneg (log_nonnegR hx)]
   linarith [log_le_log (by positivity:0 < x) hle]

lemma sum_inv_phi_asymp (hW:0 < W) :
   ∃ C:ℝ, ∀ x:ℝ, 1 ≤ x →
     |(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) -
       (W.totient:ℝ)/W*realLog x| ≤ C:= by
 let g:= phiCorr W
 have hg:= phiCorr_norm_moment hW
 refine ⟨∑' n:ℕ, |g n| *(1+realLog n), fun x hx => ?_⟩
 let F:ℕ → ℝ:= fun n => g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊, F n = 0:= by
   intro n hn
   by_cases hn₀:n = 0
   · simp [F, g, hn₀]
   · have hgt:⌊x⌋₊ < n:= by
       have:= pos_of_ne_zeroN hn₀
       simp only [memIocF] at hn
       omega
     have hlt:= (Nat.floor_lt (by positivity:0 ≤ x)).mp hgt
     have hdiv:x/(n:ℝ) < 1:= by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN hn₀)), one_mul]
       exact hlt
     simp [F, Nat.floor_eq_zero.mpr hdiv]
 have he:(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) = ∑' n, F n:= by
   rw [tsum_eq_sum hz, ← phiCorr_convolution W, sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (fun n _ => ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [harm_recip, Nat.floor_div_natCast]
 have hsum:= (phiCorr_norm_summ hW).of_norm.mul_right (realLog x)
 rw [he, ← phiCorr_mass hW, ← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
 have hpoint:∀ n:ℕ,
     ‖F n-g n*realLog x‖ ≤ |g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   rw [← mul_sub, abs_mul]
   by_cases hn:n = 0
   · simp [g, hn]
   exact mulLeft_le (harm_div_log_error hx (pos_of_ne_zeroN hn)) (abs_nonneg _)
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
 rw [← norm_eq_absR]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)

lemma cast_div_lower_bound (hd:0 < d) (hdN:d ≤ N) :
   (N:ℝ)/(d:ℝ) ≤ 2*((N/d:ℕ):ℝ):= by
 have hd':(0:ℝ) < d:= cast_posN.mpr hd
 rw [div_le_iff₀ hd']
 have hq:1 ≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using hdN)
 have hdq:d ≤ N/d*d:= by simpa using Nat.mul_le_mul_right d hq
 have hmod:= mod_ltN N hd
 have hdecomp:= div_add_modN N d
 have hle:N ≤ 2*(N/d*d):= by
   rw [mul_comm d (N/d)] at hdecomp
   omega
 exact_mod_cast (show N ≤ 2*(N/d)*d by rwa [mul_assoc])

lemma sum_prime_log_over_prime_le (N:ℕ) (hN:0 < N) :
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, realLog p/(p:ℝ) ≤ 2*realLog N:= by
 classical
 have he:∑ d ∈ IocF 0 N, vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n ∈ IocF 0 N, realLog n:= by
   rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
   rfl
 have hN':(0:ℝ) < N:= cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ hN'
 rw [mul_sum]
 calc
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, (N:ℝ)*(realLog p/(p:ℝ)) ≤
       ∑ d ∈ IocF 0 N, 2*(vonMangoldt d*((N/d:ℕ):ℝ)):= by
     refine (sum_le_sum (fun p hp => ?_)).trans
       (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
         mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (cast_nonneg _))))
     obtain ⟨hpd, hprime⟩:= mem_filter.mp hp
     rw [← mul_div_assoc, mul_comm (N:ℝ), mul_div_assoc, ← vonMangoldt_apply_prime hprime]
     have h:= mulLeft_le
       (cast_div_lower_bound hprime.pos (memIocF.mp hpd).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n ∈ IocF 0 N, realLog n:= by rw [← mul_sum, he]
   _ ≤ (N:ℝ)*(2*realLog N):= by
     have h:= sum_le_sum (s:= IocF 0 N) (g:= fun _ => realLog N)
       (fun n hn => log_le_log (cast_posN.mpr (memIocF.mp hn).1)
         (cast_le.mpr (memIocF.mp hn).2))
     simp [sum_const, Nat.card_Ioc, nsmul_eq_mul] at h
     linarith

lemma powerset_wted_sum {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i ∈ S, 0 ≤ w i) :
   ∑ t ∈ S.powerset, (∏ i ∈ t, w i)*(∑ i ∈ t, L i) =
     (∏ i ∈ S, (1+w i))*∑ i ∈ S, w i*L i/(1+w i):= by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha, prod_insert ha, sum_insert ha]
   have hins:∀ t ∈ S.powerset,
       (∏ i ∈ insert a t, w i)*(∑ i ∈ insert a t, L i) =
         w a*((∏ i ∈ t, w i)*(∑ i ∈ t, L i))+w a*L a*(∏ i ∈ t, w i):= by
     intro t ht
     have hat:a ∉ t:= fun h => ha (mem_powerset.mp ht h)
     rw [prod_insert hat, sum_insert hat]
     ring
   rw [sum_congr rfl hins, sum_add_distrib, ← mul_sum, ← mul_sum,
     ih (fun i hi => hw i (mem_insert_of_memF hi)), ← prod_one_add]
   have hn:1+w a ≠ 0:= by linarith [hw a (mem_insert_selfF a S)]
   have hcancel:(1+w a)*(w a*L a/(1+w a)) = w a*L a:= by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i ∈ S, (1+w i)), mul_assoc, mul_add, hcancel]
   ring

lemma sqfreePhi_prod_primes {s:Finset ℕ} (hprime:∀ p ∈ s, p.Prime) (hW:∀ p ∈ s, ¬ p ∣ W) :
   sqfreePhi W (∏ p ∈ s, p) = ∏ p ∈ s, ((p:ℝ)-1)⁻¹:= by
 rw [(sqfreePhi_mult W).map_prod_of_prime s hprime]
 exact prod_congr rfl (fun p hp => by rw [sqfreePhi_prime W (hprime p hp), if_neg (hW p hp)])

lemma sum_small_products_le (hp:∀ p ∈ T, p.Prime) (hc:∀ p ∈ T, ¬ p ∣ W) {x:ℝ} :
   ∑ s ∈ T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x),
       ∏ p ∈ s, ((p:ℝ)-1)⁻¹ ≤
     ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d:= by
 classical
 let S:= T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x)
 let g:Finset ℕ → ℕ:= fun s => ∏ p ∈ s, p
 have hprime:∀ s ∈ S, ∀ p ∈ s, p.Prime :=
   fun s hs p hps => hp p (mem_powerset.mp (mem_filter.mp hs).1 hps)
 have hg:Set.InjOn g S:= by
   intro s hs t ht he
   simpa only [g, primeFactors_prod (hprime s hs), primeFactors_prod (hprime t ht)]
     using congrArg Nat.primeFactors he
 have hsub:S.image g ⊆ IocF 0 ⌊x⌋₊:= by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s, hs, rfl⟩
   refine memIocF.mpr ⟨prod_pos (fun p hp => (hprime s hs p hp).pos), le_floor ?_⟩
   rw [show g s = ∏ p ∈ s, p from rfl, cast_prod]
   exact (mem_filter.mp hs).2
 calc
   _ = ∑ s ∈ S, sqfreePhi W (g s):= by
     refine sum_congr rfl (fun s hs => ?_)
     exact (sqfreePhi_prod_primes (hprime s hs) (fun p hp =>
       hc p (mem_powerset.mp (mem_filter.mp hs).1 hp))).symm
   _ = ∑ a ∈ S.image g, sqfreePhi W a:= (sum_image hg).symm
   _ ≤ _:= sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
     change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)

lemma sifted_euler_product_le {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ R:ℝ, 2 ≤ R →
     ∏ p ∈ ((IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*realLog R+C:= by
 classical
 obtain ⟨C, hC⟩:= sum_inv_phi_asymp hW
 refine ⟨2*C, fun R hR => ?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W
 let w:ℕ → ℝ:= fun p => ((p:ℝ)-1)⁻¹
 let A:= ∏ p ∈ T, (1+w p)
 let weight:Finset ℕ → ℝ:= fun s => ∏ p ∈ s, w p
 let value:Finset ℕ → ℝ:= fun s => ∏ p ∈ s, (p:ℝ)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => (mem_filter.mp hp).2.1
 have hc:∀ p ∈ T, ¬ p ∣ W:= fun p hp => (mem_filter.mp hp).2.2
 have hw:∀ p ∈ T, 0 ≤ w p:= by
   intro p h
   have h':(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
   exact inv_nonneg.mpr (by linarith)
 have hA:0 ≤ A:= prod_nonneg (fun p h => by linarith [hw p h])
 have hAeq:∑ s ∈ T.powerset, weight s = A:= (prod_one_add T).symm
 have hm:∑ s ∈ T.powerset, weight s*realLog (value s) =
     A*∑ p ∈ T, realLog p/(p:ℝ):= by
   calc
     _ = ∑ s ∈ T.powerset, weight s*(∑ p ∈ s, realLog p):= by
       refine sum_congr rfl (fun s hs => ?_)
       rw [Real.log_prod (fun p h => cast_ne_zero.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _ = A*∑ p ∈ T, w p*realLog p/(1+w p) :=
       powerset_wted_sum T w (fun p => realLog p) hw
     _ = _:= by
       congr 1
       refine sum_congr rfl (fun p h => ?_)
       have h2:(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*realLog p/(1+((p:ℝ)-1)⁻¹) = _
       have he:1+((p:ℝ)-1)⁻¹ = p/((p:ℝ)-1):= by
         field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
 have hlog:0 < realLog R:= log_posR (by linarith)
 have hprimeSum:∑ p ∈ T, realLog p/(p:ℝ) ≤ 2*realLog R:= by
   have hN1:1 ≤ ⌊R⌋₊:= le_floor (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime :=
     fun p h => mem_filter.mpr ⟨mem_of_mem_filter p h, hp p h⟩
   exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
     div_nonneg (log_natCast_nonneg p) (cast_nonneg _))).trans
     ((sum_prime_log_over_prime_le ⌊R⌋₊ hN1).trans (mulLeft_le
       (log_le_log (cast_posN.mpr hN1) (floor_le (by linarith))) (by norm_num)))
 let bad:= T.powerset.filter (fun s => ¬ value s ≤ R^4)
 have hbad:∑ s ∈ bad, weight s ≤ A/2:= by
   have hh:(4*realLog R)*∑ s ∈ bad, weight s ≤ A*(2*realLog R):= by
     rw [mul_sum]
     calc
       _ ≤ ∑ s ∈ bad, weight s*realLog (value s):= by
         refine sum_le_sum (fun s hs => ?_)
         obtain ⟨hS, hlt⟩:= mem_filter.mp hs
         have hlt':= lt_of_not_ge hlt
         have hpow:0 < R^(4:ℕ):= by positivity
         have hle:= log_le_log hpow hlt'.le
         rw [log_powR] at hle
         rw [mul_comm (4*realLog R)]
         exact mulLeft_le hle
           (prod_nonneg (fun p hp => hw p (mem_powerset.mp hS hp)))
       _ ≤ ∑ s ∈ T.powerset, weight s*realLog (value s):= by
         refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s hs _ => ?_)
         have hsT:= mem_powerset.mp hs
         refine mul_nonneg (prod_nonneg (fun p hp => hw p (hsT hp))) (log_nonnegR ?_)
         exact Finset.one_le_prod (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
       _ ≤ _:= hm.trans_le (mulLeft_le hprimeSum hA)
   apply le_of_mul_le_mul_left (a:= 4*realLog R) _ (by positivity)
   calc _ ≤ _:= hh
        _ = _:= by ring
 have hsplit:(∑ s ∈ T.powerset.filter (fun s => value s ≤ R^4), weight s) +
     (∑ s ∈ bad, weight s) = A:= by
   rw [show bad = T.powerset.filter (fun s => ¬ value s ≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not, hAeq]
 have hpow:(1:ℝ) ≤ R^(4:ℕ):= one_le_pow₀ (by linarith)
 have hsmall:= sum_small_products_le (W:= W) (x:= R^4) hp hc
 have hmain:= (abs_le.mp (hC (R^(4:ℕ)) hpow)).2
 rw [log_powR] at hmain
 linarith only [hbad, hsplit, hsmall, hmain]

end MaynardH2
end

/-! ## Truncated sieve -/

/-! Truncated inclusion-exclusion with a uniform bound on the tail of the model. -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

def small (T : Finset ℕ) (l : ℕ) := T.powerset.filter fun S => S.card ≤ l
def modulus (S : Finset ℕ) := ∏ p ∈ S, p
def primes (z : ℕ) := (Ioc 0 z).filter Nat.Prime

lemma small_mem {S T : Finset ℕ} {l : ℕ} (h : S ∈ small T l) : S ⊆ T ∧ S.card ≤ l :=
  ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma mem_primes {p z : ℕ} : p ∈ primes z ↔ p.Prime ∧ p ≤ z := by
  simp only [primes,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

lemma product_le {S T : Finset ℕ} {l z : ℕ} (hT : T ⊆ primes z) (hz : 0 < z)
    (h : S ∈ small T l) : 1 ≤ modulus S ∧ modulus S ≤ z^l := by
  have hs := small_mem h
  have hp (p) (h : p ∈ S) := mem_primes.mp (hT (hs.1 h))
  refine ⟨one_le_prod (fun p h => (hp p h).1.one_le),?_⟩
  calc
    modulus S ≤ ∏ _ ∈ S, z := prod_le_prod' (fun p h => (hp p h).2)
    _ = z^S.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz hs.2

lemma prime_support {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    (modulus S).primeFactors = S := Nat.primeFactors_prod hp

lemma prod_inj {T : Finset ℕ} {l z : ℕ} (hT : T ⊆ primes z) :
    Set.InjOn modulus (small T l) := by
  intro S hS U hU he
  have h (A : Finset ℕ) (hA : A ∈ small T l) : (modulus A).primeFactors = A :=
    prime_support fun _ hp => (mem_primes.mp (hT ((small_mem hA).1 hp))).1
  exact (h S hS).symm.trans ((congrArg Nat.primeFactors he).trans (h U hU))

lemma small_card {T : Finset ℕ} (l : ℕ) {z : ℕ} (hT : T ⊆ primes z) (hz : 0 < z) :
    (small T l).card ≤ z^l := by
  rw [← card_image_of_injOn (prod_inj hT)]
  have h : (small T l).image modulus ⊆ Ioc 0 (z^l) := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    exact mem_Ioc.mpr (product_le hT hz hS)
  simpa using card_le_card h

private lemma parity (B : Finset ℕ) (l : ℕ) :
    (-1:ℝ)^l * ((if B = ∅ then (1:ℝ) else 0) -
      ∑ S ∈ small B l, (-1:ℝ)^S.card) ≤ 0 := by
  by_cases hb : B = ∅
  · simp [hb, small, sum_filter]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hb
  let C := B.erase p
  have hpc : p ∉ C := by simp [C]
  have hBC : B = insert p C := (insert_erase hp).symm
  rw [if_neg hb, zero_sub, mul_neg, neg_nonpos]
  unfold small
  rw [sum_filter, hBC, sum_powerset_insert hpc, ← sum_add_distrib, mul_sum]
  refine sum_nonneg fun S hS => ?_
  have hps : p ∉ S := fun h => hpc (mem_powerset.mp hS h)
  rw [card_insert_of_notMem hps]
  rcases lt_trichotomy S.card l with h|h|h
  · rw [if_pos h.le,if_pos (by omega),pow_succ]
    simp
  · rw [h, if_pos le_rfl, if_neg (by omega), add_zero]
    exact mul_self_nonneg _
  · rw [if_neg (by omega),if_neg (by omega)]
    simp

private lemma pointwise (B T : Finset ℕ) (h : B ⊆ T) (l : ℕ) :
    (∑ S ∈ small T l, if S ⊆ B then (-1:ℝ)^S.card else 0) =
      ∑ S ∈ small B l, (-1:ℝ)^S.card := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [small,mem_filter,mem_powerset]
  exact ⟨fun h' => ⟨h'.2,h'.1.2⟩,fun h' => ⟨⟨h'.1.trans h,h'.2⟩,h'.1⟩⟩

lemma trunc_data (l : ℕ) (T A : Finset ℕ) (w : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (hw : ∀ n ∈ A, 0 ≤ w n) (hb : ∀ n ∈ A, B n ⊆ T) :
    (-1:ℝ)^l * ((∑ n ∈ A with B n = ∅, w n) -
      ∑ S ∈ small T l, (-1:ℝ)^S.card * ∑ n ∈ A with S ⊆ B n, w n) ≤ 0 := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := small T l), ← sum_sub_distrib, mul_sum]
  refine sum_nonpos fun n hn => ?_
  have h := mul_nonpos_of_nonpos_of_nonneg (parity (B n) l) (hw n hn)
  rw [← pointwise _ T (hb n hn), mul_assoc, sub_mul, sum_mul] at h
  simpa only [ite_mul,one_mul,zero_mul] using h

lemma model_tail (T : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ p ∈ T, 0 ≤ u p) (l : ℕ) :
    |(∑ S ∈ small T l, (-1:ℝ)^S.card * ∏ p ∈ S, u p) -
      ∏ p ∈ T, (1-u p)| ≤ (∏ p ∈ T, (1+2*u p)) / 2^l := by
  let g := fun S : Finset ℕ => (-1:ℝ)^S.card * ∏ p ∈ S, u p
  have he : (∏ p ∈ T, (1-u p)) = ∑ S ∈ T.powerset, g S := by
    simp only [sub_eq_add_neg,prod_one_add]
    exact sum_congr rfl fun S _ => by simp [g,prod_neg]
  let L := T.powerset.filter fun S => ¬ S.card ≤ l
  have hs : (∑ S ∈ small T l, g S) + ∑ S ∈ L, g S = ∑ S ∈ T.powerset, g S :=
    sum_filter_add_sum_filter_not _ _ _
  change |(∑ S ∈ small T l, g S) - _| ≤ _
  rw [he,← hs,sub_add_cancel_left, abs_neg,le_div_iff₀ (by positivity),prod_one_add]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs g L) (by positivity))
    (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show L ⊆ T.powerset from filter_subset _ _) ?_))
  · rw [sum_mul]
    refine sum_le_sum fun S hS => ?_
    have hs' := mem_powerset.mp (mem_filter.mp hS).1
    have hp := prod_nonneg (s := S) (f := u) (fun p h => hu p (hs' h))
    have hl : l ≤ S.card := (lt_of_not_ge (mem_filter.mp hS).2).le
    dsimp [g]
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hp,
      prod_mul_distrib,prod_const,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hp
  · intro S hS _
    exact prod_nonneg fun p h => mul_nonneg (by norm_num) (hu p (mem_powerset.mp hS h))



/-- The error is a sum over small products, plus a tail with exponential decay. -/
theorem brun (l : ℕ) (T A : Finset ℕ) (w : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (M : ℝ) (u : ℕ → ℝ) (E : Finset ℕ → ℝ)
    (hw : ∀ n ∈ A, 0 ≤ w n) (hb : ∀ n ∈ A, B n ⊆ T)
    (hm : 0 ≤ M) (hu : ∀ p ∈ T, 0 ≤ u p)
    (he : ∀ S ∈ small T l,
      |(∑ n ∈ A with S ⊆ B n, w n) - M * ∏ p ∈ S, u p| ≤ E S) :
    (-1:ℝ)^l * ((∑ n ∈ A with B n = ∅, w n) - M * ∏ p ∈ T, (1-u p)) ≤
      (∑ S ∈ small T l, E S) + M * ((∏ p ∈ T, (1+2*u p)) / 2^l) := by
  let r := (-1:ℝ)^l
  let C := ∑ n ∈ A with B n = ∅, w n
  let P := ∏ p ∈ T, (1-u p)
  let U := ∑ S ∈ small T l, (-1:ℝ)^S.card * ∑ n ∈ A with S ⊆ B n, w n
  let V := ∑ S ∈ small T l, (-1:ℝ)^S.card * ∏ p ∈ S, u p
  have h1 : r * (C-U) ≤ 0 := trunc_data l T A w B hw hb
  have hr : |r| = 1 := by simp [r, abs_pow]
  have h2 : r * (U-M*V) ≤ ∑ S ∈ small T l, E S := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hr,one_mul]
    unfold U V
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
    rw [mul_left_comm M, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,one_pow,one_mul]
    exact he _ hS
  have h3 : r * M * (V-P) ≤ M * ((∏ p ∈ T, (1+2*u p)) / 2^l) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,hr,one_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (model_tail T u hu l) hm
  change r * (C - M*P) ≤ _
  linarith only [h1,h2,h3]

end RoughSieve
end

/-! ## Comparison of local factors -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

def fac (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹
def eu (T : Finset ℕ) := ∏ p ∈ T, fac p

lemma fac_eq {p : ℕ} (hp : p.Prime) : fac p = 1 + ((p : ℝ) - 1)⁻¹ := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold fac
  field_simp [sub_ne_zero.mpr h.ne',show (-1 : ℝ) + p ≠ 0 by linarith]
  ring

lemma fac_ge {p : ℕ} (hp : p.Prime) : 1 ≤ fac p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [fac_eq hp]
  exact le_add_of_nonneg_right (by positivity)

lemma eu_ge {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p) : 1 ≤ eu T :=
  one_le_prod fun p h => fac_ge (ht p h)

lemma eu_pos {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p) : 0 < eu T :=
  lt_of_lt_of_le zero_lt_one (eu_ge ht)

lemma eu_mono {U T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p) (h : U ⊆ T) :
    eu U ≤ eu T := by
  unfold eu
  exact prod_le_prod_of_subset_of_one_le h
    (fun p hp => zero_le_one.trans (fac_ge (ht p (h hp))))
    (fun p hp _ => fac_ge (ht p hp))

lemma pr (z : ℕ) : ∀ p ∈ primes z, Nat.Prime p := fun _ h => (mem_primes.mp h).1

lemma upper_eu : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℕ, 2 ≤ z → eu (primes z) ≤ C * log z := by
  obtain ⟨A,hA⟩ := MaynardH2.sifted_euler_product_le (W := 1) (by decide)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨8 + |A|/log 2, by linarith [div_nonneg (abs_nonneg A) h2.le],?_⟩
  intro z hz
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have h := hA z hz'
  rw [Nat.floor_natCast] at h
  have he : ((Ioc 0 z).filter fun p => p.Prime ∧ ¬p ∣ 1) = primes z := by
    ext p
    simp only [primes,mem_filter]
    exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,t.2.not_dvd_one⟩⟩
  rw [he] at h
  norm_num only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at h
  have h' : A ≤ |A|/log 2 * log z :=
    calc
      A ≤ |A| := le_abs_self _
      _ = |A|/log 2 * log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log (by norm_num) hz')
        (div_nonneg (abs_nonneg A) h2.le)
  unfold eu
  rw [prod_congr rfl (fun p hp => fac_eq (pr z p hp)),add_mul]
  exact h.trans (by gcongr)

lemma lower_eu (z : ℕ) : log z ≤ eu (primes z) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_inv_rev,mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p : ℝ)⁻¹‖ < _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have hS := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (z+1)).2
  let I := Icc 1 z
  let emb : I → (z+1).smoothNumbers := fun t =>
    ⟨t.val,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp t.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp t.property).2)⟩
  have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun t : (z+1).smoothNumbers => t.val) h)
  have he : (z+1).primesBelow = primes z := by
    ext p
    rw [Nat.mem_primesBelow, mem_primes, Nat.lt_succ_iff, and_comm]
  calc
    log z ≤ harmonic z := by
      simpa using log_le_harmonic_floor z (Nat.cast_nonneg _)
    _ = ∑ n ∈ I, (n : ℝ)⁻¹ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, I]
    _ = ∑ n ∈ I.attach.image emb, f n.val := by
      rw [sum_image hinj.injOn,← sum_attach I (fun n => (n:ℝ)⁻¹)]
      rfl
    _ ≤ ∑' n : (z+1).smoothNumbers, f n.val := by
      exact hS.summable.sum_le_tsum _ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = eu (primes z) := by
      rw [hS.tsum_eq,he]
      rfl

lemma error_weight {z : ℕ} {T : Finset ℕ} (ht : T ⊆ primes z)
    (u : ℕ → ℝ) (hu : ∀ p ∈ T, 0 ≤ u p ∧ u p ≤ 3/(p:ℝ)) :
    (∏ p ∈ T, (1 + 2*u p)) ≤ eu (primes z) ^ 6 := by
  have hp (p) (h : p ∈ T) := pr z p (ht h)
  calc
    _ ≤ ∏ p ∈ T, fac p ^ 6 := by
      refine prod_le_prod (fun p h => by linarith [(hu p h).1]) ?_
      intro p h
      have h1 : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
      have h2 : (p:ℝ)⁻¹ ≤ ((p:ℝ)-1)⁻¹ := by gcongr; linarith
      have h3 := one_add_mul_le_pow (show (-2:ℝ) ≤ ((p:ℝ)-1)⁻¹ from
        le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) 6
      have h4 := (hu p h).2
      rw [div_eq_mul_inv] at h4
      rw [fac_eq (hp _ h)]
      norm_num at h3
      linarith
    _ = eu T ^ 6 := prod_pow ..
    _ ≤ _ := pow_le_pow_left₀ (eu_pos hp).le (eu_mono (pr z) ht) _

end RoughSieve
end

/-! ## Choice of scales -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

def Z (k : ℕ) : ℕ := 2 ^ (k^20)
def Y (k : ℕ) : ℕ := Z k ^ (32*k)
def X (k : ℕ) : ℕ := Y k ^ (32*k)

lemma posZ (k : ℕ) : 0 < Z k := by unfold Z; positivity
lemma posY (k : ℕ) : 0 < Y k := by unfold Y Z; positivity
lemma posX (k : ℕ) : 0 < X k := by unfold X Y Z; positivity
lemma kpZ (k : ℕ) : 2^k ≤ Z k :=
  Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) k)
lemma ZY {k : ℕ} (hk : 0 < k) : Z k ≤ Y k := Nat.le_self_pow (by omega) _
lemma YX {k : ℕ} (hk : 0 < k) : Y k ≤ X k := Nat.le_self_pow (by omega) _
lemma kZ (k : ℕ) : k < Z k := Nat.lt_two_pow_self.trans_le (kpZ k)

lemma logZ (k : ℕ) : log (Z k) = (k:ℝ)^20 * log 2 := by
  unfold Z
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

lemma logY (k : ℕ) : log (Y k) = 32 * (k:ℝ)^21 * log 2 := by
  unfold Y
  rw [Nat.cast_pow,Real.log_pow,logZ]
  push_cast
  ring

lemma logX (k : ℕ) : log (X k) = 1024 * (k:ℝ)^22 * log 2 := by
  unfold X
  rw [Nat.cast_pow,Real.log_pow,logY]
  push_cast
  ring

lemma exp_wins (A : ℝ) (d : ℕ) : ∀ᶠ k : ℕ in atTop, A * (k:ℝ)^d ≤ (2:ℝ)^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with k hk
  rw [← mul_div_assoc] at hk
  simpa using ((div_lt_iff₀ (by positivity)).mp hk).le

lemma const_wins (A : ℝ) : ∀ᶠ k : ℕ in atTop, A ≤ (k:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)

lemma eu_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ k : ℕ, 2 ≤ k → eu (primes (Y k)) ≤ C * (k : ℝ)^21 := by
  obtain ⟨C,hC,h⟩ := upper_eu
  refine ⟨C * 32, by linarith,fun k hk => ?_⟩
  have hy : 2 ≤ Y k := hk.trans ((kZ k).le.trans (ZY (by omega)))
  apply (h (Y k) hy).trans
  rw [logY]
  have ht : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc
    _ ≤ C * (32 * (k:ℝ)^21 * 1) := by gcongr
    _ = _ := by ring

lemma uniform_tail :
    ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, k ≤ l →
      ∀ T : Finset ℕ, T ⊆ primes (Y k) →
      ∀ u : ℕ → ℝ, (∀ p ∈ T, 0 ≤ u p ∧ u p ≤ 3/(p:ℝ)) →
      ((∏ p ∈ T, (1+2*u p)) / 2^l) ≤ 1/(k:ℝ)^60 := by
  obtain ⟨C,hC,hb⟩ := eu_bound
  filter_upwards [eventually_ge_atTop 2,exp_wins (C^6) 186] with k hk hs
  intro l hl T hT u hu
  have hk0 : 0 < k := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ eu (primes (Y k)) ^ 6 * (k:ℝ)^60 :=
      mul_le_mul_of_nonneg_right (error_weight hT u hu) (by positivity)
    _ ≤ (C*(k:ℝ)^21)^6 * (k:ℝ)^60 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (eu_pos (pr _)).le
        (hb k hk) _) (by positivity)
    _ = C^6 * (k:ℝ)^186 := by ring
    _ ≤ (2:ℝ)^k := hs
    _ ≤ (2:ℝ)^l := pow_le_pow_right₀ (by norm_num) hl

lemma rough_iff (n y : ℕ) : n.Coprime y.factorial ↔ ∀ p ∈ primes y, ¬ p ∣ n := by
  constructor
  · intro h p hp hd
    obtain ⟨hp,hle⟩ := mem_primes.mp hp
    exact hp.ne_one ((h.of_dvd_left hd).eq_one_of_dvd (hp.dvd_factorial.mpr hle))
  · intro h
    refine Nat.coprime_of_dvd fun p hp hd hpy => ?_
    exact h p (mem_primes.mpr ⟨hp,hp.dvd_factorial.mp hpy⟩) hd

end RoughSieve
end

/-! ## Local densities for shifted primes -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

/-- Local densities after restricting 10n+1 to primes. -/
def rho (p : ℕ) : ℝ := if p ∣ 10 then (p:ℝ)⁻¹ else ((p:ℝ)-1)⁻¹

lemma rho_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ rho p ∧ rho p ≤ 3 / (p:ℝ) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  unfold rho
  split
  · constructor
    · positivity
    · rw [← one_div]
      gcongr; norm_num
  · constructor
    · positivity
    · rw [← one_div,div_le_div_iff₀ h1 (by positivity)]
      linarith

lemma local_mass (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ((Nat.totient (10 * modulus S) : ℝ))⁻¹ = (1/4:ℝ) * ∏ p ∈ S, rho p := by
  induction S using Finset.induction_on with
  | empty =>
    simp [modulus,show Nat.totient 10 = 4 by decide,one_div]
  | @insert p S hx ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hnd : ¬ p ∣ modulus S := by
      intro h
      have hz : modulus S ≠ 0 := (prod_pos fun q hq => (hs' q hq).pos).ne'
      exact hx (by rw [← prime_support hs']; exact Nat.mem_primeFactors.mpr ⟨hp,h,hz⟩)
    rw [show 10 * modulus (insert p S) = p * (10 * modulus S) by
      unfold modulus; rw [prod_insert hx]; ring, prod_insert hx, mul_left_comm (1/4:ℝ), ← ih hs']
    by_cases h10 : p ∣ 10
    · rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left h10 _)]
      simp [rho,h10,mul_inv_rev,mul_comm]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp (fun h => (hp.dvd_mul.mp h).elim h10 hnd),
        Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,mul_inv_rev,rho,if_neg h10,mul_comm]

def corr (p : ℕ) : ℝ := if p < 3 then 1 else 1 - (1 / ((p:ℝ)-1))^2

lemma correction (p : ℕ) : 0 ≤ corr p ∧ corr p ≤ 1 := by
  unfold corr
  split
  · norm_num
  · have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have ht : 0 ≤ 1/((p:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
    have hu : 1/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    constructor <;> nlinarith [sq_nonneg (1/((p:ℝ)-1))]

lemma corr_product (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ Ioc 0 y, corr p) = (y:ℝ)/(2*((y:ℝ)-1)) := by
  induction y,hy using Nat.le_induction with
  | base =>
    rw [show Ioc 0 2 = ({1,2} : Finset ℕ) by decide]
    norm_num [corr]
  | succ n h ih =>
    rw [prod_Ioc_succ_top (by omega), ih, corr, if_neg (by omega)]
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast h
    push_cast
    rw [add_sub_cancel_right]
    have hn0 : 0 < (n:ℝ) := by linarith
    field_simp [show (n:ℝ)-1 ≠ 0 by linarith]
    ring

lemma rho_prod_lower (y : ℕ) (hy : 2 ≤ y) :
    1 / (2 * eu (primes y)) ≤ ∏ p ∈ primes y, (1 - rho p) := by
  have heu := eu_pos (pr y)
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  rw [div_le_iff₀ (by positivity), mul_comm 2, ← mul_assoc, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  unfold eu
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ Ioc 0 y, corr p := by
      rw [corr_product y hy, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    _ ≤ ∏ p ∈ primes y, corr p := by
      rw [← prod_sdiff (show primes y ⊆ Ioc 0 y from filter_subset _ _)]
      exact mul_le_of_le_one_left (prod_nonneg fun p _ => (correction p).1)
        (prod_le_one (fun p _ => (correction p).1) (fun p _ => (correction p).2))
    _ ≤ _ := by
      refine prod_le_prod (fun p _ => (correction p).1) ?_
      intro p hp
      have hp' := pr y p hp
      have h1 : (1:ℝ) < p := by exact_mod_cast hp'.one_lt
      by_cases h : p ∣ 10
      · apply (correction p).2.trans
        rw [rho, if_pos h, fac, mul_inv_cancel₀]
        exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h1).ne'
      · have h3 : 3 ≤ p := by
          have hn : p ≠ 2 := by intro he; apply h; rw [he]; decide
          have := hp'.two_le
          omega
        rw [corr,if_neg (by omega),rho,if_neg h,fac_eq hp']
        exact le_of_eq (by rw [one_div]; ring)

end RoughSieve
end

/-! ## Prime progressions and uniformity of the cutoff -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

lemma modulus_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    modulus S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  refine ⟨fun h p hp => (dvd_prod_of_mem (fun x : ℕ => x) hp).trans h,?_⟩
  intro ht
  by_cases hn : n = 0
  · rw [hn]; exact dvd_zero _
  have hsub : S ⊆ n.primeFactors :=
    fun p h => Nat.mem_primeFactors.mpr ⟨hs p h,ht p h,hn⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans (Nat.prod_primeFactors_dvd _)

def last (x : ℕ) := 10*x+1
def hits (y n : ℕ) := (primes y).filter fun p => p ∣ n
def base (x : ℕ) := (Ioc 0 x).filter fun n => (last n).Prime
def wt (n : ℕ) := log (last n)
def delta (x q : ℕ) :=
  |(∑ p ∈ (range (last x+1)).filter (fun p => p.Prime ∧ p % q = 1 % q), log p) -
    (last x:ℝ) / q.totient|

lemma aps (x y : ℕ) (S : Finset ℕ) (hs : S ⊆ primes y) :
    |(∑ n ∈ base x with S ⊆ hits y n, wt n) -
       ((last x:ℝ)/4) * ∏ p ∈ S, rho p| = delta x (10*modulus S) := by
  let q := 10 * modulus S
  have hp (p) (h : p ∈ S) := pr y p (hs h)
  have hm (n : ℕ) : S ⊆ hits y n ↔ modulus S ∣ n := by
    rw [modulus_dvd hp]
    exact ⟨fun h p hp => (mem_filter.mp (h hp)).2,fun h p hp => mem_filter.mpr ⟨hs hp,h p hp⟩⟩
  have he : (∑ n ∈ base x with S ⊆ hits y n, wt n) =
      ∑ p ∈ (range (last x+1)).filter (fun p => p.Prime ∧ p % q = 1 % q), log p := by
    refine sum_bij (fun n _ => last n) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      obtain ⟨ha,hb⟩ := mem_filter.mp hn
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      have hnx := (mem_Ioc.mp ha).2
      refine mem_filter.mpr ⟨mem_range.mpr (by unfold last; omega),hp,?_⟩
      change last n ≡ 1 [MOD q]
      symm
      rw [Nat.modEq_iff_dvd' (by unfold last; omega), last, Nat.add_sub_cancel]
      exact Nat.mul_dvd_mul_left _ ((hm n).mp hb)
    · intro a ha b hb he
      unfold last at he
      omega
    · intro p h
      obtain ⟨h, hpp, he⟩ := mem_filter.mp h
      have hle := mem_range.mp h
      have hp' := hpp.one_lt
      have hd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp'.le).mp (Nat.ModEq.symm he)
      obtain ⟨d,hd⟩ := hd
      change p-1=10*modulus S*d at hd
      rw [mul_assoc] at hd
      have hlast : last (modulus S*d) = p := by unfold last; omega
      refine ⟨modulus S*d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ?_,
        hlast.symm ▸ hpp⟩,(hm _).mpr (dvd_mul_right ..)⟩,hlast⟩
      unfold last at hle
      omega
  rw [he]
  unfold delta
  rw [div_eq_mul_inv (last x:ℝ) (Nat.totient _ : ℝ),local_mass S hp]
  dsimp [q]
  congr 2
  ring

lemma log_range {k : ℕ} (hk : 10 ≤ k) :
    (k:ℝ)^22 ≤ log (last (X k)) ∧
    log (last (X k)) ≤ 2048 * (k:ℝ)^22 := by
  have hx := posX k
  have hx' : 0 < (X k:ℝ) := by positivity
  have hx11 : 11 ≤ X k := (show 11 ≤ Z k from lt_of_le_of_lt hk (kZ k)).trans
    ((ZY (by omega)).trans (YX (by omega)))
  constructor
  · have h : (X k : ℝ) ≤ last (X k) := by exact_mod_cast (show X k ≤ last (X k) by unfold last; omega)
    refine le_trans ?_ (log_le_log hx' h)
    rw [logX]
    have h2 : 1 ≤ (1024:ℝ)*log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k:ℝ)^22 by positivity)]
  · have h : (last (X k) : ℝ) ≤ (X k:ℝ)^2 := by
      exact_mod_cast (show last (X k) ≤ X k ^ 2 by unfold last; nlinarith)
    apply (log_le_log (by unfold last; positivity) h).trans
    rw [Real.log_pow,logX]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ (k:ℝ)^22 by positivity)]

lemma limit_range (B : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      10 * Y k ^ (2*k+1) ≤ ⌊√(last (X k):ℝ)/(log (last (X k)))^B⌋₊ := by
  obtain ⟨d,hd⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop 10,exp_wins (2048^d) (22*d)] with k hk h
  have hk' : 0 < k := by omega
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨hlo,hhi⟩ := log_range hk
  have hlog : (1:ℝ) ≤ log (last (X k)) := (one_le_pow₀ hk1).trans hlo
  have hlg : 0 < log (last (X k)) := by linarith
  have hB : (log (last (X k)))^B ≤ (2:ℝ)^k := by
    refine (Real.rpow_le_rpow_of_exponent_le hlog hd.le).trans ?_
    rw [Real.rpow_natCast]
    refine (pow_le_pow_left₀ hlg.le hhi _).trans ?_
    rwa [mul_pow,← pow_mul]
  rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hB (by positivity))
  apply Real.le_sqrt_of_sq_le
  norm_cast
  have h10 : 10 ≤ Y k := (hk.trans (kZ k).le).trans (ZY hk')
  have h2 : 2^k ≤ Y k := (kpZ k).trans (ZY hk')
  calc
    _ ≤ (Y k * Y k ^ (2*k+1) * Y k)^2 := by gcongr
    _ = Y k ^ ((1+(2*k+1)+1)*2) := by
      rw [pow_mul, pow_succ (Y k) (1+(2*k+1)), pow_add (Y k) 1, pow_one]
    _ ≤ Y k ^ (32*k) := Nat.pow_le_pow_right (posY k) (by omega)
    _ ≤ last (X k) := by change X k ≤ last (X k); unfold last; omega


lemma bv_error :
    ∀ᶠ k : ℕ in atTop,
      (∑ S ∈ small (primes (Y k)) (2*k+1), delta (X k) (10*modulus S)) ≤
        (last (X k):ℝ) / (k:ℝ)^60 := by
  obtain ⟨B,C,h⟩ := PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov 3 (by norm_num)
  filter_upwards [limit_range B, const_wins C, eventually_ge_atTop 10] with k hkB hc hk
  let n := last (X k)
  let Q := ⌊√(n:ℝ) / (log (n:ℝ))^B⌋₊
  let I := small (primes (Y k)) (2*k+1)
  let f := fun S : Finset ℕ => 10 * modulus S
  have hn : 2 ≤ n := by unfold n last; have := posX k; omega
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hBV := h n hx (fun _ => 1) (by simp)
  rw [Nat.floor_natCast,Real.rpow_ofNat] at hBV
  have hI : Set.InjOn f I := by
    intro S hS R hR he
    exact prod_inj (T := primes (Y k)) (l := 2*k+1) (z := Y k) (fun _ h => h)
      hS hR (Nat.mul_left_cancel (by decide : 0 < 10) he)
  have hsub : I.image f ⊆ Icc 1 Q := by
    intro q hq
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,hh⟩ := product_le (z := Y k) (T := primes (Y k))
      (fun _ h => h) (posY _) hS
    exact mem_Icc.mpr ⟨by unfold f; omega, (Nat.mul_le_mul_left _ hh).trans hkB⟩
  have hlog := (log_range hk).1
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlg : 0 < log n := lt_of_lt_of_le (by positivity : (0:ℝ) < (k:ℝ)^22) hlog
  calc
    _ = ∑ q ∈ I.image f, delta (X k) q := (sum_image hI).symm
    _ ≤ ∑ q ∈ Icc 1 Q, delta (X k) q :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ C*(n:ℝ) / (log (n:ℝ))^3 := hBV
    _ ≤ (n:ℝ) / (k:ℝ)^60 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm C,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        C*(k:ℝ)^60 ≤ (k:ℝ)*(k:ℝ)^60 := by gcongr
        _ = (k:ℝ)^61 := by ring
        _ ≤ (k:ℝ)^66 := by
          apply pow_le_pow_right₀ _ (by decide)
          exact_mod_cast (show 1 ≤ k by omega)
        _ = ((k:ℝ)^22)^3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hlog _

end RoughSieve
end

/-! ## Lower bound for rough shifted primes -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

def candidates (k : ℕ) : Finset ℕ :=
  (Ioc (Y k) (X k)).filter fun n => n.Coprime (Y k).factorial ∧ (10*n+1).Prime

lemma weight_upper {k : ℕ} (hk : 10 ≤ k) :
    (∑ n ∈ base (X k) with hits (Y k) n = ∅, wt n) ≤
      (1 + ((candidates k).card:ℝ)) * (2048*(k:ℝ)^22) := by
  let I := (base (X k)).filter fun n => hits (Y k) n = ∅
  have hi : I ⊆ insert 1 (candidates k) := by
    intro n hn
    obtain ⟨ha,he⟩ := mem_filter.mp hn
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨hn0,hnx⟩ := mem_Ioc.mp ha
    have hc : n.Coprime (Y k).factorial := by
      refine (rough_iff n _).mpr ?_
      intro p h hd
      exact notMem_empty p (he ▸ (show p ∈ hits (Y k) n from mem_filter.mpr ⟨h,hd⟩))
    by_cases h : n ≤ Y k
    · exact mem_insert.mpr (Or.inl (hc.eq_one_of_dvd (Nat.dvd_factorial hn0 h)))
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge h,hnx⟩,hc,hp⟩)
  have hcard : (I.card : ℝ) ≤ 1 + (candidates k).card := by
    norm_cast
    rw [add_comm]
    exact (card_le_card hi).trans (card_insert_le ..)
  calc
    _ ≤ ∑ _ ∈ I, (2048:ℝ)*(k:ℝ)^22 := by
      refine sum_le_sum fun n hn => le_trans ?_ (log_range hk).2
      have hnx := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
      apply log_le_log (by unfold last; positivity)
      exact_mod_cast (show last n ≤ last (X k) by unfold last; omega)
    _ = I.card * (2048*(k:ℝ)^22) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by gcongr


lemma small_error {k : ℕ} (hk : 10 ≤ k) :
    (last (X k) : ℝ) / (k:ℝ)^60 +
      ((last (X k) : ℝ)/4) * (1/(k:ℝ)^60) ≤
        2 * (last (X k) : ℝ) / (k:ℝ)^22 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h60 : (k:ℝ)^22 ≤ (k:ℝ)^60 := pow_le_pow_right₀ hk1 (by decide)
  rw [← mul_div_assoc,mul_one,← add_div]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h60)
  exact div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) (last (X k))]) (by positivity)

lemma shifted_lower : ∀ᶠ k : ℕ in atTop, X k ≤ k^44 * (candidates k).card := by
  obtain ⟨C,hC,hE⟩ := eu_bound
  filter_upwards [eventually_ge_atTop 10, bv_error, uniform_tail,
    exp_wins 1 44, const_wins (4099*8*C)] with k hk hb ht hk44 hkC
  have hk' : 0 < k := by omega
  have hC' : 0 < C := by linarith
  let y := Y k
  let x := X k
  let N := (last x : ℝ)
  have hy : 2 ≤ y := (show 2 ≤ k by omega).trans ((kZ k).le.trans (ZY hk'))
  have hn : 0 < N := by unfold N last; positivity
  have hk0 : 0 < (k:ℝ) := by positivity
  have hs := brun (2*k+1) (primes y) (base x) wt (hits y)
    (N/4) rho (fun S => delta x (10*modulus S))
    (fun n _ => log_natCast_nonneg _) (fun n _ => filter_subset _ _)
    (by positivity) (fun p h => (rho_bounds (pr y _ h)).1)
    (fun S h => (aps x y S (small_mem h).1).le)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul,neg_sub] at hs
  let W := ∑ n ∈ base x with hits y n = ∅, wt n
  have hu := ht (2*k+1) (by omega) (primes y) (fun _ h => h) rho
    (fun p h => rho_bounds (pr y p h))
  have h1 : N/4 * (1 / (2 * (C*(k:ℝ)^21))) ≤ W + 2*N/(k:ℝ)^22 := by
    apply le_trans (b := N/4 * ∏ p ∈ primes y, (1 - rho p))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (rho_prod_lower y hy)
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (eu_pos (pr y)))
        (mul_le_mul_of_nonneg_left (hE k (by omega)) (by norm_num))
    rw [add_comm W,← sub_le_iff_le_add]
    exact hs.trans ((add_le_add hb (mul_le_mul_of_nonneg_left hu (by positivity))).trans
      (small_error hk))
  have h2 : 4099 * N / (k:ℝ)^22 ≤ N/4 * (1 / (2 * (C*(k:ℝ)^21))) := by
    field_simp
    nlinarith
  have h3 : 4097 * N / (k:ℝ)^22 ≤ W := by
    have h := h2.trans h1
    rw [mul_div_assoc, mul_div_assoc 2] at h
    rw [mul_div_assoc]
    linarith only [h]
  by_contra! hlo
  have hsmall : (k:ℝ)^44 ≤ N := by
    rw [one_mul] at hk44
    refine hk44.trans ?_
    unfold N x
    exact_mod_cast ((kpZ k).trans ((ZY hk').trans ((YX hk').trans
      (show X k ≤ last (X k) by unfold last; omega))))
  have hsm : (k:ℝ)^44 * (candidates k).card ≤ N := by
    unfold N x
    exact_mod_cast hlo.le.trans (show X k ≤ last (X k) by unfold last; omega)
  have hc : W * (k:ℝ)^22 ≤ 4096 * N := by
    apply le_trans (mul_le_mul_of_nonneg_right (weight_upper hk) (by positivity))
    calc
      _ = 2048 * ((k:ℝ)^44 + (k:ℝ)^44 * (candidates k).card) := by ring
      _ ≤ _ := by linarith
  exact (not_le.mpr (show 4096*N < 4097*N by linarith))
    (((div_le_iff₀ (by positivity)).mp h3).trans hc)

end RoughSieve
end

/-! ## Three distinct forbidden residues and the counting error -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

def disc (u a b : ℕ) := 6 * u * a * b * (a - u*b + (u*b - a))
def pol (u a b t : ℕ) := t * (u*t+1) * (a*t+b)
def roots (u a b m : ℕ) := (range m).filter fun t => m ∣ pol u a b t

lemma pol_mod (u a b : ℕ) {m s t : ℕ} (h : s ≡ t [MOD m]) :
    m ∣ pol u a b s ↔ m ∣ pol u a b t :=
  ((h.mul ((h.mul_left u).add_right 1)).mul ((h.mul_left a).add_right b)).dvd_iff dvd_rfl

lemma roots_coprime (u a b : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) :
    (roots u a b (m*n)).card = (roots u a b m).card * (roots u a b n).card := by
  rw [← card_product]
  refine card_bij (fun t _ => (t%m,t%n)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_,hd⟩ := mem_filter.mp ht
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
        (pol_mod u a b (Nat.mod_modEq t m)).mpr ((dvd_mul_right m n).trans hd)⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),
        (pol_mod u a b (Nat.mod_modEq t n)).mpr ((dvd_mul_left n m).trans hd)⟩⟩
  · intro t ht s hs eq
    have h : t ≡ s [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj eq)
    exact h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ht).1) (mem_range.mp (mem_filter.mp hs).1)
  · rintro ⟨r,s⟩ h
    obtain ⟨hr,hs⟩ := mem_product.mp h
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    let t := Nat.chineseRemainder hc r s
    obtain ⟨h1,h2⟩ := t.property
    refine ⟨t.val,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc r s
      hm.ne' hn.ne'),hc.mul_dvd_of_dvd_of_dvd
        ((pol_mod u a b h1).mpr hd) ((pol_mod u a b h2).mpr he)⟩,?_⟩
    exact Prod.ext (Eq.trans h1 (Nat.mod_eq_of_lt (mem_range.mp hr)))
      (Eq.trans h2 (Nat.mod_eq_of_lt (mem_range.mp hs)))

lemma roots_prime {u a b p : ℕ} (hp : p.Prime) (hg : ¬ p ∣ disc u a b) :
    (roots u a b p).card = 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu : (u : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have ha : (a : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hb : (b : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hd : (a : ZMod p) ≠ u*b := by
    intro e
    have h : a ≡ u*b [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact e)
    apply hg
    apply dvd_mul_of_dvd_right
    rcases le_total a (u*b) with hl|hl
    · rw [Nat.sub_eq_zero_of_le hl,zero_add]
      exact (Nat.modEq_iff_dvd' hl).mp h
    · rw [Nat.sub_eq_zero_of_le hl,add_zero]
      exact (Nat.modEq_iff_dvd' hl).mp h.symm
  let r : ZMod p := -1 / u
  let s : ZMod p := -(b:ZMod p) / a
  have hr : r ≠ 0 := div_ne_zero (by simp) hu
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hrs : r ≠ s := by
    intro e
    apply hd
    dsimp [r,s] at e
    field_simp at e
    linear_combination -e
  have hvr : r.val ≠ 0 := by simpa using hr
  have hvs : s.val ≠ 0 := by simpa using hs
  have hvrs : r.val ≠ s.val := fun e => hrs (ZMod.val_injective _ e)
  have ht (x y z : ZMod p) (hx : x ≠ 0) : x*z+y = 0 ↔ z = -y/x := by
    rw [eq_div_iff hx,mul_comm,eq_neg_iff_add_eq_zero]
  have he : roots u a b p = {0,r.val,s.val} := by
    ext t
    by_cases hl : t < p
    · have hc (v : ZMod p) : (t : ZMod p) = v ↔ t = v.val := by
        rw [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast, Nat.mod_eq_of_lt hl]
      simp only [roots,mem_filter,mem_range,hl,true_and,pol,← ZMod.natCast_eq_zero_iff,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_eq_zero,ht _ _ _ hu,ht _ _ _ ha,
        hc,ZMod.val_zero,mem_insert,mem_singleton,r,s,or_assoc]
    · simp only [roots,mem_filter,mem_range,hl,false_and,mem_insert,mem_singleton]
      constructor
      · exact False.elim
      · rintro (rfl|rfl|rfl)
        · exact hl hp.pos
        · exact hl r.val_lt
        · exact hl s.val_lt
  rw [he]
  simp [Ne.symm hvr,Ne.symm hvs,hvrs]

lemma roots_product (u a b : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hg : ∀ p ∈ S, ¬p ∣ disc u a b) :
    (roots u a b (modulus S)).card = 3^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,roots]
  | @insert p S hx ih =>
    have h := hp p (mem_insert_self ..)
    have hp' (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have hg' (q : ℕ) (hq : q ∈ S) := hg q (mem_insert_of_mem hq)
    have hm : 0 < modulus S := prod_pos fun q hq => (hp' q hq).pos
    have hc : p.Coprime (modulus S) := by
      rw [h.coprime_iff_not_dvd]
      intro hd
      exact hx (by rw [← prime_support hp']; exact Nat.mem_primeFactors.mpr ⟨h,hd,hm.ne'⟩)
    rw [show modulus (insert p S) = p*modulus S from prod_insert hx,
      roots_coprime u a b h.pos hm hc, roots_prime h (hg p (mem_insert_self ..)),
      ih hp' hg', card_insert_of_notMem hx, pow_succ']



lemma fiber_error (D m r : ℕ) (hm : 0 < m) :
    |(((range D).filter fun t => t ≡ r [MOD m]).card : ℝ) - (D:ℝ)/m| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card D hm]
  have h1 : ((D / m : ℕ) : ℝ) ≤ (D:ℝ)/m := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self D m
  have h2 : (D:ℝ)/m ≤ ((D / m : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have h : D ≤ (D/m+1)*m := by
      rw [add_mul,one_mul,mul_comm (D/m)]
      have := Nat.mod_add_div D m
      have := Nat.mod_lt D hm
      omega
    exact_mod_cast h
  rw [abs_le]
  split <;> push_cast <;> constructor <;> linarith

lemma pol_error (D m u a b : ℕ) (hm : 0 < m) :
    |(((range D).filter fun t => m ∣ pol u a b t).card : ℝ) -
      (D : ℝ) * ((roots u a b m).card / (m : ℝ))| ≤ (roots u a b m).card := by
  let R := roots u a b m
  let F := fun r : ℕ => ((range D).filter fun t => t ≡ r [MOD m]).card
  have hr (t : ℕ) : t%m ∈ R ↔ m ∣ pol u a b t := by
    simp only [R,roots,mem_filter,mem_range,Nat.mod_lt _ hm,true_and,
      pol_mod u a b (Nat.mod_modEq t m)]
  have hc : (((range D).filter fun t => m ∣ pol u a b t).card : ℝ) =
      ∑ r ∈ R, (F r:ℝ) := by
    unfold F
    simp only [← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [← hr t]
    have h : (∑ r ∈ R, if t ≡ r [MOD m] then (1:ℝ) else 0) =
        ∑ r ∈ R, if t%m = r then (1:ℝ) else 0 := by
      refine sum_congr rfl fun r h => ?_
      simp only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp h).1)]
    rw [h,sum_ite_eq]
  have hm' : (D:ℝ) * ((R.card:ℝ) / (m:ℝ)) = ∑ _ ∈ R, (D:ℝ)/m := by
    simp only [sum_const,nsmul_eq_mul]
    ring
  change |_ - (D:ℝ) * ((R.card:ℝ) / (m:ℝ))| ≤ (R.card:ℝ)
  rw [hc,hm',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := R) (fun r _ => fiber_error D m r hm)

def blocked (u a b : ℕ) (T : Finset ℕ) (t : ℕ) := T.filter fun p => p ∣ pol u a b t

lemma progression_error (D u a b : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, Nat.Prime p)
    (hg : ∀ p ∈ T, ¬p ∣ disc u a b) (S : Finset ℕ) (hs : S ⊆ T) :
    |(∑ t ∈ range D with S ⊆ blocked u a b T t, (1 : ℝ)) -
      (D : ℝ) * ∏ p ∈ S, (3/(p:ℝ))| ≤ 3^S.card := by
  have hS (p : ℕ) (h : p ∈ S) := hp p (hs h)
  have he (t : ℕ) : S ⊆ blocked u a b T t ↔ modulus S ∣ pol u a b t := by
    rw [modulus_dvd hS]
    exact ⟨fun h p h' => (mem_filter.mp (h h')).2,fun h p h' => mem_filter.mpr ⟨hs h',h p h'⟩⟩
  have h := pol_error D (modulus S) u a b (prod_pos fun p h => (hS p h).pos)
  rw [roots_product u a b S hS (fun p h => hg p (hs h))] at h
  simp only [he, sum_const, nsmul_eq_mul,mul_one,prod_div_distrib,prod_const]
  simpa only [modulus,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat] using h


end RoughSieve
end

/-! ## Control of primes dividing the discriminant -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

lemma disc_size {k : ℕ} (hk : 100 ≤ k) (u a b : ℕ)
    (hu : u ≤ 100 * X k ^ 4) (ha : a ≤ 100 * X k ^ 4) (hb : b ≤ 100 * X k ^ 4) :
    disc u a b ≤ 2 ^ (k^26) := by
  have hX : 100 ≤ X k := (hk.trans (kZ k).le).trans
    ((ZY (by omega)).trans (YX (by omega)))
  have hx : 0 < X k := posX _
  have hv : 100 * X k ^ 4 ≤ X k ^ 5 := by
    rw [show X k ^ 5 = X k * X k^4 by ring]
    gcongr
  have h1 := hu.trans hv
  have h2 := ha.trans hv
  have h3 := hb.trans hv
  have hd : a-u*b+(u*b-a) ≤ X k ^ 10 := by
    have h4 : u*b ≤ X k^10 := by
      rw [show X k^10 = X k^5 * X k^5 by ring]
      gcongr
    have h5 : a ≤ X k ^ 10 := h2.trans (Nat.pow_le_pow_right hx (by decide))
    omega
  calc
    disc u a b ≤ X k * X k^5 * X k^5 * X k^5 * X k^10 := by
      unfold disc
      gcongr
      omega
    _ = X k ^ 26 := by ring
    _ = 2 ^ (26624*k^22) := by
      unfold X Y Z
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h6 : 26624 ≤ k^4 := by
        exact le_trans (by norm_num : 26624 ≤ (100:ℕ)^4) (Nat.pow_le_pow_left hk 4)
      exact le_trans (Nat.mul_le_mul_right _ h6) (by rw [← pow_add])


/-- Dropping all primes dividing an exceptional integer of polynomial size
costs only a factor proportional to k in the reciprocal Euler product. -/
lemma omitted_eu :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k d : ℕ, 2 ≤ k → 0 < d → d ≤ 2 ^ (k^26) →
      eu d.primeFactors ≤ C * (k:ℝ) := by
  obtain ⟨A,hA,h⟩ := upper_eu
  have hA' : 0 < A := by linarith
  refine ⟨max 1 (exp 1 * (A*26)), le_max_left ..,?_⟩
  intro k d hk hd hmax
  let M := k^26
  have hm : 2 ≤ M := hk.trans (Nat.le_self_pow (by decide) _)
  have hm0 : 0 < M := by omega
  have hm' : 0 < (M:ℝ) := by positivity
  have hp (p : ℕ) (h : p ∈ d.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have hcard : d.primeFactors.card ≤ M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      (2:ℕ)^d.primeFactors.card = ∏ _ ∈ d.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ d.primeFactors, p := prod_le_prod' fun p h => (hp p h).two_le
      _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd _)
      _ ≤ 2^M := hmax
  let S := d.primeFactors.filter (fun p => p ≤ M)
  let T := d.primeFactors \ S
  have hS : eu S ≤ A * 26 * (k:ℝ) := by
    have hs : S ⊆ primes M :=
      fun _ h => mem_primes.mpr ⟨hp _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    apply (eu_mono (pr _) hs).trans
    apply (h _ hm).trans
    unfold M
    rw [Nat.cast_pow,log_pow]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (log_le_self (Nat.cast_nonneg k)) (by norm_num)) hA'.le
  have hT : eu T ≤ exp 1 := by
    have ht : T ⊆ d.primeFactors := sdiff_subset
    have hT' : T.card ≤ M := (card_le_card ht).trans hcard
    calc
      eu T ≤ ∏ _ ∈ T, exp (1/(M:ℝ)) := by
        refine prod_le_prod (fun p h => zero_le_one.trans (fac_ge (hp p (ht h)))) ?_
        intro p h
        have hh : M < p := lt_of_not_ge fun hle =>
          (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ht h,hle⟩)
        have hlt : (M:ℝ) ≤ p- (1:ℝ) := by
          rw [le_sub_iff_add_le]
          exact_mod_cast hh
        rw [fac_eq (hp p (ht h)),add_comm]
        apply le_trans _ (Real.add_one_le_exp _)
        rw [← one_div ((p:ℝ)-1)]
        exact add_le_add_left (one_div_le_one_div_of_le hm' hlt) _
      _ = exp (T.card * (1/(M:ℝ))) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ exp 1 := by
        rw [exp_le_exp,← mul_div_assoc,mul_one,div_le_iff₀ hm',one_mul]
        exact_mod_cast hT'
  have he : eu d.primeFactors = eu T * eu S :=
    (prod_sdiff (show S ⊆ d.primeFactors from filter_subset _ _)).symm
  rw [he]
  calc
    _ ≤ exp 1 * (A*26*(k:ℝ)) := mul_le_mul hT hS
      (eu_pos (fun p h => hp p (mem_filter.mp h).1)).le (exp_pos _).le
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right ..


def screen (z d : ℕ) := (primes z).filter fun p => ¬p ∣ d

lemma triple_prod {z d : ℕ} (hd : 0 < d) (h : ∀ p ∈ screen z d, 3 < p) :
    (∏ p ∈ screen z d, (1 - 3 / (p:ℝ))) ≤
      (eu d.primeFactors / eu (primes z))^3 := by
  let T := screen z d
  have ht : T ⊆ primes z := filter_subset _ _
  have hp (p) (hh : p ∈ T) := pr z p (ht hh)
  have hg : 0 < eu T := eu_pos hp
  have hs : eu (primes z) ≤ eu d.primeFactors * eu T := by
    have sub : primes z \ T ⊆ d.primeFactors := by
      intro p hh
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hh
      exact Nat.mem_primeFactors.mpr ⟨pr z p h1,by
        by_contra hh
        exact h2 (mem_filter.mpr ⟨h1,hh⟩),hd.ne'⟩
    have he : eu (primes z \ T) * eu T = eu (primes z) := prod_sdiff ht
    exact he.ge.trans (mul_le_mul_of_nonneg_right
      (eu_mono (fun _ h => (Nat.mem_primeFactors.mp h).1) sub) hg.le)
  calc
    _ ≤ ∏ p ∈ T, ((1 - (p:ℝ)⁻¹)^3) := by
      have hr (p) (hh : p ∈ T) : (3:ℝ) < p := by exact_mod_cast h p hh
      refine prod_le_prod (fun p hh => ?_) ?_
      · have h3 := hr p hh
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h3.le)
      intro p hh
      have h3 := hr p hh
      have h1 : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [div_eq_mul_inv]
      nlinarith only [sq_nonneg (p:ℝ)⁻¹, mul_le_mul_of_nonneg_left h1 (sq_nonneg (p:ℝ)⁻¹)]
    _ = (eu T)⁻¹ ^ 3 := by
      unfold eu fac
      rw [prod_pow,prod_inv_distrib,inv_inv]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [← one_div, div_le_div_iff₀ hg (eu_pos (pr z)), one_mul]
      exact hs

end RoughSieve
end

/-! ## Uniform upper bound for the two prime values -/

noncomputable section
namespace RoughSieve
open Finset Real Filter

lemma disc_screen (k u a b : ℕ) : ∀ p ∈ screen (Z k) (disc u a b), 3 < p := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  have ht := (pr _ p hp).two_le
  by_contra! h
  have h6 : p ∣ 6 := by interval_cases p <;> decide
  exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left h6 _) _) _) _)

lemma density_bound :
    ∀ᶠ k : ℕ in atTop, ∀ u a b : ℕ,
      0 < u → 0 < a → 0 < b → u ≤ 100 * X k ^ 4 → a ≤ 100 * X k ^ 4 →
      b ≤ 100 * X k ^ 4 → a ≠ u*b →
        (∏ p ∈ screen (Z k) (disc u a b), (1 - 3 / (p:ℝ))) ≤ 1/(k:ℝ)^56 := by
  obtain ⟨C,hC,he⟩ := omitted_eu
  filter_upwards [eventually_ge_atTop 100,const_wins ((C/log 2)^3)] with k hk hck
  intro u a b hu ha hb hu' ha' hb' hne
  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < C := by linarith
  let d := disc u a b
  have hsub : 0 < a - u*b + (u*b-a) := by omega
  have hd : 0 < d := Nat.mul_pos (by positivity) hsub
  have hd' := he k d (by omega) hd (disc_size hk u a b hu' ha' hb')
  have hz : (k:ℝ)^20 * log 2 ≤ eu (primes (Z k)) := by
    rw [← logZ]
    exact lower_eu _
  have hp : 0 < eu d.primeFactors := eu_pos (fun _ h => (Nat.mem_primeFactors.mp h).1)
  apply (triple_prod hd (disc_screen k u a b)).trans
  calc
    _ ≤ (C * k / ((k:ℝ)^20 * log 2))^3 := by
      have hpos := eu_pos (pr (Z k))
      apply pow_le_pow_left₀ (by positivity)
      exact (div_le_div_of_nonneg_left hp.le (by positivity) hz).trans
        (div_le_div_of_nonneg_right hd' (by positivity))
    _ = (C / log 2)^3 / (k:ℝ)^57 := by field_simp
    _ ≤ (k:ℝ)/(k:ℝ)^57 := by gcongr
    _ = _ := by field_simp

lemma small_sum_bound {k D : ℕ} (hk : 100 ≤ k) (hD : Y k ≤ D)
    (T : Finset ℕ) (ht : T ⊆ primes (Z k)) :
    (∑ S ∈ small T (2*k), (3:ℝ)^S.card) ≤ (D:ℝ) / (k:ℝ)^60 := by
  have hk0 : 0 < k := by omega
  have hz := posZ k
  rw [le_div_iff₀ (by positivity)]
  have h3 : 3 ≤ Z k := (show 3 ≤ k by omega).trans (kZ k).le
  norm_cast
  calc
    _ ≤ (∑ _ ∈ small T (2*k), Z k ^ (2*k)) * Z k^60 := by
      apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (kZ k).le _)
      refine sum_le_sum fun S hS => (Nat.pow_le_pow_left h3 _).trans ?_
      exact Nat.pow_le_pow_right hz (small_mem hS).2
    _ = (small T (2*k)).card * Z k ^ (2*k) * Z k^60 := by rw [sum_const,smul_eq_mul]
    _ ≤ Z k^(2*k) * Z k^(2*k) * Z k^60 := by
      have := small_card (2*k) ht hz
      gcongr
    _ ≤ Y k := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right hz (by omega : 2*k+2*k+60 ≤ 32*k)
    _ ≤ _ := hD

lemma survivors {k D u a b : ℕ} (hk : 0 < k) (hu : 0 < u) (ha : 0 < a)
    {T : Finset ℕ} (ht : T ⊆ primes (Z k)) :
    ((Ioc (Y k) D).filter fun t =>
      t.Coprime (Y k).factorial ∧ (u*t+1).Prime ∧ (a*t+b).Prime) ⊆
      (range (D+1)).filter fun t => blocked u a b T t = ∅ := by
  intro t h
  obtain ⟨h,hc,hp,hq⟩ := mem_filter.mp h
  obtain ⟨htY,htD⟩ := mem_Ioc.mp h
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),eq_empty_iff_forall_notMem.mpr ?_⟩
  intro p h
  obtain ⟨hT,hpol⟩ := mem_filter.mp h
  obtain ⟨hpr,hpz⟩ := mem_primes.mp (ht hT)
  have hpy := hpz.trans (ZY hk)
  have hpt := hpy.trans_lt htY
  have hn {n : ℕ} (h : n.Prime) (hle : t ≤ n) : ¬p ∣ n := by
    intro hd
    exact (hpt.trans_le hle).ne ((Nat.dvd_prime h).mp hd |>.resolve_left hpr.ne_one)
  unfold pol at hpol
  rcases hpr.dvd_mul.mp hpol with h1|h2
  · rcases hpr.dvd_mul.mp h1 with h3|h4
    · exact (rough_iff t _).mp hc p (mem_primes.mpr ⟨hpr,hpy⟩) h3
    · exact hn hp ((Nat.le_mul_of_pos_left _ hu).trans (Nat.le_add_right ..)) h4
  · exact hn hq ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right ..)) h2


lemma size_algebra {D k : ℝ} (hD : 1 ≤ D) (hk : 100 ≤ k) :
    (D+1) * (1/k^56) + (D/k^60 + (D+1)*(1/k^60)) ≤ D/k^54 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hd : 0 < D := by linarith
  have h : 1/k^60 ≤ 1/k^56 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1 (by decide))
  calc
    _ ≤ (D+1) * (1/k^56) + (D * (1/k^56) + (D+1)*(1/k^56)) := by
      rw [div_eq_mul_one_div D]
      gcongr
    _ = (3*D+2) * (1/k^56) := by ring
    _ ≤ (5*D)*(1/k^56) := by gcongr; linarith
    _ ≤ (k^2*D)*(1/k^56) := by
      have : 5 ≤ k^2 := by nlinarith
      gcongr
    _ = _ := by field_simp

lemma two_forms :
    ∀ᶠ k : ℕ in atTop,
    ∀ D u a b : ℕ, D ≤ X k → 0 < u → 0 < a → 0 < b →
      u ≤ 100 * X k ^ 4 → a ≤ 100 * X k ^ 4 → b ≤ 100 * X k ^ 4 → a ≠ u * b →
      k ^ 54 * ((Ioc (Y k) D).filter fun t =>
        t.Coprime (Y k).factorial ∧ (u * t + 1).Prime ∧ (a * t + b).Prime).card ≤ D := by
  filter_upwards [eventually_ge_atTop 100,uniform_tail,density_bound] with k hk ht hd
  intro D u a b _ hu ha hb hu' ha' hb' hne
  by_cases hs : D ≤ Y k
  · rw [Ioc_eq_empty_of_le hs]; simp
  have hk' : 0 < k := by omega
  have hD : Y k ≤ D := by omega
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from (posY k).trans_le hD)
  let T := screen (Z k) (disc u a b)
  have hT : T ⊆ primes (Z k) := filter_subset _ _
  have hU : T ⊆ primes (Y k) := by
    intro p h
    obtain ⟨hp,hp'⟩ := mem_primes.mp (hT h)
    exact mem_primes.mpr ⟨hp,hp'.trans (ZY hk')⟩
  have hp (p : ℕ) (h : p ∈ T) := pr _ p (hT h)
  have hg (p : ℕ) (h : p ∈ T) : ¬p ∣ disc u a b := (mem_filter.mp h).2
  let R := (range (D+1)).filter fun t => blocked u a b T t = ∅
  have e := brun (2*k) T (range (D+1)) (fun _ => 1) (blocked u a b T)
    ((D+1:ℕ):ℝ) (fun p => 3/(p:ℝ)) (fun S => (3:ℝ)^S.card)
    (by intros; norm_num) (fun _ _ => filter_subset _ _) (by positivity)
    (fun _ _ => by positivity) (fun S h => progression_error _ u a b T hp hg S (small_mem h).1)
  rw [pow_mul,neg_one_sq,one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,
    Nat.cast_add,Nat.cast_one, sub_le_iff_le_add'] at e
  have htail := ht (2*k) (by omega) T hU (fun p => 3/(p:ℝ)) (fun p _ => ⟨by positivity,le_rfl⟩)
  have hden := hd u a b hu ha hb hu' ha' hb' hne
  have herr := small_sum_bound hk hD T hT
  have hcard : (R.card : ℝ) ≤ (D : ℝ)/(k : ℝ)^54 := by
    have hkR : (100:ℝ) ≤ k := by exact_mod_cast hk
    apply le_trans e
    refine le_trans ?_ (size_algebra hD' hkR)
    exact add_le_add (mul_le_mul_of_nonneg_left hden (by positivity))
      (add_le_add herr (mul_le_mul_of_nonneg_left htail (by positivity)))
  refine (Nat.mul_le_mul_left _ (card_le_card (survivors (D := D) (b := b) hk' hu ha hT))).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm] at hcard
  exact_mod_cast hcard

end RoughSieve
end

theorem OMA.solution : type_of% @OMA.S_oeis_a309460.main :=
  DivisorConcatenation.solve RoughSieve.shifted_lower RoughSieve.two_forms
    DivisorConcatenation.harmonic_estimate
