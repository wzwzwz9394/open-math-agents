import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @maymeridian
-- The seed uses 3², 7, 11 and 19. The interval below 11000 leaves just
-- three exceptions, allowing a uniform check through the last four prime bases.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382076
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean

namespace Core13167
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

lemma prime_divisor_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

lemma sub_seed {m : ℕ} {ds : List ℕ} (pm : 0 < m) (hd : ∀ x ∈ ds, x ∣ m) :
    ds.toFinset ⊆ m.divisors := by
  intro x hx
  exact Nat.mem_divisors.mpr ⟨hd _ (List.mem_toFinset.mp hx), pm.ne'⟩

/-- Downward rounding by at most k on every multiple of D. -/
def Near (D L k : ℕ) : Prop :=
  ∀ {m x : ℕ}, 0 < m → D ∣ m → x < L →
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+k

/-- Choose a quotient using the lower layers and round down.
The remainder can then be represented using divisors prime to q. -/
lemma cover_pow {D L k m q U : ℕ} (good : Near D L k) (hm : 0 < m) (hd : D ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : (k+1)*q+L ≤ U) (h : Covered m.divisors L U) (e : ℕ) :
    Covered (m*q^e).divisors L (U*q^e) := by
  rw [add_mul, one_mul, mul_comm k q] at hw
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro x hl hu
    have pos := hq.pos
    have pm := Nat.mul_pos hm (pow_pos pos e)
    have above := Nat.mul_pos pm pos
    have sub := Nat.divisors_subset_of_dvd above.ne'
      ((dvd_mul_right m (q^e)).trans (dvd_mul_right _ q))
    let b := (x-L) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+k := by
      by_cases low : b < L
      · exact good pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, by omega⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : L ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add] at u
      have decomp : (x-L)%q + q*b = x-L := Nat.mod_add_div (x-L) q
      have rem := Nat.mod_lt (x-L) pos
      dsimp only [a]
      omega
    obtain ⟨s, hs, se⟩ := h a bounds.1 bounds.2.1
    have disj : Disjoint s (t.image (q*·)) := by
      rw [disjoint_left]
      intro d hd hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
    refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      rw [Nat.mem_divisors, mul_comm q]
      exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, above.ne'⟩
    · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se, ← mul_sum]
      exact bounds.2.2

lemma widen {m n L U : ℕ} (pn : 0 < n) (dv : m ∣ n) (h : Covered m.divisors L U) :
    Covered n.divisors L U := by
  intro x lo hi
  obtain ⟨v,hv,ev⟩ := h x lo hi
  exact ⟨v, hv.trans (Nat.divisors_subset_of_dvd pn.ne' dv), ev⟩

lemma deficient_part {d n : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : sigma 1 d < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

lemma pow_dvd {a p : ℕ} (ha : 0 < a) : p ∣ p^a :=
  by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ a from ha)

lemma pow_lower {p a : ℕ} (pp : 0 < p) (ha : 0 < a) : p ≤ p^a :=
  Nat.le_of_dvd (pow_pos pp _) (pow_dvd ha)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/reductions/oeis-a047802.R1.lean#L111-L116 (via LTS Wiki)
lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.lean#L128-L158 (via LTS Wiki)
lemma excess_bound_of_prime_pow_dvd {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    rw [← hmp]
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
  have hm_def := deficient_part hprim (show m ∣ n from ⟨p, hmp.symm⟩) hm_lt
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    have step : sigma 1 (p^e) = p*sigma 1 (p^(e-1))+1 := by
      simpa only [Nat.sub_add_cancel he] using sigma_prime_pow_succ hp (e-1)
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e-1)), step]
    ring
  have hp_mul : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hm_def
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_mul' : p * sigma 1 m + p ≤ 2 * n := by linarith
  omega

lemma excess_bound {n p e u : ℕ} (hn : n = u*p^e) (hp : p.Prime)
    (hu : 0 < u) (he : 0 < e) (co : p.Coprime u)
    (ab : 2*n < sigma 1 n) (hd : ∀ x ∈ n.properDivisors, x.Deficient) :
    sigma 1 n - 2*n < 2*u := by
  have big : 1 < p^e := hp.one_lt.trans_le (pow_lower hp.pos he)
  have sm : u < n := by rw [hn]; simpa using Nat.mul_lt_mul_of_pos_left big hu
  have h := deficient_part hd (show u ∣ n from ⟨_,hn⟩) sm
  have le := excess_bound_of_prime_pow_dvd hp hu he co.symm hn ab.le hd
  omega

lemma upper {p k : ℕ} (hp : p.Prime) (pos : 1 < k) (lo : k ≤ p) (a : ℕ) :
    (k-1)*sigma 1 (p^a) ≤ k*p^a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, Nat.sub_mul k 1 (p^(a+1)), one_mul]
    have step : k*p^a ≤ p^(a+1) := by
      rw [pow_succ, mul_comm (p^a)]
      exact Nat.mul_le_mul_right _ lo
    have hl := Nat.le_mul_of_pos_left (p^(a+1)) (by omega : 0 < k)
    omega

def seed : List ℕ :=
  [1,3,7,9,11,19,21,33,57,63,77,99,133,171,209,231,399,627,693,1197,1463,1881,4389]

def gaps : List ℕ := [2,5,6]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 13167 := by decide +kernel

lemma seed_near : Near 13167 7 2 := by
  intro m x pm dv low
  have z : ∀ i : Fin 7, ∃ j : Fin 3,
      (subsetBits seed).testBit (i.val-j.val) = true := by decide +kernel
  obtain ⟨y, hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), ?_, ?_⟩ <;>
    change ∑ i ∈ t, i = x-y.val at he <;> omega

lemma small_excess {x : ℕ} (low : x < 7) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 13167, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 7, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 13167 ∣ m
  large : 10000 ≤ m
  cv : ∃ U, 80*m ≤ 100*U ∧ Covered m.divisors 7 U

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 300*p+700 ≤ 80*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    w.large.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 13167 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 16, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p) (pl : p ≤ 100)
    {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, w.large.trans (Nat.le_mul_of_pos_right _ hp), U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 6000
  · have h := w.large
    exact widen pos (dvd_mul_right _ _) hs x lo (by omega)
  obtain ⟨k, hit⟩ := ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hit
  have hmod := Nat.mod_add_div x p
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 60 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let y := x/p-k.val
  have yl : 7 ≤ y := by unfold y; omega
  have yu : y ≤ U := by unfold y; omega
  have ey : (x%p+p*k.val)+p*y = x := by
    rw [add_assoc, ← mul_add, show k.val+y=x/p by unfold y; omega]
    exact hmod
  obtain ⟨t, jt, et⟩ := hs y yl yu
  have dj : Disjoint s (t.image (p*·)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hd'
    exact (ok.2.1 _ (List.mem_toFinset.mp (js hd))).2 (dvd_mul_right _ _)
  refine ⟨s ∪ t.image (p*·), union_subset (js.trans (sub_seed pos ?_)) ?_, ?_⟩
  · exact fun d h => (ok.2.1 d h).1.trans dv
  · intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm p]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (jt hu)).1 p, pos.ne'⟩
  · rw [sum_union dj, sum_image (mul_right_injective₀ hp.ne').injOn, es, ← mul_sum, et, ey]

lemma first_wide {i k l : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Wide (3^2*7^i*11^k*19^l) := by
  induction l, hl using Nat.le_induction with
  | base =>
    induction k, hk using Nat.le_induction with
    | base =>
      induction i, hi using Nat.le_induction with
      | base =>
        change Wide 13167
        refine ⟨by decide, dvd_refl _, by decide, 11000, by decide, ?_⟩
        have cv := cover_of_bitIntervalOk (ds := seed) (by decide +kernel)
          (by decide +kernel : bitIntervalOk seed 7 11000 = true)
        intro x low high
        obtain ⟨t, ht, he⟩ := cv x low high
        exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩
      | succ i _ ih =>
        rw [pow_succ 7, ← mul_assoc, mul_right_comm _ 7 (11^1), mul_right_comm _ 7 (19^1)]
        exact ih.lift (by decide) (by decide) (ds := [1,3,9]) (by decide +kernel)
    | succ k _ ih =>
      rw [pow_succ 11, ← mul_assoc, mul_right_comm _ 11 (19^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,7,9]) (by decide +kernel)
  | succ l _ ih =>
    rw [pow_succ 19, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,7,9,11,21]) (by decide +kernel)

lemma three_sq : sigma 1 (3^2) = 13 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  decide

lemma sigma_base (i k l : ℕ) :
    sigma 1 (3^2*7^i*11^k*19^l) =
      13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l) := by
  have c1 := (by decide : Nat.Coprime (3^2) 7).pow_right i
  have c2 := (Nat.Coprime.mul_left (by decide : Nat.Coprime (3^2) 11)
    ((by decide : Nat.Coprime 7 11).pow_left i)).pow_right k
  have c3 := (Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (by decide : Nat.Coprime (3^2) 19)
      ((by decide : Nat.Coprime 7 19).pow_left i))
      ((by decide : Nat.Coprime 11 19).pow_left k)).pow_right l
  rw [isMultiplicative_sigma.map_mul_of_coprime c3,
    isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c1, three_sq]

lemma coprime {p i k l : ℕ} (hp : p.Prime) (lo : 29 ≤ p) :
    p.Coprime (3^2*7^i*11^k*19^l) :=
  ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 2
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right i)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right k)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 19)).mpr (by omega)).pow_right l)

structure Factors (m r s t u c d e : ℕ) : Prop where
  cr : r.Coprime (m)
  cs : s.Coprime (m*r^c)
  ct : t.Coprime (m*r^c*s^d)
  cu : u.Coprime (m*r^c*s^d*t^e)

lemma factors {i k l r s t u c d e : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ r) (rs : r < s) (st : s < t) (tu : t < u) :
    Factors (3^2*7^i*11^k*19^l) r s t u c d e := by
  constructor
  · exact coprime hr (by omega)
  · exact coprime hs (by omega)
      |>.mul_right (((Nat.coprime_primes hs hr).mpr (by omega)).pow_right c)
  · exact coprime ht (by omega)
      |>.mul_right (((Nat.coprime_primes ht hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes ht hs).mpr (by omega)).pow_right d)
  · exact coprime hu (by omega)
      |>.mul_right (((Nat.coprime_primes hu hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes hu hs).mpr (by omega)).pow_right d)
      |>.mul_right (((Nat.coprime_primes hu ht).mpr (by omega)).pow_right e)

lemma formula {m r s t u c d e f : ℕ}
    (g : Factors m r s t u c d e) :
    sigma 1 (m*r^c*s^d*t^e*u^f) = sigma 1 m*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (g.cu.symm.pow_right f),
    isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c)]

/-- Abundance is still possible with k powers of primes at least t. -/
def Ratio (A B t k : ℕ) : Prop := A*(t-1)^k < B*t^k

lemma start {A B : ℕ} (h : A < B) (t : ℕ) : Ratio A B t 0 := by
  simpa only [Ratio, pow_zero, mul_one] using h

lemma Ratio.remove {A B p e t k : ℕ} (h : Ratio (A*p^e) (B*sigma 1 (p^e)) t k)
    (hp : p.Prime) (pos : 1 < t) (lo : t ≤ p) : Ratio A B t (k+1) := by
  unfold Ratio at *
  apply (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp
  calc
    _ = A*p^e*(t-1)^k*(t-1) := by rw [pow_succ]; ring
    _ < B*sigma 1 (p^e)*t^k*(t-1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = B*t^k*((t-1)*sigma 1 (p^e)) := by ac_rfl
    _ ≤ B*t^k*(t*p^e) := Nat.mul_le_mul_left _ (upper hp pos lo e)
    _ = _ := by rw [pow_succ]; ring

lemma thin {t : ℕ} (ht : 1 < t) (k : ℕ) : t^k*t ≤ (t-1)^k*t+k*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right t ih
    have x := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (Nat.sub_le t 1) k)
    have y := congrArg (fun u : ℕ => (t-1)^k*t*u)
      (show t = (t-1)+1 by omega)
    simp only [pow_succ]
    nlinarith only [h,x,y]

lemma Ratio.bound {A B t k : ℕ} (h : Ratio A B t k) (lt : B < A) (pos : 1 < t) :
    t ≤ k*A/(A-B) := by
  have z : A*t < B*t + k*A := by
    apply (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < t) k)).mp
    calc
      _ = A*(t^k*t) := by ac_rfl
      _ ≤ A*((t-1)^k*t+k*t^k) := Nat.mul_le_mul_left _ (thin pos k)
      _ = A*(t-1)^k*t + k*A*t^k := by ring
      _ < B*t^k*t + k*A*t^k := Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_right h (by omega)) _
      _ = _ := by ring
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt), Nat.mul_sub, mul_comm t A, mul_comm t B]
  omega

lemma shorter {X p e : ℕ} (px : 0 < X) (hp : p.Prime) (he : 0 < e)
    (h : ∀ x ∈ (X*p^e).properDivisors, x.Deficient) :
    sigma 1 X < 2*X ∧ ∀ x ∈ X.properDivisors, x.Deficient := by
  have small := Nat.mul_lt_mul_of_pos_left (hp.one_lt.trans_le (pow_lower hp.pos he)) px
  rw [mul_one] at small
  refine ⟨deficient_part h (dvd_mul_right _ _) small, ?_⟩
  intro x hx
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
  exact h x (Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right _ _), lt.trans small⟩)

lemma front {i k l r s t u c d e f : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (rs : r < s) (st : s < t) (tu : t < u)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hi : 1 ≤ i) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (g : Factors (3^2*7^i*11^k*19^l) r s t u c d e)
    (size : 3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f < 10^21)
    (lr : 29 ≤ r)
    (ab : 2*(3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f) < sigma 1 (3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f))
    (defi : ∀ z ∈ (3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f).properDivisors, z.Deficient) :
    Wide (3^2*7^i*11^k*19^l*r^c*s^d*t^e) := by
  let m := 3^2*7^i*11^k*19^l
  let P := m*r^c
  let Q := P*s^d
  have lm : 13167 ≤ m := by
    change 3^2*7^1*11^1*19^1 ≤ 3^2*7^i*11^k*19^l
    gcongr <;> omega
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have bu := pow_lower hu.pos hf
  have oldP : m*29 ≤ P := Nat.mul_le_mul_left _ (lr.trans br)
  have oldQ : P*29 ≤ Q := Nat.mul_le_mul_left _ ((by omega : 29 ≤ s).trans bs)
  have pp : 0 < P := by omega
  have pq : 0 < Q := by omega
  have hP : sigma 1 P = sigma 1 m*sigma 1 (r^c) :=
    isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c)
  have hQ : sigma 1 Q = sigma 1 P*sigma 1 (s^d) :=
    isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d)
  have bound : 2*Q*t^e*u^f < sigma 1 Q*sigma 1 (t^e)*sigma 1 (u^f) := by
    change 2*(Q*t^e*u^f) < sigma 1 (Q*t^e*u^f) at ab
    rw [← mul_assoc, ← mul_assoc,
      isMultiplicative_sigma.map_mul_of_coprime (g.cu.symm.pow_right f),
      isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e)] at ab
    exact ab
  have ratioQ {v : ℕ} (pv : 1 < v) (le : v ≤ t) : Ratio (2*Q) (sigma 1 Q) v 2 :=
    ((start bound v).remove hu pv (le.trans tu.le)).remove ht pv le
  have ratioP {v : ℕ} (pv : 1 < v) (le : v ≤ s) : Ratio (2*P) (sigma 1 P) v 3 := by
    have h := ratioQ pv (le.trans st.le)
    rw [hQ, show Q = P*s^d from rfl, ← mul_assoc] at h
    exact h.remove hs pv le
  have ratioM : Ratio (2*m) (sigma 1 m) r 4 := by
    have h := ratioP hr.one_lt rs.le
    rw [hP, show P = m*r^c from rfl, ← mul_assoc] at h
    exact h.remove hr hr.one_lt le_rfl

  have ur : r ≤ 800 := by
    have deficit : 100 * sigma 1 m ≤ 199 * m := by
      have a := upper (k := 7) (by decide : Nat.Prime 7) (by decide) le_rfl i
      have b := upper (k := 11) (by decide : Nat.Prime 11) (by decide) le_rfl k
      have z := upper (k := 19) (by decide : Nat.Prime 19) (by decide) le_rfl l
      have h := Nat.mul_le_mul (Nat.mul_le_mul a b) z
      change 6 * _ * (10 * _) * (18 * _) ≤ _ at h
      rw [mul_mul_mul_comm 6, mul_mul_mul_comm 7, mul_mul_mul_comm (6*10),
        mul_mul_mul_comm (7*11)] at h
      unfold m
      rw [sigma_base, mul_assoc 13, mul_assoc 13, mul_assoc (3^2), mul_assoc (3^2)]
      omega
    have b := ratioM.bound (by omega) hr.one_lt
    rw [Nat.le_div_iff_mul_le (by omega)] at b
    by_contra! large
    have z := Nat.mul_le_mul_right (2*m - sigma 1 m) (show 801 ≤ r from large)
    omega
  obtain ⟨_, dT⟩ := shorter (Nat.mul_pos pq (pow_pos ht.pos e)) hu hf defi
  obtain ⟨defQ, dQ⟩ := shorter pq ht he dT
  obtain ⟨defP, _⟩ := shorter pp hs hd dQ
  have sTest := (ratioP hs.one_lt le_rfl).bound defP hs.one_lt
  have tTest := (ratioQ ht.one_lt le_rfl).bound defQ ht.one_lt
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defP)] at sTest
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defQ)] at tTest

  have sizeQ : Q*t^e*u^f < 10^21 := size

  have smallP (small : P < 900000) :
      P = 13167*r ∧ sigma 1 P = 24960*(r+1) := by
    have hi' : i = 1 := by
      by_contra! big
      have h : 3^2*7^2*11^1*19^1*29^1 ≤ P := by unfold P m; gcongr <;> omega
      omega
    have hk' : k = 1 := by
      by_contra! big
      have h : 3^2*7^1*11^2*19^1*29^1 ≤ P := by unfold P m; gcongr <;> omega
      omega
    have hl' : l = 1 := by
      by_contra! big
      have h : 3^2*7^1*11^1*19^2*29^1 ≤ P := by unfold P m; gcongr <;> omega
      omega
    have hc' : c = 1 := by
      by_contra! big
      have h : 3^2*7^1*11^1*19^1*29^2 ≤ P := by unfold P m; gcongr <;> omega
      omega
    rw [hP]
    unfold P m
    rw [sigma_base, hi', hk', hl', hc']
    simp only [pow_one, prime_divisor_sum hr, prime_divisor_sum (by decide : Nat.Prime 7),
      prime_divisor_sum (by decide : Nat.Prime 11),
      prime_divisor_sum (by decide : Nat.Prime 19)]
    constructor <;> first | rfl | trivial
  have roomS : 300*s+700 ≤ 80*P := by
    by_cases small : P < 500000
    · obtain ⟨a,b⟩ := smallP (by omega)
      have h : 30 ≤ 2*P - sigma 1 P := by omega
      have := Nat.mul_le_mul_left s h
      omega
    have us : s < 130000 := by
      by_contra! high
      have bot : 500000*130000*130000*130000 ≤ P*s^d*t^e*u^f := by
        gcongr <;> omega
      exact absurd (bot.trans_lt sizeQ) (by decide)
    omega
  have roomT : 300*t+700 ≤ 80*Q := by
    by_cases small : Q < 25000000
    · obtain ⟨eP, sigP⟩ := smallP (by omega)
      have ed : d = 1 := by
        by_contra! high
        have big : (13167*29)*29^2 ≤ Q := by unfold Q; gcongr <;> omega
        omega
      have eQ : Q = 13167*r*s := by unfold Q; rw [eP, ed, pow_one]
      have sigQ : sigma 1 Q = 24960*(r+1)*(s+1) := by
        rw [hQ,sigP,ed,pow_one,prime_divisor_sum hs]
      have low : 13167*29*s ≤ Q := by rw [eQ]; gcongr
      have sb : s < 66 := by omega
      have d1 : 20 ≤ 2*Q - sigma 1 Q := by
        rw [sigQ,eQ] at defQ ⊢
        have cert : ∀ x y : Fin 66, 29 ≤ x.val → x.val.Prime → y.val.Prime →
            x.val < y.val →
            24960*(x.val+1)*(y.val+1) < 2*(13167*x.val*y.val) →
            20 ≤ 2*(13167*x.val*y.val) - 24960*(x.val+1)*(y.val+1) := by decide +kernel
        exact cert ⟨r, by omega⟩ ⟨s, sb⟩ lr hr hs rs defQ
      have := Nat.mul_le_mul_left t d1
      omega
    have ut : t < 6500000 := by
      by_contra! high
      have bot : 25000000*6500000*6500000 ≤ Q*t^e*u^f := by
        gcongr <;> omega
      exact absurd (bot.trans_lt sizeQ) (by decide)
    omega
  have w3 := (first_wide hi hk hl).add hr g.cr (by omega) c
  have w4 := w3.add hs g.cs roomS d
  exact w4.add ht g.ct roomT e

def limit : ℕ := 2*10^21

/-- Constraints on the full product and each proper prefix for each remaining excess. -/
def Closure (i k l r s t u c d e f : ℕ) : Prop :=
  ∀ E ∈ gaps,
  let A := 2*(3^2*7^i*11^k*19^l)
  let B := 13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)
  A*r^c*s^d*t^e*u^f < limit →
  E+A*r^c*s^d*t^e*u^f =
    B*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) →
  B < A →
  B*sigma 1 (r^c) < A*r^c →
  B*sigma 1 (r^c)*sigma 1 (s^d) < A*r^c*s^d →
  B*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) <
    A*r^c*s^d*t^e →
  False
set_option maxHeartbeats 3000000 in
lemma missing {i k l r s t u c d e f E : ℕ}
    (hclose : Closure i k l r s t u c d e f)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ r) (rs : r < s) (st : s < t) (tu : t < u)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f < 10^21)
    (defi : ∀ z ∈ (3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f).properDivisors, z.Deficient)
    (eq : E+2*(3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f) =
      sigma 1 (3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f))
    (bad : E ∈ gaps) : False := by
  let m := 3^2*7^i*11^k*19^l
  have g : Factors m r s t u c d e := factors hr hs ht hu lo rs st tu
  have bm : sigma 1 m = 13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l) :=
    sigma_base i k l
  change E + 2*(m*r^c*s^d*t^e*u^f) = sigma 1 (m*r^c*s^d*t^e*u^f) at eq
  rw [formula g] at eq
  have p0 : 0 < m := by
    unfold m
    positivity
  have p3 := Nat.mul_pos p0 (pow_pos hr.pos c)
  have m3 : sigma 1 (m*r^c) = sigma 1 m*sigma 1 (r^c) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c)]
  have p4 := Nat.mul_pos p3 (pow_pos hs.pos d)
  have m4 : sigma 1 (m*r^c*s^d) =
      sigma 1 m*sigma 1 (r^c)*sigma 1 (s^d) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d), m3]
  have p5 := Nat.mul_pos p4 (pow_pos ht.pos e)
  have m5 : sigma 1 (m*r^c*s^d*t^e) =
      sigma 1 m*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e), m4]
  change ∀ z ∈ (m*r^c*s^d*t^e*u^f).properDivisors, z.Deficient at defi
  obtain ⟨h5, d5⟩ := shorter p5 hu hf defi
  rw [m5] at h5
  obtain ⟨h4, d4⟩ := shorter p4 ht he d5
  rw [m4] at h4
  obtain ⟨h3, d3⟩ := shorter p3 hs hd d4
  rw [m3] at h3
  obtain ⟨h0, _⟩ := shorter p0 hr hc d3
  have small := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  change 2*(m*r^c*s^d*t^e*u^f) < 2*10^21 at small
  rw [bm] at h0 h3 h4 h5 eq
  simp only [← mul_assoc] at h3 h4 h5 small eq
  exact hclose E bad small eq h0 h3 h4 h5

lemma prime_sum_even {p : ℕ} (hp : p.Prime) (lo : 3 ≤ p) : 2 ∣ sigma 1 (p^1) := by
  rw [pow_one, prime_divisor_sum hp]
  obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨z + 1, by omega⟩

lemma shift {T u E U : ℕ} (hp : u.Prime) (co : u.Coprime T)
    (pt : 0 < T) (hT : 20000000 ≤ T)
    (width : 80*T ≤ 100*U) (cv : Covered T.divisors 7 U)
    (large : 80*T < 300*u + 700)
    (hi : E + 2*u ≤ 2*T) (low : 7 ≤ E) :
    ∃ ts ⊆ (T*u).divisors, ∑ i ∈ ts, i = E := by
  have pos := Nat.mul_pos pt hp.pos
  have sub := Nat.divisors_subset_of_dvd pos.ne' (dvd_mul_right T u)
  by_cases little : E ≤ U
  · exact widen pos (dvd_mul_right T u) cv E low little
  by_cases mid : T+7 ≤ E
  · obtain ⟨ts, hts, hs⟩ := cv (E-T) (by omega) (by omega)
    have sep : T ∉ ts := by
      intro h
      have ht : T ≤ ∑ i ∈ ts, i := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) h
      omega
    refine ⟨insert T ts, insert_subset (Nat.mem_divisors.mpr ⟨dvd_mul_right T u, pos.ne'⟩)
      (hts.trans sub), ?_⟩
    rw [sum_insert sep, hs]
    omega
  obtain ⟨ts, hts, hs⟩ := cv (E-u) (by omega) (by omega)
  have sep : u ∉ ts := by
    intro h
    exact hp.coprime_iff_not_dvd.mp co (Nat.mem_divisors.mp (hts h)).1
  refine ⟨insert u ts, insert_subset (Nat.mem_divisors.mpr ⟨dvd_mul_left u T, pos.ne'⟩)
    (hts.trans sub), ?_⟩
  rw [sum_insert sep, hs]
  omega

set_option maxHeartbeats 6000000 in
lemma exclude {i k l r s t u c d e f : ℕ}
    (hclose : Closure i k l r s t u c d e f)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ r) (rs : r < s) (st : s < t) (tu : t < u)
    (eqi : 1 ≤ i) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f < 10^21)
    (hw : (3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f).Weird)
    (defi : ∀ z ∈ (3^2*7^i*11^k*19^l*r^c*s^d*t^e*u^f).properDivisors, z.Deficient) :
    False := by
  let m := 3^2*7^i*11^k*19^l
  let T := m*r^c*s^d*t^e
  let n := T*u^f
  have g : Factors m r s t u c d e := factors hr hs ht hu lo rs st tu

  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega

  have wt : Wide T := front hr hs ht hu rs st tu hc hd he hf eqi hk hl g size lo ab defi
  have pt : 0 < T := wt.pos
  have pn : 0 < n := Nat.mul_pos pt (pow_pos hu.pos f)
  have td : T ∣ n := dvd_mul_right T (u^f)
  let E := sigma 1 n - 2*n
  have bound : E < 2*T := excess_bound rfl hu pt hf g.cu ab defi
  have big : 3*T ≤ n := by
    unfold n
    rw [mul_comm]
    exact Nat.mul_le_mul_left T ((by omega : 3 ≤ u).trans (pow_lower hu.pos hf))
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have below : E < n := by omega
  apply hw.2
  by_cases small : E < 7
  · have avoid := missing hclose hr hs ht hu lo rs st tu hc hd he hf size defi eq
    exact omit_excess pn (wt.dv.trans td) below eq (small_excess small avoid)
  by_cases room : 300*u + 700 ≤ 80*T
  · have wn := wt.add hu g.cu room f
    obtain ⟨U,width,cover⟩ := wn.cv
    exact omit_excess pn (dvd_refl n) below eq (cover E (by omega) (by omega))

  have defT : sigma 1 T < 2*T := (shorter pt hu hf defi).1
  have sizeT : T*u^f < 10^21 := size
  have lower : 321129963 ≤ T := by
    change 3^2*7^1*11^1*19^1*29^1*29^1*29^1 ≤
      3^2*7^i*11^k*19^l*r^c*s^d*t^e
    gcongr <;> omega
  have eqf : f = 1 := by
    by_contra! high
    have h : 321129963*80000000^2 ≤ T*u^f := by gcongr <;> omega
    exact absurd (h.trans_lt sizeT) (by decide)
  have evenT : 2 ∣ sigma 1 T := by
    have parity : c = 1 ∨ d = 1 ∨ e = 1 := by
      by_contra! high
      have bigT : 3^2*7^1*11^1*19^1*29^2*29^2*29^2 ≤ T := by
        unfold T m
        gcongr <;> omega
      have bu := pow_lower hu.pos hf
      have h : 1000000000000*1000000000000 ≤ T*u^f := by gcongr <;> omega
      exact absurd (h.trans_lt sizeT) (by decide)
    unfold T
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e),
      isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
      isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c)]
    unfold m
    rw [sigma_base]
    rcases parity with h | h | h
    · rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (prime_sum_even hr (by omega)) _) _) _
    · rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime_sum_even hs (by omega)) _) _
    · rw [h]
      exact dvd_mul_of_dvd_right (prime_sum_even ht (by omega)) _
  have gap : sigma 1 T + 2 ≤ 2*T := by
    obtain ⟨z, hz⟩ := evenT
    omega
  have reduced : n = T*u := by unfold n; rw [eqf, pow_one]
  have hi : E + 2*u ≤ 2*T := by
    rw [reduced, isMultiplicative_sigma.map_mul_of_coprime g.cu.symm, prime_divisor_sum hu,
      mul_add, mul_one, ← mul_assoc] at eq
    change E + 2*T*u = sigma 1 T*u + sigma 1 T at eq
    have z := Nat.mul_le_mul_right u gap
    rw [add_mul] at z
    omega
  obtain ⟨U, width, cv⟩ := wt.cv
  exact omit_excess (n := n) (d := T*u) pn (by rw [reduced]) below eq
    (shift hu g.cu pt (by omega) width cv (by omega) hi (by omega))

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => p*geom p i+1

def powers (A B p k : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i =>
    let X := A*p^i
    let Y := B*geom p i
    decide (limit ≤ X*p^k) ||
      ((decide (X ≤ Y) || next X Y) &&
        powers A B p k next n (i+1))

/-- Check n consecutive indices starting at i. -/
def run (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f (i+n) && run f n i

def progress (k lo hi : ℕ) (f : ℕ → Bool) :=
  run (fun i => f (k*i+1)) (hi/k+1-lo/k) (lo/k)

def coeff (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x, _ => x
  | n+1, a, b, x, y =>
    if b = 0 then x else coeff B n b (a%b) y ((x+B-(a/b*y)%B)%B)

/-- If E+A*M is divisible by B and A*M is small, the residues of
z*E and z*A times M must add to a multiple of B. -/
def residue (A B E : ℕ) : Prop :=
  let z := coeff B 90 B A 0 1
  0 < z*E%B ∧ z*E%B + z*A%B * (2*10^21/A) < B

instance (A B E : ℕ) : Decidable (residue A B E) := by unfold residue; infer_instance

/-- Divisibility of the excess or the remaining product residue
excludes the branch, independently of any higher primes. -/
def blocked (A B : ℕ) : Bool :=
  gaps.all fun E => decide (¬ Nat.gcd A B ∣ E ∨ residue A B E)

/-- With k+2 prime bases left, there are two upper bounds on
the next prime, from abundancy and the product limit. -/
def top (k L A B : ℕ) := min ((k+2)*A/(A-B)) (Nat.sqrt (limit/A/L^k))

/-- The last prime lies between two quotients determined by the final proper prefix. -/
def terminal (A B : ℕ) : Bool :=
  gaps.all fun E =>
    let lo := (B-E)/(A-B)
    let hi := A/(A-B)
    decide (hi ≤ lo + 4) &&
      run (fun p => run (fun e => decide (E+A*p^e ≠ B*geom p e)) 18 1) 5 lo

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B => blocked A B || terminal A B
  | k+1, L, A, B =>
    (blocked A B || progress 2 (max L (B/(A-B)+1)) (top k L A B) fun p =>
      (Nat.gcd p (Nat.factorial (min 103 (p-1))) != 1) ||
        powers A B p (k+1) (search k (p+1)) 18 1)

def fixed (A B p k m : ℕ) (b : Bool) (f : ℕ → ℕ → Bool) : Bool :=
  powers A B p k f (if b then 1 else 31) m

lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geom p e = sigma 1 (p^e) := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, ih, sigma_prime_pow_succ hp]

lemma powers_ok {A B p k n i e : ℕ} {f : ℕ → ℕ → Bool}
    (ok : powers A B p k f n i = true) (hp : p.Prime)
    (lo : i ≤ e) (hi : e < i+n) (size : A*p^e*p^k < limit)
    (v : B*sigma 1 (p^e) < A*p^e) : f (A*p^e) (B*sigma 1 (p^e)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [powers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      geom_eq hp] at ok
    rcases ok with big | ⟨tested,rest⟩
    · have bad := Nat.mul_le_mul_right (p^k)
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos lo))
      exact False.elim ((not_lt_of_ge (big.trans bad)) size)
    rcases lo.eq_or_lt with rfl | h
    · exact tested.resolve_left v.not_ge
    exact ih rest h (by omega)

lemma run_ok {n i j : ℕ} {f : ℕ → Bool} (h : run f n i = true)
    (lo : i ≤ j) (hi : j < i+n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    rcases (show j ≤ i+n by omega).eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 lt

lemma progress_ok {k l u t : ℕ} {f : ℕ → Bool} (h : progress k l u f = true)
    (ht : t%k = 1) (lo : l ≤ t) (hi : t ≤ u) : f t = true := by
  have eq : k*(t/k)+1 = t := by
    rw [add_comm, ← ht]
    exact Nat.mod_add_div _ _
  have test := run_ok h (Nat.div_le_div_right lo)
    (by have : t/k ≤ u/k := Nat.div_le_div_right hi; omega)
  simpa only [eq] using test

lemma residue_sound {A B E M : ℕ} (check : residue A B E) (pa : 0 < A)
    (size : A*M < 2*10^21) (dv : B ∣ E + A*M) : False := by
  let z := coeff B 90 B A 0 1
  obtain ⟨pos, cap⟩ : 0 < z*E%B ∧ z*E%B + z*A%B * (2*10^21/A) < B := check
  have upper : M ≤ 2*10^21/A := (Nat.le_div_iff_mul_le pa).mpr (by rw [mul_comm]; exact size.le)
  have lt : z*E%B + z*A%B*M < B :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _).trans_lt cap
  have eq : z*E%B + z*A%B*M ≡ 0 [MOD B] := by
    apply ((Nat.mod_modEq (z*E) B).add ((Nat.mod_modEq (z*A) B).mul_right M)).trans
    rw [mul_assoc, ← mul_add]
    exact (dv.trans (dvd_mul_left _ z)).modEq_zero_nat
  exact lt.not_ge (Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp eq))

lemma forced_gcd {A B E M N : ℕ} (h : E+A*M = B*N) : Nat.gcd A B ∣ E := by
  apply (Nat.dvd_add_left ((Nat.gcd_dvd_left A B).trans (dvd_mul_right _ M))).mp
  rw [h]
  exact (Nat.gcd_dvd_right A B).trans (dvd_mul_right _ _)

lemma exp_bound {A t e k : ℕ} (pa : 1 ≤ A) (lo : 17 ≤ t) (size : A*t^e*t^k < limit) :
    e < 19 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 19).trans
    (Nat.pow_le_pow_right (by omega) high))
  have bound := (mono.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) k))).trans_lt size
  exact absurd bound (by decide)

lemma peel {A p t k e : ℕ} (hp : 0 < p) (he : 0 < e) (lo : t ≤ p)
    (lt : A*p^e*t^k < limit) : A*t^(k+1) < limit := by
  rw [pow_succ', ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (lo.trans (pow_lower hp he)))).trans_lt lt

structure Prefix (A B E : ℕ) : Prop where
  pos : 0 < A
  lt : B < A
  rem : ∃ M N : ℕ, A*M < limit ∧ E+A*M = B*N

lemma Prefix.back {A B E x y : ℕ} (h : Prefix (A*x) (B*y) E) (lt : B < A) :
    Prefix A B E := by
  obtain ⟨M,N,small,eq⟩ := h.rem
  refine ⟨by omega, lt, x*M, y*N, ?_, ?_⟩
  · rwa [← mul_assoc]
  · rwa [← mul_assoc, ← mul_assoc]

lemma Prefix.open_branch {A B E : ℕ} (h : Prefix A B E) (bad : E ∈ gaps)
    (chk : blocked A B = true) : False := by
  obtain ⟨M,N,small,eq⟩ := h.rem
  have dv := forced_gcd eq
  have hit : B ∣ E+A*M := ⟨N,eq⟩
  rw [blocked, List.all_eq_true] at chk
  have pass := of_decide_eq_true (chk E bad)
  exact residue_sound (pass.resolve_left (not_not.mpr dv)) h.pos small hit

lemma top_ok {k L A B p : ℕ} (low : 17 ≤ L) (lo : L ≤ p) (lt : B < A)
    (ratio : Ratio A B p (k+2)) (size : A*p^(k+2) < limit) : p ≤ top k L A B := by
  have pp : 0 < p := by omega
  apply le_min (ratio.bound lt (by omega))
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < L) k),
    Nat.le_div_iff_mul_le (by omega : 0 < A)]
  rw [mul_comm _ A, ← sq, mul_comm (p^2)]
  rw [pow_add] at size
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo k))).trans size.le

lemma factor_lower {A B t e : ℕ} (ht : t.Prime) (he : 0 < e)
    (defic : B*sigma 1 (t^e) < A*t^e) : B*(t+1) < A*t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have base : t^j + t^(j+1) ≤ sigma 1 (t^(j+1)) := by
    rw [sigma_one_apply_prime_pow ht, Finset.sum_range_succ]
    apply Nat.add_le_add_right
    exact Finset.single_le_sum (f := fun a => t^a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  apply (Nat.mul_lt_mul_right (pow_pos ht.pos j)).mp
  calc
    _ = B*(t^j + t^(j+1)) := by rw [pow_succ]; ring
    _ < A*t^(j+1) := (Nat.mul_le_mul_left B base).trans_lt defic
    _ = _ := by rw [pow_succ]; ring

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 17 ≤ L) (lo : L ≤ p)
    (bad : E ∈ gaps) (before : Prefix A B E)
    (after : Prefix (A*p^e) (B*sigma 1 (p^e)) E)
    (ratio : Ratio A B p (k+2))
    (size : A*p^e*p^(k+1) < limit)
    (chk : search (k+1) L A B = true) :
    search k (p+1) (A*p^e) (B*sigma 1 (p^e)) = true := by
  rw [search, Bool.or_eq_true] at chk
  have rest := chk
  have up := top_ok low lo before.lt ratio (peel hp.pos he le_rfl size)
  have pd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have bottom : B/(A-B)+1 ≤ p := by
    have h := factor_lower hp he after.lt
    rw [mul_add, mul_one] at h
    apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt before.lt), Nat.mul_sub, mul_comm p A, mul_comm p B]
    omega
  have test := progress_ok (rest.resolve_left (before.open_branch bad)) pd (max_le lo bottom) up
  have co : Nat.Coprime p (Nat.factorial (min 103 (p-1))) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

lemma exp31 {A t e k : ℕ} (pa : 1 ≤ A) (lo : 5 ≤ t) (size : A*t^e*t^k < limit) :
    e < 31 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 31).trans
    (Nat.pow_le_pow_right (by omega) high))
  have bound := (mono.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) k))).trans_lt size
  exact absurd bound (by decide)

lemma fixed_ok {A B p k m e : ℕ} {b : Bool} {f : ℕ → ℕ → Bool}
    (hp : p.Prime) (h5 : 5 ≤ p) (pa : 1 ≤ A) (pos : 1 ≤ m)
    (low : m ≤ e) (tie : b = true → m = e)
    (size : A*p^e*p^k < limit) (v : B*sigma 1 (p^e) < A*p^e)
    (chk : fixed A B p k m b f = true) : f (A*p^e) (B*sigma 1 (p^e)) = true := by
  refine powers_ok chk hp low ?_ size v
  have bound := exp31 pa h5 size
  split
  · next h => have := tie h; omega
  · omega

lemma terminal_ok {A B u f E : ℕ} (hp : u.Prime) (lo : 17 ≤ u) (hf : 0 < f)
    (small : A*u^f < limit) (pre : Prefix A B E) (eq : E+A*u^f = B*sigma 1 (u^f))
    (bad : E ∈ gaps) (cert : terminal A B = true) : False := by
  have nz : 0 < E := (by decide : ∀ y ∈ gaps, 0 < y) E bad
  have hi := ((start (by omega : A*u^f < B*sigma 1 (u^f)) u).remove hp hp.one_lt le_rfl).bound
    pre.lt hp.one_lt
  rw [zero_add, one_mul] at hi
  have pos := Nat.sub_pos_of_lt pre.lt
  have lower : (B-E)/(A-B) ≤ u := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    change E + A*u^(j+1) = B*sigma 1 (u^(j+1)) at eq
    have base : u^j + u^(j+1) ≤ sigma 1 (u^(j+1)) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      apply Nat.add_le_add_right
      exact Finset.single_le_sum (f := fun a => u^a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have first := Nat.mul_le_mul_left B base
    rw [mul_add] at first
    have lower1 : B*u^j ≤ E*u^j + ((A-B)*u)*u^j := by
      have zz := Nat.le_mul_of_pos_right E (pow_pos hp.pos j)
      rw [mul_assoc, ← pow_succ', Nat.sub_mul]
      have aux := Nat.sub_add_cancel (Nat.mul_le_mul_right (u^(j+1)) pre.lt.le)
      omega
    rw [← add_mul] at lower1
    have key := (Nat.mul_le_mul_right_iff (pow_pos hp.pos j)).mp lower1
    exact (Nat.div_le_div_right (c := A-B) (by omega : B-E ≤ (A-B)*u)).trans (by
      rw [Nat.mul_div_cancel_left _ pos])
  rw [terminal, List.all_eq_true] at cert
  have check := cert E bad
  rw [Bool.and_eq_true] at check
  have bound := of_decide_eq_true check.1
  have val := run_ok check.2 lower (by omega)
  have exp : f < 19 := by
    by_contra! h
    have big := Nat.mul_le_mul pre.pos ((Nat.pow_le_pow_left lo 19).trans
      (Nat.pow_le_pow_right hp.pos h))
    exact absurd (big.trans_lt small) (by decide)
  have neg := of_decide_eq_true (run_ok val hf (by omega))
  rw [geom_eq hp] at neg
  exact neg eq

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma finish {i k l r s t u c d e f L : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (rs : r < s) (st : s < t) (tu : t < u)
    (hi : 1 ≤ i) (hk : 1 ≤ k) (hl : 1 ≤ l) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (low : 29 ≤ L) (first : L ≤ r)
    (cert : fixed 18 13 7 6 1 false (fun A B =>
      fixed A B 11 5 1 false (fun A B =>
      fixed A B 19 4 1 false (fun A B =>
      search 3 L A B))) = true) :
    Closure i k l r s t u c d e f := by
  dsimp only [Closure]
  intro E bad size eq h0 h3 h4 h5
  simp only [← mul_assoc] at size eq h0 h3 h4 h5
  have a := upper (k := 7) (by decide : Nat.Prime 7) (by decide) le_rfl i
  have b := upper (k := 11) (by decide : Nat.Prime 11) (by decide) le_rfl k
  change 6*sigma 1 (7^i) ≤ 7*7^i at a
  change 10*sigma 1 (11^k) ≤ 11*11^k at b
  have h7pow : 13*sigma 1 (7^i) < 18*7^i := by
    have : 0 < 7^i := by positivity
    omega
  have h11pow : 13*sigma 1 (7^i)*sigma 1 (11^k) < 18*7^i*11^k := by
    have h := Nat.mul_le_mul a b
    rw [mul_mul_mul_comm 6, mul_mul_mul_comm 7] at h
    have : 0 < 7^i*11^k := by positivity
    rw [mul_assoc 13, mul_assoc 18]
    omega
  have pe : 0 < E := (by decide : ∀ x ∈ gaps, 0 < x) E bad
  change E + 18*7^i*11^k*19^l*r^c*s^d*t^e*u^f = 13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) at eq
  change 18*7^i*11^k*19^l*r^c*s^d*t^e*u^f < limit at size
  change 13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) < 18*7^i*11^k*19^l*r^c*s^d*t^e at h5
  have ab : 18*7^i*11^k*19^l*r^c*s^d*t^e*u^f < 13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) := by omega
  have pre7 : Prefix (18*7^i*11^k*19^l*r^c*s^d*t^e) (13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) E :=
    ⟨by omega, h5, u^f, sigma 1 (u^f), size, eq⟩
  have pre6 := pre7.back h4
  have pre5 := pre6.back h3
  have pre4 := pre5.back h0
  have pre2 := pre4.back h11pow
  have pre1 := pre2.back h7pow
  have ratio7 {v : ℕ} (pv : 1 < v) (le : v ≤ u) :
      Ratio (18*7^i*11^k*19^l*r^c*s^d*t^e) (13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) v 1 :=
    (start ab v).remove hu pv le
  have sz7 {v : ℕ} (le : v ≤ u) : 18*7^i*11^k*19^l*r^c*s^d*t^e*v^1 < limit :=
    peel (k := 0) hu.pos hf le (by simpa only [pow_zero,mul_one] using size)
  have ratio6 {v : ℕ} (pv : 1 < v) (le : v ≤ t) :
      Ratio (18*7^i*11^k*19^l*r^c*s^d) (13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)*sigma 1 (s^d)) v 2 :=
    (ratio7 pv (le.trans tu.le)).remove ht pv le
  have sz6 {v : ℕ} (le : v ≤ t) : 18*7^i*11^k*19^l*r^c*s^d*v^2 < limit :=
    peel (k := 1) ht.pos he le (sz7 (le.trans tu.le))
  have ratio5 {v : ℕ} (pv : 1 < v) (le : v ≤ s) :
      Ratio (18*7^i*11^k*19^l*r^c) (13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)*sigma 1 (r^c)) v 3 :=
    (ratio6 pv (le.trans st.le)).remove hs pv le
  have sz5 {v : ℕ} (le : v ≤ s) : 18*7^i*11^k*19^l*r^c*v^3 < limit :=
    peel (k := 2) hs.pos hd le (sz6 (le.trans st.le))
  have ratio4 {v : ℕ} (pv : 1 < v) (le : v ≤ r) :
      Ratio (18*7^i*11^k*19^l) (13*sigma 1 (7^i)*sigma 1 (11^k)*sigma 1 (19^l)) v 4 :=
    (ratio5 pv (le.trans rs.le)).remove hr pv le
  have sz4 {v : ℕ} (le : v ≤ r) : 18*7^i*11^k*19^l*v^4 < limit :=
    peel (k := 3) hr.pos hc le (sz5 (le.trans rs.le))
  have sz2 {v : ℕ} (le : v ≤ 19) : 18*7^i*11^k*v^5 < limit :=
    peel (k := 4) (by decide : Nat.Prime 19).pos (by omega : 0 < l) le
      (sz4 (by omega : v ≤ r))
  have sz1 {v : ℕ} (le : v ≤ 11) : 18*7^i*v^6 < limit :=
    peel (k := 5) (by decide : Nat.Prime 11).pos (by omega : 0 < k) le
      (sz2 (by omega : v ≤ 19))
  have test1 := fixed_ok (b := false) (by decide : Nat.Prime 7) (by decide) (by decide : 1 ≤ 18)
    (by decide : 1 ≤ 1) hi (by simp) (sz1 (by decide : 7 ≤ 11)) h7pow cert
  have test2 := fixed_ok (b := false) (by decide : Nat.Prime 11) (by decide) pre1.pos
    (by decide : 1 ≤ 1) hk (by simp) (sz2 (by decide : 11 ≤ 19)) h11pow test1
  have test4 := fixed_ok (b := false) (by decide : Nat.Prime 19) (by decide) pre2.pos
    (by decide : 1 ≤ 1) hl (by simp) (sz4 (by omega : 19 ≤ r)) h0 test2
  have test5 := advance (k := 2) hr hc (by omega) first bad pre4 pre5
    (ratio4 hr.one_lt le_rfl) (sz5 rs.le) test4
  have test6 := advance (k := 1) hs hd (by omega) rs bad pre5 pre6
    (ratio5 hs.one_lt le_rfl) (sz6 st.le) test5
  have test7 := advance (k := 0) ht he (by omega) st bad pre6 pre7
    (ratio6 ht.one_lt le_rfl) (sz7 tu.le) test6
  rw [search, Bool.or_eq_true] at test7
  exact terminal_ok hu (by omega) hf size pre7 eq bad (test7.resolve_left (pre7.open_branch bad))

set_option maxRecDepth 90000 in
set_option maxHeartbeats 550000000 in
lemma checked : fixed 18 13 7 6 1 false (fun A B =>
      fixed A B 11 5 1 false (fun A B =>
      fixed A B 19 4 1 false (fun A B =>
      search 3 29 A B))) = true := by
  decide +kernel

end Core13167

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨vInit, i0⟩, startXs, h3, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v0, i⟩, xs0, hi, hx0, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain ⟨⟨v1, k⟩, xs1, hk, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx0
  obtain ⟨⟨v2, l⟩, xs2, hl, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain rfl := List.forall₂_nil_left_iff.mp hx2
  obtain ⟨⟨r, c⟩, ys0, rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨s, d⟩, ys1, rfl⟩ := List.exists_cons_of_ne_nil (show ys0 ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨t, e⟩, ys2, rfl⟩ := List.exists_cons_of_ne_nil (show ys1 ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨u, f⟩, ys3, rfl⟩ := List.exists_cons_of_ne_nil (show ys2 ≠ [] by
    intro h; simp [h] at len)
  have hnil : ys3 = [] := by simpa using len
  subst ys3
  dsimp only at h3 hi hk hl
  obtain ⟨_, rfl, _, tiei⟩ := h3
  have eqi : i0 = 2 := (tiei rfl).symm
  subst i0
  obtain ⟨_, rfl, hi0, _⟩ := hi
  obtain ⟨_, rfl, hk0, _⟩ := hk
  obtain ⟨_, rfl, hl0, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hr, _, hc, rs, _, hs, _, hd, st, _, ht, _, he, tu, _, hu, _, hf, _⟩ := hy
  have cert : Core13167.Closure i k l r s t u c d e f :=
    Core13167.finish hr hs ht hu (by omega) (by omega) (by omega)
      hi0 hk0 hl0 hc hd he hf (by decide) lo Core13167.checked
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact Core13167.exclude cert hr hs ht hu (by omega) (by omega) (by omega) (by omega)
    hi0 hk0 hl0 hc hd he hf
