import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R2.H2.R1.H1.R1.H2.R1
-- Credit: @maymeridian
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,2,true),(5,1,false),(17,1,false)] 19 4 (10^21)

-- The divisor sums start at 765 times the next prime. The five
-- remaining small excesses are tested against each deficient prefix.

-- Credit: @Cameron-Lyons
-- The coverage and residue arguments are adapted to the divisor 765 and its uncovered small sums.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean

namespace Seed765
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
  [1, 3, 5, 9, 15, 17, 45, 51, 85, 153, 255, 765]

def gaps : List ℕ := [2, 7, 11, 39, 43]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 765 := by decide +kernel

lemma seed_near : Near 765 44 1 := by
  intro m x pm dv low
  have z : ∀ i : Fin 44, ∃ j : Fin 2,
      (subsetBits seed).testBit (i.val-j.val) = true := by decide +kernel
  obtain ⟨y, hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), ?_, ?_⟩ <;>
    change ∑ i ∈ t, i = x-y.val at he <;> omega

lemma small_excess {x : ℕ} (low : x < 44) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 765, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 44, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 765 ∣ m
  large : 10000 ≤ m
  cv : ∃ U, 80*m ≤ 100*U ∧ Covered m.divisors 44 U


lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 200*p+4400 ≤ 80*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    w.large.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 765 ∧ ¬p ∣ d) ∧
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
  have yl : 44 ≤ y := by unfold y; omega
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



/-- The powers of the first three primes alone leave some large gaps.
Including one factor of the next prime gives a uniform interval. -/
def firstLayer (r : ℕ) : List ℕ :=
  seed ++ [r, 3*r, 5*r, 9*r, 15*r, 17*r, 45*r, 51*r, 85*r, 153*r, 255*r]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma initial {r : ℕ} (hr : r.Prime) (lo : 19 ≤ r) (hi : r ≤ 100) :
    Wide (765*r) ∧ smallTest r seed := by
  have cert : ∀ i : Fin 101, 19 ≤ i.val → i.val.Prime →
      (firstLayer i.val).Nodup ∧ (∀ d ∈ firstLayer i.val, d ∣ 765*i.val) ∧
      bitIntervalOk (firstLayer i.val) 44 (612*i.val) = true ∧
      smallTest i.val seed := by decide +kernel
  obtain ⟨nd, dv, ok, chk⟩ := cert ⟨r, by omega⟩ lo hr
  have cv := cover_of_bitIntervalOk nd ok
  refine ⟨⟨by omega, dvd_mul_right _ _, by omega, 612*r, by omega, ?_⟩, chk⟩
  intro x low high
  obtain ⟨t, ht, he⟩ := cv x low high
  exact ⟨t, ht.trans (sub_seed (by omega) dv), he⟩

lemma first_wide {k l r c : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hc : 1 ≤ c)
    (hr : r.Prime) (lo : 19 ≤ r) (hi : r ≤ 100) :
    Wide (3^2*5^k*17^l*r^c) := by
  obtain ⟨base, chk⟩ := initial hr lo hi
  induction c, hc using Nat.le_induction with
  | base =>
    induction l, hl using Nat.le_induction with
    | base =>
      induction k, hk using Nat.le_induction with
      | base =>
        rw [show 3^2*5^1*17^1 = (765 : ℕ) by decide, pow_one]
        exact base
      | succ k _ ih =>
        rw [pow_succ 5, ← mul_assoc, mul_right_comm _ 5 (17^1), mul_right_comm _ 5 (r^1)]
        exact ih.lift (by decide) (by decide) (ds := [1,3,9,17]) (by decide +kernel)
    | succ l _ ih =>
      rw [pow_succ 17, ← mul_assoc, mul_right_comm _ 17 (r^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,5,9,15,45]) (by decide +kernel)
  | succ c _ ih =>
    rw [pow_succ r, ← mul_assoc]
    exact ih.lift hr.pos hi chk

lemma sigma_base (i k l : ℕ) :
    sigma 1 (3^i*5^k*17^l) = sigma 1 (3^i)*sigma 1 (5^k)*sigma 1 (17^l) := by
  have cp1 := ((by decide : Nat.Coprime 3 5).pow_left i).pow_right k
  have cp2 := (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 17).pow_left i)
    ((by decide : Nat.Coprime 5 17).pow_left k)).pow_right l
  rw [isMultiplicative_sigma.map_mul_of_coprime cp2,
    isMultiplicative_sigma.map_mul_of_coprime cp1]

lemma coprime {p i k l : ℕ} (hp : p.Prime) (lo : 19 ≤ p) :
    p.Coprime (3^i*5^k*17^l) :=
  ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right i
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr (by omega)).pow_right k)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 17)).mpr (by omega)).pow_right l)

structure Factors (m r s t u c d e : ℕ) : Prop where
  cr : r.Coprime (m)
  cs : s.Coprime (m*r^c)
  ct : t.Coprime (m*r^c*s^d)
  cu : u.Coprime (m*r^c*s^d*t^e)

lemma factors {i k l r s t u c d e : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 19 ≤ r) (rs : r < s) (st : s < t) (tu : t < u) :
    Factors (3^i*5^k*17^l) r s t u c d e := by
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

/-- The only small prefix with a second factor of seventeen has a
fixed divisor sum. Its next two bases cannot leave a deficit below 12. -/
lemma small_deficit {a b : ℕ} (lo : 19 ≤ a) (ab : a < b)
    (sm : 23946*(a+1)*(b+1) < 26010*a*b) :
    23946*(a+1)*(b+1) + 12 ≤ 26010*a*b := by
  by_contra! thin
  have top : a ≤ 29 := by
    by_contra! high
    have slope := Nat.mul_le_mul_right b high
    nlinarith only [slope, ab, thin, lo]
  interval_cases a <;> omega

lemma three_sq : sigma 1 (3^2) = 13 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  decide

lemma prefix_bound {i k l : ℕ} (hi : i = 2) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    765 ≤ 3^i*5^k*17^l := by
  have h : 3^2*5^1*17^1 ≤ 3^i*5^k*17^l := by gcongr <;> omega
  exact h

set_option maxHeartbeats 7500000 in
lemma front {i k l r s t u c d e f : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (rs : r < s) (st : s < t) (tu : t < u)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hi : i = 2) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (g : Factors (3^i*5^k*17^l) r s t u c d e)
    (size : 3^i*5^k*17^l*r^c*s^d*t^e*u^f < 10^21)
    (lr : 19 ≤ r)
    (ab : 2*(3^i*5^k*17^l*r^c*s^d*t^e*u^f) < sigma 1 (3^i*5^k*17^l*r^c*s^d*t^e*u^f))
    (defi : ∀ z ∈ (3^i*5^k*17^l*r^c*s^d*t^e*u^f).properDivisors, z.Deficient) :
    Wide (3^i*5^k*17^l*r^c*s^d*t^e) := by
  let m := 3^i*5^k*17^l
  let P := m*r^c
  let Q := P*s^d
  have lm : 765 ≤ m := prefix_bound hi hk hl
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have bu := pow_lower hu.pos hf
  have oldP : m*19 ≤ P := Nat.mul_le_mul_left _ (lr.trans br)
  have oldQ : P*19 ≤ Q := Nat.mul_le_mul_left _ ((by omega : 19 ≤ s).trans bs)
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

  have ur : r ≤ 100 := by
    have deficit : 25*sigma 1 m < 24*(2*m) := by
      have v := upper (k := 5) (by decide : Nat.Prime 5) (by decide) le_rfl k
      have w := upper (k := 17) (by decide : Nat.Prime 17) (by decide) le_rfl l
      change 4*sigma 1 (5^k) ≤ 5*5^k at v
      change 16*sigma 1 (17^l) ≤ 17*17^l at w
      have vv := Nat.mul_le_mul v w
      rw [mul_mul_mul_comm 4, mul_mul_mul_comm 5] at vv
      have pos : 0 < 5^k*17^l := by positivity
      unfold m
      rw [sigma_base, hi, three_sq, mul_assoc 13, mul_assoc (3^2)]
      omega
    have z := ratioM.bound (by omega) hr.one_lt
    rw [Nat.le_div_iff_mul_le (by omega)] at z
    by_contra! large
    have a := Nat.mul_le_mul_right (2*m-sigma 1 m) large.le
    omega
  obtain ⟨_, dT⟩ := shorter (Nat.mul_pos pq (pow_pos ht.pos e)) hu hf defi
  obtain ⟨defQ, dQ⟩ := shorter pq ht he dT
  obtain ⟨defP, _⟩ := shorter pp hs hd dQ
  have sTest := (ratioP hs.one_lt le_rfl).bound defP hs.one_lt
  have tTest := (ratioQ ht.one_lt le_rfl).bound defQ ht.one_lt
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defP)] at sTest
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defQ)] at tTest


  have dvP : 18 ∣ 2*P := by
    unfold P m
    rw [hi, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 18 ∣ 2*3^2) _) _) _
  have divP (one : l = 1) : 18 ∣ sigma 1 P := by
    rw [hP]
    unfold m
    rw [sigma_base, one, pow_one, prime_divisor_sum (by decide : Nat.Prime 17)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have smallP (small : P < 1100000) (two : 2 ≤ l) :
      P = 13005*r ∧ sigma 1 P = 23946*(r+1) := by
    have ek : k = 1 := by
      by_contra! high
      have highM : 3^2*5^2*17^2 ≤ m := by unfold m; gcongr <;> omega
      omega
    have el : l = 2 := by
      by_contra! high
      have highM : 3^2*5^1*17^3 ≤ m := by unfold m; gcongr <;> omega
      omega
    have ec : c = 1 := by
      by_contra! high
      have big : 3^2*5^1*17^2*19^2 ≤ P := by
        unfold P m
        gcongr <;> omega
      omega
    have seventeen : sigma 1 (17^2) = 307 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
      decide
    have sigM : sigma 1 m = 23946 := by
      unfold m
      rw [sigma_base, hi, ek, el, three_sq, pow_one,
        prime_divisor_sum (by decide : Nat.Prime 5), seventeen]
    have em : m = 13005 := by unfold m; norm_num [hi, ek, el]
    rw [hP, sigM, show P = m*r^c from rfl, ec, pow_one, prime_divisor_sum hr, em]
    exact ⟨rfl, rfl⟩
  have sizeQ : P*s^d*t^e*u^f < 10^21 := size
  have roomS : 200*s+4400 ≤ 80*P := by
    by_cases small : P < 500000
    · have d1 : 18 ≤ 2*P-sigma 1 P := by
        by_cases one : l = 1
        · obtain ⟨x, hx⟩ := dvP
          obtain ⟨y, hy⟩ := divP one
          omega
        obtain ⟨eP, sigP⟩ := smallP (by omega) (by omega)
        omega
      have a := Nat.mul_le_mul_left s d1
      omega
    have us : s < 130000 := by
      by_contra! high
      have bot : 500000*130000*130000*130000 ≤ P*s^d*t^e*u^f := by
        gcongr <;> omega
      exact absurd (bot.trans_lt sizeQ) (by decide)
    omega
  have roomT : 200*t+4400 ≤ 80*Q := by
    by_cases small : Q < 20000000
    · have D : 12 ≤ 2*Q-sigma 1 Q := by
        by_cases one : l = 1
        · have da : 18 ∣ 2*Q := by
            unfold Q
            rw [← mul_assoc]
            exact dvd_mul_of_dvd_left dvP _
          have db : 18 ∣ sigma 1 Q := by rw [hQ]; exact dvd_mul_of_dvd_left (divP one) _
          obtain ⟨x, hx⟩ := da
          obtain ⟨y, hy⟩ := db
          omega
        obtain ⟨eP, sigP⟩ := smallP (by omega) (by omega)
        have ed : d = 1 := by
          by_contra! high
          have big : (13005*19)*19^2 ≤ Q := by unfold Q; gcongr <;> omega
          omega
        have eQ : Q = 13005*r*s := by unfold Q; rw [eP, ed, pow_one]
        have sigQ : sigma 1 Q = 23946*(r+1)*(s+1) := by
          rw [hQ, sigP, ed, pow_one, prime_divisor_sum hs]
        have defn : 2*Q = 26010*r*s := by rw [eQ]; ring
        have gap := small_deficit lr rs (by omega)
        omega
      have a := Nat.mul_le_mul_left t D
      omega
    have ut : t < 7500000 := by
      by_contra! high
      have bot : 20000000*7500000*7500000 ≤ Q*t^e*u^f := by
        gcongr <;> omega
      exact absurd (bot.trans_lt sizeQ) (by decide)
    omega
  have w3 : Wide P := by
    unfold P m
    rw [hi]
    exact first_wide hk hl hc hr lr ur
  have w4 := w3.add hs g.cs roomS d
  exact w4.add ht g.ct roomT e

def limit : ℕ := 2*10^21

/-- Constraints on the full product and each proper prefix for each remaining excess. -/
def Closure (i k l r s t u c d e f : ℕ) : Prop :=
  ∀ E ∈ gaps,
  let A := 2*(3^i*5^k*17^l)
  let B := sigma 1 (3^i)*sigma 1 (5^k)*sigma 1 (17^l)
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
    (lo : 19 ≤ r) (rs : r < s) (st : s < t) (tu : t < u)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3^i*5^k*17^l*r^c*s^d*t^e*u^f < 10^21)
    (defi : ∀ z ∈ (3^i*5^k*17^l*r^c*s^d*t^e*u^f).properDivisors, z.Deficient)
    (eq : E+2*(3^i*5^k*17^l*r^c*s^d*t^e*u^f) =
      sigma 1 (3^i*5^k*17^l*r^c*s^d*t^e*u^f))
    (bad : E ∈ gaps) : False := by
  let m := 3^i*5^k*17^l
  have g : Factors m r s t u c d e := factors hr hs ht hu lo rs st tu
  have bm : sigma 1 m = sigma 1 (3^i)*sigma 1 (5^k)*sigma 1 (17^l) :=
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
    (width : 80*T ≤ 100*U) (cv : Covered T.divisors 44 U)
    (large : 80*T < 200*u + 4400)
    (hi : E + 2*u ≤ 2*T) (low : 44 ≤ E) :
    ∃ ts ⊆ (T*u).divisors, ∑ i ∈ ts, i = E := by
  have pos := Nat.mul_pos pt hp.pos
  have sub := Nat.divisors_subset_of_dvd pos.ne' (dvd_mul_right T u)
  by_cases little : E ≤ U
  · exact widen pos (dvd_mul_right T u) cv E low little
  by_cases mid : T+44 ≤ E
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
    (lo : 19 ≤ r) (rs : r < s) (st : s < t) (tu : t < u)
    (eqi : i = 2) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3^i*5^k*17^l*r^c*s^d*t^e*u^f < 10^21)
    (hw : (3^i*5^k*17^l*r^c*s^d*t^e*u^f).Weird)
    (defi : ∀ z ∈ (3^i*5^k*17^l*r^c*s^d*t^e*u^f).properDivisors, z.Deficient) :
    False := by
  let m := 3^i*5^k*17^l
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
  by_cases small : E < 44
  · have avoid := missing hclose hr hs ht hu lo rs st tu hc hd he hf size defi eq
    exact omit_excess pn (wt.dv.trans td) below eq (small_excess small avoid)
  by_cases room : 200*u + 4400 ≤ 80*T
  · have wn := wt.add hu g.cu room f
    obtain ⟨U,width,cover⟩ := wn.cv
    exact omit_excess pn (dvd_refl n) below eq (cover E (by omega) (by omega))

  have defT : sigma 1 T < 2*T := (shorter pt hu hf defi).1
  have sizeT : T*u^f < 10^21 := size
  have lower : 20000000 ≤ T := by
    by_contra! tiny
    have one : l = 1 := by
      by_contra! high
      have h : 3^2*5^1*17^2*19^1*19^1*19^1 ≤ T := by
        unfold T m
        gcongr <;> omega
      omega
    have divT : 18 ∣ 2*T := by
      unfold T m
      rw [eqi, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 18 ∣ 2*3^2) _) _) _) _) _
    have divS : 18 ∣ sigma 1 T := by
      unfold T
      rw [isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e),
        isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
        isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c)]
      have em : 18 ∣ sigma 1 m := by
        unfold m
        rw [sigma_base, one, pow_one, prime_divisor_sum (by decide : Nat.Prime 17)]
        exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left em _) _) _
    have deficit : 18 ≤ 2*T-sigma 1 T := by
      obtain ⟨x,hx⟩ := divT
      obtain ⟨y,hy⟩ := divS
      omega
    have large : 2*T*u^f < sigma 1 T*sigma 1 (u^f) := by
      change 2*(T*u^f) < sigma 1 (T*u^f) at ab
      rwa [← mul_assoc, isMultiplicative_sigma.map_mul_of_coprime (g.cu.symm.pow_right f)] at ab
    have b := ((start large u).remove hu hu.one_lt le_rfl).bound defT hu.one_lt
    rw [zero_add, one_mul, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defT)] at b
    have a := Nat.mul_le_mul_left u deficit
    have h := wt.large
    omega
  have eqf : f = 1 := by
    by_contra! h
    have bu : 7500000^2 ≤ u^f := by gcongr <;> omega
    have bad := (Nat.mul_le_mul lower bu).trans_lt sizeT
    exact absurd bad (by decide)
  have evenT : 2 ∣ sigma 1 T := by
    have parity : k = 1 ∨ l = 1 ∨ c = 1 ∨ d = 1 ∨ e = 1 := by
      by_contra! h
      have bigT : 3^2*5^2*17^2*19^2*19^2*19^2 ≤ T := by
        unfold T m
        gcongr <;> omega
      have bu : 10^12 ≤ u^f := (by omega : 10^12 ≤ u).trans (pow_lower hu.pos hf)
      exact absurd ((Nat.mul_le_mul bigT bu).trans_lt sizeT) (by decide)
    unfold T
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e),
      isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
      isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c)]
    unfold m
    rw [sigma_base]
    rcases parity with h | h | h | h | h
    · rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (prime_sum_even (by decide : Nat.Prime 5) (by decide)) _) _) _) _) _
    · rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (prime_sum_even (by decide : Nat.Prime 17) (by decide)) _) _) _) _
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

def paired (A B : ℕ) : Bool :=
  (A == 12452157450 && B == 12452023766) ||
  (A == 59796859950 && B == 59795105656)

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B => blocked A B || terminal A B
  | k+1, L, A, B =>
    (k == 0 && paired A B) || (blocked A B || progress 2 (max L (B/(A-B)+1)) (top k L A B) fun p =>
      (Nat.gcd p (Nat.factorial (min 103 (p-1))) != 1) ||
        powers A B p (k+1) (search k (p+1)) 18 1)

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

/-- The product and sum of a pair must have square discriminant. -/
def validPair (M S : ℕ) : Prop :=
  4*M ≤ S^2 ∧ Nat.sqrt (S^2 - 4*M) ^ 2 = S^2 - 4*M

instance (M S : ℕ) : Decidable (validPair M S) := by unfold validPair; infer_instance

lemma square_pair {t u : ℕ} (le : t ≤ u) : validPair (t*u) (t+u) := by
  have h : (t+u)^2 = (u-t)^2 + 4*(t*u) := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left]
    ring
  unfold validPair
  rw [h, Nat.add_sub_cancel, sq (u-t), Nat.sqrt_eq, sq (u-t)]
  omega

/- For the two narrowest deficits the size bound forces both
remaining exponents to equal one. The sum and product then lie
on a line with only a few admissible integral parameters. -/
set_option maxHeartbeats 2000000 in
lemma pair1 {t u : ℕ} (tu : t < u) (sz : 12452157450*t*u < limit)
    (eq : 2+12452157450*t*u = 12452023766*(t+1)*(u+1)) : False := by
  have line : 66842*(t*u)+1 = 6226011883*(t+u+1) := by nlinarith only [eq]
  rw [mul_assoc] at sz
  unfold limit at sz
  let j := 30855*(t*u) - 2873995342*(t+u+1)
  have product : t*u = 2873995342+6226011883*j := by unfold j; omega
  have sum : t+u+1 = 30855+66842*j := by nlinarith only [line, product]
  have hj : j < 26 := by nlinarith only [sz, product]
  have cert : ∀ i : Fin 26, ¬validPair (2873995342+6226011883*i.val) (30855+66842*i.val-1) := by
    decide +kernel
  have h := square_pair tu.le
  apply cert ⟨j, hj⟩
  change validPair (2873995342+6226011883*j) (30855+66842*j-1)
  rw [← product, ← sum, Nat.add_sub_cancel]
  exact h

set_option maxHeartbeats 2000000 in
lemma pair2 {t u : ℕ} (tu : t < u) (sz : 59796859950*t*u < limit)
    (eq : 2+59796859950*t*u = 59795105656*(t+1)*(u+1)) : False := by
  have line : 877147*(t*u)+1 = 29897552828*(t+u+1) := by nlinarith only [eq]
  rw [mul_assoc] at sz
  unfold limit at sz
  let j := 293369*(t*u) - 9999481473*(t+u+1)
  have product : t*u = 9999481473+29897552828*j := by unfold j; omega
  have sum : t+u+1 = 293369+877147*j := by nlinarith only [line, product]
  have hj : j < 1 := by nlinarith only [sz, product]
  have cert : ∀ i : Fin 1, ¬validPair (9999481473+29897552828*i.val) (293369+877147*i.val-1) := by
    decide +kernel
  have h := square_pair tu.le
  apply cert ⟨j, hj⟩
  change validPair (9999481473+29897552828*j) (293369+877147*j-1)
  rw [← product, ← sum, Nat.add_sub_cancel]
  exact h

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

set_option maxHeartbeats 2000000 in
lemma close_pair {A B t u e f E : ℕ}
    (ht : t.Prime) (hu : u.Prime) (tu : t < u)
    (he : 0 < e) (hf : 0 < f) (bad : E ∈ gaps)
    (small : A*t^e*u^f < limit)
    (defic : B*sigma 1 (t^e) < A*t^e)
    (eq : E+A*t^e*u^f = B*sigma 1 (t^e)*sigma 1 (u^f)) :
    paired A B ≠ true := by
  intro h
  rw [paired, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h
  have low := factor_lower ht he defic
  have large : 34000 ≤ t := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have minA : 12000000000 ≤ A := by omega
  have ee : e = 1 := by
    by_contra! err
    have z : 12000000000*34000^2*34000^1 ≤ A*t^e*u^f := by gcongr <;> omega
    exact absurd (z.trans_lt small) (by decide)
  have ff : f = 1 := by
    by_contra! err
    have z : 12000000000*34000^1*34000^2 ≤ A*t^e*u^f := by gcongr <;> omega
    exact absurd (z.trans_lt small) (by decide)
  rw [ee, ff, pow_one, pow_one] at small eq
  rw [prime_divisor_sum ht, prime_divisor_sum hu] at eq
  have even : 2 ∣ E := by
    have da : 2 ∣ A := by omega
    have db : 2 ∣ B := by omega
    have x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da t) u
    have y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (t+1)) (u+1)
    rw [← eq] at y
    obtain ⟨v, hv⟩ := x
    obtain ⟨w, hw⟩ := y
    omega
  have ee2 : E = 2 := (by decide : ∀ x ∈ gaps, 2 ∣ x → x = 2) E bad even
  rw [ee2] at eq
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pair1 tu small eq
  · exact pair2 tu small eq

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 17 ≤ L) (lo : L ≤ p)
    (bad : E ∈ gaps) (before : Prefix A B E)
    (after : Prefix (A*p^e) (B*sigma 1 (p^e)) E)
    (ratio : Ratio A B p (k+2))
    (size : A*p^e*p^(k+1) < limit)
    (outside : k = 0 → paired A B ≠ true)
    (chk : search (k+1) L A B = true) :
    search k (p+1) (A*p^e) (B*sigma 1 (p^e)) = true := by
  rw [search, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at chk
  have rest := chk.resolve_left (fun h => outside h.1 h.2)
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


/-- Check a prescribed prime from its specified minimum exponent.
An exact slot needs just one test. -/
def fixed (A B p k m : ℕ) (b : Bool) (f : ℕ → ℕ → Bool) : Bool :=
  powers A B p k f (if b then 1 else 31) m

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
lemma finish {k l r s t u c d e f L : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (rs : r < s) (st : s < t) (tu : t < u)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (low : 19 ≤ L) (first : L ≤ r)
    (cert : fixed 18 13 5 5 1 false (fun A B =>
      fixed A B 17 4 1 false (fun A B =>
      search 3 L A B)) = true) :
    Closure 2 k l r s t u c d e f := by
  dsimp only [Closure]
  intro E bad size eq h0 h3 h4 h5
  have three : sigma 1 (3^2) = 13 := by
    rw [← geom_eq (by decide : Nat.Prime 3)]
    decide
  simp only [three, ← mul_assoc] at size eq h0 h3 h4 h5
  have h5pow : 13*sigma 1 (5^k) < 18*5^k := by
    have h := upper (k := 5) (by decide : Nat.Prime 5) (by decide) le_rfl k
    change 4*sigma 1 (5^k) ≤ 5*5^k at h
    have : 0 < 5^k := by positivity
    omega
  have pe : 0 < E := (by decide : ∀ x ∈ gaps, 0 < x) E bad
  change E + 18*5^k*17^l*r^c*s^d*t^e*u^f = 13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) at eq
  change 18*5^k*17^l*r^c*s^d*t^e*u^f < limit at size
  change 13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) < 18*5^k*17^l*r^c*s^d*t^e at h5
  have ab : 18*5^k*17^l*r^c*s^d*t^e*u^f < 13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) := by omega
  have pre7 : Prefix (18*5^k*17^l*r^c*s^d*t^e) (13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) E :=
    ⟨by omega, h5, u^f, sigma 1 (u^f), size, eq⟩
  have pre6 := pre7.back h4
  have pre5 := pre6.back h3
  have pre4 := pre5.back h0
  have pre1 := pre4.back h5pow
  have ratio7 {v : ℕ} (pv : 1 < v) (le : v ≤ u) :
      Ratio (18*5^k*17^l*r^c*s^d*t^e) (13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) v 1 :=
    (start ab v).remove hu pv le
  have sz7 {v : ℕ} (le : v ≤ u) : 18*5^k*17^l*r^c*s^d*t^e*v^1 < limit :=
    peel (k := 0) hu.pos hf le (by simpa only [pow_zero,mul_one] using size)
  have ratio6 {v : ℕ} (pv : 1 < v) (le : v ≤ t) :
      Ratio (18*5^k*17^l*r^c*s^d) (13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)*sigma 1 (s^d)) v 2 :=
    (ratio7 pv (le.trans tu.le)).remove ht pv le
  have sz6 {v : ℕ} (le : v ≤ t) : 18*5^k*17^l*r^c*s^d*v^2 < limit :=
    peel (k := 1) ht.pos he le (sz7 (le.trans tu.le))
  have ratio5 {v : ℕ} (pv : 1 < v) (le : v ≤ s) :
      Ratio (18*5^k*17^l*r^c) (13*sigma 1 (5^k)*sigma 1 (17^l)*sigma 1 (r^c)) v 3 :=
    (ratio6 pv (le.trans st.le)).remove hs pv le
  have sz5 {v : ℕ} (le : v ≤ s) : 18*5^k*17^l*r^c*v^3 < limit :=
    peel (k := 2) hs.pos hd le (sz6 (le.trans st.le))
  have ratio4 {v : ℕ} (pv : 1 < v) (le : v ≤ r) :
      Ratio (18*5^k*17^l) (13*sigma 1 (5^k)*sigma 1 (17^l)) v 4 :=
    (ratio5 pv (le.trans rs.le)).remove hr pv le
  have sz4 {v : ℕ} (le : v ≤ r) : 18*5^k*17^l*v^4 < limit :=
    peel (k := 3) hr.pos hc le (sz5 (le.trans rs.le))
  have sz1 {v : ℕ} (le : v ≤ 17) : 18*5^k*v^5 < limit :=
    peel (k := 4) (by decide : Nat.Prime 17).pos (by omega : 0 < l) le
      (sz4 (by omega : v ≤ r))
  have test1 := fixed_ok (b := false) (by decide : Nat.Prime 5) (by decide) (by decide : 1 ≤ 18)
    (by decide : 1 ≤ 1) (by omega : 1 ≤ k) (by simp) (sz1 (by decide : 5 ≤ 17)) h5pow cert
  have test4 := fixed_ok (b := false) (by decide : Nat.Prime 17) (by decide) pre1.pos
    (by decide : 1 ≤ 1) hl (by simp) (sz4 (by omega : 17 ≤ r)) h0 test1
  have test5 := advance (k := 2) hr hc (by omega) first bad pre4 pre5
    (ratio4 hr.one_lt le_rfl) (sz5 rs.le) (by omega) test4
  have test6 := advance (k := 1) hs hd (by omega) rs bad pre5 pre6
    (ratio5 hs.one_lt le_rfl) (sz6 st.le) (by omega) test5
  have test7 := advance (k := 0) ht he (by omega) st bad pre6 pre7
    (ratio6 ht.one_lt le_rfl) (sz7 tu.le)
    (fun _ => close_pair ht hu tu he hf bad size h5 eq) test6
  rw [search, Bool.or_eq_true] at test7
  exact terminal_ok hu (by omega) hf size pre7 eq bad (test7.resolve_left (pre7.open_branch bad))



set_option maxRecDepth 65000 in
set_option maxHeartbeats 500000000 in
lemma checked : fixed 18 13 5 5 1 false (fun A B =>
      fixed A B 17 4 1 false (fun A B =>
      search 3 19 A B)) = true := by
  decide +kernel

end Seed765

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨v0, i⟩, xs0, hi, hx0, rfl⟩ := List.forall₂_cons_left_iff.mp hx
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
  dsimp only at hi hk hl
  obtain ⟨_, rfl, _, tiei⟩ := hi
  have eqi : i = 2 := (tiei rfl).symm
  subst i
  obtain ⟨_, rfl, hk0, _⟩ := hk
  obtain ⟨_, rfl, hl0, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hr, _, hc, rs, _, hs, _, hd, st, _, ht, _, he, tu, _, hu, _, hf, _⟩ := hy
  have cert : Seed765.Closure 2 k l r s t u c d e f :=
    Seed765.finish hr hs ht hu (by omega) (by omega) (by omega)
      hk0 hl0 hc hd he hf (by decide) lo Seed765.checked
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact Seed765.exclude cert hr hs ht hu (by omega) (by omega) (by omega) (by omega)
    (by decide) hk0 hl0 hc hd he hf
