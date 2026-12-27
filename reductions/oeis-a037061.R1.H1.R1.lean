import OMAReductions.R_oeis_a037061_R1

/-!
# Exact small-prime sieve for A037061, even indices

The comment of M. F. Hasler on https://oeis.org/A037061 allows changing
one digit of a prefix of n+1 fours. Write j+1 for its place counted
from the units (place zero), d for the decrement, and b for the final digit.
For n ≥ 2, primality requires b in {1,3,7,9}. A leading zero is allowed.

The wheel modulus is 1111110 = 2·3·5·7·11·13·37. Its product with 9
divides 10^7 - 10, so both indices in the divisibility tests have period six.
The table below gives the exact number of surviving pairs (d,b) per position.
Even the least favorable cell has six. Summing along a row proves H1.
Distinct choices give distinct numbers by replacement_unique.

H2 counts the union of the remaining divisor classes, without counting
multiple divisors of one number more than once. The strict inequality is
open. The equivalence at the end shows that it loses no prime witnesses.
-/

-- Reduction oeis-a037061.R1.H1.R1 of step oeis-a037061.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a037061_R1_H1_R1

open scoped Classical
open Finset OMA.S_oeis_a037061 OMA.R_oeis_a037061_R1

/-- Exact number of replacements surviving the small primes. -/
def H1 : Prop := ∀ n : ℕ, Even n →
  let Q (j : ℕ) (x : ℕ × ℕ) := 10^(n+1) / 9 * 40 + x.2 - x.1 * 10^(j+1)
  let row (j : ℕ) := ((Icc 1 4) ×ˢ ({1,3,7,9} : Finset ℕ)).filter
    fun x => (Q j x).Coprime 1111110
  (∑ j ∈ range (n+1), (row j).card) =
    if n % 6 = 0 then 41 * (n / 6) + 6
    else if n % 6 = 2 then 39 * (n / 6) + 20 else 50 * (n / 6) + 39

/-- The remaining divisor classes do not cover the entire predicted count. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n →
  let Q (j : ℕ) (x : ℕ × ℕ) := 10^(n+1) / 9 * 40 + x.2 - x.1 * 10^(j+1)
  let row (j : ℕ) := ((Icc 1 4) ×ˢ ({1,3,7,9} : Finset ℕ)).filter
    fun x => (Q j x).Coprime 1111110
  (∑ j ∈ range (n+1), ((row j).filter fun x =>
    ∃ r ∈ Icc 17 (10^(n/2+1)), r ∣ Q j x).card) <
    if n % 6 = 0 then 41 * (n / 6) + 6
    else if n % 6 = 2 then 39 * (n / 6) + 20 else 50 * (n / 6) + 39

theorem power_period (n : ℕ) :
    10^(n+1) ≡ 10^(n%6+1) [MOD 9999990] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · rw [Nat.mod_eq_of_lt hn]
    have e := (show 10^7 ≡ 10^1 [MOD 9999990] by decide).mul_left (10^(n-6))
    rw [← pow_add, ← pow_add, show n-6+7=n+1 by omega] at e
    exact e.trans (by simpa only [show (n-6)%6=n%6 by omega] using ih (n-6) (by omega))

private lemma bounds {n j d : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hd : d ≤ 4) :
    4 * 10^n + d * 10^(j+1) ≤ 10^(n+1) / 9 * 40 := by
  have le := Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : j+1 ≤ n+1))
  have eq := rep_lt (n+1)
  have pos : 10^1 ≤ 10^n := Nat.pow_le_pow_right (by decide) hn
  rw [pow_succ 10 n] at le eq ⊢
  linarith only [le,eq,pos]

private lemma periodic_row (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
  let Q (j : ℕ) (x : ℕ × ℕ) := 10^(n+1) / 9 * 40 + x.2 - x.1 * 10^(j+1)
  let row (j : ℕ) := ((Icc 1 4) ×ˢ ({1,3,7,9} : Finset ℕ)).filter
    fun x => (Q j x).Coprime 1111110
  (row j).card = (((Icc 1 4) ×ˢ ({1,3,7,9} : Finset ℕ)).filter fun x =>
    (10^(n%6+6+1) / 9 * 40 + x.2 - x.1 * 10^(j%6+1)).Coprime 1111110).card := by
  intro Q row
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  have hd := (mem_Icc.mp (mem_product.mp hx).1).2
  have h := (power_period n).trans (by
    simpa only [show (n%6+6)%6=n%6 by omega] using (power_period (n%6+6)).symm)
  have hq : 10^(n+1) / 9 ≡ 10^(n%6+6+1) / 9 [MOD 1111110] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (fun a : ℕ => a / 9) (show _ % 9999990 = _ % 9999990 from h)
  have a := bounds hn hj hd
  have b := bounds (by omega) (by omega : j%6 ≤ n%6+6) hd
  have m := ((hq.mul_right 40).add_right x.2).sub (by omega : x.1 * 10^(j+1) ≤ _)
    (by omega : x.1 * 10^(j%6+1) ≤ _)
    (((power_period j).of_dvd (by decide : 1111110 ∣ 9999990)).mul_left x.1)
  unfold Q Nat.Coprime
  rw [m.gcd_eq]

private lemma table (r t : ℕ) (hr : r = 0 ∨ r = 2 ∨ r = 4) (ht : t < 6) :
    (((Icc 1 4) ×ˢ ({1,3,7,9} : Finset ℕ)).filter fun x =>
      (10^(r+6+1) / 9 * 40 + x.2 - x.1 * 10^(t+1)).Coprime 1111110).card =
    (if r = 0 then [6,8,6,7,6,8] else if r = 2 then [6,7,7,7,6,6] else
      [7,9,10,7,6,11])[t]! := by
  rcases hr with rfl | rfl | rfl <;> interval_cases t <;> decide +kernel

private lemma blocks (f : ℕ → ℕ) (m r : ℕ) :
    (∑ j ∈ range (6*m+(r+1)), f (j%6)) =
    m * (∑ j ∈ range 6, f (j%6)) + ∑ j ∈ range (r+1), f (j%6) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 6*(m+1)+(r+1)=6+(6*m+(r+1)) by omega, sum_range_add]
    simp only [show ∀ j : ℕ, (6+j)%6=j%6 by intro j; omega]
    rw [ih, Nat.succ_mul]
    omega

theorem wheel : H1 := by
  intro n hn
  by_cases hz : n = 0
  · subst n
    decide +kernel
  intro Q row
  let f (t : ℕ) := (if n%6 = 0 then [6,8,6,7,6,8] else if n%6 = 2
    then [6,7,7,7,6,6] else [7,9,10,7,6,11])[t]!
  have hr : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 4 := by obtain ⟨k,hk⟩ := hn; omega
  have e : (∑ j ∈ range (n+1), (row j).card) = ∑ j ∈ range (n+1), f (j%6) := by
    apply sum_congr rfl
    intro j hj
    exact (periodic_row n j (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))).trans
      (table _ _ hr (Nat.mod_lt _ (by decide)))
  have b := blocks f (n/6) (n%6)
  rw [show 6*(n/6)+(n%6+1)=n+1 by omega] at b
  rw [e,b]
  rcases hr with hr | hr | hr <;>
    norm_num [f, hr, sum_range_succ] <;> omega

private lemma append_ne (m b : ℕ) (hb : b < 10) (h : b ≠ 4) :
    countDigit 4 (10*m+b) = countDigit 4 m := by
  by_cases hp : 0 < 10*m+b
  · rw [cnt_step _ _ hb hp, if_neg h, add_zero]
  · have hm : m = 0 := by omega
    have hz : b = 0 := by omega
    simp [hm,hz]

private lemma rep_count (n : ℕ) : countDigit 4 (10^n / 9 * 4) = n := by
  induction n with
  | zero => exact cnt_zero
  | succ n ih =>
    rw [rep_succ, add_mul, mul_assoc, one_mul, cnt_step _ 4 (by decide) (by omega), ih, if_pos rfl]

private lemma replace_digit {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 4) (n j m : ℕ) (hj : j ≤ n)
    (he : m + d * 10^j = 10^(n+1) / 9 * 4) : countDigit 4 m = n := by
  induction j generalizing n m with
  | zero =>
    rw [pow_zero, mul_one, rep_succ] at he
    rw [show m = 10 * (10^n / 9 * 4) + (4-d) by omega,
      append_ne _ _ (by omega) (by omega), rep_count]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rep_succ, pow_succ 10 j] at he
      rw [show d * (10^j * 10) = 10 * (d * 10^j) by ring] at he
      rw [cnt_split _ (by omega), if_pos (by omega), ih n (m/10) (by omega) (by omega)]

/-- Uniqueness of the code for a replacement in a fixed row of digits. -/
theorem replacement_unique {n j k d e b c : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hk : k ≤ n)
    (hd : d ∈ Icc 1 4) (he : e ∈ Icc 1 4) (hb : b < 10) (hc : c < 10)
    (same : 10^(n+1) / 9 * 40 + b - d * 10^(j+1) =
      10^(n+1) / 9 * 40 + c - e * 10^(k+1)) :
    j = k ∧ d = e ∧ b = c := by
  obtain ⟨dl,du⟩ := mem_Icc.mp hd
  obtain ⟨el,eu⟩ := mem_Icc.mp he
  have left := bounds hn hj du
  have right := bounds hn hk eu
  have de : d * 10^j = e * 10^k ∧ b = c := by
    simp only [pow_succ 10 j, pow_succ 10 k, ← mul_assoc] at left right same
    omega
  have sep (u v a z : ℕ) (hu : u < v) (ha : a ≤ 4) (hz : 1 ≤ z) :
      a * 10^u < z * 10^v := by
    calc
      _ < 10 * 10^u := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 1 * 10^(u+1) := by ring
      _ ≤ _ := Nat.mul_le_mul hz (Nat.pow_le_pow_right (by decide) hu)
  rcases lt_trichotomy j k with l | rfl | l
  · exact False.elim ((sep _ _ _ _ l du el).ne de.1)
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) de.1, de.2⟩
  · exact False.elim ((sep _ _ _ _ l eu dl).ne de.1.symm)

private lemma size {n q : ℕ} (hn : 2 ≤ n) (ev : Even n)
    (lo : 4 * 10^n ≤ q) (hi : q ≤ 10^(n+1) / 9 * 40 + 9) :
    10^(n/2+1) < q ∧ q < (10^(n/2+1))^2 := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : n/2+1 ≤ n)
  obtain ⟨k,hk⟩ := ev
  have pos : 1 ≤ 10^n := Nat.one_le_pow _ _ (by decide)
  constructor
  · omega
  · rw [← pow_mul, show (n/2+1)*2=n+1+1 by omega, pow_succ 10 (n+1)]
    have : 10^1 ≤ 10^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at this
    omega

private lemma trial {n q : ℕ} (hn : 2 ≤ n) (ev : Even n)
    (lo : 4 * 10^n ≤ q) (hi : q ≤ 10^(n+1) / 9 * 40 + 9) :
    q.Prime ↔ q.Coprime 1111110 ∧ ¬∃ r ∈ Icc 17 (10^(n/2+1)), r ∣ q := by
  obtain ⟨large,small⟩ := size hn ev lo hi
  have big : 37 < q := by
    have t : 10^2 ≤ 10^(n/2+1) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at t
    omega
  constructor
  · intro hq
    constructor
    · apply hq.coprime_iff_not_dvd.mpr
      rw [show 1111110 = 2*3*5*7*11*13*37 by decide]
      simp only [hq.dvd_mul]
      have h (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 37) : ¬ q ∣ k :=
        fun d => (by omega : k < q).not_ge (Nat.le_of_dvd hk d)
      push Not
      repeat' first | constructor | apply h <;> decide
    · rintro ⟨r,hr,hd⟩
      rw [mem_Icc] at hr
      rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  · rintro ⟨cop,no⟩
    by_contra h
    have prime := Nat.minFac_prime (by omega : q ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0 < q) h
    have hcop := cop.of_dvd_left (Nat.minFac_dvd q)
    have lower : 17 ≤ q.minFac := by
      by_contra! lt
      exact (by decide : ∀ k : Fin 17, (k.val).Prime → ¬ (k.val).Coprime 1111110)
        ⟨q.minFac,lt⟩ prime hcop
    apply no
    refine ⟨q.minFac, mem_Icc.mpr ⟨lower,?_⟩, Nat.minFac_dvd q⟩
    by_contra! gt
    exact small.not_ge ((Nat.pow_le_pow_left gt.le 2).trans sq)

private lemma strict_iff {α : Type} (n : ℕ) (row : ℕ → Finset α) (P : ℕ → α → Prop) :
    (∑ j ∈ range (n+1), ((row j).filter (P j)).card) <
      (∑ j ∈ range (n+1), (row j).card) ↔
    ∃ j ≤ n, ∃ x ∈ row j, ¬P j x := by
  constructor
  · intro h
    by_contra! no
    apply h.not_ge
    apply sum_le_sum
    intro j hj
    apply card_le_card
    exact fun x hx => mem_filter.mpr ⟨hx,no j (Nat.le_of_lt_succ (mem_range.mp hj)) x hx⟩
  · rintro ⟨j,hj,x,hx,miss⟩
    apply sum_lt_sum (fun k _ => card_le_card (filter_subset _ _))
    refine ⟨j,mem_range.mpr (by omega),card_lt_card ⟨filter_subset _ _,?_⟩⟩
    exact fun sub => miss (mem_filter.mp (sub hx)).2

theorem main : H1 → H2 → OMA.R_oeis_a037061_R1.H1 := by
  intro h cover n ev
  by_cases hn : 2 ≤ n
  · have lt := cover n hn ev
    have eq := h n ev
    dsimp only at lt eq
    rw [← eq] at lt
    obtain ⟨j,hj,⟨d,b⟩,hx,miss⟩ := (strict_iff _ _ _).mp lt
    obtain ⟨pair,cop⟩ := mem_filter.mp hx
    obtain ⟨hd,hb⟩ := mem_product.mp pair
    obtain ⟨dl,du⟩ := mem_Icc.mp hd
    change b ∈ ({1,3,7,9} : Finset ℕ) at hb
    simp only [mem_insert,mem_singleton] at hb
    change 1 ≤ d at dl
    change d ≤ 4 at du
    let q := 10^(n+1) / 9 * 40 + b - d * 10^(j+1)
    have bd := bounds (by omega) hj du
    have lo : 4 * 10^n ≤ q := by unfold q; omega
    have hi : q ≤ 10^(n+1) / 9 * 40 + 9 := by unfold q; omega
    refine ⟨q,(trial hn ev lo hi).mpr ⟨cop,miss⟩,?_,hi⟩
    let m := 10^(n+1) / 9 * 4 - d * 10^j
    rw [pow_succ 10 j,show d * (10^j * 10) = 10 * (d * 10^j) by ring] at bd
    have em : m + d * 10^j = 10^(n+1) / 9 * 4 := by unfold m; omega
    have eqm : q = 10*m+b := by
      unfold q
      rw [pow_succ 10 j,show d * (10^j * 10) = 10 * (d * 10^j) by ring]
      omega
    rw [eqm,append_ne _ _ (by omega) (by omega)]
    exact replace_digit dl du n j m hj em
  · obtain ⟨k,hk⟩ := ev
    have hz : n = 0 := by omega
    rw [hz]
    exact ⟨2, by decide, by decide, by decide⟩

/-- Necessity uses the parent shape lemma, including a possible leading zero. -/
theorem equivalence : OMA.R_oeis_a037061_R1.H1 ↔ H2 := by
  refine ⟨?_, main wheel⟩
  intro h n hn ev
  obtain ⟨q,hp,hc,hi⟩ := h n ev
  have big : 10 ≤ q := by
    by_contra! small
    have := cnt_le 1 q (by simpa using small)
    omega
  have two : ¬ 2 ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have five : ¬ 5 ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have endg : q%10 ∈ ({1,3,7,9} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  rw [cnt_split _ hp.pos, if_neg (by omega : q%10 ≠ 4), add_zero] at hc
  obtain ⟨j,c,hj,hc4,he⟩ := shape n (q/10) (by omega) hc
  have hd : 4-c ≤ 4 := by omega
  have bd := bounds (by omega) hj hd
  have eq : 10^(n+1) / 9 * 40 + q%10 - (4-c) * 10^(j+1) = q := by
    rw [pow_succ 10 j,show (4-c) * (10^j * 10) = 10 * ((4-c) * 10^j) by ring]
    omega
  have lo : 4 * 10^n ≤ q := by omega
  obtain ⟨cop,miss⟩ := (trial hn ev lo hi).mp hp
  have w := wheel n ev
  dsimp only at w ⊢
  rw [← w]
  apply (strict_iff _ _ _).mpr
  refine ⟨j,hj,(4-c,q%10),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨by dsimp; omega,hd⟩,endg⟩,?_⟩,?_⟩
  · simpa only [eq] using cop
  · simpa only [eq] using miss


end OMA.R_oeis_a037061_R1_H1_R1
