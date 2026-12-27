import OMAReductions.R_oeis_a141406_R2_H2_R1

/-!
Source: justinehler's reduction oeis-a141406.R2.H2.R1 supplies one_prime_divisor_bound.

For the lower estimate, move each divisor of an odd product n to its complement
by reversing one prime-power exponent per step. At any fixed step the map is
injective. Since no factor exceeds 4095, some point d on the path satisfies
n ≤ 4096 d² and d² < 4096 n. Multiplying d by the largest allowed power of two
gives a strict divisor of B = 4096 n worth at least half its integer square root.
The index of that step and the odd part of the divisor recover the input.

For the upper estimate remove the 2-part of k. The eleventh power of the
divisor count of the remaining square is at most a constant times k².
For each odd prime p the worst exponent maximizes (2e+1)^11 / p^(2e).
The certificates below compare both estimates on adjacent intervals.
-/

namespace Near
def Walk (n t l : ℕ) : Prop :=
  ∃ (X : Type) (s : Finset X) (f : ℕ → X → ℕ), s.card = t ∧
    (∀ i, Set.InjOn (f i) ↑s) ∧
    ∀ x ∈ s, (∀ i, f i x ∈ n.divisors) ∧ f 0 x * f l x = n ∧
      ∀ i < l, f i x ≤ 4095 * f (i+1) x ∧ f (i+1) x ≤ 4095 * f i x

theorem start : Walk 1 1 0 := by
  refine ⟨Unit, {()}, fun _ _ => 1, by simp, fun i _ _ _ _ _ => Subsingleton.elim .., ?_⟩
  simp

theorem extend {n t l p e : ℕ} (hw : Walk n t l)
    (hp : p.Prime) (hcop : p.Coprime n) (hb : p^e ≤ 4095) :
    Walk (p^e*n) ((e+1)*t) (l+1) := by
  classical
  obtain ⟨X,s,f,hcard,hinj,h⟩ := hw
  let a (i j : ℕ) := p ^ (if i = 0 then j else e-j)
  let g (i : ℕ) (x : ℕ × X) := a i x.1 * f (i-1) x.2
  have adv (i j : ℕ) (hj : j ≤ e) : a i j ∣ p^e := by
    apply pow_dvd_pow
    split <;> omega
  have apos (i j : ℕ) : 0 < a i j := pow_pos hp.pos _
  have ale (i j : ℕ) (hj : j ≤ e) : a i j ≤ 4095 :=
    (Nat.le_of_dvd (pow_pos hp.pos _) (adv i j hj)).trans hb
  refine ⟨ℕ × X, Finset.range (e+1) ×ˢ s, g, by rw [Finset.card_product, Finset.card_range, hcard], ?_, ?_⟩
  · intro i x hx y hy he
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hy1,hy2⟩ := Finset.mem_product.mp hy
    have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
    have hy' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy1)
    have gc (z : ℕ × X) (hz : z.1 ≤ e) (hz' : z.2 ∈ s) :
        (g i z).gcd (p^e) = a i z.1 := by
      have co := (hcop.pow_left e).symm.coprime_dvd_left
        (Nat.dvd_of_mem_divisors ((h z.2 hz').1 (i-1)))
      exact (co.gcd_mul_right_cancel _).trans (Nat.gcd_eq_left (adv i z.1 hz))
    have hae := (gc x hx' hx2).symm.trans ((congrArg (fun u : ℕ => u.gcd (p^e)) he).trans (gc y hy' hy2))
    have hj : x.1 = y.1 := by
      have hf := Nat.pow_right_injective hp.one_lt hae
      split at hf <;> omega
    unfold g at he
    rw [hj] at he
    exact Prod.ext hj (hinj _ hx2 hy2 (Nat.mul_left_cancel (apos _ _) he))
  · rintro ⟨j,x⟩ hx
    obtain ⟨hj,hx⟩ := Finset.mem_product.mp hx
    have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hd,he,hr⟩ := h x hx
    refine ⟨fun i => Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (adv i j hj')
      (Nat.dvd_of_mem_divisors (hd (i-1))), mul_ne_zero (pow_pos hp.pos _).ne' (Nat.mem_divisors.mp (hd 0)).2⟩, ?_, ?_⟩
    · simp only [g,a,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,Nat.zero_sub]
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj', he]
    · intro i hi
      cases i with
      | zero =>
        change a 0 j * f 0 x ≤ 4095 * (a 1 j * f 0 x) ∧ a 1 j * f 0 x ≤ 4095 * (a 0 j * f 0 x)
        rw [← mul_assoc, ← mul_assoc 4095]
        constructor <;> apply Nat.mul_le_mul_right <;> have := ale 0 j hj' <;>
          have := ale 1 j hj' <;> have := apos 0 j <;> have := apos 1 j <;> omega
      | succ i =>
        obtain ⟨h1,h2⟩ := hr i (Nat.lt_of_succ_lt_succ hi)
        simp only [g,a,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
        rw [mul_left_comm 4095, mul_left_comm 4095]
        exact ⟨Nat.mul_le_mul_left _ h1, Nat.mul_le_mul_left _ h2⟩
end Near


open OMA.S_oeis_a141406 OMA.R_oeis_a141406_R2 OMA.R_oeis_a141406_R2_H2_R1
namespace Near

theorem cross (l n : ℕ) (f : ℕ → ℕ) (h0 : f 0 * f 0 ≤ n) (hl : n ≤ f l * f l)
    (hn : 0 < n) (_hp : ∀ i, 0 < f i) (hs : ∀ i < l, f (i+1) ≤ 4095 * f i) :
    ∃ i ≤ l, n ≤ f i * f i * 4096 ∧ f i * f i < 4096*n := by
  by_cases h : n ≤ f 0 * f 0 * 4096
  · exact ⟨0, Nat.zero_le _, h, by omega⟩
  let s := (Finset.range (l+1)).filter (fun i => n ≤ f i * f i * 4096)
  have hlm : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hne : s.Nonempty := ⟨l,hlm⟩
  obtain ⟨i,hi⟩ : ∃ i, s.min' hne = i+1 := by
    have hmin := (Finset.mem_filter.mp (s.min'_mem hne)).2
    cases he : s.min' hne with
    | zero => rw [he] at hmin; contradiction
    | succ i => exact ⟨i,rfl⟩
  have hit := s.min'_mem hne
  rw [hi] at hit
  have hil : i < l := by have := Finset.mem_range.mp (Finset.mem_filter.mp hit).1; omega
  have hi' : f i * f i * 4096 < n := by
    by_contra! hh
    have := s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩)
    omega
  refine ⟨i+1,hil,(Finset.mem_filter.mp hit).2,?_⟩
  calc f (i+1)*f (i+1) ≤ (4096*f i)*(4096*f i) := Nat.mul_self_le_mul_self (by have := hs i hil; omega)
    _ = 4096*(f i*f i*4096) := by ring
    _ < 4096*n := Nat.mul_lt_mul_of_pos_left hi' (by decide)

theorem hit {l n : ℕ} (f : ℕ → ℕ) (hn : 0 < n) (hp : ∀ i, 0 < f i)
    (he : f 0 * f l = n) (hs : ∀ i < l, f i ≤ 4095*f (i+1) ∧ f (i+1) ≤ 4095*f i) :
    ∃ i ≤ l, n ≤ f i * f i * 4096 ∧ f i * f i < 4096*n := by
  rcases le_total (f 0) (f l) with h|h
  · exact cross l n f (he ▸ Nat.mul_le_mul_left _ h) (he ▸ Nat.mul_le_mul_right _ h)
      hn hp (fun i hi => (hs i hi).2)
  · have hlo : f l * f l ≤ n := by rw [← he]; exact Nat.mul_le_mul_right _ h
    have hhi : n ≤ f 0 * f 0 := by rw [← he]; exact Nat.mul_le_mul_left _ h
    obtain ⟨i,hi,hg⟩ := cross l n (fun j => f (l-j)) (by simpa) (by simpa) hn
      (fun j => hp _) (fun j hj => by
        have hh := (hs (l-(j+1)) (by omega)).1
        rwa [show l-(j+1)+1=l-j by omega] at hh)
    exact ⟨l-i, Nat.sub_le _ _,hg⟩

theorem liftD {n d : ℕ} (hd : d ∈ n.divisors) (h1 : n ≤ d*d*4096) (h2 : d*d < 4096*n)
    (ho : Nat.Coprime 2 n) :
    ∃ b ∈ (4096*n).divisors.filter (fun z => z*z < 4096*n),
      b.gcd n = d ∧ (4096*n).sqrt + 1 ≤ 2*b + 1 := by
  let s := (Finset.range 13).filter (fun j => (2^j*d)*(2^j*d)<4096*n)
  have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by decide,by simpa⟩⟩
  let j := s.max' hne
  have hj : j ∈ s := s.max'_mem hne
  have hj' : j ≤ 12 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
  refine ⟨2^j*d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul
    (show 2^j ∣ 2^12 from pow_dvd_pow 2 hj') (Nat.dvd_of_mem_divisors hd), by omega⟩,
    (Finset.mem_filter.mp hj).2⟩, ?_, ?_⟩
  · rw [mul_comm, (ho.pow_left j).gcd_mul_right_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)]
  · have huv : 4096*n ≤ (2*(2^j*d))*(2*(2^j*d)) := by
      by_cases hjj : j = 12
      · rw [hjj]
        norm_num
        nlinarith only [h1, Nat.zero_le (d*d)]
      · by_contra! hlt
        have hmem : j+1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rw [pow_succ', mul_assoc 2 (2^j) d]; exact hlt⟩
        have : j+1 ≤ j := s.le_max' _ hmem
        omega
    exact Nat.add_le_add_right (Nat.mul_self_le_mul_self_iff.mp ((Nat.sqrt_le _).trans huv)) _

theorem density {n t l : ℕ} (hw : Walk n t l) (hn : 0 < n) (ho : Nat.Coprime 2 n) :
    t * (4096*n).sqrt ≤ (l+1) * (2*S1 (4096*n)) := by
  classical
  obtain ⟨X,s,f,hcard,hinj,h⟩ := hw
  let B := 4096*n
  let ds := B.divisors.filter (fun z => z*z < B)
  have ex : ∀ x ∈ s, ∃ z ∈ Finset.range (l+1) ×ˢ ds, z.2.gcd n = f z.1 x ∧ B.sqrt ≤ 2*z.2 := by
    intro x hx
    obtain ⟨hd,he,hs⟩ := h x hx
    obtain ⟨i,hi,h1,h2⟩ := hit (fun i => f i x) hn (fun i => Nat.pos_of_mem_divisors (hd i)) he hs
    obtain ⟨b,hb,hg,hb'⟩ := liftD (hd i) h1 h2 ho
    exact ⟨(i,b),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hb⟩,hg,Nat.le_of_succ_le_succ hb'⟩
  choose! z hz he using ex
  have inj : Set.InjOn z ↑s := by
    intro x hx y hy eq
    have hh := (he x hx).1
    rw [eq] at hh
    exact hinj _ hx hy (hh.symm.trans (he y hy).1)
  calc t * B.sqrt = ∑ _x ∈ s, B.sqrt := by simp [hcard]
    _ ≤ ∑ x ∈ s, 2*(z x).2 := Finset.sum_le_sum (fun x hx => (he x hx).2)
    _ = ∑ y ∈ s.image z, 2*y.2 := (Finset.sum_image (f := fun y : ℕ × ℕ => 2*y.2) inj).symm
    _ ≤ ∑ y ∈ Finset.range (l+1) ×ˢ ds, 2*y.2 := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hz)
    _ = (l+1)*(2*S1 B) := by rw [Finset.sum_product]; simp [ds,S1]; rw [Finset.mul_sum]
end Near

namespace Near
def optimal (p : ℕ) := if p < 4 then 5 else if p < 7 then 3 else if p < 17 then 2 else if p < 421 then 1 else 0

theorem stepUp (r e p : ℕ) (he : r ≤ e)
    (h : (2*r+3)^11 ≤ p^2*(2*r+1)^11) :
    (2*(e+1)+1)^11 ≤ p^2*(2*e+1)^11 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*r+1)^11 by positivity)
  have hle : (2*(e+1)+1)*(2*r+1) ≤ (2*r+3)*(2*e+1) := by nlinarith
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left hle 11).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem major (p e : ℕ) (hp : 3 ≤ p) (h4 : p ≠ 4) :
    (2*e+1)^11 * (p^2)^optimal p ≤ (p^2)^e * (2*optimal p+1)^11 := by
  let r := optimal p
  have ht : (2*r+3)^11 ≤ p^2*(2*r+1)^11 := by
    unfold r optimal
    split_ifs <;> norm_num <;> nlinarith
  by_cases he : r ≤ e
  · induction e, he using Nat.le_induction with
    | base => exact le_of_eq (mul_comm ..)
    | succ e he ih =>
      calc (2*(e+1)+1)^11 * (p^2)^r
        _ ≤ p^2*(2*e+1)^11 * (p^2)^r := Nat.mul_le_mul_right _ (stepUp r e p he ht)
        _ = p^2*((2*e+1)^11 * (p^2)^r) := by ring
        _ ≤ p^2*((p^2)^e * (2*r+1)^11) := Nat.mul_le_mul_left _ ih
        _ = (p^2)^(e+1) * (2*r+1)^11 := by ring
  · by_cases hp' : 17 ≤ p
    · have hp'' : p < 421 := by unfold r optimal at he; split_ifs at he <;> omega
      have hr : optimal p = 1 := by unfold optimal; split_ifs <;> omega
      have he0 : e = 0 := by unfold r at he; omega
      rw [hr,he0]
      norm_num
      nlinarith
    · have he5 : e < 5 := by unfold r optimal at he; split_ifs at he <;> omega
      have test : (List.range 17).all (fun x => (List.range 5).all (fun y =>
          decide (x < 3 ∨ x = 4 ∨ (2*y+1)^11 * (x^2)^optimal x ≤ (x^2)^y * (2*optimal x+1)^11))) = true := by
        decide +kernel
      have hh := List.all_eq_true.mp (List.all_eq_true.mp test p (List.mem_range.mpr (by omega)))
        e (List.mem_range.mpr he5)
      exact ((of_decide_eq_true hh).resolve_left (by omega)).resolve_left h4

def small := (Finset.range 421).filter (fun p => 3 ≤ p ∧ Nat.Prime p)

theorem oddBound (m : ℕ) (hm : m ≠ 0) (ho : ¬ 2 ∣ m) :
    (m*m).divisors.card ^ 11 * (∏ p ∈ small, (p^2)^optimal p) ≤
      m^2 * (∏ p ∈ small, (2*optimal p+1)^11) := by
  let s := m.primeFactors ∪ small
  have hpr {p : ℕ} (hp : p ∈ s) : p.Prime ∧ 3 ≤ p := by
    rcases Finset.mem_union.mp hp with h|h
    · have hpp := Nat.prime_of_mem_primeFactors h
      have hne : p ≠ 2 := fun he => ho (he ▸ Nat.dvd_of_mem_primeFactors h)
      exact ⟨hpp, by have := hpp.two_le; omega⟩
    · exact (Finset.mem_filter.mp h).2.symm
  have ht : (m*m).divisors.card = ∏ p ∈ s, (2*m.factorization p+1) := by
    rw [Nat.card_divisors (mul_ne_zero hm hm),Nat.primeFactors_mul hm hm,Finset.union_idempotent]
    refine (Finset.prod_congr rfl (g := fun p => 2*m.factorization p+1) ?_).trans
      (Finset.prod_subset (Finset.subset_union_left (s₂ := small)) ?_)
    · intro p _
      rw [Nat.factorization_mul hm hm,Finsupp.add_apply,two_mul]
    · intro p _ hp
      have hz : m.factorization p = 0 := by
        exact Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
      simp [hz]
  have hm' : m = ∏ p ∈ s, p ^ m.factorization p := by
    have hfac := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    refine hfac.symm.trans (Finset.prod_subset Finset.subset_union_left ?_)
    intro p _ hp
    have hz : m.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
    simp [hz]
  have hz : ∀ p ∈ s, p ∉ small → optimal p = 0 := by
    intro p hp h
    have hh : 421 ≤ p := by
      by_contra! hlt
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (hpr hp).symm⟩)
    unfold optimal; split_ifs <;> omega
  have hD : (∏ p ∈ small, (p^2)^optimal p) = ∏ p ∈ s, (p^2)^optimal p :=
    Finset.prod_subset Finset.subset_union_right (fun p hp hn => by simp [hz p hp hn])
  have hU : (∏ p ∈ small, (2*optimal p+1)^11) = ∏ p ∈ s, (2*optimal p+1)^11 :=
    Finset.prod_subset Finset.subset_union_right (fun p hp hn => by simp [hz p hp hn])
  have hsq : m^2 = ∏ p ∈ s, (p^2)^m.factorization p := by
    exact (congrArg (· ^ 2) hm').trans (by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => pow_right_comm ..)
  rw [ht, hD, hU, hsq, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  exact major p _ (hpr hp).2 (by intro he; have := (hpr hp).1; rw [he] at this; exact (by decide : ¬ Nat.Prime 4) this)
end Near

namespace Near

def K : ℕ := 977715831020180082069961443859658134908967528437393629671753800304767544919802216626168361955

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem constant :
    0 < (∏ p ∈ small, (p^2)^optimal p) ∧
    3^11*(∏ p ∈ small, (2*optimal p+1)^11) ≤ K*(∏ p ∈ small, (p^2)^optimal p) := by
  decide +kernel

def Goal (k : ℕ) := ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

theorem upper (k c : ℕ) (hk : 0 < k) (hc : 0 < c) (h : K*k^2 ≤ (2*c-1)^11) :
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k) := by
  let m := k / 2^k.factorization 2
  have hm : 0 < m := Nat.pos_of_mul_pos_left
    (show 0 < 2^k.factorization 2*m by rw [show 2^k.factorization 2*m = k from Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)]; exact hk)
  have hm' := oddBound m hm.ne' (Nat.not_dvd_ordCompl Nat.prime_two hk.ne')
  have hpow : (3 * (m*m).divisors.card)^11 ≤ (2*c-1)^11 := by
    obtain ⟨hpos,hK⟩ := constant
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_pow, mul_assoc]
    apply (Nat.mul_le_mul_left (3^11) hm').trans
    calc
      _ = m^2 * (3^11*(∏ p ∈ small, (2*optimal p+1)^11)) := by ring
      _ ≤ m^2 * (K*(∏ p ∈ small, (p^2)^optimal p)) := Nat.mul_le_mul_left _ hK
      _ = K*m^2 * (∏ p ∈ small, (p^2)^optimal p) := by ring
      _ ≤ (2*c-1)^11 * (∏ p ∈ small, (p^2)^optimal p) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left K
          (Nat.pow_le_pow_left (show m ≤ k from Nat.div_le_self ..) 2)).trans h)
  have hcard := (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp hpow
  have hup := one_prime_divisor_bound k 2 hk Nat.prime_two
  change (2-1) * _ ≤ (2+1)*k*(m*m).divisors.card at hup
  rw [show 2-1 = (1 : ℕ) by rfl,one_mul] at hup
  calc
    _ ≤ (2+1)*k*(m*m).divisors.card + k := Nat.add_le_add_right hup _
    _ = (3*(m*m).divisors.card + 1)*k := by ring
    _ ≤ (2*c)*k := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

def Cover (a z : ℕ) : Prop := ∀ k : ℕ, a ≤ k → k < z → Goal k

theorem combine {a y z : ℕ} (h : Cover a y) (g : Cover y z) : Cover a z := by
  intro k ha hz
  rcases lt_or_ge k y with h'|h'
  · exact h k ha h'
  · exact g k h' hz

theorem block {n t l : ℕ} (hw : Walk n t l) (v a z c : ℕ)
    (h : 0 < n ∧ Nat.Coprime 2 n ∧ 0 < v ∧ v ≤ a ∧ (v-1)*(v-1) ≤ 4096*n ∧
       4096*n < v*v ∧ 0 < c ∧ K*z^2 ≤ (2*c-1)^11 ∧
       2*c*v*(l+1)*(a/v+1) ≤ a/v*t*(v-1)) : Cover a z := by
  obtain ⟨hn,ho,hv,hva,hlo,hhi,hc,hK,hnorm⟩ := h
  intro k ha hz
  let B := 4096*n
  have he : B.sqrt = v-1 := le_antisymm
    (Nat.le_sub_one_of_lt (Nat.sqrt_lt'.mpr (by rw [sq]; exact hhi))) (Nat.le_sqrt.mpr hlo)
  have hev : B.sqrt+1 = v := by omega
  have hk := hv.trans_le (hva.trans ha)
  refine ⟨B,c,by unfold B; positivity,hev.trans_le (hva.trans ha),?_,
    upper k c hk hc ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left hz.le 2)).trans hK)⟩
  rw [hev]
  have hd : t * (v-1) ≤ (l+1)*(2*S1 B) := by rw [← he]; exact density hw hn ho
  let r := a/v
  let q := k/v
  have hr : 0 < r := Nat.div_pos hva hv
  have hrq : r ≤ q := Nat.div_le_div_right ha
  have rem : k < (q+1)*v := by
    have h1 := Nat.div_add_mod k v
    have h2 := Nat.mod_lt k hv
    unfold q
    nlinarith only [h1,h2]
  have bound : r*k ≤ q*(r+1)*v := calc
    _ ≤ r*((q+1)*v) := Nat.mul_le_mul_left _ rem.le
    _ = (r*q+r)*v := by ring
    _ ≤ (r*q+q)*v := Nat.mul_le_mul_right _ (Nat.add_le_add_left hrq _)
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(l+1)*r by positivity)
  calc
    _ = 2*c*(l+1)*(r*k) := by ring
    _ ≤ 2*c*(l+1)*(q*(r+1)*v) := Nat.mul_le_mul_left _ bound
    _ = q*(2*c*v*(l+1)*(r+1)) := by ring
    _ ≤ q*(r*t*(v-1)) := Nat.mul_le_mul_left _ hnorm
    _ = q*r*(t*(v-1)) := by ring
    _ ≤ q*r*((l+1)*(2*S1 B)) := Nat.mul_le_mul_left _ hd
    _ = 2*(l+1)*r*(k/v*S1 B) := by unfold q; ring
end Near

namespace Near

theorem w0 : Walk 1 1 0 := start

theorem w1 : Walk 2187 8 1 :=
  extend (p := 3) (e := 7) w0 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w2 : Walk 6834375 48 2 :=
  extend (p := 5) (e := 5) w1 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w3 : Walk 16409334375 240 3 :=
  extend (p := 7) (e := 4) w2 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w4 : Walk 21840824053125 960 4 :=
  extend (p := 11) (e := 3) w3 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w5 : Walk 47984290444715625 3840 5 :=
  extend (p := 13) (e := 3) w4 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w6 : Walk 13867459938522815625 11520 6 :=
  extend (p := 17) (e := 2) w5 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w7 : Walk 5006153037806736440625 34560 7 :=
  extend (p := 19) (e := 2) w6 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w8 : Walk 2648254956999763577090625 103680 8 :=
  extend (p := 23) (e := 2) w7 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w9 : Walk 2227182418836801168333215625 311040 9 :=
  extend (p := 29) (e := 2) w8 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w10 : Walk 2140322304502165922768220215625 933120 10 :=
  extend (p := 31) (e := 2) w9 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w11 : Walk 2930101234863465148269693475190625 2799360 11 :=
  extend (p := 37) (e := 2) w10 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w12 : Walk 4925500175805484914241354731795440625 8398080 12 :=
  extend (p := 41) (e := 2) w11 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w13 : Walk 211796507559635851312378253467203946875 16796160 13 :=
  extend (p := 43) (e := 1) w12 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w14 : Walk 9954435855302885011681777912958585503125 33592320 14 :=
  extend (p := 47) (e := 1) w13 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w15 : Walk 527585100331052905619134229386805031665625 67184640 15 :=
  extend (p := 53) (e := 1) w14 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w16 : Walk 31127520919532121431528919533821496868271875 134369280 16 :=
  extend (p := 59) (e := 1) w15 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w17 : Walk 1898778776091459407323264091563111308964584375 268738560 17 :=
  extend (p := 61) (e := 1) w16 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w18 : Walk 127218177998127780290658694134728457700627153125 537477120 18 :=
  extend (p := 67) (e := 1) w17 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w19 : Walk 9032490637867072400636767283565720496744527871875 1074954240 19 :=
  extend (p := 71) (e := 1) w18 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w20 : Walk 659371816564296285246484011700297596262350534646875 2149908480 20 :=
  extend (p := 73) (e := 1) w19 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w21 : Walk 52090373508579406534472236924323510104725692237103125 4299816960 21 :=
  extend (p := 79) (e := 1) w20 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w22 : Walk 4323501001212090742361195664718851338692232455679559375 8599633920 22 :=
  extend (p := 83) (e := 1) w21 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w23 : Walk 384791589107876076070146414159977769143608688555480784375 17199267840 23 :=
  extend (p := 89) (e := 1) w22 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w24 : Walk 37324784143463979378804202173517843606930042789881636084375 34398535680 24 :=
  extend (p := 97) (e := 1) w23 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w25 : Walk 3769803198489861917259224419525302204299934321778045244521875 68797071360 25 :=
  extend (p := 101) (e := 1) w24 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w26 : Walk 388289729444455777477700115211106127042893235143138660185753125 137594142720 26 :=
  extend (p := 103) (e := 1) w25 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w27 : Walk 41547001050556768190113912327588355593589576160315836639875584375 275188285440 27 :=
  extend (p := 107) (e := 1) w26 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w28 : Walk 4528623114510687732722416443707130759701263801474426193746438696875 550376570880 28 :=
  extend (p := 109) (e := 1) w27 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w29 : Walk 511734411939707713797633058138905775846242809566610159893347572746875 1100753141760 29 :=
  extend (p := 113) (e := 1) w28 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w30 : Walk 64990270316342879652299398383641033532472836814959490306455141738853125 2201506283520 30 :=
  extend (p := 127) (e := 1) w29 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w31 : Walk 8513725411440917234451221188256975392753941622759693230145623567789759375 4403012567040 31 :=
  extend (p := 131) (e := 1) w30 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w32 : Walk 1166380381367405661119817302791205628807290002318077972529950428787197034375 8806025134080 32 :=
  extend (p := 137) (e := 1) w31 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w33 : Walk 162126873010069386895654605087977582404213310322212838181663109601420387778125 17612050268160 33 :=
  extend (p := 139) (e := 1) w32 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w34 : Walk 24156904078500338647452536158108659778227783238009712889067803330611637778940625 35224100536320 34 :=
  extend (p := 149) (e := 1) w33 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w35 : Walk 3647692515853551135765332959874407626512395268939466646249238302922357304620034375 70448201072640 35 :=
  extend (p := 151) (e := 1) w34 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w36 : Walk 572687724989007528315157274700281997362446057223496263461130413558810096825345396875 140896402145280 36 :=
  extend (p := 157) (e := 1) w35 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w37 : Walk 93348099173208227115370635776145965570078707327429890944164257410086045782531299690625 281792804290560 37 :=
  extend (p := 163) (e := 1) w36 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w38 : Walk 15589132561925773928266896174616376250203144123680791787675430987484369645682727048334375 563585608581120 38 :=
  extend (p := 167) (e := 1) w37 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w39 : Walk 2696919933213158889590173038208633091285143933396776979267849560834795948703111779361846875 1127171217162240 39 :=
  extend (p := 173) (e := 1) w38 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w40 : Walk 482748668045155441236640973839345323340040764078023079288945071389428474817857008505770590625 2254342434324480 40 :=
  extend (p := 179) (e := 1) w39 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w41 : Walk 87377508916173134863832016264921503524547378298122177351299057921486553942032118539544476903125 4508684868648960 41 :=
  extend (p := 181) (e := 1) w40 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w42 : Walk 16689104202989068758991915106600007173188549254941335874098120063003931802928134641052995088496875 9017369737297920 42 :=
  extend (p := 191) (e := 1) w41 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w43 : Walk 3220997111176890270485439615573801384425390006203677823700937172159758837965129985723228052079896875 18034739474595840 43 :=
  extend (p := 193) (e := 1) w42 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w44 : Walk 634536430901847383285631604268038872731801831222124531269084622915472491079130607187475926259739684375 36069478949191680 44 :=
  extend (p := 197) (e := 1) w43 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w45 : Walk 126272749749467629273840689249339735673628564413202781722547839960179025724746990830307709325688197190625 72138957898383360 45 :=
  extend (p := 199) (e := 1) w44 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w46 : Walk 26643550197137669776780385431610684227135627091185786943457594231597774427921615065194926667720209607221875 144277915796766720 46 :=
  extend (p := 211) (e := 1) w45 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w47 : Walk 5941511693961700360222025951249182582651244841334430488391043513646303697426520159538468646901606742410478125 288555831593533440 47 :=
  extend (p := 223) (e := 1) w46 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w48 : Walk 1348723154529305981770399890933564446261832578982915720864766877597710939315820076215232382846664730527178534375 577111663187066880 48 :=
  extend (p := 227) (e := 1) w47 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w49 : Walk 308857602387211069825421575023786258193959660587087700078031614969875805103322797453288215671886223290723884371875 1154223326374133760 49 :=
  extend (p := 229) (e := 1) w48 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w50 : Walk 71963821356220179269323226980542198159192600916791434118181366287981062589074211806616154251549490026738665058646875 2308446652748267520 50 :=
  extend (p := 233) (e := 1) w49 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w51 : Walk 17199353304136622845368251248349585360047031619113152754245346542827473958788736621781260866120328116390540949016603125 4616893305496535040 51 :=
  extend (p := 239) (e := 1) w50 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w52 : Walk 4145044146296926105733748550852250071771334620206269813773128516821421224068085525849283868734999076050120368713001353125 9233786610993070080 52 :=
  extend (p := 241) (e := 1) w51 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w53 : Walk 1040406080720528452539170886263914768014604989671773723257055257722176727241089466988170251052484768088580212546963339634375 18467573221986140160 53 :=
  extend (p := 251) (e := 1) w52 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w54 : Walk 267384362745175812302566917769826095379753482345645846877063201234599418900959993015959754520488585398765114624569578286034375 36935146443972280320 54 :=
  extend (p := 257) (e := 1) w53 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w55 : Walk 70322087401981238635575099373464263084875165856904857728667621924699647170952478163197415438888497959875225146261799089227040625 73870292887944560640 55 :=
  extend (p := 263) (e := 1) w54 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w56 : Walk 18916641511132953192969701731461886769831419615507406729011590297744205088986216625900104753061005951206435564344423955002073928125 147740585775889121280 56 :=
  extend (p := 269) (e := 1) w55 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w57 : Walk 5126409849517030315294789169226171314624314715802507223562140970688679579115264705618928388079532612776944037937338891805562034521875 295481171551778242560 57 :=
  extend (p := 271) (e := 1) w56 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w58 : Walk 1420015528316217397336656599875649454150935176277294500926713048880764243414928323456443163498030533739213498508642873030140683562559375 590962343103556485120 58 :=
  extend (p := 277) (e := 1) w57 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w59 : Walk 399024363456857088651600504565057496616412784533919754760406366735494752399594858891260528942946579980718993080928647321469532081079184375 1181924686207112970240 59 :=
  extend (p := 281) (e := 1) w58 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w60 : Walk 112923894858290556088402942791911271542444818023099290597195001786145014929085345066226729690853882134543475041902807191975877578945409178125 2363849372414225940480 60 :=
  extend (p := 283) (e := 1) w59 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w61 : Walk 33086701193479132933902062238030002561936331680768092144978135523340489374222006104404431799420187465421238187277522507248932130631004889190625 4727698744828451880960 61 :=
  extend (p := 293) (e := 1) w60 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w62 : Walk 10157617266398093810707933107075210786514453825995804288508287605665530237886155874052160562421997551884320123494199409725422164103718500981521875 9455397489656903761920 62 :=
  extend (p := 307) (e := 1) w61 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w63 : Walk 3159018969849807175130167196300390554605995139884695133726077445361979903982594476830221934913241238636023558406696016424606293036256453805253303125 18910794979313807523840 63 :=
  extend (p := 311) (e := 1) w62 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w64 : Walk 988772937562989645815742332442022243591676478783909576856262240398299709946552071247859465627844507693075373781295853140901769720348270041044283878125 37821589958627615047680 64 :=
  extend (p := 313) (e := 1) w63 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w65 : Walk 313441021207467717723590319384121051218561443774499335863435130206261008053057006585571450604026708938704893488670785445665861001350401603011037989365625 75643179917255230095360 65 :=
  extend (p := 317) (e := 1) w64 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w66 : Walk 103748978019671814566508395716144067953343837889359280170797028098272393665561869179824150149932840658711319744750029982515399991446982930596653574480021875 151286359834510460190720 66 :=
  extend (p := 331) (e := 1) w65 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w67 : Walk 34963405592629401508913329356340550900276873368714077417558598469117796665294349913600738600527367301985714753980760104107689797117633247611072254599767371875 302572719669020920381440 67 :=
  extend (p := 337) (e := 1) w66 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w68 : Walk 12132301740642402323592925286650171162396075058943784863892833668783875442857139420019456294382996453789043019631323756125368359599818736921042072346119278040625 605145439338041840762880 68 :=
  extend (p := 347) (e := 1) w67 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w69 : Walk 4234173307484198410933930925040909735676230195571380917498598950405572529557141657586790246739665762372376013851331990887753557500336739185443683248795628036178125 1210290878676083681525760 69 :=
  extend (p := 349) (e := 1) w68 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w70 : Walk 1494663177541922039059677616539441136693709259036697463877005429493167102933671005128136957099102014117448732889520192783377005797618868932461620186824856696770878125 2420581757352167363051520 70 :=
  extend (p := 353) (e := 1) w69 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w71 : Walk 536584080737550012022424264337659368073041623994174389531844949188046989953187890841001167598577623068164095107337749209232345081345173946753721647070123554140745246875 4841163514704334726103040 71 :=
  extend (p := 359) (e := 1) w70 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w72 : Walk 196926357630680854412229705011920988082806276005862000958187096352013245312819955938647428508677987666016222904392953959788270644853678838458615844474735344369653505603125 9682327029408669452206080 72 :=
  extend (p := 367) (e := 1) w71 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w73 : Walk 73453531396243958695761679969446528554886740950186526357403786939300940501681843565115490833736889399424051143338571827001024950530422206745063709989076283449880757589965625 19364654058817338904412160 73 :=
  extend (p := 373) (e := 1) w72 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w74 : Walk 27838888399176460345693676708420234322302074820120693489456035249995056450137418711178771025986281082381715383325318722433388456251030016356379146085859911427504807126596971875 38729308117634677808824320 74 :=
  extend (p := 379) (e := 1) w73 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w75 : Walk 10662294256884584312400678179324949745441694656106225606461661500748106620402631366381469302952745654552196991813597070691987778744144496264493212950884346076734341129486640228125 77458616235269355617648640 75 :=
  extend (p := 383) (e := 1) w74 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w76 : Walk 4147632465928103297523863811757405450976819221225321760913586323791013475336623601522391558848618059620804629815489260499183245931472209046887859837894010623849658699370303048740625 154917232470538711235297280 76 :=
  extend (p := 389) (e := 1) w75 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w77 : Walk 1646610088973457009116973933267689964037797230826452739082693770545032349708639569804389448862901369669459438036749236418175748634794466991614480355643922217668314503650010310350028125 309834464941077422470594560 77 :=
  extend (p := 397) (e := 1) w76 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w78 : Walk 660290645678356260655906547240343675579156689561407548372160201988557972233164467491560168994023449237453234652736443803688475202552581263637406622613212809284994115963654134450361278125 619668929882154844941189120 78 :=
  extend (p := 401) (e := 1) w77 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w79 : Walk 270058874082447710608265777821300563311875086030615687284213522613320210643364267204048109118555590738118372972969205515708586357844005736827699308648804038997562593429134540990197762753125 1239337859764309689882378240 79 :=
  extend (p := 409) (e := 1) w78 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w80 : Walk 113154668240545590744863360907124936027675661046827972972085465974981168259569627958496157720674792519271598275674097111081897683936638403730806010323848892339978726646807372674892862593559375 2478675719528619379764756480 80 :=
  extend (p := 419) (e := 1) w79 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w81 : Walk 47638115329269693703587474941899598067651453300714576621247981175467071837278813370526882400404087650613342874058794883765478924937324767970669330346340383675131043918305903896129895151888496875 4957351439057238759529512960 81 :=
  extend (p := 421) (e := 1) w80 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w82 : Walk 20532027706915237986246201699958726767157776372607982523757879886626307961867168562697086314574161777414350778719340594902921416647986974995358481379272705363981479928789844579231984810463942153125 9914702878114477519059025920 82 :=
  extend (p := 431) (e := 1) w81 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w83 : Walk 8890367997094298048044605336082128690179317169339256432787161990909191347488483987647838374210612049620413887185474477592964973408578360172990222437225081422603980809166002702807449422930886952303125 19829405756228955038118051840 83 :=
  extend (p := 433) (e := 1) w82 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w84 : Walk 3902871550724396843091581742540054494988720237339933573993564114009135001547444470577401046278458689783361696474423295663311623326365900115942707649941810744523147575223875186532470296666659372061071875 39658811512457910076236103680 84 :=
  extend (p := 439) (e := 1) w83 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w85 : Walk 1728972096970907801489570711945244141280003065141590573279148902506046805685517900465788663501357199574029231538169519978847049133580093751362619488924222159823754375824176707633884341423330101823054840625 79317623024915820152472207360 85 :=
  extend (p := 443) (e := 1) w84 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w86 : Walk 776308471539937602868817249663414619434721376248574167402337857225215015752797537309139109912109382608739124960638114470502325060977462094361816150526975749760865714745055341727614069299075215718551623440625 158635246049831640304944414720 86 :=
  extend (p := 449) (e := 1) w85 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w87 : Walk 354772971493751484511049483096180481081667668945598394502868400751923262199028474550276573229833987852193780107011618313019562552866700177123349980790827917640715631638490291169519629669677373583378091912365625 317270492099663280609888829440 87 :=
  extend (p := 457) (e := 1) w86 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w88 : Walk 163550339858619434359593811707339201778648795383920859865822332746636623873752126767677500258953468399861332629332356042302018336871548781653864341144571670032369906185344024229148549277721269221937300371600553125 634540984199326561219777658880 88 :=
  extend (p := 461) (e := 1) w87 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w89 : Walk 75723807354540798108491934820498050423514392262755358117875740061692756853547234693434682619895455869135797007380880847585834489971527085905739189949936683224987266563814283218095778315584947649756970072051056096875 1269081968398653122439555317760 89 :=
  extend (p := 463) (e := 1) w88 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w90 : Walk 35363018034570552716665733561172589547781221186706752241047970608810517450606558601833996783491177890886417202446871355822584706816703149117980201706620431066069053485301270262850728473378170552436505023647843197240625 2538163936797306244879110635520 90 :=
  extend (p := 467) (e := 1) w89 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w91 : Walk 16938885638559294751282886375801670393387204948432534323461977921620237858840541570278484459292274209734593839972051379439018074565200808427512516617471186480647076619459308455905498938748143694617085906327316891478259375 5076327873594612489758221271040 91 :=
  extend (p := 479) (e := 1) w90 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w92 : Walk 8249237305978376543874765665015413481579568809886644215525983247829055837255343744725621931675337540140747200066389021786801802313252793704198595592708467816075126313676683218025977983170345979278520836381403326149912315625 10152655747189224979516442542080 92 :=
  extend (p := 487) (e := 1) w91 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w93 : Walk 4050375517235382883042509941522568019455568285654342309823257774684066416092373778660280368452590732209106875232597009697319684935807121708761510436019857697692887020015251460050755189736639875825753730663269033139606946971875 20305311494378449959032885084160 93 :=
  extend (p := 491) (e := 1) w92 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w94 : Walk 2021137383100456058638212460819761441708328574541516812601805629567349141630094515551479903857842775372344330741065907838962522782967753732671993707573908991148750622987610478565326839678583298037051111600971247536663866538965625 40610622988756899918065770168320 94 :=
  extend (p := 499) (e := 1) w93 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w95 : Walk 1016632103699529397495020867792340005179289272994382956738708231672376618239937541322394391640494916012289198362756151642998148959832780127534012834909676222547821563362768070718359400358327398912636709135288537510941924869099709375 81221245977513799836131540336640 95 :=
  extend (p := 503) (e := 1) w94 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w96 : Walk 517465740783060463324965621706301062636258239954140924980002489921239698684128208533098745345011912250255201966642881186286057820554885084914812532969025197276841175751648947995644934782388646046532084949861865593069439758371752071875 162442491955027599672263080673280 96 :=
  extend (p := 509) (e := 1) w95 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w97 : Walk 269599650947974501392307088908982853633490543016107421914581297248965883014430796645744446324751206282382960224620941098055036124509095129240617329676862127781234252566609101905731011021624484590243216258878031973989178114111682829446875 324884983910055199344526161346560 97 :=
  extend (p := 521) (e := 1) w96 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w98 : Walk 141000617445790664228176607499398032450315553997424181661326018461209156816547306645724345427844880885686288197476752194282783893118256752592842863420998892829585514092336560296697318764309605440697202103393210722396340153680410119800715625 649769967820110398689052322693120 98 :=
  extend (p := 523) (e := 1) w97 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w99 : Walk 76281334038172749347443544657174335555620714712606482278777375987514153837752092895336870876464080559156281914834922937106986086176976903152727989110760401020805763123954079120513249451491496543417186337935727000816420023141101874812187153125 1299539935640220797378104645386240 99 :=
  extend (p := 541) (e := 1) w98 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w100 : Walk 41725889718880493893051618927474361548924530947795745806491224665170242149250394813749268369425852065858486207414702846597521389138806366024542210043585939358380752428802881278920747449965848609249200926850842669446581752658182725522266372759375 2599079871280441594756209290772480 100 :=
  extend (p := 547) (e := 1) w99 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w101 : Walk 23241320573416435098429751742603219382750963737922230414215612138499824877132469911258342481770199600683176817529989485554819413750315145875670010994277368222618079102843204872358856329630977675351804916255919366881746036230607778115902369626971875 5198159742560883189512418581544960 101 :=
  extend (p := 557) (e := 1) w100 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w102 : Walk 13084863482833452960415950231085612512488792584450215723203389633975401405825580560038446817236622375184628548269384080367363329941427427128002216189778158309333978534900724343138036113582240431223066167852082603554423018397832179079253034099985165625 10396319485121766379024837163089920 102 :=
  extend (p := 563) (e := 1) w101 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w103 : Walk 7445287321732234734476675681487713519606122980552172746502728701732003399914755338661876239007638131480053643965279541729029734736672206035833261011983772078011033786358512151245542548628294805365924649507835001422466697468366509896094976402891559240625 20792638970243532758049674326179840 103 :=
  extend (p := 569) (e := 1) w102 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w104 : Walk 4251259060709106033386181814129484419695096221895290638253058088688973941351325298375931332473361373075110630704174618327275978534639829646460792037842733856544300292010710438361204795266756333863942974868973785812228484254437277150670231526051080326396875 41585277940487065516099348652359680 104 :=
  extend (p := 571) (e := 1) w103 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w105 : Walk 2452976478029154181263826906752712510164070520033582698272014517173537964159714697162912378837129512264338833916308754774838239614487181706007877005835257435226061268490179922934415166868918404639495096499397874413655835414810308915936723590531473348330996875 83170555880974131032198697304719360 105 :=
  extend (p := 577) (e := 1) w104 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w106 : Walk 1439897192603113504401866394263842243466309395259713043885672521580866784961752527234629566377395023699166895508873239052830046653703975661426623802425296114477697964603735614762501702952055103523383621645146552280815975388493651333654856747641974855470295165625 166341111761948262064397394609438720 106 :=
  extend (p := 587) (e := 1) w105 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w107 : Walk 853859035213646308110306771798458450375521471389009835024203805297454003482319248650135332861795249053605969036761830758328217665646457567225987914838200595885274893010015219554163509850568676389366487635571905502523873405376735240857330051351691089293885033215625 332682223523896524128794789218877440 107 :=
  extend (p := 593) (e := 1) w106 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w108 : Walk 511461562092974138558073756307276611774937361362016891179498079373174948085909229941431064384215354183109975453020336624238602381722228082768366760988082156935279660912999116512943942400490637157230526093707571396011800169820664409273540700759662962487037134896159375 665364447047793048257589578437754880 108 :=
  extend (p := 599) (e := 1) w107 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w109 : Walk 307388398817877457273402327540673243676737354178572151598878345703278143799631447194800069694913427864049095247265222311167400031415059077743788423353837376318103076208712469024279309382694872931495546182318250409003091902062219309973397961156557440454709318072591784375 1330728894095586096515179156875509760 109 :=
  extend (p := 601) (e := 1) w108 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w110 : Walk 186584758082451616564955212817188658911779573986393296020519155841889833286376288447243642304812450713477800815089989942878611819068940860190479572975779287425088567258688468697737540795295787869417796532667177998264876784551767121153852562422030366356008556070063213115625 2661457788191172193030358313751019520 110 :=
  extend (p := 607) (e := 1) w109 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w111 : Walk 114376456704542840954317545456936647912920878853659090460578242531078467804548664818160352732850032287361891899650163834984589045089260747296763978234152703191579291729576031311713112507516317963953109274524980112936369468930233245267311620764704614576233244870948749639878125 5322915576382344386060716627502039040 111 :=
  extend (p := 613) (e := 1) w110 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w112 : Walk 70570273786702932868813925546929911762272182252707658814176775641675414635406526192804937636168469921302287302084151086185491440820073881082103374570472217869204422997148411319326990417137568183759068422381912729681739962329953912329931270011822747193535912085375378527804803125 10645831152764688772121433255004078080 112 :=
  extend (p := 617) (e := 1) w111 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w113 : Walk 43682999473969115445795819913549615380846480814426040805975424122197081659316639713346256396788282881286115839990089522348819201867625732389821988859122302861037537835234866606663407068208154705746863353454403979672997036682241471732227456137318280512798729580847359308711173134375 21291662305529377544242866510008156160 113 :=
  extend (p := 619) (e := 1) w112 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w114 : Walk 27563972668074511846297162365449807305314129393902831748570492621106358527028799659121487786373406498091539095033746488602104916378471837137977674970106173105314686374033200828804609860039345619326270776029728911173661130146494368663035524822647835003575998365514683723796750247790625 42583324611058755088485733020016312320 114 :=
  extend (p := 631) (e := 1) w113 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w115 : Walk 17668506480235762093476481076253326482706356941491715150833685770129175815825460581496873671065353565276676559916631499193949251398600447605443689655838056960506713965755281731263754920285220541988139567435056232062316784423902890313005771411317262237292214952294912266953716908833790625 85166649222117510176971466040032624640 115 :=
  extend (p := 641) (e := 1) w114 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w116 : Walk 11360849666791595026105377332030888928380187513379172841986059950193060049575771153902489770495022342472903028026394053981709368649300087810300292448703870625605817079980646153202594413743396808498373741860741157216069692384569558471262711017476999618578894214325628587651239972380127371875 170333298444235020353942932080065249280 116 :=
  extend (p := 643) (e := 1) w115 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w117 : Walk 7350469734414161981890179133823985136661981321156324828764980787774909852075523936574910881510279455579968259133076952926165961516097156813264289214311404294766963650747478061122078585691977735098447810983899528718797090972816504330906974028307618753220544556668681696210352262129942409603125 340666596888470040707885864160130498560 117 :=
  extend (p := 647) (e := 1) w116 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w118 : Walk 4799856736572447774174286974387062294240273802715080113183532454417016133405317130583416805626212484493719273213899250260786372870011443399061580856945347004482827263938103173912717316456861461019286420572486392253374500405249177328082254040484875045853015595504649147625360027170852393470840625 681333193776940081415771728320260997120 118 :=
  extend (p := 653) (e := 1) w117 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w119 : Walk 3163105589401243083180855116121074051904340435989237794587947887460813631914103989054471674907674027281361001047959605921858219721337541199981581784726983675954183166935209991608480711545071702811709751157268532494973795767059207859206205412679532655217137277437563788285112257905591727297283971875 1362666387553880162831543456640521994240 119 :=
  extend (p := 659) (e := 1) w118 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w120 : Walk 2090812794594221677982545231756029948308769028188886182222633553611597810695222736765005777113972532032979621692701299514348283235804114733187825559704536209805715073344173804453205750331292395558540145514954499979177679002026136394935301777781171085098527740386229664056459202475596131743504705409375 2725332775107760325663086913281043988480 120 :=
  extend (p := 661) (e := 1) w119 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w121 : Walk 1407117010761911189282252940971808155211801555971120400635832381580605326597884901842848887997703514058195285399187974573156394617696169215435406601681152869199246244360628970397007469972959782210897517931564378485986577968363589793791458096446728140271309169279932563909997043266076196663378666740509375 5450665550215520651326173826562087976960 121 :=
  extend (p := 673) (e := 1) w120 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w122 : Walk 952618216285813875144085241037914121078389653392448511230458522330069806106768078547608697174445279017398208215250258786026879156180306558849770269338140492447889707432145812958774057171693772556777619639669084235012913284582150290396817131294434950963676307602514345767067998291133585141107357383324846875 10901331100431041302652347653124175953920 122 :=
  extend (p := 677) (e := 1) w121 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w123 : Walk 650638241723210876723410219628895344696540133267042333170403170751437677570922597648016740170146125568882976211015926750856358463671149379694393093957949956341908670176155590250842681048266846656279114213893984532513819773369608648341026100674099071508190918092517298158907442832844238651376325092810870415625 21802662200862082605304695306248351907840 123 :=
  extend (p := 683) (e := 1) w122 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w124 : Walk 449591025030738715815876461763566683185309232087526252220748590989243435201507514974779567457570972768098136561812005384841743698396764221368825627924943419832258891091723512863332292604352391039488867921800743311967049463398399576003649035565802458412159924401929453027805042997495368908101040639132311457196875 43605324401724165210609390612496703815680 124 :=
  extend (p := 691) (e := 1) w123 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w125 : Walk 315163308546547839786929399696260244912901771693355902806744762283459648076256767997320476787757251910436793729830215774774062332576131719179546765175385337302413482655298182517195937115651026118681696413182321061688901673842278102778557973931627523346924107005752546572491335141244253604578829488031750331495009375 87210648803448330421218781224993407631360 125 :=
  extend (p := 701) (e := 1) w124 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w126 : Walk 223450785759502418408932944384648513643247356130589335089982036458972890486066048510100218042519891604499686754449622984314810193796477388898298656509348204147411159202606411404691919414996577518145322756946265632737431286754175174869997603517523914052969191867078555519896356615142175805646390107014510985029961646875 174421297606896660842437562449986815262720 126 :=
  extend (p := 709) (e := 1) w125 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w127 : Walk 160661114961082238836022787012562281309494849057893731929697084214001508259481488878762056772571802063635274776449278925722348529339667242617876734030221358781988623466674009799973490059382539235546487062244364989938213095176251950731528276929099694204084848952429481418805480406287224404259754486943433398236542424103125 348842595213793321684875124899973630525440 127 :=
  extend (p := 719) (e := 1) w126 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w128 : Walk 116800630576706787633788566158132778512002755265088743112889780223579096504643042414860015273659700100262844762478625779000147380829938085383196385639970927834505729260272005124580727273171106024242296094251653347685080920193135168181821057327455477686369685188416232991471584255370812141896841512007876080517966342322971875 697685190427586643369750249799947261050880 128 :=
  extend (p := 727) (e := 1) w127 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w129 : Walk 85614862212726075335567018993911326649298019609310048701748208903883477737903350090092391195592560173492665210896832696007108030148344616585882950674098690102692699547779379756317673091234420715769603037086461903853164314501568078277274835021024865144108979243109098782748671259186805300010384828301773167019669328922738384375 1395370380855173286739500499599894522101760 129 :=
  extend (p := 733) (e := 1) w128 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w130 : Walk 63269383175204569672984027036500470393831236491280125990591926379969890048310575716578277093542901968211079590852759362349252834279626671656967500548158931985889904965808961639918760414422236908953736644406895346947488428416658809846906103080537375341496535660657624000451268060539049116707674388115010370427535634073903666053125 2790740761710346573479000999199789044203520 130 :=
  extend (p := 739) (e := 1) w129 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w131 : Walk 47009151699176995267027132088119849502616608713021133611009801300317628305894757757417659880502376162380832136003600206225494855869762617041126852907282086465516199389596058498459638987915722023352626326794323242781983902313577495716251234588839269878731925995868614632335292168980513493713802070369452705227658976116910423877471875 5581481523420693146958001998399578088407040 131 :=
  extend (p := 743) (e := 1) w130 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w132 : Walk 35303872926081923445537376198178006976465073143478871341868360776538538857726963075820662570257284497948004934138703754875346636758191725397886266533368846935602665741586639932343188879924707239537822371422536755329269910637496699282904677176218291678927676422897329588883804418904365633779065354847458981625971891063799728331981378125 11162963046841386293916003996799156176814080 132 :=
  extend (p := 751) (e := 1) w131 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w133 : Walk 26725031805044016048271793782020751281184060369613505605794349107839673915299311048396241565684764364946639735142998742440637404025951136126199903765760217130251217966381086428783793982103003380330131535166860323784257322352585001357158840622397246800948251052133278498785039945110604784770752473619526449090860721535296394347309903240625 22325926093682772587832007993598312353628160 133 :=
  extend (p := 757) (e := 1) w132 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w134 : Walk 20337749203638496212734835068117791724981069941275877766009499671065991849542775707829539831486105681724392838443822042997325064463748814592038126765743525236121176872416006772304467220380385572431230098261980706399819822310317186032797877713644304815521619050673424937575415398229170241210542632424459627758145009088360556098302836366115625 44651852187365545175664015987196624707256320 134 :=
  extend (p := 761) (e := 1) w133 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w135 : Walk 15639729137598003587593088167382581836510442784841150002061305247049747732298394519320916130412815269246058092763299151064942974572622838421277319482856770906577185014887909207902135292472516505199615945563463163221461443356633916059221567961792470403136125049967863776995494441238231915490907284334409453746013511988949267639594881165542915625 89303704374731090351328031974393249414512640 135 :=
  extend (p := 769) (e := 1) w134 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w136 : Walk 12089510623363256773209457153386735759622572272682208951593388955969454997066658963435068168809106203127202905706030243773200919344637454099647367960248283910784164016508353817708350581081255258519303125920557025170189695714678017113778272034465579621624224663625158699617517203077153270674471330790498507745668444767457783885406843140964673778125 178607408749462180702656063948786498829025280 136 :=
  extend (p := 773) (e := 1) w135 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w137 : Walk 9514444860586883080515842779715361042822964378600898444903997108347961082691460604223398648852766581861108686790645801849509123524229676376422478584715399437787137080992074454536471907310947888454691560099478378808939290527451599468543500091124411162218264810272999896598986038821719624020808937332122325595841066031989275917815185551939198263384375 357214817498924361405312127897572997658050560 137 :=
  extend (p := 787) (e := 1) w136 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w138 : Walk 7583012553887745815171126695433142751129902609744916060588485695353324982905094101566048723135654965743303623372144704074058771448811052072008715432018173351916348253550683340265568110126825467098389173399284267910724614550378924776429169572626155696287957053787580917589391872940910540344584723053701493499885329627495452906498702884895541015917346875 714429634997848722810624255795145995316101120 138 :=
  extend (p := 797) (e := 1) w137 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w139 : Walk 6134657156095186364473441496605412485664091211283637093016084927540839911170221128166933417016744867286332631308065065595913546102088141126255050784502702241700325737122502822274844601092601802882596841280020972739776213171256550144131198184254559958296957256514152962329818025209196627138769040950444508241407231668643821401357450633880492681877133621875 1428859269995697445621248511590291990632202240 139 :=
  extend (p := 809) (e := 1) w138 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w140 : Walk 4975206953593196141587961053746989525873577972351029682436044876235621167959049334943383001200580087369215763990840768198285885888793482453392846186231691518018964172806349788864898971486100062137786038278097008891958508881889062166890401727430448126178832335032978052449482418444658464609541692210810496183781264883270139156500892464077079565002355367340625 2857718539991394891242497023180583981264404480 140 :=
  extend (p := 811) (e := 1) w139 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w141 : Walk 4084644908900014032243716025126278400742207515300195369279992843389444978894379503988517443985676251730126142236480270690792712314699449094235526718896218736293569585874013176658082055590088151015122337426317644300297935792030920039017019818220397911592821347062074981061025065543064599444433729305075417366884418469164784247487232713007282322866933756586653125 5715437079982789782484994046361167962528808960 141 :=
  extend (p := 821) (e := 1) w140 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w142 : Walk 3361662760024711548536578288678927123810836785092060788917434110109513217630074331782549856400211555173893815060623262778522402234997646604555838489651588019969607769174312844389601531750642548285445683701859421259145201156841447192111007310395387481240891968632087709413223628941942165342768959218077068492945876400122617435681992522804993351719486481670815521875 11430874159965579564969988092722335925057617920 142 :=
  extend (p := 823) (e := 1) w141 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w143 : Walk 2780095102540436450639750244737472731391562021271134272434718009060567430980071472384168731242974956128810185055135438317838026648343053741967678430941863292514865625107156722310200466757781387432063580421437741381313081356707876827875803045696985446986217658058736535684735941134986170738469929273349735643666239782901404619309007816359729501872015320341764436590625 22861748319931159129939976185444671850115235840 143 :=
  extend (p := 827) (e := 1) w142 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w144 : Walk 2304698840006021817580352952887364894323604915633770311848381229511210400282479250606475878200426238630783643410707278365487724091476391552091205419250804669494823603213832922795156186942200770181180708169371887605108544444710829890309040724882800935551574438530692588082646095200903535542191571367606930848599312780025264429407167479762215757051900700563322717933628125 45723496639862318259879952370889343700230471680 144 :=
  extend (p := 829) (e := 1) w143 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w145 : Walk 1933642326765052304949916127472499146337504524216733291640791851559905525837000091258833261810157614211227476821583406548644200512748692512204521346751425117706157003096405822225136040844506446182010614154103013700686068789112386277969285168176669984927770953927251081401340073873558066319898728377422214981974823422441196856272613515520499020166544687772627760346313996875 91446993279724636519759904741778687400460943360 145 :=
  extend (p := 839) (e := 1) w144 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w146 : Walk 1649396904730589616122278456734041771825891359156873497769595449380599413538961077843784772324064444922177037728810645785993503037374634712910456708778965625403351923641234166358041042840363998593255053873449870686685216677112865495107800248454699497143388623699945172435343083014145030570873615305941149379624524379342340918400539328738985664202062618670051479575405839334375 182893986559449273039519809483557374800921886720 146 :=
  extend (p := 853) (e := 1) w145 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w147 : Walk 1413533147354115301016792637421073798454788894797440587588543300119173697402889643712123549881723229298305721333590723438596432103030061948964261399423573540970672598560537680568841173714191946794419581169546539178489230692285725729307384812925677469051884050510853012777089022143122291199238688317191565018338217393096386167069262204729310714221167664200234117996122804309559375 365787973118898546079039618967114749601843773440 147 :=
  extend (p := 857) (e := 1) w146 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w148 : Walk 1214224973577185043573424875544702392872663660631001464738558694802370206069082203948714129348400253967244614625554431433754335176502823214160300542104849671693807762163501867608634568220490882296406420224640477154322249164673438401475043554303156945915568399388822737975519470020942048140146033264467554350752528740669795717512496233862477903515983023548001107358669488901911503125 731575946237797092158079237934229499203687546880 148 :=
  extend (p := 859) (e := 1) w147 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w149 : Walk 1047876152197110692603865667595078165049108739124554264069376153614445487837617942007740293627669419173732102421853474327329991257321936433820339367836485266671756098747102111746251632374283631421798740653864731784180101029113177340472962587363624444325135528672554022872873302628072987544946026707235499404699432303198033704213284249823318430734293349321924955650531768922349627196875 1463151892475594184316158475868458998407375093760 149 :=
  extend (p := 863) (e := 1) w148 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w150 : Walk 918987385476866077413590190480883550748068364212234089588842886719868692833590935140788237511466080615363053823965496985068402332671338252460437625592597578871130098601208552001462681592246744756917495553439369774725948602532256527594788189117898637673143858645829878059509886404820010076917665422245532977921402129904675558595050287095050263753975267355328186105516361344900623051659375 2926303784951188368632316951736917996814750187520 150 :=
  extend (p := 877) (e := 1) w149 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w151 : Walk 809627886605119014201372957813658408209048228870978232927770583200204318386393613859034437247601617022134850418913602843845262455083449000417645548147078466985465616867664734313288622482769382130844313582580084771533560718830918000811008394612868699790039739466976122570428209922646428877764463236998314553548755276446019167122239302930739282367252210540044131958959914344857448908511909375 5852607569902376737264633903473835993629500375040 151 :=
  extend (p := 881) (e := 1) w150 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w152 : Walk 714901423872320089539812321749460374448589586093073779675221424965780413135185561037527408089632227830545072919900711311115366747838685467368781019013870286348166139694147960398633853652285364421535528893418214853264134114727700594716120412443163061914605089949339916229688109361696796699066021038269511750783550909101834924568937304487842786330283701906858968519761604366509127386216015978125 11705215139804753474529267806947671987259000750080 152 :=
  extend (p := 883) (e := 1) w151 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w153 : Walk 634117562974747919421813529391771352135898962864556442571921403944647226450909592640286810975503786085693479679951930932959330305332914009556108763865302943990823365908709240873588228189577118241902014128461956574845286959763470427513198805837085635918254714785064505695733353003825058672071560660945056922945009656373327578092647389080716551474961643591383905077028543073093595991573606172596875 23410430279609506949058535613895343974518001500160 153 :=
  extend (p := 887) (e := 1) w152 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w154 : Walk 575144629618096362915584871158336616387260359318152693412732713377795034390975000524740137554781933979723986069716401356194112586936953006667390648825829770199676792879199281472344522967946446245405126814514994613384675272505467677754471316894236671777857026310053506666030151174469328215568905519477166629111123758330608113330031181896209912187790210737385201904864888567295891564357260798545365625 46820860559219013898117071227790687949036003000320 154 :=
  extend (p := 907) (e := 1) w153 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w155 : Walk 523956757582085786616097817625244657528794187338837103698999501887171276330178225478038265312406341855528551309511641635492836566699564189073992881080330920651905558312950545421305860423799212529564070528023160092793439173252481054434323369690649607989627750968458744572753467719941558004383272928243698799120233743839183991243658406707447230003076881981757918935331913484806557215129464587474828084375 93641721118438027796234142455581375898072006000640 155 :=
  extend (p := 911) (e := 1) w154 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w156 : Walk 481516260217936837900193894397599840268961858164391298299380542234310402947433789214317165822101428165230738653441198663017916804796899489758999457712824116079101208089601551242180085729471476314669380815253284125277170600219030089025143176745706989742467903140013586262360436834626291806028227821055959196391494810588210087952922075764144004372827654541235527501570028492537226080703977955889367009540625 187283442236876055592468284911162751796144012001280 156 :=
  extend (p := 919) (e := 1) w155 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w157 : Walk 447328605742463322409280127895370251609865566234719516120124523735674364338165990180100647048732226765499356209046873557943644711656319625986110496215213603837485022315239841103985299642679001496327854777370300952382491487603478952704358011196761793470752682017072621637732845819367825087800223645760986093447698679036447171708264608384889780062356891068807805048958556469567083028973995521021221951863240625 374566884473752111184936569822325503592288024002560 157 :=
  extend (p := 929) (e := 1) w156 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w158 : Walk 419146903580688133097495479837961925758444035561932186604556678740326879384861532798754306284662096479272896767876920523793195094821971489548985534953655146795723465909379731114434225765190224402059199926395971992382394523884459778683983456491365800482095263049997046474555676532747652107268809556078043969560493662257150999890643938056641723918428406931472913330874167411984356798148633803196884968895856465625 749133768947504222369873139644651007184576048005120 158 :=
  extend (p := 937) (e := 1) w157 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w159 : Walk 394417236269427533244743246527522172138695837463778187594887834694647593501154702363627802213867032786995795858572182212889396584227475171665595388391389493134775781420726326978682606445044001162337707130738609644831833246975276651741628432558375218253651642530047220732556891617315540632939949792269439375356424536183979090897095945711299862207241130922516011444352591534677279747057864408808268755731000934153125 1498267537895008444739746279289302014369152096010240 159 :=
  extend (p := 941) (e := 1) w158 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w160 : Walk 373513122747147873982771854461563497015344958078197943652358779455831271045593503138355528696532080049285018678067856555606258565263418987567318832806645849998632665005427831648812428303456669100733808652809463333655746084885586989199322125632781331686208105475954718033731376361597816979394132453279159088462534035766228199079549860588600969510257350983622662837801904183339383920463797595141430511677257884643009375 2996535075790016889479492558578604028738304192020480 160 :=
  extend (p := 947) (e := 1) w159 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w161 : Walk 355958005978031923905581577301870012655623745048522640300697916821407201306450608490852818847795072286968622800198667297492764412696038295151654847664733495048696929750172723561318244173194205652999319646127418556973926018895964400706953985728040609096956324518584846286146001672602719581362608227975038611304794936085215473722811017140936723943275255487392397684425214686722432876201999108169783277628426764064787934375 5993070151580033778958985117157208057476608384040960 161 :=
  extend (p := 953) (e := 1) w160 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w162 : Walk 344211391780756870416697385250908302237988161461921393170774885566300763663337738410654675825817834901498658247792111276675503187077069031411650237691797289712089931068417023683794742115478796866450342097805213744593786460272397575483624504199015268996756765809471546358703183617406829835177642156451862337131736703194403363089958253575285812053147172056308448560839182602060592591287333137600180429466688680850649932540625 11986140303160067557917970234314416114953216768081920 162 :=
  extend (p := 967) (e := 1) w161 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w163 : Walk 334229261419114921174613161078631961473086504779525672768822413884878041517100943996745690226869117689355197158606140049651913594651834029500712380798735168310439323067432929996964694594129911757323282176968862546000566652924498045794599393577243826195850819600996871514300791292502031769957490533914758329354916338801765665560349464221602523503605904066675503552574846306600835406140000476609775197012154709105981084496946875 23972280606320135115835940468628832229906433536163840 163 :=
  extend (p := 971) (e := 1) w162 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w164 : Walk 326541988406475277987597058373823426359205515169596582295139498365525846562207622284820539351651127982500027623958198828509919581974841846822195996040364259439299218636881972607034506618464923786904846686898578707442553619907234590741323607524967218193346250750173943469471873092774485039248468251634718887779753263009325055252461426544505665463022968273141966970865624841549016191798780465647750367480875150796543519553517096875 47944561212640270231671880937257664459812867072327680 164 :=
  extend (p := 977) (e := 1) w163 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w165 : Walk 320990774603565198261807908381468428111099021411713440396122126893311907170650092705978590182673058806797527154350909448425250949081269535426218664107678067028831131920054979072714920005951020082527464293221302869416030208368811602698721106197042775484059364487420986430490851250197318793581244291356928666687497457538166529313169582293249069150151577812498553532360909219242682916538201197731738611233700273233002279721107306228125 95889122425280540463343761874515328919625734144655360 165 :=
  extend (p := 983) (e := 1) w164 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w166 : Walk 318101857632133111477451637206035212258099130219008019432557027751272100006114241871624782871029001277536349409961751263389423690539538109607382696130708964425571651732774484261060485725897460901784717114582311143591285936493492298274432616241269390504702830207034197552616433588945542924439013092734716308687309980420323030549351056052609827527800213612186066550569661036269498770289357386952152963732596970773905259203617340472071875 191778244850561080926687523749030657839251468289310720 166 :=
  extend (p := 991) (e := 1) w165 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w167 : Walk 317147552059236712143019282294417106621324832828350995374259356668018283706095899146009908522415914273703740361731866009599255419467919495278560548042316837532294936777576160808277304268719768519079362963238564210160512078684011821379609318392545582333188721716413094959958584288178706295665696053456512159761248050479062061457703002884451998045216812971349508350917952053160690273978489314791296504841399179861583543426006488450655659375 383556489701122161853375047498061315678502936578621440 167 :=
  extend (p := 997) (e := 1) w166 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w168 : Walk 320001880027769842552306455835066860580916756323806154332627690878030448259450762238323997699117657502167074024987452803685648718243130770736067592974697689070085591208574346255551800007138246435751077229907711288051956687392167927772025802258078492574187420211860812814598211546772314652326687317937620769199099282933373620010822329910412066027623764288091653926076213621639136486444295718624418173384971772480337795316840546846711560309375 767112979402244323706750094996122631357005873157242880 168 :=
  extend (p := 1009) (e := 1) w167 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w169 : Walk 324161904468130850505486439760922729768468674156015634338951850859444844086823622147422209669206187049695245987312289690133562151580291470755636471683368759027996703894285812756873973407231043639415841233896511534796632124328266110833062137687433512977651856674615003381187988296880354742806934253070809839198687573611507477070963020199247422885982873223836845427115204398720445260768071562966535609638976405522582186655959473955718810593396875 1534225958804488647413500189992245262714011746314485760 169 :=
  extend (p := 1013) (e := 1) w168 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w170 : Walk 330320980653025336665090682116380261634069578964979931391391936025774296124473270968223231652921104603639455661071223194246099832460317008699993564645352765449528641268277243199254578901968433468564742217340545253957768134690503166938890318303494749724227241951432688445430560074521081482920266003879155226143462637510126119135311317583033123920816547815089745490230393282296133720722664922662899786222116957227511248202422703960877467994671415625 3068451917608977294827000379984490525428023492628971520 170 :=
  extend (p := 1019) (e := 1) w169 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w171 : Walk 337257721246738868735057586440824247128385040123244509950611166682315556343087209658555919517632447800315884229953718881325267928941983665882693429502905173523968742734911065306438925058909770571404601803904696704290881265519003733444607014987868139468436014032412774902784601836086024194061591589960617485892475352897838767637152855252276819523153695319206630145525231541224352528857840886038820681732781413329288984414673580744055894822559515353125 6136903835217954589654000759968981050856046985257943040 171 :=
  extend (p := 1021) (e := 1) w170 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w172 : Walk 347712710605387773665844371620489798789364976367065089759080112849467338589722913157971153022679053682125676641082284166646351234739185159525056925817495233903211773759693308330938531735735973459118144459825742302123898584750092849181389832452492051791957530467417570924770924493004690944077500929249396627955142088837671769433904593765097400928371459874102035680036513719002307457252433953506024122866497637142496942931528461747121627562058860329071875 12273807670435909179308001519937962101712093970515886080 172 :=
  extend (p := 1031) (e := 1) w171 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w173 : Walk 359187230055365570196817235883965962149414020587178237721129756573499760763183769292184201072427462453635823970237999544145680825485578269789383804369472576622017762293763187505859503283015260583269043226999991798093987238046845913204375696923424289501092128972842350765288365001273845745232058459914626716677661777769314937825223445359345615159007718049947402857477718671729383603341764273971722918921092059168199342048268900984776641271606802719931246875 24547615340871818358616003039875924203424187941031772160 173 :=
  extend (p := 1033) (e := 1) w172 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w174 : Walk 373195532027524827434493108083440634673241167390078188992253817079866251432947936294579384914252133489327621105077281526367362377679515822311169772739882007110276455023219951818588023911052855746016535912852991478219652740330672903819346349103437836791634722002783202445134611236323525729296108739851297158628090587102318220400407159728360094150209019053895351568919349699926829563872093080656620112759014649475759116388151388123182930281199468026008565503125 49095230681743636717232006079751848406848375882063544320 174 :=
  extend (p := 1039) (e := 1) w173 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w175 : Walk 391482113096873543978783270379529225772229984592192020252874254116779697753162385173013774775050488030304674539226068321159363134185812097604417091604136225458680001319357729457698837082694445677571346172582788060652415724606875876106494320209506290794424823380919579364946207186903378490031618068104010719400867025870331813200027110555049738763569260987536223795796397835223244212501825641608794498284206367300071313091170806141218893864978241959282985212778125 98190461363487273434464012159503696813696751764127088640 175 :=
  extend (p := 1049) (e := 1) w174 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w176 : Walk 411447700864814094721701217168885216286613713806393813285770841076735462338573666816837477288578062919850212940726597805538490654029288514582242363275947172957072681386644973660041477773911862407127484827384510251745688926561826545787925530540191111624940489373346477912558463753435450793023230589577315266090311244189718735673228493193357275440511293297900571209382014124819629667339418749330843017696700892032374950058820517254421057452092132299206417458629809375 196380922726974546868928024319007393627393503528254177280 176 :=
  extend (p := 1051) (e := 1) w175 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w177 : Walk 436546010617567754499724991416187214480097150348583835896202862382416325541226660492664563403181324757961075930110920271676338583925075113971759147435779950507454114951230317053304007918120486013962261401854965377102175951082097965080988987903142769434061859225120613065224530042395013291397647655541531497321820230085291578549295431278152069242382482189072506053154316986433627077047123293040024441776199646446349822012408568806940741956669752369458008923606227746875 392761845453949093737856048638014787254787007056508354560 177 :=
  extend (p := 1061) (e := 1) w176 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w178 : Walk 464048409286474523033207665875407008992343270820544617557663642712508554050323940103702430897581748217712623713707908248791947914712354846151979973724234087389423724193157827027662160416962076632841883870171828195859613036000270136881091294141040763908407756356303211688333675435065899128755699457840647981653094904580664947997901043448675649604652578566984073934503038956578945582901092060501545981608100224172469860799190308641778008699939946768733863485793420094928125 785523690907898187475712097276029574509574014113016709120 178 :=
  extend (p := 1063) (e := 1) w177 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w179 : Walk 496067749527241265122498994820810092612814956507162196169142434059671644279796291970857898629514888844734794749953753917958592320827507330536466591911206239419293961162485717092570849485732459920507973857213684341373926335484288776325886593436772576618087891544888133294828699040085446168639842720431652692387158452996730829409756215446634269427373606488105975035983748644582892828121267412676152654339059139640370281194334439938060691300235803095776500066313166081478165625 1571047381815796374951424194552059149019148028226033418240 179 :=
  extend (p := 1069) (e := 1) w178 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w180 : Walk 539225643736111255188156407370220570670129857723285307235857825822863077332138569372322535810282684174226721893199730508820989852739500468293139185407481182248772535783621974479624513390991183933592167582791274879073457926671421899866238727065771790783861538109293400891478795856572879985311509037109206476624841238407446411568405006190491450867555110252571194864114334776661604504167817677578977935266557284789082495658241536212671971443356317965109055572082411530566766034375 3142094763631592749902848389104118298038296056452066836480 180 :=
  extend (p := 1087) (e := 1) w179 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w181 : Walk 588295177316097379410278640440910642601111674776104270194320887972743617369363179185203886569018408434081353585480905985123699929338795010907814851279561969833410836539931574157270344109571381671549054832825280893069142597998521292754066451228757023745192938077239100372603366279521012063974856359486144265997701791102524035021129861753826172896502625285555173596748739241337810514047089086238664927375813997704889002763141516008025120844701742899933979629141910979848341743503125 6284189527263185499805696778208236596076592112904133672960 181 :=
  extend (p := 1091) (e := 1) w180 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w182 : Walk 643006628806494435695434554001915332363015060530281967322392730554208773784713954849427848019937120418450919468930630241740204022767302946922241632448561233027918044338145210553896486111761520167003116932278032016124572859612383772980194631193031426953495881318422336707255479343516466185924518000918355682735488057675058770278094938896932006975877369437111804741246371990782226891853468371258860765621764699491443680020113676996771457083259004989627839734652108700974237525648915625 12568379054526370999611393556416473192153184225808267345920 182 :=
  extend (p := 1093) (e := 1) w181 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w183 : Walk 705378271800724395957891705740101119602227521401719318152664825417967024841831208469822349277871021099040658657416901375189003812975731332773699070796071672631626094638945295977624445264602387623202419274709001121688656426994784998959273510418755475367984981806309303367859260839837563405959196247007436183960830399269539470995070147969934411652537474272511649801147270073888102900363254803270970259887075875342113716982064703665458288420335128473621740188913363244968738565636860440625 25136758109052741999222787112832946384306368451616534691840 183 :=
  extend (p := 1097) (e := 1) w182 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w184 : Walk 778032233796199008741554551431331534921256956106096407922389302436017628400539822942214051253491736272241846499130842216833471205712231660049390075088067054912683582386756661463319763126856433548392268460004028237222588038975247853852078681991887289330887434932359161614748764706340832436772993460449202110908795930394302036507562373210837656052748834122580349730665438891498577499100670048007880196655444690502351429831217368143000492127629646706404779428371439659200518637897457066009375 50273516218105483998445574225665892768612736903233069383680 184 :=
  extend (p := 1103) (e := 1) w183 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w185 : Walk 862837747279984700694383997537346672227673964321660916385929736401543549896198663642915382840122335525916207767536104018468319567134864910994773593272666363898166092866913137562821617307683784805167025722144467315079850135223549869921955258329003003867954165339986310230756380059331983172381249747638165140997854686807280958486886671890818960562498457041941607851307971730671922446502643083240739138090888161767107735682820061270587545769541278197402900386063926582053375169428279886204396875 100547032436210967996891148451331785537225473806466138767360 185 :=
  extend (p := 1109) (e := 1) w184 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w186 : Walk 963789763711742910675626925249216232878311818147295243603083515560524145234053907289136482632416648782448404076337828188629112956489644105581162103685568328474251525732341974657671746532682787627371567731635369990944192601044705204702824023553496355320504802684764708527754876526273825203549855968111830462494603685163732830629852412502044778948310776515848775969911004423160537372743452323979905617247522076693859340757710008439246288624577607746499039731233405992153620064251388632890311309375 201094064872421935993782296902663571074450947612932277534720 186 :=
  extend (p := 1117) (e := 1) w185 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w187 : Walk 1082335904648287288688729037054869829522344171779412558566262787974468615097842537885700269996203896582689557777727381055830493850137870330567645042438893232876584463397420037540565371356202770505538270562626520499830328290973203944881271378450576407024926893414990767676668726339005505703586488252189585609381439938438871968797324259239796286758953002027298175414210057967209283469590896959829434008168967292127204039670908339477273582125400653499318421618175114929188515332154309434735819600428125 402188129744843871987564593805327142148901895225864555069440 187 :=
  extend (p := 1123) (e := 1) w186 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w188 : Walk 1221957236347916348929575082834948037530726569938956778621310687623175066445464225272955604825714199241856510731054213212032627556805655603210871252913510459917663859175687222383298304261152927900752707465205341644308440640508747253770955386270700763531142462665524576706958992036737215939349145236722042152991645690497486452772179088681730007750857939288819640042643155444979281037168122667647430995222764072811613360788455515269841874219577337800730498006919704755053833810002215351816740328883353125 804376259489687743975129187610654284297803790451729110138880 188 :=
  extend (p := 1129) (e := 1) w187 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w189 : Walk 1406472779036451717617940920343025191197866281999739252193128601454274501478729323289171901154397043327376843851443399407049554317883309599295712812103450539365231101911215992963176348204587020013766366292451348232599015177225568089090369649597576578824344974528018787789709799834284535546190866167467070518093384189762606907140778131072671238921237488121431405689082271917171152473780509190462193075501401447806166978267512298075587997226733515808640803205964580173066962715312549869941068118544739446875 1608752518979375487950258375221308568595607580903458220277760 189 :=
  extend (p := 1151) (e := 1) w188 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w190 : Walk 1621663114229028830413485881155508045451139823145699357778677277476778500204974909752415202031019790956465500960714239516328136128519455967987956872355278471888111460503632039886542329479888834075872620335196404512186664499341080006721196205986005795384469755630805662321535399208930069484758068691089532307361671970796285763933317185126789938476186823804010410759511859520498338802268927096602908616053115869320510525942441679681152960802423743727362846096477160939546208010755370000042051540682084582246875 3217505037958750975900516750442617137191215161806916440555520 190 :=
  extend (p := 1153) (e := 1) w189 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w191 : Walk 1885994201848360529770884079783855856859675614318448353096601673705493395738385820042058879962076016882369377617310660557489622317468127290769993842549188862805873628565724062388048729185110714030239857449833418447673090812733676047816751187561724740032138325798626985279945669279985670810773633887737126073461624502036080343454447886302456698447805276084064107713312292622339568027038762213349182720469773756019753741671059673469180893413218813954922990010202938172692239916508495310048905941813264369153115625 6435010075917501951801033500885234274382430323613832881111040 191 :=
  extend (p := 1163) (e := 1) w190 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w192 : Walk 2208499210364430180361705257426895208382680144366903021476120559909132766409649795269250948435591015769254541189870783512820347733755177057491662789625100158345678019050462877056405061875764646129410873073754933002225189341711134651993415640634779670577633979510192199762816378726863220519415925282540174632023562291884250082185158474860176793882379978294439070132288694660759634159662390551831892965670105068299131631496810877632410826186879231141214821301947640600222612942231448008067268857863332576278298396875 12870020151835003903602067001770468548764860647227665762222080 192 :=
  extend (p := 1171) (e := 1) w191 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w193 : Walk 2608237567440392043007173909021163241099945250497312468363298381252685797129796408212985370102432989623489613145237395328640830673564864104897653754547243287006245740498596657803614378075278047078834241100104575875627948612560850024004223871589674790952185729801536987919886143276425463433430207758679946240419827066715299347060672158809868793575090754365732541826232948394357127942561283241713465592456394085661274456797733646483877185726704371977774703957600163548862905884775340097527444521136595772584670406709375 25740040303670007807204134003540937097529721294455331524444160 193 :=
  extend (p := 1181) (e := 1) w192 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w194 : Walk 3095977992551745355049515430008120767185635012340309899947235178546938041193068336548813634311587958683082170803396788255096666009521493692513515006647577781676413693971834232812890266775355041882576244185824131564370375003109728978493013735576943976860244461274424404660904852069117025095481656609553096187378334728191060324961017852507314257973632725432124527147738509744101910867820243207913883658245739779679932780218909838376362219457598089537618573597671394132500269285228328695765076646589139182058003772764028125 51480080607340015614408268007081874195059442588910663048888320 194 :=
  extend (p := 1187) (e := 1) w193 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w195 : Walk 3693501745114232208574071907999688075252462569721989710637051568006497083143330525502734665733724434708917029768452368388330322549359141975168623402930560293539961536908398239745778088262998564965913459313688188956293857378709906671342165386543294164394271642300388314760459488518456610938909616335196843751542353330731934967678494298041225909762543841440524560887252042124713579665309550147041263204287167557158159806801159437183000127812914520818378958302021973200072821257277396134047736439380843044195198500907485553125 102960161214680031228816536014163748390118885177821326097776640 195 :=
  extend (p := 1193) (e := 1) w194 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w196 : Walk 4435895595882192882497460361507625378378207546236109642475098933175802996855139961128784333546203046085409352751911294434384717381780329512177516706919602912541493805826986285934679484003861276524062064635739514936508922711830597912281940629238496291437520242402766366027311845710666389737630449218571409345602366350209053896181871651947512317624815153570069997625589702591781009178036769726596557108348888236146949927968192484056783153503310339502873128920728389813287458329990152756991331463696392496078433399589890149303125 205920322429360062457633072028327496780237770355642652195553280 196 :=
  extend (p := 1201) (e := 1) w195 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w197 : Walk 5380741357805099966469419418508749583972765753584400996322295005942249035185284772849215396591544294901601544888068400148908662184099539698271327765493478332912831986468134364838766214096683728423687284403152031617985323249450515267597993983266296001513712054034555601991129268847038330751745734902127119536215670382803582376068610313812332441278900781280494907119840309243830364132958601678361623772427201430446250262625417483160877965199515441816985105380843536843517686954278055294230485065463724097743139713702536751104690625 411840644858720124915266144056654993560475540711285304391106560 197 :=
  extend (p := 1213) (e := 1) w196 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w198 : Walk 6548362232448806659193283432325148243694855922112216012524233022231717075820491568557495137651909406895249080128779242981221841878049139812796205890605563131154916527531719522008778482555664097491627425118636022479088138394581277080666758677635082233842187569760054167623204320186845648524874559375888704475574470855871959751675498751909608581036422250818362301964845656349741553149810618242566096131043904140853086569615133077006788483647810292691270873248486584338561025023356393293078500324669352226953401031575987226094408490625 823681289717440249830532288113309987120951081422570608782213120 198 :=
  extend (p := 1217) (e := 1) w197 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w199 : Walk 8008647010284890544193385637733656302038808792743240183317136986189389983728461188345816553348285204632889624997497014166034312616854097991049759804210603709402462913171292975416736084165577191232260340920091855491924793256572901869655445862747705571988995397816546247003178883588512228145921586116711885573627577856731406776299134973585451294607544412750857095303006237715733919502218386110658335568266694764263324874639307753179302315501271987961424277982899092646060133603564868997435005897070617773564009461617432377513461584034375 1647362579434880499661064576226619974241902162845141217564426240 199 :=
  extend (p := 1223) (e := 1) w198 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w200 : Walk 9842627175640130478813670948774663595205696006281442185296761356026760290002278800477008544065042516493821349121923830410056170206113686431000154799374831958855626920287519066787168647439494368024447958990792890399575570912328096397806542965316930147974475343916535337566906847930281528391337629337438907369988293185922898928071636882536519641072672083270803370127394666152636987068226396529999094413399767865279626270931709228657362545751063273204590437640982984862007904198781223997847622247499789243710167628327824391964044286778246875 3294725158869760999322129152453239948483804325690282435128852480 200 :=
  extend (p := 1229) (e := 1) w199 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w201 : Walk 12116274053213000619419628937941610885698211783732455330100313229268941916992805203387197517744067337803894080769088235234779145523725947996561190558030418141351276738873935971215004604998017567038095437517666048081877527793075886665699854390305141012156579148361255000544862329802176561449736621714387294972455588911871088580456185002402455678160459334506358948626822834033896131080986694128428885222895114242159219939516934060477213293819558889314850828736050054365131730068699686741350422986672240559007216350471551826507738517024021903125 6589450317739521998644258304906479896967608651380564870257704960 201 :=
  extend (p := 1231) (e := 1) w200 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem w202 : Walk 14987831003824481766222080996233772665608687976477047243334087464605681151320100036589963329449411296863416977911362146985421803012848997671746192720283627240851529325987058796392960696382547730426124056209352901477282501880034871805470719880807459432037688406522872435673994701965292406513324201060697083880927563483984536574024300847971837673884488196784366019451379845699929514147180540636866531020721256317550955065182447432810312844454794346082470475146493917249667950094981512499050473234513561571491926625533309609390072545558715094165625 13178900635479043997288516609812959793935217302761129740515409920 202 :=
  extend (p := 1237) (e := 1) w201 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem part0 : Cover 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611776
    252997204207977769402865526667341696556602779092721247822192517960296245324459837964039825611164659220469955306815274785774514963852972 :=
  block w106 2428542546652694103058970077178286415942222691107093269136165705560982085240771650399602403985894681388330764028251229648306562079198
    _ _ 388647457387729584262610735068782 (by decide +kernel)

theorem part1 : Cover 252997204207977769402865526667341696556602779092721247822192517960296245324459837964039825611164659220469955306815274785774514963852972
    144284847510862971991356949113030106617650803846107864932966667245601027251993405634354842115730568637302138369212586096002816273609152555 :=
  block w107 59138875608478516946540756412975384849891393436045126534977366130288939692347388680083316779871693734808973435998726624920630324550069
    _ _ 1232156383421838978254795515625471 (by decide +kernel)

theorem part2 : Cover 144284847510862971991356949113030106617650803846107864932966667245601027251993405634354842115730568637302138369212586096002816273609152555
    267129323259273180610729336292049467374971143676667977761896499191234303562630213106471716818392231910797345786235623550373583831219830514536 :=
  block w109 35483276082656545835279574583064489594986889638235587245987887033293287586771853591642679428986666162278816975444166174061470597870713757
    _ _ 4839014160347585805509742388638217 (by decide +kernel)

theorem part3 : Cover 267129323259273180610729336292049467374971143676667977761896499191234303562630213106471716818392231910797345786235623550373583831219830514536
    1088493016397222511513945698442243412558543423113163652137777030949219966921951399875109745806750438220887036861050787635517853565715298551616633 :=
  block w111 21644536646964921262005231311934427390354229293776565424418998200104486243245967562904597403366109919250506559349924383114132097586430153953
    _ _ 21935091660916254338162293794651259 (by decide +kernel)

theorem part4 : Cover 1088493016397222511513945698442243412558543423113163652137777030949219966921951399875109745806750438220887036861050787635517853565715298551616633
    27842620716554949400912158338320064202477424761023530988428065694359678829735220370723044237305108248201850292289087302901840342613771728331667724034 :=
  block w114 336008976142651880380248559301674230980405527548479763203272015032034386716540241926233617743461677255898119119858803303121051557719701388990435
    _ _ 138858667209974201375496955500053192 (by decide +kernel)

theorem part5 : Cover 27842620716554949400912158338320064202477424761023530988428065694359678829735220370723044237305108248201850292289087302901840342613771728331667724034
    3998142965922321032124142726636645699484044620139219762606146845509001377454385983842817016975124026395516662510534004191349189938578805791103950538164765 :=
  block w117 5487032352024216694633185505577650197541511881251331586658474468729152910630507483813688524655236844432418161357099799273244198810685486024950265888
    _ _ 1202918774323693646567393588136054020 (by decide +kernel)

theorem part6 : Cover 3998142965922321032124142726636645699484044620139219762606146845509001377454385983842817016975124026395516662510534004191349189938578805791103950538164765
    840856862189980789181527530279493024073100387787073074441791538659046052577299812689393829049913227029061220852200253619119932222450032459884273941913753935254 :=
  block w121 2400739735181801882465834248740920929791714076632101895432288721480708031288442503138929654130762514640838933108784908339360857694298480372458981756420942
    _ _ 11169396619294099695340520136397721264 (by decide +kernel)

theorem part7 : Cover 840856862189980789181527530279493024073100387787073074441791538659046052577299812689393829049913227029061220852200253619119932222450032459884273941913753935254
    2327211228449033882100278171554190419944278977319459221131527489333157772005219423001870647408646351906921098672284047218280656349364919814835377830311532307091684842 :=
  block w124 42912991488894196875770023214874367604430260651094701446768679714281488593182366905206103434806024230374884014827395251433361868473841474439483938551341371871
    _ _ 165700232726551827800315684327487474499 (by decide +kernel)

theorem part8 : Cover 2327211228449033882100278171554190419944278977319459221131527489333157772005219423001870647408646351906921098672284047218280656349364919814835377830311532307091684842
    97014005899844675658132894505052915052688922879636388818826893803101733412968879134671117858816642569700373465660962506896712887804344928886230417601593169180034995169697116 :=
  block w129 592181117246510997338770967590735628682554786914502337748701794736387417302426914774712625101486261505572450492955403713855016046508990122437703828057631164937550283
    _ _ 4025106867851461404056251441153541890678 (by decide +kernel)

theorem part9 : Cover 97014005899844675658132894505052915052688922879636388818826893803101733412968879134671117858816642569700373465660962506896712887804344928886230417601593169180034995169697116
    43103775544244826617588624888874902025378781724138785818074672543296582190148543610156282171850880949536397230369463534816107080854521861551200897098085568763534250038183554689193508 :=
  block w134 9127070764385651485193916996071742132352401559529694847585990187485284317881184843709344657504945542987800722456957542281907099035826749712091144705569162085353821846583325
    _ _ 150342936657796448402909144738035773425105 (by decide +kernel)

theorem part10 : Cover 43103775544244826617588624888874902025378781724138785818074672543296582190148543610156282171850880949536397230369463534816107080854521861551200897098085568763534250038183554689193508
    275822281738745169910240784000066917022589205444038199520262708441518755755929654973213963474983677454326300106975621482740290791161126213072120473983867505977890911801611605821473343410262715 :=
  block w140 4514249404044678100813932382307440760153418111159452768160348758756705441432868482862492149408495718719436477164797354149606555893486858797345791358892310352943201514840825510869561
    _ _ 9120378319121473057156905393129523344460865 (by decide +kernel)

theorem part11 : Cover 275822281738745169910240784000066917022589205444038199520262708441518755755929654973213963474983677454326300106975621482740290791161126213072120473983867505977890911801611605821473343410262715
    30133738252309485786206550098848447684461272265272906210642087599821738172301805598989411133373355175942356946891121748589300493161683896972054996534029707049339025038022076647820950702557526312054462482 :=
  block w147 76090944083789999148545316283390395647642210796509098577945820660832327246505060055957024395862288880161518117261555502908561231579825514855802646751105561332462713174051660554295182947285455
    _ _ 926827634591803748511080115626135345274941993 (by decide +kernel)

theorem part12 : Cover 30133738252309485786206550098848447684461272265272906210642087599821738172301805598989411133373355175942356946891121748589300493161683896972054996534029707049339025038022076647820950702557526312054462482
    33340017220885327883293312112125965865757735875308622580332689255439186484210263671642888125713515709519857131498674608848857658076908956035886919094910718132753366711169638642042761703243643574305129478006916013386 :=
  block w154 1534859082429303248022196722259789523400547156192812428571445342008922347408121284416185893946441028923649680965332412160676116826645050558442842450303259466397540487166725117005227605423791426577903000
    _ _ 143483282358896978074874895698068237263174847904 (by decide +kernel)

theorem part13 : Cover 33340017220885327883293312112125965865757735875308622580332689255439186484210263671642888125713515709519857131498674608848857658076908956035886919094910718132753366711169638642042761703243643574305129478006916013386
    486159189822775371585494044632225069711697434029935384541183628100574449418614044236107175055375288029793101092613825092518798281312029432701356891032301457043487848393469101929955728309195964577477017528079460393298540329446752 :=
  block w162 1187387830800863539499731137166734726680404450215368692306400425598852034299961596237078547370340556834412693575766304855560579446204410978993121280407068300088204258705096864601214158587681048637526353712383496998
    _ _ 35499463559179383501343681675566284241452302676781 (by decide +kernel)

theorem part14 : Cover 486159189822775371585494044632225069711697434029935384541183628100574449418614044236107175055375288029793101092613825092518798281312029432701356891032301457043487848393469101929955728309195964577477017528079460393298540329446752
    232376768888857907689885208428267335419181112659838968873514513015250917746977025166057500295753246156777726551597064709296150410916163678567316653062384897538534619174018163317305172887830289045085155405437683504437848292461331175564889735997 :=
  block w171 37167292425284928284141949975987685097775869934236180868479220228828936631553724283369779194698865405568683510603574294026506946353887637849675013344177907814243838581333892675901590906133187597216315428628880044233535198315946
    _ _ 16565562678121555163102576802241850843257601912033484 (by decide +kernel)

theorem part15 : Cover 232376768888857907689885208428267335419181112659838968873514513015250917746977025166057500295753246156777726551597064709296150410916163678567316653062384897538534619174018163317305172887830289045085155405437683504437848292461331175564889735997
    2703130303980689445153449336410110544303100241638729312433928434059644251062622009770408543025251637857417518152945300848115919805242612649614200763001873062934356322870990090426273565378874586210339160467171292800694808918409364578819954647222939963775307726 :=
  block w181 49088257723071969567298225085829788417977430058979830343621829315742599107136677541817801233054550599719345087967730236257578385986826466571574616192456508478698588159165087166977126870238447193093206414972596993199354090168446571983323789602
    _ _ 13811405554424583516056476435622498013355147500888205874 (by decide +kernel)

theorem part16 : Cover 2703130303980689445153449336410110544303100241638729312433928434059644251062622009770408543025251637857417518152945300848115919805242612649614200763001873062934356322870990090426273565378874586210339160467171292800694808918409364578819954647222939963775307726
    206745123808354794431587667619223163542230429082863394307936077992855331936887242372464033640519911510657203570874769143648689100004894481556046579608937689248605833020455885502554778048281676784454186937856752835681844586461979013459697538255761299607824880232182667309737329 :=
  block w191 87892162624268636947571104886555950067082188330951140581331763795137618412668192571651192002992154117100755664946170052342368512114875924388385513741840461455760149772806248414592071629184915711010932971834683185089681134053506563265141077844277025456229560
    _ _ 16217263296163059354337282008279320247939592549430022381832 (by decide +kernel)

theorem part17 : Cover 206745123808354794431587667619223163542230429082863394307936077992855331936887242372464033640519911510657203570874769143648689100004894481556046579608937689248605833020455885502554778048281676784454186937856752835681844586461979013459697538255761299607824880232182667309737329
    39916806190694396233127454260736771321349025208709150830050944848744237837379281315699159309852714021786848936883849904879448759767871873214783435965696628406400113459021713530350754428887259743653067134890878479866616209102417407777777105368960883150142418137515120832847169904606880198557696 :=
  block w202 7835187029782063684470729700178392498148759973424469827336447092645254959542398485035534528761634191068843225514824431094924173121786223202842384128487352318939711846403591477508185608552828208266620022963420408056660518910698723538520780457735419353777410887258380951395612
    _ _ 31258111341220137194809471980946629688224379663545828612789696 (by decide +kernel)

theorem allCases : Cover (2^440) (2^972) := by
  rw [show (2 : ℕ)^440 = 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611776 by decide +kernel,
      show (2 : ℕ)^972 = 39916806190694396233127454260736771321349025208709150830050944848744237837379281315699159309852714021786848936883849904879448759767871873214783435965696628406400113459021713530350754428887259743653067134890878479866616209102417407777777105368960883150142418137515120832847169904606880198557696 by decide +kernel]
  exact combine part0 (combine part1 (combine part2 (combine part3 (combine part4 (combine part5 (combine part6 (combine part7 (combine part8 (combine part9 (combine part10 (combine part11 (combine part12 (combine part13 (combine part14 (combine part15 (combine part16 (part17)))))))))))))))))

end Near

theorem OMA.solution : OMA.R_oeis_a141406_R2_H2_R1.H2 := by
  intro k hlo hhi _ _
  exact Near.allCases k hlo hhi
