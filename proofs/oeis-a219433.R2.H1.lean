-- Credit: @longvvy
import OMAReductions.R_oeis_a219433_R2

open Finset

namespace Meissel

def rough (a x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun m => m = 1 ∨ a ≤ m.minFac

lemma mem {a x m : ℕ} : m ∈ rough a x ↔
    (1 ≤ m ∧ m ≤ x) ∧ (m = 1 ∨ a ≤ m.minFac) := by simp [rough]

-- Multiplication by p gives exactly the numbers removed at this step.
lemma step {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    #(rough p x) = #(rough (p+1) x) + if p.Prime then #(rough p (x/p)) else 0 := by
  let s := rough p x
  have hkeep : s.filter (fun m => m.minFac ≠ p) = rough (p+1) x := by
    ext m
    simp only [s, mem_filter, mem]
    by_cases h : m = 1
    · subst m
      simp [show (1 : ℕ) ≠ p by omega]
    · omega
  have hd := card_filter_add_card_filter_not (s := s) (fun m => m.minFac = p)
  rw [hkeep, add_comm] at hd
  refine hd.symm.trans (congrArg (_ + ·) ?_)
  split
  next prime =>
    symm
    refine card_bij (fun q _ => p * q) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left prime.pos h) ?_
    · intro q hq
      obtain ⟨⟨h1,h2⟩, h3⟩ := mem.mp hq
      have hlo : 2 ≤ p*q := hp.trans (Nat.le_mul_of_pos_right _ h1)
      have he : (p*q).minFac = p := by
        refine le_antisymm (Nat.minFac_le_of_dvd hp (dvd_mul_right _ _)) ?_
        apply Or.resolve_left (Nat.le_minFac.mpr ?_) (by omega : p*q ≠ 1)
        intro r hr hdv
        rcases hr.dvd_mul.mp hdv with h|h
        · exact (prime.dvd_iff_eq hr.ne_one |>.mp h).le
        · exact Nat.le_minFac.mp h3 r hr h
      have hle := (Nat.le_div_iff_mul_le prime.pos).mp h2
      exact mem_filter.mpr ⟨mem.mpr ⟨⟨by omega, by rwa [mul_comm]⟩, Or.inr he.ge⟩, he⟩
    · intro m hm
      obtain ⟨hm, he⟩ := mem_filter.mp hm
      obtain ⟨⟨h1,h2⟩, _⟩ := mem.mp hm
      have hdv := Nat.minFac_dvd m
      rw [he] at hdv
      obtain ⟨q,rfl⟩ := hdv
      refine ⟨q, mem.mpr ⟨⟨Nat.pos_of_mul_pos_left h1, (Nat.le_div_iff_mul_le prime.pos).mpr
        (by rwa [mul_comm])⟩, Nat.le_minFac.mpr ?_⟩, rfl⟩
      intro r hr h
      exact he.ge.trans (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_of_dvd_right h p))
  next np =>
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro m _ he
    have hm : m ≠ 1 := by rintro rfl; rw [Nat.minFac_one] at he; omega
    exact np (he ▸ Nat.minFac_prime hm)

-- Below a², only 1 and the primes from a onwards remain.
lemma exact_count {a x : ℕ} (ha : 2 ≤ a) (hx : a ≤ x + 1) (hs : x < a*a) :
    #(rough a x) + Nat.primeCounting' a = 1 + Nat.primeCounting' (x+1) := by
  have he : rough a x = insert 1 ((x+1).primesBelow \ a.primesBelow) := by
    ext m
    simp only [mem, mem_insert, mem_sdiff, Nat.mem_primesBelow]
    by_cases hm : m = 1
    · omega
    constructor
    · rintro ⟨⟨h1,h2⟩, h⟩
      have hl := h.resolve_left hm
      have hp : m.Prime := by
        by_contra hn
        have hle := Nat.minFac_sq_le_self h1 hn
        rw [sq] at hle
        exact hs.not_ge ((Nat.mul_le_mul hl hl).trans (hle.trans h2))
      rw [hp.minFac_eq] at hl
      exact Or.inr ⟨⟨by omega, hp⟩, fun h' => hl.not_gt h'.1⟩
    · rintro (h | ⟨⟨h,hp⟩,hn⟩)
      · contradiction
      exact ⟨⟨hp.pos, by omega⟩, Or.inr (hp.minFac_eq.symm ▸
        le_of_not_gt (fun hlt => hn ⟨hlt,hp⟩))⟩
  rw [he, card_insert_of_notMem (by simp [Nat.mem_primesBelow, Nat.not_prime_one]),
    card_sdiff_of_subset (Nat.primesBelow_mono hx), Nat.primesBelow_card_eq_primeCounting',
    Nat.primesBelow_card_eq_primeCounting']
  have := Nat.monotone_primeCounting' hx
  omega

def primes (a : ℕ) : List ℕ := (List.range a).reverse.filter fun p => decide p.Prime

lemma in_primes {p a : ℕ} : p ∈ primes a ↔ p < a ∧ p.Prime := by simp [primes]

lemma cop {a m : ℕ} : (primes a).prod.Coprime m ↔ m = 1 ∨ a ≤ m.minFac := by
  rw [Nat.coprime_list_prod_left_iff, Nat.le_minFac]
  constructor
  · intro h p hp hd
    exact le_of_not_gt fun hl => hp.coprime_iff_not_dvd.mp (h p (in_primes.mpr ⟨hl,hp⟩)) hd
  · intro h p hp
    obtain ⟨hl, hpr⟩ := in_primes.mp hp
    exact hpr.coprime_iff_not_dvd.mpr fun hd => hl.not_ge (h p hpr hd)

def small : List ℕ :=
  [197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127,
   113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43,
   41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

lemma small_eq : small = primes 199 := by decide +kernel

lemma pi_small : Nat.primeCounting' 199 = 45 := by decide +kernel

lemma rough_count {a : ℕ} (ha : 2 < a) (x : ℕ) :
    #(rough a x) = Nat.count (Nat.Coprime (primes a).prod) (x+1) := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext m
  simp only [mem, mem_filter, mem_range, cop]
  by_cases h : m = 0
  · subst m
    rw [Nat.minFac_zero]
    omega
  · omega

-- Six bits per residue store the inclusive count for one period of 2·3·5·7.
def rem210 (r : ℕ) : ℕ :=
  (0x30c2fbefbefbefbefbeebadb6db6cb2baebaeaaaaaaaaa9a68a28a28a279e79e69a59659649249249238e38e38e28a186186186082081f7de79e79e79d75d75c71c71c71b6db6db6db6da69a6996586186175d65965955555555555545145145134d34d249249249145041040f3cf3cf3ce38d34d34d34c30c30c30b2cb2ca2892492482082082071c61861861851451441030c30c2081041041041041040 >>> (6 * r)) % 64

def wheel (x : ℕ) : ℕ := x / 210 * 48 + rem210 (x % 210)

def calcPhi (l : List ℕ) : ℕ → ℕ :=
  l.foldr (fun p f x => bif Nat.blt x p then 1 else f x - f (x / p)) wheel

def phi (l : List ℕ) := calcPhi (l.filter fun p => decide (11 ≤ p))

lemma wheel_eq (x : ℕ) : wheel x = #(rough 11 x) := by
  rw [rough_count (by decide : 2 < 11), show (primes 11).prod = 210 by decide +kernel]
  have table : ∀ r : Fin 210, rem210 r = Nat.count (Nat.Coprime 210) (r.val+1) := by
    decide +kernel
  have period (k r : ℕ) : Nat.count (Nat.Coprime 210) (210*k + r) =
      k*48 + Nat.count (Nat.Coprime 210) r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_right_comm, Nat.count_add']
      simp only [Nat.coprime_add_self_right]
      have hc : Nat.count (Nat.Coprime 210) 210 = 48 := by decide +kernel
      rw [hc, ih, Nat.succ_mul]
      omega
  unfold wheel
  have ht := table ⟨x % 210, Nat.mod_lt x (by decide)⟩
  dsimp only at ht
  rw [ht, ← period, ← add_assoc, Nat.div_add_mod]

lemma phi_eq {a x : ℕ} (ha : 11 ≤ a) (hx : 1 ≤ x) : phi (primes a) x = #(rough a x) := by
  induction a, ha using Nat.le_induction generalizing x with
  | base =>
    have h : ((primes 11).filter fun p => decide (11 ≤ p)) = [] := by decide +kernel
    rw [phi, h, calcPhi, List.foldr_nil, wheel_eq]
  | succ p hp ih =>
    have hs := step (by omega : 2 ≤ p) x
    have hl : primes (p+1) = if p.Prime then p :: primes p else primes p := by
      simp [primes, List.range_succ, List.filter_cons]
    rw [hl]
    split
    next pr =>
      rw [if_pos pr] at hs
      have hc : phi (p :: primes p) x =
          bif Nat.blt x p then 1 else phi (primes p) x - phi (primes p) (x/p) := by
        simp only [phi, calcPhi, List.filter_cons, decide_eq_true_eq, if_pos hp, List.foldr_cons]
      simp only [hc, Bool.cond_eq_ite, Nat.blt_eq]
      split
      next lt =>
        have h : rough (p+1) x = {1} := by
          ext m
          simp only [mem, mem_singleton]
          exact ⟨fun h => h.2.resolve_right (by have := Nat.minFac_le h.1.1; omega), by rintro rfl; omega⟩
        rw [h, card_singleton]
      next ge =>
        rw [ih hx, ih (Nat.div_pos (by omega) pr.pos)]
        omega
    next np =>
      rw [if_neg np] at hs
      rw [ih hx]
      omega

-- The geometric sum marks multiples of p at bit positions 16*p*j.
def mask (p n : ℕ) : ℕ := (2 ^ (16 * p * n) - 1) / (2 ^ (16 * p) - 1)

def sieve : ℕ :=
  small.foldr (fun p w => mask p (38838 / p + 1) ||| w) 0

-- Each base-65536 digit is 0 or 1. Modulo 65535 the digits add up,
-- and even the longest prefix has only 38839 digits.
def lookup (x : ℕ) : ℕ :=
  x + 1 - sieve % (2 ^ (16 * (x + 1))) % 65535

def pairs (p : ℕ) : ℕ :=
  bif Nat.beq (Nat.gcd p small.prod) 1 then lookup (7728802 / p) - lookup (p - 1) else 0

def tot (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tot a n + pairs (a+n)

lemma bit_one (k : ℕ) : Nat.testBit 1 k = true ↔ k = 0 := by
  rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

-- Each multiple of p gets one bit in a separate 16-bit digit.
lemma mask_bit {p n j : ℕ} (hp : 0 < p) (hj : j < 16*p*n) :
    (mask p n).testBit j = true ↔ 16*p ∣ j := by
  have h := Nat.one_lt_two_pow (by omega : 16*p ≠ 0)
  rw [mask, pow_mul, ← Nat.geomSum_eq h]
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ h]
    split
    next lt =>
      rw [bit_one]
      exact ⟨fun e => e.symm ▸ dvd_zero _, fun d => Nat.eq_zero_of_dvd_of_lt d lt⟩
    next ge =>
      rw [Nat.mul_succ] at hj
      exact (ih (j := j - 16*p) (by omega)).trans
        (Nat.dvd_sub_iff_left (by omega : 16*p ≤ j) dvd_rfl)

lemma digit {i : ℕ} (hi : i ≤ 38838) :
    sieve / 2^(16*i) % 2^16 = if small.prod.Coprime i then 0 else 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  apply Bool.eq_iff_iff.mpr
  by_cases hk : k < 16
  · have aux (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
        (l.foldr (fun p w => mask p (38838 / p + 1) ||| w) 0).testBit (k+16*i) = true ↔
          k = 0 ∧ ¬ l.prod.Coprime i := by
      induction l with
      | nil => simp
      | cons p l ih =>
        have hp := hl p (by simp)
        have hb : k+16*i < 16*p*(38838/p+1) := by
          rw [mul_assoc]
          have := Nat.lt_mul_div_succ 38838 hp.pos
          omega
        have hd : 16*p ∣ k+16*i ↔ k = 0 ∧ p ∣ i := by
          constructor
          · intro d
            have h := (Nat.dvd_add_left (dvd_mul_right 16 i)).mp ((dvd_mul_right 16 p).trans d)
            have he := Nat.eq_zero_of_dvd_of_lt h hk
            rw [he, zero_add, Nat.mul_dvd_mul_iff_left (by decide)] at d
            exact ⟨he,d⟩
          · rintro ⟨rfl,d⟩
            rw [zero_add]
            exact mul_dvd_mul_left _ d
        rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, mask_bit hp.pos hb, hd,
          ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)), List.prod_cons,
          Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
        tauto
    have he := aux small fun _ h => (in_primes.mp (small_eq ▸ h)).2
    simp only [hk, decide_true, Bool.true_and, sieve, he]
    split <;> simp only [Nat.zero_testBit, bit_one, Bool.false_eq_true] <;> tauto
  · split <;> simp [hk, bit_one]
    omega

lemma lookup_eq {x : ℕ} (hx : x ≤ 38838) : lookup x = #(rough 199 x) := by
  have aux (n : ℕ) (hn : n ≤ 38839) :
      sieve % (2^16)^n % 65535 + Nat.count (Nat.Coprime small.prod) n = n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      specialize ih (by omega)
      rw [Nat.mod_pow_succ, ← pow_mul, digit (by omega : i ≤ 38838),
        Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.count_succ]
      have h : (2:ℕ)^16 % 65535 = 1 := by decide
      rw [pow_mul, Nat.pow_mod (2^16) i, h, one_pow]
      split
      · simp only [Nat.zero_mod, mul_zero, add_zero, Nat.mod_mod]
        omega
      · rw [show 1 % 65535 * (1 % 65535) % 65535 = 1 by decide, Nat.mod_eq_of_lt
          (by omega : sieve % (2^16)^i % 65535 + 1 < 65535)]
        omega
  specialize aux (x+1) (by omega)
  rw [rough_count (by decide : 2 < 199), ← small_eq, lookup, pow_mul]
  omega

-- At most two prime factors remain. For least factor p, the other
-- factor ranges over the primes from p through floor(N / p).
lemma combine {p : ℕ} (lo : 199 ≤ p) (hi : p ≤ 2780) :
    #(rough p 7728802) + Nat.primeCounting' p =
    #(rough (p+1) 7728802) + Nat.primeCounting' (p+1) + pairs p := by
  have ht : Nat.primeCounting' (p+1) = Nat.primeCounting' p +
      if p.Prime then 1 else 0 := Nat.count_succ _ _
  have test : Nat.gcd p small.prod = 1 ↔ p.Prime := by
    change p.Coprime small.prod ↔ _
    rw [Nat.coprime_comm, small_eq, cop]
    refine ⟨fun h => ?_, fun pr => Or.inr (pr.minFac_eq.symm ▸ lo)⟩
    by_contra np
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) np
    have hmin := h.resolve_left (by omega)
    rw [sq] at hsq
    have := (Nat.mul_le_mul hmin hmin).trans hsq
    omega
  rw [step (by omega : 2 ≤ p), ht]
  simp only [pairs, Bool.cond_eq_ite, Nat.beq_eq, test]
  split
  next pr =>
    have ha : p ≤ 7728802 / p :=
      (Nat.le_div_iff_mul_le pr.pos).mpr ((Nat.mul_le_mul hi hi).trans (by decide))
    have hb : 7728802 / p ≤ 38838 := Nat.div_le_div_left lo (by decide : 0 < 199)
    rw [lookup_eq hb, lookup_eq (by omega : p-1 ≤ 38838)]
    have h₁ := exact_count (by omega : 2 ≤ p) (x := 7728802/p) (by omega)
      (lt_of_lt_of_le (by omega : 7728802/p < 199*199) (Nat.mul_le_mul lo lo))
    have h₂ := exact_count (by decide : 2 ≤ 199) (x := 7728802/p) (by omega) (by omega)
    have h₃ := exact_count (by decide : 2 ≤ 199) (x := p-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h₃
    have := Nat.monotone_primeCounting' (show p ≤ 7728802/p+1 by omega)
    omega
  next => omega

-- Telescope the count after adding back each sieved prime.
lemma total (f : ℕ → ℕ) (hf : ∀ p, 199 ≤ p → p ≤ 2780 → f p = f (p+1) + pairs p)
    (n : ℕ) (hn : n ≤ 2582) : f 199 = f (199+n) + tot 199 n := by
  induction n with
  | zero => rw [tot, add_zero, add_zero]
  | succ n ih =>
    rw [ih (by omega), hf (199+n) (by omega) (by omega), tot, ← add_assoc 199 n 1]
    omega

set_option maxHeartbeats 4000000 in
lemma survivors : #(rough 199 7728802) = 811195 := by
  rw [← phi_eq (by decide : 11 ≤ 199) (by decide : 1 ≤ 7728802), ← small_eq, phi,
    show (small.filter fun p => decide (11 ≤ p)) = small.take 41 by decide +kernel]
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma semiprimes : tot 199 2582 = 288520 := by decide +kernel

lemma conclude (x : ℕ) (hx : #(rough 199 x) = 811195)
    (hlo : 2781 ≤ x+1) (hhi : x < 2781*2781)
    (hf : ∀ p, 199 ≤ p → p ≤ 2780 → #(rough p x) + Nat.primeCounting' p =
      #(rough (p+1) x) + Nat.primeCounting' (p+1) + pairs p) :
    Nat.primeCounting' (x+1) = 522719 := by
  have h := total (fun p => #(rough p x) + Nat.primeCounting' p) hf 2582 le_rfl
  have he := exact_count (by decide : 2 ≤ 2781) hlo hhi
  rw [show 199 + 2582 = 2781 by decide, hx, pi_small, semiprimes, he] at h
  omega

end Meissel

open Meissel in
theorem OMA.solution : OMA.R_oeis_a219433_R2.H1 :=
  conclude 7728802 survivors (by decide) (by decide) (fun _ => combine)
