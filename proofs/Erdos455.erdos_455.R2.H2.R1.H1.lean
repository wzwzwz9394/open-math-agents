import OMAReductions.R_Erdos455_erdos_455_R2_H2_R1

namespace ConvexPrime

open Finset

theorem plateau_dvd (q : ℕ → ℕ) (hq : StrictMono q)
    (hqprime : ∀ n, Nat.Prime (q n))
    (hd : Monotone (fun n => q (n + 1) - q n))
    {p v M : ℕ} (hp : Nat.Prime p) (_hv : 0 < v)
    (hcard : 2 * p ≤ #((range M).filter fun i => q (i + 1) - q i = v)) : p ∣ v := by
  let s := (range M).filter fun i => q (i + 1) - q i = v
  change 2 * p ≤ #s at hcard
  have hs : s.Nonempty := card_pos.mp (by have := hp.pos; omega)
  let a := s.min' hs
  let b := s.max' hs
  have ha : q (a + 1) - q a = v := (mem_filter.mp (s.min'_mem hs)).2
  have hb : q (b + 1) - q b = v := (mem_filter.mp (s.max'_mem hs)).2
  have hbM : b < M := mem_range.mp (mem_filter.mp (s.max'_mem hs)).1
  have hgap (i : ℕ) (hai : a ≤ i) (hib : i ≤ b) : q (i + 1) - q i = v :=
    le_antisymm ((hd hib).trans_eq hb) (ha.symm.trans_le (hd hai))
  have hsinterval : s = Icc a b := by
    ext i
    rw [mem_Icc]
    constructor
    · intro hi
      exact ⟨s.min'_le i hi, s.le_max' i hi⟩
    · rintro ⟨hai, hib⟩
      exact mem_filter.mpr ⟨mem_range.mpr (hib.trans_lt hbM), hgap i hai hib⟩
  rw [hsinterval, Nat.card_Icc] at hcard
  have hap (j : ℕ) (hj : j ≤ p) : q (a + p + j) = q (a + p) + j * v := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep := hgap (a + p + j) (by omega) (by omega)
        have hle := hq.monotone (Nat.le_succ (a + p + j))
        have hprev := ih (by omega)
        change q (a + p + j + 1) = q (a + p) + (j + 1) * v
        rw [Nat.add_mul, one_mul]
        omega
  have hqbound (n : ℕ) : n + 2 ≤ q n := by
    induction n with
    | zero => exact (hqprime 0).two_le
    | succ n ih =>
        have hlt : q n < q (n + 1) := hq (Nat.lt_succ_self n)
        omega
  by_contra hndvd
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hndvd ((ZMod.natCast_eq_zero_iff v p).mp h)
  let r : ZMod p := -(q (a + p) : ZMod p) / (v : ZMod p)
  have hroot (x : ZMod p) : (q (a + p) : ZMod p) + x * (v : ZMod p) = 0 ↔ x = r := by
    rw [add_comm, add_eq_zero_iff_eq_neg, eq_div_iff hv0]
  have hdiv : p ∣ q (a + p + r.val) := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [hap r.val (ZMod.val_lt r).le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact (hroot r).mpr rfl
  have heq := (Nat.dvd_prime_two_le (hqprime _) hp.two_le).mp hdiv
  have hgt : p < q (a + p + r.val) := by
    have := hqbound (a + p + r.val)
    omega
  omega

end ConvexPrime

namespace ConvexPrime

open Finset

/-- A quadratic bound on the number of large values bounds their weighted tail sum. -/
theorem tail_sum_le (f : ℕ → ℕ) (D R : ℕ) (hR : 1 ≤ R)
    (hcount : ∀ L : ℕ, 1 ≤ L → L ^ 2 * ((Icc 1 D).filter (fun d => 8 * L ≤ f d)).card ≤ D) :
    R * ∑ d ∈ Icc 1 D, (if 8 * R ≤ f d then f d else 0) ≤ 32 * D := by
  let s := Icc 1 D
  let tail (r : ℕ) := ∑ d ∈ s, (if 8 * r ≤ f d then f d else 0)
  change R * tail R ≤ 32 * D
  have bounded (k r : ℕ) (hr : 1 ≤ r) (hk : ∀ d ∈ s, f d < 8 * (r + k)) :
      r * tail r ≤ 32 * D := by
    induction k generalizing r with
    | zero =>
      have hz : tail r = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hlt := hk d hd
        simp only [Nat.add_zero] at hlt
        exact if_neg (Nat.not_le.mpr hlt)
      simp [hz]
    | succ k ih =>
      have ht := ih (2 * r) (by omega) (fun d hd => by
        have hlt := hk d hd
        omega)
      have hsplit : tail r ≤ 16 * r * (s.filter (fun d => 8 * r ≤ f d)).card + tail (2 * r) := by
        calc
          tail r ≤ ∑ d ∈ s, ((if 8 * r ≤ f d then 16 * r else 0) +
                (if 8 * (2 * r) ≤ f d then f d else 0)) := by
            apply Finset.sum_le_sum
            intro d _
            split_ifs <;> omega
          _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite]
            simp [tail, Nat.mul_comm]
      have hsmall : r * (16 * r * (s.filter (fun d => 8 * r ≤ f d)).card) ≤ 16 * D := by
        calc
          _ = 16 * (r ^ 2 * (s.filter (fun d => 8 * r ≤ f d)).card) := by ring
          _ ≤ _ := Nat.mul_le_mul_left 16 (hcount r hr)
      rw [Nat.mul_assoc] at ht
      have hlarge : r * tail (2 * r) ≤ 16 * D := by omega
      calc
        r * tail r ≤ r * (16 * r * (s.filter (fun d => 8 * r ≤ f d)).card + tail (2 * r)) :=
          Nat.mul_le_mul_left r hsplit
        _ ≤ 32 * D := by rw [Nat.mul_add]; omega
  apply bounded (∑ d ∈ s, f d) R hR
  intro d hd
  have hle : f d ≤ ∑ e ∈ s, f e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd
  omega

end ConvexPrime
namespace ConvexPrime
open Finset

/-- Two disjoint Bertrand intervals give a quadratic saving on frequently attained gaps. -/
theorem rich_values (f : ℕ → ℕ) (D L : ℕ) (hL : 1 ≤ L)
    (hdiv : ∀ p, p.Prime → ∀ d ∈ Icc 1 D, 2*p ≤ f d → p ∣ d) :
    L^2 * ((Icc 1 D).filter fun d => 8*L ≤ f d).card ≤ D := by
  obtain ⟨p,hp,hLp,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  obtain ⟨q,hq,hLq,hqL⟩ := Nat.exists_prime_lt_and_le_two_mul (2*L) (by omega)
  have hs : ((Icc 1 D).filter fun d => 8*L ≤ f d) ⊆
      ((range D.succ).filter fun d => d ≠ 0 ∧ p*q ∣ d) := by
    intro d hd
    obtain ⟨hi,hr⟩ := mem_filter.mp hd
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
    have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
    exact hpq.mul_dvd_of_dvd_of_dvd (hdiv p hp d hi (by omega)) (hdiv q hq d hi (by omega))
  have hc := card_le_card hs
  rw [Nat.card_multiples'] at hc
  have hprod : L^2 ≤ p*q := by rw [pow_two]; exact Nat.mul_le_mul hLp.le (by omega)
  exact (Nat.mul_le_mul hprod hc).trans (Nat.mul_div_le D (p*q))

/-- The light part of the multiplicity sum uses only values that actually occur. -/
theorem split_count (f : ℕ → ℕ) (D R : ℕ) :
    (∑ d ∈ Icc 1 D, f d) ≤ 8*R * ((Icc 1 D).filter fun d => 0 < f d).card +
      ∑ d ∈ Icc 1 D, if 8*R ≤ f d then f d else 0 := by
  classical
  have hlight : (∑ d ∈ Icc 1 D, if 0 < f d then 8*R else 0) =
      8*R * ((Icc 1 D).filter fun d => 0 < f d).card := by rw [← sum_filter]; simp [Nat.mul_comm]
  rw [← hlight,← sum_add_distrib]
  exact sum_le_sum fun d _ => by split_ifs <;> omega

end ConvexPrime

/-! Uniform control of repeated gaps in convex prime sequences. -/

open Finset ConvexPrime

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R2_H2_R1.H1 := by
  intro q hq hp D M R hR hall
  let g (i : ℕ) := q (i+1)-q i
  let f (v : ℕ) := ((range M).filter fun i => g i = v).card
  have hg : Monotone g := monotone_nat_of_le_succ fun i => (hp i).2
  have hmem : ∀ i ∈ range M, g i ∈ Icc 1 D := by
    intro i hi
    have h : q i < q (i+1) := hq (Nat.lt_succ_self i)
    exact mem_Icc.mpr ⟨by dsimp [g]; omega, hall i (mem_range.mp hi)⟩
  have hsum : ∑ v ∈ Icc 1 D, f v = M := by
    rw [show (∑ v ∈ Icc 1 D, f v) = _ from sum_card_fiberwise_eq_card_filter (range M) (Icc 1 D) g,
      filter_eq_self.mpr hmem, card_range]
  have hs : ((Icc 1 D).filter fun v => 0 < f v) ⊆ (range M).image g := by
    intro v hv
    obtain ⟨i,hi⟩ := card_pos.mp (mem_filter.mp hv).2
    exact mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have htail := tail_sum_le f D R hR fun L hL => rich_values f D L hL fun p hprime d hd hc =>
    plateau_dvd q hq (fun i => (hp i).1) hg hprime (mem_Icc.mp hd).1 hc
  have hsplit := split_count f D R
  rw [hsum] at hsplit
  have hscaled := Nat.mul_le_mul_left R hsplit
  have hcard := Nat.mul_le_mul_left (8*R^2) (card_le_card hs)
  change R*M ≤ 8*R^2*((range M).image g).card+32*D
  nlinarith only [hscaled,hcard,htail]
