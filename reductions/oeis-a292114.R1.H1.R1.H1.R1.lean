import OMAReductions.R_oeis_a292114_R1_H1_R1
import Mathlib

-- Reduction oeis-a292114.R1.H1.R1.H1.R1 of step oeis-a292114.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/- A finite directed cut criterion for large terminating values of
the sigma-minus-one iteration in OEIS A039655 and A292114.

At a threshold X, start in (X/2, X] at a number congruent to 23
modulo 24. Keep edges y to step y of ratio at most 4096. For every
X at least 10000 at least X/2000 initial values cross X on such
an edge. This counts starts even if their images coincide.

H1 and H2 are proved here. H3 is a sufficient open condition,
formulated entirely with single steps. In (X,Y] mark a set closed
under the retained edges within the interval. If it captures all
the entrance images it must contain a prime above 2^r times X.
Only sets capturing at least X/2000 starts need to be tested.

The equivalence cut_iff bounds the length of a witnessing path
using complementary divisors. It applies to the cut condition at
a fixed scale. Necessity for the original growth question is not
assumed. A prime reached this way is a certificate of termination. -/

namespace OMA.R_oeis_a292114_R1_H1_R1_H1_R1

open OMA.S_oeis_a292114 Finset Filter Function
open OMA.R_oeis_a292114_R1_H1_R1 hiding H1 H2 main

/-- There are many controlled entrances across every large threshold. -/
def H1 : Prop :=
  ∀ X : ℕ, 10000 ≤ X → ∃ T : Finset ℕ, X ≤ 2000*T.card ∧
    ∀ n ∈ T, n%24 = 23 ∧ X < 2*n ∧ n ≤ X ∧ X < step n ∧ step n ≤ 4096*n

/-- A finite depth bound and preserved residue before the first prime. -/
def H2 : Prop :=
  ∀ n k : ℕ, n%24 = 23 → (∀ i < k, ¬ ((step^[i]) n).Prime) →
    ((step^[k]) n)%24 = 23 ∧ n ≤ (step^[k]) n ∧
    (n.sqrt + k/2)^2 ≤ (step^[k]) n

/-- The open cut condition. All tests on a proposed barrier S are local. -/
def H3 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ᶠ r : ℕ in atTop,
    ∃ X Y : ℕ, 10000 ≤ X ∧ X ≤ 2^(A*r) ∧ 4096*X ≤ Y ∧
    let enters := fun n : ℕ =>
      n%24 = 23 ∧ X < 2*n ∧ n ≤ X ∧ X < step n ∧ step n ≤ 4096*n
    ∀ S : Finset ℕ,
      (∀ y ∈ S, X < y ∧ y ≤ Y ∧ y%24 = 23) →
      (∃ T : Finset ℕ, X ≤ 2000*T.card ∧ ∀ n ∈ T, enters n ∧ step n ∈ S) →
      (∀ y ∈ S, step y ≤ 4096*y → step y ≤ Y → step y ∈ S) →
      (∃ n, enters n ∧ step n ∉ S) ∨ (∃ p ∈ S, p.Prime ∧ 2^r*X < p)

/-- The complementary divisor of the least prime factor is at least the
real square root. Retaining this stronger bound matters just above squares. -/
lemma step_cofactor {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    ∃ b : ℕ, 2 ≤ b ∧ n ≤ b^2 ∧ n + b ≤ step n := by
  obtain ⟨b, he⟩ := Nat.minFac_dvd n
  have hp := (Nat.minFac_prime (n := n) (by omega)).two_le
  have hpb : n.minFac ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.minFac_pos n)
    rw [← pow_two, ← he]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hb : 2 ≤ b := hp.trans hpb
  have hbn : b < n := by nlinarith
  refine ⟨b, hb, by nlinarith, ?_⟩
  have sub : ({1, b, n} : Finset ℕ) ⊆ n.divisors := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    rcases hk with rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨n.minFac, he.trans (Nat.mul_comm _ _)⟩
    · exact dvd_refl _
  have bound : (∑ i ∈ ({1, b, n} : Finset ℕ), i) ≤ ∑ i ∈ n.divisors, i :=
    Finset.sum_le_sum_of_subset sub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at bound
  unfold step
  omega

lemma step_sqrt {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    n + n.sqrt ≤ step n := by
  obtain ⟨b, _, hs, he⟩ := step_cofactor hn hc
  have h := Nat.sqrt_le_sqrt hs
  rw [Nat.sqrt_eq'] at h
  omega

lemma step_strict {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    n < step n := by
  obtain ⟨b, hb, _, he⟩ := step_cofactor hn hc
  omega

/-- Two consecutive composite steps advance by a whole square level,
even if the initial term happens to be a prime square. -/
lemma orbit_quadratic {n k : ℕ} (hn : 2 ≤ n)
    (hc : ∀ i < k, ¬ ((step^[i]) n).Prime) :
    n ≤ (step^[k]) n ∧ (n.sqrt + k/2)^2 ≤ (step^[k]) n := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨le_rfl, Nat.sqrt_le' n⟩
  | one =>
    have h := (step_strict hn (hc 0 (by decide))).le
    exact ⟨h, (Nat.sqrt_le' n).trans h⟩
  | more k ih _ =>
    obtain ⟨hbase, hsq⟩ := ih (fun i hi => hc i (by omega))
    have h0 := hc k (by omega)
    have h1 := hc (k+1) (by omega)
    rw [Function.iterate_succ_apply'] at h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨b, hb, hbs, hbe⟩ := step_cofactor (hn.trans hbase) h0
    obtain ⟨c, _, hcs, hce⟩ := step_cofactor (by omega) h1
    have hbr := Nat.sqrt_le_sqrt (hsq.trans hbs)
    rw [Nat.sqrt_eq', Nat.sqrt_eq'] at hbr
    have hcr : n.sqrt + k/2 < c := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    rw [show n.sqrt + (k+2)/2 = (n.sqrt + k/2) + 1 by omega]
    exact ⟨by omega, by nlinarith only [hsq, hbe, hce, hbr, hcr]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R2.lean (via LTS Wiki)
-- Same complementary-divisor argument as twenty_four_dvd_sigma, with a finite residue table.
lemma residue_pair {a b : ℕ} (h : (a*b) % 24 = 23) :
    24 ∣ a+b ∧ b ≠ a := by
  have table : ∀ x y : Fin 24, (x.val * y.val) % 24 = 23 →
      (x.val + y.val) % 24 = 0 ∧ y.val ≠ x.val := by decide +kernel
  rw [Nat.mul_mod] at h
  obtain ⟨hs, hn⟩ := table ⟨a % 24, Nat.mod_lt _ (by decide)⟩
    ⟨b % 24, Nat.mod_lt _ (by decide)⟩ h
  refine ⟨Nat.dvd_iff_mod_eq_zero.mpr ?_, fun e => hn (congrArg (· % 24) e)⟩
  rw [Nat.add_mod]
  exact hs

lemma step_class {n : ℕ} (h : n % 24 = 23) : step n % 24 = 23 := by
  have hn : n ≠ 0 := by omega
  have pair (d : ℕ) (hd : d ∈ n.divisors) :
      24 ∣ d + n/d ∧ n/d ≠ d :=
    residue_pair (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]; exact h)
  have close (d : ℕ) (hd : d ∈ n.divisors) : n/d ∈ n.divisors := by
    exact Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm⟩, hn⟩
  have hs : 24 ∣ ∑ d ∈ n.divisors, d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => n/d) ?_ (fun d hd _ => (pair d hd).2) close ?_
    · intro d hd
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact (pair d hd).1
    · intro d hd
      exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_mem_divisors (close d hd))
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  have hp : 0 < ∑ d ∈ n.divisors, d :=
    Finset.sum_pos (fun _ hd => Nat.pos_of_mem_divisors hd) ⟨n, Nat.mem_divisors_self n hn⟩
  unfold step
  omega

lemma crossing_supply {X : ℕ} (hX : 10000 ≤ X) :
    ∃ T : Finset ℕ, X ≤ 1000*T.card ∧ ∀ n ∈ T,
      n%24=23 ∧ X < 2*n ∧ n ≤ X ∧ X < step n := by
  let u (i : ℕ) := 120 * (X / 144 + i) + 215
  have inj : Function.Injective u := by
    intro i j e
    dsimp [u] at e
    omega
  refine ⟨(range (X / 1000 + 1)).image u, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_range]
    omega
  intro n hn
  obtain ⟨i, hi, he⟩ := mem_image.mp hn
  rw [mem_range] at hi
  dsimp [u] at he
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hn0 : n ≠ 0 := by omega
  have sub : ({1, n/5, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr hn0
    · exact Nat.mem_divisors.mpr ⟨⟨5, by omega⟩, hn0⟩
    · exact Nat.mem_divisors_self _ hn0
  have hs : (∑ d ∈ ({1, n/5, n} : Finset ℕ), d) ≤ ∑ d ∈ n.divisors, d :=
    sum_le_sum_of_subset sub
  rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
    sum_insert (by rw [mem_singleton]; omega), sum_singleton] at hs
  unfold step
  omega

/-- Each divisor contributes at most X in total over its positive multiples. -/
lemma sigma_sum (X : ℕ) : (∑ n ∈ Finset.range (X+1), step n) ≤ X*X := by
  calc
    _ ≤ ∑ n ∈ range (X+1), ∑ d ∈ (Ioc 0 X).filter (fun d => n ≠ 0 ∧ d ∣ n), d := by
      refine sum_le_sum fun n hn => (Nat.sub_le _ 1).trans ?_
      apply sum_le_sum_of_subset
      intro d hd
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, ?_⟩,
        Nat.ne_zero_of_mem_divisors hd, Nat.dvd_of_mem_divisors hd⟩
      exact (Nat.divisor_le hd).trans (Nat.le_of_lt_succ (mem_range.mp hn))
    _ = ∑ d ∈ Ioc 0 X, ∑ _n ∈ (range (X+1)).filter (fun n => n ≠ 0 ∧ d ∣ n), d := by
      simp_rw [sum_filter]
      exact sum_comm
    _ ≤ ∑ _d ∈ Ioc 0 X, X := by
      apply sum_le_sum
      intro d _
      rw [sum_const, Nat.card_multiples', smul_eq_mul]
      exact Nat.div_mul_le_self X d
    _ = X*X := by simp


lemma many_entrances : H1 := by
  intro X hX
  obtain ⟨T, many, hT⟩ := crossing_supply hX
  let bad := T.filter fun n => ¬ step n ≤ 4096*n
  have hbad : 2048*bad.card ≤ X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < X by omega)
    calc
      _ = ∑ _n ∈ bad, 2048*X := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ n ∈ bad, step n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨mem, big⟩ := mem_filter.mp hn
        obtain ⟨_,lo,_,_⟩ := hT n mem
        omega
      _ ≤ ∑ n ∈ range (X+1), step n := by
        apply sum_le_sum_of_subset
        intro n hn
        exact mem_range.mpr (Nat.lt_succ_of_le (hT n (mem_filter.mp hn).1).2.2.1)
      _ ≤ X*X := sigma_sum X
  have sub : bad ⊆ T := filter_subset _ _
  refine ⟨T \ bad, ?_, ?_⟩
  · rw [card_sdiff_of_subset sub]
    omega
  intro n hn
  obtain ⟨mem, good⟩ := mem_sdiff.mp hn
  obtain ⟨res, lo, hi, big⟩ := hT n mem
  exact ⟨res, lo, hi, big, Classical.byContradiction fun h => good (mem_filter.mpr ⟨mem, h⟩)⟩

lemma height_bound : H2 := by
  intro n k res composite
  refine ⟨?_, orbit_quadratic (by omega) composite⟩
  clear composite
  induction k with
  | zero => exact res
  | succ k ih =>
    rw [iterate_succ_apply']
    exact step_class ih

/-- Exact finite interpretation of the open input at one scale.
Only controlled crossings of X are sources. The backward direction
tests a single path against an arbitrary proposed barrier. -/
lemma cut_iff (supply : H1) (height : H2) (r X Y : ℕ)
    (hx : 10000 ≤ X) (hy : 4096*X ≤ Y) :
    let enters := fun n : ℕ =>
      n%24 = 23 ∧ X < 2*n ∧ n ≤ X ∧ X < step n ∧ step n ≤ 4096*n
    (∀ S : Finset ℕ,
      (∀ y ∈ S, X < y ∧ y ≤ Y ∧ y%24 = 23) →
      (∃ T : Finset ℕ, X ≤ 2000*T.card ∧ ∀ n ∈ T, enters n ∧ step n ∈ S) →
      (∀ y ∈ S, step y ≤ 4096*y → step y ≤ Y → step y ∈ S) →
      (∃ n, enters n ∧ step n ∉ S) ∨ (∃ p ∈ S, p.Prime ∧ 2^r*X < p)) ↔
    ∃ n k : ℕ, enters n ∧ 1 ≤ k ∧ k ≤ 2*Y.sqrt+1 ∧
      (∀ i < k, ¬ ((step^[i]) n).Prime ∧ step ((step^[i]) n) ≤ 4096*((step^[i]) n) ∧
        step ((step^[i]) n) ≤ Y) ∧
      ((step^[k]) n).Prime ∧ 2^r*X < (step^[k]) n := by
  classical
  let enters := fun n : ℕ =>
      n%24 = 23 ∧ X < 2*n ∧ n ≤ X ∧ X < step n ∧ step n ≤ 4096*n
  constructor
  · intro cut
    let path (n k : ℕ) := ∀ i < k, ¬ ((step^[i]) n).Prime ∧
        step ((step^[i]) n) ≤ 4096*((step^[i]) n) ∧ step ((step^[i]) n) ≤ Y
    let S := (Ioc X Y).filter fun y => ∃ n k : ℕ,
      enters n ∧ 1 ≤ k ∧ k ≤ 2*Y.sqrt+1 ∧ path n k ∧ (step^[k]) n = y
    have seed (n : ℕ) (hn : enters n) : step n ∈ S := by
      obtain ⟨res,lo,le,big,small⟩ := hn
      have cap : step n ≤ Y := by omega
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨big, cap⟩, n, 1, ⟨res,lo,le,big,small⟩, le_rfl, by omega, ?_, rfl⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      change ¬ n.Prime ∧ step n ≤ 4096*n ∧ step n ≤ Y
      exact ⟨fun h => by have := primeStep h; omega, small, cap⟩
    have band (y : ℕ) (mem : y ∈ S) : X < y ∧ y ≤ Y ∧ y%24 = 23 := by
      obtain ⟨inI,n,k,hn,_,_,walk,rfl⟩ := mem_filter.mp mem
      obtain ⟨lo,hi⟩ := mem_Ioc.mp inI
      exact ⟨lo,hi,(height n k hn.1 fun i hi => (walk i hi).1).1⟩
    have closed (y : ℕ) (mem : y ∈ S) (lim : step y ≤ 4096*y) (cap : step y ≤ Y) :
        step y ∈ S := by
      by_cases pr : y.Prime
      · rwa [primeStep pr]
      have lo := (band y mem).1
      have lt := step_strict (n:=y) (by omega) pr
      obtain ⟨_,n,k,hn,hk,_,walk,rfl⟩ := mem_filter.mp mem
      have more : path n (k+1) := by
        intro i hi
        by_cases eq : i = k
        · subst i; exact ⟨pr,lim,cap⟩
        exact walk i (by omega)
      have sq := (height n (k+1) hn.1 fun i hi => (more i hi).1).2.2
      rw [iterate_succ_apply'] at sq
      have depth := Nat.sqrt_le_sqrt (sq.trans cap)
      rw [Nat.sqrt_eq'] at depth
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,cap⟩,n,k+1,hn,by omega,by omega,
        more,iterate_succ_apply' step k n⟩
    obtain ⟨T,size,ok⟩ := supply X hx
    rcases cut S band ⟨T,size,fun n hn => ⟨ok n hn,seed n (ok n hn)⟩⟩ closed with
      ⟨n,hn,no⟩ | ⟨p,mem,prime,big⟩
    · exact (no (seed n hn)).elim
    obtain ⟨_,n,k,hn,hk,depth,walk,rfl⟩ := mem_filter.mp mem
    exact ⟨n,k,hn,hk,depth,walk,prime,big⟩
  · rintro ⟨n,k,hn,hk,_,walk,prime,big⟩ S _ _ closed
    by_cases mem : step n ∈ S
    · have goes (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ k) : (step^[j]) n ∈ S := by
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases eq : j = 0
          · subst j; exact mem
          have h := (walk j (by omega)).2
          rw [iterate_succ_apply']
          exact closed _ (ih (by omega) (by omega)) h.1 h.2
      exact Or.inr ⟨_,goes k hk le_rfl,prime,big⟩
    exact Or.inl ⟨n,hn,mem⟩

/-- A controlled crossing followed by a high prime pays for more
than m steps when r is 12m, since 4096 = 2^12. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a292114_R1_H1_R1.H1 := by
  rintro supply height ⟨A,hA,h⟩
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  refine ⟨12*A+1,by omega,eventually_atTop.mpr ⟨R+1,?_⟩⟩
  intro m hm
  obtain ⟨X,Y,hX,xmax,hY,cut⟩ := hR (12*m) (by omega)
  obtain ⟨n,k,hn,_,_,walk,prime,big⟩ := (cut_iff supply height (12*m) X Y hX hY).mp cut
  obtain ⟨res,_,small,_,_⟩ := hn
  have price (i : ℕ) (hi : i ≤ k) : (step^[i]) n ≤ 4096^i*X := by
    induction i with
    | zero => simpa using small
    | succ i ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (walk i hi).2.1.trans (Nat.mul_le_mul_left _ (ih (by omega)))
  have late : m < k := by
    by_contra! early
    have bound := (price k le_rfl).trans
      (Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by decide : 0 < 4096) early))
    rw [pow_mul] at big
    exact big.not_ge bound
  have exp : A*(12*m) < (12*A+1)*m := by nlinarith
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) exp
  exact ⟨n,mem_Ico.mpr ⟨by omega,small.trans_lt (xmax.trans_lt lt)⟩,
    (walk m late).1,k,prime⟩

end OMA.R_oeis_a292114_R1_H1_R1_H1_R1
