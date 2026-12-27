import OMAReductions.R_oeis_a090660_R1
import Mathlib

/-!
# Odd consecutive factorial primes via Wilson reflection

For an odd index n take p=n+m+2 with m positive and even. When p is
prime, Wilson reflection exchanges divisibility of (n+1)!+1 by p
with m! ≡ 1 modulo p, and divisibility of n!+1 with (m+1)! ≡ -1.
We require p<n!+1, so either divisibility gives a proper factor.

H1 asks only for a shift satisfying one of these residues. H2 asks
to increase the least prime factor if p is composite. Every prime
factor exceeds m+2, so H2 concerns only shifts with (m+3)² ≤ p.
Maximizing the least prime factor yields a prime candidate. Conversely,
the smaller prime factor of either composite member suffices for both
hypotheses. The theorem unbounded constructs infinitely many indices
in this branch for which a prime candidate exists unconditionally.

Parent https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a090660.R1.lean
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a090660_R1_H2_R1

theorem reflected {p d m : ℕ} (hp : p.Prime) (hs : d+m+1=p) :
    (d.factorial:ZMod p)*(-1)^m*(m.factorial:ZMod p) = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction m generalizing d with
  | zero =>
    rw [show d=p-1 by omega]
    simp [ZMod.wilsons_lemma]
  | succ m ih =>
    have ih' := ih (d:=d+1) (by omega)
    have sum : ((d:ZMod p)+1)+((m:ZMod p)+1)=0 := by
      have h := ZMod.natCast_self p
      conv_lhs at h => arg 1;rw [← hs]
      push_cast at h
      linear_combination h
    rw [Nat.factorial_succ d] at ih'
    push_cast at ih'
    rw [eq_neg_of_add_eq_zero_left sum] at ih'
    rw [Nat.factorial_succ m, pow_succ]
    push_cast
    linear_combination ih'

theorem right_factor {p n m : ℕ} (hp : p.Prime) (hs : n+m+2=p)
    (hm : Even m) (hd : m.factorial ≡ 1 [MOD p]) :
    p ∣ (n+1).factorial + 1 := by
  have h := reflected (d:=n+1) (m:=m) hp (by omega)
  have h' := (ZMod.natCast_eq_natCast_iff ..).mpr hd
  rw [hm.neg_pow,one_pow,h',Nat.cast_one,mul_one,mul_one] at h
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  rw [h,neg_add_cancel]

theorem left_factor {p n m : ℕ} (hp : p.Prime) (hs : n+m+2=p)
    (hm : Even m) (hd : p ∣ (m+1).factorial + 1) :
    p ∣ n.factorial + 1 := by
  have h := reflected (d:=n) (m:=m+1) hp (by omega)
  have h' := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at h'
  rw [pow_succ,hm.neg_pow,one_pow,eq_neg_of_add_eq_zero_left h'] at h
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  linear_combination h

theorem prime_two_mod_three (N : ℕ) (h : N%3=2) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p∣N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
    by_cases h2 : p%3=2
    · exact ⟨p,hp,h2,hd⟩
    obtain ⟨q,hq⟩ := hd
    have hp' := hp.two_le
    have qpos : 0 < q := by
      by_contra! hq'
      obtain rfl : q=0 := by omega
      simp at hq
      omega
    have qlt : q<N := by nlinarith
    rw [hq,Nat.mul_mod] at h
    have qmod : q%3=2 := by
      rcases (show p%3=0 ∨ p%3=1 by omega) with h0|h1
      · rw [h0,zero_mul] at h; omega
      rw [h1,one_mul,Nat.mod_mod] at h
      exact h
    obtain ⟨r,hr,hr3,hrq⟩ := ih q qlt qmod
    exact ⟨r,hr,hr3,hq.symm ▸ dvd_mul_of_dvd_right hrq p⟩

/-- Take M=6B+11, m=M!+2. A prime p=2 mod 3 dividing m!−1
gives d=p−m−1 even and 2 mod 3. If d≤M+2, then d+3≤M and
d+3 divides both M! and p=M!+d+3. Hence n=d−1 exceeds B. -/
theorem unbounded (B : ℕ) :
    ∃ n m p : ℕ, B<n ∧ 5≤n ∧ Odd n ∧ ¬(n+2).Prime ∧
      Even m ∧ p=n+m+2 ∧ p.Prime ∧ m.factorial ≡ 1 [MOD p] ∧
      p < n.factorial+1 ∧ p ∣ (n+1).factorial+1 := by
  let M := 6*B+11
  have M7 : 7≤M := by unfold M; omega
  have Mf : 7 ≤ M.factorial := M7.trans (Nat.self_le_factorial _)
  have Meven := Nat.dvd_factorial (by decide : 0<2) (show 2≤M by omega)
  have Mthree := Nat.dvd_factorial (by decide : 0<3) (show 3≤M by omega)
  let m := M.factorial+2
  have m9 : 9 ≤ m := by unfold m; omega
  have hm : Even m := even_iff_two_dvd.mpr (by unfold m; omega)
  have mthree := Nat.dvd_factorial (by decide : 0<3) (show 3 ≤ m by omega)
  have mf : 9 ≤ m.factorial := m9.trans (Nat.self_le_factorial _)
  obtain ⟨p,hp,hp3,hpdiv⟩ := prime_two_mod_three (m.factorial-1) (by omega)
  have hpm : m<p := by
    by_contra! hh
    have h1 := Nat.dvd_factorial hp.pos hh
    have h2 := Nat.dvd_sub h1 hpdiv
    rw [show m.factorial-(m.factorial-1)=1 by omega] at h2
    exact hp.ne_one (Nat.dvd_one.mp h2)
  have hpo := hp.odd_of_ne_two (by omega)
  let d := p-m-1
  have hd : p=d+m+1 := by unfold d;omega
  have large : M+2<d := by
    by_contra! hsmall
    have small : d+3≤M := by
      have hpo' := Nat.odd_iff.mp hpo
      have hM : M=6*B+11 := rfl
      have hmdef : m=M.factorial+2 := rfl
      omega
    have hdp : d+3 ∣ p := by
      rw [hd,show d+m+1=M.factorial+(d+3) by unfold m; ring]
      exact dvd_add (Nat.dvd_factorial (by omega) small) (dvd_refl _)
    rcases hp.eq_one_or_self_of_dvd _ hdp with h|h <;> omega
  let n := d-1
  have dn : d=n+1 := by unfold n; omega
  have sn : n+m+2=p := by omega
  have n5 : 5≤n := by omega
  have no : Odd n := by
    have hpo' := Nat.odd_iff.mp hpo
    apply Nat.odd_iff.mpr
    unfold m at sn
    omega
  have n2 : ¬(n+2).Prime := by
    intro hp2
    have h3 : 3∣n+2 := by unfold m at sn;omega
    rcases hp2.eq_one_or_self_of_dvd _ h3 with h|h <;> omega
  have modp : m.factorial ≡ 1 [MOD p] :=
    (Nat.modEq_iff_dvd' (show 1 ≤ m.factorial by omega)).mpr hpdiv |>.symm
  have proper : p<n.factorial+1 := by
    have le : M.factorial≤(n-1).factorial := Nat.factorial_le (by omega)
    have nf : n.factorial=n*(n-1).factorial := by
      have h := Nat.factorial_succ (n-1)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h
    rw [nf]
    unfold m at sn
    nlinarith
  exact ⟨n,m,p,by unfold M at large; omega,n5,no,n2,hm,sn.symm,hp,modp,proper,
    right_factor hp sn hm modp⟩

theorem reverse_right {p n m : ℕ} (hp : p.Prime) (hs : n+m+2=p)
    (hm : Even m) (hd : p ∣ (n+1).factorial+1) :
    m.factorial ≡ 1 [MOD p] := by
  have h := reflected (d:=n+1) (m:=m) hp (by omega)
  have h' := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at h'
  rw [hm.neg_pow,one_pow,eq_neg_of_add_eq_zero_left h'] at h
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_one]
  linear_combination -h

theorem reverse_left {p n m : ℕ} (hp : p.Prime) (hs : n+m+2=p)
    (hm : Even m) (hd : p ∣ n.factorial+1) :
    p ∣ (m+1).factorial + 1 := by
  have h := reflected (d:=n) (m:=m+1) hp (by omega)
  have h' := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at h'
  rw [pow_succ,hm.neg_pow,one_pow,eq_neg_of_add_eq_zero_left h'] at h
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  linear_combination h

theorem above_index {p k : ℕ} (hp : p.Prime) (hd : p∣k.factorial+1) : k<p := by
  by_contra! h
  have h1 := Nat.dvd_factorial hp.pos h
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp hd))

/-- Every prime factor of a candidate exceeds m+2. -/
theorem factor_bound {p r m : ℕ} (hm : Even m) (hm0 : 0 < m)
    (hr : r.Prime) (hrp : r∣p)
    (hd : m.factorial ≡ 1 [MOD p] ∨ p ∣ (m+1).factorial+1) : m+3 ≤ r := by
  have hm2 : 2 ≤ m := by obtain ⟨k,hk⟩ := hm; omega
  have rbig : m+1<r := by
    rcases hd with h|h
    · have hmod : m.factorial ≡ 1 [MOD r] := h.of_dvd hrp
      have h1 := (ZMod.natCast_eq_natCast_iff ..).mpr hmod
      rw [Nat.cast_one] at h1
      have mr : m<r := by
        by_contra! hrm
        have h0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_factorial hr.pos hrm)
        have hd1 := (ZMod.natCast_eq_zero_iff 1 r).mp (by rw [Nat.cast_one,←h1,h0])
        exact hr.ne_one (Nat.dvd_one.mp hd1)
      by_contra! hsmall
      let _ : Fact r.Prime := ⟨hr⟩
      have hw := ZMod.wilsons_lemma r
      rw [show r-1=m by omega, h1] at hw
      have h2 : ((2:ℕ):ZMod r)=0 := by push_cast;linear_combination hw
      have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp h2)
      omega
    exact above_index hr (hrp.trans h)
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
  omega

/-- A composite candidate can occur only in the short range. -/
theorem short_shift {p m : ℕ} (hp : 2≤p) (hnp : ¬p.Prime) (hm : Even m) (hm0 : 0 < m)
    (hd : m.factorial ≡ 1 [MOD p] ∨ p ∣ (m+1).factorial+1) :
    m+3 ≤ p.minFac ∧ (m+3)^2 ≤ p := by
  have h := factor_bound hm hm0 (Nat.minFac_prime (by omega)) (Nat.minFac_dvd p) hd
  exact ⟨h,(Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hnp)⟩

/-- In the reverse direction the smaller prime factor always fits inside the
common cutoff n!+1, even when the composite number is (n+1)!+1. -/
theorem small_prime_factor {n a : ℕ} (hn : 5≤n) (ha : 2≤a)
    (hle : a ≤ (n+1).factorial+1) (hc : ¬a.Prime) :
    ∃ p : ℕ, p.Prime ∧ p∣a ∧ p<n.factorial+1 := by
  have h := Nat.minFac_sq_le_self (show 0<a by omega) hc
  have hnf := Nat.self_le_factorial n
  rw [Nat.factorial_succ] at hle
  refine ⟨a.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,?_⟩
  by_contra! hbig
  nlinarith [Nat.pow_le_pow_left hbig 2]

/-- Construct a prime shift from a composite member of the pair. -/
theorem prime_shift {n : ℕ} (hn : 5≤n) (ho : Odd n) (h2 : ¬(n+2).Prime)
    (hc : ¬(n.factorial+1).Prime ∨ ¬((n+1).factorial+1).Prime) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ n+m+2<n.factorial+1 ∧ (n+m+2).Prime ∧
      (m.factorial ≡ 1 [MOD n+m+2] ∨ n+m+2 ∣ (m+1).factorial+1) := by
  have aux : ∃ p : ℕ, p.Prime ∧ p<n.factorial+1 ∧
      (p∣n.factorial+1 ∨ p∣(n+1).factorial+1) := by
    rcases hc with h|h
    · obtain ⟨p,hp,hd,hlt⟩ := small_prime_factor hn
        (Nat.succ_le_succ (Nat.factorial_pos n))
        (Nat.succ_le_succ (Nat.factorial_le (by omega))) h
      exact ⟨p,hp,hlt,Or.inl hd⟩
    obtain ⟨p,hp,hd,hlt⟩ := small_prime_factor hn
      (Nat.succ_le_succ (Nat.factorial_pos (n+1))) le_rfl h
    exact ⟨p,hp,hlt,Or.inr hd⟩
  obtain ⟨p,hp,hlt,hd⟩ := aux
  have np : n<p := by
    rcases hd with h|h
    · exact above_index hp h
    have := above_index hp h
    omega
  have hpo := hp.odd_of_ne_two (by omega)
  have neq : p ≠ n+2 := by rintro rfl;exact h2 hp
  obtain ⟨i,hi⟩ := ho
  obtain ⟨j,hj⟩ := hpo
  let m := p-n-2
  have hme : Even m := ⟨j-i-1,by unfold m;omega⟩
  have eq : n+m+2=p := by unfold m;omega
  refine ⟨m,by omega,hme,by omega,eq.symm ▸ hp,?_⟩
  rw [eq]
  exact hd.elim (fun h => Or.inr (reverse_left hp eq hme h))
    (fun h => Or.inl (reverse_right hp eq hme h))

/-- Find a positive even shift with one of the reflected residues. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ¬ (n+2).Prime →
    ∃ m : ℕ, 0 < m ∧ Even m ∧ n+m+2 < n.factorial+1 ∧
      (m.factorial ≡ 1 [MOD n+m+2] ∨ n+m+2 ∣ (m+1).factorial+1)

/-- Improve a composite candidate. Only the range (m+3)² ≤ n+m+2 needs attention. -/
def H2 : Prop :=
  ∀ n m : ℕ, 5 ≤ n → Odd n → ¬ (n+2).Prime →
    0 < m → Even m → n+m+2 < n.factorial+1 →
    m+3 ≤ (n+m+2).minFac → (n+m+2).minFac^2 ≤ n+m+2 →
    (m.factorial ≡ 1 [MOD n+m+2] ∨ n+m+2 ∣ (m+1).factorial+1) →
    ∃ j : ℕ, 0 < j ∧ Even j ∧ n+j+2 < n.factorial+1 ∧
      (j.factorial ≡ 1 [MOD n+j+2] ∨ n+j+2 ∣ (j+1).factorial+1) ∧
      (n+m+2).minFac < (n+j+2).minFac

/-- The two hypotheses do not impose anything stronger than the parent.
A proper prime factor yields a shift better than every composite candidate. -/
theorem converse (h : OMA.R_oeis_a090660_R1.H2) : H1 ∧ H2 := by
  have aux (n : ℕ) (hn : 5≤n) (ho : Odd n) (h2 : ¬(n+2).Prime) :
      ∃ m : ℕ, 0 < m ∧ Even m ∧ n+m+2<n.factorial+1 ∧ (n+m+2).Prime ∧
        (m.factorial ≡ 1 [MOD n+m+2] ∨ n+m+2 ∣ (m+1).factorial+1) := by
    apply prime_shift hn ho h2
    by_cases hp : (n.factorial+1).Prime
    · exact Or.inr (h n hn ho h2 hp)
    exact Or.inl hp
  constructor
  · intro n hn ho h2
    obtain ⟨m,h0,hm,hl,_,hd⟩ := aux n hn ho h2
    exact ⟨m,h0,hm,hl,hd⟩
  · intro n m hn ho h2 _ _ _ hlo hhi _
    obtain ⟨j,h0,hj,hl,hp,hd⟩ := aux n hn ho h2
    refine ⟨j,h0,hj,hl,hd,?_⟩
    rw [hp.minFac_eq]
    have small : (n+m+2).minFac ≤ n := by
      by_contra! bad
      nlinarith [Nat.pow_le_pow_left (show n+1 ≤ (n+m+2).minFac by omega) 2]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a090660_R1.H2 := by
  intro cover improve n hn ho h2 hp hq
  classical
  let good := fun m : ℕ => 0 < m ∧ Even m ∧ n+m+2 < n.factorial+1 ∧
    (m.factorial ≡ 1 [MOD n+m+2] ∨ n+m+2 ∣ (m+1).factorial+1)
  let S := (Finset.range n.factorial).filter good
  have mem (m : ℕ) (hm : good m) : m ∈ S := by
    have := hm.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm⟩
  have sne : S.Nonempty := by
    obtain ⟨m,hm⟩ := cover n hn ho h2
    exact ⟨m,mem m hm⟩
  obtain ⟨m,hm,best⟩ := Finset.exists_max_image S (fun j => (n+j+2).minFac) sne
  obtain ⟨h0,he,hlt,hd⟩ := (Finset.mem_filter.mp hm).2
  have hprime : (n+m+2).Prime := by
    by_contra hnprime
    have hlow := (short_shift (by omega) hnprime he h0 hd).1
    have hhigh := Nat.minFac_sq_le_self (by omega) hnprime
    obtain ⟨j,hj0,hje,hjl,hjd,better⟩ := improve n m hn ho h2 h0 he hlt hlow hhigh hd
    exact (not_le_of_gt better) (best j (mem j ⟨hj0,hje,hjl,hjd⟩))
  rcases hd with hr|hl
  · have hle := Nat.factorial_le (show n≤n+1 by omega)
    exact Nat.not_prime_of_dvd_of_lt (right_factor hprime rfl he hr)
      hprime.two_le (by omega) hq
  exact Nat.not_prime_of_dvd_of_lt (left_factor hprime rfl he hl) hprime.two_le hlt hp

end OMA.R_oeis_a090660_R1_H2_R1
