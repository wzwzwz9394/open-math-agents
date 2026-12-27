import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1

-- Credit: @ywy0728qq-eng
/-
Consider the primes of the target above 31, with cutoff zero. Join p to r
when r+1 = 2^k p for k ≥ 3. Each r has at most one predecessor, since p
is an odd prime. This graph needs no bound on the length of arbitrary
Cunningham chains or on the exponent of 2 in n.

The two endpoints are 1 modulo 3, so k is odd. Modulo 5, an edge starting
in class 1 goes to 1 or 2, class 2 goes to 3, and class 3 stays in 3.
Class 4 cannot be entered. Inside class 1, k = 5 decreases the residue
modulo 31. Inside class 3, k = 3 decreases the residue modulo 7.
Consequently a rank in [0,38] strictly decreases except for the two
kinds of large jumps in H2 and H3. H1 counts terminals. Summing the
decrease gives a bound without assuming that either small jump is rare.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    ∀ D : Finset ℕ, (∀ p ∈ D, p ∈ T ∧ p % 24 = 7 ∧ 31 < p ∧
      (∃ j : ℕ, 3 ≤ j ∧ (p+1 = 2^j ∨ ∃ q ∈ T, q % 3 = 1 ∧ p+1 = 2^j*q)) ∧
      ¬ ∃ r ∈ T, r % 24 = 7 ∧ ∃ k : ℕ, 3 ≤ k ∧ r+1 = 2^k*p) → D.card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    ∀ D : Finset ℕ, (∀ p ∈ D, p ∈ T ∧ p % 24 = 7 ∧ 31 < p ∧
      (∃ j : ℕ, 3 ≤ j ∧ (p+1 = 2^j ∨ ∃ q ∈ T, q % 3 = 1 ∧ p+1 = 2^j*q)) ∧
      p % 5 = 1 ∧ ∃ r ∈ T, r % 24 = 7 ∧ r % 5 = 1 ∧ p % 31 ≤ r % 31 ∧
        ∃ k : ℕ, 9 ≤ k ∧ k % 4 = 1 ∧ r+1 = 2^k*p) → D.card ≤ B

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    ∀ D : Finset ℕ, (∀ p ∈ D, p ∈ T ∧ p % 24 = 7 ∧ 31 < p ∧
      (∃ j : ℕ, 3 ≤ j ∧ (p+1 = 2^j ∨ ∃ q ∈ T, q % 3 = 1 ∧ p+1 = 2^j*q)) ∧
      p % 5 = 3 ∧ ∃ r ∈ T, r % 24 = 7 ∧ r % 5 = 3 ∧ p % 7 ≤ r % 7 ∧
        ∃ k : ℕ, 7 ≤ k ∧ k % 4 = 3 ∧ r+1 = 2^k*p) → D.card ≤ C

/-- A source prime above 31 has nonzero residue at the three small moduli. -/
theorem nz_mod {p d : ℕ} (hp : p.Prime) (h : 31 < p) (lo : 1 < d) (hi : d ≤ 31) :
    p % d ≠ 0 := by
  intro e
  have hd := Nat.dvd_of_mod_eq_zero e
  rcases (Nat.dvd_prime hp).mp hd with hd | hd <;> omega

theorem power_residues {p r k : ℕ} (hp : p % 24 = 7) (hr : r % 24 = 7)
    (he : r+1 = 2^k*p) :
    (k % 4 = 1 ∧ 2^k % 5 = 2) ∨ (k % 4 = 3 ∧ 2^k % 5 = 3) := by
  have red (d : ℕ) (hd : 2^4 % d = 1) (ho : 1 % d = 1) : 2^k % d = 2^(k%4) % d := by
    calc
      _ = (2^(k%4) * (2^4)^(k/4)) % d := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_mod, Nat.pow_mod (2^4), hd, one_pow, ho]
        simp
  have h5 := red 5 (by decide) (by decide)
  have e := congrArg (fun x : ℕ => x % 3) he
  rw [Nat.mul_mod, red 3 (by decide) (by decide), show p % 3 = 1 by omega] at e
  have ks : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases ks with h | h | h | h <;> rw [h] at e h5 <;> norm_num at e h5 <;> omega

set_option maxHeartbeats 1600000 in
/-- The only failures of strict descent are large jumps within a single class. -/
theorem rank_step {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (bp : 31 < p)
    (ap : p % 24 = 7) (ar : r % 24 = 7) (hk : 3 ≤ k) (he : r+1 = 2^k*p) :
    let w := fun x : ℕ => if x % 5 = 1 then 7 + x % 31 else
      if x % 5 = 2 then 7 else if x % 5 = 3 then x % 7 else 38
    w r < w p ∨
      (p % 5 = 1 ∧ r % 5 = 1 ∧ p % 31 ≤ r % 31 ∧ 9 ≤ k ∧ k % 4 = 1) ∨
      (p % 5 = 3 ∧ r % 5 = 3 ∧ p % 7 ≤ r % 7 ∧ 7 ≤ k ∧ k % 4 = 3) := by
  intro w
  have br : 31 < r := by
    have : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    have := Nat.mul_le_mul_right p this
    omega
  have p5 := nz_mod hp bp (by decide : 1 < 5) (by decide)
  have r5 := nz_mod hr br (by decide : 1 < 5) (by decide)
  have p7 := nz_mod hp bp (by decide : 1 < 7) (by decide)
  have p31 := nz_mod hp bp (by decide : 1 < 31) (by decide)
  have e := congrArg (fun x : ℕ => x % 5) he
  rw [Nat.mul_mod] at e
  have a : k = 5 → r % 31 < p % 31 := by
    intro h
    rw [h] at he
    norm_num at he
    omega
  have b : k = 3 → r % 7 < p % 7 := by
    intro h
    rw [h] at he
    norm_num at he
    omega
  rcases power_residues ap ar he with ⟨u,v⟩ | ⟨u,v⟩
  · rw [v] at e
    have cases5 : (p % 5 = 1 ∧ r % 5 = 1) ∨ (p % 5 = 2 ∧ r % 5 = 3) ∨
        (p % 5 = 4 ∧ r % 5 = 2) := by
      have table : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 →
          (y.val+1) % 5 = (2*x.val) % 5 →
          (x.val = 1 ∧ y.val = 1) ∨ (x.val = 2 ∧ y.val = 3) ∨ (x.val = 4 ∧ y.val = 2) := by
        decide
      rw [Nat.add_mod] at e
      exact table ⟨p % 5, Nat.mod_lt _ (by decide)⟩ ⟨r % 5, Nat.mod_lt _ (by decide)⟩ p5 r5 e
    rcases cases5 with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
    · by_cases lo : p % 31 ≤ r % 31
      · right; left
        exact ⟨i, j, lo, by have hne : k ≠ 5 := fun h => (not_lt.mpr lo) (a h); omega, u⟩
      · left
        simp only [w, i, j, if_true]
        omega
    · left
      simp [w, i, j]
      omega
    · left
      simp [w, i, j]
  · rw [v] at e
    have cases5 : (p % 5 = 1 ∧ r % 5 = 2) ∨ (p % 5 = 3 ∧ r % 5 = 3) ∨
        (p % 5 = 4 ∧ r % 5 = 1) := by
      have table : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 →
          (y.val+1) % 5 = (3*x.val) % 5 →
          (x.val = 1 ∧ y.val = 2) ∨ (x.val = 3 ∧ y.val = 3) ∨ (x.val = 4 ∧ y.val = 1) := by
        decide
      rw [Nat.add_mod] at e
      exact table ⟨p % 5, Nat.mod_lt _ (by decide)⟩ ⟨r % 5, Nat.mod_lt _ (by decide)⟩ p5 r5 e
    rcases cases5 with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
    · left
      simp [w, i, j]
      omega
    · by_cases lo : p % 7 ≤ r % 7
      · right; right
        exact ⟨i, j, lo, by have hne : k ≠ 3 := fun h => (not_lt.mpr lo) (b h); omega, u⟩
      · left
        simp [w, i, j]
        omega
    · left
      simp [w, i, j]
      omega

/-- Count the nonexceptional vertices by the decrease of a bounded rank.
Different source primes cannot share a successor. -/
theorem rank_count (S B : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∀ x, w x ≤ 38) (pr : ∀ x ∈ S, x.Prime ∧ 31 < x)
    (step : ∀ x ∈ S \ B, ∃ y ∈ S, w y < w x ∧ ∃ k : ℕ, y+1 = 2^k*x) :
    S.card ≤ 39 * B.card := by
  classical
  let D := S \ B
  choose! f hf using step
  have sub : D.image f ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hf x hx).1
  have inj : Set.InjOn f ↑D := by
    intro x hx y hy eq
    obtain ⟨px, bx⟩ := pr x (mem_sdiff.mp hx).1
    obtain ⟨py, _⟩ := pr y (mem_sdiff.mp hy).1
    obtain ⟨k, ex⟩ := (hf x hx).2.2
    obtain ⟨l, ey⟩ := (hf y hy).2.2
    have hd : x ∣ 2^l*y := by
      rw [← ey, ← eq, ex]
      exact dvd_mul_left x _
    rcases px.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) (px.dvd_of_dvd_pow h)
      omega
    · exact (Nat.prime_dvd_prime_iff_eq px py).mp h
  have dif : (∑ y ∈ D.image f, w y) + D.card ≤ ∑ x ∈ D, w x := by
    rw [sum_image inj]
    simpa [sum_add_distrib] using
      (sum_le_sum (s := D) (f := fun x => w (f x) + 1) (g := w)
        (fun x hx => (hf x hx).2.1))
  have rest : (∑ y ∈ S \ D.image f, w y) ≤ (S \ D.image f).card * 38 := by
    simpa using (sum_le_sum (s := S \ D.image f) (f := w) (g := fun _ => 38)
      (fun x _ => hw x))
  have total : (∑ y ∈ S \ D.image f, w y) + (∑ y ∈ D.image f, w y) = ∑ y ∈ S, w y :=
    sum_sdiff sub
  have ds : D ⊆ S := sdiff_subset
  have bound : (∑ x ∈ D, w x) ≤ ∑ y ∈ S, w y :=
    sum_le_sum_of_subset_of_nonneg ds (fun _ _ _ => Nat.zero_le _)
  have card : S.card ≤ D.card + B.card := by
    have sc : S ⊆ D ∪ B := by
      intro x hx
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
    exact (card_le_card sc).trans (card_union_le ..)
  rw [card_sdiff_of_subset sub, card_image_of_injOn inj] at rest
  omega

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨0, 2 + 39*(A+B+C), ?_⟩
  intro n hn hfour T E hE
  let S := T.filter (fun p => p % 24 = 7 ∧ 31 < p ∧
    ∃ j : ℕ, 3 ≤ j ∧ (p+1 = 2^j ∨ ∃ q ∈ T, q % 3 = 1 ∧ p+1 = 2^j*q))
  let L := S.filter (fun p =>
    ¬ ∃ r ∈ T, r % 24 = 7 ∧ ∃ k : ℕ, 3 ≤ k ∧ r+1 = 2^k*p)
  let U := S.filter (fun p =>
    p % 5 = 1 ∧ ∃ r ∈ T, r % 24 = 7 ∧ r % 5 = 1 ∧ p % 31 ≤ r % 31 ∧
      ∃ k : ℕ, 9 ≤ k ∧ k % 4 = 1 ∧ r+1 = 2^k*p)
  let V := S.filter (fun p =>
    p % 5 = 3 ∧ ∃ r ∈ T, r % 24 = 7 ∧ r % 5 = 3 ∧ p % 7 ≤ r % 7 ∧
      ∃ k : ℕ, 7 ≤ k ∧ k % 4 = 3 ∧ r+1 = 2^k*p)
  have l : L.card ≤ A := by
    apply hA n hn hfour
    intro p hp
    obtain ⟨hs, last⟩ := mem_filter.mp hp
    obtain ⟨ht, ap, bp, src⟩ := mem_filter.mp hs
    exact ⟨ht, ap, bp, src, last⟩
  have u : U.card ≤ B := by
    apply hB n hn hfour
    intro p hp
    obtain ⟨hs, jump⟩ := mem_filter.mp hp
    obtain ⟨ht, ap, bp, src⟩ := mem_filter.mp hs
    exact ⟨ht, ap, bp, src, jump⟩
  have v : V.card ≤ C := by
    apply hC n hn hfour
    intro p hp
    obtain ⟨hs, jump⟩ := mem_filter.mp hp
    obtain ⟨ht, ap, bp, src⟩ := mem_filter.mp hs
    exact ⟨ht, ap, bp, src, jump⟩
  have exc : (L ∪ U ∪ V).card ≤ A+B+C :=
    (card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add l u)) v)
  have cover : E ⊆ ({7, 31} : Finset ℕ) ∪ S := by
    intro p hp
    by_cases h : p < 32
    · have a := (hE p hp).2.1
      apply mem_union_left
      simp only [mem_insert, mem_singleton]
      omega
    obtain ⟨ht, ap, k, hk, src⟩ := hE p hp
    refine mem_union_right _ (mem_filter.mpr ⟨ht, ap, by omega, k, hk, ?_⟩)
    rcases src with pure | ⟨q, hq, _, aq, eq⟩
    · exact Or.inl pure
    · exact Or.inr ⟨q, hq, aq, eq⟩
  have small := (card_le_card cover).trans (card_union_le ..)
  rw [show ({7, 31} : Finset ℕ).card = 2 by decide] at small
  apply small.trans
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_left 39 exc)
  let w := fun x : ℕ => if x % 5 = 1 then 7 + x % 31 else
    if x % 5 = 2 then 7 else if x % 5 = 3 then x % 7 else 38
  have prime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  apply rank_count S _ w
  · intro x
    dsimp [w]
    split_ifs <;> omega
  · intro x hx
    obtain ⟨ht, _, bx, _⟩ := mem_filter.mp hx
    exact ⟨prime x ht, bx⟩
  intro p hp
  obtain ⟨hs, out⟩ := mem_sdiff.mp hp
  obtain ⟨ht, ap, bp, _⟩ := mem_filter.mp hs
  have hnext : ∃ r ∈ T, r % 24 = 7 ∧ ∃ k : ℕ, 3 ≤ k ∧ r+1 = 2^k*p := by
    by_contra h
    exact out (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs, h⟩)))
  obtain ⟨r, hr, ar, k, hk, he⟩ := hnext
  have br : 31 < r := by
    have : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    have := Nat.mul_le_mul_right p this
    omega
  have rs : r ∈ S :=
    mem_filter.mpr ⟨hr, ar, br, k, hk, Or.inr ⟨p, ht, by omega, he⟩⟩
  rcases rank_step (prime p ht) (prime r hr) bp ap ar hk he with
    drop | ⟨p1, r1, lo, high, res⟩ | ⟨p3, r3, lo, high, res⟩
  · exact ⟨r, rs, drop, k, he⟩
  · have pu : p ∈ U := mem_filter.mpr ⟨hs, p1, r, hr, ar, r1, lo, k, high, res, he⟩
    exact (out (mem_union_left _ (mem_union_right _ pu))).elim
  · have pv : p ∈ V := mem_filter.mpr ⟨hs, p3, r, hr, ar, r3, lo, k, high, res, he⟩
    exact (out (mem_union_right _ pv)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
