import FormalConjectures.ErdosProblems.«368»
import Mathlib.NumberTheory.Pell

section
open Pell Pell.Solution₁ Finset Filter
open scoped Classical

variable {d : ℤ}

private lemma exp_ (a : Solution₁ d) (k : ℕ) : ∃ u v : ℤ, (a ^ (k + 1)).x = a.x ^ (k + 1) + a.y ^ 2 * u ∧ (a ^ (k + 1)).y = a.y * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    refine ⟨u * a.x + d * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v), u + v * a.x, ?_, ?_⟩
    · rw [pow_succ a, x_mul, hu, hv, pow_succ a.x]; ring
    · rw [pow_succ a, y_mul, hu, hv, pow_succ a.x]; push_cast; ring

private lemma ydp (a : Solution₁ d) : ∀ k, a.y ∣ (a ^ k).y
  | 0 => by simp
  | k + 1 => let ⟨_, _, _, hy⟩ := exp_ a k; ⟨_, hy⟩

private lemma pY {a : Solution₁ d} (hx : 0 < a.x) (hy : 0 < a.y) {n : ℕ} (hn : n ≠ 0) : 0 < (a ^ n).y :=
  let ⟨_, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn; hk ▸ y_pow_succ_pos hx hy _

private lemma vp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : Solution₁ d) (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p : ℤ) ∣ a.y) :
    (a ^ q).y.natAbs.factorization p = a.y.natAbs.factorization p + q.factorization p := by
  have hpz := Nat.prime_iff_prime_int.1 hp
  have hpx : ¬ (p : ℤ) ∣ a.x := fun hh => hpz.not_dvd_one (by
    rw [← a.prop, sq, sq]
    exact dvd_sub (hh.mul_right _) ((hd.mul_right _).mul_left _))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero; obtain ⟨_, v, _, hyq⟩ := exp_ a k
  change q = k + 1 at hk; rw [← hk] at hyq; have hxy := pY hx hy hq.ne_zero
  rw [hyq, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.2 hy.ne')
    (Int.natAbs_ne_zero.2 (right_ne_zero_of_mul (hyq ▸ hxy.ne' : a.y * _ ≠ 0))), Finsupp.add_apply]
  congr 1; obtain ⟨w, hw⟩ := hd
  have hxn : ¬ (p : ℤ) ∣ a.x ^ k := fun hh => hpx (hpz.dvd_of_dvd_pow hh); clear hk
  by_cases he : p = q
  · subst q; have hz : (p : ℤ) * a.x ^ k + a.y ^ 2 * v = p * (a.x ^ k + p * w ^ 2 * v) := by rw [hw]; ring
    have hn := fun hh => hxn ((dvd_add_left (⟨w ^ 2 * v, by ring⟩ : (p : ℤ) ∣ p * w ^ 2 * v)).1 hh)
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hp.ne_zero (Int.natAbs_ne_zero.2 fun hh => hn (by rw [hh]; exact dvd_zero _)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun hh => hn (Int.natCast_dvd.2 hh)), add_zero]
  · have hnq := fun hh => he (((Nat.dvd_prime hq).1 hh).resolve_left hp.ne_one)
    have hn := fun hh =>
      (hpz.dvd_or_dvd ((dvd_add_left ((dvd_pow (⟨w, hw⟩ : (p : ℤ) ∣ a.y) (by decide : 2 ≠ 0)).mul_right v)).1 hh)).elim (fun hq => hnq (Int.natCast_dvd_natCast.1 hq)) hxn
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hh => hn (Int.natCast_dvd.2 hh)), Nat.factorization_eq_zero_of_not_dvd hnq]

private lemma vpw {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) (a : Solution₁ d) (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p : ℤ) ∣ a.y) :
    (a ^ n).y.natAbs.factorization p = a.y.natAbs.factorization p + n.factorization p := by
  induction n using Nat.recOnMul generalizing a with
  | zero => contradiction
  | one => simp
  | prime q hq => exact vp hp hq a hx hy hd
  | mul n m ih jh =>
    have ⟨hn, hm⟩ := mul_ne_zero_iff.1 hn
    rw [pow_mul, jh hm _ (x_pow_pos hx n) (pY hx hy hn) (hd.trans (ydp a n)), ih hn _ hx hy hd, Nat.factorization_mul hn hm, Finsupp.add_apply, add_assoc]

private lemma gr (a : Solution₁ d) (h : IsFundamental a) (n : ℕ) : (n : ℤ) ^ 2 ≤ 4 * (a ^ n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : 0 ≤ (a ^ n).y := by grind
    have := mul_le_mul_of_nonneg_left h.1 hy; have := Int.mul_pos (x_pow_pos h.x_pos n) h.2.1
    rw [pow_succ a, y_mul]; push_cast; nlinarith [sq_nonneg ((n : ℤ) - 1)]

private lemma bi {a : Solution₁ d} (h : IsFundamental a) (K : ℕ) : ∃ B : ℕ, ∀ n : ℕ, 0 < n → (a ^ n).y.natAbs.primeFactors ⊆ range K → n ≤ B := by
  let rk (p : ℕ) := if he : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (a ^ k).y then he.choose else 1
  have rkp p : 0 < rk p := by
    dsimp [rk]; split
    · rename_i hh; exact hh.choose_spec.1
    · decide
  let m := ∏ p ∈ range K, rk p; have hm : 0 < m := prod_pos fun p _ => rkp p; have hmy := pY h.x_pos h.2.1 hm.ne'
  refine ⟨4 * (a ^ m).y.natAbs, fun n hn hs => ?_⟩; have hny := pY h.x_pos h.2.1 hn.ne'
  have dvd := (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.2 hny.ne') (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hmy.ne') hn.ne')).1 fun p => by
    by_cases hf : p ∈ (a ^ n).y.natAbs.primeFactors
    · obtain ⟨hp, hnp, _⟩ := Nat.mem_primeFactors.1 hf
      have ex : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (a ^ k).y := ⟨n, hn, Int.natCast_dvd.2 hnp⟩
      have hd : (p : ℤ) ∣ (a ^ rk p).y := by grind
      have hdiv : rk p ∣ m := dvd_prod_of_mem rk (hs hf); obtain ⟨j, hj⟩ := hdiv
      have hd' : (p : ℤ) ∣ (a ^ m).y := by rw [hj, pow_mul]; exact hd.trans (ydp _ _)
      have hbig := pY h.x_pos h.2.1 (Nat.mul_ne_zero hn.ne' hm.ne')
      have hh := (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.2 hny.ne') (Int.natAbs_ne_zero.2 hbig.ne')).2 (by rw [pow_mul]; exact Int.natAbs_dvd_natAbs.2 (ydp _ _)) p
      rw [Nat.mul_comm n m, pow_mul, vpw hp n hn.ne' _ (x_pow_pos h.x_pos _) hmy hd'] at hh
      rwa [Nat.factorization_mul (Int.natAbs_ne_zero.2 hmy.ne') hn.ne', Finsupp.add_apply]
    · simp [Finsupp.notMem_support_iff.1 (show p ∉ (a ^ n).y.natAbs.factorization.support from hf)]
  have hh := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.2 hmy.ne') hn) dvd
  have hg : n ^ 2 ≤ 4 * (a ^ n).y.natAbs := by
    have hr := gr a h n
    rw [← Int.natAbs_of_nonneg hny.le] at hr
    exact_mod_cast hr
  exact Nat.le_of_mul_le_mul_right (by nlinarith only [hh, hg]) hn

private lemma bx (d : ℤ) (K : ℕ) : ∃ B : ℕ, ∀ a : Solution₁ d, 1 < a.x → 0 < a.y → a.y.natAbs.primeFactors ⊆ range K → a.x.natAbs ≤ B := by
  by_cases hex : ∃ g : Solution₁ d, IsFundamental g
  · obtain ⟨g, hg⟩ := hex; obtain ⟨B, hB⟩ := bi hg K
    refine ⟨(range (B + 1)).sup fun i => (g ^ i).x.natAbs, fun a hx hy hs => ?_⟩
    obtain ⟨n, rfl⟩ := hg.eq_pow_of_nonneg (by omega) hy.le
    exact le_sup (f := fun i => (g ^ i).x.natAbs) (mem_range.2 (Nat.lt_succ_of_le (hB n (by cases n with | zero => simp at hx | succ n => omega) hs)))
  · exact ⟨0, fun a hx _ _ => (hex (IsFundamental.exists_of_not_isSquare (d_pos_of_one_lt_x hx) (d_nonsquare_of_one_lt_x hx))).elim⟩

theorem OMA.solution : type_of% @Erdos368.erdos_368.variants.tendsto := tendsto_atTop_atTop.2 fun K => by
  choose B hB using fun (e : ℕ) => bx (4 * (e : ℤ)) K
  -- Take the bound over squarefree kernels directly, indexed by prime subsets.
  let F (s : Finset ℕ) := B (∏ p ∈ s, p)
  let C := (range K).powerset.sup F
  refine ⟨C + 1, fun n hn => by_contra fun hf => ?_⟩; push Not at hf
  have hn0 : 0 < n := by omega
  have hN : 0 < n * (n + 1) := by positivity
  obtain ⟨e, b, he, hb, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hs {m : ℕ} (hd : m ∣ n * (n + 1)) : m.primeFactors ⊆ range K := by
    intro p hp
    obtain ⟨h, hpm, _⟩ := Nat.mem_primeFactors.1 hp
    exact mem_range.2 ((Nat.le_maxPrimeFac hN.ne' h (hpm.trans hd)).trans_lt hf)
  have heC : B e ≤ C := by
    have hm := hs (heq ▸ dvd_mul_left e (b ^ 2) : e ∣ n * (n + 1))
    simpa [F, Nat.prod_primeFactors_of_squarefree hsq] using le_sup (f := F) (mem_powerset.2 hm)
  have heqZ : (b : ℤ) ^ 2 * e = (n : ℤ) * (n + 1) := mod_cast heq
  let a : Solution₁ (4 * (e : ℤ)) := Solution₁.mk (2 * (n : ℤ) + 1) b (by nlinarith only [heqZ])
  have hpr := hs (heq ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).mul_right e : b ∣ n * (n + 1))
  have hbound := (hB e a (by change 1 < 2 * (n : ℤ) + 1; omega)
    (by change 0 < (b : ℤ); exact_mod_cast hb) (by simpa [a] using hpr)).trans heC
  change (2 * (n : ℤ) + 1).natAbs ≤ C at hbound; omega

end
