import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
A single exceptional set for every depth in the odd-part graph.
For a threshold Z at least max 5 c, at most
  ∑ p ∈ range (Z+1), (c.factorization p + 1)
Fermat roots hit a vertex whose odd part of w+1 has a prime divisor ≤ Z.
Only edges out of nonexceptional vertices are needed up to first contact.
The demand bound gives uniqueness of predecessors on this truncated graph.
Hence a single budget suffices even for trees of unbounded depth.

Every other tree stays in S and avoids small factors. On a unary path,
w ≡ 1 mod 15 forces v₂(w+1) ≡ 1 mod 4 and the same residue for the child.
The Mersenne endpoint or composite odd part alternative follows by descent.
H2 is the remaining open count. The last theorem also proves the converse.

Uses the demand and support lemmas imported by @quenzburn's PR #96901.
The forward residue calculation is inspired by @witeg4's unary grandchildren.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/96901
The setup of the balance, separate divisibilities and uniqueness in main
is adapted from that parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Relation
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1

/-- In a graph with at most one predecessor at each vertex, at most
#B sources can reach B, independently of the lengths of their paths. -/
def H1 : Prop := ∀ (R : ℕ → ℕ → Prop) (A B : Finset ℕ),
  (∀ x y z, R x z → R y z → x = y) →
  (∀ q ∈ A, ∀ x, ¬ R x q) →
  (∀ q ∈ A, ∃ z ∈ B, ReflTransGen R q z) → A.card ≤ B.card

/-- Count only roots with an entire closed tree above the cutoff.
The exponent at each unary step starting in residue 1 is 1 modulo 4. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun w : ℕ => ordCompl[2] (1+w)
      (S.filter fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        (∀ w, ReflTransGen (fun u v => v ∈ (d u).primeFactors) q w →
          w ∈ S ∧ max c M < w ∧ Squarefree (d w) ∧
          (∀ p ∈ (d w).primeFactors, ¬ p ∣ 2^a+1) ∧
          w % 3 = 1 ∧ w % 5 ≠ 4 ∧
          (w % 15 = 1 → (d w).Prime →
            (1+w).factorization 2 % 4 = 1 ∧ d w % 15 = 1)) ∧
        (∃ v, ReflTransGen (fun x y => (d x).Prime ∧ y = d x) q v ∧
          v%15 = 1 ∧ ((∃ m : ℕ, m.Prime ∧ m%4 = 1 ∧ v+1 = 2^m) ∨
            1 < d v ∧ ¬ (d v).Prime)) ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ∀ j : ℕ, j ≤ 4 → (d^[j] (ordCompl[2] (o+1))).Prime).card ≤ K

theorem root_count : H1 := by
  intro R A B uniq source hit
  apply card_le_card_of_forall_subsingleton (ReflTransGen R) hit
  intro z zb x hx y hy
  obtain ⟨ax, px⟩ := hx
  obtain ⟨ay, py⟩ := hy
  clear zb
  induction px with
  | refl =>
    rcases py.cases_tail with eq | ⟨v, -, e⟩
    · exact eq
    · exact (source x ax v e).elim
  | @tail u v path edge ih =>
    rcases py.cases_tail with eq | ⟨w, pw, ew⟩
    · subst v
      exact (source y ay u edge).elim
    · obtain rfl := uniq u w v edge ew
      exact ih pw

theorem residue {w Z : ℕ} (hw : w.Prime) (h : Z < w) (z : 5 ≤ Z)
    (clean : ∀ p ∈ (ordCompl[2] (1+w)).primeFactors, Z < p) :
    w % 3 = 1 ∧ w % 5 ≠ 4 := by
  have avoid (p : ℕ) (pr : p.Prime) (lo : 3 ≤ p) (hi : p ≤ 5) : ¬ p ∣ 1+w := by
    intro dvd
    have np : ¬ 2 ∣ p := fun dvd => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) pr).mp dvd
      omega
    have mem : p ∈ (ordCompl[2] (1+w)).primeFactors := Nat.mem_primeFactors.mpr ⟨pr,
      Nat.dvd_ordCompl_of_dvd_not_dvd dvd np,
      (Nat.ordCompl_pos 2 (by omega : 1+w ≠ 0)).ne'⟩
    have := clean p mem
    omega
  have t := avoid 3 (by decide) le_rfl (by decide)
  have f := avoid 5 (by decide) (by decide) le_rfl
  have n : ¬ 3 ∣ w := fun dvd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hw).mp dvd
    omega
  omega

theorem step_mod {w : ℕ} (h : w % 15 = 1)
    (good : (ordCompl[2] (1+w)) % 3 = 1 ∧ (ordCompl[2] (1+w)) % 5 ≠ 4) :
    (1+w).factorization 2 % 4 = 1 ∧ (ordCompl[2] (1+w)) % 15 = 1 := by
  let k := (1+w).factorization 2
  let v := ordCompl[2] (1+w)
  have pow : 2^k ≡ 2^(k%4) [MOD 15] := by
    calc
      2^k = 2^(k%4 + 4*(k/4)) := by rw [Nat.mod_add_div]
      _ = 2^(k%4) * (2^4)^(k/4) := by rw [pow_add, pow_mul]
      _ ≡ 2^(k%4) * 1^(k/4) [MOD 15] :=
        ((show 2^4 ≡ 1 [MOD 15] by decide).pow _).mul_left _
      _ = 2^(k%4) := by simp
  have eq : 2^k * v = 1+w := Nat.ordProj_mul_ordCompl_eq_self _ _
  have m := pow.mul_right v
  rw [eq] at m
  change (1+w)%15 = (2^(k%4)*v)%15 at m
  change v%3 = 1 ∧ v%5 ≠ 4 at good
  change k%4 = 1 ∧ v%15 = 1
  have bound := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases k%4 <;> norm_num at m ⊢ <;> omega

/-- Following prime odd parts ends either at a Mersenne prime with
exponent 1 modulo 4 or at a vertex with composite odd part. -/
theorem terminal {w : ℕ} {d : ℕ → ℕ} {T : ℕ → Prop}
    (defd : ∀ x, d x = ordCompl[2] (1+x))
    (pr : ∀ x : ℕ, T x → x.Prime ∧ 5 < x)
    (step : ∀ x, T x → x % 15 = 1 → (d x).Prime → T (d x) ∧ d x % 15 = 1)
    (hw : T w) (one : w%15 = 1) :
    ∃ v, ReflTransGen (fun x y => (d x).Prime ∧ y = d x) w v ∧
      v%15 = 1 ∧ ((∃ m : ℕ, m.Prime ∧ m%4 = 1 ∧ v+1 = 2^m) ∨
        1 < d v ∧ ¬ (d v).Prime) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    obtain ⟨pw, large⟩ := pr w hw
    by_cases prime : (d w).Prime
    · have odd := pw.odd_of_ne_two (by omega)
      have even : 2 ∣ 1+w := by obtain ⟨a, ha⟩ := odd; omega
      have small : d w < w := by
        rw [defd, ← Nat.ordCompl_div_of_dvd Nat.prime_two even]
        exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.ordCompl_dvd _ _)) (by omega)
      obtain ⟨ht, hm⟩ := step w hw one prime
      obtain ⟨v, hv, rest⟩ := ih _ small ht hm
      exact ⟨v, hv.head ⟨prime,rfl⟩, rest⟩
    refine ⟨w, .refl, one, ?_⟩
    have pos : 0 < d w := by rw [defd]; exact Nat.ordCompl_pos _ (by omega)
    rcases (show 1 ≤ d w from pos).eq_or_lt with eq | lt
    · left
      rw [defd] at eq
      have residue := step_mod one (by rw [← eq]; decide)
      let m := (1+w).factorization 2
      have e : 2^m * (ordCompl[2] (1+w)) = 1+w := Nat.ordProj_mul_ordCompl_eq_self _ _
      rw [← eq, mul_one] at e
      have mer : mersenne m = w := by unfold mersenne; omega
      exact ⟨m, Nat.Prime.of_mersenne (mer.symm ▸ pw), residue.1, by omega⟩
    · exact Or.inr ⟨lt, prime⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro count bound c hc hpow
  obtain ⟨M, K, hK⟩ := bound c hc hpow
  let Z := max 5 (max c M)
  refine ⟨Z, (∑ p ∈ range (Z+1), (c.factorization p+1)) + K, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK a S ha ht card box hp bal
  have cz : c ≤ Z := le_trans (le_max_left ..) (le_max_right ..)
  have mz : M ≤ Z := le_trans (le_max_right ..) (le_max_right ..)
  have five : 5 ≤ Z := le_max_left ..
  have prime (q) (h : q ∈ S) := (hp q h).1
  have odd (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let d := fun r : ℕ => ordCompl[2] (1+r)
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨prime p h, odd p h⟩) bal
  change (2^a+1)*core*(∏ r ∈ S, d r) = c * ∏ p ∈ S, p at ledger
  have div : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := ledger ▸ dvd_mul_left _ _
  have pos (r : ℕ) (_ : r ∈ S) : d r ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne'
  have separate (w : ℕ) (hw : w ∈ S) : (2^a+1) * d w ∣ c * ∏ p ∈ S, p := by
    rw [← ledger, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d hw).trans (dvd_mul_left _ _))
  obtain ⟨B, hB, hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  have uniq (p : ℕ) (pp : p.Prime) (pz : Z < p) (r₁ r₂ : ℕ) (h₁ : r₁ ∈ S) (h₂ : r₂ ∈ S)
      (d₁ : p ∣ d r₁) (d₂ : p ∣ d r₂) : r₁ = r₂ := by
    have nc : ¬ p ∣ c := fun h => by
      have := Nat.le_of_dvd hc.pos h
      omega
    have one := demand_budget hc.pos.ne' prime pos div pp
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
    have le1 : (S.filter (fun r => p ∣ d r)).card ≤ 1 := by
      split at one <;> omega
    exact Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨h₁, d₁⟩) _
      (Finset.mem_filter.mpr ⟨h₂, d₂⟩)

  let E := fun x y : ℕ => y ∈ (d x).primeFactors
  let R := fun x y : ℕ => x ∈ S ∧ x ∉ B ∧ E x y
  have supp (x : ℕ) (xs : x ∈ S) (xb : x ∉ B) :=
    half_support (M := Z) hc.pos.ne' (by positivity : 2^a+1 ≠ 0) (pos x xs)
      prime (separate x xs) (fun p pp => ⟨cz, hclean x xs xb p pp⟩)
  have parent (x y z : ℕ) (xz : R x z) (yz : R y z) : x = y :=
    uniq z (Nat.prime_of_mem_primeFactors xz.2.2) (hclean x xz.1 xz.2.1 z xz.2.2)
      x y xz.1 yz.1 (Nat.dvd_of_mem_primeFactors xz.2.2) (Nat.dvd_of_mem_primeFactors yz.2.2)
  let X := S.filter fun q => q ∣ 2^a+1 ∧ ∃ z ∈ B, ReflTransGen R q z
  have hX : X.card ≤ B.card := by
    apply count R X B parent
    · intro q hq x e
      exact (supp x e.1 e.2.1).2 q e.2.2 |>.2.2 ((mem_filter.mp hq).2.1)
    · exact fun q hq => (mem_filter.mp hq).2.2
  refine le_trans ?_ (Nat.add_le_add (hX.trans hB) hK)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro q hq
  obtain ⟨qs, qf, s, o, oo, qo, hs, big, six, run, wp, I1, T1, I2, T2, I3, T3, I4, T4⟩ :=
    mem_filter.mp hq
  by_cases bad : q ∈ X
  · exact mem_union_left _ bad
  apply mem_union_right
  have qz : Z < q := by
    have : 2^s*o ≤ 2^(s+29)*o :=
      Nat.mul_le_mul_right o (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have qd := qf.trans (fermat_dvd_pow (a := a) (by omega))
  have safe (w : ℕ) (reach : ReflTransGen E q w) :
      w ∈ S ∧ Z < w ∧ w ∉ B ∧ ReflTransGen R q w := by
    have exclude (v : ℕ) (hv : ReflTransGen R q v) : v ∉ B :=
      fun vb => bad (mem_filter.mpr ⟨qs, qd, v, vb, hv⟩)
    induction reach with
    | refl => exact ⟨qs, qz, exclude q .refl, .refl⟩
    | @tail v w _ e ih =>
      have path := ih.2.2.2.tail (show R v w from ⟨ih.1, ih.2.2.1, e⟩)
      have sw := (supp v ih.1 ih.2.2.1).2 w e
      exact ⟨sw.2.1, sw.1, exclude w path, path⟩
  have good (w : ℕ) (reach : ReflTransGen E q w) : w%3 = 1 ∧ w%5 ≠ 4 := by
    obtain ⟨ws, wz, wb, -⟩ := safe w reach
    exact residue (prime _ ws) wz five (hclean w ws wb)
  refine mem_filter.mpr ⟨qs, qf, ?_, ?_, s, o, oo, qo, hs, by omega, six, run, ?_⟩
  · intro w reach
    obtain ⟨ws, wz, wb, -⟩ := safe w reach
    have t := supp w ws wb
    refine ⟨ws, lt_of_le_of_lt (le_max_right 5 (max c M)) wz, t.1,
      fun p h => (t.2 p h).2.2, (good w reach).1, (good w reach).2, ?_⟩
    intro hw pp
    exact step_mod hw (good (d w) ((show ReflTransGen E q w from reach).tail
      (show d w ∈ (d w).primeFactors from Nat.mem_primeFactors.mpr ⟨pp, dvd_refl _, pp.ne_zero⟩)))
  · have qo3 := six 3 (by decide)
    have qo5 := six 5 (by decide)
    have qo15 : 15 ∣ o := by omega
    have g := dvd_mul_of_dvd_right qo15 (2^(s+29))
    have modq : q%15 = 1 := by omega
    refine terminal (d := d) (T := ReflTransGen E q) (fun _ => rfl) ?_ ?_ .refl modq
    · intro x rx
      have sx := safe x rx
      exact ⟨prime x sx.1, lt_of_le_of_lt five sx.2.1⟩
    · intro x rx mx px
      have path := rx.tail (show E x (d x) from
        Nat.mem_primeFactors.mpr ⟨px, dvd_refl _, px.ne_zero⟩)
      exact ⟨path, (step_mod mx (good (d x) path)).2⟩
  · let p := ordCompl[2] (o+1)
    have self (n : ℕ) (h : n.Prime) : n ∈ n.primeFactors := by rw [h.primeFactors]; simp
    have mp := self p wp
    have r := T1 p mp
    have mr := self (d p) r
    have x := T2 p mp _ mr
    have mx := self (d (d p)) x
    have y := T3 p mp _ mr _ mx
    have my := self (d (d (d p))) y
    have z := T4 p mp _ mr _ mx _ my
    intro j hj
    interval_cases j
    · exact wp
    · exact r
    · exact x
    · exact y
    · exact z

/-- The additional restrictions impose no strengthening of the uniform
bound. Recover every original generation from the path of odd parts. -/
theorem equivalence : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 ↔ H2 := by
  refine ⟨?_, main root_count⟩
  intro bound c hc hpow
  obtain ⟨M,K,hK⟩ := bound c hc hpow
  refine ⟨M,K,?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK a S ha ht card box hp bal
  refine le_trans (card_le_card ?_) hK
  intro q hq
  obtain ⟨qs,qf,tree,_,s,o,oo,qo,hs,big,six,run,chain⟩ := mem_filter.mp hq
  let d := fun x : ℕ => ordCompl[2] (1+x)
  let E := fun x y : ℕ => y ∈ (d x).primeFactors
  have path (i : ℕ) (hi : i ≤ s+28) :
      ReflTransGen E (2^(i+1)*o+1) (2^1*o+1) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have h := run (i+1) (by omega) hi
      have pp := (hp _ h).1
      have odd := pp.odd_of_ne_two (by have := (mem_Icc.mp (box h)).1; omega)
      apply (ih (by omega)).head
      change 2^(i+1)*o+1 ∈ (ordCompl[2] (1+(2^(i+1+1)*o+1))).primeFactors
      rw [odd_half odd, pp.primeFactors]
      exact mem_singleton_self _
  have bottom : ReflTransGen E q (2^1*o+1) := qo.symm ▸ path (s+28) le_rfl
  let p := ordCompl[2] (o+1)
  have pp : p.Prime := chain 0 (by decide)
  have rp : (d p).Prime := chain 1 (by decide)
  have xp : (d (d p)).Prime := chain 2 (by decide)
  have yp : (d (d (d p))).Prime := chain 3 (by decide)
  have zp : (d (d (d (d p)))).Prime := chain 4 (by decide)
  have first : E (2^1*o+1) p := by
    change p ∈ (ordCompl[2] (1+(2^1*o+1))).primeFactors
    rw [bottom_half]
    exact Nat.mem_primeFactors.mpr ⟨pp,dvd_refl _,pp.ne_zero⟩
  have next (w : ℕ) (reach : ReflTransGen E q w) (v : ℕ) (hv : E w v) :
      max c M < v ∧ v ∈ S ∧ ¬ v ∣ 2^a+1 :=
    ⟨(tree v (reach.tail hv)).2.1, (tree v (reach.tail hv)).1,
      (tree w reach).2.2.2.1 v hv⟩
  have follow (w : ℕ) (reach : ReflTransGen E q w) (pr : (d w).Prime) :
      ReflTransGen E q (d w) :=
    reach.tail (show E w (d w) from Nat.mem_primeFactors.mpr ⟨pr,dvd_refl _,pr.ne_zero⟩)
  have a0 := bottom.tail first
  have a1 := follow p a0 rp
  have a2 := follow _ a1 xp
  have a3 := follow _ a2 yp
  have clean (w : ℕ) (reach : ReflTransGen E q w) :
      Squarefree (d w) ∧ ∀ v ∈ (d w).primeFactors, max c M < v ∧ v ∈ S ∧ ¬ v ∣ 2^a+1 :=
    ⟨(tree w reach).2.2.1, next w reach⟩
  have stepEq {x y : ℕ} (pr : x.Prime) (h : y ∈ x.primeFactors) : y = x := by
    rwa [pr.primeFactors, mem_singleton] at h
  refine mem_filter.mpr ⟨qs,qf,s,o,oo,qo,hs,big,six,run,pp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    have init := next _ bottom p first
    exact ⟨init.1,init.2.1,init.2.2,clean p a0⟩
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    exact rp
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    rintro w1 h1
    obtain rfl := stepEq rp h1
    exact clean _ a1
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    rintro w1 h1
    obtain rfl := stepEq rp h1
    exact xp
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    rintro w1 h1
    obtain rfl := stepEq rp h1
    rintro w2 h2
    obtain rfl := stepEq xp h2
    exact clean _ a2
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    rintro w1 h1
    obtain rfl := stepEq rp h1
    rintro w2 h2
    obtain rfl := stepEq xp h2
    exact yp
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    rintro w1 h1
    obtain rfl := stepEq rp h1
    rintro w2 h2
    obtain rfl := stepEq xp h2
    rintro w3 h3
    obtain rfl := stepEq yp h3
    exact clean _ a3
  · rintro w0 h0
    obtain rfl := stepEq pp h0
    rintro w1 h1
    obtain rfl := stepEq rp h1
    rintro w2 h2
    obtain rfl := stepEq xp h2
    rintro w3 h3
    obtain rfl := stepEq yp h3
    exact zp


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
