import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.
Verifies exponents in (774840978, 2324522934] for classes [26, 56, 62, 72] mod 162
via a Hensel lifting tree modulo 3 ^ 54.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

private def K : ℕ := 54
private def M : ℕ := 58149737003040059690390169

private theorem M_eq : (3 : ℕ) ^ K = M := by
  unfold K M; decide +kernel

private def powTwoMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powTwoMod m fuel (n / 2)
    (t * t * (if n % 2 = 0 then 1 else 2)) % m

private theorem powTwoMod_eq (m fuel n : ℕ) (h : n < 2 ^ fuel) :
    powTwoMod m fuel n = 2 ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powTwoMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powTwoMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else 2) = (2 : ℕ) ^ (n % 2) := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh <;> simp [hh]
    rw [hbit]
    calc
      _ = (2 ^ (n / 2) * 2 ^ (n / 2) * 2 ^ (n % 2)) % m :=
        ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)
      _ = 2 ^ n % m := by rw [← pow_add, ← pow_add]; congr 2; omega

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private theorem pow2_period_exists (k : ℕ) : ∃ c, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * c := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3, ?_⟩
    have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hpow, hc, show 2 * k + 1 = k + (k + 1) by omega, pow_add 3 k (k + 1)]
    simp only [pow_succ]
    ring

private theorem pow2_mod_period (k n : ℕ) :
    2 ^ n % 3 ^ (k + 1) = 2 ^ (n % (2 * 3 ^ k)) % 3 ^ (k + 1) := by
  obtain ⟨c, hc⟩ := pow2_period_exists k
  have h1 : 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    change 2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 % 3 ^ (k + 1)
    rw [hc, Nat.add_mul_mod_self_left]
  have hq : 2 ^ (2 * 3 ^ k * (n / (2 * 3 ^ k))) ≡ 1 [MOD 3 ^ (k + 1)] := by
    rw [pow_mul]
    simpa only [one_pow] using h1.pow (n / (2 * 3 ^ k))
  have hfull : 2 ^ n ≡ 2 ^ (n % (2 * 3 ^ k)) [MOD 3 ^ (k + 1)] := by
    conv_lhs => rw [← Nat.div_add_mod n (2 * 3 ^ k), pow_add]
    simpa only [one_mul] using hq.mul (Nat.ModEq.refl (2 ^ (n % (2 * 3 ^ k))))
  exact hfull

private def stepPow : ℕ → ℕ
  | 0 => 4 % M
  | j + 1 => let t := stepPow j; ((t * t) % M * t) % M

private theorem stepPow_eq (j : ℕ) : stepPow j = 2 ^ (2 * 3 ^ j) % M := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stepPow, ih]
    have hpow : 2 ^ (2 * 3 ^ (j + 1)) = 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
    rw [hpow]
    change ((2 ^ (2 * 3 ^ j) % M * (2 ^ (2 * 3 ^ j) % M)) % M * (2 ^ (2 * 3 ^ j) % M)) % M = _
    have h1 : (2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M) ≡
        2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
      (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    have h2 : ((2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M)) % M ≡
        2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
      (Nat.mod_modEq _ _).trans h1
    exact h2.mul (Nat.mod_modEq _ _)

private theorem mul_step_eq (k r x s : ℕ) (hx : x = 2 ^ r % M)
    (hs : s = 2 ^ (2 * 3 ^ (k - 1)) % M) :
    (x * s) % M = 2 ^ (r + 2 * 3 ^ (k - 1)) % M := by
  rw [hx, hs, pow_add]
  exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

private theorem digit_from_period (k r x n : ℕ) (hk : k < K) (hx : x = 2 ^ r % M)
    (hmod : n % (2 * 3 ^ k) = r) (hdig : x / 3 ^ k % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  apply digitTwo (i := k)
  rw [digitModPow (2 ^ n) (k + 1) k (by omega), pow2_mod_period k n, hmod,
    ← digitModPow (2 ^ r) (k + 1) k (by omega), digitModPow (2 ^ r) K k hk,
    M_eq, ← hx]
  exact hdig

private def treeOk (leaf : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, r, x => leaf r x
  | d + 1, p, stepExp, s, r, x =>
    let x1 := (x * s) % M
    let x2 := (x1 * s) % M
    let s' := ((s * s) % M * s) % M
    let p' := 3 * p
    let stepExp' := 3 * stepExp
    ((x / p % 3 == 2) || treeOk leaf d p' stepExp' s' r x) &&
    ((x1 / p % 3 == 2) || treeOk leaf d p' stepExp' s' (r + stepExp) x1) &&
    ((x2 / p % 3 == 2) || treeOk leaf d p' stepExp' s' (r + 2 * stepExp) x2)

private theorem treeOk_sound (leaf : ℕ → ℕ → Bool) (P : ℕ → Prop) :
    ∀ (d k p stepExp s r x n : ℕ),
      1 ≤ k → k + d ≤ K →
      p = 3 ^ k →
      stepExp = 2 * 3 ^ (k - 1) →
      s = 2 ^ (2 * 3 ^ (k - 1)) % M →
      x = 2 ^ r % M →
      n % (2 * 3 ^ (k - 1)) = r →
      treeOk leaf d p stepExp s r x = true →
      (∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + d - 1)) = r' →
        leaf r' x' = true → P n) →
      2 ∈ Nat.digits 3 (2 ^ n) ∨ P n
  | 0, k, p, stepExp, s, r, x, n, hk1, hkd, hp, hse, hs, hx, hmod, hok, hleaf => by
    simp only [treeOk] at hok
    exact Or.inr (hleaf r x hx (by simpa using hmod) hok)
  | d + 1, k, p, stepExp, s, r, x, n, hk1, hkd, hp, hse, hs, hx, hmod, hok, hleaf => by
    simp only [treeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨h0, h1⟩, h2⟩
    have hperiod_eq : 2 * 3 ^ k = 3 * (2 * 3 ^ (k - 1)) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hdiv_mod : n % (2 * 3 ^ k) =
        r + (n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))) * (2 * 3 ^ (k - 1)) := by
      have hdvd : 2 * 3 ^ (k - 1) ∣ 2 * 3 ^ k := ⟨3, by rw [hperiod_eq]; ring⟩
      have hm : (n % (2 * 3 ^ k)) % (2 * 3 ^ (k - 1)) = r := by
        rw [Nat.mod_mod_of_dvd n hdvd]; exact hmod
      have hda := Nat.div_add_mod (n % (2 * 3 ^ k)) (2 * 3 ^ (k - 1))
      rw [hm, mul_comm] at hda
      omega
    have ht_lt : n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1)) < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc
        n % (2 * 3 ^ k) < 2 * 3 ^ k := Nat.mod_lt _ (by positivity)
        _ = 3 * (2 * 3 ^ (k - 1)) := hperiod_eq
    have hp' : 3 * p = 3 ^ (k + 1) := by rw [hp, pow_succ]; ring
    have hse' : 3 * stepExp = 2 * 3 ^ k := by rw [hse, hperiod_eq]
    have hs' : ((s * s) % M * s) % M = 2 ^ (2 * 3 ^ k) % M := by
      have hpow : 2 ^ (2 * 3 ^ k) =
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; rw [hperiod_eq]; ring
      rw [hs, hpow]
      have ha : (2 ^ (2 * 3 ^ (k - 1)) % M) * (2 ^ (2 * 3 ^ (k - 1)) % M) ≡
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) [MOD M] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have hb : ((2 ^ (2 * 3 ^ (k - 1)) % M) * (2 ^ (2 * 3 ^ (k - 1)) % M)) % M ≡
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) [MOD M] :=
        (Nat.mod_modEq _ _).trans ha
      exact hb.mul (Nat.mod_modEq _ _)
    have hx1 : (x * s) % M = 2 ^ (r + stepExp) % M := by
      rw [hse]; exact mul_step_eq k r x s hx hs
    have hx2 : (((x * s) % M) * s) % M = 2 ^ (r + 2 * stepExp) % M := by
      have hr2 : r + 2 * stepExp = (r + stepExp) + 2 * 3 ^ (k - 1) := by rw [hse]; omega
      rw [hr2]
      exact mul_step_eq k (r + stepExp) ((x * s) % M) s hx1 hs
    have hleaf' : ∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + 1 + d - 1)) = r' →
        leaf r' x' = true → P n := by
      intro r' x' hx' hm' hl'
      apply hleaf r' x' hx'
      · have hexp : k + (d + 1) - 1 = k + 1 + d - 1 := by omega
        rw [hexp]
        exact hm'
      · exact hl'
    have hk_lt : k < K := by omega
    set t := n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))
    interval_cases t
    · have hm0 : n % (2 * 3 ^ k) = r := by simpa using hdiv_mod
      rcases h0 with hd | hsub
      · exact Or.inl (digit_from_period k r x n hk_lt hx hm0 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          r x n (by omega) (by omega) hp' hse' hs' hx hm0 hsub hleaf'
    · have hm1 : n % (2 * 3 ^ k) = r + stepExp := by rw [hse]; simpa using hdiv_mod
      rcases h1 with hd | hsub
      · exact Or.inl (digit_from_period k (r + stepExp) ((x * s) % M) n hk_lt hx1 hm1 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          (r + stepExp) ((x * s) % M) n (by omega) (by omega) hp' hse' hs' hx1 hm1 hsub hleaf'
    · have hm2 : n % (2 * 3 ^ k) = r + 2 * stepExp := by rw [hse]; exact hdiv_mod
      rcases h2 with hd | hsub
      · exact Or.inl (digit_from_period k (r + 2 * stepExp) (((x * s) % M * s) % M) n
          hk_lt hx2 hm2 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          (r + 2 * stepExp) (((x * s) % M * s) % M) n (by omega) (by omega)
          hp' hse' hs' hx2 hm2 hsub hleaf'

private def leafSmall (r x : ℕ) : Bool :=
  decide (r ≤ 774840978) || hasTwo 34 (x / 3486784401)

private def s5 : ℕ := 21766076652788503583508181
private def s7 : ℕ := 13877346645053021374849549
private def s13 : ℕ := 43044947886084102934835824

private theorem s5_eq : s5 = 2 ^ (2 * 3 ^ 4) % M := by
  rw [← stepPow_eq 4]; unfold s5; decide +kernel

private theorem s7_eq : s7 = 2 ^ (2 * 3 ^ 6) % M := by
  rw [← stepPow_eq 6]; unfold s7; decide +kernel

private theorem s13_eq : s13 = 2 ^ (2 * 3 ^ 12) % M := by
  rw [← stepPow_eq 12]; unfold s13; decide +kernel

private def sub13 (r : ℕ) : Prop :=
  treeOk leafSmall 7 1594323 1062882 s13 r (powTwoMod M 21 r) = true

private theorem sub13_sound (r n : ℕ) (hr : r < 1062882) (hmod : n % 1062882 = r)
    (hlo : 774840978 < n) (hhi : n < 2324522934) (hok : sub13 r) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 21 r = 2 ^ r % M := powTwoMod_eq M 21 r (by omega)
  have hs : s13 = 2 ^ (2 * 3 ^ (13 - 1)) % M := by
    rw [show 13 - 1 = 12 from rfl]; exact s13_eq
  have hm : n % (2 * 3 ^ (13 - 1)) = r := by
    rw [show 2 * 3 ^ (13 - 1) = 1062882 by norm_num]; exact hmod
  have hres := treeOk_sound leafSmall (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    7 13 1594323 1062882 s13 r (powTwoMod M 21 r) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hok (by
      intro r' x' hx' hm' hlf
      have heq : n = r' := by
        have hlt : n < 2 * 3 ^ (13 + 7 - 1) := by
          have : 2 * 3 ^ (13 + 7 - 1) = 2324522934 := by norm_num
          omega
        rw [Nat.mod_eq_of_lt hlt] at hm'
        exact hm'
      rw [heq] at hlo ⊢
      simp only [leafSmall, Bool.or_eq_true, decide_eq_true_eq] at hlf
      have hht : hasTwo 34 (x' / 3486784401) = true := hlf.resolve_left (by omega)
      obtain ⟨i, hi, hdig⟩ := hasTwoSound 34 _ hht
      apply digitTwo (i := 20 + i)
      rw [digitModPow (2 ^ r') K (20 + i) (by unfold K; omega),
        M_eq, ← hx', pow_add, ← Nat.div_div_eq_div_mul,
        show (3 : ℕ) ^ 20 = 3486784401 by norm_num]
      exact hdig)
  rcases hres with h | h <;> exact h

private theorem row1458_sound (c : ℕ) (hc : c < 2 ^ 11) (roots : List ℕ)
    (hlift : treeOk (fun r _ => decide (r ∈ roots)) 6 2187 1458 s7 c (powTwoMod M 11 c) = true)
    (hall : ∀ r ∈ roots, sub13 r)
    (n : ℕ) (hmod : n % 1458 = c) (hlo : 774840978 < n) (hhi : n < 2324522934) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 11 c = 2 ^ c % M := powTwoMod_eq M 11 c hc
  have hs : s7 = 2 ^ (2 * 3 ^ (7 - 1)) % M := by
    rw [show 7 - 1 = 6 from rfl]; exact s7_eq
  have hm : n % (2 * 3 ^ (7 - 1)) = c := by
    rw [show 2 * 3 ^ (7 - 1) = 1458 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r ∈ roots)) (fun m => m % 1062882 ∈ roots)
    6 7 2187 1458 s7 c (powTwoMod M 11 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h106 : 2 * 3 ^ (7 + 6 - 1) = 1062882 := by norm_num
      rw [h106] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · exact sub13_sound (n % 1062882) n (Nat.mod_lt _ (by decide)) rfl hlo hhi (hall _ hmem)

private theorem row162_sound (c : ℕ) (hc : c < 2 ^ 8) (r1 r2 r3 r4 : ℕ)
    (hlift : treeOk (fun r _ => decide (r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4))
      2 243 162 s5 c (powTwoMod M 8 c) = true)
    (n : ℕ) (hmod : n % 162 = c)
    (h1 : n % 1458 = r1 → 2 ∈ Nat.digits 3 (2 ^ n))
    (h2 : n % 1458 = r2 → 2 ∈ Nat.digits 3 (2 ^ n))
    (h3 : n % 1458 = r3 → 2 ∈ Nat.digits 3 (2 ^ n))
    (h4 : n % 1458 = r4 → 2 ∈ Nat.digits 3 (2 ^ n)) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 c = 2 ^ c % M := powTwoMod_eq M 8 c hc
  have hs : s5 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact s5_eq
  have hm : n % (2 * 3 ^ (5 - 1)) = c := by
    rw [show 2 * 3 ^ (5 - 1) = 162 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4))
    (fun m => m % 1458 = r1 ∨ m % 1458 = r2 ∨ m % 1458 = r3 ∨ m % 1458 = r4)
    2 5 243 162 s5 c (powTwoMod M 8 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h1458 : 2 * 3 ^ (5 + 2 - 1) = 1458 := by norm_num
      rw [h1458] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · rcases hmem with hm1 | hm2 | hm3 | hm4
    · exact h1 hm1
    · exact h2 hm2
    · exact h3 hm3
    · exact h4 hm4

private theorem mem_nil_ok {P : ℕ → Prop} : ∀ r ∈ ([] : List ℕ), P r := by
  intro r hr; cases hr

private theorem mem_cons_ok {P : ℕ → Prop} {a : ℕ} {l : List ℕ}
    (ha : P a) (hl : ∀ r ∈ l, P r) : ∀ r ∈ (a :: l), P r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hmem
  · exact ha
  · exact hl r hmem

private theorem t_393686 : sub13 393686 := by unfold sub13; decide +kernel
private theorem t_747980 : sub13 747980 := by unfold sub13; decide +kernel
private theorem t_275588 : sub13 275588 := by unfold sub13; decide +kernel
private theorem t_629882 : sub13 629882 := by unfold sub13; decide +kernel
private theorem t_78758 : sub13 78758 := by unfold sub13; decide +kernel
private theorem t_787346 : sub13 787346 := by unfold sub13; decide +kernel
private theorem t_669248 : sub13 669248 := by unfold sub13; decide +kernel
private theorem t_1023542 : sub13 1023542 := by unfold sub13; decide +kernel
private theorem t_144368 : sub13 144368 := by unfold sub13; decide +kernel
private theorem t_498662 : sub13 498662 := by unfold sub13; decide +kernel
private theorem t_262466 : sub13 262466 := by unfold sub13; decide +kernel
private theorem t_616760 : sub13 616760 := by unfold sub13; decide +kernel
private theorem t_538028 : sub13 538028 := by unfold sub13; decide +kernel
private theorem t_892322 : sub13 892322 := by unfold sub13; decide +kernel
private theorem t_656126 : sub13 656126 := by unfold sub13; decide +kernel
private theorem t_1010420 : sub13 1010420 := by unfold sub13; decide +kernel
private theorem t_494288 : sub13 494288 := by unfold sub13; decide +kernel
private theorem t_848582 : sub13 848582 := by unfold sub13; decide +kernel
private theorem t_612386 : sub13 612386 := by unfold sub13; decide +kernel
private theorem t_966680 : sub13 966680 := by unfold sub13; decide +kernel
private theorem t_100628 : sub13 100628 := by unfold sub13; decide +kernel
private theorem t_454922 : sub13 454922 := by unfold sub13; decide +kernel
private theorem t_218726 : sub13 218726 := by unfold sub13; decide +kernel
private theorem t_573020 : sub13 573020 := by unfold sub13; decide +kernel
private theorem t_35018 : sub13 35018 := by unfold sub13; decide +kernel
private theorem t_743606 : sub13 743606 := by unfold sub13; decide +kernel
private theorem t_625508 : sub13 625508 := by unfold sub13; decide +kernel
private theorem t_979802 : sub13 979802 := by unfold sub13; decide +kernel
private theorem t_231848 : sub13 231848 := by unfold sub13; decide +kernel
private theorem t_586142 : sub13 586142 := by unfold sub13; decide +kernel
private theorem t_349946 : sub13 349946 := by unfold sub13; decide +kernel
private theorem t_704240 : sub13 704240 := by unfold sub13; decide +kernel
private theorem t_125414 : sub13 125414 := by unfold sub13; decide +kernel
private theorem t_834002 : sub13 834002 := by unfold sub13; decide +kernel
private theorem t_243512 : sub13 243512 := by unfold sub13; decide +kernel
private theorem t_952100 : sub13 952100 := by unfold sub13; decide +kernel
private theorem t_440342 : sub13 440342 := by unfold sub13; decide +kernel
private theorem t_794636 : sub13 794636 := by unfold sub13; decide +kernel
private theorem t_558440 : sub13 558440 := by unfold sub13; decide +kernel
private theorem t_912734 : sub13 912734 := by unfold sub13; decide +kernel
private theorem t_20438 : sub13 20438 := by unfold sub13; decide +kernel
private theorem t_374732 : sub13 374732 := by unfold sub13; decide +kernel
private theorem t_256634 : sub13 256634 := by unfold sub13; decide +kernel
private theorem t_965222 : sub13 965222 := by unfold sub13; decide +kernel
private theorem t_571562 : sub13 571562 := by unfold sub13; decide +kernel
private theorem t_925856 : sub13 925856 := by unfold sub13; decide +kernel
private theorem t_689660 : sub13 689660 := by unfold sub13; decide +kernel
private theorem t_1043954 : sub13 1043954 := by unfold sub13; decide +kernel
private theorem t_484082 : sub13 484082 := by unfold sub13; decide +kernel
private theorem t_838376 : sub13 838376 := by unfold sub13; decide +kernel
private theorem t_602180 : sub13 602180 := by unfold sub13; decide +kernel
private theorem t_956474 : sub13 956474 := by unfold sub13; decide +kernel
private theorem t_169154 : sub13 169154 := by unfold sub13; decide +kernel
private theorem t_877742 : sub13 877742 := by unfold sub13; decide +kernel
private theorem t_287252 : sub13 287252 := by unfold sub13; decide +kernel
private theorem t_995840 : sub13 995840 := by unfold sub13; decide +kernel
private theorem t_24812 : sub13 24812 := by unfold sub13; decide +kernel
private theorem t_733400 : sub13 733400 := by unfold sub13; decide +kernel
private theorem t_615302 : sub13 615302 := by unfold sub13; decide +kernel
private theorem t_969596 : sub13 969596 := by unfold sub13; decide +kernel
private theorem t_64178 : sub13 64178 := by unfold sub13; decide +kernel
private theorem t_418472 : sub13 418472 := by unfold sub13; decide +kernel
private theorem t_300374 : sub13 300374 := by unfold sub13; decide +kernel
private theorem t_1008962 : sub13 1008962 := by unfold sub13; decide +kernel
private def R_26 : List ℕ := [393686, 747980, 275588, 629882, 78758, 787346, 669248, 1023542, 144368, 498662, 262466, 616760, 538028, 892322, 656126, 1010420, 494288, 848582, 612386, 966680, 100628, 454922, 218726, 573020, 35018, 743606, 625508, 979802, 231848, 586142, 349946, 704240, 125414, 834002, 243512, 952100, 440342, 794636, 558440, 912734, 20438, 374732, 256634, 965222, 571562, 925856, 689660, 1043954, 484082, 838376, 602180, 956474, 169154, 877742, 287252, 995840, 24812, 733400, 615302, 969596, 64178, 418472, 300374, 1008962]
private theorem lift_26 : treeOk (fun r _ => decide (r ∈ R_26)) 6 2187 1458 s7 26 (powTwoMod M 11 26) = true := by unfold R_26; decide +kernel
private theorem all_26 : ∀ r ∈ R_26, sub13 r := (mem_cons_ok t_393686 (mem_cons_ok t_747980 (mem_cons_ok t_275588 (mem_cons_ok t_629882 (mem_cons_ok t_78758 (mem_cons_ok t_787346 (mem_cons_ok t_669248 (mem_cons_ok t_1023542 (mem_cons_ok t_144368 (mem_cons_ok t_498662 (mem_cons_ok t_262466 (mem_cons_ok t_616760 (mem_cons_ok t_538028 (mem_cons_ok t_892322 (mem_cons_ok t_656126 (mem_cons_ok t_1010420 (mem_cons_ok t_494288 (mem_cons_ok t_848582 (mem_cons_ok t_612386 (mem_cons_ok t_966680 (mem_cons_ok t_100628 (mem_cons_ok t_454922 (mem_cons_ok t_218726 (mem_cons_ok t_573020 (mem_cons_ok t_35018 (mem_cons_ok t_743606 (mem_cons_ok t_625508 (mem_cons_ok t_979802 (mem_cons_ok t_231848 (mem_cons_ok t_586142 (mem_cons_ok t_349946 (mem_cons_ok t_704240 (mem_cons_ok t_125414 (mem_cons_ok t_834002 (mem_cons_ok t_243512 (mem_cons_ok t_952100 (mem_cons_ok t_440342 (mem_cons_ok t_794636 (mem_cons_ok t_558440 (mem_cons_ok t_912734 (mem_cons_ok t_20438 (mem_cons_ok t_374732 (mem_cons_ok t_256634 (mem_cons_ok t_965222 (mem_cons_ok t_571562 (mem_cons_ok t_925856 (mem_cons_ok t_689660 (mem_cons_ok t_1043954 (mem_cons_ok t_484082 (mem_cons_ok t_838376 (mem_cons_ok t_602180 (mem_cons_ok t_956474 (mem_cons_ok t_169154 (mem_cons_ok t_877742 (mem_cons_ok t_287252 (mem_cons_ok t_995840 (mem_cons_ok t_24812 (mem_cons_ok t_733400 (mem_cons_ok t_615302 (mem_cons_ok t_969596 (mem_cons_ok t_64178 (mem_cons_ok t_418472 (mem_cons_ok t_300374 (mem_cons_ok t_1008962 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_2456 : sub13 2456 := by unfold sub13; decide +kernel
private theorem t_356750 : sub13 356750 := by unfold sub13; decide +kernel
private theorem t_238652 : sub13 238652 := by unfold sub13; decide +kernel
private theorem t_947240 : sub13 947240 := by unfold sub13; decide +kernel
private theorem t_553580 : sub13 553580 := by unfold sub13; decide +kernel
private theorem t_907874 : sub13 907874 := by unfold sub13; decide +kernel
private theorem t_671678 : sub13 671678 := by unfold sub13; decide +kernel
private theorem t_1025972 : sub13 1025972 := by unfold sub13; decide +kernel
private theorem t_15578 : sub13 15578 := by unfold sub13; decide +kernel
private theorem t_369872 : sub13 369872 := by unfold sub13; decide +kernel
private theorem t_133676 : sub13 133676 := by unfold sub13; decide +kernel
private theorem t_487970 : sub13 487970 := by unfold sub13; decide +kernel
private theorem t_94310 : sub13 94310 := by unfold sub13; decide +kernel
private theorem t_802898 : sub13 802898 := by unfold sub13; decide +kernel
private theorem t_684800 : sub13 684800 := by unfold sub13; decide +kernel
private theorem t_1039094 : sub13 1039094 := by unfold sub13; decide +kernel
private theorem t_6830 : sub13 6830 := by unfold sub13; decide +kernel
private theorem t_715418 : sub13 715418 := by unfold sub13; decide +kernel
private theorem t_597320 : sub13 597320 := by unfold sub13; decide +kernel
private theorem t_951614 : sub13 951614 := by unfold sub13; decide +kernel
private theorem t_46196 : sub13 46196 := by unfold sub13; decide +kernel
private theorem t_400490 : sub13 400490 := by unfold sub13; decide +kernel
private theorem t_282392 : sub13 282392 := by unfold sub13; decide +kernel
private theorem t_990980 : sub13 990980 := by unfold sub13; decide +kernel
private theorem t_19952 : sub13 19952 := by unfold sub13; decide +kernel
private theorem t_728540 : sub13 728540 := by unfold sub13; decide +kernel
private theorem t_138050 : sub13 138050 := by unfold sub13; decide +kernel
private theorem t_846638 : sub13 846638 := by unfold sub13; decide +kernel
private theorem t_59318 : sub13 59318 := by unfold sub13; decide +kernel
private theorem t_413612 : sub13 413612 := by unfold sub13; decide +kernel
private theorem t_177416 : sub13 177416 := by unfold sub13; decide +kernel
private theorem t_531710 : sub13 531710 := by unfold sub13; decide +kernel
private theorem t_17036 : sub13 17036 := by unfold sub13; decide +kernel
private theorem t_725624 : sub13 725624 := by unfold sub13; decide +kernel
private theorem t_607526 : sub13 607526 := by unfold sub13; decide +kernel
private theorem t_961820 : sub13 961820 := by unfold sub13; decide +kernel
private theorem t_213866 : sub13 213866 := by unfold sub13; decide +kernel
private theorem t_568160 : sub13 568160 := by unfold sub13; decide +kernel
private theorem t_331964 : sub13 331964 := by unfold sub13; decide +kernel
private theorem t_686258 : sub13 686258 := by unfold sub13; decide +kernel
private theorem t_30158 : sub13 30158 := by unfold sub13; decide +kernel
private theorem t_738746 : sub13 738746 := by unfold sub13; decide +kernel
private theorem t_148256 : sub13 148256 := by unfold sub13; decide +kernel
private theorem t_856844 : sub13 856844 := by unfold sub13; decide +kernel
private theorem t_463184 : sub13 463184 := by unfold sub13; decide +kernel
private theorem t_817478 : sub13 817478 := by unfold sub13; decide +kernel
private theorem t_345086 : sub13 345086 := by unfold sub13; decide +kernel
private theorem t_699380 : sub13 699380 := by unfold sub13; decide +kernel
private theorem t_375704 : sub13 375704 := by unfold sub13; decide +kernel
private theorem t_729998 : sub13 729998 := by unfold sub13; decide +kernel
private theorem t_257606 : sub13 257606 := by unfold sub13; decide +kernel
private theorem t_611900 : sub13 611900 := by unfold sub13; decide +kernel
private theorem t_60776 : sub13 60776 := by unfold sub13; decide +kernel
private theorem t_769364 : sub13 769364 := by unfold sub13; decide +kernel
private theorem t_651266 : sub13 651266 := by unfold sub13; decide +kernel
private theorem t_1005560 : sub13 1005560 := by unfold sub13; decide +kernel
private theorem t_388826 : sub13 388826 := by unfold sub13; decide +kernel
private theorem t_743120 : sub13 743120 := by unfold sub13; decide +kernel
private theorem t_506924 : sub13 506924 := by unfold sub13; decide +kernel
private theorem t_861218 : sub13 861218 := by unfold sub13; decide +kernel
private theorem t_73898 : sub13 73898 := by unfold sub13; decide +kernel
private theorem t_782486 : sub13 782486 := by unfold sub13; decide +kernel
private theorem t_191996 : sub13 191996 := by unfold sub13; decide +kernel
private theorem t_900584 : sub13 900584 := by unfold sub13; decide +kernel
private def R_998 : List ℕ := [2456, 356750, 238652, 947240, 553580, 907874, 671678, 1025972, 15578, 369872, 133676, 487970, 94310, 802898, 684800, 1039094, 6830, 715418, 597320, 951614, 46196, 400490, 282392, 990980, 19952, 728540, 138050, 846638, 59318, 413612, 177416, 531710, 17036, 725624, 607526, 961820, 213866, 568160, 331964, 686258, 30158, 738746, 148256, 856844, 463184, 817478, 345086, 699380, 375704, 729998, 257606, 611900, 60776, 769364, 651266, 1005560, 388826, 743120, 506924, 861218, 73898, 782486, 191996, 900584]
private theorem lift_998 : treeOk (fun r _ => decide (r ∈ R_998)) 6 2187 1458 s7 998 (powTwoMod M 11 998) = true := by unfold R_998; decide +kernel
private theorem all_998 : ∀ r ∈ R_998, sub13 r := (mem_cons_ok t_2456 (mem_cons_ok t_356750 (mem_cons_ok t_238652 (mem_cons_ok t_947240 (mem_cons_ok t_553580 (mem_cons_ok t_907874 (mem_cons_ok t_671678 (mem_cons_ok t_1025972 (mem_cons_ok t_15578 (mem_cons_ok t_369872 (mem_cons_ok t_133676 (mem_cons_ok t_487970 (mem_cons_ok t_94310 (mem_cons_ok t_802898 (mem_cons_ok t_684800 (mem_cons_ok t_1039094 (mem_cons_ok t_6830 (mem_cons_ok t_715418 (mem_cons_ok t_597320 (mem_cons_ok t_951614 (mem_cons_ok t_46196 (mem_cons_ok t_400490 (mem_cons_ok t_282392 (mem_cons_ok t_990980 (mem_cons_ok t_19952 (mem_cons_ok t_728540 (mem_cons_ok t_138050 (mem_cons_ok t_846638 (mem_cons_ok t_59318 (mem_cons_ok t_413612 (mem_cons_ok t_177416 (mem_cons_ok t_531710 (mem_cons_ok t_17036 (mem_cons_ok t_725624 (mem_cons_ok t_607526 (mem_cons_ok t_961820 (mem_cons_ok t_213866 (mem_cons_ok t_568160 (mem_cons_ok t_331964 (mem_cons_ok t_686258 (mem_cons_ok t_30158 (mem_cons_ok t_738746 (mem_cons_ok t_148256 (mem_cons_ok t_856844 (mem_cons_ok t_463184 (mem_cons_ok t_817478 (mem_cons_ok t_345086 (mem_cons_ok t_699380 (mem_cons_ok t_375704 (mem_cons_ok t_729998 (mem_cons_ok t_257606 (mem_cons_ok t_611900 (mem_cons_ok t_60776 (mem_cons_ok t_769364 (mem_cons_ok t_651266 (mem_cons_ok t_1005560 (mem_cons_ok t_388826 (mem_cons_ok t_743120 (mem_cons_ok t_506924 (mem_cons_ok t_861218 (mem_cons_ok t_73898 (mem_cons_ok t_782486 (mem_cons_ok t_191996 (mem_cons_ok t_900584 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13310 : sub13 13310 := by unfold sub13; decide +kernel
private theorem t_367604 : sub13 367604 := by unfold sub13; decide +kernel
private theorem t_249506 : sub13 249506 := by unfold sub13; decide +kernel
private theorem t_958094 : sub13 958094 := by unfold sub13; decide +kernel
private theorem t_406970 : sub13 406970 := by unfold sub13; decide +kernel
private theorem t_761264 : sub13 761264 := by unfold sub13; decide +kernel
private theorem t_288872 : sub13 288872 := by unfold sub13; decide +kernel
private theorem t_643166 : sub13 643166 := by unfold sub13; decide +kernel
private theorem t_26432 : sub13 26432 := by unfold sub13; decide +kernel
private theorem t_380726 : sub13 380726 := by unfold sub13; decide +kernel
private theorem t_144530 : sub13 144530 := by unfold sub13; decide +kernel
private theorem t_498824 : sub13 498824 := by unfold sub13; decide +kernel
private theorem t_420092 : sub13 420092 := by unfold sub13; decide +kernel
private theorem t_774386 : sub13 774386 := by unfold sub13; decide +kernel
private theorem t_538190 : sub13 538190 := by unfold sub13; decide +kernel
private theorem t_892484 : sub13 892484 := by unfold sub13; decide +kernel
private theorem t_363230 : sub13 363230 := by unfold sub13; decide +kernel
private theorem t_717524 : sub13 717524 := by unfold sub13; decide +kernel
private theorem t_245132 : sub13 245132 := by unfold sub13; decide +kernel
private theorem t_599426 : sub13 599426 := by unfold sub13; decide +kernel
private theorem t_205766 : sub13 205766 := by unfold sub13; decide +kernel
private theorem t_914354 : sub13 914354 := by unfold sub13; decide +kernel
private theorem t_323864 : sub13 323864 := by unfold sub13; decide +kernel
private theorem t_1032452 : sub13 1032452 := by unfold sub13; decide +kernel
private theorem t_376352 : sub13 376352 := by unfold sub13; decide +kernel
private theorem t_730646 : sub13 730646 := by unfold sub13; decide +kernel
private theorem t_494450 : sub13 494450 := by unfold sub13; decide +kernel
private theorem t_848744 : sub13 848744 := by unfold sub13; decide +kernel
private theorem t_100790 : sub13 100790 := by unfold sub13; decide +kernel
private theorem t_455084 : sub13 455084 := by unfold sub13; decide +kernel
private theorem t_336986 : sub13 336986 := by unfold sub13; decide +kernel
private theorem t_1045574 : sub13 1045574 := by unfold sub13; decide +kernel
private theorem t_395306 : sub13 395306 := by unfold sub13; decide +kernel
private theorem t_749600 : sub13 749600 := by unfold sub13; decide +kernel
private theorem t_513404 : sub13 513404 := by unfold sub13; decide +kernel
private theorem t_867698 : sub13 867698 := by unfold sub13; decide +kernel
private theorem t_80378 : sub13 80378 := by unfold sub13; decide +kernel
private theorem t_788966 : sub13 788966 := by unfold sub13; decide +kernel
private theorem t_198476 : sub13 198476 := by unfold sub13; decide +kernel
private theorem t_907064 : sub13 907064 := by unfold sub13; decide +kernel
private theorem t_382184 : sub13 382184 := by unfold sub13; decide +kernel
private theorem t_736478 : sub13 736478 := by unfold sub13; decide +kernel
private theorem t_264086 : sub13 264086 := by unfold sub13; decide +kernel
private theorem t_618380 : sub13 618380 := by unfold sub13; decide +kernel
private theorem t_67256 : sub13 67256 := by unfold sub13; decide +kernel
private theorem t_775844 : sub13 775844 := by unfold sub13; decide +kernel
private theorem t_657746 : sub13 657746 := by unfold sub13; decide +kernel
private theorem t_1012040 : sub13 1012040 := by unfold sub13; decide +kernel
private theorem t_23516 : sub13 23516 := by unfold sub13; decide +kernel
private theorem t_732104 : sub13 732104 := by unfold sub13; decide +kernel
private theorem t_614006 : sub13 614006 := by unfold sub13; decide +kernel
private theorem t_968300 : sub13 968300 := by unfold sub13; decide +kernel
private theorem t_220346 : sub13 220346 := by unfold sub13; decide +kernel
private theorem t_574640 : sub13 574640 := by unfold sub13; decide +kernel
private theorem t_338444 : sub13 338444 := by unfold sub13; decide +kernel
private theorem t_692738 : sub13 692738 := by unfold sub13; decide +kernel
private theorem t_36638 : sub13 36638 := by unfold sub13; decide +kernel
private theorem t_745226 : sub13 745226 := by unfold sub13; decide +kernel
private theorem t_154736 : sub13 154736 := by unfold sub13; decide +kernel
private theorem t_863324 : sub13 863324 := by unfold sub13; decide +kernel
private theorem t_469664 : sub13 469664 := by unfold sub13; decide +kernel
private theorem t_823958 : sub13 823958 := by unfold sub13; decide +kernel
private theorem t_351566 : sub13 351566 := by unfold sub13; decide +kernel
private theorem t_705860 : sub13 705860 := by unfold sub13; decide +kernel
private def R_188 : List ℕ := [13310, 367604, 249506, 958094, 406970, 761264, 288872, 643166, 26432, 380726, 144530, 498824, 420092, 774386, 538190, 892484, 363230, 717524, 245132, 599426, 205766, 914354, 323864, 1032452, 376352, 730646, 494450, 848744, 100790, 455084, 336986, 1045574, 395306, 749600, 513404, 867698, 80378, 788966, 198476, 907064, 382184, 736478, 264086, 618380, 67256, 775844, 657746, 1012040, 23516, 732104, 614006, 968300, 220346, 574640, 338444, 692738, 36638, 745226, 154736, 863324, 469664, 823958, 351566, 705860]
private theorem lift_188 : treeOk (fun r _ => decide (r ∈ R_188)) 6 2187 1458 s7 188 (powTwoMod M 11 188) = true := by unfold R_188; decide +kernel
private theorem all_188 : ∀ r ∈ R_188, sub13 r := (mem_cons_ok t_13310 (mem_cons_ok t_367604 (mem_cons_ok t_249506 (mem_cons_ok t_958094 (mem_cons_ok t_406970 (mem_cons_ok t_761264 (mem_cons_ok t_288872 (mem_cons_ok t_643166 (mem_cons_ok t_26432 (mem_cons_ok t_380726 (mem_cons_ok t_144530 (mem_cons_ok t_498824 (mem_cons_ok t_420092 (mem_cons_ok t_774386 (mem_cons_ok t_538190 (mem_cons_ok t_892484 (mem_cons_ok t_363230 (mem_cons_ok t_717524 (mem_cons_ok t_245132 (mem_cons_ok t_599426 (mem_cons_ok t_205766 (mem_cons_ok t_914354 (mem_cons_ok t_323864 (mem_cons_ok t_1032452 (mem_cons_ok t_376352 (mem_cons_ok t_730646 (mem_cons_ok t_494450 (mem_cons_ok t_848744 (mem_cons_ok t_100790 (mem_cons_ok t_455084 (mem_cons_ok t_336986 (mem_cons_ok t_1045574 (mem_cons_ok t_395306 (mem_cons_ok t_749600 (mem_cons_ok t_513404 (mem_cons_ok t_867698 (mem_cons_ok t_80378 (mem_cons_ok t_788966 (mem_cons_ok t_198476 (mem_cons_ok t_907064 (mem_cons_ok t_382184 (mem_cons_ok t_736478 (mem_cons_ok t_264086 (mem_cons_ok t_618380 (mem_cons_ok t_67256 (mem_cons_ok t_775844 (mem_cons_ok t_657746 (mem_cons_ok t_1012040 (mem_cons_ok t_23516 (mem_cons_ok t_732104 (mem_cons_ok t_614006 (mem_cons_ok t_968300 (mem_cons_ok t_220346 (mem_cons_ok t_574640 (mem_cons_ok t_338444 (mem_cons_ok t_692738 (mem_cons_ok t_36638 (mem_cons_ok t_745226 (mem_cons_ok t_154736 (mem_cons_ok t_863324 (mem_cons_ok t_469664 (mem_cons_ok t_823958 (mem_cons_ok t_351566 (mem_cons_ok t_705860 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_491048 : sub13 491048 := by unfold sub13; decide +kernel
private theorem t_845342 : sub13 845342 := by unfold sub13; decide +kernel
private theorem t_609146 : sub13 609146 := by unfold sub13; decide +kernel
private theorem t_963440 : sub13 963440 := by unfold sub13; decide +kernel
private theorem t_97388 : sub13 97388 := by unfold sub13; decide +kernel
private theorem t_451682 : sub13 451682 := by unfold sub13; decide +kernel
private theorem t_215486 : sub13 215486 := by unfold sub13; decide +kernel
private theorem t_569780 : sub13 569780 := by unfold sub13; decide +kernel
private theorem t_31778 : sub13 31778 := by unfold sub13; decide +kernel
private theorem t_740366 : sub13 740366 := by unfold sub13; decide +kernel
private theorem t_622268 : sub13 622268 := by unfold sub13; decide +kernel
private theorem t_976562 : sub13 976562 := by unfold sub13; decide +kernel
private theorem t_228608 : sub13 228608 := by unfold sub13; decide +kernel
private theorem t_582902 : sub13 582902 := by unfold sub13; decide +kernel
private theorem t_346706 : sub13 346706 := by unfold sub13; decide +kernel
private theorem t_701000 : sub13 701000 := by unfold sub13; decide +kernel
private theorem t_141128 : sub13 141128 := by unfold sub13; decide +kernel
private theorem t_495422 : sub13 495422 := by unfold sub13; decide +kernel
private theorem t_259226 : sub13 259226 := by unfold sub13; decide +kernel
private theorem t_613520 : sub13 613520 := by unfold sub13; decide +kernel
private theorem t_534788 : sub13 534788 := by unfold sub13; decide +kernel
private theorem t_889082 : sub13 889082 := by unfold sub13; decide +kernel
private theorem t_652886 : sub13 652886 := by unfold sub13; decide +kernel
private theorem t_1007180 : sub13 1007180 := by unfold sub13; decide +kernel
private theorem t_390446 : sub13 390446 := by unfold sub13; decide +kernel
private theorem t_744740 : sub13 744740 := by unfold sub13; decide +kernel
private theorem t_272348 : sub13 272348 := by unfold sub13; decide +kernel
private theorem t_626642 : sub13 626642 := by unfold sub13; decide +kernel
private theorem t_75518 : sub13 75518 := by unfold sub13; decide +kernel
private theorem t_784106 : sub13 784106 := by unfold sub13; decide +kernel
private theorem t_666008 : sub13 666008 := by unfold sub13; decide +kernel
private theorem t_1020302 : sub13 1020302 := by unfold sub13; decide +kernel
private theorem t_122174 : sub13 122174 := by unfold sub13; decide +kernel
private theorem t_476468 : sub13 476468 := by unfold sub13; decide +kernel
private theorem t_240272 : sub13 240272 := by unfold sub13; decide +kernel
private theorem t_594566 : sub13 594566 := by unfold sub13; decide +kernel
private theorem t_82808 : sub13 82808 := by unfold sub13; decide +kernel
private theorem t_791396 : sub13 791396 := by unfold sub13; decide +kernel
private theorem t_200906 : sub13 200906 := by unfold sub13; decide +kernel
private theorem t_909494 : sub13 909494 := by unfold sub13; decide +kernel
private theorem t_371492 : sub13 371492 := by unfold sub13; decide +kernel
private theorem t_725786 : sub13 725786 := by unfold sub13; decide +kernel
private theorem t_253394 : sub13 253394 := by unfold sub13; decide +kernel
private theorem t_607688 : sub13 607688 := by unfold sub13; decide +kernel
private theorem t_214028 : sub13 214028 := by unfold sub13; decide +kernel
private theorem t_922616 : sub13 922616 := by unfold sub13; decide +kernel
private theorem t_332126 : sub13 332126 := by unfold sub13; decide +kernel
private theorem t_1040714 : sub13 1040714 := by unfold sub13; decide +kernel
private theorem t_126548 : sub13 126548 := by unfold sub13; decide +kernel
private theorem t_835136 : sub13 835136 := by unfold sub13; decide +kernel
private theorem t_244646 : sub13 244646 := by unfold sub13; decide +kernel
private theorem t_953234 : sub13 953234 := by unfold sub13; decide +kernel
private theorem t_165914 : sub13 165914 := by unfold sub13; decide +kernel
private theorem t_520208 : sub13 520208 := by unfold sub13; decide +kernel
private theorem t_284012 : sub13 284012 := by unfold sub13; decide +kernel
private theorem t_638306 : sub13 638306 := by unfold sub13; decide +kernel
private theorem t_21572 : sub13 21572 := by unfold sub13; decide +kernel
private theorem t_375866 : sub13 375866 := by unfold sub13; decide +kernel
private theorem t_257768 : sub13 257768 := by unfold sub13; decide +kernel
private theorem t_966356 : sub13 966356 := by unfold sub13; decide +kernel
private theorem t_415232 : sub13 415232 := by unfold sub13; decide +kernel
private theorem t_769526 : sub13 769526 := by unfold sub13; decide +kernel
private theorem t_297134 : sub13 297134 := by unfold sub13; decide +kernel
private theorem t_651428 : sub13 651428 := by unfold sub13; decide +kernel
private def R_1160 : List ℕ := [491048, 845342, 609146, 963440, 97388, 451682, 215486, 569780, 31778, 740366, 622268, 976562, 228608, 582902, 346706, 701000, 141128, 495422, 259226, 613520, 534788, 889082, 652886, 1007180, 390446, 744740, 272348, 626642, 75518, 784106, 666008, 1020302, 122174, 476468, 240272, 594566, 82808, 791396, 200906, 909494, 371492, 725786, 253394, 607688, 214028, 922616, 332126, 1040714, 126548, 835136, 244646, 953234, 165914, 520208, 284012, 638306, 21572, 375866, 257768, 966356, 415232, 769526, 297134, 651428]
private theorem lift_1160 : treeOk (fun r _ => decide (r ∈ R_1160)) 6 2187 1458 s7 1160 (powTwoMod M 11 1160) = true := by unfold R_1160; decide +kernel
private theorem all_1160 : ∀ r ∈ R_1160, sub13 r := (mem_cons_ok t_491048 (mem_cons_ok t_845342 (mem_cons_ok t_609146 (mem_cons_ok t_963440 (mem_cons_ok t_97388 (mem_cons_ok t_451682 (mem_cons_ok t_215486 (mem_cons_ok t_569780 (mem_cons_ok t_31778 (mem_cons_ok t_740366 (mem_cons_ok t_622268 (mem_cons_ok t_976562 (mem_cons_ok t_228608 (mem_cons_ok t_582902 (mem_cons_ok t_346706 (mem_cons_ok t_701000 (mem_cons_ok t_141128 (mem_cons_ok t_495422 (mem_cons_ok t_259226 (mem_cons_ok t_613520 (mem_cons_ok t_534788 (mem_cons_ok t_889082 (mem_cons_ok t_652886 (mem_cons_ok t_1007180 (mem_cons_ok t_390446 (mem_cons_ok t_744740 (mem_cons_ok t_272348 (mem_cons_ok t_626642 (mem_cons_ok t_75518 (mem_cons_ok t_784106 (mem_cons_ok t_666008 (mem_cons_ok t_1020302 (mem_cons_ok t_122174 (mem_cons_ok t_476468 (mem_cons_ok t_240272 (mem_cons_ok t_594566 (mem_cons_ok t_82808 (mem_cons_ok t_791396 (mem_cons_ok t_200906 (mem_cons_ok t_909494 (mem_cons_ok t_371492 (mem_cons_ok t_725786 (mem_cons_ok t_253394 (mem_cons_ok t_607688 (mem_cons_ok t_214028 (mem_cons_ok t_922616 (mem_cons_ok t_332126 (mem_cons_ok t_1040714 (mem_cons_ok t_126548 (mem_cons_ok t_835136 (mem_cons_ok t_244646 (mem_cons_ok t_953234 (mem_cons_ok t_165914 (mem_cons_ok t_520208 (mem_cons_ok t_284012 (mem_cons_ok t_638306 (mem_cons_ok t_21572 (mem_cons_ok t_375866 (mem_cons_ok t_257768 (mem_cons_ok t_966356 (mem_cons_ok t_415232 (mem_cons_ok t_769526 (mem_cons_ok t_297134 (mem_cons_ok t_651428 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_123986 : sub13 123986 := by unfold sub13; decide +kernel
private theorem t_832574 : sub13 832574 := by unfold sub13; decide +kernel
private theorem t_242084 : sub13 242084 := by unfold sub13; decide +kernel
private theorem t_950672 : sub13 950672 := by unfold sub13; decide +kernel
private theorem t_84620 : sub13 84620 := by unfold sub13; decide +kernel
private theorem t_438914 : sub13 438914 := by unfold sub13; decide +kernel
private theorem t_202718 : sub13 202718 := by unfold sub13; decide +kernel
private theorem t_557012 : sub13 557012 := by unfold sub13; decide +kernel
private theorem t_19010 : sub13 19010 := by unfold sub13; decide +kernel
private theorem t_373304 : sub13 373304 := by unfold sub13; decide +kernel
private theorem t_137108 : sub13 137108 := by unfold sub13; decide +kernel
private theorem t_491402 : sub13 491402 := by unfold sub13; decide +kernel
private theorem t_452036 : sub13 452036 := by unfold sub13; decide +kernel
private theorem t_806330 : sub13 806330 := by unfold sub13; decide +kernel
private theorem t_333938 : sub13 333938 := by unfold sub13; decide +kernel
private theorem t_688232 : sub13 688232 := by unfold sub13; decide +kernel
private theorem t_167726 : sub13 167726 := by unfold sub13; decide +kernel
private theorem t_522020 : sub13 522020 := by unfold sub13; decide +kernel
private theorem t_285824 : sub13 285824 := by unfold sub13; decide +kernel
private theorem t_640118 : sub13 640118 := by unfold sub13; decide +kernel
private theorem t_207092 : sub13 207092 := by unfold sub13; decide +kernel
private theorem t_915680 : sub13 915680 := by unfold sub13; decide +kernel
private theorem t_325190 : sub13 325190 := by unfold sub13; decide +kernel
private theorem t_1033778 : sub13 1033778 := by unfold sub13; decide +kernel
private theorem t_417044 : sub13 417044 := by unfold sub13; decide +kernel
private theorem t_771338 : sub13 771338 := by unfold sub13; decide +kernel
private theorem t_535142 : sub13 535142 := by unfold sub13; decide +kernel
private theorem t_889436 : sub13 889436 := by unfold sub13; decide +kernel
private theorem t_102116 : sub13 102116 := by unfold sub13; decide +kernel
private theorem t_456410 : sub13 456410 := by unfold sub13; decide +kernel
private theorem t_220214 : sub13 220214 := by unfold sub13; decide +kernel
private theorem t_574508 : sub13 574508 := by unfold sub13; decide +kernel
private theorem t_361640 : sub13 361640 := by unfold sub13; decide +kernel
private theorem t_715934 : sub13 715934 := by unfold sub13; decide +kernel
private theorem t_479738 : sub13 479738 := by unfold sub13; decide +kernel
private theorem t_834032 : sub13 834032 := by unfold sub13; decide +kernel
private theorem t_46712 : sub13 46712 := by unfold sub13; decide +kernel
private theorem t_401006 : sub13 401006 := by unfold sub13; decide +kernel
private theorem t_164810 : sub13 164810 := by unfold sub13; decide +kernel
private theorem t_519104 : sub13 519104 := by unfold sub13; decide +kernel
private theorem t_151688 : sub13 151688 := by unfold sub13; decide +kernel
private theorem t_860276 : sub13 860276 := by unfold sub13; decide +kernel
private theorem t_269786 : sub13 269786 := by unfold sub13; decide +kernel
private theorem t_978374 : sub13 978374 := by unfold sub13; decide +kernel
private theorem t_112322 : sub13 112322 := by unfold sub13; decide +kernel
private theorem t_466616 : sub13 466616 := by unfold sub13; decide +kernel
private theorem t_230420 : sub13 230420 := by unfold sub13; decide +kernel
private theorem t_584714 : sub13 584714 := by unfold sub13; decide +kernel
private theorem t_129818 : sub13 129818 := by unfold sub13; decide +kernel
private theorem t_484112 : sub13 484112 := by unfold sub13; decide +kernel
private theorem t_247916 : sub13 247916 := by unfold sub13; decide +kernel
private theorem t_602210 : sub13 602210 := by unfold sub13; decide +kernel
private theorem t_444746 : sub13 444746 := by unfold sub13; decide +kernel
private theorem t_799040 : sub13 799040 := by unfold sub13; decide +kernel
private theorem t_562844 : sub13 562844 := by unfold sub13; decide +kernel
private theorem t_917138 : sub13 917138 := by unfold sub13; decide +kernel
private theorem t_195428 : sub13 195428 := by unfold sub13; decide +kernel
private theorem t_549722 : sub13 549722 := by unfold sub13; decide +kernel
private theorem t_313526 : sub13 313526 := by unfold sub13; decide +kernel
private theorem t_667820 : sub13 667820 := by unfold sub13; decide +kernel
private theorem t_234794 : sub13 234794 := by unfold sub13; decide +kernel
private theorem t_943382 : sub13 943382 := by unfold sub13; decide +kernel
private theorem t_352892 : sub13 352892 := by unfold sub13; decide +kernel
private theorem t_1061480 : sub13 1061480 := by unfold sub13; decide +kernel
private def R_56 : List ℕ := [123986, 832574, 242084, 950672, 84620, 438914, 202718, 557012, 19010, 373304, 137108, 491402, 452036, 806330, 333938, 688232, 167726, 522020, 285824, 640118, 207092, 915680, 325190, 1033778, 417044, 771338, 535142, 889436, 102116, 456410, 220214, 574508, 361640, 715934, 479738, 834032, 46712, 401006, 164810, 519104, 151688, 860276, 269786, 978374, 112322, 466616, 230420, 584714, 129818, 484112, 247916, 602210, 444746, 799040, 562844, 917138, 195428, 549722, 313526, 667820, 234794, 943382, 352892, 1061480]
private theorem lift_56 : treeOk (fun r _ => decide (r ∈ R_56)) 6 2187 1458 s7 56 (powTwoMod M 11 56) = true := by unfold R_56; decide +kernel
private theorem all_56 : ∀ r ∈ R_56, sub13 r := (mem_cons_ok t_123986 (mem_cons_ok t_832574 (mem_cons_ok t_242084 (mem_cons_ok t_950672 (mem_cons_ok t_84620 (mem_cons_ok t_438914 (mem_cons_ok t_202718 (mem_cons_ok t_557012 (mem_cons_ok t_19010 (mem_cons_ok t_373304 (mem_cons_ok t_137108 (mem_cons_ok t_491402 (mem_cons_ok t_452036 (mem_cons_ok t_806330 (mem_cons_ok t_333938 (mem_cons_ok t_688232 (mem_cons_ok t_167726 (mem_cons_ok t_522020 (mem_cons_ok t_285824 (mem_cons_ok t_640118 (mem_cons_ok t_207092 (mem_cons_ok t_915680 (mem_cons_ok t_325190 (mem_cons_ok t_1033778 (mem_cons_ok t_417044 (mem_cons_ok t_771338 (mem_cons_ok t_535142 (mem_cons_ok t_889436 (mem_cons_ok t_102116 (mem_cons_ok t_456410 (mem_cons_ok t_220214 (mem_cons_ok t_574508 (mem_cons_ok t_361640 (mem_cons_ok t_715934 (mem_cons_ok t_479738 (mem_cons_ok t_834032 (mem_cons_ok t_46712 (mem_cons_ok t_401006 (mem_cons_ok t_164810 (mem_cons_ok t_519104 (mem_cons_ok t_151688 (mem_cons_ok t_860276 (mem_cons_ok t_269786 (mem_cons_ok t_978374 (mem_cons_ok t_112322 (mem_cons_ok t_466616 (mem_cons_ok t_230420 (mem_cons_ok t_584714 (mem_cons_ok t_129818 (mem_cons_ok t_484112 (mem_cons_ok t_247916 (mem_cons_ok t_602210 (mem_cons_ok t_444746 (mem_cons_ok t_799040 (mem_cons_ok t_562844 (mem_cons_ok t_917138 (mem_cons_ok t_195428 (mem_cons_ok t_549722 (mem_cons_ok t_313526 (mem_cons_ok t_667820 (mem_cons_ok t_234794 (mem_cons_ok t_943382 (mem_cons_ok t_352892 (mem_cons_ok t_1061480 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_158492 : sub13 158492 := by unfold sub13; decide +kernel
private theorem t_512786 : sub13 512786 := by unfold sub13; decide +kernel
private theorem t_276590 : sub13 276590 := by unfold sub13; decide +kernel
private theorem t_630884 : sub13 630884 := by unfold sub13; decide +kernel
private theorem t_197858 : sub13 197858 := by unfold sub13; decide +kernel
private theorem t_906446 : sub13 906446 := by unfold sub13; decide +kernel
private theorem t_315956 : sub13 315956 := by unfold sub13; decide +kernel
private theorem t_1024544 : sub13 1024544 := by unfold sub13; decide +kernel
private theorem t_407810 : sub13 407810 := by unfold sub13; decide +kernel
private theorem t_762104 : sub13 762104 := by unfold sub13; decide +kernel
private theorem t_525908 : sub13 525908 := by unfold sub13; decide +kernel
private theorem t_880202 : sub13 880202 := by unfold sub13; decide +kernel
private theorem t_92882 : sub13 92882 := by unfold sub13; decide +kernel
private theorem t_447176 : sub13 447176 := by unfold sub13; decide +kernel
private theorem t_210980 : sub13 210980 := by unfold sub13; decide +kernel
private theorem t_565274 : sub13 565274 := by unfold sub13; decide +kernel
private theorem t_9776 : sub13 9776 := by unfold sub13; decide +kernel
private theorem t_364070 : sub13 364070 := by unfold sub13; decide +kernel
private theorem t_127874 : sub13 127874 := by unfold sub13; decide +kernel
private theorem t_482168 : sub13 482168 := by unfold sub13; decide +kernel
private theorem t_442802 : sub13 442802 := by unfold sub13; decide +kernel
private theorem t_797096 : sub13 797096 := by unfold sub13; decide +kernel
private theorem t_324704 : sub13 324704 := by unfold sub13; decide +kernel
private theorem t_678998 : sub13 678998 := by unfold sub13; decide +kernel
private theorem t_75386 : sub13 75386 := by unfold sub13; decide +kernel
private theorem t_429680 : sub13 429680 := by unfold sub13; decide +kernel
private theorem t_193484 : sub13 193484 := by unfold sub13; decide +kernel
private theorem t_547778 : sub13 547778 := by unfold sub13; decide +kernel
private theorem t_114752 : sub13 114752 := by unfold sub13; decide +kernel
private theorem t_823340 : sub13 823340 := by unfold sub13; decide +kernel
private theorem t_232850 : sub13 232850 := by unfold sub13; decide +kernel
private theorem t_941438 : sub13 941438 := by unfold sub13; decide +kernel
private theorem t_120584 : sub13 120584 := by unfold sub13; decide +kernel
private theorem t_474878 : sub13 474878 := by unfold sub13; decide +kernel
private theorem t_238682 : sub13 238682 := by unfold sub13; decide +kernel
private theorem t_592976 : sub13 592976 := by unfold sub13; decide +kernel
private theorem t_435512 : sub13 435512 := by unfold sub13; decide +kernel
private theorem t_789806 : sub13 789806 := by unfold sub13; decide +kernel
private theorem t_553610 : sub13 553610 := by unfold sub13; decide +kernel
private theorem t_907904 : sub13 907904 := by unfold sub13; decide +kernel
private theorem t_186194 : sub13 186194 := by unfold sub13; decide +kernel
private theorem t_540488 : sub13 540488 := by unfold sub13; decide +kernel
private theorem t_304292 : sub13 304292 := by unfold sub13; decide +kernel
private theorem t_658586 : sub13 658586 := by unfold sub13; decide +kernel
private theorem t_225560 : sub13 225560 := by unfold sub13; decide +kernel
private theorem t_934148 : sub13 934148 := by unfold sub13; decide +kernel
private theorem t_343658 : sub13 343658 := by unfold sub13; decide +kernel
private theorem t_1052246 : sub13 1052246 := by unfold sub13; decide +kernel
private theorem t_142454 : sub13 142454 := by unfold sub13; decide +kernel
private theorem t_851042 : sub13 851042 := by unfold sub13; decide +kernel
private theorem t_260552 : sub13 260552 := by unfold sub13; decide +kernel
private theorem t_969140 : sub13 969140 := by unfold sub13; decide +kernel
private theorem t_103088 : sub13 103088 := by unfold sub13; decide +kernel
private theorem t_457382 : sub13 457382 := by unfold sub13; decide +kernel
private theorem t_221186 : sub13 221186 := by unfold sub13; decide +kernel
private theorem t_575480 : sub13 575480 := by unfold sub13; decide +kernel
private theorem t_37478 : sub13 37478 := by unfold sub13; decide +kernel
private theorem t_391772 : sub13 391772 := by unfold sub13; decide +kernel
private theorem t_155576 : sub13 155576 := by unfold sub13; decide +kernel
private theorem t_509870 : sub13 509870 := by unfold sub13; decide +kernel
private theorem t_470504 : sub13 470504 := by unfold sub13; decide +kernel
private theorem t_824798 : sub13 824798 := by unfold sub13; decide +kernel
private theorem t_352406 : sub13 352406 := by unfold sub13; decide +kernel
private theorem t_706700 : sub13 706700 := by unfold sub13; decide +kernel
private def R_1028 : List ℕ := [158492, 512786, 276590, 630884, 197858, 906446, 315956, 1024544, 407810, 762104, 525908, 880202, 92882, 447176, 210980, 565274, 9776, 364070, 127874, 482168, 442802, 797096, 324704, 678998, 75386, 429680, 193484, 547778, 114752, 823340, 232850, 941438, 120584, 474878, 238682, 592976, 435512, 789806, 553610, 907904, 186194, 540488, 304292, 658586, 225560, 934148, 343658, 1052246, 142454, 851042, 260552, 969140, 103088, 457382, 221186, 575480, 37478, 391772, 155576, 509870, 470504, 824798, 352406, 706700]
private theorem lift_1028 : treeOk (fun r _ => decide (r ∈ R_1028)) 6 2187 1458 s7 1028 (powTwoMod M 11 1028) = true := by unfold R_1028; decide +kernel
private theorem all_1028 : ∀ r ∈ R_1028, sub13 r := (mem_cons_ok t_158492 (mem_cons_ok t_512786 (mem_cons_ok t_276590 (mem_cons_ok t_630884 (mem_cons_ok t_197858 (mem_cons_ok t_906446 (mem_cons_ok t_315956 (mem_cons_ok t_1024544 (mem_cons_ok t_407810 (mem_cons_ok t_762104 (mem_cons_ok t_525908 (mem_cons_ok t_880202 (mem_cons_ok t_92882 (mem_cons_ok t_447176 (mem_cons_ok t_210980 (mem_cons_ok t_565274 (mem_cons_ok t_9776 (mem_cons_ok t_364070 (mem_cons_ok t_127874 (mem_cons_ok t_482168 (mem_cons_ok t_442802 (mem_cons_ok t_797096 (mem_cons_ok t_324704 (mem_cons_ok t_678998 (mem_cons_ok t_75386 (mem_cons_ok t_429680 (mem_cons_ok t_193484 (mem_cons_ok t_547778 (mem_cons_ok t_114752 (mem_cons_ok t_823340 (mem_cons_ok t_232850 (mem_cons_ok t_941438 (mem_cons_ok t_120584 (mem_cons_ok t_474878 (mem_cons_ok t_238682 (mem_cons_ok t_592976 (mem_cons_ok t_435512 (mem_cons_ok t_789806 (mem_cons_ok t_553610 (mem_cons_ok t_907904 (mem_cons_ok t_186194 (mem_cons_ok t_540488 (mem_cons_ok t_304292 (mem_cons_ok t_658586 (mem_cons_ok t_225560 (mem_cons_ok t_934148 (mem_cons_ok t_343658 (mem_cons_ok t_1052246 (mem_cons_ok t_142454 (mem_cons_ok t_851042 (mem_cons_ok t_260552 (mem_cons_ok t_969140 (mem_cons_ok t_103088 (mem_cons_ok t_457382 (mem_cons_ok t_221186 (mem_cons_ok t_575480 (mem_cons_ok t_37478 (mem_cons_ok t_391772 (mem_cons_ok t_155576 (mem_cons_ok t_509870 (mem_cons_ok t_470504 (mem_cons_ok t_824798 (mem_cons_ok t_352406 (mem_cons_ok t_706700 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_367634 : sub13 367634 := by unfold sub13; decide +kernel
private theorem t_721928 : sub13 721928 := by unfold sub13; decide +kernel
private theorem t_485732 : sub13 485732 := by unfold sub13; decide +kernel
private theorem t_840026 : sub13 840026 := by unfold sub13; decide +kernel
private theorem t_92072 : sub13 92072 := by unfold sub13; decide +kernel
private theorem t_800660 : sub13 800660 := by unfold sub13; decide +kernel
private theorem t_682562 : sub13 682562 := by unfold sub13; decide +kernel
private theorem t_1036856 : sub13 1036856 := by unfold sub13; decide +kernel
private theorem t_26462 : sub13 26462 := by unfold sub13; decide +kernel
private theorem t_735050 : sub13 735050 := by unfold sub13; decide +kernel
private theorem t_616952 : sub13 616952 := by unfold sub13; decide +kernel
private theorem t_971246 : sub13 971246 := by unfold sub13; decide +kernel
private theorem t_223292 : sub13 223292 := by unfold sub13; decide +kernel
private theorem t_931880 : sub13 931880 := by unfold sub13; decide +kernel
private theorem t_341390 : sub13 341390 := by unfold sub13; decide +kernel
private theorem t_1049978 : sub13 1049978 := by unfold sub13; decide +kernel
private theorem t_8966 : sub13 8966 := by unfold sub13; decide +kernel
private theorem t_717554 : sub13 717554 := by unfold sub13; decide +kernel
private theorem t_599456 : sub13 599456 := by unfold sub13; decide +kernel
private theorem t_953750 : sub13 953750 := by unfold sub13; decide +kernel
private theorem t_402626 : sub13 402626 := by unfold sub13; decide +kernel
private theorem t_756920 : sub13 756920 := by unfold sub13; decide +kernel
private theorem t_284528 : sub13 284528 := by unfold sub13; decide +kernel
private theorem t_638822 : sub13 638822 := by unfold sub13; decide +kernel
private theorem t_140186 : sub13 140186 := by unfold sub13; decide +kernel
private theorem t_848774 : sub13 848774 := by unfold sub13; decide +kernel
private theorem t_258284 : sub13 258284 := by unfold sub13; decide +kernel
private theorem t_966872 : sub13 966872 := by unfold sub13; decide +kernel
private theorem t_533846 : sub13 533846 := by unfold sub13; decide +kernel
private theorem t_888140 : sub13 888140 := by unfold sub13; decide +kernel
private theorem t_651944 : sub13 651944 := by unfold sub13; decide +kernel
private theorem t_1006238 : sub13 1006238 := by unfold sub13; decide +kernel
private theorem t_355970 : sub13 355970 := by unfold sub13; decide +kernel
private theorem t_710264 : sub13 710264 := by unfold sub13; decide +kernel
private theorem t_474068 : sub13 474068 := by unfold sub13; decide +kernel
private theorem t_828362 : sub13 828362 := by unfold sub13; decide +kernel
private theorem t_41042 : sub13 41042 := by unfold sub13; decide +kernel
private theorem t_395336 : sub13 395336 := by unfold sub13; decide +kernel
private theorem t_159140 : sub13 159140 := by unfold sub13; decide +kernel
private theorem t_513434 : sub13 513434 := by unfold sub13; decide +kernel
private theorem t_14798 : sub13 14798 := by unfold sub13; decide +kernel
private theorem t_723386 : sub13 723386 := by unfold sub13; decide +kernel
private theorem t_605288 : sub13 605288 := by unfold sub13; decide +kernel
private theorem t_959582 : sub13 959582 := by unfold sub13; decide +kernel
private theorem t_408458 : sub13 408458 := by unfold sub13; decide +kernel
private theorem t_762752 : sub13 762752 := by unfold sub13; decide +kernel
private theorem t_290360 : sub13 290360 := by unfold sub13; decide +kernel
private theorem t_644654 : sub13 644654 := by unfold sub13; decide +kernel
private theorem t_522182 : sub13 522182 := by unfold sub13; decide +kernel
private theorem t_876476 : sub13 876476 := by unfold sub13; decide +kernel
private theorem t_640280 : sub13 640280 := by unfold sub13; decide +kernel
private theorem t_994574 : sub13 994574 := by unfold sub13; decide +kernel
private theorem t_207254 : sub13 207254 := by unfold sub13; decide +kernel
private theorem t_561548 : sub13 561548 := by unfold sub13; decide +kernel
private theorem t_325352 : sub13 325352 := by unfold sub13; decide +kernel
private theorem t_679646 : sub13 679646 := by unfold sub13; decide +kernel
private theorem t_390962 : sub13 390962 := by unfold sub13; decide +kernel
private theorem t_745256 : sub13 745256 := by unfold sub13; decide +kernel
private theorem t_272864 : sub13 272864 := by unfold sub13; decide +kernel
private theorem t_627158 : sub13 627158 := by unfold sub13; decide +kernel
private theorem t_76034 : sub13 76034 := by unfold sub13; decide +kernel
private theorem t_430328 : sub13 430328 := by unfold sub13; decide +kernel
private theorem t_312230 : sub13 312230 := by unfold sub13; decide +kernel
private theorem t_1020818 : sub13 1020818 := by unfold sub13; decide +kernel
private def R_218 : List ℕ := [367634, 721928, 485732, 840026, 92072, 800660, 682562, 1036856, 26462, 735050, 616952, 971246, 223292, 931880, 341390, 1049978, 8966, 717554, 599456, 953750, 402626, 756920, 284528, 638822, 140186, 848774, 258284, 966872, 533846, 888140, 651944, 1006238, 355970, 710264, 474068, 828362, 41042, 395336, 159140, 513434, 14798, 723386, 605288, 959582, 408458, 762752, 290360, 644654, 522182, 876476, 640280, 994574, 207254, 561548, 325352, 679646, 390962, 745256, 272864, 627158, 76034, 430328, 312230, 1020818]
private theorem lift_218 : treeOk (fun r _ => decide (r ∈ R_218)) 6 2187 1458 s7 218 (powTwoMod M 11 218) = true := by unfold R_218; decide +kernel
private theorem all_218 : ∀ r ∈ R_218, sub13 r := (mem_cons_ok t_367634 (mem_cons_ok t_721928 (mem_cons_ok t_485732 (mem_cons_ok t_840026 (mem_cons_ok t_92072 (mem_cons_ok t_800660 (mem_cons_ok t_682562 (mem_cons_ok t_1036856 (mem_cons_ok t_26462 (mem_cons_ok t_735050 (mem_cons_ok t_616952 (mem_cons_ok t_971246 (mem_cons_ok t_223292 (mem_cons_ok t_931880 (mem_cons_ok t_341390 (mem_cons_ok t_1049978 (mem_cons_ok t_8966 (mem_cons_ok t_717554 (mem_cons_ok t_599456 (mem_cons_ok t_953750 (mem_cons_ok t_402626 (mem_cons_ok t_756920 (mem_cons_ok t_284528 (mem_cons_ok t_638822 (mem_cons_ok t_140186 (mem_cons_ok t_848774 (mem_cons_ok t_258284 (mem_cons_ok t_966872 (mem_cons_ok t_533846 (mem_cons_ok t_888140 (mem_cons_ok t_651944 (mem_cons_ok t_1006238 (mem_cons_ok t_355970 (mem_cons_ok t_710264 (mem_cons_ok t_474068 (mem_cons_ok t_828362 (mem_cons_ok t_41042 (mem_cons_ok t_395336 (mem_cons_ok t_159140 (mem_cons_ok t_513434 (mem_cons_ok t_14798 (mem_cons_ok t_723386 (mem_cons_ok t_605288 (mem_cons_ok t_959582 (mem_cons_ok t_408458 (mem_cons_ok t_762752 (mem_cons_ok t_290360 (mem_cons_ok t_644654 (mem_cons_ok t_522182 (mem_cons_ok t_876476 (mem_cons_ok t_640280 (mem_cons_ok t_994574 (mem_cons_ok t_207254 (mem_cons_ok t_561548 (mem_cons_ok t_325352 (mem_cons_ok t_679646 (mem_cons_ok t_390962 (mem_cons_ok t_745256 (mem_cons_ok t_272864 (mem_cons_ok t_627158 (mem_cons_ok t_76034 (mem_cons_ok t_430328 (mem_cons_ok t_312230 (mem_cons_ok t_1020818 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_394850 : sub13 394850 := by unfold sub13; decide +kernel
private theorem t_749144 : sub13 749144 := by unfold sub13; decide +kernel
private theorem t_276752 : sub13 276752 := by unfold sub13; decide +kernel
private theorem t_631046 : sub13 631046 := by unfold sub13; decide +kernel
private theorem t_79922 : sub13 79922 := by unfold sub13; decide +kernel
private theorem t_434216 : sub13 434216 := by unfold sub13; decide +kernel
private theorem t_316118 : sub13 316118 := by unfold sub13; decide +kernel
private theorem t_1024706 : sub13 1024706 := by unfold sub13; decide +kernel
private theorem t_27434 : sub13 27434 := by unfold sub13; decide +kernel
private theorem t_381728 : sub13 381728 := by unfold sub13; decide +kernel
private theorem t_145532 : sub13 145532 := by unfold sub13; decide +kernel
private theorem t_499826 : sub13 499826 := by unfold sub13; decide +kernel
private theorem t_66800 : sub13 66800 := by unfold sub13; decide +kernel
private theorem t_775388 : sub13 775388 := by unfold sub13; decide +kernel
private theorem t_184898 : sub13 184898 := by unfold sub13; decide +kernel
private theorem t_893486 : sub13 893486 := by unfold sub13; decide +kernel
private theorem t_359858 : sub13 359858 := by unfold sub13; decide +kernel
private theorem t_714152 : sub13 714152 := by unfold sub13; decide +kernel
private theorem t_477956 : sub13 477956 := by unfold sub13; decide +kernel
private theorem t_832250 : sub13 832250 := by unfold sub13; decide +kernel
private theorem t_44930 : sub13 44930 := by unfold sub13; decide +kernel
private theorem t_399224 : sub13 399224 := by unfold sub13; decide +kernel
private theorem t_163028 : sub13 163028 := by unfold sub13; decide +kernel
private theorem t_517322 : sub13 517322 := by unfold sub13; decide +kernel
private theorem t_149906 : sub13 149906 := by unfold sub13; decide +kernel
private theorem t_858494 : sub13 858494 := by unfold sub13; decide +kernel
private theorem t_268004 : sub13 268004 := by unfold sub13; decide +kernel
private theorem t_976592 : sub13 976592 := by unfold sub13; decide +kernel
private theorem t_110540 : sub13 110540 := by unfold sub13; decide +kernel
private theorem t_464834 : sub13 464834 := by unfold sub13; decide +kernel
private theorem t_228638 : sub13 228638 := by unfold sub13; decide +kernel
private theorem t_582932 : sub13 582932 := by unfold sub13; decide +kernel
private theorem t_122204 : sub13 122204 := by unfold sub13; decide +kernel
private theorem t_476498 : sub13 476498 := by unfold sub13; decide +kernel
private theorem t_240302 : sub13 240302 := by unfold sub13; decide +kernel
private theorem t_594596 : sub13 594596 := by unfold sub13; decide +kernel
private theorem t_437132 : sub13 437132 := by unfold sub13; decide +kernel
private theorem t_791426 : sub13 791426 := by unfold sub13; decide +kernel
private theorem t_555230 : sub13 555230 := by unfold sub13; decide +kernel
private theorem t_909524 : sub13 909524 := by unfold sub13; decide +kernel
private theorem t_371522 : sub13 371522 := by unfold sub13; decide +kernel
private theorem t_725816 : sub13 725816 := by unfold sub13; decide +kernel
private theorem t_489620 : sub13 489620 := by unfold sub13; decide +kernel
private theorem t_843914 : sub13 843914 := by unfold sub13; decide +kernel
private theorem t_95960 : sub13 95960 := by unfold sub13; decide +kernel
private theorem t_804548 : sub13 804548 := by unfold sub13; decide +kernel
private theorem t_686450 : sub13 686450 := by unfold sub13; decide +kernel
private theorem t_1040744 : sub13 1040744 := by unfold sub13; decide +kernel
private theorem t_12854 : sub13 12854 := by unfold sub13; decide +kernel
private theorem t_721442 : sub13 721442 := by unfold sub13; decide +kernel
private theorem t_603344 : sub13 603344 := by unfold sub13; decide +kernel
private theorem t_957638 : sub13 957638 := by unfold sub13; decide +kernel
private theorem t_406514 : sub13 406514 := by unfold sub13; decide +kernel
private theorem t_760808 : sub13 760808 := by unfold sub13; decide +kernel
private theorem t_288416 : sub13 288416 := by unfold sub13; decide +kernel
private theorem t_642710 : sub13 642710 := by unfold sub13; decide +kernel
private theorem t_39098 : sub13 39098 := by unfold sub13; decide +kernel
private theorem t_393392 : sub13 393392 := by unfold sub13; decide +kernel
private theorem t_157196 : sub13 157196 := by unfold sub13; decide +kernel
private theorem t_511490 : sub13 511490 := by unfold sub13; decide +kernel
private theorem t_472124 : sub13 472124 := by unfold sub13; decide +kernel
private theorem t_826418 : sub13 826418 := by unfold sub13; decide +kernel
private theorem t_354026 : sub13 354026 := by unfold sub13; decide +kernel
private theorem t_708320 : sub13 708320 := by unfold sub13; decide +kernel
private def R_1190 : List ℕ := [394850, 749144, 276752, 631046, 79922, 434216, 316118, 1024706, 27434, 381728, 145532, 499826, 66800, 775388, 184898, 893486, 359858, 714152, 477956, 832250, 44930, 399224, 163028, 517322, 149906, 858494, 268004, 976592, 110540, 464834, 228638, 582932, 122204, 476498, 240302, 594596, 437132, 791426, 555230, 909524, 371522, 725816, 489620, 843914, 95960, 804548, 686450, 1040744, 12854, 721442, 603344, 957638, 406514, 760808, 288416, 642710, 39098, 393392, 157196, 511490, 472124, 826418, 354026, 708320]
private theorem lift_1190 : treeOk (fun r _ => decide (r ∈ R_1190)) 6 2187 1458 s7 1190 (powTwoMod M 11 1190) = true := by unfold R_1190; decide +kernel
private theorem all_1190 : ∀ r ∈ R_1190, sub13 r := (mem_cons_ok t_394850 (mem_cons_ok t_749144 (mem_cons_ok t_276752 (mem_cons_ok t_631046 (mem_cons_ok t_79922 (mem_cons_ok t_434216 (mem_cons_ok t_316118 (mem_cons_ok t_1024706 (mem_cons_ok t_27434 (mem_cons_ok t_381728 (mem_cons_ok t_145532 (mem_cons_ok t_499826 (mem_cons_ok t_66800 (mem_cons_ok t_775388 (mem_cons_ok t_184898 (mem_cons_ok t_893486 (mem_cons_ok t_359858 (mem_cons_ok t_714152 (mem_cons_ok t_477956 (mem_cons_ok t_832250 (mem_cons_ok t_44930 (mem_cons_ok t_399224 (mem_cons_ok t_163028 (mem_cons_ok t_517322 (mem_cons_ok t_149906 (mem_cons_ok t_858494 (mem_cons_ok t_268004 (mem_cons_ok t_976592 (mem_cons_ok t_110540 (mem_cons_ok t_464834 (mem_cons_ok t_228638 (mem_cons_ok t_582932 (mem_cons_ok t_122204 (mem_cons_ok t_476498 (mem_cons_ok t_240302 (mem_cons_ok t_594596 (mem_cons_ok t_437132 (mem_cons_ok t_791426 (mem_cons_ok t_555230 (mem_cons_ok t_909524 (mem_cons_ok t_371522 (mem_cons_ok t_725816 (mem_cons_ok t_489620 (mem_cons_ok t_843914 (mem_cons_ok t_95960 (mem_cons_ok t_804548 (mem_cons_ok t_686450 (mem_cons_ok t_1040744 (mem_cons_ok t_12854 (mem_cons_ok t_721442 (mem_cons_ok t_603344 (mem_cons_ok t_957638 (mem_cons_ok t_406514 (mem_cons_ok t_760808 (mem_cons_ok t_288416 (mem_cons_ok t_642710 (mem_cons_ok t_39098 (mem_cons_ok t_393392 (mem_cons_ok t_157196 (mem_cons_ok t_511490 (mem_cons_ok t_472124 (mem_cons_ok t_826418 (mem_cons_ok t_354026 (mem_cons_ok t_708320 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_41372 : sub13 41372 := by unfold sub13; decide +kernel
private theorem t_395666 : sub13 395666 := by unfold sub13; decide +kernel
private theorem t_277568 : sub13 277568 := by unfold sub13; decide +kernel
private theorem t_986156 : sub13 986156 := by unfold sub13; decide +kernel
private theorem t_435032 : sub13 435032 := by unfold sub13; decide +kernel
private theorem t_789326 : sub13 789326 := by unfold sub13; decide +kernel
private theorem t_316934 : sub13 316934 := by unfold sub13; decide +kernel
private theorem t_671228 : sub13 671228 := by unfold sub13; decide +kernel
private theorem t_500642 : sub13 500642 := by unfold sub13; decide +kernel
private theorem t_854936 : sub13 854936 := by unfold sub13; decide +kernel
private theorem t_618740 : sub13 618740 := by unfold sub13; decide +kernel
private theorem t_973034 : sub13 973034 := by unfold sub13; decide +kernel
private theorem t_185714 : sub13 185714 := by unfold sub13; decide +kernel
private theorem t_894302 : sub13 894302 := by unfold sub13; decide +kernel
private theorem t_303812 : sub13 303812 := by unfold sub13; decide +kernel
private theorem t_1012400 : sub13 1012400 := by unfold sub13; decide +kernel
private theorem t_124478 : sub13 124478 := by unfold sub13; decide +kernel
private theorem t_833066 : sub13 833066 := by unfold sub13; decide +kernel
private theorem t_242576 : sub13 242576 := by unfold sub13; decide +kernel
private theorem t_951164 : sub13 951164 := by unfold sub13; decide +kernel
private theorem t_439406 : sub13 439406 := by unfold sub13; decide +kernel
private theorem t_793700 : sub13 793700 := by unfold sub13; decide +kernel
private theorem t_557504 : sub13 557504 := by unfold sub13; decide +kernel
private theorem t_911798 : sub13 911798 := by unfold sub13; decide +kernel
private theorem t_71990 : sub13 71990 := by unfold sub13; decide +kernel
private theorem t_426284 : sub13 426284 := by unfold sub13; decide +kernel
private theorem t_308186 : sub13 308186 := by unfold sub13; decide +kernel
private theorem t_1016774 : sub13 1016774 := by unfold sub13; decide +kernel
private theorem t_465650 : sub13 465650 := by unfold sub13; decide +kernel
private theorem t_819944 : sub13 819944 := by unfold sub13; decide +kernel
private theorem t_347552 : sub13 347552 := by unfold sub13; decide +kernel
private theorem t_701846 : sub13 701846 := by unfold sub13; decide +kernel
private theorem t_3464 : sub13 3464 := by unfold sub13; decide +kernel
private theorem t_712052 : sub13 712052 := by unfold sub13; decide +kernel
private theorem t_121562 : sub13 121562 := by unfold sub13; decide +kernel
private theorem t_830150 : sub13 830150 := by unfold sub13; decide +kernel
private theorem t_436490 : sub13 436490 := by unfold sub13; decide +kernel
private theorem t_790784 : sub13 790784 := by unfold sub13; decide +kernel
private theorem t_318392 : sub13 318392 := by unfold sub13; decide +kernel
private theorem t_672686 : sub13 672686 := by unfold sub13; decide +kernel
private theorem t_134684 : sub13 134684 := by unfold sub13; decide +kernel
private theorem t_488978 : sub13 488978 := by unfold sub13; decide +kernel
private theorem t_252782 : sub13 252782 := by unfold sub13; decide +kernel
private theorem t_607076 : sub13 607076 := by unfold sub13; decide +kernel
private theorem t_95318 : sub13 95318 := by unfold sub13; decide +kernel
private theorem t_803906 : sub13 803906 := by unfold sub13; decide +kernel
private theorem t_213416 : sub13 213416 := by unfold sub13; decide +kernel
private theorem t_922004 : sub13 922004 := by unfold sub13; decide +kernel
private theorem t_125936 : sub13 125936 := by unfold sub13; decide +kernel
private theorem t_834524 : sub13 834524 := by unfold sub13; decide +kernel
private theorem t_244034 : sub13 244034 := by unfold sub13; decide +kernel
private theorem t_952622 : sub13 952622 := by unfold sub13; decide +kernel
private theorem t_165302 : sub13 165302 := by unfold sub13; decide +kernel
private theorem t_519596 : sub13 519596 := by unfold sub13; decide +kernel
private theorem t_283400 : sub13 283400 := by unfold sub13; decide +kernel
private theorem t_637694 : sub13 637694 := by unfold sub13; decide +kernel
private theorem t_375254 : sub13 375254 := by unfold sub13; decide +kernel
private theorem t_729548 : sub13 729548 := by unfold sub13; decide +kernel
private theorem t_257156 : sub13 257156 := by unfold sub13; decide +kernel
private theorem t_611450 : sub13 611450 := by unfold sub13; decide +kernel
private theorem t_60326 : sub13 60326 := by unfold sub13; decide +kernel
private theorem t_768914 : sub13 768914 := by unfold sub13; decide +kernel
private theorem t_650816 : sub13 650816 := by unfold sub13; decide +kernel
private theorem t_1005110 : sub13 1005110 := by unfold sub13; decide +kernel
private def R_548 : List ℕ := [41372, 395666, 277568, 986156, 435032, 789326, 316934, 671228, 500642, 854936, 618740, 973034, 185714, 894302, 303812, 1012400, 124478, 833066, 242576, 951164, 439406, 793700, 557504, 911798, 71990, 426284, 308186, 1016774, 465650, 819944, 347552, 701846, 3464, 712052, 121562, 830150, 436490, 790784, 318392, 672686, 134684, 488978, 252782, 607076, 95318, 803906, 213416, 922004, 125936, 834524, 244034, 952622, 165302, 519596, 283400, 637694, 375254, 729548, 257156, 611450, 60326, 768914, 650816, 1005110]
private theorem lift_548 : treeOk (fun r _ => decide (r ∈ R_548)) 6 2187 1458 s7 548 (powTwoMod M 11 548) = true := by unfold R_548; decide +kernel
private theorem all_548 : ∀ r ∈ R_548, sub13 r := (mem_cons_ok t_41372 (mem_cons_ok t_395666 (mem_cons_ok t_277568 (mem_cons_ok t_986156 (mem_cons_ok t_435032 (mem_cons_ok t_789326 (mem_cons_ok t_316934 (mem_cons_ok t_671228 (mem_cons_ok t_500642 (mem_cons_ok t_854936 (mem_cons_ok t_618740 (mem_cons_ok t_973034 (mem_cons_ok t_185714 (mem_cons_ok t_894302 (mem_cons_ok t_303812 (mem_cons_ok t_1012400 (mem_cons_ok t_124478 (mem_cons_ok t_833066 (mem_cons_ok t_242576 (mem_cons_ok t_951164 (mem_cons_ok t_439406 (mem_cons_ok t_793700 (mem_cons_ok t_557504 (mem_cons_ok t_911798 (mem_cons_ok t_71990 (mem_cons_ok t_426284 (mem_cons_ok t_308186 (mem_cons_ok t_1016774 (mem_cons_ok t_465650 (mem_cons_ok t_819944 (mem_cons_ok t_347552 (mem_cons_ok t_701846 (mem_cons_ok t_3464 (mem_cons_ok t_712052 (mem_cons_ok t_121562 (mem_cons_ok t_830150 (mem_cons_ok t_436490 (mem_cons_ok t_790784 (mem_cons_ok t_318392 (mem_cons_ok t_672686 (mem_cons_ok t_134684 (mem_cons_ok t_488978 (mem_cons_ok t_252782 (mem_cons_ok t_607076 (mem_cons_ok t_95318 (mem_cons_ok t_803906 (mem_cons_ok t_213416 (mem_cons_ok t_922004 (mem_cons_ok t_125936 (mem_cons_ok t_834524 (mem_cons_ok t_244034 (mem_cons_ok t_952622 (mem_cons_ok t_165302 (mem_cons_ok t_519596 (mem_cons_ok t_283400 (mem_cons_ok t_637694 (mem_cons_ok t_375254 (mem_cons_ok t_729548 (mem_cons_ok t_257156 (mem_cons_ok t_611450 (mem_cons_ok t_60326 (mem_cons_ok t_768914 (mem_cons_ok t_650816 (mem_cons_ok t_1005110 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_124964 : sub13 124964 := by unfold sub13; decide +kernel
private theorem t_833552 : sub13 833552 := by unfold sub13; decide +kernel
private theorem t_243062 : sub13 243062 := by unfold sub13; decide +kernel
private theorem t_951650 : sub13 951650 := by unfold sub13; decide +kernel
private theorem t_439892 : sub13 439892 := by unfold sub13; decide +kernel
private theorem t_794186 : sub13 794186 := by unfold sub13; decide +kernel
private theorem t_557990 : sub13 557990 := by unfold sub13; decide +kernel
private theorem t_912284 : sub13 912284 := by unfold sub13; decide +kernel
private theorem t_374282 : sub13 374282 := by unfold sub13; decide +kernel
private theorem t_728576 : sub13 728576 := by unfold sub13; decide +kernel
private theorem t_256184 : sub13 256184 := by unfold sub13; decide +kernel
private theorem t_610478 : sub13 610478 := by unfold sub13; decide +kernel
private theorem t_216818 : sub13 216818 := by unfold sub13; decide +kernel
private theorem t_925406 : sub13 925406 := by unfold sub13; decide +kernel
private theorem t_334916 : sub13 334916 := by unfold sub13; decide +kernel
private theorem t_1043504 : sub13 1043504 := by unfold sub13; decide +kernel
private theorem t_11240 : sub13 11240 := by unfold sub13; decide +kernel
private theorem t_365534 : sub13 365534 := by unfold sub13; decide +kernel
private theorem t_247436 : sub13 247436 := by unfold sub13; decide +kernel
private theorem t_956024 : sub13 956024 := by unfold sub13; decide +kernel
private theorem t_404900 : sub13 404900 := by unfold sub13; decide +kernel
private theorem t_759194 : sub13 759194 := by unfold sub13; decide +kernel
private theorem t_286802 : sub13 286802 := by unfold sub13; decide +kernel
private theorem t_641096 : sub13 641096 := by unfold sub13; decide +kernel
private theorem t_378656 : sub13 378656 := by unfold sub13; decide +kernel
private theorem t_732950 : sub13 732950 := by unfold sub13; decide +kernel
private theorem t_496754 : sub13 496754 := by unfold sub13; decide +kernel
private theorem t_851048 : sub13 851048 := by unfold sub13; decide +kernel
private theorem t_63728 : sub13 63728 := by unfold sub13; decide +kernel
private theorem t_772316 : sub13 772316 := by unfold sub13; decide +kernel
private theorem t_181826 : sub13 181826 := by unfold sub13; decide +kernel
private theorem t_890414 : sub13 890414 := by unfold sub13; decide +kernel
private theorem t_375740 : sub13 375740 := by unfold sub13; decide +kernel
private theorem t_730034 : sub13 730034 := by unfold sub13; decide +kernel
private theorem t_257642 : sub13 257642 := by unfold sub13; decide +kernel
private theorem t_611936 : sub13 611936 := by unfold sub13; decide +kernel
private theorem t_60812 : sub13 60812 := by unfold sub13; decide +kernel
private theorem t_769400 : sub13 769400 := by unfold sub13; decide +kernel
private theorem t_651302 : sub13 651302 := by unfold sub13; decide +kernel
private theorem t_1005596 : sub13 1005596 := by unfold sub13; decide +kernel
private theorem t_34568 : sub13 34568 := by unfold sub13; decide +kernel
private theorem t_743156 : sub13 743156 := by unfold sub13; decide +kernel
private theorem t_152666 : sub13 152666 := by unfold sub13; decide +kernel
private theorem t_861254 : sub13 861254 := by unfold sub13; decide +kernel
private theorem t_73934 : sub13 73934 := by unfold sub13; decide +kernel
private theorem t_428228 : sub13 428228 := by unfold sub13; decide +kernel
private theorem t_192032 : sub13 192032 := by unfold sub13; decide +kernel
private theorem t_546326 : sub13 546326 := by unfold sub13; decide +kernel
private theorem t_65186 : sub13 65186 := by unfold sub13; decide +kernel
private theorem t_773774 : sub13 773774 := by unfold sub13; decide +kernel
private theorem t_183284 : sub13 183284 := by unfold sub13; decide +kernel
private theorem t_891872 : sub13 891872 := by unfold sub13; decide +kernel
private theorem t_104552 : sub13 104552 := by unfold sub13; decide +kernel
private theorem t_458846 : sub13 458846 := by unfold sub13; decide +kernel
private theorem t_222650 : sub13 222650 := by unfold sub13; decide +kernel
private theorem t_576944 : sub13 576944 := by unfold sub13; decide +kernel
private theorem t_196406 : sub13 196406 := by unfold sub13; decide +kernel
private theorem t_550700 : sub13 550700 := by unfold sub13; decide +kernel
private theorem t_314504 : sub13 314504 := by unfold sub13; decide +kernel
private theorem t_668798 : sub13 668798 := by unfold sub13; decide +kernel
private theorem t_590066 : sub13 590066 := by unfold sub13; decide +kernel
private theorem t_944360 : sub13 944360 := by unfold sub13; decide +kernel
private theorem t_708164 : sub13 708164 := by unfold sub13; decide +kernel
private theorem t_1062458 : sub13 1062458 := by unfold sub13; decide +kernel
private def R_1034 : List ℕ := [124964, 833552, 243062, 951650, 439892, 794186, 557990, 912284, 374282, 728576, 256184, 610478, 216818, 925406, 334916, 1043504, 11240, 365534, 247436, 956024, 404900, 759194, 286802, 641096, 378656, 732950, 496754, 851048, 63728, 772316, 181826, 890414, 375740, 730034, 257642, 611936, 60812, 769400, 651302, 1005596, 34568, 743156, 152666, 861254, 73934, 428228, 192032, 546326, 65186, 773774, 183284, 891872, 104552, 458846, 222650, 576944, 196406, 550700, 314504, 668798, 590066, 944360, 708164, 1062458]
private theorem lift_1034 : treeOk (fun r _ => decide (r ∈ R_1034)) 6 2187 1458 s7 1034 (powTwoMod M 11 1034) = true := by unfold R_1034; decide +kernel
private theorem all_1034 : ∀ r ∈ R_1034, sub13 r := (mem_cons_ok t_124964 (mem_cons_ok t_833552 (mem_cons_ok t_243062 (mem_cons_ok t_951650 (mem_cons_ok t_439892 (mem_cons_ok t_794186 (mem_cons_ok t_557990 (mem_cons_ok t_912284 (mem_cons_ok t_374282 (mem_cons_ok t_728576 (mem_cons_ok t_256184 (mem_cons_ok t_610478 (mem_cons_ok t_216818 (mem_cons_ok t_925406 (mem_cons_ok t_334916 (mem_cons_ok t_1043504 (mem_cons_ok t_11240 (mem_cons_ok t_365534 (mem_cons_ok t_247436 (mem_cons_ok t_956024 (mem_cons_ok t_404900 (mem_cons_ok t_759194 (mem_cons_ok t_286802 (mem_cons_ok t_641096 (mem_cons_ok t_378656 (mem_cons_ok t_732950 (mem_cons_ok t_496754 (mem_cons_ok t_851048 (mem_cons_ok t_63728 (mem_cons_ok t_772316 (mem_cons_ok t_181826 (mem_cons_ok t_890414 (mem_cons_ok t_375740 (mem_cons_ok t_730034 (mem_cons_ok t_257642 (mem_cons_ok t_611936 (mem_cons_ok t_60812 (mem_cons_ok t_769400 (mem_cons_ok t_651302 (mem_cons_ok t_1005596 (mem_cons_ok t_34568 (mem_cons_ok t_743156 (mem_cons_ok t_152666 (mem_cons_ok t_861254 (mem_cons_ok t_73934 (mem_cons_ok t_428228 (mem_cons_ok t_192032 (mem_cons_ok t_546326 (mem_cons_ok t_65186 (mem_cons_ok t_773774 (mem_cons_ok t_183284 (mem_cons_ok t_891872 (mem_cons_ok t_104552 (mem_cons_ok t_458846 (mem_cons_ok t_222650 (mem_cons_ok t_576944 (mem_cons_ok t_196406 (mem_cons_ok t_550700 (mem_cons_ok t_314504 (mem_cons_ok t_668798 (mem_cons_ok t_590066 (mem_cons_ok t_944360 (mem_cons_ok t_708164 (mem_cons_ok t_1062458 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_485900 : sub13 485900 := by unfold sub13; decide +kernel
private theorem t_840194 : sub13 840194 := by unfold sub13; decide +kernel
private theorem t_603998 : sub13 603998 := by unfold sub13; decide +kernel
private theorem t_958292 : sub13 958292 := by unfold sub13; decide +kernel
private theorem t_170972 : sub13 170972 := by unfold sub13; decide +kernel
private theorem t_879560 : sub13 879560 := by unfold sub13; decide +kernel
private theorem t_289070 : sub13 289070 := by unfold sub13; decide +kernel
private theorem t_997658 : sub13 997658 := by unfold sub13; decide +kernel
private theorem t_26630 : sub13 26630 := by unfold sub13; decide +kernel
private theorem t_380924 : sub13 380924 := by unfold sub13; decide +kernel
private theorem t_262826 : sub13 262826 := by unfold sub13; decide +kernel
private theorem t_971414 : sub13 971414 := by unfold sub13; decide +kernel
private theorem t_420290 : sub13 420290 := by unfold sub13; decide +kernel
private theorem t_774584 : sub13 774584 := by unfold sub13; decide +kernel
private theorem t_302192 : sub13 302192 := by unfold sub13; decide +kernel
private theorem t_656486 : sub13 656486 := by unfold sub13; decide +kernel
private theorem t_363428 : sub13 363428 := by unfold sub13; decide +kernel
private theorem t_717722 : sub13 717722 := by unfold sub13; decide +kernel
private theorem t_481526 : sub13 481526 := by unfold sub13; decide +kernel
private theorem t_835820 : sub13 835820 := by unfold sub13; decide +kernel
private theorem t_87866 : sub13 87866 := by unfold sub13; decide +kernel
private theorem t_442160 : sub13 442160 := by unfold sub13; decide +kernel
private theorem t_324062 : sub13 324062 := by unfold sub13; decide +kernel
private theorem t_1032650 : sub13 1032650 := by unfold sub13; decide +kernel
private theorem t_140354 : sub13 140354 := by unfold sub13; decide +kernel
private theorem t_848942 : sub13 848942 := by unfold sub13; decide +kernel
private theorem t_258452 : sub13 258452 := by unfold sub13; decide +kernel
private theorem t_967040 : sub13 967040 := by unfold sub13; decide +kernel
private theorem t_455282 : sub13 455282 := by unfold sub13; decide +kernel
private theorem t_809576 : sub13 809576 := by unfold sub13; decide +kernel
private theorem t_573380 : sub13 573380 := by unfold sub13; decide +kernel
private theorem t_927674 : sub13 927674 := by unfold sub13; decide +kernel
private theorem t_474236 : sub13 474236 := by unfold sub13; decide +kernel
private theorem t_828530 : sub13 828530 := by unfold sub13; decide +kernel
private theorem t_592334 : sub13 592334 := by unfold sub13; decide +kernel
private theorem t_946628 : sub13 946628 := by unfold sub13; decide +kernel
private theorem t_80576 : sub13 80576 := by unfold sub13; decide +kernel
private theorem t_434870 : sub13 434870 := by unfold sub13; decide +kernel
private theorem t_198674 : sub13 198674 := by unfold sub13; decide +kernel
private theorem t_552968 : sub13 552968 := by unfold sub13; decide +kernel
private theorem t_67454 : sub13 67454 := by unfold sub13; decide +kernel
private theorem t_776042 : sub13 776042 := by unfold sub13; decide +kernel
private theorem t_657944 : sub13 657944 := by unfold sub13; decide +kernel
private theorem t_1012238 : sub13 1012238 := by unfold sub13; decide +kernel
private theorem t_106820 : sub13 106820 := by unfold sub13; decide +kernel
private theorem t_461114 : sub13 461114 := by unfold sub13; decide +kernel
private theorem t_343016 : sub13 343016 := by unfold sub13; decide +kernel
private theorem t_1051604 : sub13 1051604 := by unfold sub13; decide +kernel
private theorem t_141812 : sub13 141812 := by unfold sub13; decide +kernel
private theorem t_496106 : sub13 496106 := by unfold sub13; decide +kernel
private theorem t_259910 : sub13 259910 := by unfold sub13; decide +kernel
private theorem t_614204 : sub13 614204 := by unfold sub13; decide +kernel
private theorem t_535472 : sub13 535472 := by unfold sub13; decide +kernel
private theorem t_889766 : sub13 889766 := by unfold sub13; decide +kernel
private theorem t_653570 : sub13 653570 := by unfold sub13; decide +kernel
private theorem t_1007864 : sub13 1007864 := by unfold sub13; decide +kernel
private theorem t_36836 : sub13 36836 := by unfold sub13; decide +kernel
private theorem t_745424 : sub13 745424 := by unfold sub13; decide +kernel
private theorem t_627326 : sub13 627326 := by unfold sub13; decide +kernel
private theorem t_981620 : sub13 981620 := by unfold sub13; decide +kernel
private theorem t_76202 : sub13 76202 := by unfold sub13; decide +kernel
private theorem t_430496 : sub13 430496 := by unfold sub13; decide +kernel
private theorem t_312398 : sub13 312398 := by unfold sub13; decide +kernel
private theorem t_1020986 : sub13 1020986 := by unfold sub13; decide +kernel
private def R_386 : List ℕ := [485900, 840194, 603998, 958292, 170972, 879560, 289070, 997658, 26630, 380924, 262826, 971414, 420290, 774584, 302192, 656486, 363428, 717722, 481526, 835820, 87866, 442160, 324062, 1032650, 140354, 848942, 258452, 967040, 455282, 809576, 573380, 927674, 474236, 828530, 592334, 946628, 80576, 434870, 198674, 552968, 67454, 776042, 657944, 1012238, 106820, 461114, 343016, 1051604, 141812, 496106, 259910, 614204, 535472, 889766, 653570, 1007864, 36836, 745424, 627326, 981620, 76202, 430496, 312398, 1020986]
private theorem lift_386 : treeOk (fun r _ => decide (r ∈ R_386)) 6 2187 1458 s7 386 (powTwoMod M 11 386) = true := by unfold R_386; decide +kernel
private theorem all_386 : ∀ r ∈ R_386, sub13 r := (mem_cons_ok t_485900 (mem_cons_ok t_840194 (mem_cons_ok t_603998 (mem_cons_ok t_958292 (mem_cons_ok t_170972 (mem_cons_ok t_879560 (mem_cons_ok t_289070 (mem_cons_ok t_997658 (mem_cons_ok t_26630 (mem_cons_ok t_380924 (mem_cons_ok t_262826 (mem_cons_ok t_971414 (mem_cons_ok t_420290 (mem_cons_ok t_774584 (mem_cons_ok t_302192 (mem_cons_ok t_656486 (mem_cons_ok t_363428 (mem_cons_ok t_717722 (mem_cons_ok t_481526 (mem_cons_ok t_835820 (mem_cons_ok t_87866 (mem_cons_ok t_442160 (mem_cons_ok t_324062 (mem_cons_ok t_1032650 (mem_cons_ok t_140354 (mem_cons_ok t_848942 (mem_cons_ok t_258452 (mem_cons_ok t_967040 (mem_cons_ok t_455282 (mem_cons_ok t_809576 (mem_cons_ok t_573380 (mem_cons_ok t_927674 (mem_cons_ok t_474236 (mem_cons_ok t_828530 (mem_cons_ok t_592334 (mem_cons_ok t_946628 (mem_cons_ok t_80576 (mem_cons_ok t_434870 (mem_cons_ok t_198674 (mem_cons_ok t_552968 (mem_cons_ok t_67454 (mem_cons_ok t_776042 (mem_cons_ok t_657944 (mem_cons_ok t_1012238 (mem_cons_ok t_106820 (mem_cons_ok t_461114 (mem_cons_ok t_343016 (mem_cons_ok t_1051604 (mem_cons_ok t_141812 (mem_cons_ok t_496106 (mem_cons_ok t_259910 (mem_cons_ok t_614204 (mem_cons_ok t_535472 (mem_cons_ok t_889766 (mem_cons_ok t_653570 (mem_cons_ok t_1007864 (mem_cons_ok t_36836 (mem_cons_ok t_745424 (mem_cons_ok t_627326 (mem_cons_ok t_981620 (mem_cons_ok t_76202 (mem_cons_ok t_430496 (mem_cons_ok t_312398 (mem_cons_ok t_1020986 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_158336 : sub13 158336 := by unfold sub13; decide +kernel
private theorem t_512630 : sub13 512630 := by unfold sub13; decide +kernel
private theorem t_276434 : sub13 276434 := by unfold sub13; decide +kernel
private theorem t_630728 : sub13 630728 := by unfold sub13; decide +kernel
private theorem t_551996 : sub13 551996 := by unfold sub13; decide +kernel
private theorem t_906290 : sub13 906290 := by unfold sub13; decide +kernel
private theorem t_670094 : sub13 670094 := by unfold sub13; decide +kernel
private theorem t_1024388 : sub13 1024388 := by unfold sub13; decide +kernel
private theorem t_27116 : sub13 27116 := by unfold sub13; decide +kernel
private theorem t_735704 : sub13 735704 := by unfold sub13; decide +kernel
private theorem t_145214 : sub13 145214 := by unfold sub13; decide +kernel
private theorem t_853802 : sub13 853802 := by unfold sub13; decide +kernel
private theorem t_66482 : sub13 66482 := by unfold sub13; decide +kernel
private theorem t_420776 : sub13 420776 := by unfold sub13; decide +kernel
private theorem t_184580 : sub13 184580 := by unfold sub13; decide +kernel
private theorem t_538874 : sub13 538874 := by unfold sub13; decide +kernel
private theorem t_5246 : sub13 5246 := by unfold sub13; decide +kernel
private theorem t_359540 : sub13 359540 := by unfold sub13; decide +kernel
private theorem t_123344 : sub13 123344 := by unfold sub13; decide +kernel
private theorem t_477638 : sub13 477638 := by unfold sub13; decide +kernel
private theorem t_83978 : sub13 83978 := by unfold sub13; decide +kernel
private theorem t_792566 : sub13 792566 := by unfold sub13; decide +kernel
private theorem t_674468 : sub13 674468 := by unfold sub13; decide +kernel
private theorem t_1028762 : sub13 1028762 := by unfold sub13; decide +kernel
private theorem t_188954 : sub13 188954 := by unfold sub13; decide +kernel
private theorem t_543248 : sub13 543248 := by unfold sub13; decide +kernel
private theorem t_307052 : sub13 307052 := by unfold sub13; decide +kernel
private theorem t_661346 : sub13 661346 := by unfold sub13; decide +kernel
private theorem t_582614 : sub13 582614 := by unfold sub13; decide +kernel
private theorem t_936908 : sub13 936908 := by unfold sub13; decide +kernel
private theorem t_700712 : sub13 700712 := by unfold sub13; decide +kernel
private theorem t_1055006 : sub13 1055006 := by unfold sub13; decide +kernel
private theorem t_356624 : sub13 356624 := by unfold sub13; decide +kernel
private theorem t_710918 : sub13 710918 := by unfold sub13; decide +kernel
private theorem t_238526 : sub13 238526 := by unfold sub13; decide +kernel
private theorem t_592820 : sub13 592820 := by unfold sub13; decide +kernel
private theorem t_199160 : sub13 199160 := by unfold sub13; decide +kernel
private theorem t_907748 : sub13 907748 := by unfold sub13; decide +kernel
private theorem t_317258 : sub13 317258 := by unfold sub13; decide +kernel
private theorem t_1025846 : sub13 1025846 := by unfold sub13; decide +kernel
private theorem t_15452 : sub13 15452 := by unfold sub13; decide +kernel
private theorem t_724040 : sub13 724040 := by unfold sub13; decide +kernel
private theorem t_133550 : sub13 133550 := by unfold sub13; decide +kernel
private theorem t_842138 : sub13 842138 := by unfold sub13; decide +kernel
private theorem t_448478 : sub13 448478 := by unfold sub13; decide +kernel
private theorem t_802772 : sub13 802772 := by unfold sub13; decide +kernel
private theorem t_330380 : sub13 330380 := by unfold sub13; decide +kernel
private theorem t_684674 : sub13 684674 := by unfold sub13; decide +kernel
private theorem t_360998 : sub13 360998 := by unfold sub13; decide +kernel
private theorem t_715292 : sub13 715292 := by unfold sub13; decide +kernel
private theorem t_479096 : sub13 479096 := by unfold sub13; decide +kernel
private theorem t_833390 : sub13 833390 := by unfold sub13; decide +kernel
private theorem t_46070 : sub13 46070 := by unfold sub13; decide +kernel
private theorem t_754658 : sub13 754658 := by unfold sub13; decide +kernel
private theorem t_164168 : sub13 164168 := by unfold sub13; decide +kernel
private theorem t_872756 : sub13 872756 := by unfold sub13; decide +kernel
private theorem t_137924 : sub13 137924 := by unfold sub13; decide +kernel
private theorem t_846512 : sub13 846512 := by unfold sub13; decide +kernel
private theorem t_256022 : sub13 256022 := by unfold sub13; decide +kernel
private theorem t_964610 : sub13 964610 := by unfold sub13; decide +kernel
private theorem t_177290 : sub13 177290 := by unfold sub13; decide +kernel
private theorem t_531584 : sub13 531584 := by unfold sub13; decide +kernel
private theorem t_295388 : sub13 295388 := by unfold sub13; decide +kernel
private theorem t_649682 : sub13 649682 := by unfold sub13; decide +kernel
private def R_872 : List ℕ := [158336, 512630, 276434, 630728, 551996, 906290, 670094, 1024388, 27116, 735704, 145214, 853802, 66482, 420776, 184580, 538874, 5246, 359540, 123344, 477638, 83978, 792566, 674468, 1028762, 188954, 543248, 307052, 661346, 582614, 936908, 700712, 1055006, 356624, 710918, 238526, 592820, 199160, 907748, 317258, 1025846, 15452, 724040, 133550, 842138, 448478, 802772, 330380, 684674, 360998, 715292, 479096, 833390, 46070, 754658, 164168, 872756, 137924, 846512, 256022, 964610, 177290, 531584, 295388, 649682]
private theorem lift_872 : treeOk (fun r _ => decide (r ∈ R_872)) 6 2187 1458 s7 872 (powTwoMod M 11 872) = true := by unfold R_872; decide +kernel
private theorem all_872 : ∀ r ∈ R_872, sub13 r := (mem_cons_ok t_158336 (mem_cons_ok t_512630 (mem_cons_ok t_276434 (mem_cons_ok t_630728 (mem_cons_ok t_551996 (mem_cons_ok t_906290 (mem_cons_ok t_670094 (mem_cons_ok t_1024388 (mem_cons_ok t_27116 (mem_cons_ok t_735704 (mem_cons_ok t_145214 (mem_cons_ok t_853802 (mem_cons_ok t_66482 (mem_cons_ok t_420776 (mem_cons_ok t_184580 (mem_cons_ok t_538874 (mem_cons_ok t_5246 (mem_cons_ok t_359540 (mem_cons_ok t_123344 (mem_cons_ok t_477638 (mem_cons_ok t_83978 (mem_cons_ok t_792566 (mem_cons_ok t_674468 (mem_cons_ok t_1028762 (mem_cons_ok t_188954 (mem_cons_ok t_543248 (mem_cons_ok t_307052 (mem_cons_ok t_661346 (mem_cons_ok t_582614 (mem_cons_ok t_936908 (mem_cons_ok t_700712 (mem_cons_ok t_1055006 (mem_cons_ok t_356624 (mem_cons_ok t_710918 (mem_cons_ok t_238526 (mem_cons_ok t_592820 (mem_cons_ok t_199160 (mem_cons_ok t_907748 (mem_cons_ok t_317258 (mem_cons_ok t_1025846 (mem_cons_ok t_15452 (mem_cons_ok t_724040 (mem_cons_ok t_133550 (mem_cons_ok t_842138 (mem_cons_ok t_448478 (mem_cons_ok t_802772 (mem_cons_ok t_330380 (mem_cons_ok t_684674 (mem_cons_ok t_360998 (mem_cons_ok t_715292 (mem_cons_ok t_479096 (mem_cons_ok t_833390 (mem_cons_ok t_46070 (mem_cons_ok t_754658 (mem_cons_ok t_164168 (mem_cons_ok t_872756 (mem_cons_ok t_137924 (mem_cons_ok t_846512 (mem_cons_ok t_256022 (mem_cons_ok t_964610 (mem_cons_ok t_177290 (mem_cons_ok t_531584 (mem_cons_ok t_295388 (mem_cons_ok t_649682 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_472464 : sub13 472464 := by unfold sub13; decide +kernel
private theorem t_826758 : sub13 826758 := by unfold sub13; decide +kernel
private theorem t_236268 : sub13 236268 := by unfold sub13; decide +kernel
private theorem t_944856 : sub13 944856 := by unfold sub13; decide +kernel
private theorem t_78804 : sub13 78804 := by unfold sub13; decide +kernel
private theorem t_433098 : sub13 433098 := by unfold sub13; decide +kernel
private theorem t_669294 : sub13 669294 := by unfold sub13; decide +kernel
private theorem t_1023588 : sub13 1023588 := by unfold sub13; decide +kernel
private theorem t_13194 : sub13 13194 := by unfold sub13; decide +kernel
private theorem t_721782 : sub13 721782 := by unfold sub13; decide +kernel
private theorem t_249390 : sub13 249390 := by unfold sub13; decide +kernel
private theorem t_603684 : sub13 603684 := by unfold sub13; decide +kernel
private theorem t_52560 : sub13 52560 := by unfold sub13; decide +kernel
private theorem t_406854 : sub13 406854 := by unfold sub13; decide +kernel
private theorem t_524952 : sub13 524952 := by unfold sub13; decide +kernel
private theorem t_879246 : sub13 879246 := by unfold sub13; decide +kernel
private theorem t_175032 : sub13 175032 := by unfold sub13; decide +kernel
private theorem t_883620 : sub13 883620 := by unfold sub13; decide +kernel
private theorem t_293130 : sub13 293130 := by unfold sub13; decide +kernel
private theorem t_647424 : sub13 647424 := by unfold sub13; decide +kernel
private theorem t_96300 : sub13 96300 := by unfold sub13; decide +kernel
private theorem t_450594 : sub13 450594 := by unfold sub13; decide +kernel
private theorem t_686790 : sub13 686790 := by unfold sub13; decide +kernel
private theorem t_1041084 : sub13 1041084 := by unfold sub13; decide +kernel
private theorem t_30690 : sub13 30690 := by unfold sub13; decide +kernel
private theorem t_739278 : sub13 739278 := by unfold sub13; decide +kernel
private theorem t_266886 : sub13 266886 := by unfold sub13; decide +kernel
private theorem t_621180 : sub13 621180 := by unfold sub13; decide +kernel
private theorem t_463716 : sub13 463716 := by unfold sub13; decide +kernel
private theorem t_818010 : sub13 818010 := by unfold sub13; decide +kernel
private theorem t_227520 : sub13 227520 := by unfold sub13; decide +kernel
private theorem t_936108 : sub13 936108 := by unfold sub13; decide +kernel
private theorem t_7362 : sub13 7362 := by unfold sub13; decide +kernel
private theorem t_361656 : sub13 361656 := by unfold sub13; decide +kernel
private theorem t_597852 : sub13 597852 := by unfold sub13; decide +kernel
private theorem t_952146 : sub13 952146 := by unfold sub13; decide +kernel
private theorem t_401022 : sub13 401022 := by unfold sub13; decide +kernel
private theorem t_755316 : sub13 755316 := by unfold sub13; decide +kernel
private theorem t_164826 : sub13 164826 := by unfold sub13; decide +kernel
private theorem t_873414 : sub13 873414 := by unfold sub13; decide +kernel
private theorem t_177948 : sub13 177948 := by unfold sub13; decide +kernel
private theorem t_532242 : sub13 532242 := by unfold sub13; decide +kernel
private theorem t_650340 : sub13 650340 := by unfold sub13; decide +kernel
private theorem t_1004634 : sub13 1004634 := by unfold sub13; decide +kernel
private theorem t_453510 : sub13 453510 := by unfold sub13; decide +kernel
private theorem t_807804 : sub13 807804 := by unfold sub13; decide +kernel
private theorem t_335412 : sub13 335412 := by unfold sub13; decide +kernel
private theorem t_1044000 : sub13 1044000 := by unfold sub13; decide +kernel
private theorem t_24858 : sub13 24858 := by unfold sub13; decide +kernel
private theorem t_379152 : sub13 379152 := by unfold sub13; decide +kernel
private theorem t_615348 : sub13 615348 := by unfold sub13; decide +kernel
private theorem t_969642 : sub13 969642 := by unfold sub13; decide +kernel
private theorem t_103590 : sub13 103590 := by unfold sub13; decide +kernel
private theorem t_812178 : sub13 812178 := by unfold sub13; decide +kernel
private theorem t_221688 : sub13 221688 := by unfold sub13; decide +kernel
private theorem t_575982 : sub13 575982 := by unfold sub13; decide +kernel
private theorem t_392274 : sub13 392274 := by unfold sub13; decide +kernel
private theorem t_746568 : sub13 746568 := by unfold sub13; decide +kernel
private theorem t_156078 : sub13 156078 := by unfold sub13; decide +kernel
private theorem t_864666 : sub13 864666 := by unfold sub13; decide +kernel
private theorem t_195444 : sub13 195444 := by unfold sub13; decide +kernel
private theorem t_549738 : sub13 549738 := by unfold sub13; decide +kernel
private theorem t_667836 : sub13 667836 := by unfold sub13; decide +kernel
private theorem t_1022130 : sub13 1022130 := by unfold sub13; decide +kernel
private def R_72 : List ℕ := [472464, 826758, 236268, 944856, 78804, 433098, 669294, 1023588, 13194, 721782, 249390, 603684, 52560, 406854, 524952, 879246, 175032, 883620, 293130, 647424, 96300, 450594, 686790, 1041084, 30690, 739278, 266886, 621180, 463716, 818010, 227520, 936108, 7362, 361656, 597852, 952146, 401022, 755316, 164826, 873414, 177948, 532242, 650340, 1004634, 453510, 807804, 335412, 1044000, 24858, 379152, 615348, 969642, 103590, 812178, 221688, 575982, 392274, 746568, 156078, 864666, 195444, 549738, 667836, 1022130]
private theorem lift_72 : treeOk (fun r _ => decide (r ∈ R_72)) 6 2187 1458 s7 72 (powTwoMod M 11 72) = true := by unfold R_72; decide +kernel
private theorem all_72 : ∀ r ∈ R_72, sub13 r := (mem_cons_ok t_472464 (mem_cons_ok t_826758 (mem_cons_ok t_236268 (mem_cons_ok t_944856 (mem_cons_ok t_78804 (mem_cons_ok t_433098 (mem_cons_ok t_669294 (mem_cons_ok t_1023588 (mem_cons_ok t_13194 (mem_cons_ok t_721782 (mem_cons_ok t_249390 (mem_cons_ok t_603684 (mem_cons_ok t_52560 (mem_cons_ok t_406854 (mem_cons_ok t_524952 (mem_cons_ok t_879246 (mem_cons_ok t_175032 (mem_cons_ok t_883620 (mem_cons_ok t_293130 (mem_cons_ok t_647424 (mem_cons_ok t_96300 (mem_cons_ok t_450594 (mem_cons_ok t_686790 (mem_cons_ok t_1041084 (mem_cons_ok t_30690 (mem_cons_ok t_739278 (mem_cons_ok t_266886 (mem_cons_ok t_621180 (mem_cons_ok t_463716 (mem_cons_ok t_818010 (mem_cons_ok t_227520 (mem_cons_ok t_936108 (mem_cons_ok t_7362 (mem_cons_ok t_361656 (mem_cons_ok t_597852 (mem_cons_ok t_952146 (mem_cons_ok t_401022 (mem_cons_ok t_755316 (mem_cons_ok t_164826 (mem_cons_ok t_873414 (mem_cons_ok t_177948 (mem_cons_ok t_532242 (mem_cons_ok t_650340 (mem_cons_ok t_1004634 (mem_cons_ok t_453510 (mem_cons_ok t_807804 (mem_cons_ok t_335412 (mem_cons_ok t_1044000 (mem_cons_ok t_24858 (mem_cons_ok t_379152 (mem_cons_ok t_615348 (mem_cons_ok t_969642 (mem_cons_ok t_103590 (mem_cons_ok t_812178 (mem_cons_ok t_221688 (mem_cons_ok t_575982 (mem_cons_ok t_392274 (mem_cons_ok t_746568 (mem_cons_ok t_156078 (mem_cons_ok t_864666 (mem_cons_ok t_195444 (mem_cons_ok t_549738 (mem_cons_ok t_667836 (mem_cons_ok t_1022130 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_355338 : sub13 355338 := by unfold sub13; decide +kernel
private theorem t_709632 : sub13 709632 := by unfold sub13; decide +kernel
private theorem t_237240 : sub13 237240 := by unfold sub13; decide +kernel
private theorem t_945828 : sub13 945828 := by unfold sub13; decide +kernel
private theorem t_79776 : sub13 79776 := by unfold sub13; decide +kernel
private theorem t_434070 : sub13 434070 := by unfold sub13; decide +kernel
private theorem t_552168 : sub13 552168 := by unfold sub13; decide +kernel
private theorem t_906462 : sub13 906462 := by unfold sub13; decide +kernel
private theorem t_14166 : sub13 14166 := by unfold sub13; decide +kernel
private theorem t_722754 : sub13 722754 := by unfold sub13; decide +kernel
private theorem t_132264 : sub13 132264 := by unfold sub13; decide +kernel
private theorem t_486558 : sub13 486558 := by unfold sub13; decide +kernel
private theorem t_525924 : sub13 525924 := by unfold sub13; decide +kernel
private theorem t_880218 : sub13 880218 := by unfold sub13; decide +kernel
private theorem t_289728 : sub13 289728 := by unfold sub13; decide +kernel
private theorem t_998316 : sub13 998316 := by unfold sub13; decide +kernel
private theorem t_22914 : sub13 22914 := by unfold sub13; decide +kernel
private theorem t_731502 : sub13 731502 := by unfold sub13; decide +kernel
private theorem t_141012 : sub13 141012 := by unfold sub13; decide +kernel
private theorem t_495306 : sub13 495306 := by unfold sub13; decide +kernel
private theorem t_219744 : sub13 219744 := by unfold sub13; decide +kernel
private theorem t_928332 : sub13 928332 := by unfold sub13; decide +kernel
private theorem t_337842 : sub13 337842 := by unfold sub13; decide +kernel
private theorem t_692136 : sub13 692136 := by unfold sub13; decide +kernel
private theorem t_508428 : sub13 508428 := by unfold sub13; decide +kernel
private theorem t_862722 : sub13 862722 := by unfold sub13; decide +kernel
private theorem t_272232 : sub13 272232 := by unfold sub13; decide +kernel
private theorem t_980820 : sub13 980820 := by unfold sub13; decide +kernel
private theorem t_75402 : sub13 75402 := by unfold sub13; decide +kernel
private theorem t_783990 : sub13 783990 := by unfold sub13; decide +kernel
private theorem t_311598 : sub13 311598 := by unfold sub13; decide +kernel
private theorem t_665892 : sub13 665892 := by unfold sub13; decide +kernel
private theorem t_409284 : sub13 409284 := by unfold sub13; decide +kernel
private theorem t_763578 : sub13 763578 := by unfold sub13; decide +kernel
private theorem t_291186 : sub13 291186 := by unfold sub13; decide +kernel
private theorem t_999774 : sub13 999774 := by unfold sub13; decide +kernel
private theorem t_94356 : sub13 94356 := by unfold sub13; decide +kernel
private theorem t_802944 : sub13 802944 := by unfold sub13; decide +kernel
private theorem t_212454 : sub13 212454 := by unfold sub13; decide +kernel
private theorem t_566748 : sub13 566748 := by unfold sub13; decide +kernel
private theorem t_383040 : sub13 383040 := by unfold sub13; decide +kernel
private theorem t_737334 : sub13 737334 := by unfold sub13; decide +kernel
private theorem t_146844 : sub13 146844 := by unfold sub13; decide +kernel
private theorem t_855432 : sub13 855432 := by unfold sub13; decide +kernel
private theorem t_579870 : sub13 579870 := by unfold sub13; decide +kernel
private theorem t_934164 : sub13 934164 := by unfold sub13; decide +kernel
private theorem t_343674 : sub13 343674 := by unfold sub13; decide +kernel
private theorem t_1052262 : sub13 1052262 := by unfold sub13; decide +kernel
private theorem t_6876 : sub13 6876 := by unfold sub13; decide +kernel
private theorem t_361170 : sub13 361170 := by unfold sub13; decide +kernel
private theorem t_597366 : sub13 597366 := by unfold sub13; decide +kernel
private theorem t_951660 : sub13 951660 := by unfold sub13; decide +kernel
private theorem t_85608 : sub13 85608 := by unfold sub13; decide +kernel
private theorem t_794196 : sub13 794196 := by unfold sub13; decide +kernel
private theorem t_203706 : sub13 203706 := by unfold sub13; decide +kernel
private theorem t_558000 : sub13 558000 := by unfold sub13; decide +kernel
private theorem t_151218 : sub13 151218 := by unfold sub13; decide +kernel
private theorem t_505512 : sub13 505512 := by unfold sub13; decide +kernel
private theorem t_623610 : sub13 623610 := by unfold sub13; decide +kernel
private theorem t_977904 : sub13 977904 := by unfold sub13; decide +kernel
private theorem t_426780 : sub13 426780 := by unfold sub13; decide +kernel
private theorem t_781074 : sub13 781074 := by unfold sub13; decide +kernel
private theorem t_308682 : sub13 308682 := by unfold sub13; decide +kernel
private theorem t_1017270 : sub13 1017270 := by unfold sub13; decide +kernel
private def R_1044 : List ℕ := [355338, 709632, 237240, 945828, 79776, 434070, 552168, 906462, 14166, 722754, 132264, 486558, 525924, 880218, 289728, 998316, 22914, 731502, 141012, 495306, 219744, 928332, 337842, 692136, 508428, 862722, 272232, 980820, 75402, 783990, 311598, 665892, 409284, 763578, 291186, 999774, 94356, 802944, 212454, 566748, 383040, 737334, 146844, 855432, 579870, 934164, 343674, 1052262, 6876, 361170, 597366, 951660, 85608, 794196, 203706, 558000, 151218, 505512, 623610, 977904, 426780, 781074, 308682, 1017270]
private theorem lift_1044 : treeOk (fun r _ => decide (r ∈ R_1044)) 6 2187 1458 s7 1044 (powTwoMod M 11 1044) = true := by unfold R_1044; decide +kernel
private theorem all_1044 : ∀ r ∈ R_1044, sub13 r := (mem_cons_ok t_355338 (mem_cons_ok t_709632 (mem_cons_ok t_237240 (mem_cons_ok t_945828 (mem_cons_ok t_79776 (mem_cons_ok t_434070 (mem_cons_ok t_552168 (mem_cons_ok t_906462 (mem_cons_ok t_14166 (mem_cons_ok t_722754 (mem_cons_ok t_132264 (mem_cons_ok t_486558 (mem_cons_ok t_525924 (mem_cons_ok t_880218 (mem_cons_ok t_289728 (mem_cons_ok t_998316 (mem_cons_ok t_22914 (mem_cons_ok t_731502 (mem_cons_ok t_141012 (mem_cons_ok t_495306 (mem_cons_ok t_219744 (mem_cons_ok t_928332 (mem_cons_ok t_337842 (mem_cons_ok t_692136 (mem_cons_ok t_508428 (mem_cons_ok t_862722 (mem_cons_ok t_272232 (mem_cons_ok t_980820 (mem_cons_ok t_75402 (mem_cons_ok t_783990 (mem_cons_ok t_311598 (mem_cons_ok t_665892 (mem_cons_ok t_409284 (mem_cons_ok t_763578 (mem_cons_ok t_291186 (mem_cons_ok t_999774 (mem_cons_ok t_94356 (mem_cons_ok t_802944 (mem_cons_ok t_212454 (mem_cons_ok t_566748 (mem_cons_ok t_383040 (mem_cons_ok t_737334 (mem_cons_ok t_146844 (mem_cons_ok t_855432 (mem_cons_ok t_579870 (mem_cons_ok t_934164 (mem_cons_ok t_343674 (mem_cons_ok t_1052262 (mem_cons_ok t_6876 (mem_cons_ok t_361170 (mem_cons_ok t_597366 (mem_cons_ok t_951660 (mem_cons_ok t_85608 (mem_cons_ok t_794196 (mem_cons_ok t_203706 (mem_cons_ok t_558000 (mem_cons_ok t_151218 (mem_cons_ok t_505512 (mem_cons_ok t_623610 (mem_cons_ok t_977904 (mem_cons_ok t_426780 (mem_cons_ok t_781074 (mem_cons_ok t_308682 (mem_cons_ok t_1017270 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_369270 : sub13 369270 := by unfold sub13; decide +kernel
private theorem t_723564 : sub13 723564 := by unfold sub13; decide +kernel
private theorem t_133074 : sub13 133074 := by unfold sub13; decide +kernel
private theorem t_841662 : sub13 841662 := by unfold sub13; decide +kernel
private theorem t_172440 : sub13 172440 := by unfold sub13; decide +kernel
private theorem t_526734 : sub13 526734 := by unfold sub13; decide +kernel
private theorem t_644832 : sub13 644832 := by unfold sub13; decide +kernel
private theorem t_999126 : sub13 999126 := by unfold sub13; decide +kernel
private theorem t_421758 : sub13 421758 := by unfold sub13; decide +kernel
private theorem t_776052 : sub13 776052 := by unfold sub13; decide +kernel
private theorem t_303660 : sub13 303660 := by unfold sub13; decide +kernel
private theorem t_1012248 : sub13 1012248 := by unfold sub13; decide +kernel
private theorem t_106830 : sub13 106830 := by unfold sub13; decide +kernel
private theorem t_815418 : sub13 815418 := by unfold sub13; decide +kernel
private theorem t_224928 : sub13 224928 := by unfold sub13; decide +kernel
private theorem t_579222 : sub13 579222 := by unfold sub13; decide +kernel
private theorem t_163692 : sub13 163692 := by unfold sub13; decide +kernel
private theorem t_517986 : sub13 517986 := by unfold sub13; decide +kernel
private theorem t_636084 : sub13 636084 := by unfold sub13; decide +kernel
private theorem t_990378 : sub13 990378 := by unfold sub13; decide +kernel
private theorem t_439254 : sub13 439254 := by unfold sub13; decide +kernel
private theorem t_793548 : sub13 793548 := by unfold sub13; decide +kernel
private theorem t_321156 : sub13 321156 := by unfold sub13; decide +kernel
private theorem t_1029744 : sub13 1029744 := by unfold sub13; decide +kernel
private theorem t_386766 : sub13 386766 := by unfold sub13; decide +kernel
private theorem t_741060 : sub13 741060 := by unfold sub13; decide +kernel
private theorem t_150570 : sub13 150570 := by unfold sub13; decide +kernel
private theorem t_859158 : sub13 859158 := by unfold sub13; decide +kernel
private theorem t_583596 : sub13 583596 := by unfold sub13; decide +kernel
private theorem t_937890 : sub13 937890 := by unfold sub13; decide +kernel
private theorem t_347400 : sub13 347400 := by unfold sub13; decide +kernel
private theorem t_1055988 : sub13 1055988 := by unfold sub13; decide +kernel
private theorem t_7686 : sub13 7686 := by unfold sub13; decide +kernel
private theorem t_361980 : sub13 361980 := by unfold sub13; decide +kernel
private theorem t_598176 : sub13 598176 := by unfold sub13; decide +kernel
private theorem t_952470 : sub13 952470 := by unfold sub13; decide +kernel
private theorem t_86418 : sub13 86418 := by unfold sub13; decide +kernel
private theorem t_795006 : sub13 795006 := by unfold sub13; decide +kernel
private theorem t_204516 : sub13 204516 := by unfold sub13; decide +kernel
private theorem t_558810 : sub13 558810 := by unfold sub13; decide +kernel
private theorem t_375102 : sub13 375102 := by unfold sub13; decide +kernel
private theorem t_729396 : sub13 729396 := by unfold sub13; decide +kernel
private theorem t_138906 : sub13 138906 := by unfold sub13; decide +kernel
private theorem t_847494 : sub13 847494 := by unfold sub13; decide +kernel
private theorem t_178272 : sub13 178272 := by unfold sub13; decide +kernel
private theorem t_532566 : sub13 532566 := by unfold sub13; decide +kernel
private theorem t_650664 : sub13 650664 := by unfold sub13; decide +kernel
private theorem t_1004958 : sub13 1004958 := by unfold sub13; decide +kernel
private theorem t_418842 : sub13 418842 := by unfold sub13; decide +kernel
private theorem t_773136 : sub13 773136 := by unfold sub13; decide +kernel
private theorem t_300744 : sub13 300744 := by unfold sub13; decide +kernel
private theorem t_1009332 : sub13 1009332 := by unfold sub13; decide +kernel
private theorem t_103914 : sub13 103914 := by unfold sub13; decide +kernel
private theorem t_812502 : sub13 812502 := by unfold sub13; decide +kernel
private theorem t_222012 : sub13 222012 := by unfold sub13; decide +kernel
private theorem t_576306 : sub13 576306 := by unfold sub13; decide +kernel
private theorem t_392598 : sub13 392598 := by unfold sub13; decide +kernel
private theorem t_746892 : sub13 746892 := by unfold sub13; decide +kernel
private theorem t_156402 : sub13 156402 := by unfold sub13; decide +kernel
private theorem t_864990 : sub13 864990 := by unfold sub13; decide +kernel
private theorem t_589428 : sub13 589428 := by unfold sub13; decide +kernel
private theorem t_943722 : sub13 943722 := by unfold sub13; decide +kernel
private theorem t_353232 : sub13 353232 := by unfold sub13; decide +kernel
private theorem t_1061820 : sub13 1061820 := by unfold sub13; decide +kernel
private def R_396 : List ℕ := [369270, 723564, 133074, 841662, 172440, 526734, 644832, 999126, 421758, 776052, 303660, 1012248, 106830, 815418, 224928, 579222, 163692, 517986, 636084, 990378, 439254, 793548, 321156, 1029744, 386766, 741060, 150570, 859158, 583596, 937890, 347400, 1055988, 7686, 361980, 598176, 952470, 86418, 795006, 204516, 558810, 375102, 729396, 138906, 847494, 178272, 532566, 650664, 1004958, 418842, 773136, 300744, 1009332, 103914, 812502, 222012, 576306, 392598, 746892, 156402, 864990, 589428, 943722, 353232, 1061820]
private theorem lift_396 : treeOk (fun r _ => decide (r ∈ R_396)) 6 2187 1458 s7 396 (powTwoMod M 11 396) = true := by unfold R_396; decide +kernel
private theorem all_396 : ∀ r ∈ R_396, sub13 r := (mem_cons_ok t_369270 (mem_cons_ok t_723564 (mem_cons_ok t_133074 (mem_cons_ok t_841662 (mem_cons_ok t_172440 (mem_cons_ok t_526734 (mem_cons_ok t_644832 (mem_cons_ok t_999126 (mem_cons_ok t_421758 (mem_cons_ok t_776052 (mem_cons_ok t_303660 (mem_cons_ok t_1012248 (mem_cons_ok t_106830 (mem_cons_ok t_815418 (mem_cons_ok t_224928 (mem_cons_ok t_579222 (mem_cons_ok t_163692 (mem_cons_ok t_517986 (mem_cons_ok t_636084 (mem_cons_ok t_990378 (mem_cons_ok t_439254 (mem_cons_ok t_793548 (mem_cons_ok t_321156 (mem_cons_ok t_1029744 (mem_cons_ok t_386766 (mem_cons_ok t_741060 (mem_cons_ok t_150570 (mem_cons_ok t_859158 (mem_cons_ok t_583596 (mem_cons_ok t_937890 (mem_cons_ok t_347400 (mem_cons_ok t_1055988 (mem_cons_ok t_7686 (mem_cons_ok t_361980 (mem_cons_ok t_598176 (mem_cons_ok t_952470 (mem_cons_ok t_86418 (mem_cons_ok t_795006 (mem_cons_ok t_204516 (mem_cons_ok t_558810 (mem_cons_ok t_375102 (mem_cons_ok t_729396 (mem_cons_ok t_138906 (mem_cons_ok t_847494 (mem_cons_ok t_178272 (mem_cons_ok t_532566 (mem_cons_ok t_650664 (mem_cons_ok t_1004958 (mem_cons_ok t_418842 (mem_cons_ok t_773136 (mem_cons_ok t_300744 (mem_cons_ok t_1009332 (mem_cons_ok t_103914 (mem_cons_ok t_812502 (mem_cons_ok t_222012 (mem_cons_ok t_576306 (mem_cons_ok t_392598 (mem_cons_ok t_746892 (mem_cons_ok t_156402 (mem_cons_ok t_864990 (mem_cons_ok t_589428 (mem_cons_ok t_943722 (mem_cons_ok t_353232 (mem_cons_ok t_1061820 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_517014 : sub13 517014 := by unfold sub13; decide +kernel
private theorem t_871308 : sub13 871308 := by unfold sub13; decide +kernel
private theorem t_280818 : sub13 280818 := by unfold sub13; decide +kernel
private theorem t_989406 : sub13 989406 := by unfold sub13; decide +kernel
private theorem t_83988 : sub13 83988 := by unfold sub13; decide +kernel
private theorem t_792576 : sub13 792576 := by unfold sub13; decide +kernel
private theorem t_320184 : sub13 320184 := by unfold sub13; decide +kernel
private theorem t_674478 : sub13 674478 := by unfold sub13; decide +kernel
private theorem t_31500 : sub13 31500 := by unfold sub13; decide +kernel
private theorem t_740088 : sub13 740088 := by unfold sub13; decide +kernel
private theorem t_149598 : sub13 149598 := by unfold sub13; decide +kernel
private theorem t_503892 : sub13 503892 := by unfold sub13; decide +kernel
private theorem t_228330 : sub13 228330 := by unfold sub13; decide +kernel
private theorem t_936918 : sub13 936918 := by unfold sub13; decide +kernel
private theorem t_346428 : sub13 346428 := by unfold sub13; decide +kernel
private theorem t_700722 : sub13 700722 := by unfold sub13; decide +kernel
private theorem t_363924 : sub13 363924 := by unfold sub13; decide +kernel
private theorem t_718218 : sub13 718218 := by unfold sub13; decide +kernel
private theorem t_245826 : sub13 245826 := by unfold sub13; decide +kernel
private theorem t_954414 : sub13 954414 := by unfold sub13; decide +kernel
private theorem t_88362 : sub13 88362 := by unfold sub13; decide +kernel
private theorem t_442656 : sub13 442656 := by unfold sub13; decide +kernel
private theorem t_560754 : sub13 560754 := by unfold sub13; decide +kernel
private theorem t_915048 : sub13 915048 := by unfold sub13; decide +kernel
private theorem t_22752 : sub13 22752 := by unfold sub13; decide +kernel
private theorem t_731340 : sub13 731340 := by unfold sub13; decide +kernel
private theorem t_140850 : sub13 140850 := by unfold sub13; decide +kernel
private theorem t_495144 : sub13 495144 := by unfold sub13; decide +kernel
private theorem t_534510 : sub13 534510 := by unfold sub13; decide +kernel
private theorem t_888804 : sub13 888804 := by unfold sub13; decide +kernel
private theorem t_298314 : sub13 298314 := by unfold sub13; decide +kernel
private theorem t_1006902 : sub13 1006902 := by unfold sub13; decide +kernel
private theorem t_16920 : sub13 16920 := by unfold sub13; decide +kernel
private theorem t_725508 : sub13 725508 := by unfold sub13; decide +kernel
private theorem t_135018 : sub13 135018 := by unfold sub13; decide +kernel
private theorem t_489312 : sub13 489312 := by unfold sub13; decide +kernel
private theorem t_528678 : sub13 528678 := by unfold sub13; decide +kernel
private theorem t_882972 : sub13 882972 := by unfold sub13; decide +kernel
private theorem t_292482 : sub13 292482 := by unfold sub13; decide +kernel
private theorem t_1001070 : sub13 1001070 := by unfold sub13; decide +kernel
private theorem t_69408 : sub13 69408 := by unfold sub13; decide +kernel
private theorem t_777996 : sub13 777996 := by unfold sub13; decide +kernel
private theorem t_305604 : sub13 305604 := by unfold sub13; decide +kernel
private theorem t_659898 : sub13 659898 := by unfold sub13; decide +kernel
private theorem t_108774 : sub13 108774 := by unfold sub13; decide +kernel
private theorem t_463068 : sub13 463068 := by unfold sub13; decide +kernel
private theorem t_581166 : sub13 581166 := by unfold sub13; decide +kernel
private theorem t_935460 : sub13 935460 := by unfold sub13; decide +kernel
private theorem t_366840 : sub13 366840 := by unfold sub13; decide +kernel
private theorem t_721134 : sub13 721134 := by unfold sub13; decide +kernel
private theorem t_248742 : sub13 248742 := by unfold sub13; decide +kernel
private theorem t_957330 : sub13 957330 := by unfold sub13; decide +kernel
private theorem t_91278 : sub13 91278 := by unfold sub13; decide +kernel
private theorem t_445572 : sub13 445572 := by unfold sub13; decide +kernel
private theorem t_563670 : sub13 563670 := by unfold sub13; decide +kernel
private theorem t_917964 : sub13 917964 := by unfold sub13; decide +kernel
private theorem t_511182 : sub13 511182 := by unfold sub13; decide +kernel
private theorem t_865476 : sub13 865476 := by unfold sub13; decide +kernel
private theorem t_274986 : sub13 274986 := by unfold sub13; decide +kernel
private theorem t_983574 : sub13 983574 := by unfold sub13; decide +kernel
private theorem t_78156 : sub13 78156 := by unfold sub13; decide +kernel
private theorem t_786744 : sub13 786744 := by unfold sub13; decide +kernel
private theorem t_314352 : sub13 314352 := by unfold sub13; decide +kernel
private theorem t_668646 : sub13 668646 := by unfold sub13; decide +kernel
private def R_882 : List ℕ := [517014, 871308, 280818, 989406, 83988, 792576, 320184, 674478, 31500, 740088, 149598, 503892, 228330, 936918, 346428, 700722, 363924, 718218, 245826, 954414, 88362, 442656, 560754, 915048, 22752, 731340, 140850, 495144, 534510, 888804, 298314, 1006902, 16920, 725508, 135018, 489312, 528678, 882972, 292482, 1001070, 69408, 777996, 305604, 659898, 108774, 463068, 581166, 935460, 366840, 721134, 248742, 957330, 91278, 445572, 563670, 917964, 511182, 865476, 274986, 983574, 78156, 786744, 314352, 668646]
private theorem lift_882 : treeOk (fun r _ => decide (r ∈ R_882)) 6 2187 1458 s7 882 (powTwoMod M 11 882) = true := by unfold R_882; decide +kernel
private theorem all_882 : ∀ r ∈ R_882, sub13 r := (mem_cons_ok t_517014 (mem_cons_ok t_871308 (mem_cons_ok t_280818 (mem_cons_ok t_989406 (mem_cons_ok t_83988 (mem_cons_ok t_792576 (mem_cons_ok t_320184 (mem_cons_ok t_674478 (mem_cons_ok t_31500 (mem_cons_ok t_740088 (mem_cons_ok t_149598 (mem_cons_ok t_503892 (mem_cons_ok t_228330 (mem_cons_ok t_936918 (mem_cons_ok t_346428 (mem_cons_ok t_700722 (mem_cons_ok t_363924 (mem_cons_ok t_718218 (mem_cons_ok t_245826 (mem_cons_ok t_954414 (mem_cons_ok t_88362 (mem_cons_ok t_442656 (mem_cons_ok t_560754 (mem_cons_ok t_915048 (mem_cons_ok t_22752 (mem_cons_ok t_731340 (mem_cons_ok t_140850 (mem_cons_ok t_495144 (mem_cons_ok t_534510 (mem_cons_ok t_888804 (mem_cons_ok t_298314 (mem_cons_ok t_1006902 (mem_cons_ok t_16920 (mem_cons_ok t_725508 (mem_cons_ok t_135018 (mem_cons_ok t_489312 (mem_cons_ok t_528678 (mem_cons_ok t_882972 (mem_cons_ok t_292482 (mem_cons_ok t_1001070 (mem_cons_ok t_69408 (mem_cons_ok t_777996 (mem_cons_ok t_305604 (mem_cons_ok t_659898 (mem_cons_ok t_108774 (mem_cons_ok t_463068 (mem_cons_ok t_581166 (mem_cons_ok t_935460 (mem_cons_ok t_366840 (mem_cons_ok t_721134 (mem_cons_ok t_248742 (mem_cons_ok t_957330 (mem_cons_ok t_91278 (mem_cons_ok t_445572 (mem_cons_ok t_563670 (mem_cons_ok t_917964 (mem_cons_ok t_511182 (mem_cons_ok t_865476 (mem_cons_ok t_274986 (mem_cons_ok t_983574 (mem_cons_ok t_78156 (mem_cons_ok t_786744 (mem_cons_ok t_314352 (mem_cons_ok t_668646 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift2_26 : treeOk (fun r _ => decide (r = 26 ∨ r = 998 ∨ r = 188 ∨ r = 1160)) 2 243 162 s5 26 (powTwoMod M 8 26) = true := by decide +kernel
private theorem lift2_56 : treeOk (fun r _ => decide (r = 56 ∨ r = 1028 ∨ r = 218 ∨ r = 1190)) 2 243 162 s5 56 (powTwoMod M 8 56) = true := by decide +kernel
private theorem lift2_62 : treeOk (fun r _ => decide (r = 548 ∨ r = 1034 ∨ r = 386 ∨ r = 872)) 2 243 162 s5 62 (powTwoMod M 8 62) = true := by decide +kernel
private theorem lift2_72 : treeOk (fun r _ => decide (r = 72 ∨ r = 1044 ∨ r = 396 ∨ r = 882)) 2 243 162 s5 72 (powTwoMod M 8 72) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi hr
  have hlt : n < 2324522934 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h26 | h56 | h62 | h72
  · exact row162_sound 26 (by decide) 26 998 188 1160 lift2_26 n h26
      (fun hm => row1458_sound 26 (by decide) R_26 lift_26 all_26 n hm hlo hlt)
      (fun hm => row1458_sound 998 (by decide) R_998 lift_998 all_998 n hm hlo hlt)
      (fun hm => row1458_sound 188 (by decide) R_188 lift_188 all_188 n hm hlo hlt)
      (fun hm => row1458_sound 1160 (by decide) R_1160 lift_1160 all_1160 n hm hlo hlt)
  · exact row162_sound 56 (by decide) 56 1028 218 1190 lift2_56 n h56
      (fun hm => row1458_sound 56 (by decide) R_56 lift_56 all_56 n hm hlo hlt)
      (fun hm => row1458_sound 1028 (by decide) R_1028 lift_1028 all_1028 n hm hlo hlt)
      (fun hm => row1458_sound 218 (by decide) R_218 lift_218 all_218 n hm hlo hlt)
      (fun hm => row1458_sound 1190 (by decide) R_1190 lift_1190 all_1190 n hm hlo hlt)
  · exact row162_sound 62 (by decide) 548 1034 386 872 lift2_62 n h62
      (fun hm => row1458_sound 548 (by decide) R_548 lift_548 all_548 n hm hlo hlt)
      (fun hm => row1458_sound 1034 (by decide) R_1034 lift_1034 all_1034 n hm hlo hlt)
      (fun hm => row1458_sound 386 (by decide) R_386 lift_386 all_386 n hm hlo hlt)
      (fun hm => row1458_sound 872 (by decide) R_872 lift_872 all_872 n hm hlo hlt)
  · exact row162_sound 72 (by decide) 72 1044 396 882 lift2_72 n h72
      (fun hm => row1458_sound 72 (by decide) R_72 lift_72 all_72 n hm hlo hlt)
      (fun hm => row1458_sound 1044 (by decide) R_1044 lift_1044 all_1044 n hm hlo hlt)
      (fun hm => row1458_sound 396 (by decide) R_396 lift_396 all_396 n hm hlo hlt)
      (fun hm => row1458_sound 882 (by decide) R_882 lift_882 all_882 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2.main
