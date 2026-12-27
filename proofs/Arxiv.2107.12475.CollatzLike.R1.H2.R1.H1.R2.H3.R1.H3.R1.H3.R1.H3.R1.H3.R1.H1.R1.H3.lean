import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.
Verifies exponents in (774840978, 2324522934] for classes [74, 78, 80] mod 162
via a Hensel lifting tree modulo 3 ^ 54.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3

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

private theorem t_354854 : sub13 354854 := by unfold sub13; decide +kernel
private theorem t_709148 : sub13 709148 := by unfold sub13; decide +kernel
private theorem t_236756 : sub13 236756 := by unfold sub13; decide +kernel
private theorem t_591050 : sub13 591050 := by unfold sub13; decide +kernel
private theorem t_551684 : sub13 551684 := by unfold sub13; decide +kernel
private theorem t_905978 : sub13 905978 := by unfold sub13; decide +kernel
private theorem t_669782 : sub13 669782 := by unfold sub13; decide +kernel
private theorem t_1024076 : sub13 1024076 := by unfold sub13; decide +kernel
private theorem t_66170 : sub13 66170 := by unfold sub13; decide +kernel
private theorem t_774758 : sub13 774758 := by unfold sub13; decide +kernel
private theorem t_656660 : sub13 656660 := by unfold sub13; decide +kernel
private theorem t_1010954 : sub13 1010954 := by unfold sub13; decide +kernel
private theorem t_459830 : sub13 459830 := by unfold sub13; decide +kernel
private theorem t_814124 : sub13 814124 := by unfold sub13; decide +kernel
private theorem t_341732 : sub13 341732 := by unfold sub13; decide +kernel
private theorem t_696026 : sub13 696026 := by unfold sub13; decide +kernel
private theorem t_162398 : sub13 162398 := by unfold sub13; decide +kernel
private theorem t_870986 : sub13 870986 := by unfold sub13; decide +kernel
private theorem t_280496 : sub13 280496 := by unfold sub13; decide +kernel
private theorem t_989084 : sub13 989084 := by unfold sub13; decide +kernel
private theorem t_556058 : sub13 556058 := by unfold sub13; decide +kernel
private theorem t_910352 : sub13 910352 := by unfold sub13; decide +kernel
private theorem t_674156 : sub13 674156 := by unfold sub13; decide +kernel
private theorem t_1028450 : sub13 1028450 := by unfold sub13; decide +kernel
private theorem t_31178 : sub13 31178 := by unfold sub13; decide +kernel
private theorem t_385472 : sub13 385472 := by unfold sub13; decide +kernel
private theorem t_267374 : sub13 267374 := by unfold sub13; decide +kernel
private theorem t_975962 : sub13 975962 := by unfold sub13; decide +kernel
private theorem t_70544 : sub13 70544 := by unfold sub13; decide +kernel
private theorem t_779132 : sub13 779132 := by unfold sub13; decide +kernel
private theorem t_661034 : sub13 661034 := by unfold sub13; decide +kernel
private theorem t_1015328 : sub13 1015328 := by unfold sub13; decide +kernel
private theorem t_408800 : sub13 408800 := by unfold sub13; decide +kernel
private theorem t_763094 : sub13 763094 := by unfold sub13; decide +kernel
private theorem t_526898 : sub13 526898 := by unfold sub13; decide +kernel
private theorem t_881192 : sub13 881192 := by unfold sub13; decide +kernel
private theorem t_93872 : sub13 93872 := by unfold sub13; decide +kernel
private theorem t_448166 : sub13 448166 := by unfold sub13; decide +kernel
private theorem t_211970 : sub13 211970 := by unfold sub13; decide +kernel
private theorem t_566264 : sub13 566264 := by unfold sub13; decide +kernel
private theorem t_421922 : sub13 421922 := by unfold sub13; decide +kernel
private theorem t_776216 : sub13 776216 := by unfold sub13; decide +kernel
private theorem t_303824 : sub13 303824 := by unfold sub13; decide +kernel
private theorem t_658118 : sub13 658118 := by unfold sub13; decide +kernel
private theorem t_106994 : sub13 106994 := by unfold sub13; decide +kernel
private theorem t_461288 : sub13 461288 := by unfold sub13; decide +kernel
private theorem t_343190 : sub13 343190 := by unfold sub13; decide +kernel
private theorem t_1051778 : sub13 1051778 := by unfold sub13; decide +kernel
private theorem t_19514 : sub13 19514 := by unfold sub13; decide +kernel
private theorem t_728102 : sub13 728102 := by unfold sub13; decide +kernel
private theorem t_137612 : sub13 137612 := by unfold sub13; decide +kernel
private theorem t_846200 : sub13 846200 := by unfold sub13; decide +kernel
private theorem t_413174 : sub13 413174 := by unfold sub13; decide +kernel
private theorem t_767468 : sub13 767468 := by unfold sub13; decide +kernel
private theorem t_531272 : sub13 531272 := by unfold sub13; decide +kernel
private theorem t_885566 : sub13 885566 := by unfold sub13; decide +kernel
private theorem t_32636 : sub13 32636 := by unfold sub13; decide +kernel
private theorem t_741224 : sub13 741224 := by unfold sub13; decide +kernel
private theorem t_623126 : sub13 623126 := by unfold sub13; decide +kernel
private theorem t_977420 : sub13 977420 := by unfold sub13; decide +kernel
private theorem t_426296 : sub13 426296 := by unfold sub13; decide +kernel
private theorem t_780590 : sub13 780590 := by unfold sub13; decide +kernel
private theorem t_308198 : sub13 308198 := by unfold sub13; decide +kernel
private theorem t_662492 : sub13 662492 := by unfold sub13; decide +kernel
private def R_560 : List ℕ := [354854, 709148, 236756, 591050, 551684, 905978, 669782, 1024076, 66170, 774758, 656660, 1010954, 459830, 814124, 341732, 696026, 162398, 870986, 280496, 989084, 556058, 910352, 674156, 1028450, 31178, 385472, 267374, 975962, 70544, 779132, 661034, 1015328, 408800, 763094, 526898, 881192, 93872, 448166, 211970, 566264, 421922, 776216, 303824, 658118, 106994, 461288, 343190, 1051778, 19514, 728102, 137612, 846200, 413174, 767468, 531272, 885566, 32636, 741224, 623126, 977420, 426296, 780590, 308198, 662492]
private theorem lift_560 : treeOk (fun r _ => decide (r ∈ R_560)) 6 2187 1458 s7 560 (powTwoMod M 11 560) = true := by unfold R_560; decide +kernel
private theorem all_560 : ∀ r ∈ R_560, sub13 r := (mem_cons_ok t_354854 (mem_cons_ok t_709148 (mem_cons_ok t_236756 (mem_cons_ok t_591050 (mem_cons_ok t_551684 (mem_cons_ok t_905978 (mem_cons_ok t_669782 (mem_cons_ok t_1024076 (mem_cons_ok t_66170 (mem_cons_ok t_774758 (mem_cons_ok t_656660 (mem_cons_ok t_1010954 (mem_cons_ok t_459830 (mem_cons_ok t_814124 (mem_cons_ok t_341732 (mem_cons_ok t_696026 (mem_cons_ok t_162398 (mem_cons_ok t_870986 (mem_cons_ok t_280496 (mem_cons_ok t_989084 (mem_cons_ok t_556058 (mem_cons_ok t_910352 (mem_cons_ok t_674156 (mem_cons_ok t_1028450 (mem_cons_ok t_31178 (mem_cons_ok t_385472 (mem_cons_ok t_267374 (mem_cons_ok t_975962 (mem_cons_ok t_70544 (mem_cons_ok t_779132 (mem_cons_ok t_661034 (mem_cons_ok t_1015328 (mem_cons_ok t_408800 (mem_cons_ok t_763094 (mem_cons_ok t_526898 (mem_cons_ok t_881192 (mem_cons_ok t_93872 (mem_cons_ok t_448166 (mem_cons_ok t_211970 (mem_cons_ok t_566264 (mem_cons_ok t_421922 (mem_cons_ok t_776216 (mem_cons_ok t_303824 (mem_cons_ok t_658118 (mem_cons_ok t_106994 (mem_cons_ok t_461288 (mem_cons_ok t_343190 (mem_cons_ok t_1051778 (mem_cons_ok t_19514 (mem_cons_ok t_728102 (mem_cons_ok t_137612 (mem_cons_ok t_846200 (mem_cons_ok t_413174 (mem_cons_ok t_767468 (mem_cons_ok t_531272 (mem_cons_ok t_885566 (mem_cons_ok t_32636 (mem_cons_ok t_741224 (mem_cons_ok t_623126 (mem_cons_ok t_977420 (mem_cons_ok t_426296 (mem_cons_ok t_780590 (mem_cons_ok t_308198 (mem_cons_ok t_662492 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_119144 : sub13 119144 := by unfold sub13; decide +kernel
private theorem t_827732 : sub13 827732 := by unfold sub13; decide +kernel
private theorem t_237242 : sub13 237242 := by unfold sub13; decide +kernel
private theorem t_945830 : sub13 945830 := by unfold sub13; decide +kernel
private theorem t_79778 : sub13 79778 := by unfold sub13; decide +kernel
private theorem t_434072 : sub13 434072 := by unfold sub13; decide +kernel
private theorem t_197876 : sub13 197876 := by unfold sub13; decide +kernel
private theorem t_552170 : sub13 552170 := by unfold sub13; decide +kernel
private theorem t_184754 : sub13 184754 := by unfold sub13; decide +kernel
private theorem t_539048 : sub13 539048 := by unfold sub13; decide +kernel
private theorem t_302852 : sub13 302852 := by unfold sub13; decide +kernel
private theorem t_657146 : sub13 657146 := by unfold sub13; decide +kernel
private theorem t_224120 : sub13 224120 := by unfold sub13; decide +kernel
private theorem t_932708 : sub13 932708 := by unfold sub13; decide +kernel
private theorem t_342218 : sub13 342218 := by unfold sub13; decide +kernel
private theorem t_1050806 : sub13 1050806 := by unfold sub13; decide +kernel
private theorem t_22916 : sub13 22916 := by unfold sub13; decide +kernel
private theorem t_731504 : sub13 731504 := by unfold sub13; decide +kernel
private theorem t_613406 : sub13 613406 := by unfold sub13; decide +kernel
private theorem t_967700 : sub13 967700 := by unfold sub13; decide +kernel
private theorem t_219746 : sub13 219746 := by unfold sub13; decide +kernel
private theorem t_928334 : sub13 928334 := by unfold sub13; decide +kernel
private theorem t_337844 : sub13 337844 := by unfold sub13; decide +kernel
private theorem t_1046432 : sub13 1046432 := by unfold sub13; decide +kernel
private theorem t_508430 : sub13 508430 := by unfold sub13; decide +kernel
private theorem t_862724 : sub13 862724 := by unfold sub13; decide +kernel
private theorem t_626528 : sub13 626528 := by unfold sub13; decide +kernel
private theorem t_980822 : sub13 980822 := by unfold sub13; decide +kernel
private theorem t_114770 : sub13 114770 := by unfold sub13; decide +kernel
private theorem t_823358 : sub13 823358 := by unfold sub13; decide +kernel
private theorem t_232868 : sub13 232868 := by unfold sub13; decide +kernel
private theorem t_941456 : sub13 941456 := by unfold sub13; decide +kernel
private theorem t_54992 : sub13 54992 := by unfold sub13; decide +kernel
private theorem t_409286 : sub13 409286 := by unfold sub13; decide +kernel
private theorem t_291188 : sub13 291188 := by unfold sub13; decide +kernel
private theorem t_999776 : sub13 999776 := by unfold sub13; decide +kernel
private theorem t_94358 : sub13 94358 := by unfold sub13; decide +kernel
private theorem t_802946 : sub13 802946 := by unfold sub13; decide +kernel
private theorem t_684848 : sub13 684848 := by unfold sub13; decide +kernel
private theorem t_1039142 : sub13 1039142 := by unfold sub13; decide +kernel
private theorem t_186212 : sub13 186212 := by unfold sub13; decide +kernel
private theorem t_894800 : sub13 894800 := by unfold sub13; decide +kernel
private theorem t_304310 : sub13 304310 := by unfold sub13; decide +kernel
private theorem t_1012898 : sub13 1012898 := by unfold sub13; decide +kernel
private theorem t_579872 : sub13 579872 := by unfold sub13; decide +kernel
private theorem t_934166 : sub13 934166 := by unfold sub13; decide +kernel
private theorem t_697970 : sub13 697970 := by unfold sub13; decide +kernel
private theorem t_1052264 : sub13 1052264 := by unfold sub13; decide +kernel
private theorem t_365546 : sub13 365546 := by unfold sub13; decide +kernel
private theorem t_719840 : sub13 719840 := by unfold sub13; decide +kernel
private theorem t_483644 : sub13 483644 := by unfold sub13; decide +kernel
private theorem t_837938 : sub13 837938 := by unfold sub13; decide +kernel
private theorem t_89984 : sub13 89984 := by unfold sub13; decide +kernel
private theorem t_798572 : sub13 798572 := by unfold sub13; decide +kernel
private theorem t_680474 : sub13 680474 := by unfold sub13; decide +kernel
private theorem t_1034768 : sub13 1034768 := by unfold sub13; decide +kernel
private theorem t_378668 : sub13 378668 := by unfold sub13; decide +kernel
private theorem t_732962 : sub13 732962 := by unfold sub13; decide +kernel
private theorem t_260570 : sub13 260570 := by unfold sub13; decide +kernel
private theorem t_614864 : sub13 614864 := by unfold sub13; decide +kernel
private theorem t_575498 : sub13 575498 := by unfold sub13; decide +kernel
private theorem t_929792 : sub13 929792 := by unfold sub13; decide +kernel
private theorem t_693596 : sub13 693596 := by unfold sub13; decide +kernel
private theorem t_1047890 : sub13 1047890 := by unfold sub13; decide +kernel
private def R_1046 : List ℕ := [119144, 827732, 237242, 945830, 79778, 434072, 197876, 552170, 184754, 539048, 302852, 657146, 224120, 932708, 342218, 1050806, 22916, 731504, 613406, 967700, 219746, 928334, 337844, 1046432, 508430, 862724, 626528, 980822, 114770, 823358, 232868, 941456, 54992, 409286, 291188, 999776, 94358, 802946, 684848, 1039142, 186212, 894800, 304310, 1012898, 579872, 934166, 697970, 1052264, 365546, 719840, 483644, 837938, 89984, 798572, 680474, 1034768, 378668, 732962, 260570, 614864, 575498, 929792, 693596, 1047890]
private theorem lift_1046 : treeOk (fun r _ => decide (r ∈ R_1046)) 6 2187 1458 s7 1046 (powTwoMod M 11 1046) = true := by unfold R_1046; decide +kernel
private theorem all_1046 : ∀ r ∈ R_1046, sub13 r := (mem_cons_ok t_119144 (mem_cons_ok t_827732 (mem_cons_ok t_237242 (mem_cons_ok t_945830 (mem_cons_ok t_79778 (mem_cons_ok t_434072 (mem_cons_ok t_197876 (mem_cons_ok t_552170 (mem_cons_ok t_184754 (mem_cons_ok t_539048 (mem_cons_ok t_302852 (mem_cons_ok t_657146 (mem_cons_ok t_224120 (mem_cons_ok t_932708 (mem_cons_ok t_342218 (mem_cons_ok t_1050806 (mem_cons_ok t_22916 (mem_cons_ok t_731504 (mem_cons_ok t_613406 (mem_cons_ok t_967700 (mem_cons_ok t_219746 (mem_cons_ok t_928334 (mem_cons_ok t_337844 (mem_cons_ok t_1046432 (mem_cons_ok t_508430 (mem_cons_ok t_862724 (mem_cons_ok t_626528 (mem_cons_ok t_980822 (mem_cons_ok t_114770 (mem_cons_ok t_823358 (mem_cons_ok t_232868 (mem_cons_ok t_941456 (mem_cons_ok t_54992 (mem_cons_ok t_409286 (mem_cons_ok t_291188 (mem_cons_ok t_999776 (mem_cons_ok t_94358 (mem_cons_ok t_802946 (mem_cons_ok t_684848 (mem_cons_ok t_1039142 (mem_cons_ok t_186212 (mem_cons_ok t_894800 (mem_cons_ok t_304310 (mem_cons_ok t_1012898 (mem_cons_ok t_579872 (mem_cons_ok t_934166 (mem_cons_ok t_697970 (mem_cons_ok t_1052264 (mem_cons_ok t_365546 (mem_cons_ok t_719840 (mem_cons_ok t_483644 (mem_cons_ok t_837938 (mem_cons_ok t_89984 (mem_cons_ok t_798572 (mem_cons_ok t_680474 (mem_cons_ok t_1034768 (mem_cons_ok t_378668 (mem_cons_ok t_732962 (mem_cons_ok t_260570 (mem_cons_ok t_614864 (mem_cons_ok t_575498 (mem_cons_ok t_929792 (mem_cons_ok t_693596 (mem_cons_ok t_1047890 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_369272 : sub13 369272 := by unfold sub13; decide +kernel
private theorem t_723566 : sub13 723566 := by unfold sub13; decide +kernel
private theorem t_487370 : sub13 487370 := by unfold sub13; decide +kernel
private theorem t_841664 : sub13 841664 := by unfold sub13; decide +kernel
private theorem t_54344 : sub13 54344 := by unfold sub13; decide +kernel
private theorem t_408638 : sub13 408638 := by unfold sub13; decide +kernel
private theorem t_172442 : sub13 172442 := by unfold sub13; decide +kernel
private theorem t_526736 : sub13 526736 := by unfold sub13; decide +kernel
private theorem t_382394 : sub13 382394 := by unfold sub13; decide +kernel
private theorem t_736688 : sub13 736688 := by unfold sub13; decide +kernel
private theorem t_264296 : sub13 264296 := by unfold sub13; decide +kernel
private theorem t_618590 : sub13 618590 := by unfold sub13; decide +kernel
private theorem t_67466 : sub13 67466 := by unfold sub13; decide +kernel
private theorem t_421760 : sub13 421760 := by unfold sub13; decide +kernel
private theorem t_303662 : sub13 303662 := by unfold sub13; decide +kernel
private theorem t_1012250 : sub13 1012250 := by unfold sub13; decide +kernel
private theorem t_373646 : sub13 373646 := by unfold sub13; decide +kernel
private theorem t_727940 : sub13 727940 := by unfold sub13; decide +kernel
private theorem t_491744 : sub13 491744 := by unfold sub13; decide +kernel
private theorem t_846038 : sub13 846038 := by unfold sub13; decide +kernel
private theorem t_98084 : sub13 98084 := by unfold sub13; decide +kernel
private theorem t_806672 : sub13 806672 := by unfold sub13; decide +kernel
private theorem t_688574 : sub13 688574 := by unfold sub13; decide +kernel
private theorem t_1042868 : sub13 1042868 := by unfold sub13; decide +kernel
private theorem t_386768 : sub13 386768 := by unfold sub13; decide +kernel
private theorem t_741062 : sub13 741062 := by unfold sub13; decide +kernel
private theorem t_268670 : sub13 268670 := by unfold sub13; decide +kernel
private theorem t_622964 : sub13 622964 := by unfold sub13; decide +kernel
private theorem t_583598 : sub13 583598 := by unfold sub13; decide +kernel
private theorem t_937892 : sub13 937892 := by unfold sub13; decide +kernel
private theorem t_701696 : sub13 701696 := by unfold sub13; decide +kernel
private theorem t_1055990 : sub13 1055990 := by unfold sub13; decide +kernel
private theorem t_475706 : sub13 475706 := by unfold sub13; decide +kernel
private theorem t_830000 : sub13 830000 := by unfold sub13; decide +kernel
private theorem t_593804 : sub13 593804 := by unfold sub13; decide +kernel
private theorem t_948098 : sub13 948098 := by unfold sub13; decide +kernel
private theorem t_160778 : sub13 160778 := by unfold sub13; decide +kernel
private theorem t_515072 : sub13 515072 := by unfold sub13; decide +kernel
private theorem t_278876 : sub13 278876 := by unfold sub13; decide +kernel
private theorem t_633170 : sub13 633170 := by unfold sub13; decide +kernel
private theorem t_370730 : sub13 370730 := by unfold sub13; decide +kernel
private theorem t_725024 : sub13 725024 := by unfold sub13; decide +kernel
private theorem t_488828 : sub13 488828 := by unfold sub13; decide +kernel
private theorem t_843122 : sub13 843122 := by unfold sub13; decide +kernel
private theorem t_55802 : sub13 55802 := by unfold sub13; decide +kernel
private theorem t_410096 : sub13 410096 := by unfold sub13; decide +kernel
private theorem t_173900 : sub13 173900 := by unfold sub13; decide +kernel
private theorem t_528194 : sub13 528194 := by unfold sub13; decide +kernel
private theorem t_480080 : sub13 480080 := by unfold sub13; decide +kernel
private theorem t_834374 : sub13 834374 := by unfold sub13; decide +kernel
private theorem t_598178 : sub13 598178 := by unfold sub13; decide +kernel
private theorem t_952472 : sub13 952472 := by unfold sub13; decide +kernel
private theorem t_86420 : sub13 86420 := by unfold sub13; decide +kernel
private theorem t_795008 : sub13 795008 := by unfold sub13; decide +kernel
private theorem t_204518 : sub13 204518 := by unfold sub13; decide +kernel
private theorem t_913106 : sub13 913106 := by unfold sub13; decide +kernel
private theorem t_375104 : sub13 375104 := by unfold sub13; decide +kernel
private theorem t_729398 : sub13 729398 := by unfold sub13; decide +kernel
private theorem t_493202 : sub13 493202 := by unfold sub13; decide +kernel
private theorem t_847496 : sub13 847496 := by unfold sub13; decide +kernel
private theorem t_99542 : sub13 99542 := by unfold sub13; decide +kernel
private theorem t_808130 : sub13 808130 := by unfold sub13; decide +kernel
private theorem t_690032 : sub13 690032 := by unfold sub13; decide +kernel
private theorem t_1044326 : sub13 1044326 := by unfold sub13; decide +kernel
private def R_398 : List ℕ := [369272, 723566, 487370, 841664, 54344, 408638, 172442, 526736, 382394, 736688, 264296, 618590, 67466, 421760, 303662, 1012250, 373646, 727940, 491744, 846038, 98084, 806672, 688574, 1042868, 386768, 741062, 268670, 622964, 583598, 937892, 701696, 1055990, 475706, 830000, 593804, 948098, 160778, 515072, 278876, 633170, 370730, 725024, 488828, 843122, 55802, 410096, 173900, 528194, 480080, 834374, 598178, 952472, 86420, 795008, 204518, 913106, 375104, 729398, 493202, 847496, 99542, 808130, 690032, 1044326]
private theorem lift_398 : treeOk (fun r _ => decide (r ∈ R_398)) 6 2187 1458 s7 398 (powTwoMod M 11 398) = true := by unfold R_398; decide +kernel
private theorem all_398 : ∀ r ∈ R_398, sub13 r := (mem_cons_ok t_369272 (mem_cons_ok t_723566 (mem_cons_ok t_487370 (mem_cons_ok t_841664 (mem_cons_ok t_54344 (mem_cons_ok t_408638 (mem_cons_ok t_172442 (mem_cons_ok t_526736 (mem_cons_ok t_382394 (mem_cons_ok t_736688 (mem_cons_ok t_264296 (mem_cons_ok t_618590 (mem_cons_ok t_67466 (mem_cons_ok t_421760 (mem_cons_ok t_303662 (mem_cons_ok t_1012250 (mem_cons_ok t_373646 (mem_cons_ok t_727940 (mem_cons_ok t_491744 (mem_cons_ok t_846038 (mem_cons_ok t_98084 (mem_cons_ok t_806672 (mem_cons_ok t_688574 (mem_cons_ok t_1042868 (mem_cons_ok t_386768 (mem_cons_ok t_741062 (mem_cons_ok t_268670 (mem_cons_ok t_622964 (mem_cons_ok t_583598 (mem_cons_ok t_937892 (mem_cons_ok t_701696 (mem_cons_ok t_1055990 (mem_cons_ok t_475706 (mem_cons_ok t_830000 (mem_cons_ok t_593804 (mem_cons_ok t_948098 (mem_cons_ok t_160778 (mem_cons_ok t_515072 (mem_cons_ok t_278876 (mem_cons_ok t_633170 (mem_cons_ok t_370730 (mem_cons_ok t_725024 (mem_cons_ok t_488828 (mem_cons_ok t_843122 (mem_cons_ok t_55802 (mem_cons_ok t_410096 (mem_cons_ok t_173900 (mem_cons_ok t_528194 (mem_cons_ok t_480080 (mem_cons_ok t_834374 (mem_cons_ok t_598178 (mem_cons_ok t_952472 (mem_cons_ok t_86420 (mem_cons_ok t_795008 (mem_cons_ok t_204518 (mem_cons_ok t_913106 (mem_cons_ok t_375104 (mem_cons_ok t_729398 (mem_cons_ok t_493202 (mem_cons_ok t_847496 (mem_cons_ok t_99542 (mem_cons_ok t_808130 (mem_cons_ok t_690032 (mem_cons_ok t_1044326 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_15464 : sub13 15464 := by unfold sub13; decide +kernel
private theorem t_724052 : sub13 724052 := by unfold sub13; decide +kernel
private theorem t_133562 : sub13 133562 := by unfold sub13; decide +kernel
private theorem t_842150 : sub13 842150 := by unfold sub13; decide +kernel
private theorem t_409124 : sub13 409124 := by unfold sub13; decide +kernel
private theorem t_763418 : sub13 763418 := by unfold sub13; decide +kernel
private theorem t_527222 : sub13 527222 := by unfold sub13; decide +kernel
private theorem t_881516 : sub13 881516 := by unfold sub13; decide +kernel
private theorem t_28586 : sub13 28586 := by unfold sub13; decide +kernel
private theorem t_737174 : sub13 737174 := by unfold sub13; decide +kernel
private theorem t_619076 : sub13 619076 := by unfold sub13; decide +kernel
private theorem t_973370 : sub13 973370 := by unfold sub13; decide +kernel
private theorem t_422246 : sub13 422246 := by unfold sub13; decide +kernel
private theorem t_776540 : sub13 776540 := by unfold sub13; decide +kernel
private theorem t_304148 : sub13 304148 := by unfold sub13; decide +kernel
private theorem t_658442 : sub13 658442 := by unfold sub13; decide +kernel
private theorem t_404750 : sub13 404750 := by unfold sub13; decide +kernel
private theorem t_759044 : sub13 759044 := by unfold sub13; decide +kernel
private theorem t_522848 : sub13 522848 := by unfold sub13; decide +kernel
private theorem t_877142 : sub13 877142 := by unfold sub13; decide +kernel
private theorem t_89822 : sub13 89822 := by unfold sub13; decide +kernel
private theorem t_444116 : sub13 444116 := by unfold sub13; decide +kernel
private theorem t_207920 : sub13 207920 := by unfold sub13; decide +kernel
private theorem t_562214 : sub13 562214 := by unfold sub13; decide +kernel
private theorem t_417872 : sub13 417872 := by unfold sub13; decide +kernel
private theorem t_772166 : sub13 772166 := by unfold sub13; decide +kernel
private theorem t_299774 : sub13 299774 := by unfold sub13; decide +kernel
private theorem t_654068 : sub13 654068 := by unfold sub13; decide +kernel
private theorem t_102944 : sub13 102944 := by unfold sub13; decide +kernel
private theorem t_457238 : sub13 457238 := by unfold sub13; decide +kernel
private theorem t_339140 : sub13 339140 := by unfold sub13; decide +kernel
private theorem t_1047728 : sub13 1047728 := by unfold sub13; decide +kernel
private theorem t_121898 : sub13 121898 := by unfold sub13; decide +kernel
private theorem t_830486 : sub13 830486 := by unfold sub13; decide +kernel
private theorem t_239996 : sub13 239996 := by unfold sub13; decide +kernel
private theorem t_948584 : sub13 948584 := by unfold sub13; decide +kernel
private theorem t_515558 : sub13 515558 := by unfold sub13; decide +kernel
private theorem t_869852 : sub13 869852 := by unfold sub13; decide +kernel
private theorem t_633656 : sub13 633656 := by unfold sub13; decide +kernel
private theorem t_987950 : sub13 987950 := by unfold sub13; decide +kernel
private theorem t_16922 : sub13 16922 := by unfold sub13; decide +kernel
private theorem t_725510 : sub13 725510 := by unfold sub13; decide +kernel
private theorem t_135020 : sub13 135020 := by unfold sub13; decide +kernel
private theorem t_843608 : sub13 843608 := by unfold sub13; decide +kernel
private theorem t_410582 : sub13 410582 := by unfold sub13; decide +kernel
private theorem t_764876 : sub13 764876 := by unfold sub13; decide +kernel
private theorem t_528680 : sub13 528680 := by unfold sub13; decide +kernel
private theorem t_882974 : sub13 882974 := by unfold sub13; decide +kernel
private theorem t_406208 : sub13 406208 := by unfold sub13; decide +kernel
private theorem t_760502 : sub13 760502 := by unfold sub13; decide +kernel
private theorem t_524306 : sub13 524306 := by unfold sub13; decide +kernel
private theorem t_878600 : sub13 878600 := by unfold sub13; decide +kernel
private theorem t_91280 : sub13 91280 := by unfold sub13; decide +kernel
private theorem t_445574 : sub13 445574 := by unfold sub13; decide +kernel
private theorem t_209378 : sub13 209378 := by unfold sub13; decide +kernel
private theorem t_563672 : sub13 563672 := by unfold sub13; decide +kernel
private theorem t_511184 : sub13 511184 := by unfold sub13; decide +kernel
private theorem t_865478 : sub13 865478 := by unfold sub13; decide +kernel
private theorem t_629282 : sub13 629282 := by unfold sub13; decide +kernel
private theorem t_983576 : sub13 983576 := by unfold sub13; decide +kernel
private theorem t_196256 : sub13 196256 := by unfold sub13; decide +kernel
private theorem t_550550 : sub13 550550 := by unfold sub13; decide +kernel
private theorem t_314354 : sub13 314354 := by unfold sub13; decide +kernel
private theorem t_668648 : sub13 668648 := by unfold sub13; decide +kernel
private def R_884 : List ℕ := [15464, 724052, 133562, 842150, 409124, 763418, 527222, 881516, 28586, 737174, 619076, 973370, 422246, 776540, 304148, 658442, 404750, 759044, 522848, 877142, 89822, 444116, 207920, 562214, 417872, 772166, 299774, 654068, 102944, 457238, 339140, 1047728, 121898, 830486, 239996, 948584, 515558, 869852, 633656, 987950, 16922, 725510, 135020, 843608, 410582, 764876, 528680, 882974, 406208, 760502, 524306, 878600, 91280, 445574, 209378, 563672, 511184, 865478, 629282, 983576, 196256, 550550, 314354, 668648]
private theorem lift_884 : treeOk (fun r _ => decide (r ∈ R_884)) 6 2187 1458 s7 884 (powTwoMod M 11 884) = true := by unfold R_884; decide +kernel
private theorem all_884 : ∀ r ∈ R_884, sub13 r := (mem_cons_ok t_15464 (mem_cons_ok t_724052 (mem_cons_ok t_133562 (mem_cons_ok t_842150 (mem_cons_ok t_409124 (mem_cons_ok t_763418 (mem_cons_ok t_527222 (mem_cons_ok t_881516 (mem_cons_ok t_28586 (mem_cons_ok t_737174 (mem_cons_ok t_619076 (mem_cons_ok t_973370 (mem_cons_ok t_422246 (mem_cons_ok t_776540 (mem_cons_ok t_304148 (mem_cons_ok t_658442 (mem_cons_ok t_404750 (mem_cons_ok t_759044 (mem_cons_ok t_522848 (mem_cons_ok t_877142 (mem_cons_ok t_89822 (mem_cons_ok t_444116 (mem_cons_ok t_207920 (mem_cons_ok t_562214 (mem_cons_ok t_417872 (mem_cons_ok t_772166 (mem_cons_ok t_299774 (mem_cons_ok t_654068 (mem_cons_ok t_102944 (mem_cons_ok t_457238 (mem_cons_ok t_339140 (mem_cons_ok t_1047728 (mem_cons_ok t_121898 (mem_cons_ok t_830486 (mem_cons_ok t_239996 (mem_cons_ok t_948584 (mem_cons_ok t_515558 (mem_cons_ok t_869852 (mem_cons_ok t_633656 (mem_cons_ok t_987950 (mem_cons_ok t_16922 (mem_cons_ok t_725510 (mem_cons_ok t_135020 (mem_cons_ok t_843608 (mem_cons_ok t_410582 (mem_cons_ok t_764876 (mem_cons_ok t_528680 (mem_cons_ok t_882974 (mem_cons_ok t_406208 (mem_cons_ok t_760502 (mem_cons_ok t_524306 (mem_cons_ok t_878600 (mem_cons_ok t_91280 (mem_cons_ok t_445574 (mem_cons_ok t_209378 (mem_cons_ok t_563672 (mem_cons_ok t_511184 (mem_cons_ok t_865478 (mem_cons_ok t_629282 (mem_cons_ok t_983576 (mem_cons_ok t_196256 (mem_cons_ok t_550550 (mem_cons_ok t_314354 (mem_cons_ok t_668648 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39606 : sub13 39606 := by unfold sub13; decide +kernel
private theorem t_748194 : sub13 748194 := by unfold sub13; decide +kernel
private theorem t_275802 : sub13 275802 := by unfold sub13; decide +kernel
private theorem t_630096 : sub13 630096 := by unfold sub13; decide +kernel
private theorem t_78972 : sub13 78972 := by unfold sub13; decide +kernel
private theorem t_787560 : sub13 787560 := by unfold sub13; decide +kernel
private theorem t_197070 : sub13 197070 := by unfold sub13; decide +kernel
private theorem t_551364 : sub13 551364 := by unfold sub13; decide +kernel
private theorem t_13362 : sub13 13362 := by unfold sub13; decide +kernel
private theorem t_721950 : sub13 721950 := by unfold sub13; decide +kernel
private theorem t_249558 : sub13 249558 := by unfold sub13; decide +kernel
private theorem t_603852 : sub13 603852 := by unfold sub13; decide +kernel
private theorem t_92094 : sub13 92094 := by unfold sub13; decide +kernel
private theorem t_800682 : sub13 800682 := by unfold sub13; decide +kernel
private theorem t_210192 : sub13 210192 := by unfold sub13; decide +kernel
private theorem t_564486 : sub13 564486 := by unfold sub13; decide +kernel
private theorem t_376404 : sub13 376404 := by unfold sub13; decide +kernel
private theorem t_730698 : sub13 730698 := by unfold sub13; decide +kernel
private theorem t_258306 : sub13 258306 := by unfold sub13; decide +kernel
private theorem t_966894 : sub13 966894 := by unfold sub13; decide +kernel
private theorem t_455136 : sub13 455136 := by unfold sub13; decide +kernel
private theorem t_809430 : sub13 809430 := by unfold sub13; decide +kernel
private theorem t_218940 : sub13 218940 := by unfold sub13; decide +kernel
private theorem t_927528 : sub13 927528 := by unfold sub13; decide +kernel
private theorem t_389526 : sub13 389526 := by unfold sub13; decide +kernel
private theorem t_743820 : sub13 743820 := by unfold sub13; decide +kernel
private theorem t_271428 : sub13 271428 := by unfold sub13; decide +kernel
private theorem t_980016 : sub13 980016 := by unfold sub13; decide +kernel
private theorem t_428892 : sub13 428892 := by unfold sub13; decide +kernel
private theorem t_783186 : sub13 783186 := by unfold sub13; decide +kernel
private theorem t_192696 : sub13 192696 := by unfold sub13; decide +kernel
private theorem t_901284 : sub13 901284 := by unfold sub13; decide +kernel
private theorem t_41064 : sub13 41064 := by unfold sub13; decide +kernel
private theorem t_749652 : sub13 749652 := by unfold sub13; decide +kernel
private theorem t_159162 : sub13 159162 := by unfold sub13; decide +kernel
private theorem t_513456 : sub13 513456 := by unfold sub13; decide +kernel
private theorem t_198528 : sub13 198528 := by unfold sub13; decide +kernel
private theorem t_552822 : sub13 552822 := by unfold sub13; decide +kernel
private theorem t_670920 : sub13 670920 := by unfold sub13; decide +kernel
private theorem t_1025214 : sub13 1025214 := by unfold sub13; decide +kernel
private theorem t_14820 : sub13 14820 := by unfold sub13; decide +kernel
private theorem t_723408 : sub13 723408 := by unfold sub13; decide +kernel
private theorem t_132918 : sub13 132918 := by unfold sub13; decide +kernel
private theorem t_487212 : sub13 487212 := by unfold sub13; decide +kernel
private theorem t_211650 : sub13 211650 := by unfold sub13; decide +kernel
private theorem t_565944 : sub13 565944 := by unfold sub13; decide +kernel
private theorem t_684042 : sub13 684042 := by unfold sub13; decide +kernel
private theorem t_1038336 : sub13 1038336 := by unfold sub13; decide +kernel
private theorem t_19194 : sub13 19194 := by unfold sub13; decide +kernel
private theorem t_373488 : sub13 373488 := by unfold sub13; decide +kernel
private theorem t_491586 : sub13 491586 := by unfold sub13; decide +kernel
private theorem t_845880 : sub13 845880 := by unfold sub13; decide +kernel
private theorem t_570318 : sub13 570318 := by unfold sub13; decide +kernel
private theorem t_924612 : sub13 924612 := by unfold sub13; decide +kernel
private theorem t_334122 : sub13 334122 := by unfold sub13; decide +kernel
private theorem t_1042710 : sub13 1042710 := by unfold sub13; decide +kernel
private theorem t_32316 : sub13 32316 := by unfold sub13; decide +kernel
private theorem t_386610 : sub13 386610 := by unfold sub13; decide +kernel
private theorem t_504708 : sub13 504708 := by unfold sub13; decide +kernel
private theorem t_859002 : sub13 859002 := by unfold sub13; decide +kernel
private theorem t_544074 : sub13 544074 := by unfold sub13; decide +kernel
private theorem t_898368 : sub13 898368 := by unfold sub13; decide +kernel
private theorem t_307878 : sub13 307878 := by unfold sub13; decide +kernel
private theorem t_1016466 : sub13 1016466 := by unfold sub13; decide +kernel
private def R_240 : List ℕ := [39606, 748194, 275802, 630096, 78972, 787560, 197070, 551364, 13362, 721950, 249558, 603852, 92094, 800682, 210192, 564486, 376404, 730698, 258306, 966894, 455136, 809430, 218940, 927528, 389526, 743820, 271428, 980016, 428892, 783186, 192696, 901284, 41064, 749652, 159162, 513456, 198528, 552822, 670920, 1025214, 14820, 723408, 132918, 487212, 211650, 565944, 684042, 1038336, 19194, 373488, 491586, 845880, 570318, 924612, 334122, 1042710, 32316, 386610, 504708, 859002, 544074, 898368, 307878, 1016466]
private theorem lift_240 : treeOk (fun r _ => decide (r ∈ R_240)) 6 2187 1458 s7 240 (powTwoMod M 11 240) = true := by unfold R_240; decide +kernel
private theorem all_240 : ∀ r ∈ R_240, sub13 r := (mem_cons_ok t_39606 (mem_cons_ok t_748194 (mem_cons_ok t_275802 (mem_cons_ok t_630096 (mem_cons_ok t_78972 (mem_cons_ok t_787560 (mem_cons_ok t_197070 (mem_cons_ok t_551364 (mem_cons_ok t_13362 (mem_cons_ok t_721950 (mem_cons_ok t_249558 (mem_cons_ok t_603852 (mem_cons_ok t_92094 (mem_cons_ok t_800682 (mem_cons_ok t_210192 (mem_cons_ok t_564486 (mem_cons_ok t_376404 (mem_cons_ok t_730698 (mem_cons_ok t_258306 (mem_cons_ok t_966894 (mem_cons_ok t_455136 (mem_cons_ok t_809430 (mem_cons_ok t_218940 (mem_cons_ok t_927528 (mem_cons_ok t_389526 (mem_cons_ok t_743820 (mem_cons_ok t_271428 (mem_cons_ok t_980016 (mem_cons_ok t_428892 (mem_cons_ok t_783186 (mem_cons_ok t_192696 (mem_cons_ok t_901284 (mem_cons_ok t_41064 (mem_cons_ok t_749652 (mem_cons_ok t_159162 (mem_cons_ok t_513456 (mem_cons_ok t_198528 (mem_cons_ok t_552822 (mem_cons_ok t_670920 (mem_cons_ok t_1025214 (mem_cons_ok t_14820 (mem_cons_ok t_723408 (mem_cons_ok t_132918 (mem_cons_ok t_487212 (mem_cons_ok t_211650 (mem_cons_ok t_565944 (mem_cons_ok t_684042 (mem_cons_ok t_1038336 (mem_cons_ok t_19194 (mem_cons_ok t_373488 (mem_cons_ok t_491586 (mem_cons_ok t_845880 (mem_cons_ok t_570318 (mem_cons_ok t_924612 (mem_cons_ok t_334122 (mem_cons_ok t_1042710 (mem_cons_ok t_32316 (mem_cons_ok t_386610 (mem_cons_ok t_504708 (mem_cons_ok t_859002 (mem_cons_ok t_544074 (mem_cons_ok t_898368 (mem_cons_ok t_307878 (mem_cons_ok t_1016466 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_356478 : sub13 356478 := by unfold sub13; decide +kernel
private theorem t_710772 : sub13 710772 := by unfold sub13; decide +kernel
private theorem t_120282 : sub13 120282 := by unfold sub13; decide +kernel
private theorem t_828870 : sub13 828870 := by unfold sub13; decide +kernel
private theorem t_199014 : sub13 199014 := by unfold sub13; decide +kernel
private theorem t_907602 : sub13 907602 := by unfold sub13; decide +kernel
private theorem t_317112 : sub13 317112 := by unfold sub13; decide +kernel
private theorem t_671406 : sub13 671406 := by unfold sub13; decide +kernel
private theorem t_369600 : sub13 369600 := by unfold sub13; decide +kernel
private theorem t_723894 : sub13 723894 := by unfold sub13; decide +kernel
private theorem t_133404 : sub13 133404 := by unfold sub13; decide +kernel
private theorem t_841992 : sub13 841992 := by unfold sub13; decide +kernel
private theorem t_172770 : sub13 172770 := by unfold sub13; decide +kernel
private theorem t_881358 : sub13 881358 := by unfold sub13; decide +kernel
private theorem t_290868 : sub13 290868 := by unfold sub13; decide +kernel
private theorem t_645162 : sub13 645162 := by unfold sub13; decide +kernel
private theorem t_19680 : sub13 19680 := by unfold sub13; decide +kernel
private theorem t_728268 : sub13 728268 := by unfold sub13; decide +kernel
private theorem t_137778 : sub13 137778 := by unfold sub13; decide +kernel
private theorem t_492072 : sub13 492072 := by unfold sub13; decide +kernel
private theorem t_177144 : sub13 177144 := by unfold sub13; decide +kernel
private theorem t_531438 : sub13 531438 := by unfold sub13; decide +kernel
private theorem t_649536 : sub13 649536 := by unfold sub13; decide +kernel
private theorem t_1003830 : sub13 1003830 := by unfold sub13; decide +kernel
private theorem t_190266 : sub13 190266 := by unfold sub13; decide +kernel
private theorem t_544560 : sub13 544560 := by unfold sub13; decide +kernel
private theorem t_662658 : sub13 662658 := by unfold sub13; decide +kernel
private theorem t_1016952 : sub13 1016952 := by unfold sub13; decide +kernel
private theorem t_111534 : sub13 111534 := by unfold sub13; decide +kernel
private theorem t_465828 : sub13 465828 := by unfold sub13; decide +kernel
private theorem t_702024 : sub13 702024 := by unfold sub13; decide +kernel
private theorem t_1056318 : sub13 1056318 := by unfold sub13; decide +kernel
private theorem t_139236 : sub13 139236 := by unfold sub13; decide +kernel
private theorem t_493530 : sub13 493530 := by unfold sub13; decide +kernel
private theorem t_611628 : sub13 611628 := by unfold sub13; decide +kernel
private theorem t_965922 : sub13 965922 := by unfold sub13; decide +kernel
private theorem t_60504 : sub13 60504 := by unfold sub13; decide +kernel
private theorem t_414798 : sub13 414798 := by unfold sub13; decide +kernel
private theorem t_650994 : sub13 650994 := by unfold sub13; decide +kernel
private theorem t_1005288 : sub13 1005288 := by unfold sub13; decide +kernel
private theorem t_73626 : sub13 73626 := by unfold sub13; decide +kernel
private theorem t_427920 : sub13 427920 := by unfold sub13; decide +kernel
private theorem t_664116 : sub13 664116 := by unfold sub13; decide +kernel
private theorem t_1018410 : sub13 1018410 := by unfold sub13; decide +kernel
private theorem t_112992 : sub13 112992 := by unfold sub13; decide +kernel
private theorem t_467286 : sub13 467286 := by unfold sub13; decide +kernel
private theorem t_585384 : sub13 585384 := by unfold sub13; decide +kernel
private theorem t_939678 : sub13 939678 := by unfold sub13; decide +kernel
private theorem t_484782 : sub13 484782 := by unfold sub13; decide +kernel
private theorem t_839076 : sub13 839076 := by unfold sub13; decide +kernel
private theorem t_248586 : sub13 248586 := by unfold sub13; decide +kernel
private theorem t_957174 : sub13 957174 := by unfold sub13; decide +kernel
private theorem t_406050 : sub13 406050 := by unfold sub13; decide +kernel
private theorem t_760344 : sub13 760344 := by unfold sub13; decide +kernel
private theorem t_287952 : sub13 287952 := by unfold sub13; decide +kernel
private theorem t_996540 : sub13 996540 := by unfold sub13; decide +kernel
private theorem t_432294 : sub13 432294 := by unfold sub13; decide +kernel
private theorem t_786588 : sub13 786588 := by unfold sub13; decide +kernel
private theorem t_314196 : sub13 314196 := by unfold sub13; decide +kernel
private theorem t_1022784 : sub13 1022784 := by unfold sub13; decide +kernel
private theorem t_471660 : sub13 471660 := by unfold sub13; decide +kernel
private theorem t_825954 : sub13 825954 := by unfold sub13; decide +kernel
private theorem t_235464 : sub13 235464 := by unfold sub13; decide +kernel
private theorem t_944052 : sub13 944052 := by unfold sub13; decide +kernel
private def R_726 : List ℕ := [356478, 710772, 120282, 828870, 199014, 907602, 317112, 671406, 369600, 723894, 133404, 841992, 172770, 881358, 290868, 645162, 19680, 728268, 137778, 492072, 177144, 531438, 649536, 1003830, 190266, 544560, 662658, 1016952, 111534, 465828, 702024, 1056318, 139236, 493530, 611628, 965922, 60504, 414798, 650994, 1005288, 73626, 427920, 664116, 1018410, 112992, 467286, 585384, 939678, 484782, 839076, 248586, 957174, 406050, 760344, 287952, 996540, 432294, 786588, 314196, 1022784, 471660, 825954, 235464, 944052]
private theorem lift_726 : treeOk (fun r _ => decide (r ∈ R_726)) 6 2187 1458 s7 726 (powTwoMod M 11 726) = true := by unfold R_726; decide +kernel
private theorem all_726 : ∀ r ∈ R_726, sub13 r := (mem_cons_ok t_356478 (mem_cons_ok t_710772 (mem_cons_ok t_120282 (mem_cons_ok t_828870 (mem_cons_ok t_199014 (mem_cons_ok t_907602 (mem_cons_ok t_317112 (mem_cons_ok t_671406 (mem_cons_ok t_369600 (mem_cons_ok t_723894 (mem_cons_ok t_133404 (mem_cons_ok t_841992 (mem_cons_ok t_172770 (mem_cons_ok t_881358 (mem_cons_ok t_290868 (mem_cons_ok t_645162 (mem_cons_ok t_19680 (mem_cons_ok t_728268 (mem_cons_ok t_137778 (mem_cons_ok t_492072 (mem_cons_ok t_177144 (mem_cons_ok t_531438 (mem_cons_ok t_649536 (mem_cons_ok t_1003830 (mem_cons_ok t_190266 (mem_cons_ok t_544560 (mem_cons_ok t_662658 (mem_cons_ok t_1016952 (mem_cons_ok t_111534 (mem_cons_ok t_465828 (mem_cons_ok t_702024 (mem_cons_ok t_1056318 (mem_cons_ok t_139236 (mem_cons_ok t_493530 (mem_cons_ok t_611628 (mem_cons_ok t_965922 (mem_cons_ok t_60504 (mem_cons_ok t_414798 (mem_cons_ok t_650994 (mem_cons_ok t_1005288 (mem_cons_ok t_73626 (mem_cons_ok t_427920 (mem_cons_ok t_664116 (mem_cons_ok t_1018410 (mem_cons_ok t_112992 (mem_cons_ok t_467286 (mem_cons_ok t_585384 (mem_cons_ok t_939678 (mem_cons_ok t_484782 (mem_cons_ok t_839076 (mem_cons_ok t_248586 (mem_cons_ok t_957174 (mem_cons_ok t_406050 (mem_cons_ok t_760344 (mem_cons_ok t_287952 (mem_cons_ok t_996540 (mem_cons_ok t_432294 (mem_cons_ok t_786588 (mem_cons_ok t_314196 (mem_cons_ok t_1022784 (mem_cons_ok t_471660 (mem_cons_ok t_825954 (mem_cons_ok t_235464 (mem_cons_ok t_944052 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_54834 : sub13 54834 := by unfold sub13; decide +kernel
private theorem t_763422 : sub13 763422 := by unfold sub13; decide +kernel
private theorem t_172932 : sub13 172932 := by unfold sub13; decide +kernel
private theorem t_527226 : sub13 527226 := by unfold sub13; decide +kernel
private theorem t_212298 : sub13 212298 := by unfold sub13; decide +kernel
private theorem t_566592 : sub13 566592 := by unfold sub13; decide +kernel
private theorem t_684690 : sub13 684690 := by unfold sub13; decide +kernel
private theorem t_1038984 : sub13 1038984 := by unfold sub13; decide +kernel
private theorem t_28590 : sub13 28590 := by unfold sub13; decide +kernel
private theorem t_737178 : sub13 737178 := by unfold sub13; decide +kernel
private theorem t_146688 : sub13 146688 := by unfold sub13; decide +kernel
private theorem t_500982 : sub13 500982 := by unfold sub13; decide +kernel
private theorem t_225420 : sub13 225420 := by unfold sub13; decide +kernel
private theorem t_579714 : sub13 579714 := by unfold sub13; decide +kernel
private theorem t_697812 : sub13 697812 := by unfold sub13; decide +kernel
private theorem t_1052106 : sub13 1052106 := by unfold sub13; decide +kernel
private theorem t_46086 : sub13 46086 := by unfold sub13; decide +kernel
private theorem t_400380 : sub13 400380 := by unfold sub13; decide +kernel
private theorem t_518478 : sub13 518478 := by unfold sub13; decide +kernel
private theorem t_872772 : sub13 872772 := by unfold sub13; decide +kernel
private theorem t_557844 : sub13 557844 := by unfold sub13; decide +kernel
private theorem t_912138 : sub13 912138 := by unfold sub13; decide +kernel
private theorem t_321648 : sub13 321648 := by unfold sub13; decide +kernel
private theorem t_1030236 : sub13 1030236 := by unfold sub13; decide +kernel
private theorem t_32964 : sub13 32964 := by unfold sub13; decide +kernel
private theorem t_387258 : sub13 387258 := by unfold sub13; decide +kernel
private theorem t_505356 : sub13 505356 := by unfold sub13; decide +kernel
private theorem t_859650 : sub13 859650 := by unfold sub13; decide +kernel
private theorem t_584088 : sub13 584088 := by unfold sub13; decide +kernel
private theorem t_938382 : sub13 938382 := by unfold sub13; decide +kernel
private theorem t_347892 : sub13 347892 := by unfold sub13; decide +kernel
private theorem t_1056480 : sub13 1056480 := by unfold sub13; decide +kernel
private theorem t_165642 : sub13 165642 := by unfold sub13; decide +kernel
private theorem t_519936 : sub13 519936 := by unfold sub13; decide +kernel
private theorem t_638034 : sub13 638034 := by unfold sub13; decide +kernel
private theorem t_992328 : sub13 992328 := by unfold sub13; decide +kernel
private theorem t_86910 : sub13 86910 := by unfold sub13; decide +kernel
private theorem t_441204 : sub13 441204 := by unfold sub13; decide +kernel
private theorem t_677400 : sub13 677400 := by unfold sub13; decide +kernel
private theorem t_1031694 : sub13 1031694 := by unfold sub13; decide +kernel
private theorem t_152520 : sub13 152520 := by unfold sub13; decide +kernel
private theorem t_506814 : sub13 506814 := by unfold sub13; decide +kernel
private theorem t_624912 : sub13 624912 := by unfold sub13; decide +kernel
private theorem t_979206 : sub13 979206 := by unfold sub13; decide +kernel
private theorem t_113154 : sub13 113154 := by unfold sub13; decide +kernel
private theorem t_467448 : sub13 467448 := by unfold sub13; decide +kernel
private theorem t_703644 : sub13 703644 := by unfold sub13; decide +kernel
private theorem t_1057938 : sub13 1057938 := by unfold sub13; decide +kernel
private theorem t_524310 : sub13 524310 := by unfold sub13; decide +kernel
private theorem t_878604 : sub13 878604 := by unfold sub13; decide +kernel
private theorem t_288114 : sub13 288114 := by unfold sub13; decide +kernel
private theorem t_996702 : sub13 996702 := by unfold sub13; decide +kernel
private theorem t_445578 : sub13 445578 := by unfold sub13; decide +kernel
private theorem t_799872 : sub13 799872 := by unfold sub13; decide +kernel
private theorem t_327480 : sub13 327480 := by unfold sub13; decide +kernel
private theorem t_1036068 : sub13 1036068 := by unfold sub13; decide +kernel
private theorem t_498066 : sub13 498066 := by unfold sub13; decide +kernel
private theorem t_852360 : sub13 852360 := by unfold sub13; decide +kernel
private theorem t_261870 : sub13 261870 := by unfold sub13; decide +kernel
private theorem t_970458 : sub13 970458 := by unfold sub13; decide +kernel
private theorem t_458700 : sub13 458700 := by unfold sub13; decide +kernel
private theorem t_812994 : sub13 812994 := by unfold sub13; decide +kernel
private theorem t_340602 : sub13 340602 := by unfold sub13; decide +kernel
private theorem t_1049190 : sub13 1049190 := by unfold sub13; decide +kernel
private def R_888 : List ℕ := [54834, 763422, 172932, 527226, 212298, 566592, 684690, 1038984, 28590, 737178, 146688, 500982, 225420, 579714, 697812, 1052106, 46086, 400380, 518478, 872772, 557844, 912138, 321648, 1030236, 32964, 387258, 505356, 859650, 584088, 938382, 347892, 1056480, 165642, 519936, 638034, 992328, 86910, 441204, 677400, 1031694, 152520, 506814, 624912, 979206, 113154, 467448, 703644, 1057938, 524310, 878604, 288114, 996702, 445578, 799872, 327480, 1036068, 498066, 852360, 261870, 970458, 458700, 812994, 340602, 1049190]
private theorem lift_888 : treeOk (fun r _ => decide (r ∈ R_888)) 6 2187 1458 s7 888 (powTwoMod M 11 888) = true := by unfold R_888; decide +kernel
private theorem all_888 : ∀ r ∈ R_888, sub13 r := (mem_cons_ok t_54834 (mem_cons_ok t_763422 (mem_cons_ok t_172932 (mem_cons_ok t_527226 (mem_cons_ok t_212298 (mem_cons_ok t_566592 (mem_cons_ok t_684690 (mem_cons_ok t_1038984 (mem_cons_ok t_28590 (mem_cons_ok t_737178 (mem_cons_ok t_146688 (mem_cons_ok t_500982 (mem_cons_ok t_225420 (mem_cons_ok t_579714 (mem_cons_ok t_697812 (mem_cons_ok t_1052106 (mem_cons_ok t_46086 (mem_cons_ok t_400380 (mem_cons_ok t_518478 (mem_cons_ok t_872772 (mem_cons_ok t_557844 (mem_cons_ok t_912138 (mem_cons_ok t_321648 (mem_cons_ok t_1030236 (mem_cons_ok t_32964 (mem_cons_ok t_387258 (mem_cons_ok t_505356 (mem_cons_ok t_859650 (mem_cons_ok t_584088 (mem_cons_ok t_938382 (mem_cons_ok t_347892 (mem_cons_ok t_1056480 (mem_cons_ok t_165642 (mem_cons_ok t_519936 (mem_cons_ok t_638034 (mem_cons_ok t_992328 (mem_cons_ok t_86910 (mem_cons_ok t_441204 (mem_cons_ok t_677400 (mem_cons_ok t_1031694 (mem_cons_ok t_152520 (mem_cons_ok t_506814 (mem_cons_ok t_624912 (mem_cons_ok t_979206 (mem_cons_ok t_113154 (mem_cons_ok t_467448 (mem_cons_ok t_703644 (mem_cons_ok t_1057938 (mem_cons_ok t_524310 (mem_cons_ok t_878604 (mem_cons_ok t_288114 (mem_cons_ok t_996702 (mem_cons_ok t_445578 (mem_cons_ok t_799872 (mem_cons_ok t_327480 (mem_cons_ok t_1036068 (mem_cons_ok t_498066 (mem_cons_ok t_852360 (mem_cons_ok t_261870 (mem_cons_ok t_970458 (mem_cons_ok t_458700 (mem_cons_ok t_812994 (mem_cons_ok t_340602 (mem_cons_ok t_1049190 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_132594 : sub13 132594 := by unfold sub13; decide +kernel
private theorem t_486888 : sub13 486888 := by unfold sub13; decide +kernel
private theorem t_604986 : sub13 604986 := by unfold sub13; decide +kernel
private theorem t_959280 : sub13 959280 := by unfold sub13; decide +kernel
private theorem t_93228 : sub13 93228 := by unfold sub13; decide +kernel
private theorem t_447522 : sub13 447522 := by unfold sub13; decide +kernel
private theorem t_683718 : sub13 683718 := by unfold sub13; decide +kernel
private theorem t_1038012 : sub13 1038012 := by unfold sub13; decide +kernel
private theorem t_145716 : sub13 145716 := by unfold sub13; decide +kernel
private theorem t_500010 : sub13 500010 := by unfold sub13; decide +kernel
private theorem t_618108 : sub13 618108 := by unfold sub13; decide +kernel
private theorem t_972402 : sub13 972402 := by unfold sub13; decide +kernel
private theorem t_66984 : sub13 66984 := by unfold sub13; decide +kernel
private theorem t_421278 : sub13 421278 := by unfold sub13; decide +kernel
private theorem t_657474 : sub13 657474 := by unfold sub13; decide +kernel
private theorem t_1011768 : sub13 1011768 := by unfold sub13; decide +kernel
private theorem t_478140 : sub13 478140 := by unfold sub13; decide +kernel
private theorem t_832434 : sub13 832434 := by unfold sub13; decide +kernel
private theorem t_241944 : sub13 241944 := by unfold sub13; decide +kernel
private theorem t_950532 : sub13 950532 := by unfold sub13; decide +kernel
private theorem t_438774 : sub13 438774 := by unfold sub13; decide +kernel
private theorem t_793068 : sub13 793068 := by unfold sub13; decide +kernel
private theorem t_320676 : sub13 320676 := by unfold sub13; decide +kernel
private theorem t_1029264 : sub13 1029264 := by unfold sub13; decide +kernel
private theorem t_504384 : sub13 504384 := by unfold sub13; decide +kernel
private theorem t_858678 : sub13 858678 := by unfold sub13; decide +kernel
private theorem t_268188 : sub13 268188 := by unfold sub13; decide +kernel
private theorem t_976776 : sub13 976776 := by unfold sub13; decide +kernel
private theorem t_425652 : sub13 425652 := by unfold sub13; decide +kernel
private theorem t_779946 : sub13 779946 := by unfold sub13; decide +kernel
private theorem t_307554 : sub13 307554 := by unfold sub13; decide +kernel
private theorem t_1016142 : sub13 1016142 := by unfold sub13; decide +kernel
private theorem t_8664 : sub13 8664 := by unfold sub13; decide +kernel
private theorem t_717252 : sub13 717252 := by unfold sub13; decide +kernel
private theorem t_126762 : sub13 126762 := by unfold sub13; decide +kernel
private theorem t_481056 : sub13 481056 := by unfold sub13; decide +kernel
private theorem t_205494 : sub13 205494 := by unfold sub13; decide +kernel
private theorem t_559788 : sub13 559788 := by unfold sub13; decide +kernel
private theorem t_677886 : sub13 677886 := by unfold sub13; decide +kernel
private theorem t_1032180 : sub13 1032180 := by unfold sub13; decide +kernel
private theorem t_34908 : sub13 34908 := by unfold sub13; decide +kernel
private theorem t_743496 : sub13 743496 := by unfold sub13; decide +kernel
private theorem t_153006 : sub13 153006 := by unfold sub13; decide +kernel
private theorem t_507300 : sub13 507300 := by unfold sub13; decide +kernel
private theorem t_192372 : sub13 192372 := by unfold sub13; decide +kernel
private theorem t_546666 : sub13 546666 := by unfold sub13; decide +kernel
private theorem t_664764 : sub13 664764 := by unfold sub13; decide +kernel
private theorem t_1019058 : sub13 1019058 := by unfold sub13; decide +kernel
private theorem t_13038 : sub13 13038 := by unfold sub13; decide +kernel
private theorem t_367332 : sub13 367332 := by unfold sub13; decide +kernel
private theorem t_485430 : sub13 485430 := by unfold sub13; decide +kernel
private theorem t_839724 : sub13 839724 := by unfold sub13; decide +kernel
private theorem t_564162 : sub13 564162 := by unfold sub13; decide +kernel
private theorem t_918456 : sub13 918456 := by unfold sub13; decide +kernel
private theorem t_327966 : sub13 327966 := by unfold sub13; decide +kernel
private theorem t_1036554 : sub13 1036554 := by unfold sub13; decide +kernel
private theorem t_26160 : sub13 26160 := by unfold sub13; decide +kernel
private theorem t_380454 : sub13 380454 := by unfold sub13; decide +kernel
private theorem t_498552 : sub13 498552 := by unfold sub13; decide +kernel
private theorem t_852846 : sub13 852846 := by unfold sub13; decide +kernel
private theorem t_537918 : sub13 537918 := by unfold sub13; decide +kernel
private theorem t_892212 : sub13 892212 := by unfold sub13; decide +kernel
private theorem t_301722 : sub13 301722 := by unfold sub13; decide +kernel
private theorem t_1010310 : sub13 1010310 := by unfold sub13; decide +kernel
private def R_1374 : List ℕ := [132594, 486888, 604986, 959280, 93228, 447522, 683718, 1038012, 145716, 500010, 618108, 972402, 66984, 421278, 657474, 1011768, 478140, 832434, 241944, 950532, 438774, 793068, 320676, 1029264, 504384, 858678, 268188, 976776, 425652, 779946, 307554, 1016142, 8664, 717252, 126762, 481056, 205494, 559788, 677886, 1032180, 34908, 743496, 153006, 507300, 192372, 546666, 664764, 1019058, 13038, 367332, 485430, 839724, 564162, 918456, 327966, 1036554, 26160, 380454, 498552, 852846, 537918, 892212, 301722, 1010310]
private theorem lift_1374 : treeOk (fun r _ => decide (r ∈ R_1374)) 6 2187 1458 s7 1374 (powTwoMod M 11 1374) = true := by unfold R_1374; decide +kernel
private theorem all_1374 : ∀ r ∈ R_1374, sub13 r := (mem_cons_ok t_132594 (mem_cons_ok t_486888 (mem_cons_ok t_604986 (mem_cons_ok t_959280 (mem_cons_ok t_93228 (mem_cons_ok t_447522 (mem_cons_ok t_683718 (mem_cons_ok t_1038012 (mem_cons_ok t_145716 (mem_cons_ok t_500010 (mem_cons_ok t_618108 (mem_cons_ok t_972402 (mem_cons_ok t_66984 (mem_cons_ok t_421278 (mem_cons_ok t_657474 (mem_cons_ok t_1011768 (mem_cons_ok t_478140 (mem_cons_ok t_832434 (mem_cons_ok t_241944 (mem_cons_ok t_950532 (mem_cons_ok t_438774 (mem_cons_ok t_793068 (mem_cons_ok t_320676 (mem_cons_ok t_1029264 (mem_cons_ok t_504384 (mem_cons_ok t_858678 (mem_cons_ok t_268188 (mem_cons_ok t_976776 (mem_cons_ok t_425652 (mem_cons_ok t_779946 (mem_cons_ok t_307554 (mem_cons_ok t_1016142 (mem_cons_ok t_8664 (mem_cons_ok t_717252 (mem_cons_ok t_126762 (mem_cons_ok t_481056 (mem_cons_ok t_205494 (mem_cons_ok t_559788 (mem_cons_ok t_677886 (mem_cons_ok t_1032180 (mem_cons_ok t_34908 (mem_cons_ok t_743496 (mem_cons_ok t_153006 (mem_cons_ok t_507300 (mem_cons_ok t_192372 (mem_cons_ok t_546666 (mem_cons_ok t_664764 (mem_cons_ok t_1019058 (mem_cons_ok t_13038 (mem_cons_ok t_367332 (mem_cons_ok t_485430 (mem_cons_ok t_839724 (mem_cons_ok t_564162 (mem_cons_ok t_918456 (mem_cons_ok t_327966 (mem_cons_ok t_1036554 (mem_cons_ok t_26160 (mem_cons_ok t_380454 (mem_cons_ok t_498552 (mem_cons_ok t_852846 (mem_cons_ok t_537918 (mem_cons_ok t_892212 (mem_cons_ok t_301722 (mem_cons_ok t_1010310 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13202 : sub13 13202 := by unfold sub13; decide +kernel
private theorem t_721790 : sub13 721790 := by unfold sub13; decide +kernel
private theorem t_603692 : sub13 603692 := by unfold sub13; decide +kernel
private theorem t_957986 : sub13 957986 := by unfold sub13; decide +kernel
private theorem t_52568 : sub13 52568 := by unfold sub13; decide +kernel
private theorem t_406862 : sub13 406862 := by unfold sub13; decide +kernel
private theorem t_288764 : sub13 288764 := by unfold sub13; decide +kernel
private theorem t_997352 : sub13 997352 := by unfold sub13; decide +kernel
private theorem t_26324 : sub13 26324 := by unfold sub13; decide +kernel
private theorem t_734912 : sub13 734912 := by unfold sub13; decide +kernel
private theorem t_144422 : sub13 144422 := by unfold sub13; decide +kernel
private theorem t_853010 : sub13 853010 := by unfold sub13; decide +kernel
private theorem t_65690 : sub13 65690 := by unfold sub13; decide +kernel
private theorem t_419984 : sub13 419984 := by unfold sub13; decide +kernel
private theorem t_183788 : sub13 183788 := by unfold sub13; decide +kernel
private theorem t_538082 : sub13 538082 := by unfold sub13; decide +kernel
private theorem t_363122 : sub13 363122 := by unfold sub13; decide +kernel
private theorem t_717416 : sub13 717416 := by unfold sub13; decide +kernel
private theorem t_245024 : sub13 245024 := by unfold sub13; decide +kernel
private theorem t_599318 : sub13 599318 := by unfold sub13; decide +kernel
private theorem t_205658 : sub13 205658 := by unfold sub13; decide +kernel
private theorem t_914246 : sub13 914246 := by unfold sub13; decide +kernel
private theorem t_323756 : sub13 323756 := by unfold sub13; decide +kernel
private theorem t_1032344 : sub13 1032344 := by unfold sub13; decide +kernel
private theorem t_376244 : sub13 376244 := by unfold sub13; decide +kernel
private theorem t_730538 : sub13 730538 := by unfold sub13; decide +kernel
private theorem t_494342 : sub13 494342 := by unfold sub13; decide +kernel
private theorem t_848636 : sub13 848636 := by unfold sub13; decide +kernel
private theorem t_100682 : sub13 100682 := by unfold sub13; decide +kernel
private theorem t_454976 : sub13 454976 := by unfold sub13; decide +kernel
private theorem t_336878 : sub13 336878 := by unfold sub13; decide +kernel
private theorem t_1045466 : sub13 1045466 := by unfold sub13; decide +kernel
private theorem t_479762 : sub13 479762 := by unfold sub13; decide +kernel
private theorem t_834056 : sub13 834056 := by unfold sub13; decide +kernel
private theorem t_597860 : sub13 597860 := by unfold sub13; decide +kernel
private theorem t_952154 : sub13 952154 := by unfold sub13; decide +kernel
private theorem t_86102 : sub13 86102 := by unfold sub13; decide +kernel
private theorem t_440396 : sub13 440396 := by unfold sub13; decide +kernel
private theorem t_204200 : sub13 204200 := by unfold sub13; decide +kernel
private theorem t_558494 : sub13 558494 := by unfold sub13; decide +kernel
private theorem t_72980 : sub13 72980 := by unfold sub13; decide +kernel
private theorem t_427274 : sub13 427274 := by unfold sub13; decide +kernel
private theorem t_309176 : sub13 309176 := by unfold sub13; decide +kernel
private theorem t_1017764 : sub13 1017764 := by unfold sub13; decide +kernel
private theorem t_466640 : sub13 466640 := by unfold sub13; decide +kernel
private theorem t_820934 : sub13 820934 := by unfold sub13; decide +kernel
private theorem t_348542 : sub13 348542 := by unfold sub13; decide +kernel
private theorem t_702836 : sub13 702836 := by unfold sub13; decide +kernel
private theorem t_129842 : sub13 129842 := by unfold sub13; decide +kernel
private theorem t_838430 : sub13 838430 := by unfold sub13; decide +kernel
private theorem t_247940 : sub13 247940 := by unfold sub13; decide +kernel
private theorem t_956528 : sub13 956528 := by unfold sub13; decide +kernel
private theorem t_169208 : sub13 169208 := by unfold sub13; decide +kernel
private theorem t_523502 : sub13 523502 := by unfold sub13; decide +kernel
private theorem t_287306 : sub13 287306 := by unfold sub13; decide +kernel
private theorem t_641600 : sub13 641600 := by unfold sub13; decide +kernel
private theorem t_37988 : sub13 37988 := by unfold sub13; decide +kernel
private theorem t_392282 : sub13 392282 := by unfold sub13; decide +kernel
private theorem t_156086 : sub13 156086 := by unfold sub13; decide +kernel
private theorem t_510380 : sub13 510380 := by unfold sub13; decide +kernel
private theorem t_116720 : sub13 116720 := by unfold sub13; decide +kernel
private theorem t_825308 : sub13 825308 := by unfold sub13; decide +kernel
private theorem t_707210 : sub13 707210 := by unfold sub13; decide +kernel
private theorem t_1061504 : sub13 1061504 := by unfold sub13; decide +kernel
private def R_80 : List ℕ := [13202, 721790, 603692, 957986, 52568, 406862, 288764, 997352, 26324, 734912, 144422, 853010, 65690, 419984, 183788, 538082, 363122, 717416, 245024, 599318, 205658, 914246, 323756, 1032344, 376244, 730538, 494342, 848636, 100682, 454976, 336878, 1045466, 479762, 834056, 597860, 952154, 86102, 440396, 204200, 558494, 72980, 427274, 309176, 1017764, 466640, 820934, 348542, 702836, 129842, 838430, 247940, 956528, 169208, 523502, 287306, 641600, 37988, 392282, 156086, 510380, 116720, 825308, 707210, 1061504]
private theorem lift_80 : treeOk (fun r _ => decide (r ∈ R_80)) 6 2187 1458 s7 80 (powTwoMod M 11 80) = true := by unfold R_80; decide +kernel
private theorem all_80 : ∀ r ∈ R_80, sub13 r := (mem_cons_ok t_13202 (mem_cons_ok t_721790 (mem_cons_ok t_603692 (mem_cons_ok t_957986 (mem_cons_ok t_52568 (mem_cons_ok t_406862 (mem_cons_ok t_288764 (mem_cons_ok t_997352 (mem_cons_ok t_26324 (mem_cons_ok t_734912 (mem_cons_ok t_144422 (mem_cons_ok t_853010 (mem_cons_ok t_65690 (mem_cons_ok t_419984 (mem_cons_ok t_183788 (mem_cons_ok t_538082 (mem_cons_ok t_363122 (mem_cons_ok t_717416 (mem_cons_ok t_245024 (mem_cons_ok t_599318 (mem_cons_ok t_205658 (mem_cons_ok t_914246 (mem_cons_ok t_323756 (mem_cons_ok t_1032344 (mem_cons_ok t_376244 (mem_cons_ok t_730538 (mem_cons_ok t_494342 (mem_cons_ok t_848636 (mem_cons_ok t_100682 (mem_cons_ok t_454976 (mem_cons_ok t_336878 (mem_cons_ok t_1045466 (mem_cons_ok t_479762 (mem_cons_ok t_834056 (mem_cons_ok t_597860 (mem_cons_ok t_952154 (mem_cons_ok t_86102 (mem_cons_ok t_440396 (mem_cons_ok t_204200 (mem_cons_ok t_558494 (mem_cons_ok t_72980 (mem_cons_ok t_427274 (mem_cons_ok t_309176 (mem_cons_ok t_1017764 (mem_cons_ok t_466640 (mem_cons_ok t_820934 (mem_cons_ok t_348542 (mem_cons_ok t_702836 (mem_cons_ok t_129842 (mem_cons_ok t_838430 (mem_cons_ok t_247940 (mem_cons_ok t_956528 (mem_cons_ok t_169208 (mem_cons_ok t_523502 (mem_cons_ok t_287306 (mem_cons_ok t_641600 (mem_cons_ok t_37988 (mem_cons_ok t_392282 (mem_cons_ok t_156086 (mem_cons_ok t_510380 (mem_cons_ok t_116720 (mem_cons_ok t_825308 (mem_cons_ok t_707210 (mem_cons_ok t_1061504 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_525446 : sub13 525446 := by unfold sub13; decide +kernel
private theorem t_879740 : sub13 879740 := by unfold sub13; decide +kernel
private theorem t_643544 : sub13 643544 := by unfold sub13; decide +kernel
private theorem t_997838 : sub13 997838 := by unfold sub13; decide +kernel
private theorem t_210518 : sub13 210518 := by unfold sub13; decide +kernel
private theorem t_919106 : sub13 919106 := by unfold sub13; decide +kernel
private theorem t_328616 : sub13 328616 := by unfold sub13; decide +kernel
private theorem t_1037204 : sub13 1037204 := by unfold sub13; decide +kernel
private theorem t_66176 : sub13 66176 := by unfold sub13; decide +kernel
private theorem t_774764 : sub13 774764 := by unfold sub13; decide +kernel
private theorem t_656666 : sub13 656666 := by unfold sub13; decide +kernel
private theorem t_1010960 : sub13 1010960 := by unfold sub13; decide +kernel
private theorem t_105542 : sub13 105542 := by unfold sub13; decide +kernel
private theorem t_459836 : sub13 459836 := by unfold sub13; decide +kernel
private theorem t_341738 : sub13 341738 := by unfold sub13; decide +kernel
private theorem t_1050326 : sub13 1050326 := by unfold sub13; decide +kernel
private theorem t_18062 : sub13 18062 := by unfold sub13; decide +kernel
private theorem t_726650 : sub13 726650 := by unfold sub13; decide +kernel
private theorem t_608552 : sub13 608552 := by unfold sub13; decide +kernel
private theorem t_962846 : sub13 962846 := by unfold sub13; decide +kernel
private theorem t_214892 : sub13 214892 := by unfold sub13; decide +kernel
private theorem t_569186 : sub13 569186 := by unfold sub13; decide +kernel
private theorem t_332990 : sub13 332990 := by unfold sub13; decide +kernel
private theorem t_687284 : sub13 687284 := by unfold sub13; decide +kernel
private theorem t_31184 : sub13 31184 := by unfold sub13; decide +kernel
private theorem t_739772 : sub13 739772 := by unfold sub13; decide +kernel
private theorem t_149282 : sub13 149282 := by unfold sub13; decide +kernel
private theorem t_857870 : sub13 857870 := by unfold sub13; decide +kernel
private theorem t_464210 : sub13 464210 := by unfold sub13; decide +kernel
private theorem t_818504 : sub13 818504 := by unfold sub13; decide +kernel
private theorem t_346112 : sub13 346112 := by unfold sub13; decide +kernel
private theorem t_700406 : sub13 700406 := by unfold sub13; decide +kernel
private theorem t_3482 : sub13 3482 := by unfold sub13; decide +kernel
private theorem t_712070 : sub13 712070 := by unfold sub13; decide +kernel
private theorem t_121580 : sub13 121580 := by unfold sub13; decide +kernel
private theorem t_830168 : sub13 830168 := by unfold sub13; decide +kernel
private theorem t_436508 : sub13 436508 := by unfold sub13; decide +kernel
private theorem t_790802 : sub13 790802 := by unfold sub13; decide +kernel
private theorem t_318410 : sub13 318410 := by unfold sub13; decide +kernel
private theorem t_672704 : sub13 672704 := by unfold sub13; decide +kernel
private theorem t_134702 : sub13 134702 := by unfold sub13; decide +kernel
private theorem t_843290 : sub13 843290 := by unfold sub13; decide +kernel
private theorem t_252800 : sub13 252800 := by unfold sub13; decide +kernel
private theorem t_961388 : sub13 961388 := by unfold sub13; decide +kernel
private theorem t_449630 : sub13 449630 := by unfold sub13; decide +kernel
private theorem t_803924 : sub13 803924 := by unfold sub13; decide +kernel
private theorem t_567728 : sub13 567728 := by unfold sub13; decide +kernel
private theorem t_922022 : sub13 922022 := by unfold sub13; decide +kernel
private theorem t_51596 : sub13 51596 := by unfold sub13; decide +kernel
private theorem t_760184 : sub13 760184 := by unfold sub13; decide +kernel
private theorem t_169694 : sub13 169694 := by unfold sub13; decide +kernel
private theorem t_878282 : sub13 878282 := by unfold sub13; decide +kernel
private theorem t_90962 : sub13 90962 := by unfold sub13; decide +kernel
private theorem t_445256 : sub13 445256 := by unfold sub13; decide +kernel
private theorem t_209060 : sub13 209060 := by unfold sub13; decide +kernel
private theorem t_563354 : sub13 563354 := by unfold sub13; decide +kernel
private theorem t_38474 : sub13 38474 := by unfold sub13; decide +kernel
private theorem t_747062 : sub13 747062 := by unfold sub13; decide +kernel
private theorem t_628964 : sub13 628964 := by unfold sub13; decide +kernel
private theorem t_983258 : sub13 983258 := by unfold sub13; decide +kernel
private theorem t_77840 : sub13 77840 := by unfold sub13; decide +kernel
private theorem t_432134 : sub13 432134 := by unfold sub13; decide +kernel
private theorem t_314036 : sub13 314036 := by unfold sub13; decide +kernel
private theorem t_1022624 : sub13 1022624 := by unfold sub13; decide +kernel
private def R_566 : List ℕ := [525446, 879740, 643544, 997838, 210518, 919106, 328616, 1037204, 66176, 774764, 656666, 1010960, 105542, 459836, 341738, 1050326, 18062, 726650, 608552, 962846, 214892, 569186, 332990, 687284, 31184, 739772, 149282, 857870, 464210, 818504, 346112, 700406, 3482, 712070, 121580, 830168, 436508, 790802, 318410, 672704, 134702, 843290, 252800, 961388, 449630, 803924, 567728, 922022, 51596, 760184, 169694, 878282, 90962, 445256, 209060, 563354, 38474, 747062, 628964, 983258, 77840, 432134, 314036, 1022624]
private theorem lift_566 : treeOk (fun r _ => decide (r ∈ R_566)) 6 2187 1458 s7 566 (powTwoMod M 11 566) = true := by unfold R_566; decide +kernel
private theorem all_566 : ∀ r ∈ R_566, sub13 r := (mem_cons_ok t_525446 (mem_cons_ok t_879740 (mem_cons_ok t_643544 (mem_cons_ok t_997838 (mem_cons_ok t_210518 (mem_cons_ok t_919106 (mem_cons_ok t_328616 (mem_cons_ok t_1037204 (mem_cons_ok t_66176 (mem_cons_ok t_774764 (mem_cons_ok t_656666 (mem_cons_ok t_1010960 (mem_cons_ok t_105542 (mem_cons_ok t_459836 (mem_cons_ok t_341738 (mem_cons_ok t_1050326 (mem_cons_ok t_18062 (mem_cons_ok t_726650 (mem_cons_ok t_608552 (mem_cons_ok t_962846 (mem_cons_ok t_214892 (mem_cons_ok t_569186 (mem_cons_ok t_332990 (mem_cons_ok t_687284 (mem_cons_ok t_31184 (mem_cons_ok t_739772 (mem_cons_ok t_149282 (mem_cons_ok t_857870 (mem_cons_ok t_464210 (mem_cons_ok t_818504 (mem_cons_ok t_346112 (mem_cons_ok t_700406 (mem_cons_ok t_3482 (mem_cons_ok t_712070 (mem_cons_ok t_121580 (mem_cons_ok t_830168 (mem_cons_ok t_436508 (mem_cons_ok t_790802 (mem_cons_ok t_318410 (mem_cons_ok t_672704 (mem_cons_ok t_134702 (mem_cons_ok t_843290 (mem_cons_ok t_252800 (mem_cons_ok t_961388 (mem_cons_ok t_449630 (mem_cons_ok t_803924 (mem_cons_ok t_567728 (mem_cons_ok t_922022 (mem_cons_ok t_51596 (mem_cons_ok t_760184 (mem_cons_ok t_169694 (mem_cons_ok t_878282 (mem_cons_ok t_90962 (mem_cons_ok t_445256 (mem_cons_ok t_209060 (mem_cons_ok t_563354 (mem_cons_ok t_38474 (mem_cons_ok t_747062 (mem_cons_ok t_628964 (mem_cons_ok t_983258 (mem_cons_ok t_77840 (mem_cons_ok t_432134 (mem_cons_ok t_314036 (mem_cons_ok t_1022624 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_393902 : sub13 393902 := by unfold sub13; decide +kernel
private theorem t_748196 : sub13 748196 := by unfold sub13; decide +kernel
private theorem t_275804 : sub13 275804 := by unfold sub13; decide +kernel
private theorem t_630098 : sub13 630098 := by unfold sub13; decide +kernel
private theorem t_78974 : sub13 78974 := by unfold sub13; decide +kernel
private theorem t_787562 : sub13 787562 := by unfold sub13; decide +kernel
private theorem t_669464 : sub13 669464 := by unfold sub13; decide +kernel
private theorem t_1023758 : sub13 1023758 := by unfold sub13; decide +kernel
private theorem t_144584 : sub13 144584 := by unfold sub13; decide +kernel
private theorem t_498878 : sub13 498878 := by unfold sub13; decide +kernel
private theorem t_262682 : sub13 262682 := by unfold sub13; decide +kernel
private theorem t_616976 : sub13 616976 := by unfold sub13; decide +kernel
private theorem t_538244 : sub13 538244 := by unfold sub13; decide +kernel
private theorem t_892538 : sub13 892538 := by unfold sub13; decide +kernel
private theorem t_656342 : sub13 656342 := by unfold sub13; decide +kernel
private theorem t_1010636 : sub13 1010636 := by unfold sub13; decide +kernel
private theorem t_140210 : sub13 140210 := by unfold sub13; decide +kernel
private theorem t_848798 : sub13 848798 := by unfold sub13; decide +kernel
private theorem t_258308 : sub13 258308 := by unfold sub13; decide +kernel
private theorem t_966896 : sub13 966896 := by unfold sub13; decide +kernel
private theorem t_455138 : sub13 455138 := by unfold sub13; decide +kernel
private theorem t_809432 : sub13 809432 := by unfold sub13; decide +kernel
private theorem t_573236 : sub13 573236 := by unfold sub13; decide +kernel
private theorem t_927530 : sub13 927530 := by unfold sub13; decide +kernel
private theorem t_35234 : sub13 35234 := by unfold sub13; decide +kernel
private theorem t_389528 : sub13 389528 := by unfold sub13; decide +kernel
private theorem t_271430 : sub13 271430 := by unfold sub13; decide +kernel
private theorem t_980018 : sub13 980018 := by unfold sub13; decide +kernel
private theorem t_586358 : sub13 586358 := by unfold sub13; decide +kernel
private theorem t_940652 : sub13 940652 := by unfold sub13; decide +kernel
private theorem t_704456 : sub13 704456 := by unfold sub13; decide +kernel
private theorem t_1058750 : sub13 1058750 := by unfold sub13; decide +kernel
private theorem t_41066 : sub13 41066 := by unfold sub13; decide +kernel
private theorem t_749654 : sub13 749654 := by unfold sub13; decide +kernel
private theorem t_159164 : sub13 159164 := by unfold sub13; decide +kernel
private theorem t_867752 : sub13 867752 := by unfold sub13; decide +kernel
private theorem t_80432 : sub13 80432 := by unfold sub13; decide +kernel
private theorem t_434726 : sub13 434726 := by unfold sub13; decide +kernel
private theorem t_198530 : sub13 198530 := by unfold sub13; decide +kernel
private theorem t_552824 : sub13 552824 := by unfold sub13; decide +kernel
private theorem t_172286 : sub13 172286 := by unfold sub13; decide +kernel
private theorem t_880874 : sub13 880874 := by unfold sub13; decide +kernel
private theorem t_290384 : sub13 290384 := by unfold sub13; decide +kernel
private theorem t_998972 : sub13 998972 := by unfold sub13; decide +kernel
private theorem t_211652 : sub13 211652 := by unfold sub13; decide +kernel
private theorem t_565946 : sub13 565946 := by unfold sub13; decide +kernel
private theorem t_329750 : sub13 329750 := by unfold sub13; decide +kernel
private theorem t_684044 : sub13 684044 := by unfold sub13; decide +kernel
private theorem t_128546 : sub13 128546 := by unfold sub13; decide +kernel
private theorem t_482840 : sub13 482840 := by unfold sub13; decide +kernel
private theorem t_246644 : sub13 246644 := by unfold sub13; decide +kernel
private theorem t_600938 : sub13 600938 := by unfold sub13; decide +kernel
private theorem t_522206 : sub13 522206 := by unfold sub13; decide +kernel
private theorem t_876500 : sub13 876500 := by unfold sub13; decide +kernel
private theorem t_640304 : sub13 640304 := by unfold sub13; decide +kernel
private theorem t_994598 : sub13 994598 := by unfold sub13; decide +kernel
private theorem t_390986 : sub13 390986 := by unfold sub13; decide +kernel
private theorem t_745280 : sub13 745280 := by unfold sub13; decide +kernel
private theorem t_509084 : sub13 509084 := by unfold sub13; decide +kernel
private theorem t_863378 : sub13 863378 := by unfold sub13; decide +kernel
private theorem t_115424 : sub13 115424 := by unfold sub13; decide +kernel
private theorem t_469718 : sub13 469718 := by unfold sub13; decide +kernel
private theorem t_351620 : sub13 351620 := by unfold sub13; decide +kernel
private theorem t_1060208 : sub13 1060208 := by unfold sub13; decide +kernel
private def R_242 : List ℕ := [393902, 748196, 275804, 630098, 78974, 787562, 669464, 1023758, 144584, 498878, 262682, 616976, 538244, 892538, 656342, 1010636, 140210, 848798, 258308, 966896, 455138, 809432, 573236, 927530, 35234, 389528, 271430, 980018, 586358, 940652, 704456, 1058750, 41066, 749654, 159164, 867752, 80432, 434726, 198530, 552824, 172286, 880874, 290384, 998972, 211652, 565946, 329750, 684044, 128546, 482840, 246644, 600938, 522206, 876500, 640304, 994598, 390986, 745280, 509084, 863378, 115424, 469718, 351620, 1060208]
private theorem lift_242 : treeOk (fun r _ => decide (r ∈ R_242)) 6 2187 1458 s7 242 (powTwoMod M 11 242) = true := by unfold R_242; decide +kernel
private theorem all_242 : ∀ r ∈ R_242, sub13 r := (mem_cons_ok t_393902 (mem_cons_ok t_748196 (mem_cons_ok t_275804 (mem_cons_ok t_630098 (mem_cons_ok t_78974 (mem_cons_ok t_787562 (mem_cons_ok t_669464 (mem_cons_ok t_1023758 (mem_cons_ok t_144584 (mem_cons_ok t_498878 (mem_cons_ok t_262682 (mem_cons_ok t_616976 (mem_cons_ok t_538244 (mem_cons_ok t_892538 (mem_cons_ok t_656342 (mem_cons_ok t_1010636 (mem_cons_ok t_140210 (mem_cons_ok t_848798 (mem_cons_ok t_258308 (mem_cons_ok t_966896 (mem_cons_ok t_455138 (mem_cons_ok t_809432 (mem_cons_ok t_573236 (mem_cons_ok t_927530 (mem_cons_ok t_35234 (mem_cons_ok t_389528 (mem_cons_ok t_271430 (mem_cons_ok t_980018 (mem_cons_ok t_586358 (mem_cons_ok t_940652 (mem_cons_ok t_704456 (mem_cons_ok t_1058750 (mem_cons_ok t_41066 (mem_cons_ok t_749654 (mem_cons_ok t_159164 (mem_cons_ok t_867752 (mem_cons_ok t_80432 (mem_cons_ok t_434726 (mem_cons_ok t_198530 (mem_cons_ok t_552824 (mem_cons_ok t_172286 (mem_cons_ok t_880874 (mem_cons_ok t_290384 (mem_cons_ok t_998972 (mem_cons_ok t_211652 (mem_cons_ok t_565946 (mem_cons_ok t_329750 (mem_cons_ok t_684044 (mem_cons_ok t_128546 (mem_cons_ok t_482840 (mem_cons_ok t_246644 (mem_cons_ok t_600938 (mem_cons_ok t_522206 (mem_cons_ok t_876500 (mem_cons_ok t_640304 (mem_cons_ok t_994598 (mem_cons_ok t_390986 (mem_cons_ok t_745280 (mem_cons_ok t_509084 (mem_cons_ok t_863378 (mem_cons_ok t_115424 (mem_cons_ok t_469718 (mem_cons_ok t_351620 (mem_cons_ok t_1060208 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_118826 : sub13 118826 := by unfold sub13; decide +kernel
private theorem t_827414 : sub13 827414 := by unfold sub13; decide +kernel
private theorem t_236924 : sub13 236924 := by unfold sub13; decide +kernel
private theorem t_945512 : sub13 945512 := by unfold sub13; decide +kernel
private theorem t_433754 : sub13 433754 := by unfold sub13; decide +kernel
private theorem t_788048 : sub13 788048 := by unfold sub13; decide +kernel
private theorem t_551852 : sub13 551852 := by unfold sub13; decide +kernel
private theorem t_906146 : sub13 906146 := by unfold sub13; decide +kernel
private theorem t_420632 : sub13 420632 := by unfold sub13; decide +kernel
private theorem t_774926 : sub13 774926 := by unfold sub13; decide +kernel
private theorem t_302534 : sub13 302534 := by unfold sub13; decide +kernel
private theorem t_656828 : sub13 656828 := by unfold sub13; decide +kernel
private theorem t_105704 : sub13 105704 := by unfold sub13; decide +kernel
private theorem t_814292 : sub13 814292 := by unfold sub13; decide +kernel
private theorem t_696194 : sub13 696194 := by unfold sub13; decide +kernel
private theorem t_1050488 : sub13 1050488 := by unfold sub13; decide +kernel
private theorem t_123200 : sub13 123200 := by unfold sub13; decide +kernel
private theorem t_477494 : sub13 477494 := by unfold sub13; decide +kernel
private theorem t_241298 : sub13 241298 := by unfold sub13; decide +kernel
private theorem t_595592 : sub13 595592 := by unfold sub13; decide +kernel
private theorem t_516860 : sub13 516860 := by unfold sub13; decide +kernel
private theorem t_871154 : sub13 871154 := by unfold sub13; decide +kernel
private theorem t_634958 : sub13 634958 := by unfold sub13; decide +kernel
private theorem t_989252 : sub13 989252 := by unfold sub13; decide +kernel
private theorem t_385640 : sub13 385640 := by unfold sub13; decide +kernel
private theorem t_739934 : sub13 739934 := by unfold sub13; decide +kernel
private theorem t_503738 : sub13 503738 := by unfold sub13; decide +kernel
private theorem t_858032 : sub13 858032 := by unfold sub13; decide +kernel
private theorem t_110078 : sub13 110078 := by unfold sub13; decide +kernel
private theorem t_464372 : sub13 464372 := by unfold sub13; decide +kernel
private theorem t_346274 : sub13 346274 := by unfold sub13; decide +kernel
private theorem t_1054862 : sub13 1054862 := by unfold sub13; decide +kernel
private theorem t_356480 : sub13 356480 := by unfold sub13; decide +kernel
private theorem t_710774 : sub13 710774 := by unfold sub13; decide +kernel
private theorem t_238382 : sub13 238382 := by unfold sub13; decide +kernel
private theorem t_592676 : sub13 592676 := by unfold sub13; decide +kernel
private theorem t_199016 : sub13 199016 := by unfold sub13; decide +kernel
private theorem t_907604 : sub13 907604 := by unfold sub13; decide +kernel
private theorem t_317114 : sub13 317114 := by unfold sub13; decide +kernel
private theorem t_1025702 : sub13 1025702 := by unfold sub13; decide +kernel
private theorem t_369602 : sub13 369602 := by unfold sub13; decide +kernel
private theorem t_723896 : sub13 723896 := by unfold sub13; decide +kernel
private theorem t_487700 : sub13 487700 := by unfold sub13; decide +kernel
private theorem t_841994 : sub13 841994 := by unfold sub13; decide +kernel
private theorem t_94040 : sub13 94040 := by unfold sub13; decide +kernel
private theorem t_448334 : sub13 448334 := by unfold sub13; decide +kernel
private theorem t_330236 : sub13 330236 := by unfold sub13; decide +kernel
private theorem t_1038824 : sub13 1038824 := by unfold sub13; decide +kernel
private theorem t_6560 : sub13 6560 := by unfold sub13; decide +kernel
private theorem t_715148 : sub13 715148 := by unfold sub13; decide +kernel
private theorem t_597050 : sub13 597050 := by unfold sub13; decide +kernel
private theorem t_951344 : sub13 951344 := by unfold sub13; decide +kernel
private theorem t_45926 : sub13 45926 := by unfold sub13; decide +kernel
private theorem t_400220 : sub13 400220 := by unfold sub13; decide +kernel
private theorem t_282122 : sub13 282122 := by unfold sub13; decide +kernel
private theorem t_990710 : sub13 990710 := by unfold sub13; decide +kernel
private theorem t_19682 : sub13 19682 := by unfold sub13; decide +kernel
private theorem t_728270 : sub13 728270 := by unfold sub13; decide +kernel
private theorem t_137780 : sub13 137780 := by unfold sub13; decide +kernel
private theorem t_846368 : sub13 846368 := by unfold sub13; decide +kernel
private theorem t_59048 : sub13 59048 := by unfold sub13; decide +kernel
private theorem t_413342 : sub13 413342 := by unfold sub13; decide +kernel
private theorem t_177146 : sub13 177146 := by unfold sub13; decide +kernel
private theorem t_531440 : sub13 531440 := by unfold sub13; decide +kernel
private def R_728 : List ℕ := [118826, 827414, 236924, 945512, 433754, 788048, 551852, 906146, 420632, 774926, 302534, 656828, 105704, 814292, 696194, 1050488, 123200, 477494, 241298, 595592, 516860, 871154, 634958, 989252, 385640, 739934, 503738, 858032, 110078, 464372, 346274, 1054862, 356480, 710774, 238382, 592676, 199016, 907604, 317114, 1025702, 369602, 723896, 487700, 841994, 94040, 448334, 330236, 1038824, 6560, 715148, 597050, 951344, 45926, 400220, 282122, 990710, 19682, 728270, 137780, 846368, 59048, 413342, 177146, 531440]
private theorem lift_728 : treeOk (fun r _ => decide (r ∈ R_728)) 6 2187 1458 s7 728 (powTwoMod M 11 728) = true := by unfold R_728; decide +kernel
private theorem all_728 : ∀ r ∈ R_728, sub13 r := (mem_cons_ok t_118826 (mem_cons_ok t_827414 (mem_cons_ok t_236924 (mem_cons_ok t_945512 (mem_cons_ok t_433754 (mem_cons_ok t_788048 (mem_cons_ok t_551852 (mem_cons_ok t_906146 (mem_cons_ok t_420632 (mem_cons_ok t_774926 (mem_cons_ok t_302534 (mem_cons_ok t_656828 (mem_cons_ok t_105704 (mem_cons_ok t_814292 (mem_cons_ok t_696194 (mem_cons_ok t_1050488 (mem_cons_ok t_123200 (mem_cons_ok t_477494 (mem_cons_ok t_241298 (mem_cons_ok t_595592 (mem_cons_ok t_516860 (mem_cons_ok t_871154 (mem_cons_ok t_634958 (mem_cons_ok t_989252 (mem_cons_ok t_385640 (mem_cons_ok t_739934 (mem_cons_ok t_503738 (mem_cons_ok t_858032 (mem_cons_ok t_110078 (mem_cons_ok t_464372 (mem_cons_ok t_346274 (mem_cons_ok t_1054862 (mem_cons_ok t_356480 (mem_cons_ok t_710774 (mem_cons_ok t_238382 (mem_cons_ok t_592676 (mem_cons_ok t_199016 (mem_cons_ok t_907604 (mem_cons_ok t_317114 (mem_cons_ok t_1025702 (mem_cons_ok t_369602 (mem_cons_ok t_723896 (mem_cons_ok t_487700 (mem_cons_ok t_841994 (mem_cons_ok t_94040 (mem_cons_ok t_448334 (mem_cons_ok t_330236 (mem_cons_ok t_1038824 (mem_cons_ok t_6560 (mem_cons_ok t_715148 (mem_cons_ok t_597050 (mem_cons_ok t_951344 (mem_cons_ok t_45926 (mem_cons_ok t_400220 (mem_cons_ok t_282122 (mem_cons_ok t_990710 (mem_cons_ok t_19682 (mem_cons_ok t_728270 (mem_cons_ok t_137780 (mem_cons_ok t_846368 (mem_cons_ok t_59048 (mem_cons_ok t_413342 (mem_cons_ok t_177146 (mem_cons_ok t_531440 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift2_74 : treeOk (fun r _ => decide (r = 560 ∨ r = 1046 ∨ r = 398 ∨ r = 884)) 2 243 162 s5 74 (powTwoMod M 8 74) = true := by decide +kernel
private theorem lift2_78 : treeOk (fun r _ => decide (r = 240 ∨ r = 726 ∨ r = 888 ∨ r = 1374)) 2 243 162 s5 78 (powTwoMod M 8 78) = true := by decide +kernel
private theorem lift2_80 : treeOk (fun r _ => decide (r = 80 ∨ r = 566 ∨ r = 242 ∨ r = 728)) 2 243 162 s5 80 (powTwoMod M 8 80) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro n hlo hhi hr
  have hlt : n < 2324522934 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h74 | h78 | h80
  · exact row162_sound 74 (by decide) 560 1046 398 884 lift2_74 n h74
      (fun hm => row1458_sound 560 (by decide) R_560 lift_560 all_560 n hm hlo hlt)
      (fun hm => row1458_sound 1046 (by decide) R_1046 lift_1046 all_1046 n hm hlo hlt)
      (fun hm => row1458_sound 398 (by decide) R_398 lift_398 all_398 n hm hlo hlt)
      (fun hm => row1458_sound 884 (by decide) R_884 lift_884 all_884 n hm hlo hlt)
  · exact row162_sound 78 (by decide) 240 726 888 1374 lift2_78 n h78
      (fun hm => row1458_sound 240 (by decide) R_240 lift_240 all_240 n hm hlo hlt)
      (fun hm => row1458_sound 726 (by decide) R_726 lift_726 all_726 n hm hlo hlt)
      (fun hm => row1458_sound 888 (by decide) R_888 lift_888 all_888 n hm hlo hlt)
      (fun hm => row1458_sound 1374 (by decide) R_1374 lift_1374 all_1374 n hm hlo hlt)
  · exact row162_sound 80 (by decide) 80 566 242 728 lift2_80 n h80
      (fun hm => row1458_sound 80 (by decide) R_80 lift_80 all_80 n hm hlo hlt)
      (fun hm => row1458_sound 566 (by decide) R_566 lift_566 all_566 n hm hlo hlt)
      (fun hm => row1458_sound 242 (by decide) R_242 lift_242 all_242 n hm hlo hlt)
      (fun hm => row1458_sound 728 (by decide) R_728 lift_728 all_728 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3.main
