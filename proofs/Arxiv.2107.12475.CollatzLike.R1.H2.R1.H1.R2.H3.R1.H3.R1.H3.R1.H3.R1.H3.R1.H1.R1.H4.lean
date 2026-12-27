import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.
Verifies exponents in (774840978, 2324522934] for classes [96, 126, 150] mod 162
via a Hensel lifting tree modulo 3 ^ 54.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4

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

private theorem t_41568 : sub13 41568 := by unfold sub13; decide +kernel
private theorem t_750156 : sub13 750156 := by unfold sub13; decide +kernel
private theorem t_277764 : sub13 277764 := by unfold sub13; decide +kernel
private theorem t_632058 : sub13 632058 := by unfold sub13; decide +kernel
private theorem t_80934 : sub13 80934 := by unfold sub13; decide +kernel
private theorem t_789522 : sub13 789522 := by unfold sub13; decide +kernel
private theorem t_199032 : sub13 199032 := by unfold sub13; decide +kernel
private theorem t_553326 : sub13 553326 := by unfold sub13; decide +kernel
private theorem t_28446 : sub13 28446 := by unfold sub13; decide +kernel
private theorem t_382740 : sub13 382740 := by unfold sub13; decide +kernel
private theorem t_618936 : sub13 618936 := by unfold sub13; decide +kernel
private theorem t_973230 : sub13 973230 := by unfold sub13; decide +kernel
private theorem t_107178 : sub13 107178 := by unfold sub13; decide +kernel
private theorem t_461472 : sub13 461472 := by unfold sub13; decide +kernel
private theorem t_579570 : sub13 579570 := by unfold sub13; decide +kernel
private theorem t_933864 : sub13 933864 := by unfold sub13; decide +kernel
private theorem t_164040 : sub13 164040 := by unfold sub13; decide +kernel
private theorem t_872628 : sub13 872628 := by unfold sub13; decide +kernel
private theorem t_282138 : sub13 282138 := by unfold sub13; decide +kernel
private theorem t_636432 : sub13 636432 := by unfold sub13; decide +kernel
private theorem t_85308 : sub13 85308 := by unfold sub13; decide +kernel
private theorem t_793896 : sub13 793896 := by unfold sub13; decide +kernel
private theorem t_321504 : sub13 321504 := by unfold sub13; decide +kernel
private theorem t_675798 : sub13 675798 := by unfold sub13; decide +kernel
private theorem t_492090 : sub13 492090 := by unfold sub13; decide +kernel
private theorem t_846384 : sub13 846384 := by unfold sub13; decide +kernel
private theorem t_255894 : sub13 255894 := by unfold sub13; decide +kernel
private theorem t_964482 : sub13 964482 := by unfold sub13; decide +kernel
private theorem t_452724 : sub13 452724 := by unfold sub13; decide +kernel
private theorem t_807018 : sub13 807018 := by unfold sub13; decide +kernel
private theorem t_334626 : sub13 334626 := by unfold sub13; decide +kernel
private theorem t_1043214 : sub13 1043214 := by unfold sub13; decide +kernel
private theorem t_8034 : sub13 8034 := by unfold sub13; decide +kernel
private theorem t_716622 : sub13 716622 := by unfold sub13; decide +kernel
private theorem t_126132 : sub13 126132 := by unfold sub13; decide +kernel
private theorem t_480426 : sub13 480426 := by unfold sub13; decide +kernel
private theorem t_165498 : sub13 165498 := by unfold sub13; decide +kernel
private theorem t_519792 : sub13 519792 := by unfold sub13; decide +kernel
private theorem t_637890 : sub13 637890 := by unfold sub13; decide +kernel
private theorem t_992184 : sub13 992184 := by unfold sub13; decide +kernel
private theorem t_178620 : sub13 178620 := by unfold sub13; decide +kernel
private theorem t_887208 : sub13 887208 := by unfold sub13; decide +kernel
private theorem t_296718 : sub13 296718 := by unfold sub13; decide +kernel
private theorem t_651012 : sub13 651012 := by unfold sub13; decide +kernel
private theorem t_99888 : sub13 99888 := by unfold sub13; decide +kernel
private theorem t_808476 : sub13 808476 := by unfold sub13; decide +kernel
private theorem t_336084 : sub13 336084 := by unfold sub13; decide +kernel
private theorem t_690378 : sub13 690378 := by unfold sub13; decide +kernel
private theorem t_419190 : sub13 419190 := by unfold sub13; decide +kernel
private theorem t_773484 : sub13 773484 := by unfold sub13; decide +kernel
private theorem t_182994 : sub13 182994 := by unfold sub13; decide +kernel
private theorem t_891582 : sub13 891582 := by unfold sub13; decide +kernel
private theorem t_222360 : sub13 222360 := by unfold sub13; decide +kernel
private theorem t_930948 : sub13 930948 := by unfold sub13; decide +kernel
private theorem t_340458 : sub13 340458 := by unfold sub13; decide +kernel
private theorem t_694752 : sub13 694752 := by unfold sub13; decide +kernel
private theorem t_38652 : sub13 38652 := by unfold sub13; decide +kernel
private theorem t_392946 : sub13 392946 := by unfold sub13; decide +kernel
private theorem t_511044 : sub13 511044 := by unfold sub13; decide +kernel
private theorem t_865338 : sub13 865338 := by unfold sub13; decide +kernel
private theorem t_589776 : sub13 589776 := by unfold sub13; decide +kernel
private theorem t_944070 : sub13 944070 := by unfold sub13; decide +kernel
private theorem t_353580 : sub13 353580 := by unfold sub13; decide +kernel
private theorem t_1062168 : sub13 1062168 := by unfold sub13; decide +kernel
private def R_744 : List ℕ := [41568, 750156, 277764, 632058, 80934, 789522, 199032, 553326, 28446, 382740, 618936, 973230, 107178, 461472, 579570, 933864, 164040, 872628, 282138, 636432, 85308, 793896, 321504, 675798, 492090, 846384, 255894, 964482, 452724, 807018, 334626, 1043214, 8034, 716622, 126132, 480426, 165498, 519792, 637890, 992184, 178620, 887208, 296718, 651012, 99888, 808476, 336084, 690378, 419190, 773484, 182994, 891582, 222360, 930948, 340458, 694752, 38652, 392946, 511044, 865338, 589776, 944070, 353580, 1062168]
private theorem lift_744 : treeOk (fun r _ => decide (r ∈ R_744)) 6 2187 1458 s7 744 (powTwoMod M 11 744) = true := by unfold R_744; decide +kernel
private theorem all_744 : ∀ r ∈ R_744, sub13 r := (mem_cons_ok t_41568 (mem_cons_ok t_750156 (mem_cons_ok t_277764 (mem_cons_ok t_632058 (mem_cons_ok t_80934 (mem_cons_ok t_789522 (mem_cons_ok t_199032 (mem_cons_ok t_553326 (mem_cons_ok t_28446 (mem_cons_ok t_382740 (mem_cons_ok t_618936 (mem_cons_ok t_973230 (mem_cons_ok t_107178 (mem_cons_ok t_461472 (mem_cons_ok t_579570 (mem_cons_ok t_933864 (mem_cons_ok t_164040 (mem_cons_ok t_872628 (mem_cons_ok t_282138 (mem_cons_ok t_636432 (mem_cons_ok t_85308 (mem_cons_ok t_793896 (mem_cons_ok t_321504 (mem_cons_ok t_675798 (mem_cons_ok t_492090 (mem_cons_ok t_846384 (mem_cons_ok t_255894 (mem_cons_ok t_964482 (mem_cons_ok t_452724 (mem_cons_ok t_807018 (mem_cons_ok t_334626 (mem_cons_ok t_1043214 (mem_cons_ok t_8034 (mem_cons_ok t_716622 (mem_cons_ok t_126132 (mem_cons_ok t_480426 (mem_cons_ok t_165498 (mem_cons_ok t_519792 (mem_cons_ok t_637890 (mem_cons_ok t_992184 (mem_cons_ok t_178620 (mem_cons_ok t_887208 (mem_cons_ok t_296718 (mem_cons_ok t_651012 (mem_cons_ok t_99888 (mem_cons_ok t_808476 (mem_cons_ok t_336084 (mem_cons_ok t_690378 (mem_cons_ok t_419190 (mem_cons_ok t_773484 (mem_cons_ok t_182994 (mem_cons_ok t_891582 (mem_cons_ok t_222360 (mem_cons_ok t_930948 (mem_cons_ok t_340458 (mem_cons_ok t_694752 (mem_cons_ok t_38652 (mem_cons_ok t_392946 (mem_cons_ok t_511044 (mem_cons_ok t_865338 (mem_cons_ok t_589776 (mem_cons_ok t_944070 (mem_cons_ok t_353580 (mem_cons_ok t_1062168 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_14352 : sub13 14352 := by unfold sub13; decide +kernel
private theorem t_368646 : sub13 368646 := by unfold sub13; decide +kernel
private theorem t_486744 : sub13 486744 := by unfold sub13; decide +kernel
private theorem t_841038 : sub13 841038 := by unfold sub13; decide +kernel
private theorem t_565476 : sub13 565476 := by unfold sub13; decide +kernel
private theorem t_919770 : sub13 919770 := by unfold sub13; decide +kernel
private theorem t_329280 : sub13 329280 := by unfold sub13; decide +kernel
private theorem t_1037868 : sub13 1037868 := by unfold sub13; decide +kernel
private theorem t_27474 : sub13 27474 := by unfold sub13; decide +kernel
private theorem t_736062 : sub13 736062 := by unfold sub13; decide +kernel
private theorem t_145572 : sub13 145572 := by unfold sub13; decide +kernel
private theorem t_499866 : sub13 499866 := by unfold sub13; decide +kernel
private theorem t_184938 : sub13 184938 := by unfold sub13; decide +kernel
private theorem t_539232 : sub13 539232 := by unfold sub13; decide +kernel
private theorem t_657330 : sub13 657330 := by unfold sub13; decide +kernel
private theorem t_1011624 : sub13 1011624 := by unfold sub13; decide +kernel
private theorem t_359898 : sub13 359898 := by unfold sub13; decide +kernel
private theorem t_714192 : sub13 714192 := by unfold sub13; decide +kernel
private theorem t_241800 : sub13 241800 := by unfold sub13; decide +kernel
private theorem t_950388 : sub13 950388 := by unfold sub13; decide +kernel
private theorem t_438630 : sub13 438630 := by unfold sub13; decide +kernel
private theorem t_792924 : sub13 792924 := by unfold sub13; decide +kernel
private theorem t_202434 : sub13 202434 := by unfold sub13; decide +kernel
private theorem t_911022 : sub13 911022 := by unfold sub13; decide +kernel
private theorem t_31848 : sub13 31848 := by unfold sub13; decide +kernel
private theorem t_740436 : sub13 740436 := by unfold sub13; decide +kernel
private theorem t_268044 : sub13 268044 := by unfold sub13; decide +kernel
private theorem t_622338 : sub13 622338 := by unfold sub13; decide +kernel
private theorem t_71214 : sub13 71214 := by unfold sub13; decide +kernel
private theorem t_779802 : sub13 779802 := by unfold sub13; decide +kernel
private theorem t_189312 : sub13 189312 := by unfold sub13; decide +kernel
private theorem t_543606 : sub13 543606 := by unfold sub13; decide +kernel
private theorem t_126618 : sub13 126618 := by unfold sub13; decide +kernel
private theorem t_480912 : sub13 480912 := by unfold sub13; decide +kernel
private theorem t_599010 : sub13 599010 := by unfold sub13; decide +kernel
private theorem t_953304 : sub13 953304 := by unfold sub13; decide +kernel
private theorem t_47886 : sub13 47886 := by unfold sub13; decide +kernel
private theorem t_402180 : sub13 402180 := by unfold sub13; decide +kernel
private theorem t_638376 : sub13 638376 := by unfold sub13; decide +kernel
private theorem t_992670 : sub13 992670 := by unfold sub13; decide +kernel
private theorem t_428424 : sub13 428424 := by unfold sub13; decide +kernel
private theorem t_782718 : sub13 782718 := by unfold sub13; decide +kernel
private theorem t_310326 : sub13 310326 := by unfold sub13; decide +kernel
private theorem t_1018914 : sub13 1018914 := by unfold sub13; decide +kernel
private theorem t_467790 : sub13 467790 := by unfold sub13; decide +kernel
private theorem t_822084 : sub13 822084 := by unfold sub13; decide +kernel
private theorem t_231594 : sub13 231594 := by unfold sub13; decide +kernel
private theorem t_940182 : sub13 940182 := by unfold sub13; decide +kernel
private theorem t_12894 : sub13 12894 := by unfold sub13; decide +kernel
private theorem t_721482 : sub13 721482 := by unfold sub13; decide +kernel
private theorem t_130992 : sub13 130992 := by unfold sub13; decide +kernel
private theorem t_485286 : sub13 485286 := by unfold sub13; decide +kernel
private theorem t_170358 : sub13 170358 := by unfold sub13; decide +kernel
private theorem t_524652 : sub13 524652 := by unfold sub13; decide +kernel
private theorem t_642750 : sub13 642750 := by unfold sub13; decide +kernel
private theorem t_997044 : sub13 997044 := by unfold sub13; decide +kernel
private theorem t_183480 : sub13 183480 := by unfold sub13; decide +kernel
private theorem t_892068 : sub13 892068 := by unfold sub13; decide +kernel
private theorem t_301578 : sub13 301578 := by unfold sub13; decide +kernel
private theorem t_655872 : sub13 655872 := by unfold sub13; decide +kernel
private theorem t_104748 : sub13 104748 := by unfold sub13; decide +kernel
private theorem t_813336 : sub13 813336 := by unfold sub13; decide +kernel
private theorem t_340944 : sub13 340944 := by unfold sub13; decide +kernel
private theorem t_695238 : sub13 695238 := by unfold sub13; decide +kernel
private def R_1230 : List ℕ := [14352, 368646, 486744, 841038, 565476, 919770, 329280, 1037868, 27474, 736062, 145572, 499866, 184938, 539232, 657330, 1011624, 359898, 714192, 241800, 950388, 438630, 792924, 202434, 911022, 31848, 740436, 268044, 622338, 71214, 779802, 189312, 543606, 126618, 480912, 599010, 953304, 47886, 402180, 638376, 992670, 428424, 782718, 310326, 1018914, 467790, 822084, 231594, 940182, 12894, 721482, 130992, 485286, 170358, 524652, 642750, 997044, 183480, 892068, 301578, 655872, 104748, 813336, 340944, 695238]
private theorem lift_1230 : treeOk (fun r _ => decide (r ∈ R_1230)) 6 2187 1458 s7 1230 (powTwoMod M 11 1230) = true := by unfold R_1230; decide +kernel
private theorem all_1230 : ∀ r ∈ R_1230, sub13 r := (mem_cons_ok t_14352 (mem_cons_ok t_368646 (mem_cons_ok t_486744 (mem_cons_ok t_841038 (mem_cons_ok t_565476 (mem_cons_ok t_919770 (mem_cons_ok t_329280 (mem_cons_ok t_1037868 (mem_cons_ok t_27474 (mem_cons_ok t_736062 (mem_cons_ok t_145572 (mem_cons_ok t_499866 (mem_cons_ok t_184938 (mem_cons_ok t_539232 (mem_cons_ok t_657330 (mem_cons_ok t_1011624 (mem_cons_ok t_359898 (mem_cons_ok t_714192 (mem_cons_ok t_241800 (mem_cons_ok t_950388 (mem_cons_ok t_438630 (mem_cons_ok t_792924 (mem_cons_ok t_202434 (mem_cons_ok t_911022 (mem_cons_ok t_31848 (mem_cons_ok t_740436 (mem_cons_ok t_268044 (mem_cons_ok t_622338 (mem_cons_ok t_71214 (mem_cons_ok t_779802 (mem_cons_ok t_189312 (mem_cons_ok t_543606 (mem_cons_ok t_126618 (mem_cons_ok t_480912 (mem_cons_ok t_599010 (mem_cons_ok t_953304 (mem_cons_ok t_47886 (mem_cons_ok t_402180 (mem_cons_ok t_638376 (mem_cons_ok t_992670 (mem_cons_ok t_428424 (mem_cons_ok t_782718 (mem_cons_ok t_310326 (mem_cons_ok t_1018914 (mem_cons_ok t_467790 (mem_cons_ok t_822084 (mem_cons_ok t_231594 (mem_cons_ok t_940182 (mem_cons_ok t_12894 (mem_cons_ok t_721482 (mem_cons_ok t_130992 (mem_cons_ok t_485286 (mem_cons_ok t_170358 (mem_cons_ok t_524652 (mem_cons_ok t_642750 (mem_cons_ok t_997044 (mem_cons_ok t_183480 (mem_cons_ok t_892068 (mem_cons_ok t_301578 (mem_cons_ok t_655872 (mem_cons_ok t_104748 (mem_cons_ok t_813336 (mem_cons_ok t_340944 (mem_cons_ok t_695238 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_1878 : sub13 1878 := by unfold sub13; decide +kernel
private theorem t_356172 : sub13 356172 := by unfold sub13; decide +kernel
private theorem t_474270 : sub13 474270 := by unfold sub13; decide +kernel
private theorem t_828564 : sub13 828564 := by unfold sub13; decide +kernel
private theorem t_513636 : sub13 513636 := by unfold sub13; decide +kernel
private theorem t_867930 : sub13 867930 := by unfold sub13; decide +kernel
private theorem t_277440 : sub13 277440 := by unfold sub13; decide +kernel
private theorem t_986028 : sub13 986028 := by unfold sub13; decide +kernel
private theorem t_172464 : sub13 172464 := by unfold sub13; decide +kernel
private theorem t_526758 : sub13 526758 := by unfold sub13; decide +kernel
private theorem t_644856 : sub13 644856 := by unfold sub13; decide +kernel
private theorem t_999150 : sub13 999150 := by unfold sub13; decide +kernel
private theorem t_93732 : sub13 93732 := by unfold sub13; decide +kernel
private theorem t_448026 : sub13 448026 := by unfold sub13; decide +kernel
private theorem t_684222 : sub13 684222 := by unfold sub13; decide +kernel
private theorem t_1038516 : sub13 1038516 := by unfold sub13; decide +kernel
private theorem t_63114 : sub13 63114 := by unfold sub13; decide +kernel
private theorem t_771702 : sub13 771702 := by unfold sub13; decide +kernel
private theorem t_299310 : sub13 299310 := by unfold sub13; decide +kernel
private theorem t_653604 : sub13 653604 := by unfold sub13; decide +kernel
private theorem t_102480 : sub13 102480 := by unfold sub13; decide +kernel
private theorem t_811068 : sub13 811068 := by unfold sub13; decide +kernel
private theorem t_220578 : sub13 220578 := by unfold sub13; decide +kernel
private theorem t_574872 : sub13 574872 := by unfold sub13; decide +kernel
private theorem t_391164 : sub13 391164 := by unfold sub13; decide +kernel
private theorem t_745458 : sub13 745458 := by unfold sub13; decide +kernel
private theorem t_273066 : sub13 273066 := by unfold sub13; decide +kernel
private theorem t_981654 : sub13 981654 := by unfold sub13; decide +kernel
private theorem t_469896 : sub13 469896 := by unfold sub13; decide +kernel
private theorem t_824190 : sub13 824190 := by unfold sub13; decide +kernel
private theorem t_233700 : sub13 233700 := by unfold sub13; decide +kernel
private theorem t_942288 : sub13 942288 := by unfold sub13; decide +kernel
private theorem t_3336 : sub13 3336 := by unfold sub13; decide +kernel
private theorem t_357630 : sub13 357630 := by unfold sub13; decide +kernel
private theorem t_475728 : sub13 475728 := by unfold sub13; decide +kernel
private theorem t_830022 : sub13 830022 := by unfold sub13; decide +kernel
private theorem t_554460 : sub13 554460 := by unfold sub13; decide +kernel
private theorem t_908754 : sub13 908754 := by unfold sub13; decide +kernel
private theorem t_318264 : sub13 318264 := by unfold sub13; decide +kernel
private theorem t_1026852 : sub13 1026852 := by unfold sub13; decide +kernel
private theorem t_16458 : sub13 16458 := by unfold sub13; decide +kernel
private theorem t_725046 : sub13 725046 := by unfold sub13; decide +kernel
private theorem t_134556 : sub13 134556 := by unfold sub13; decide +kernel
private theorem t_488850 : sub13 488850 := by unfold sub13; decide +kernel
private theorem t_173922 : sub13 173922 := by unfold sub13; decide +kernel
private theorem t_528216 : sub13 528216 := by unfold sub13; decide +kernel
private theorem t_646314 : sub13 646314 := by unfold sub13; decide +kernel
private theorem t_1000608 : sub13 1000608 := by unfold sub13; decide +kernel
private theorem t_20832 : sub13 20832 := by unfold sub13; decide +kernel
private theorem t_729420 : sub13 729420 := by unfold sub13; decide +kernel
private theorem t_257028 : sub13 257028 := by unfold sub13; decide +kernel
private theorem t_611322 : sub13 611322 := by unfold sub13; decide +kernel
private theorem t_60198 : sub13 60198 := by unfold sub13; decide +kernel
private theorem t_768786 : sub13 768786 := by unfold sub13; decide +kernel
private theorem t_178296 : sub13 178296 := by unfold sub13; decide +kernel
private theorem t_532590 : sub13 532590 := by unfold sub13; decide +kernel
private theorem t_427614 : sub13 427614 := by unfold sub13; decide +kernel
private theorem t_781908 : sub13 781908 := by unfold sub13; decide +kernel
private theorem t_191418 : sub13 191418 := by unfold sub13; decide +kernel
private theorem t_900006 : sub13 900006 := by unfold sub13; decide +kernel
private theorem t_230784 : sub13 230784 := by unfold sub13; decide +kernel
private theorem t_939372 : sub13 939372 := by unfold sub13; decide +kernel
private theorem t_348882 : sub13 348882 := by unfold sub13; decide +kernel
private theorem t_703176 : sub13 703176 := by unfold sub13; decide +kernel
private def R_420 : List ℕ := [1878, 356172, 474270, 828564, 513636, 867930, 277440, 986028, 172464, 526758, 644856, 999150, 93732, 448026, 684222, 1038516, 63114, 771702, 299310, 653604, 102480, 811068, 220578, 574872, 391164, 745458, 273066, 981654, 469896, 824190, 233700, 942288, 3336, 357630, 475728, 830022, 554460, 908754, 318264, 1026852, 16458, 725046, 134556, 488850, 173922, 528216, 646314, 1000608, 20832, 729420, 257028, 611322, 60198, 768786, 178296, 532590, 427614, 781908, 191418, 900006, 230784, 939372, 348882, 703176]
private theorem lift_420 : treeOk (fun r _ => decide (r ∈ R_420)) 6 2187 1458 s7 420 (powTwoMod M 11 420) = true := by unfold R_420; decide +kernel
private theorem all_420 : ∀ r ∈ R_420, sub13 r := (mem_cons_ok t_1878 (mem_cons_ok t_356172 (mem_cons_ok t_474270 (mem_cons_ok t_828564 (mem_cons_ok t_513636 (mem_cons_ok t_867930 (mem_cons_ok t_277440 (mem_cons_ok t_986028 (mem_cons_ok t_172464 (mem_cons_ok t_526758 (mem_cons_ok t_644856 (mem_cons_ok t_999150 (mem_cons_ok t_93732 (mem_cons_ok t_448026 (mem_cons_ok t_684222 (mem_cons_ok t_1038516 (mem_cons_ok t_63114 (mem_cons_ok t_771702 (mem_cons_ok t_299310 (mem_cons_ok t_653604 (mem_cons_ok t_102480 (mem_cons_ok t_811068 (mem_cons_ok t_220578 (mem_cons_ok t_574872 (mem_cons_ok t_391164 (mem_cons_ok t_745458 (mem_cons_ok t_273066 (mem_cons_ok t_981654 (mem_cons_ok t_469896 (mem_cons_ok t_824190 (mem_cons_ok t_233700 (mem_cons_ok t_942288 (mem_cons_ok t_3336 (mem_cons_ok t_357630 (mem_cons_ok t_475728 (mem_cons_ok t_830022 (mem_cons_ok t_554460 (mem_cons_ok t_908754 (mem_cons_ok t_318264 (mem_cons_ok t_1026852 (mem_cons_ok t_16458 (mem_cons_ok t_725046 (mem_cons_ok t_134556 (mem_cons_ok t_488850 (mem_cons_ok t_173922 (mem_cons_ok t_528216 (mem_cons_ok t_646314 (mem_cons_ok t_1000608 (mem_cons_ok t_20832 (mem_cons_ok t_729420 (mem_cons_ok t_257028 (mem_cons_ok t_611322 (mem_cons_ok t_60198 (mem_cons_ok t_768786 (mem_cons_ok t_178296 (mem_cons_ok t_532590 (mem_cons_ok t_427614 (mem_cons_ok t_781908 (mem_cons_ok t_191418 (mem_cons_ok t_900006 (mem_cons_ok t_230784 (mem_cons_ok t_939372 (mem_cons_ok t_348882 (mem_cons_ok t_703176 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_171978 : sub13 171978 := by unfold sub13; decide +kernel
private theorem t_880566 : sub13 880566 := by unfold sub13; decide +kernel
private theorem t_290076 : sub13 290076 := by unfold sub13; decide +kernel
private theorem t_644370 : sub13 644370 := by unfold sub13; decide +kernel
private theorem t_93246 : sub13 93246 := by unfold sub13; decide +kernel
private theorem t_801834 : sub13 801834 := by unfold sub13; decide +kernel
private theorem t_329442 : sub13 329442 := by unfold sub13; decide +kernel
private theorem t_683736 : sub13 683736 := by unfold sub13; decide +kernel
private theorem t_500028 : sub13 500028 := by unfold sub13; decide +kernel
private theorem t_854322 : sub13 854322 := by unfold sub13; decide +kernel
private theorem t_263832 : sub13 263832 := by unfold sub13; decide +kernel
private theorem t_972420 : sub13 972420 := by unfold sub13; decide +kernel
private theorem t_460662 : sub13 460662 := by unfold sub13; decide +kernel
private theorem t_814956 : sub13 814956 := by unfold sub13; decide +kernel
private theorem t_342564 : sub13 342564 := by unfold sub13; decide +kernel
private theorem t_1051152 : sub13 1051152 := by unfold sub13; decide +kernel
private theorem t_49506 : sub13 49506 := by unfold sub13; decide +kernel
private theorem t_758094 : sub13 758094 := by unfold sub13; decide +kernel
private theorem t_285702 : sub13 285702 := by unfold sub13; decide +kernel
private theorem t_639996 : sub13 639996 := by unfold sub13; decide +kernel
private theorem t_88872 : sub13 88872 := by unfold sub13; decide +kernel
private theorem t_797460 : sub13 797460 := by unfold sub13; decide +kernel
private theorem t_206970 : sub13 206970 := by unfold sub13; decide +kernel
private theorem t_561264 : sub13 561264 := by unfold sub13; decide +kernel
private theorem t_36384 : sub13 36384 := by unfold sub13; decide +kernel
private theorem t_390678 : sub13 390678 := by unfold sub13; decide +kernel
private theorem t_626874 : sub13 626874 := by unfold sub13; decide +kernel
private theorem t_981168 : sub13 981168 := by unfold sub13; decide +kernel
private theorem t_115116 : sub13 115116 := by unfold sub13; decide +kernel
private theorem t_469410 : sub13 469410 := by unfold sub13; decide +kernel
private theorem t_587508 : sub13 587508 := by unfold sub13; decide +kernel
private theorem t_941802 : sub13 941802 := by unfold sub13; decide +kernel
private theorem t_371724 : sub13 371724 := by unfold sub13; decide +kernel
private theorem t_726018 : sub13 726018 := by unfold sub13; decide +kernel
private theorem t_135528 : sub13 135528 := by unfold sub13; decide +kernel
private theorem t_844116 : sub13 844116 := by unfold sub13; decide +kernel
private theorem t_214260 : sub13 214260 := by unfold sub13; decide +kernel
private theorem t_922848 : sub13 922848 := by unfold sub13; decide +kernel
private theorem t_332358 : sub13 332358 := by unfold sub13; decide +kernel
private theorem t_686652 : sub13 686652 := by unfold sub13; decide +kernel
private theorem t_30552 : sub13 30552 := by unfold sub13; decide +kernel
private theorem t_384846 : sub13 384846 := by unfold sub13; decide +kernel
private theorem t_502944 : sub13 502944 := by unfold sub13; decide +kernel
private theorem t_857238 : sub13 857238 := by unfold sub13; decide +kernel
private theorem t_542310 : sub13 542310 := by unfold sub13; decide +kernel
private theorem t_896604 : sub13 896604 := by unfold sub13; decide +kernel
private theorem t_306114 : sub13 306114 := by unfold sub13; decide +kernel
private theorem t_1014702 : sub13 1014702 := by unfold sub13; decide +kernel
private theorem t_8682 : sub13 8682 := by unfold sub13; decide +kernel
private theorem t_717270 : sub13 717270 := by unfold sub13; decide +kernel
private theorem t_244878 : sub13 244878 := by unfold sub13; decide +kernel
private theorem t_599172 : sub13 599172 := by unfold sub13; decide +kernel
private theorem t_87414 : sub13 87414 := by unfold sub13; decide +kernel
private theorem t_796002 : sub13 796002 := by unfold sub13; decide +kernel
private theorem t_205512 : sub13 205512 := by unfold sub13; decide +kernel
private theorem t_559806 : sub13 559806 := by unfold sub13; decide +kernel
private theorem t_34926 : sub13 34926 := by unfold sub13; decide +kernel
private theorem t_389220 : sub13 389220 := by unfold sub13; decide +kernel
private theorem t_625416 : sub13 625416 := by unfold sub13; decide +kernel
private theorem t_979710 : sub13 979710 := by unfold sub13; decide +kernel
private theorem t_74292 : sub13 74292 := by unfold sub13; decide +kernel
private theorem t_428586 : sub13 428586 := by unfold sub13; decide +kernel
private theorem t_546684 : sub13 546684 := by unfold sub13; decide +kernel
private theorem t_900978 : sub13 900978 := by unfold sub13; decide +kernel
private def R_1392 : List ℕ := [171978, 880566, 290076, 644370, 93246, 801834, 329442, 683736, 500028, 854322, 263832, 972420, 460662, 814956, 342564, 1051152, 49506, 758094, 285702, 639996, 88872, 797460, 206970, 561264, 36384, 390678, 626874, 981168, 115116, 469410, 587508, 941802, 371724, 726018, 135528, 844116, 214260, 922848, 332358, 686652, 30552, 384846, 502944, 857238, 542310, 896604, 306114, 1014702, 8682, 717270, 244878, 599172, 87414, 796002, 205512, 559806, 34926, 389220, 625416, 979710, 74292, 428586, 546684, 900978]
private theorem lift_1392 : treeOk (fun r _ => decide (r ∈ R_1392)) 6 2187 1458 s7 1392 (powTwoMod M 11 1392) = true := by unfold R_1392; decide +kernel
private theorem all_1392 : ∀ r ∈ R_1392, sub13 r := (mem_cons_ok t_171978 (mem_cons_ok t_880566 (mem_cons_ok t_290076 (mem_cons_ok t_644370 (mem_cons_ok t_93246 (mem_cons_ok t_801834 (mem_cons_ok t_329442 (mem_cons_ok t_683736 (mem_cons_ok t_500028 (mem_cons_ok t_854322 (mem_cons_ok t_263832 (mem_cons_ok t_972420 (mem_cons_ok t_460662 (mem_cons_ok t_814956 (mem_cons_ok t_342564 (mem_cons_ok t_1051152 (mem_cons_ok t_49506 (mem_cons_ok t_758094 (mem_cons_ok t_285702 (mem_cons_ok t_639996 (mem_cons_ok t_88872 (mem_cons_ok t_797460 (mem_cons_ok t_206970 (mem_cons_ok t_561264 (mem_cons_ok t_36384 (mem_cons_ok t_390678 (mem_cons_ok t_626874 (mem_cons_ok t_981168 (mem_cons_ok t_115116 (mem_cons_ok t_469410 (mem_cons_ok t_587508 (mem_cons_ok t_941802 (mem_cons_ok t_371724 (mem_cons_ok t_726018 (mem_cons_ok t_135528 (mem_cons_ok t_844116 (mem_cons_ok t_214260 (mem_cons_ok t_922848 (mem_cons_ok t_332358 (mem_cons_ok t_686652 (mem_cons_ok t_30552 (mem_cons_ok t_384846 (mem_cons_ok t_502944 (mem_cons_ok t_857238 (mem_cons_ok t_542310 (mem_cons_ok t_896604 (mem_cons_ok t_306114 (mem_cons_ok t_1014702 (mem_cons_ok t_8682 (mem_cons_ok t_717270 (mem_cons_ok t_244878 (mem_cons_ok t_599172 (mem_cons_ok t_87414 (mem_cons_ok t_796002 (mem_cons_ok t_205512 (mem_cons_ok t_559806 (mem_cons_ok t_34926 (mem_cons_ok t_389220 (mem_cons_ok t_625416 (mem_cons_ok t_979710 (mem_cons_ok t_74292 (mem_cons_ok t_428586 (mem_cons_ok t_546684 (mem_cons_ok t_900978 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39492 : sub13 39492 := by unfold sub13; decide +kernel
private theorem t_393786 : sub13 393786 := by unfold sub13; decide +kernel
private theorem t_629982 : sub13 629982 := by unfold sub13; decide +kernel
private theorem t_984276 : sub13 984276 := by unfold sub13; decide +kernel
private theorem t_433152 : sub13 433152 := by unfold sub13; decide +kernel
private theorem t_787446 : sub13 787446 := by unfold sub13; decide +kernel
private theorem t_196956 : sub13 196956 := by unfold sub13; decide +kernel
private theorem t_905544 : sub13 905544 := by unfold sub13; decide +kernel
private theorem t_13248 : sub13 13248 := by unfold sub13; decide +kernel
private theorem t_367542 : sub13 367542 := by unfold sub13; decide +kernel
private theorem t_485640 : sub13 485640 := by unfold sub13; decide +kernel
private theorem t_839934 : sub13 839934 := by unfold sub13; decide +kernel
private theorem t_210078 : sub13 210078 := by unfold sub13; decide +kernel
private theorem t_564372 : sub13 564372 := by unfold sub13; decide +kernel
private theorem t_682470 : sub13 682470 := by unfold sub13; decide +kernel
private theorem t_1036764 : sub13 1036764 := by unfold sub13; decide +kernel
private theorem t_61362 : sub13 61362 := by unfold sub13; decide +kernel
private theorem t_769950 : sub13 769950 := by unfold sub13; decide +kernel
private theorem t_179460 : sub13 179460 := by unfold sub13; decide +kernel
private theorem t_533754 : sub13 533754 := by unfold sub13; decide +kernel
private theorem t_573120 : sub13 573120 := by unfold sub13; decide +kernel
private theorem t_927414 : sub13 927414 := by unfold sub13; decide +kernel
private theorem t_336924 : sub13 336924 := by unfold sub13; decide +kernel
private theorem t_1045512 : sub13 1045512 := by unfold sub13; decide +kernel
private theorem t_153216 : sub13 153216 := by unfold sub13; decide +kernel
private theorem t_507510 : sub13 507510 := by unfold sub13; decide +kernel
private theorem t_625608 : sub13 625608 := by unfold sub13; decide +kernel
private theorem t_979902 : sub13 979902 := by unfold sub13; decide +kernel
private theorem t_113850 : sub13 113850 := by unfold sub13; decide +kernel
private theorem t_822438 : sub13 822438 := by unfold sub13; decide +kernel
private theorem t_350046 : sub13 350046 := by unfold sub13; decide +kernel
private theorem t_704340 : sub13 704340 := by unfold sub13; decide +kernel
private theorem t_14706 : sub13 14706 := by unfold sub13; decide +kernel
private theorem t_723294 : sub13 723294 := by unfold sub13; decide +kernel
private theorem t_132804 : sub13 132804 := by unfold sub13; decide +kernel
private theorem t_487098 : sub13 487098 := by unfold sub13; decide +kernel
private theorem t_526464 : sub13 526464 := by unfold sub13; decide +kernel
private theorem t_880758 : sub13 880758 := by unfold sub13; decide +kernel
private theorem t_290268 : sub13 290268 := by unfold sub13; decide +kernel
private theorem t_998856 : sub13 998856 := by unfold sub13; decide +kernel
private theorem t_67194 : sub13 67194 := by unfold sub13; decide +kernel
private theorem t_775782 : sub13 775782 := by unfold sub13; decide +kernel
private theorem t_303390 : sub13 303390 := by unfold sub13; decide +kernel
private theorem t_657684 : sub13 657684 := by unfold sub13; decide +kernel
private theorem t_106560 : sub13 106560 := by unfold sub13; decide +kernel
private theorem t_460854 : sub13 460854 := by unfold sub13; decide +kernel
private theorem t_578952 : sub13 578952 := by unfold sub13; decide +kernel
private theorem t_933246 : sub13 933246 := by unfold sub13; decide +kernel
private theorem t_163422 : sub13 163422 := by unfold sub13; decide +kernel
private theorem t_517716 : sub13 517716 := by unfold sub13; decide +kernel
private theorem t_635814 : sub13 635814 := by unfold sub13; decide +kernel
private theorem t_990108 : sub13 990108 := by unfold sub13; decide +kernel
private theorem t_438984 : sub13 438984 := by unfold sub13; decide +kernel
private theorem t_793278 : sub13 793278 := by unfold sub13; decide +kernel
private theorem t_320886 : sub13 320886 := by unfold sub13; decide +kernel
private theorem t_1029474 : sub13 1029474 := by unfold sub13; decide +kernel
private theorem t_386496 : sub13 386496 := by unfold sub13; decide +kernel
private theorem t_740790 : sub13 740790 := by unfold sub13; decide +kernel
private theorem t_150300 : sub13 150300 := by unfold sub13; decide +kernel
private theorem t_858888 : sub13 858888 := by unfold sub13; decide +kernel
private theorem t_583326 : sub13 583326 := by unfold sub13; decide +kernel
private theorem t_937620 : sub13 937620 := by unfold sub13; decide +kernel
private theorem t_347130 : sub13 347130 := by unfold sub13; decide +kernel
private theorem t_1055718 : sub13 1055718 := by unfold sub13; decide +kernel
private def R_126 : List ℕ := [39492, 393786, 629982, 984276, 433152, 787446, 196956, 905544, 13248, 367542, 485640, 839934, 210078, 564372, 682470, 1036764, 61362, 769950, 179460, 533754, 573120, 927414, 336924, 1045512, 153216, 507510, 625608, 979902, 113850, 822438, 350046, 704340, 14706, 723294, 132804, 487098, 526464, 880758, 290268, 998856, 67194, 775782, 303390, 657684, 106560, 460854, 578952, 933246, 163422, 517716, 635814, 990108, 438984, 793278, 320886, 1029474, 386496, 740790, 150300, 858888, 583326, 937620, 347130, 1055718]
private theorem lift_126 : treeOk (fun r _ => decide (r ∈ R_126)) 6 2187 1458 s7 126 (powTwoMod M 11 126) = true := by unfold R_126; decide +kernel
private theorem all_126 : ∀ r ∈ R_126, sub13 r := (mem_cons_ok t_39492 (mem_cons_ok t_393786 (mem_cons_ok t_629982 (mem_cons_ok t_984276 (mem_cons_ok t_433152 (mem_cons_ok t_787446 (mem_cons_ok t_196956 (mem_cons_ok t_905544 (mem_cons_ok t_13248 (mem_cons_ok t_367542 (mem_cons_ok t_485640 (mem_cons_ok t_839934 (mem_cons_ok t_210078 (mem_cons_ok t_564372 (mem_cons_ok t_682470 (mem_cons_ok t_1036764 (mem_cons_ok t_61362 (mem_cons_ok t_769950 (mem_cons_ok t_179460 (mem_cons_ok t_533754 (mem_cons_ok t_573120 (mem_cons_ok t_927414 (mem_cons_ok t_336924 (mem_cons_ok t_1045512 (mem_cons_ok t_153216 (mem_cons_ok t_507510 (mem_cons_ok t_625608 (mem_cons_ok t_979902 (mem_cons_ok t_113850 (mem_cons_ok t_822438 (mem_cons_ok t_350046 (mem_cons_ok t_704340 (mem_cons_ok t_14706 (mem_cons_ok t_723294 (mem_cons_ok t_132804 (mem_cons_ok t_487098 (mem_cons_ok t_526464 (mem_cons_ok t_880758 (mem_cons_ok t_290268 (mem_cons_ok t_998856 (mem_cons_ok t_67194 (mem_cons_ok t_775782 (mem_cons_ok t_303390 (mem_cons_ok t_657684 (mem_cons_ok t_106560 (mem_cons_ok t_460854 (mem_cons_ok t_578952 (mem_cons_ok t_933246 (mem_cons_ok t_163422 (mem_cons_ok t_517716 (mem_cons_ok t_635814 (mem_cons_ok t_990108 (mem_cons_ok t_438984 (mem_cons_ok t_793278 (mem_cons_ok t_320886 (mem_cons_ok t_1029474 (mem_cons_ok t_386496 (mem_cons_ok t_740790 (mem_cons_ok t_150300 (mem_cons_ok t_858888 (mem_cons_ok t_583326 (mem_cons_ok t_937620 (mem_cons_ok t_347130 (mem_cons_ok t_1055718 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_45810 : sub13 45810 := by unfold sub13; decide +kernel
private theorem t_400104 : sub13 400104 := by unfold sub13; decide +kernel
private theorem t_518202 : sub13 518202 := by unfold sub13; decide +kernel
private theorem t_872496 : sub13 872496 := by unfold sub13; decide +kernel
private theorem t_203274 : sub13 203274 := by unfold sub13; decide +kernel
private theorem t_911862 : sub13 911862 := by unfold sub13; decide +kernel
private theorem t_321372 : sub13 321372 := by unfold sub13; decide +kernel
private theorem t_675666 : sub13 675666 := by unfold sub13; decide +kernel
private theorem t_491958 : sub13 491958 := by unfold sub13; decide +kernel
private theorem t_846252 : sub13 846252 := by unfold sub13; decide +kernel
private theorem t_255762 : sub13 255762 := by unfold sub13; decide +kernel
private theorem t_964350 : sub13 964350 := by unfold sub13; decide +kernel
private theorem t_98298 : sub13 98298 := by unfold sub13; decide +kernel
private theorem t_452592 : sub13 452592 := by unfold sub13; decide +kernel
private theorem t_688788 : sub13 688788 := by unfold sub13; decide +kernel
private theorem t_1043082 : sub13 1043082 := by unfold sub13; decide +kernel
private theorem t_378234 : sub13 378234 := by unfold sub13; decide +kernel
private theorem t_732528 : sub13 732528 := by unfold sub13; decide +kernel
private theorem t_260136 : sub13 260136 := by unfold sub13; decide +kernel
private theorem t_968724 : sub13 968724 := by unfold sub13; decide +kernel
private theorem t_63306 : sub13 63306 := by unfold sub13; decide +kernel
private theorem t_771894 : sub13 771894 := by unfold sub13; decide +kernel
private theorem t_181404 : sub13 181404 := by unfold sub13; decide +kernel
private theorem t_535698 : sub13 535698 := by unfold sub13; decide +kernel
private theorem t_548820 : sub13 548820 := by unfold sub13; decide +kernel
private theorem t_903114 : sub13 903114 := by unfold sub13; decide +kernel
private theorem t_312624 : sub13 312624 := by unfold sub13; decide +kernel
private theorem t_1021212 : sub13 1021212 := by unfold sub13; decide +kernel
private theorem t_115794 : sub13 115794 := by unfold sub13; decide +kernel
private theorem t_824382 : sub13 824382 := by unfold sub13; decide +kernel
private theorem t_351990 : sub13 351990 := by unfold sub13; decide +kernel
private theorem t_706284 : sub13 706284 := by unfold sub13; decide +kernel
private theorem t_16650 : sub13 16650 := by unfold sub13; decide +kernel
private theorem t_725238 : sub13 725238 := by unfold sub13; decide +kernel
private theorem t_134748 : sub13 134748 := by unfold sub13; decide +kernel
private theorem t_489042 : sub13 489042 := by unfold sub13; decide +kernel
private theorem t_213480 : sub13 213480 := by unfold sub13; decide +kernel
private theorem t_922068 : sub13 922068 := by unfold sub13; decide +kernel
private theorem t_331578 : sub13 331578 := by unfold sub13; decide +kernel
private theorem t_685872 : sub13 685872 := by unfold sub13; decide +kernel
private theorem t_502164 : sub13 502164 := by unfold sub13; decide +kernel
private theorem t_856458 : sub13 856458 := by unfold sub13; decide +kernel
private theorem t_265968 : sub13 265968 := by unfold sub13; decide +kernel
private theorem t_974556 : sub13 974556 := by unfold sub13; decide +kernel
private theorem t_69138 : sub13 69138 := by unfold sub13; decide +kernel
private theorem t_777726 : sub13 777726 := by unfold sub13; decide +kernel
private theorem t_305334 : sub13 305334 := by unfold sub13; decide +kernel
private theorem t_659628 : sub13 659628 := by unfold sub13; decide +kernel
private theorem t_51642 : sub13 51642 := by unfold sub13; decide +kernel
private theorem t_405936 : sub13 405936 := by unfold sub13; decide +kernel
private theorem t_642132 : sub13 642132 := by unfold sub13; decide +kernel
private theorem t_996426 : sub13 996426 := by unfold sub13; decide +kernel
private theorem t_445302 : sub13 445302 := by unfold sub13; decide +kernel
private theorem t_799596 : sub13 799596 := by unfold sub13; decide +kernel
private theorem t_209106 : sub13 209106 := by unfold sub13; decide +kernel
private theorem t_917694 : sub13 917694 := by unfold sub13; decide +kernel
private theorem t_156618 : sub13 156618 := by unfold sub13; decide +kernel
private theorem t_865206 : sub13 865206 := by unfold sub13; decide +kernel
private theorem t_274716 : sub13 274716 := by unfold sub13; decide +kernel
private theorem t_629010 : sub13 629010 := by unfold sub13; decide +kernel
private theorem t_471546 : sub13 471546 := by unfold sub13; decide +kernel
private theorem t_825840 : sub13 825840 := by unfold sub13; decide +kernel
private theorem t_353448 : sub13 353448 := by unfold sub13; decide +kernel
private theorem t_1062036 : sub13 1062036 := by unfold sub13; decide +kernel
private def R_612 : List ℕ := [45810, 400104, 518202, 872496, 203274, 911862, 321372, 675666, 491958, 846252, 255762, 964350, 98298, 452592, 688788, 1043082, 378234, 732528, 260136, 968724, 63306, 771894, 181404, 535698, 548820, 903114, 312624, 1021212, 115794, 824382, 351990, 706284, 16650, 725238, 134748, 489042, 213480, 922068, 331578, 685872, 502164, 856458, 265968, 974556, 69138, 777726, 305334, 659628, 51642, 405936, 642132, 996426, 445302, 799596, 209106, 917694, 156618, 865206, 274716, 629010, 471546, 825840, 353448, 1062036]
private theorem lift_612 : treeOk (fun r _ => decide (r ∈ R_612)) 6 2187 1458 s7 612 (powTwoMod M 11 612) = true := by unfold R_612; decide +kernel
private theorem all_612 : ∀ r ∈ R_612, sub13 r := (mem_cons_ok t_45810 (mem_cons_ok t_400104 (mem_cons_ok t_518202 (mem_cons_ok t_872496 (mem_cons_ok t_203274 (mem_cons_ok t_911862 (mem_cons_ok t_321372 (mem_cons_ok t_675666 (mem_cons_ok t_491958 (mem_cons_ok t_846252 (mem_cons_ok t_255762 (mem_cons_ok t_964350 (mem_cons_ok t_98298 (mem_cons_ok t_452592 (mem_cons_ok t_688788 (mem_cons_ok t_1043082 (mem_cons_ok t_378234 (mem_cons_ok t_732528 (mem_cons_ok t_260136 (mem_cons_ok t_968724 (mem_cons_ok t_63306 (mem_cons_ok t_771894 (mem_cons_ok t_181404 (mem_cons_ok t_535698 (mem_cons_ok t_548820 (mem_cons_ok t_903114 (mem_cons_ok t_312624 (mem_cons_ok t_1021212 (mem_cons_ok t_115794 (mem_cons_ok t_824382 (mem_cons_ok t_351990 (mem_cons_ok t_706284 (mem_cons_ok t_16650 (mem_cons_ok t_725238 (mem_cons_ok t_134748 (mem_cons_ok t_489042 (mem_cons_ok t_213480 (mem_cons_ok t_922068 (mem_cons_ok t_331578 (mem_cons_ok t_685872 (mem_cons_ok t_502164 (mem_cons_ok t_856458 (mem_cons_ok t_265968 (mem_cons_ok t_974556 (mem_cons_ok t_69138 (mem_cons_ok t_777726 (mem_cons_ok t_305334 (mem_cons_ok t_659628 (mem_cons_ok t_51642 (mem_cons_ok t_405936 (mem_cons_ok t_642132 (mem_cons_ok t_996426 (mem_cons_ok t_445302 (mem_cons_ok t_799596 (mem_cons_ok t_209106 (mem_cons_ok t_917694 (mem_cons_ok t_156618 (mem_cons_ok t_865206 (mem_cons_ok t_274716 (mem_cons_ok t_629010 (mem_cons_ok t_471546 (mem_cons_ok t_825840 (mem_cons_ok t_353448 (mem_cons_ok t_1062036 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_355068 : sub13 355068 := by unfold sub13; decide +kernel
private theorem t_709362 : sub13 709362 := by unfold sub13; decide +kernel
private theorem t_236970 : sub13 236970 := by unfold sub13; decide +kernel
private theorem t_945558 : sub13 945558 := by unfold sub13; decide +kernel
private theorem t_79506 : sub13 79506 := by unfold sub13; decide +kernel
private theorem t_433800 : sub13 433800 := by unfold sub13; decide +kernel
private theorem t_551898 : sub13 551898 := by unfold sub13; decide +kernel
private theorem t_906192 : sub13 906192 := by unfold sub13; decide +kernel
private theorem t_499410 : sub13 499410 := by unfold sub13; decide +kernel
private theorem t_853704 : sub13 853704 := by unfold sub13; decide +kernel
private theorem t_263214 : sub13 263214 := by unfold sub13; decide +kernel
private theorem t_971802 : sub13 971802 := by unfold sub13; decide +kernel
private theorem t_66384 : sub13 66384 := by unfold sub13; decide +kernel
private theorem t_774972 : sub13 774972 := by unfold sub13; decide +kernel
private theorem t_302580 : sub13 302580 := by unfold sub13; decide +kernel
private theorem t_656874 : sub13 656874 := by unfold sub13; decide +kernel
private theorem t_48888 : sub13 48888 := by unfold sub13; decide +kernel
private theorem t_403182 : sub13 403182 := by unfold sub13; decide +kernel
private theorem t_639378 : sub13 639378 := by unfold sub13; decide +kernel
private theorem t_993672 : sub13 993672 := by unfold sub13; decide +kernel
private theorem t_442548 : sub13 442548 := by unfold sub13; decide +kernel
private theorem t_796842 : sub13 796842 := by unfold sub13; decide +kernel
private theorem t_206352 : sub13 206352 := by unfold sub13; decide +kernel
private theorem t_914940 : sub13 914940 := by unfold sub13; decide +kernel
private theorem t_22644 : sub13 22644 := by unfold sub13; decide +kernel
private theorem t_376938 : sub13 376938 := by unfold sub13; decide +kernel
private theorem t_495036 : sub13 495036 := by unfold sub13; decide +kernel
private theorem t_849330 : sub13 849330 := by unfold sub13; decide +kernel
private theorem t_219474 : sub13 219474 := by unfold sub13; decide +kernel
private theorem t_573768 : sub13 573768 := by unfold sub13; decide +kernel
private theorem t_691866 : sub13 691866 := by unfold sub13; decide +kernel
private theorem t_1046160 : sub13 1046160 := by unfold sub13; decide +kernel
private theorem t_134910 : sub13 134910 := by unfold sub13; decide +kernel
private theorem t_843498 : sub13 843498 := by unfold sub13; decide +kernel
private theorem t_253008 : sub13 253008 := by unfold sub13; decide +kernel
private theorem t_607302 : sub13 607302 := by unfold sub13; decide +kernel
private theorem t_449838 : sub13 449838 := by unfold sub13; decide +kernel
private theorem t_804132 : sub13 804132 := by unfold sub13; decide +kernel
private theorem t_331740 : sub13 331740 := by unfold sub13; decide +kernel
private theorem t_1040328 : sub13 1040328 := by unfold sub13; decide +kernel
private theorem t_29934 : sub13 29934 := by unfold sub13; decide +kernel
private theorem t_384228 : sub13 384228 := by unfold sub13; decide +kernel
private theorem t_620424 : sub13 620424 := by unfold sub13; decide +kernel
private theorem t_974718 : sub13 974718 := by unfold sub13; decide +kernel
private theorem t_423594 : sub13 423594 := by unfold sub13; decide +kernel
private theorem t_777888 : sub13 777888 := by unfold sub13; decide +kernel
private theorem t_187398 : sub13 187398 := by unfold sub13; decide +kernel
private theorem t_895986 : sub13 895986 := by unfold sub13; decide +kernel
private theorem t_480456 : sub13 480456 := by unfold sub13; decide +kernel
private theorem t_834750 : sub13 834750 := by unfold sub13; decide +kernel
private theorem t_244260 : sub13 244260 := by unfold sub13; decide +kernel
private theorem t_952848 : sub13 952848 := by unfold sub13; decide +kernel
private theorem t_47430 : sub13 47430 := by unfold sub13; decide +kernel
private theorem t_756018 : sub13 756018 := by unfold sub13; decide +kernel
private theorem t_283626 : sub13 283626 := by unfold sub13; decide +kernel
private theorem t_637920 : sub13 637920 := by unfold sub13; decide +kernel
private theorem t_191772 : sub13 191772 := by unfold sub13; decide +kernel
private theorem t_900360 : sub13 900360 := by unfold sub13; decide +kernel
private theorem t_309870 : sub13 309870 := by unfold sub13; decide +kernel
private theorem t_664164 : sub13 664164 := by unfold sub13; decide +kernel
private theorem t_113040 : sub13 113040 := by unfold sub13; decide +kernel
private theorem t_467334 : sub13 467334 := by unfold sub13; decide +kernel
private theorem t_703530 : sub13 703530 := by unfold sub13; decide +kernel
private theorem t_1057824 : sub13 1057824 := by unfold sub13; decide +kernel
private def R_774 : List ℕ := [355068, 709362, 236970, 945558, 79506, 433800, 551898, 906192, 499410, 853704, 263214, 971802, 66384, 774972, 302580, 656874, 48888, 403182, 639378, 993672, 442548, 796842, 206352, 914940, 22644, 376938, 495036, 849330, 219474, 573768, 691866, 1046160, 134910, 843498, 253008, 607302, 449838, 804132, 331740, 1040328, 29934, 384228, 620424, 974718, 423594, 777888, 187398, 895986, 480456, 834750, 244260, 952848, 47430, 756018, 283626, 637920, 191772, 900360, 309870, 664164, 113040, 467334, 703530, 1057824]
private theorem lift_774 : treeOk (fun r _ => decide (r ∈ R_774)) 6 2187 1458 s7 774 (powTwoMod M 11 774) = true := by unfold R_774; decide +kernel
private theorem all_774 : ∀ r ∈ R_774, sub13 r := (mem_cons_ok t_355068 (mem_cons_ok t_709362 (mem_cons_ok t_236970 (mem_cons_ok t_945558 (mem_cons_ok t_79506 (mem_cons_ok t_433800 (mem_cons_ok t_551898 (mem_cons_ok t_906192 (mem_cons_ok t_499410 (mem_cons_ok t_853704 (mem_cons_ok t_263214 (mem_cons_ok t_971802 (mem_cons_ok t_66384 (mem_cons_ok t_774972 (mem_cons_ok t_302580 (mem_cons_ok t_656874 (mem_cons_ok t_48888 (mem_cons_ok t_403182 (mem_cons_ok t_639378 (mem_cons_ok t_993672 (mem_cons_ok t_442548 (mem_cons_ok t_796842 (mem_cons_ok t_206352 (mem_cons_ok t_914940 (mem_cons_ok t_22644 (mem_cons_ok t_376938 (mem_cons_ok t_495036 (mem_cons_ok t_849330 (mem_cons_ok t_219474 (mem_cons_ok t_573768 (mem_cons_ok t_691866 (mem_cons_ok t_1046160 (mem_cons_ok t_134910 (mem_cons_ok t_843498 (mem_cons_ok t_253008 (mem_cons_ok t_607302 (mem_cons_ok t_449838 (mem_cons_ok t_804132 (mem_cons_ok t_331740 (mem_cons_ok t_1040328 (mem_cons_ok t_29934 (mem_cons_ok t_384228 (mem_cons_ok t_620424 (mem_cons_ok t_974718 (mem_cons_ok t_423594 (mem_cons_ok t_777888 (mem_cons_ok t_187398 (mem_cons_ok t_895986 (mem_cons_ok t_480456 (mem_cons_ok t_834750 (mem_cons_ok t_244260 (mem_cons_ok t_952848 (mem_cons_ok t_47430 (mem_cons_ok t_756018 (mem_cons_ok t_283626 (mem_cons_ok t_637920 (mem_cons_ok t_191772 (mem_cons_ok t_900360 (mem_cons_ok t_309870 (mem_cons_ok t_664164 (mem_cons_ok t_113040 (mem_cons_ok t_467334 (mem_cons_ok t_703530 (mem_cons_ok t_1057824 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_1260 : sub13 1260 := by unfold sub13; decide +kernel
private theorem t_709848 : sub13 709848 := by unfold sub13; decide +kernel
private theorem t_119358 : sub13 119358 := by unfold sub13; decide +kernel
private theorem t_473652 : sub13 473652 := by unfold sub13; decide +kernel
private theorem t_198090 : sub13 198090 := by unfold sub13; decide +kernel
private theorem t_906678 : sub13 906678 := by unfold sub13; decide +kernel
private theorem t_316188 : sub13 316188 := by unfold sub13; decide +kernel
private theorem t_670482 : sub13 670482 := by unfold sub13; decide +kernel
private theorem t_486774 : sub13 486774 := by unfold sub13; decide +kernel
private theorem t_841068 : sub13 841068 := by unfold sub13; decide +kernel
private theorem t_250578 : sub13 250578 := by unfold sub13; decide +kernel
private theorem t_959166 : sub13 959166 := by unfold sub13; decide +kernel
private theorem t_53748 : sub13 53748 := by unfold sub13; decide +kernel
private theorem t_762336 : sub13 762336 := by unfold sub13; decide +kernel
private theorem t_289944 : sub13 289944 := by unfold sub13; decide +kernel
private theorem t_644238 : sub13 644238 := by unfold sub13; decide +kernel
private theorem t_58122 : sub13 58122 := by unfold sub13; decide +kernel
private theorem t_766710 : sub13 766710 := by unfold sub13; decide +kernel
private theorem t_176220 : sub13 176220 := by unfold sub13; decide +kernel
private theorem t_530514 : sub13 530514 := by unfold sub13; decide +kernel
private theorem t_569880 : sub13 569880 := by unfold sub13; decide +kernel
private theorem t_924174 : sub13 924174 := by unfold sub13; decide +kernel
private theorem t_333684 : sub13 333684 := by unfold sub13; decide +kernel
private theorem t_1042272 : sub13 1042272 := by unfold sub13; decide +kernel
private theorem t_149976 : sub13 149976 := by unfold sub13; decide +kernel
private theorem t_504270 : sub13 504270 := by unfold sub13; decide +kernel
private theorem t_622368 : sub13 622368 := by unfold sub13; decide +kernel
private theorem t_976662 : sub13 976662 := by unfold sub13; decide +kernel
private theorem t_110610 : sub13 110610 := by unfold sub13; decide +kernel
private theorem t_819198 : sub13 819198 := by unfold sub13; decide +kernel
private theorem t_346806 : sub13 346806 := by unfold sub13; decide +kernel
private theorem t_701100 : sub13 701100 := by unfold sub13; decide +kernel
private theorem t_361386 : sub13 361386 := by unfold sub13; decide +kernel
private theorem t_715680 : sub13 715680 := by unfold sub13; decide +kernel
private theorem t_243288 : sub13 243288 := by unfold sub13; decide +kernel
private theorem t_951876 : sub13 951876 := by unfold sub13; decide +kernel
private theorem t_85824 : sub13 85824 := by unfold sub13; decide +kernel
private theorem t_440118 : sub13 440118 := by unfold sub13; decide +kernel
private theorem t_558216 : sub13 558216 := by unfold sub13; decide +kernel
private theorem t_912510 : sub13 912510 := by unfold sub13; decide +kernel
private theorem t_505728 : sub13 505728 := by unfold sub13; decide +kernel
private theorem t_860022 : sub13 860022 := by unfold sub13; decide +kernel
private theorem t_269532 : sub13 269532 := by unfold sub13; decide +kernel
private theorem t_978120 : sub13 978120 := by unfold sub13; decide +kernel
private theorem t_72702 : sub13 72702 := by unfold sub13; decide +kernel
private theorem t_781290 : sub13 781290 := by unfold sub13; decide +kernel
private theorem t_308898 : sub13 308898 := by unfold sub13; decide +kernel
private theorem t_663192 : sub13 663192 := by unfold sub13; decide +kernel
private theorem t_365760 : sub13 365760 := by unfold sub13; decide +kernel
private theorem t_720054 : sub13 720054 := by unfold sub13; decide +kernel
private theorem t_129564 : sub13 129564 := by unfold sub13; decide +kernel
private theorem t_838152 : sub13 838152 := by unfold sub13; decide +kernel
private theorem t_168930 : sub13 168930 := by unfold sub13; decide +kernel
private theorem t_523224 : sub13 523224 := by unfold sub13; decide +kernel
private theorem t_641322 : sub13 641322 := by unfold sub13; decide +kernel
private theorem t_995616 : sub13 995616 := by unfold sub13; decide +kernel
private theorem t_418248 : sub13 418248 := by unfold sub13; decide +kernel
private theorem t_772542 : sub13 772542 := by unfold sub13; decide +kernel
private theorem t_300150 : sub13 300150 := by unfold sub13; decide +kernel
private theorem t_1008738 : sub13 1008738 := by unfold sub13; decide +kernel
private theorem t_103320 : sub13 103320 := by unfold sub13; decide +kernel
private theorem t_811908 : sub13 811908 := by unfold sub13; decide +kernel
private theorem t_221418 : sub13 221418 := by unfold sub13; decide +kernel
private theorem t_575712 : sub13 575712 := by unfold sub13; decide +kernel
private def R_1260 : List ℕ := [1260, 709848, 119358, 473652, 198090, 906678, 316188, 670482, 486774, 841068, 250578, 959166, 53748, 762336, 289944, 644238, 58122, 766710, 176220, 530514, 569880, 924174, 333684, 1042272, 149976, 504270, 622368, 976662, 110610, 819198, 346806, 701100, 361386, 715680, 243288, 951876, 85824, 440118, 558216, 912510, 505728, 860022, 269532, 978120, 72702, 781290, 308898, 663192, 365760, 720054, 129564, 838152, 168930, 523224, 641322, 995616, 418248, 772542, 300150, 1008738, 103320, 811908, 221418, 575712]
private theorem lift_1260 : treeOk (fun r _ => decide (r ∈ R_1260)) 6 2187 1458 s7 1260 (powTwoMod M 11 1260) = true := by unfold R_1260; decide +kernel
private theorem all_1260 : ∀ r ∈ R_1260, sub13 r := (mem_cons_ok t_1260 (mem_cons_ok t_709848 (mem_cons_ok t_119358 (mem_cons_ok t_473652 (mem_cons_ok t_198090 (mem_cons_ok t_906678 (mem_cons_ok t_316188 (mem_cons_ok t_670482 (mem_cons_ok t_486774 (mem_cons_ok t_841068 (mem_cons_ok t_250578 (mem_cons_ok t_959166 (mem_cons_ok t_53748 (mem_cons_ok t_762336 (mem_cons_ok t_289944 (mem_cons_ok t_644238 (mem_cons_ok t_58122 (mem_cons_ok t_766710 (mem_cons_ok t_176220 (mem_cons_ok t_530514 (mem_cons_ok t_569880 (mem_cons_ok t_924174 (mem_cons_ok t_333684 (mem_cons_ok t_1042272 (mem_cons_ok t_149976 (mem_cons_ok t_504270 (mem_cons_ok t_622368 (mem_cons_ok t_976662 (mem_cons_ok t_110610 (mem_cons_ok t_819198 (mem_cons_ok t_346806 (mem_cons_ok t_701100 (mem_cons_ok t_361386 (mem_cons_ok t_715680 (mem_cons_ok t_243288 (mem_cons_ok t_951876 (mem_cons_ok t_85824 (mem_cons_ok t_440118 (mem_cons_ok t_558216 (mem_cons_ok t_912510 (mem_cons_ok t_505728 (mem_cons_ok t_860022 (mem_cons_ok t_269532 (mem_cons_ok t_978120 (mem_cons_ok t_72702 (mem_cons_ok t_781290 (mem_cons_ok t_308898 (mem_cons_ok t_663192 (mem_cons_ok t_365760 (mem_cons_ok t_720054 (mem_cons_ok t_129564 (mem_cons_ok t_838152 (mem_cons_ok t_168930 (mem_cons_ok t_523224 (mem_cons_ok t_641322 (mem_cons_ok t_995616 (mem_cons_ok t_418248 (mem_cons_ok t_772542 (mem_cons_ok t_300150 (mem_cons_ok t_1008738 (mem_cons_ok t_103320 (mem_cons_ok t_811908 (mem_cons_ok t_221418 (mem_cons_ok t_575712 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_490524 : sub13 490524 := by unfold sub13; decide +kernel
private theorem t_844818 : sub13 844818 := by unfold sub13; decide +kernel
private theorem t_254328 : sub13 254328 := by unfold sub13; decide +kernel
private theorem t_962916 : sub13 962916 := by unfold sub13; decide +kernel
private theorem t_451158 : sub13 451158 := by unfold sub13; decide +kernel
private theorem t_805452 : sub13 805452 := by unfold sub13; decide +kernel
private theorem t_333060 : sub13 333060 := by unfold sub13; decide +kernel
private theorem t_1041648 : sub13 1041648 := by unfold sub13; decide +kernel
private theorem t_149352 : sub13 149352 := by unfold sub13; decide +kernel
private theorem t_503646 : sub13 503646 := by unfold sub13; decide +kernel
private theorem t_621744 : sub13 621744 := by unfold sub13; decide +kernel
private theorem t_976038 : sub13 976038 := by unfold sub13; decide +kernel
private theorem t_70620 : sub13 70620 := by unfold sub13; decide +kernel
private theorem t_424914 : sub13 424914 := by unfold sub13; decide +kernel
private theorem t_661110 : sub13 661110 := by unfold sub13; decide +kernel
private theorem t_1015404 : sub13 1015404 := by unfold sub13; decide +kernel
private theorem t_9384 : sub13 9384 := by unfold sub13; decide +kernel
private theorem t_363678 : sub13 363678 := by unfold sub13; decide +kernel
private theorem t_481776 : sub13 481776 := by unfold sub13; decide +kernel
private theorem t_836070 : sub13 836070 := by unfold sub13; decide +kernel
private theorem t_560508 : sub13 560508 := by unfold sub13; decide +kernel
private theorem t_914802 : sub13 914802 := by unfold sub13; decide +kernel
private theorem t_324312 : sub13 324312 := by unfold sub13; decide +kernel
private theorem t_1032900 : sub13 1032900 := by unfold sub13; decide +kernel
private theorem t_389922 : sub13 389922 := by unfold sub13; decide +kernel
private theorem t_744216 : sub13 744216 := by unfold sub13; decide +kernel
private theorem t_153726 : sub13 153726 := by unfold sub13; decide +kernel
private theorem t_862314 : sub13 862314 := by unfold sub13; decide +kernel
private theorem t_193092 : sub13 193092 := by unfold sub13; decide +kernel
private theorem t_901680 : sub13 901680 := by unfold sub13; decide +kernel
private theorem t_311190 : sub13 311190 := by unfold sub13; decide +kernel
private theorem t_665484 : sub13 665484 := by unfold sub13; decide +kernel
private theorem t_172680 : sub13 172680 := by unfold sub13; decide +kernel
private theorem t_526974 : sub13 526974 := by unfold sub13; decide +kernel
private theorem t_645072 : sub13 645072 := by unfold sub13; decide +kernel
private theorem t_999366 : sub13 999366 := by unfold sub13; decide +kernel
private theorem t_93948 : sub13 93948 := by unfold sub13; decide +kernel
private theorem t_448242 : sub13 448242 := by unfold sub13; decide +kernel
private theorem t_684438 : sub13 684438 := by unfold sub13; decide +kernel
private theorem t_1038732 : sub13 1038732 := by unfold sub13; decide +kernel
private theorem t_146436 : sub13 146436 := by unfold sub13; decide +kernel
private theorem t_855024 : sub13 855024 := by unfold sub13; decide +kernel
private theorem t_264534 : sub13 264534 := by unfold sub13; decide +kernel
private theorem t_618828 : sub13 618828 := by unfold sub13; decide +kernel
private theorem t_107070 : sub13 107070 := by unfold sub13; decide +kernel
private theorem t_815658 : sub13 815658 := by unfold sub13; decide +kernel
private theorem t_343266 : sub13 343266 := by unfold sub13; decide +kernel
private theorem t_697560 : sub13 697560 := by unfold sub13; decide +kernel
private theorem t_404502 : sub13 404502 := by unfold sub13; decide +kernel
private theorem t_758796 : sub13 758796 := by unfold sub13; decide +kernel
private theorem t_286404 : sub13 286404 := by unfold sub13; decide +kernel
private theorem t_994992 : sub13 994992 := by unfold sub13; decide +kernel
private theorem t_443868 : sub13 443868 := by unfold sub13; decide +kernel
private theorem t_798162 : sub13 798162 := by unfold sub13; decide +kernel
private theorem t_207672 : sub13 207672 := by unfold sub13; decide +kernel
private theorem t_916260 : sub13 916260 := by unfold sub13; decide +kernel
private theorem t_37086 : sub13 37086 := by unfold sub13; decide +kernel
private theorem t_745674 : sub13 745674 := by unfold sub13; decide +kernel
private theorem t_273282 : sub13 273282 := by unfold sub13; decide +kernel
private theorem t_627576 : sub13 627576 := by unfold sub13; decide +kernel
private theorem t_115818 : sub13 115818 := by unfold sub13; decide +kernel
private theorem t_824406 : sub13 824406 := by unfold sub13; decide +kernel
private theorem t_233916 : sub13 233916 := by unfold sub13; decide +kernel
private theorem t_588210 : sub13 588210 := by unfold sub13; decide +kernel
private def R_636 : List ℕ := [490524, 844818, 254328, 962916, 451158, 805452, 333060, 1041648, 149352, 503646, 621744, 976038, 70620, 424914, 661110, 1015404, 9384, 363678, 481776, 836070, 560508, 914802, 324312, 1032900, 389922, 744216, 153726, 862314, 193092, 901680, 311190, 665484, 172680, 526974, 645072, 999366, 93948, 448242, 684438, 1038732, 146436, 855024, 264534, 618828, 107070, 815658, 343266, 697560, 404502, 758796, 286404, 994992, 443868, 798162, 207672, 916260, 37086, 745674, 273282, 627576, 115818, 824406, 233916, 588210]
private theorem lift_636 : treeOk (fun r _ => decide (r ∈ R_636)) 6 2187 1458 s7 636 (powTwoMod M 11 636) = true := by unfold R_636; decide +kernel
private theorem all_636 : ∀ r ∈ R_636, sub13 r := (mem_cons_ok t_490524 (mem_cons_ok t_844818 (mem_cons_ok t_254328 (mem_cons_ok t_962916 (mem_cons_ok t_451158 (mem_cons_ok t_805452 (mem_cons_ok t_333060 (mem_cons_ok t_1041648 (mem_cons_ok t_149352 (mem_cons_ok t_503646 (mem_cons_ok t_621744 (mem_cons_ok t_976038 (mem_cons_ok t_70620 (mem_cons_ok t_424914 (mem_cons_ok t_661110 (mem_cons_ok t_1015404 (mem_cons_ok t_9384 (mem_cons_ok t_363678 (mem_cons_ok t_481776 (mem_cons_ok t_836070 (mem_cons_ok t_560508 (mem_cons_ok t_914802 (mem_cons_ok t_324312 (mem_cons_ok t_1032900 (mem_cons_ok t_389922 (mem_cons_ok t_744216 (mem_cons_ok t_153726 (mem_cons_ok t_862314 (mem_cons_ok t_193092 (mem_cons_ok t_901680 (mem_cons_ok t_311190 (mem_cons_ok t_665484 (mem_cons_ok t_172680 (mem_cons_ok t_526974 (mem_cons_ok t_645072 (mem_cons_ok t_999366 (mem_cons_ok t_93948 (mem_cons_ok t_448242 (mem_cons_ok t_684438 (mem_cons_ok t_1038732 (mem_cons_ok t_146436 (mem_cons_ok t_855024 (mem_cons_ok t_264534 (mem_cons_ok t_618828 (mem_cons_ok t_107070 (mem_cons_ok t_815658 (mem_cons_ok t_343266 (mem_cons_ok t_697560 (mem_cons_ok t_404502 (mem_cons_ok t_758796 (mem_cons_ok t_286404 (mem_cons_ok t_994992 (mem_cons_ok t_443868 (mem_cons_ok t_798162 (mem_cons_ok t_207672 (mem_cons_ok t_916260 (mem_cons_ok t_37086 (mem_cons_ok t_745674 (mem_cons_ok t_273282 (mem_cons_ok t_627576 (mem_cons_ok t_115818 (mem_cons_ok t_824406 (mem_cons_ok t_233916 (mem_cons_ok t_588210 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_120678 : sub13 120678 := by unfold sub13; decide +kernel
private theorem t_474972 : sub13 474972 := by unfold sub13; decide +kernel
private theorem t_593070 : sub13 593070 := by unfold sub13; decide +kernel
private theorem t_947364 : sub13 947364 := by unfold sub13; decide +kernel
private theorem t_81312 : sub13 81312 := by unfold sub13; decide +kernel
private theorem t_435606 : sub13 435606 := by unfold sub13; decide +kernel
private theorem t_671802 : sub13 671802 := by unfold sub13; decide +kernel
private theorem t_1026096 : sub13 1026096 := by unfold sub13; decide +kernel
private theorem t_133800 : sub13 133800 := by unfold sub13; decide +kernel
private theorem t_842388 : sub13 842388 := by unfold sub13; decide +kernel
private theorem t_251898 : sub13 251898 := by unfold sub13; decide +kernel
private theorem t_606192 : sub13 606192 := by unfold sub13; decide +kernel
private theorem t_55068 : sub13 55068 := by unfold sub13; decide +kernel
private theorem t_763656 : sub13 763656 := by unfold sub13; decide +kernel
private theorem t_291264 : sub13 291264 := by unfold sub13; decide +kernel
private theorem t_645558 : sub13 645558 := by unfold sub13; decide +kernel
private theorem t_24450 : sub13 24450 := by unfold sub13; decide +kernel
private theorem t_733038 : sub13 733038 := by unfold sub13; decide +kernel
private theorem t_260646 : sub13 260646 := by unfold sub13; decide +kernel
private theorem t_614940 : sub13 614940 := by unfold sub13; decide +kernel
private theorem t_63816 : sub13 63816 := by unfold sub13; decide +kernel
private theorem t_772404 : sub13 772404 := by unfold sub13; decide +kernel
private theorem t_181914 : sub13 181914 := by unfold sub13; decide +kernel
private theorem t_536208 : sub13 536208 := by unfold sub13; decide +kernel
private theorem t_431232 : sub13 431232 := by unfold sub13; decide +kernel
private theorem t_785526 : sub13 785526 := by unfold sub13; decide +kernel
private theorem t_195036 : sub13 195036 := by unfold sub13; decide +kernel
private theorem t_903624 : sub13 903624 := by unfold sub13; decide +kernel
private theorem t_234402 : sub13 234402 := by unfold sub13; decide +kernel
private theorem t_942990 : sub13 942990 := by unfold sub13; decide +kernel
private theorem t_352500 : sub13 352500 := by unfold sub13; decide +kernel
private theorem t_706794 : sub13 706794 := by unfold sub13; decide +kernel
private theorem t_43404 : sub13 43404 := by unfold sub13; decide +kernel
private theorem t_397698 : sub13 397698 := by unfold sub13; decide +kernel
private theorem t_515796 : sub13 515796 := by unfold sub13; decide +kernel
private theorem t_870090 : sub13 870090 := by unfold sub13; decide +kernel
private theorem t_555162 : sub13 555162 := by unfold sub13; decide +kernel
private theorem t_909456 : sub13 909456 := by unfold sub13; decide +kernel
private theorem t_318966 : sub13 318966 := by unfold sub13; decide +kernel
private theorem t_1027554 : sub13 1027554 := by unfold sub13; decide +kernel
private theorem t_17160 : sub13 17160 := by unfold sub13; decide +kernel
private theorem t_725748 : sub13 725748 := by unfold sub13; decide +kernel
private theorem t_135258 : sub13 135258 := by unfold sub13; decide +kernel
private theorem t_489552 : sub13 489552 := by unfold sub13; decide +kernel
private theorem t_213990 : sub13 213990 := by unfold sub13; decide +kernel
private theorem t_568284 : sub13 568284 := by unfold sub13; decide +kernel
private theorem t_686382 : sub13 686382 := by unfold sub13; decide +kernel
private theorem t_1040676 : sub13 1040676 := by unfold sub13; decide +kernel
private theorem t_375828 : sub13 375828 := by unfold sub13; decide +kernel
private theorem t_730122 : sub13 730122 := by unfold sub13; decide +kernel
private theorem t_257730 : sub13 257730 := by unfold sub13; decide +kernel
private theorem t_966318 : sub13 966318 := by unfold sub13; decide +kernel
private theorem t_454560 : sub13 454560 := by unfold sub13; decide +kernel
private theorem t_808854 : sub13 808854 := by unfold sub13; decide +kernel
private theorem t_218364 : sub13 218364 := by unfold sub13; decide +kernel
private theorem t_926952 : sub13 926952 := by unfold sub13; decide +kernel
private theorem t_34656 : sub13 34656 := by unfold sub13; decide +kernel
private theorem t_388950 : sub13 388950 := by unfold sub13; decide +kernel
private theorem t_625146 : sub13 625146 := by unfold sub13; decide +kernel
private theorem t_979440 : sub13 979440 := by unfold sub13; decide +kernel
private theorem t_74022 : sub13 74022 := by unfold sub13; decide +kernel
private theorem t_428316 : sub13 428316 := by unfold sub13; decide +kernel
private theorem t_546414 : sub13 546414 := by unfold sub13; decide +kernel
private theorem t_900708 : sub13 900708 := by unfold sub13; decide +kernel
private def R_1122 : List ℕ := [120678, 474972, 593070, 947364, 81312, 435606, 671802, 1026096, 133800, 842388, 251898, 606192, 55068, 763656, 291264, 645558, 24450, 733038, 260646, 614940, 63816, 772404, 181914, 536208, 431232, 785526, 195036, 903624, 234402, 942990, 352500, 706794, 43404, 397698, 515796, 870090, 555162, 909456, 318966, 1027554, 17160, 725748, 135258, 489552, 213990, 568284, 686382, 1040676, 375828, 730122, 257730, 966318, 454560, 808854, 218364, 926952, 34656, 388950, 625146, 979440, 74022, 428316, 546414, 900708]
private theorem lift_1122 : treeOk (fun r _ => decide (r ∈ R_1122)) 6 2187 1458 s7 1122 (powTwoMod M 11 1122) = true := by unfold R_1122; decide +kernel
private theorem all_1122 : ∀ r ∈ R_1122, sub13 r := (mem_cons_ok t_120678 (mem_cons_ok t_474972 (mem_cons_ok t_593070 (mem_cons_ok t_947364 (mem_cons_ok t_81312 (mem_cons_ok t_435606 (mem_cons_ok t_671802 (mem_cons_ok t_1026096 (mem_cons_ok t_133800 (mem_cons_ok t_842388 (mem_cons_ok t_251898 (mem_cons_ok t_606192 (mem_cons_ok t_55068 (mem_cons_ok t_763656 (mem_cons_ok t_291264 (mem_cons_ok t_645558 (mem_cons_ok t_24450 (mem_cons_ok t_733038 (mem_cons_ok t_260646 (mem_cons_ok t_614940 (mem_cons_ok t_63816 (mem_cons_ok t_772404 (mem_cons_ok t_181914 (mem_cons_ok t_536208 (mem_cons_ok t_431232 (mem_cons_ok t_785526 (mem_cons_ok t_195036 (mem_cons_ok t_903624 (mem_cons_ok t_234402 (mem_cons_ok t_942990 (mem_cons_ok t_352500 (mem_cons_ok t_706794 (mem_cons_ok t_43404 (mem_cons_ok t_397698 (mem_cons_ok t_515796 (mem_cons_ok t_870090 (mem_cons_ok t_555162 (mem_cons_ok t_909456 (mem_cons_ok t_318966 (mem_cons_ok t_1027554 (mem_cons_ok t_17160 (mem_cons_ok t_725748 (mem_cons_ok t_135258 (mem_cons_ok t_489552 (mem_cons_ok t_213990 (mem_cons_ok t_568284 (mem_cons_ok t_686382 (mem_cons_ok t_1040676 (mem_cons_ok t_375828 (mem_cons_ok t_730122 (mem_cons_ok t_257730 (mem_cons_ok t_966318 (mem_cons_ok t_454560 (mem_cons_ok t_808854 (mem_cons_ok t_218364 (mem_cons_ok t_926952 (mem_cons_ok t_34656 (mem_cons_ok t_388950 (mem_cons_ok t_625146 (mem_cons_ok t_979440 (mem_cons_ok t_74022 (mem_cons_ok t_428316 (mem_cons_ok t_546414 (mem_cons_ok t_900708 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_354768 : sub13 354768 := by unfold sub13; decide +kernel
private theorem t_709062 : sub13 709062 := by unfold sub13; decide +kernel
private theorem t_118572 : sub13 118572 := by unfold sub13; decide +kernel
private theorem t_827160 : sub13 827160 := by unfold sub13; decide +kernel
private theorem t_197304 : sub13 197304 := by unfold sub13; decide +kernel
private theorem t_905892 : sub13 905892 := by unfold sub13; decide +kernel
private theorem t_315402 : sub13 315402 := by unfold sub13; decide +kernel
private theorem t_669696 : sub13 669696 := by unfold sub13; decide +kernel
private theorem t_26718 : sub13 26718 := by unfold sub13; decide +kernel
private theorem t_735306 : sub13 735306 := by unfold sub13; decide +kernel
private theorem t_144816 : sub13 144816 := by unfold sub13; decide +kernel
private theorem t_499110 : sub13 499110 := by unfold sub13; decide +kernel
private theorem t_184182 : sub13 184182 := by unfold sub13; decide +kernel
private theorem t_538476 : sub13 538476 := by unfold sub13; decide +kernel
private theorem t_656574 : sub13 656574 := by unfold sub13; decide +kernel
private theorem t_1010868 : sub13 1010868 := by unfold sub13; decide +kernel
private theorem t_127320 : sub13 127320 := by unfold sub13; decide +kernel
private theorem t_835908 : sub13 835908 := by unfold sub13; decide +kernel
private theorem t_245418 : sub13 245418 := by unfold sub13; decide +kernel
private theorem t_599712 : sub13 599712 := by unfold sub13; decide +kernel
private theorem t_87954 : sub13 87954 := by unfold sub13; decide +kernel
private theorem t_796542 : sub13 796542 := by unfold sub13; decide +kernel
private theorem t_324150 : sub13 324150 := by unfold sub13; decide +kernel
private theorem t_678444 : sub13 678444 := by unfold sub13; decide +kernel
private theorem t_494736 : sub13 494736 := by unfold sub13; decide +kernel
private theorem t_849030 : sub13 849030 := by unfold sub13; decide +kernel
private theorem t_258540 : sub13 258540 := by unfold sub13; decide +kernel
private theorem t_967128 : sub13 967128 := by unfold sub13; decide +kernel
private theorem t_416004 : sub13 416004 := by unfold sub13; decide +kernel
private theorem t_770298 : sub13 770298 := by unfold sub13; decide +kernel
private theorem t_297906 : sub13 297906 := by unfold sub13; decide +kernel
private theorem t_1006494 : sub13 1006494 := by unfold sub13; decide +kernel
private theorem t_41298 : sub13 41298 := by unfold sub13; decide +kernel
private theorem t_395592 : sub13 395592 := by unfold sub13; decide +kernel
private theorem t_631788 : sub13 631788 := by unfold sub13; decide +kernel
private theorem t_986082 : sub13 986082 := by unfold sub13; decide +kernel
private theorem t_80664 : sub13 80664 := by unfold sub13; decide +kernel
private theorem t_434958 : sub13 434958 := by unfold sub13; decide +kernel
private theorem t_553056 : sub13 553056 := by unfold sub13; decide +kernel
private theorem t_907350 : sub13 907350 := by unfold sub13; decide +kernel
private theorem t_382470 : sub13 382470 := by unfold sub13; decide +kernel
private theorem t_736764 : sub13 736764 := by unfold sub13; decide +kernel
private theorem t_264372 : sub13 264372 := by unfold sub13; decide +kernel
private theorem t_972960 : sub13 972960 := by unfold sub13; decide +kernel
private theorem t_461202 : sub13 461202 := by unfold sub13; decide +kernel
private theorem t_815496 : sub13 815496 := by unfold sub13; decide +kernel
private theorem t_225006 : sub13 225006 := by unfold sub13; decide +kernel
private theorem t_933594 : sub13 933594 := by unfold sub13; decide +kernel
private theorem t_163770 : sub13 163770 := by unfold sub13; decide +kernel
private theorem t_872358 : sub13 872358 := by unfold sub13; decide +kernel
private theorem t_281868 : sub13 281868 := by unfold sub13; decide +kernel
private theorem t_636162 : sub13 636162 := by unfold sub13; decide +kernel
private theorem t_85038 : sub13 85038 := by unfold sub13; decide +kernel
private theorem t_793626 : sub13 793626 := by unfold sub13; decide +kernel
private theorem t_321234 : sub13 321234 := by unfold sub13; decide +kernel
private theorem t_675528 : sub13 675528 := by unfold sub13; decide +kernel
private theorem t_491820 : sub13 491820 := by unfold sub13; decide +kernel
private theorem t_846114 : sub13 846114 := by unfold sub13; decide +kernel
private theorem t_255624 : sub13 255624 := by unfold sub13; decide +kernel
private theorem t_964212 : sub13 964212 := by unfold sub13; decide +kernel
private theorem t_452454 : sub13 452454 := by unfold sub13; decide +kernel
private theorem t_806748 : sub13 806748 := by unfold sub13; decide +kernel
private theorem t_334356 : sub13 334356 := by unfold sub13; decide +kernel
private theorem t_1042944 : sub13 1042944 := by unfold sub13; decide +kernel
private def R_474 : List ℕ := [354768, 709062, 118572, 827160, 197304, 905892, 315402, 669696, 26718, 735306, 144816, 499110, 184182, 538476, 656574, 1010868, 127320, 835908, 245418, 599712, 87954, 796542, 324150, 678444, 494736, 849030, 258540, 967128, 416004, 770298, 297906, 1006494, 41298, 395592, 631788, 986082, 80664, 434958, 553056, 907350, 382470, 736764, 264372, 972960, 461202, 815496, 225006, 933594, 163770, 872358, 281868, 636162, 85038, 793626, 321234, 675528, 491820, 846114, 255624, 964212, 452454, 806748, 334356, 1042944]
private theorem lift_474 : treeOk (fun r _ => decide (r ∈ R_474)) 6 2187 1458 s7 474 (powTwoMod M 11 474) = true := by unfold R_474; decide +kernel
private theorem all_474 : ∀ r ∈ R_474, sub13 r := (mem_cons_ok t_354768 (mem_cons_ok t_709062 (mem_cons_ok t_118572 (mem_cons_ok t_827160 (mem_cons_ok t_197304 (mem_cons_ok t_905892 (mem_cons_ok t_315402 (mem_cons_ok t_669696 (mem_cons_ok t_26718 (mem_cons_ok t_735306 (mem_cons_ok t_144816 (mem_cons_ok t_499110 (mem_cons_ok t_184182 (mem_cons_ok t_538476 (mem_cons_ok t_656574 (mem_cons_ok t_1010868 (mem_cons_ok t_127320 (mem_cons_ok t_835908 (mem_cons_ok t_245418 (mem_cons_ok t_599712 (mem_cons_ok t_87954 (mem_cons_ok t_796542 (mem_cons_ok t_324150 (mem_cons_ok t_678444 (mem_cons_ok t_494736 (mem_cons_ok t_849030 (mem_cons_ok t_258540 (mem_cons_ok t_967128 (mem_cons_ok t_416004 (mem_cons_ok t_770298 (mem_cons_ok t_297906 (mem_cons_ok t_1006494 (mem_cons_ok t_41298 (mem_cons_ok t_395592 (mem_cons_ok t_631788 (mem_cons_ok t_986082 (mem_cons_ok t_80664 (mem_cons_ok t_434958 (mem_cons_ok t_553056 (mem_cons_ok t_907350 (mem_cons_ok t_382470 (mem_cons_ok t_736764 (mem_cons_ok t_264372 (mem_cons_ok t_972960 (mem_cons_ok t_461202 (mem_cons_ok t_815496 (mem_cons_ok t_225006 (mem_cons_ok t_933594 (mem_cons_ok t_163770 (mem_cons_ok t_872358 (mem_cons_ok t_281868 (mem_cons_ok t_636162 (mem_cons_ok t_85038 (mem_cons_ok t_793626 (mem_cons_ok t_321234 (mem_cons_ok t_675528 (mem_cons_ok t_491820 (mem_cons_ok t_846114 (mem_cons_ok t_255624 (mem_cons_ok t_964212 (mem_cons_ok t_452454 (mem_cons_ok t_806748 (mem_cons_ok t_334356 (mem_cons_ok t_1042944 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_42270 : sub13 42270 := by unfold sub13; decide +kernel
private theorem t_396564 : sub13 396564 := by unfold sub13; decide +kernel
private theorem t_632760 : sub13 632760 := by unfold sub13; decide +kernel
private theorem t_987054 : sub13 987054 := by unfold sub13; decide +kernel
private theorem t_81636 : sub13 81636 := by unfold sub13; decide +kernel
private theorem t_435930 : sub13 435930 := by unfold sub13; decide +kernel
private theorem t_554028 : sub13 554028 := by unfold sub13; decide +kernel
private theorem t_908322 : sub13 908322 := by unfold sub13; decide +kernel
private theorem t_16026 : sub13 16026 := by unfold sub13; decide +kernel
private theorem t_724614 : sub13 724614 := by unfold sub13; decide +kernel
private theorem t_252222 : sub13 252222 := by unfold sub13; decide +kernel
private theorem t_606516 : sub13 606516 := by unfold sub13; decide +kernel
private theorem t_94758 : sub13 94758 := by unfold sub13; decide +kernel
private theorem t_803346 : sub13 803346 := by unfold sub13; decide +kernel
private theorem t_212856 : sub13 212856 := by unfold sub13; decide +kernel
private theorem t_567150 : sub13 567150 := by unfold sub13; decide +kernel
private theorem t_492792 : sub13 492792 := by unfold sub13; decide +kernel
private theorem t_847086 : sub13 847086 := by unfold sub13; decide +kernel
private theorem t_256596 : sub13 256596 := by unfold sub13; decide +kernel
private theorem t_965184 : sub13 965184 := by unfold sub13; decide +kernel
private theorem t_453426 : sub13 453426 := by unfold sub13; decide +kernel
private theorem t_807720 : sub13 807720 := by unfold sub13; decide +kernel
private theorem t_335328 : sub13 335328 := by unfold sub13; decide +kernel
private theorem t_1043916 : sub13 1043916 := by unfold sub13; decide +kernel
private theorem t_151620 : sub13 151620 := by unfold sub13; decide +kernel
private theorem t_505914 : sub13 505914 := by unfold sub13; decide +kernel
private theorem t_624012 : sub13 624012 := by unfold sub13; decide +kernel
private theorem t_978306 : sub13 978306 := by unfold sub13; decide +kernel
private theorem t_72888 : sub13 72888 := by unfold sub13; decide +kernel
private theorem t_427182 : sub13 427182 := by unfold sub13; decide +kernel
private theorem t_663378 : sub13 663378 := by unfold sub13; decide +kernel
private theorem t_1017672 : sub13 1017672 := by unfold sub13; decide +kernel
private theorem t_61224 : sub13 61224 := by unfold sub13; decide +kernel
private theorem t_769812 : sub13 769812 := by unfold sub13; decide +kernel
private theorem t_179322 : sub13 179322 := by unfold sub13; decide +kernel
private theorem t_533616 : sub13 533616 := by unfold sub13; decide +kernel
private theorem t_218688 : sub13 218688 := by unfold sub13; decide +kernel
private theorem t_572982 : sub13 572982 := by unfold sub13; decide +kernel
private theorem t_691080 : sub13 691080 := by unfold sub13; decide +kernel
private theorem t_1045374 : sub13 1045374 := by unfold sub13; decide +kernel
private theorem t_389274 : sub13 389274 := by unfold sub13; decide +kernel
private theorem t_743568 : sub13 743568 := by unfold sub13; decide +kernel
private theorem t_153078 : sub13 153078 := by unfold sub13; decide +kernel
private theorem t_861666 : sub13 861666 := by unfold sub13; decide +kernel
private theorem t_231810 : sub13 231810 := by unfold sub13; decide +kernel
private theorem t_940398 : sub13 940398 := by unfold sub13; decide +kernel
private theorem t_349908 : sub13 349908 := by unfold sub13; decide +kernel
private theorem t_704202 : sub13 704202 := by unfold sub13; decide +kernel
private theorem t_52476 : sub13 52476 := by unfold sub13; decide +kernel
private theorem t_761064 : sub13 761064 := by unfold sub13; decide +kernel
private theorem t_288672 : sub13 288672 := by unfold sub13; decide +kernel
private theorem t_642966 : sub13 642966 := by unfold sub13; decide +kernel
private theorem t_91842 : sub13 91842 := by unfold sub13; decide +kernel
private theorem t_800430 : sub13 800430 := by unfold sub13; decide +kernel
private theorem t_209940 : sub13 209940 := by unfold sub13; decide +kernel
private theorem t_564234 : sub13 564234 := by unfold sub13; decide +kernel
private theorem t_39354 : sub13 39354 := by unfold sub13; decide +kernel
private theorem t_393648 : sub13 393648 := by unfold sub13; decide +kernel
private theorem t_629844 : sub13 629844 := by unfold sub13; decide +kernel
private theorem t_984138 : sub13 984138 := by unfold sub13; decide +kernel
private theorem t_118086 : sub13 118086 := by unfold sub13; decide +kernel
private theorem t_472380 : sub13 472380 := by unfold sub13; decide +kernel
private theorem t_590478 : sub13 590478 := by unfold sub13; decide +kernel
private theorem t_944772 : sub13 944772 := by unfold sub13; decide +kernel
private def R_1446 : List ℕ := [42270, 396564, 632760, 987054, 81636, 435930, 554028, 908322, 16026, 724614, 252222, 606516, 94758, 803346, 212856, 567150, 492792, 847086, 256596, 965184, 453426, 807720, 335328, 1043916, 151620, 505914, 624012, 978306, 72888, 427182, 663378, 1017672, 61224, 769812, 179322, 533616, 218688, 572982, 691080, 1045374, 389274, 743568, 153078, 861666, 231810, 940398, 349908, 704202, 52476, 761064, 288672, 642966, 91842, 800430, 209940, 564234, 39354, 393648, 629844, 984138, 118086, 472380, 590478, 944772]
private theorem lift_1446 : treeOk (fun r _ => decide (r ∈ R_1446)) 6 2187 1458 s7 1446 (powTwoMod M 11 1446) = true := by unfold R_1446; decide +kernel
private theorem all_1446 : ∀ r ∈ R_1446, sub13 r := (mem_cons_ok t_42270 (mem_cons_ok t_396564 (mem_cons_ok t_632760 (mem_cons_ok t_987054 (mem_cons_ok t_81636 (mem_cons_ok t_435930 (mem_cons_ok t_554028 (mem_cons_ok t_908322 (mem_cons_ok t_16026 (mem_cons_ok t_724614 (mem_cons_ok t_252222 (mem_cons_ok t_606516 (mem_cons_ok t_94758 (mem_cons_ok t_803346 (mem_cons_ok t_212856 (mem_cons_ok t_567150 (mem_cons_ok t_492792 (mem_cons_ok t_847086 (mem_cons_ok t_256596 (mem_cons_ok t_965184 (mem_cons_ok t_453426 (mem_cons_ok t_807720 (mem_cons_ok t_335328 (mem_cons_ok t_1043916 (mem_cons_ok t_151620 (mem_cons_ok t_505914 (mem_cons_ok t_624012 (mem_cons_ok t_978306 (mem_cons_ok t_72888 (mem_cons_ok t_427182 (mem_cons_ok t_663378 (mem_cons_ok t_1017672 (mem_cons_ok t_61224 (mem_cons_ok t_769812 (mem_cons_ok t_179322 (mem_cons_ok t_533616 (mem_cons_ok t_218688 (mem_cons_ok t_572982 (mem_cons_ok t_691080 (mem_cons_ok t_1045374 (mem_cons_ok t_389274 (mem_cons_ok t_743568 (mem_cons_ok t_153078 (mem_cons_ok t_861666 (mem_cons_ok t_231810 (mem_cons_ok t_940398 (mem_cons_ok t_349908 (mem_cons_ok t_704202 (mem_cons_ok t_52476 (mem_cons_ok t_761064 (mem_cons_ok t_288672 (mem_cons_ok t_642966 (mem_cons_ok t_91842 (mem_cons_ok t_800430 (mem_cons_ok t_209940 (mem_cons_ok t_564234 (mem_cons_ok t_39354 (mem_cons_ok t_393648 (mem_cons_ok t_629844 (mem_cons_ok t_984138 (mem_cons_ok t_118086 (mem_cons_ok t_472380 (mem_cons_ok t_590478 (mem_cons_ok t_944772 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift2_96 : treeOk (fun r _ => decide (r = 744 ∨ r = 1230 ∨ r = 420 ∨ r = 1392)) 2 243 162 s5 96 (powTwoMod M 8 96) = true := by decide +kernel
private theorem lift2_126 : treeOk (fun r _ => decide (r = 126 ∨ r = 612 ∨ r = 774 ∨ r = 1260)) 2 243 162 s5 126 (powTwoMod M 8 126) = true := by decide +kernel
private theorem lift2_150 : treeOk (fun r _ => decide (r = 636 ∨ r = 1122 ∨ r = 474 ∨ r = 1446)) 2 243 162 s5 150 (powTwoMod M 8 150) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro n hlo hhi hr
  have hlt : n < 2324522934 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h96 | h126 | h150
  · exact row162_sound 96 (by decide) 744 1230 420 1392 lift2_96 n h96
      (fun hm => row1458_sound 744 (by decide) R_744 lift_744 all_744 n hm hlo hlt)
      (fun hm => row1458_sound 1230 (by decide) R_1230 lift_1230 all_1230 n hm hlo hlt)
      (fun hm => row1458_sound 420 (by decide) R_420 lift_420 all_420 n hm hlo hlt)
      (fun hm => row1458_sound 1392 (by decide) R_1392 lift_1392 all_1392 n hm hlo hlt)
  · exact row162_sound 126 (by decide) 126 612 774 1260 lift2_126 n h126
      (fun hm => row1458_sound 126 (by decide) R_126 lift_126 all_126 n hm hlo hlt)
      (fun hm => row1458_sound 612 (by decide) R_612 lift_612 all_612 n hm hlo hlt)
      (fun hm => row1458_sound 774 (by decide) R_774 lift_774 all_774 n hm hlo hlt)
      (fun hm => row1458_sound 1260 (by decide) R_1260 lift_1260 all_1260 n hm hlo hlt)
  · exact row162_sound 150 (by decide) 636 1122 474 1446 lift2_150 n h150
      (fun hm => row1458_sound 636 (by decide) R_636 lift_636 all_636 n hm hlo hlt)
      (fun hm => row1458_sound 1122 (by decide) R_1122 lift_1122 all_1122 n hm hlo hlt)
      (fun hm => row1458_sound 474 (by decide) R_474 lift_474 all_474 n hm hlo hlt)
      (fun hm => row1458_sound 1446 (by decide) R_1446 lift_1446 all_1446 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4.main
