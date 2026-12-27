import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.
Verifies exponents in (258280326, 774840978] for classes [26, 56, 62, 72] mod 162
via a Hensel lifting tree modulo 3 ^ 56.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

private def K : ℕ := 56
private def M : ℕ := 523347633027360537213511521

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
  decide (r ≤ 258280326) || hasTwo 37 (x / 1162261467)

private def s5 : ℕ := 138065550658868622964288519
private def s6 : ℕ := 384613480764331519184277499
private def s12 : ℕ := 88093915989022771405564663

private theorem s5_eq : s5 = 2 ^ (2 * 3 ^ 4) % M := by
  rw [← stepPow_eq 4]; unfold s5; decide +kernel

private theorem s6_eq : s6 = 2 ^ (2 * 3 ^ 5) % M := by
  rw [← stepPow_eq 5]; unfold s6; decide +kernel

private theorem s12_eq : s12 = 2 ^ (2 * 3 ^ 11) % M := by
  rw [← stepPow_eq 11]; unfold s12; decide +kernel

private def sub12 (r : ℕ) : Prop :=
  treeOk leafSmall 7 531441 354294 s12 r (powTwoMod M 19 r) = true

private theorem sub12_sound (r n : ℕ) (hr : r < 354294) (hmod : n % 354294 = r)
    (hlo : 258280326 < n) (hhi : n < 774840978) (hok : sub12 r) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 19 r = 2 ^ r % M := powTwoMod_eq M 19 r (by omega)
  have hs : s12 = 2 ^ (2 * 3 ^ (12 - 1)) % M := by
    rw [show 12 - 1 = 11 from rfl]; exact s12_eq
  have hm : n % (2 * 3 ^ (12 - 1)) = r := by
    rw [show 2 * 3 ^ (12 - 1) = 354294 by norm_num]; exact hmod
  have hres := treeOk_sound leafSmall (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    7 12 531441 354294 s12 r (powTwoMod M 19 r) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hok (by
      intro r' x' hx' hm' hlf
      have heq : n = r' := by
        have hlt : n < 2 * 3 ^ (12 + 7 - 1) := by
          have : 2 * 3 ^ (12 + 7 - 1) = 774840978 := by norm_num
          omega
        rw [Nat.mod_eq_of_lt hlt] at hm'
        exact hm'
      rw [heq] at hlo ⊢
      simp only [leafSmall, Bool.or_eq_true, decide_eq_true_eq] at hlf
      have hht : hasTwo 37 (x' / 1162261467) = true := hlf.resolve_left (by omega)
      obtain ⟨i, hi, hdig⟩ := hasTwoSound 37 _ hht
      apply digitTwo (i := 19 + i)
      rw [digitModPow (2 ^ r') K (19 + i) (by unfold K; omega),
        M_eq, ← hx', pow_add, ← Nat.div_div_eq_div_mul,
        show (3 : ℕ) ^ 19 = 1162261467 by norm_num]
      exact hdig)
  rcases hres with h | h <;> exact h

private theorem row486_sound (c : ℕ) (hc : c < 2 ^ 9) (roots : List ℕ)
    (hlift : treeOk (fun r _ => decide (r ∈ roots)) 6 729 486 s6 c (powTwoMod M 9 c) = true)
    (hall : ∀ r ∈ roots, sub12 r)
    (n : ℕ) (hmod : n % 486 = c) (hlo : 258280326 < n) (hhi : n < 774840978) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 9 c = 2 ^ c % M := powTwoMod_eq M 9 c hc
  have hs : s6 = 2 ^ (2 * 3 ^ (6 - 1)) % M := by
    rw [show 6 - 1 = 5 from rfl]; exact s6_eq
  have hm : n % (2 * 3 ^ (6 - 1)) = c := by
    rw [show 2 * 3 ^ (6 - 1) = 486 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r ∈ roots)) (fun m => m % 354294 ∈ roots)
    6 6 729 486 s6 c (powTwoMod M 9 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h354 : 2 * 3 ^ (6 + 6 - 1) = 354294 := by norm_num
      rw [h354] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · exact sub12_sound (n % 354294) n (Nat.mod_lt _ (by decide)) rfl hlo hhi (hall _ hmem)

private theorem row162_sound (c : ℕ) (hc : c < 2 ^ 8) (r1 r2 : ℕ)
    (hlift : treeOk (fun r _ => decide (r = r1 ∨ r = r2)) 1 243 162 s5 c (powTwoMod M 8 c) = true)
    (n : ℕ) (hmod : n % 162 = c)
    (h1 : n % 486 = r1 → 2 ∈ Nat.digits 3 (2 ^ n))
    (h2 : n % 486 = r2 → 2 ∈ Nat.digits 3 (2 ^ n)) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 c = 2 ^ c % M := powTwoMod_eq M 8 c hc
  have hs : s5 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact s5_eq
  have hm : n % (2 * 3 ^ (5 - 1)) = c := by
    rw [show 2 * 3 ^ (5 - 1) = 162 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r = r1 ∨ r = r2))
    (fun m => m % 486 = r1 ∨ m % 486 = r2)
    1 5 243 162 s5 c (powTwoMod M 8 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h486 : 2 * 3 ^ (5 + 1 - 1) = 486 := by norm_num
      rw [h486] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · rcases hmem with hm1 | hm2
    · exact h1 hm1
    · exact h2 hm2

private theorem mem_nil_ok {P : ℕ → Prop} : ∀ r ∈ ([] : List ℕ), P r := by
  intro r hr; cases hr

private theorem mem_cons_ok {P : ℕ → Prop} {a : ℕ} {l : List ℕ}
    (ha : P a) (hl : ∀ r ∈ l, P r) : ∀ r ∈ (a :: l), P r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hmem
  · exact ha
  · exact hl r hmem

private theorem t_39392 : sub12 39392 := by unfold sub12; decide +kernel
private theorem t_275588 : sub12 275588 := by unfold sub12; decide +kernel
private theorem t_78758 : sub12 78758 := by unfold sub12; decide +kernel
private theorem t_314954 : sub12 314954 := by unfold sub12; decide +kernel
private theorem t_144368 : sub12 144368 := by unfold sub12; decide +kernel
private theorem t_262466 : sub12 262466 := by unfold sub12; decide +kernel
private theorem t_183734 : sub12 183734 := by unfold sub12; decide +kernel
private theorem t_301832 : sub12 301832 := by unfold sub12; decide +kernel
private theorem t_139994 : sub12 139994 := by unfold sub12; decide +kernel
private theorem t_258092 : sub12 258092 := by unfold sub12; decide +kernel
private theorem t_100628 : sub12 100628 := by unfold sub12; decide +kernel
private theorem t_218726 : sub12 218726 := by unfold sub12; decide +kernel
private theorem t_35018 : sub12 35018 := by unfold sub12; decide +kernel
private theorem t_271214 : sub12 271214 := by unfold sub12; decide +kernel
private theorem t_231848 : sub12 231848 := by unfold sub12; decide +kernel
private theorem t_349946 : sub12 349946 := by unfold sub12; decide +kernel
private theorem t_125414 : sub12 125414 := by unfold sub12; decide +kernel
private theorem t_243512 : sub12 243512 := by unfold sub12; decide +kernel
private theorem t_86048 : sub12 86048 := by unfold sub12; decide +kernel
private theorem t_204146 : sub12 204146 := by unfold sub12; decide +kernel
private theorem t_20438 : sub12 20438 := by unfold sub12; decide +kernel
private theorem t_256634 : sub12 256634 := by unfold sub12; decide +kernel
private theorem t_217268 : sub12 217268 := by unfold sub12; decide +kernel
private theorem t_335366 : sub12 335366 := by unfold sub12; decide +kernel
private theorem t_129788 : sub12 129788 := by unfold sub12; decide +kernel
private theorem t_247886 : sub12 247886 := by unfold sub12; decide +kernel
private theorem t_169154 : sub12 169154 := by unfold sub12; decide +kernel
private theorem t_287252 : sub12 287252 := by unfold sub12; decide +kernel
private theorem t_24812 : sub12 24812 := by unfold sub12; decide +kernel
private theorem t_261008 : sub12 261008 := by unfold sub12; decide +kernel
private theorem t_64178 : sub12 64178 := by unfold sub12; decide +kernel
private theorem t_300374 : sub12 300374 := by unfold sub12; decide +kernel
private theorem t_2456 : sub12 2456 := by unfold sub12; decide +kernel
private theorem t_238652 : sub12 238652 := by unfold sub12; decide +kernel
private theorem t_199286 : sub12 199286 := by unfold sub12; decide +kernel
private theorem t_317384 : sub12 317384 := by unfold sub12; decide +kernel
private theorem t_15578 : sub12 15578 := by unfold sub12; decide +kernel
private theorem t_133676 : sub12 133676 := by unfold sub12; decide +kernel
private theorem t_94310 : sub12 94310 := by unfold sub12; decide +kernel
private theorem t_330506 : sub12 330506 := by unfold sub12; decide +kernel
private theorem t_6830 : sub12 6830 := by unfold sub12; decide +kernel
private theorem t_243026 : sub12 243026 := by unfold sub12; decide +kernel
private theorem t_46196 : sub12 46196 := by unfold sub12; decide +kernel
private theorem t_282392 : sub12 282392 := by unfold sub12; decide +kernel
private theorem t_19952 : sub12 19952 := by unfold sub12; decide +kernel
private theorem t_138050 : sub12 138050 := by unfold sub12; decide +kernel
private theorem t_59318 : sub12 59318 := by unfold sub12; decide +kernel
private theorem t_177416 : sub12 177416 := by unfold sub12; decide +kernel
private theorem t_17036 : sub12 17036 := by unfold sub12; decide +kernel
private theorem t_253232 : sub12 253232 := by unfold sub12; decide +kernel
private theorem t_213866 : sub12 213866 := by unfold sub12; decide +kernel
private theorem t_331964 : sub12 331964 := by unfold sub12; decide +kernel
private theorem t_30158 : sub12 30158 := by unfold sub12; decide +kernel
private theorem t_148256 : sub12 148256 := by unfold sub12; decide +kernel
private theorem t_108890 : sub12 108890 := by unfold sub12; decide +kernel
private theorem t_345086 : sub12 345086 := by unfold sub12; decide +kernel
private theorem t_21410 : sub12 21410 := by unfold sub12; decide +kernel
private theorem t_257606 : sub12 257606 := by unfold sub12; decide +kernel
private theorem t_60776 : sub12 60776 := by unfold sub12; decide +kernel
private theorem t_296972 : sub12 296972 := by unfold sub12; decide +kernel
private theorem t_34532 : sub12 34532 := by unfold sub12; decide +kernel
private theorem t_152630 : sub12 152630 := by unfold sub12; decide +kernel
private theorem t_73898 : sub12 73898 := by unfold sub12; decide +kernel
private theorem t_191996 : sub12 191996 := by unfold sub12; decide +kernel
private def R_26 : List ℕ := [39392, 275588, 78758, 314954, 144368, 262466, 183734, 301832, 139994, 258092, 100628, 218726, 35018, 271214, 231848, 349946, 125414, 243512, 86048, 204146, 20438, 256634, 217268, 335366, 129788, 247886, 169154, 287252, 24812, 261008, 64178, 300374, 2456, 238652, 199286, 317384, 15578, 133676, 94310, 330506, 6830, 243026, 46196, 282392, 19952, 138050, 59318, 177416, 17036, 253232, 213866, 331964, 30158, 148256, 108890, 345086, 21410, 257606, 60776, 296972, 34532, 152630, 73898, 191996]
private theorem lift_26 : treeOk (fun r _ => decide (r ∈ R_26)) 6 729 486 s6 26 (powTwoMod M 9 26) = true := by unfold R_26; decide +kernel
private theorem all_26 : ∀ r ∈ R_26, sub12 r := (mem_cons_ok t_39392 (mem_cons_ok t_275588 (mem_cons_ok t_78758 (mem_cons_ok t_314954 (mem_cons_ok t_144368 (mem_cons_ok t_262466 (mem_cons_ok t_183734 (mem_cons_ok t_301832 (mem_cons_ok t_139994 (mem_cons_ok t_258092 (mem_cons_ok t_100628 (mem_cons_ok t_218726 (mem_cons_ok t_35018 (mem_cons_ok t_271214 (mem_cons_ok t_231848 (mem_cons_ok t_349946 (mem_cons_ok t_125414 (mem_cons_ok t_243512 (mem_cons_ok t_86048 (mem_cons_ok t_204146 (mem_cons_ok t_20438 (mem_cons_ok t_256634 (mem_cons_ok t_217268 (mem_cons_ok t_335366 (mem_cons_ok t_129788 (mem_cons_ok t_247886 (mem_cons_ok t_169154 (mem_cons_ok t_287252 (mem_cons_ok t_24812 (mem_cons_ok t_261008 (mem_cons_ok t_64178 (mem_cons_ok t_300374 (mem_cons_ok t_2456 (mem_cons_ok t_238652 (mem_cons_ok t_199286 (mem_cons_ok t_317384 (mem_cons_ok t_15578 (mem_cons_ok t_133676 (mem_cons_ok t_94310 (mem_cons_ok t_330506 (mem_cons_ok t_6830 (mem_cons_ok t_243026 (mem_cons_ok t_46196 (mem_cons_ok t_282392 (mem_cons_ok t_19952 (mem_cons_ok t_138050 (mem_cons_ok t_59318 (mem_cons_ok t_177416 (mem_cons_ok t_17036 (mem_cons_ok t_253232 (mem_cons_ok t_213866 (mem_cons_ok t_331964 (mem_cons_ok t_30158 (mem_cons_ok t_148256 (mem_cons_ok t_108890 (mem_cons_ok t_345086 (mem_cons_ok t_21410 (mem_cons_ok t_257606 (mem_cons_ok t_60776 (mem_cons_ok t_296972 (mem_cons_ok t_34532 (mem_cons_ok t_152630 (mem_cons_ok t_73898 (mem_cons_ok t_191996 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13310 : sub12 13310 := by unfold sub12; decide +kernel
private theorem t_249506 : sub12 249506 := by unfold sub12; decide +kernel
private theorem t_52676 : sub12 52676 := by unfold sub12; decide +kernel
private theorem t_288872 : sub12 288872 := by unfold sub12; decide +kernel
private theorem t_26432 : sub12 26432 := by unfold sub12; decide +kernel
private theorem t_144530 : sub12 144530 := by unfold sub12; decide +kernel
private theorem t_65798 : sub12 65798 := by unfold sub12; decide +kernel
private theorem t_183896 : sub12 183896 := by unfold sub12; decide +kernel
private theorem t_8936 : sub12 8936 := by unfold sub12; decide +kernel
private theorem t_245132 : sub12 245132 := by unfold sub12; decide +kernel
private theorem t_205766 : sub12 205766 := by unfold sub12; decide +kernel
private theorem t_323864 : sub12 323864 := by unfold sub12; decide +kernel
private theorem t_22058 : sub12 22058 := by unfold sub12; decide +kernel
private theorem t_140156 : sub12 140156 := by unfold sub12; decide +kernel
private theorem t_100790 : sub12 100790 := by unfold sub12; decide +kernel
private theorem t_336986 : sub12 336986 := by unfold sub12; decide +kernel
private theorem t_41012 : sub12 41012 := by unfold sub12; decide +kernel
private theorem t_159110 : sub12 159110 := by unfold sub12; decide +kernel
private theorem t_80378 : sub12 80378 := by unfold sub12; decide +kernel
private theorem t_198476 : sub12 198476 := by unfold sub12; decide +kernel
private theorem t_27890 : sub12 27890 := by unfold sub12; decide +kernel
private theorem t_264086 : sub12 264086 := by unfold sub12; decide +kernel
private theorem t_67256 : sub12 67256 := by unfold sub12; decide +kernel
private theorem t_303452 : sub12 303452 := by unfold sub12; decide +kernel
private theorem t_23516 : sub12 23516 := by unfold sub12; decide +kernel
private theorem t_259712 : sub12 259712 := by unfold sub12; decide +kernel
private theorem t_220346 : sub12 220346 := by unfold sub12; decide +kernel
private theorem t_338444 : sub12 338444 := by unfold sub12; decide +kernel
private theorem t_36638 : sub12 36638 := by unfold sub12; decide +kernel
private theorem t_154736 : sub12 154736 := by unfold sub12; decide +kernel
private theorem t_115370 : sub12 115370 := by unfold sub12; decide +kernel
private theorem t_351566 : sub12 351566 := by unfold sub12; decide +kernel
private theorem t_136754 : sub12 136754 := by unfold sub12; decide +kernel
private theorem t_254852 : sub12 254852 := by unfold sub12; decide +kernel
private theorem t_97388 : sub12 97388 := by unfold sub12; decide +kernel
private theorem t_215486 : sub12 215486 := by unfold sub12; decide +kernel
private theorem t_31778 : sub12 31778 := by unfold sub12; decide +kernel
private theorem t_267974 : sub12 267974 := by unfold sub12; decide +kernel
private theorem t_228608 : sub12 228608 := by unfold sub12; decide +kernel
private theorem t_346706 : sub12 346706 := by unfold sub12; decide +kernel
private theorem t_141128 : sub12 141128 := by unfold sub12; decide +kernel
private theorem t_259226 : sub12 259226 := by unfold sub12; decide +kernel
private theorem t_180494 : sub12 180494 := by unfold sub12; decide +kernel
private theorem t_298592 : sub12 298592 := by unfold sub12; decide +kernel
private theorem t_36152 : sub12 36152 := by unfold sub12; decide +kernel
private theorem t_272348 : sub12 272348 := by unfold sub12; decide +kernel
private theorem t_75518 : sub12 75518 := by unfold sub12; decide +kernel
private theorem t_311714 : sub12 311714 := by unfold sub12; decide +kernel
private theorem t_122174 : sub12 122174 := by unfold sub12; decide +kernel
private theorem t_240272 : sub12 240272 := by unfold sub12; decide +kernel
private theorem t_82808 : sub12 82808 := by unfold sub12; decide +kernel
private theorem t_200906 : sub12 200906 := by unfold sub12; decide +kernel
private theorem t_17198 : sub12 17198 := by unfold sub12; decide +kernel
private theorem t_253394 : sub12 253394 := by unfold sub12; decide +kernel
private theorem t_214028 : sub12 214028 := by unfold sub12; decide +kernel
private theorem t_332126 : sub12 332126 := by unfold sub12; decide +kernel
private theorem t_126548 : sub12 126548 := by unfold sub12; decide +kernel
private theorem t_244646 : sub12 244646 := by unfold sub12; decide +kernel
private theorem t_165914 : sub12 165914 := by unfold sub12; decide +kernel
private theorem t_284012 : sub12 284012 := by unfold sub12; decide +kernel
private theorem t_21572 : sub12 21572 := by unfold sub12; decide +kernel
private theorem t_257768 : sub12 257768 := by unfold sub12; decide +kernel
private theorem t_60938 : sub12 60938 := by unfold sub12; decide +kernel
private theorem t_297134 : sub12 297134 := by unfold sub12; decide +kernel
private def R_188 : List ℕ := [13310, 249506, 52676, 288872, 26432, 144530, 65798, 183896, 8936, 245132, 205766, 323864, 22058, 140156, 100790, 336986, 41012, 159110, 80378, 198476, 27890, 264086, 67256, 303452, 23516, 259712, 220346, 338444, 36638, 154736, 115370, 351566, 136754, 254852, 97388, 215486, 31778, 267974, 228608, 346706, 141128, 259226, 180494, 298592, 36152, 272348, 75518, 311714, 122174, 240272, 82808, 200906, 17198, 253394, 214028, 332126, 126548, 244646, 165914, 284012, 21572, 257768, 60938, 297134]
private theorem lift_188 : treeOk (fun r _ => decide (r ∈ R_188)) 6 729 486 s6 188 (powTwoMod M 9 188) = true := by unfold R_188; decide +kernel
private theorem all_188 : ∀ r ∈ R_188, sub12 r := (mem_cons_ok t_13310 (mem_cons_ok t_249506 (mem_cons_ok t_52676 (mem_cons_ok t_288872 (mem_cons_ok t_26432 (mem_cons_ok t_144530 (mem_cons_ok t_65798 (mem_cons_ok t_183896 (mem_cons_ok t_8936 (mem_cons_ok t_245132 (mem_cons_ok t_205766 (mem_cons_ok t_323864 (mem_cons_ok t_22058 (mem_cons_ok t_140156 (mem_cons_ok t_100790 (mem_cons_ok t_336986 (mem_cons_ok t_41012 (mem_cons_ok t_159110 (mem_cons_ok t_80378 (mem_cons_ok t_198476 (mem_cons_ok t_27890 (mem_cons_ok t_264086 (mem_cons_ok t_67256 (mem_cons_ok t_303452 (mem_cons_ok t_23516 (mem_cons_ok t_259712 (mem_cons_ok t_220346 (mem_cons_ok t_338444 (mem_cons_ok t_36638 (mem_cons_ok t_154736 (mem_cons_ok t_115370 (mem_cons_ok t_351566 (mem_cons_ok t_136754 (mem_cons_ok t_254852 (mem_cons_ok t_97388 (mem_cons_ok t_215486 (mem_cons_ok t_31778 (mem_cons_ok t_267974 (mem_cons_ok t_228608 (mem_cons_ok t_346706 (mem_cons_ok t_141128 (mem_cons_ok t_259226 (mem_cons_ok t_180494 (mem_cons_ok t_298592 (mem_cons_ok t_36152 (mem_cons_ok t_272348 (mem_cons_ok t_75518 (mem_cons_ok t_311714 (mem_cons_ok t_122174 (mem_cons_ok t_240272 (mem_cons_ok t_82808 (mem_cons_ok t_200906 (mem_cons_ok t_17198 (mem_cons_ok t_253394 (mem_cons_ok t_214028 (mem_cons_ok t_332126 (mem_cons_ok t_126548 (mem_cons_ok t_244646 (mem_cons_ok t_165914 (mem_cons_ok t_284012 (mem_cons_ok t_21572 (mem_cons_ok t_257768 (mem_cons_ok t_60938 (mem_cons_ok t_297134 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_123986 : sub12 123986 := by unfold sub12; decide +kernel
private theorem t_242084 : sub12 242084 := by unfold sub12; decide +kernel
private theorem t_84620 : sub12 84620 := by unfold sub12; decide +kernel
private theorem t_202718 : sub12 202718 := by unfold sub12; decide +kernel
private theorem t_19010 : sub12 19010 := by unfold sub12; decide +kernel
private theorem t_137108 : sub12 137108 := by unfold sub12; decide +kernel
private theorem t_97742 : sub12 97742 := by unfold sub12; decide +kernel
private theorem t_333938 : sub12 333938 := by unfold sub12; decide +kernel
private theorem t_167726 : sub12 167726 := by unfold sub12; decide +kernel
private theorem t_285824 : sub12 285824 := by unfold sub12; decide +kernel
private theorem t_207092 : sub12 207092 := by unfold sub12; decide +kernel
private theorem t_325190 : sub12 325190 := by unfold sub12; decide +kernel
private theorem t_62750 : sub12 62750 := by unfold sub12; decide +kernel
private theorem t_180848 : sub12 180848 := by unfold sub12; decide +kernel
private theorem t_102116 : sub12 102116 := by unfold sub12; decide +kernel
private theorem t_220214 : sub12 220214 := by unfold sub12; decide +kernel
private theorem t_7346 : sub12 7346 := by unfold sub12; decide +kernel
private theorem t_125444 : sub12 125444 := by unfold sub12; decide +kernel
private theorem t_46712 : sub12 46712 := by unfold sub12; decide +kernel
private theorem t_164810 : sub12 164810 := by unfold sub12; decide +kernel
private theorem t_151688 : sub12 151688 := by unfold sub12; decide +kernel
private theorem t_269786 : sub12 269786 := by unfold sub12; decide +kernel
private theorem t_112322 : sub12 112322 := by unfold sub12; decide +kernel
private theorem t_230420 : sub12 230420 := by unfold sub12; decide +kernel
private theorem t_129818 : sub12 129818 := by unfold sub12; decide +kernel
private theorem t_247916 : sub12 247916 := by unfold sub12; decide +kernel
private theorem t_90452 : sub12 90452 := by unfold sub12; decide +kernel
private theorem t_208550 : sub12 208550 := by unfold sub12; decide +kernel
private theorem t_195428 : sub12 195428 := by unfold sub12; decide +kernel
private theorem t_313526 : sub12 313526 := by unfold sub12; decide +kernel
private theorem t_234794 : sub12 234794 := by unfold sub12; decide +kernel
private theorem t_352892 : sub12 352892 := by unfold sub12; decide +kernel
private theorem t_158492 : sub12 158492 := by unfold sub12; decide +kernel
private theorem t_276590 : sub12 276590 := by unfold sub12; decide +kernel
private theorem t_197858 : sub12 197858 := by unfold sub12; decide +kernel
private theorem t_315956 : sub12 315956 := by unfold sub12; decide +kernel
private theorem t_53516 : sub12 53516 := by unfold sub12; decide +kernel
private theorem t_171614 : sub12 171614 := by unfold sub12; decide +kernel
private theorem t_92882 : sub12 92882 := by unfold sub12; decide +kernel
private theorem t_210980 : sub12 210980 := by unfold sub12; decide +kernel
private theorem t_9776 : sub12 9776 := by unfold sub12; decide +kernel
private theorem t_127874 : sub12 127874 := by unfold sub12; decide +kernel
private theorem t_88508 : sub12 88508 := by unfold sub12; decide +kernel
private theorem t_324704 : sub12 324704 := by unfold sub12; decide +kernel
private theorem t_75386 : sub12 75386 := by unfold sub12; decide +kernel
private theorem t_193484 : sub12 193484 := by unfold sub12; decide +kernel
private theorem t_114752 : sub12 114752 := by unfold sub12; decide +kernel
private theorem t_232850 : sub12 232850 := by unfold sub12; decide +kernel
private theorem t_120584 : sub12 120584 := by unfold sub12; decide +kernel
private theorem t_238682 : sub12 238682 := by unfold sub12; decide +kernel
private theorem t_81218 : sub12 81218 := by unfold sub12; decide +kernel
private theorem t_199316 : sub12 199316 := by unfold sub12; decide +kernel
private theorem t_186194 : sub12 186194 := by unfold sub12; decide +kernel
private theorem t_304292 : sub12 304292 := by unfold sub12; decide +kernel
private theorem t_225560 : sub12 225560 := by unfold sub12; decide +kernel
private theorem t_343658 : sub12 343658 := by unfold sub12; decide +kernel
private theorem t_142454 : sub12 142454 := by unfold sub12; decide +kernel
private theorem t_260552 : sub12 260552 := by unfold sub12; decide +kernel
private theorem t_103088 : sub12 103088 := by unfold sub12; decide +kernel
private theorem t_221186 : sub12 221186 := by unfold sub12; decide +kernel
private theorem t_37478 : sub12 37478 := by unfold sub12; decide +kernel
private theorem t_155576 : sub12 155576 := by unfold sub12; decide +kernel
private theorem t_116210 : sub12 116210 := by unfold sub12; decide +kernel
private theorem t_352406 : sub12 352406 := by unfold sub12; decide +kernel
private def R_56 : List ℕ := [123986, 242084, 84620, 202718, 19010, 137108, 97742, 333938, 167726, 285824, 207092, 325190, 62750, 180848, 102116, 220214, 7346, 125444, 46712, 164810, 151688, 269786, 112322, 230420, 129818, 247916, 90452, 208550, 195428, 313526, 234794, 352892, 158492, 276590, 197858, 315956, 53516, 171614, 92882, 210980, 9776, 127874, 88508, 324704, 75386, 193484, 114752, 232850, 120584, 238682, 81218, 199316, 186194, 304292, 225560, 343658, 142454, 260552, 103088, 221186, 37478, 155576, 116210, 352406]
private theorem lift_56 : treeOk (fun r _ => decide (r ∈ R_56)) 6 729 486 s6 56 (powTwoMod M 9 56) = true := by unfold R_56; decide +kernel
private theorem all_56 : ∀ r ∈ R_56, sub12 r := (mem_cons_ok t_123986 (mem_cons_ok t_242084 (mem_cons_ok t_84620 (mem_cons_ok t_202718 (mem_cons_ok t_19010 (mem_cons_ok t_137108 (mem_cons_ok t_97742 (mem_cons_ok t_333938 (mem_cons_ok t_167726 (mem_cons_ok t_285824 (mem_cons_ok t_207092 (mem_cons_ok t_325190 (mem_cons_ok t_62750 (mem_cons_ok t_180848 (mem_cons_ok t_102116 (mem_cons_ok t_220214 (mem_cons_ok t_7346 (mem_cons_ok t_125444 (mem_cons_ok t_46712 (mem_cons_ok t_164810 (mem_cons_ok t_151688 (mem_cons_ok t_269786 (mem_cons_ok t_112322 (mem_cons_ok t_230420 (mem_cons_ok t_129818 (mem_cons_ok t_247916 (mem_cons_ok t_90452 (mem_cons_ok t_208550 (mem_cons_ok t_195428 (mem_cons_ok t_313526 (mem_cons_ok t_234794 (mem_cons_ok t_352892 (mem_cons_ok t_158492 (mem_cons_ok t_276590 (mem_cons_ok t_197858 (mem_cons_ok t_315956 (mem_cons_ok t_53516 (mem_cons_ok t_171614 (mem_cons_ok t_92882 (mem_cons_ok t_210980 (mem_cons_ok t_9776 (mem_cons_ok t_127874 (mem_cons_ok t_88508 (mem_cons_ok t_324704 (mem_cons_ok t_75386 (mem_cons_ok t_193484 (mem_cons_ok t_114752 (mem_cons_ok t_232850 (mem_cons_ok t_120584 (mem_cons_ok t_238682 (mem_cons_ok t_81218 (mem_cons_ok t_199316 (mem_cons_ok t_186194 (mem_cons_ok t_304292 (mem_cons_ok t_225560 (mem_cons_ok t_343658 (mem_cons_ok t_142454 (mem_cons_ok t_260552 (mem_cons_ok t_103088 (mem_cons_ok t_221186 (mem_cons_ok t_37478 (mem_cons_ok t_155576 (mem_cons_ok t_116210 (mem_cons_ok t_352406 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13340 : sub12 13340 := by unfold sub12; decide +kernel
private theorem t_131438 : sub12 131438 := by unfold sub12; decide +kernel
private theorem t_92072 : sub12 92072 := by unfold sub12; decide +kernel
private theorem t_328268 : sub12 328268 := by unfold sub12; decide +kernel
private theorem t_26462 : sub12 26462 := by unfold sub12; decide +kernel
private theorem t_262658 : sub12 262658 := by unfold sub12; decide +kernel
private theorem t_223292 : sub12 223292 := by unfold sub12; decide +kernel
private theorem t_341390 : sub12 341390 := by unfold sub12; decide +kernel
private theorem t_8966 : sub12 8966 := by unfold sub12; decide +kernel
private theorem t_245162 : sub12 245162 := by unfold sub12; decide +kernel
private theorem t_48332 : sub12 48332 := by unfold sub12; decide +kernel
private theorem t_284528 : sub12 284528 := by unfold sub12; decide +kernel
private theorem t_140186 : sub12 140186 := by unfold sub12; decide +kernel
private theorem t_258284 : sub12 258284 := by unfold sub12; decide +kernel
private theorem t_179552 : sub12 179552 := by unfold sub12; decide +kernel
private theorem t_297650 : sub12 297650 := by unfold sub12; decide +kernel
private theorem t_1676 : sub12 1676 := by unfold sub12; decide +kernel
private theorem t_119774 : sub12 119774 := by unfold sub12; decide +kernel
private theorem t_41042 : sub12 41042 := by unfold sub12; decide +kernel
private theorem t_159140 : sub12 159140 := by unfold sub12; decide +kernel
private theorem t_14798 : sub12 14798 := by unfold sub12; decide +kernel
private theorem t_250994 : sub12 250994 := by unfold sub12; decide +kernel
private theorem t_54164 : sub12 54164 := by unfold sub12; decide +kernel
private theorem t_290360 : sub12 290360 := by unfold sub12; decide +kernel
private theorem t_167888 : sub12 167888 := by unfold sub12; decide +kernel
private theorem t_285986 : sub12 285986 := by unfold sub12; decide +kernel
private theorem t_207254 : sub12 207254 := by unfold sub12; decide +kernel
private theorem t_325352 : sub12 325352 := by unfold sub12; decide +kernel
private theorem t_36668 : sub12 36668 := by unfold sub12; decide +kernel
private theorem t_272864 : sub12 272864 := by unfold sub12; decide +kernel
private theorem t_76034 : sub12 76034 := by unfold sub12; decide +kernel
private theorem t_312230 : sub12 312230 := by unfold sub12; decide +kernel
private theorem t_40556 : sub12 40556 := by unfold sub12; decide +kernel
private theorem t_276752 : sub12 276752 := by unfold sub12; decide +kernel
private theorem t_79922 : sub12 79922 := by unfold sub12; decide +kernel
private theorem t_316118 : sub12 316118 := by unfold sub12; decide +kernel
private theorem t_27434 : sub12 27434 := by unfold sub12; decide +kernel
private theorem t_145532 : sub12 145532 := by unfold sub12; decide +kernel
private theorem t_66800 : sub12 66800 := by unfold sub12; decide +kernel
private theorem t_184898 : sub12 184898 := by unfold sub12; decide +kernel
private theorem t_5564 : sub12 5564 := by unfold sub12; decide +kernel
private theorem t_123662 : sub12 123662 := by unfold sub12; decide +kernel
private theorem t_44930 : sub12 44930 := by unfold sub12; decide +kernel
private theorem t_163028 : sub12 163028 := by unfold sub12; decide +kernel
private theorem t_149906 : sub12 149906 := by unfold sub12; decide +kernel
private theorem t_268004 : sub12 268004 := by unfold sub12; decide +kernel
private theorem t_110540 : sub12 110540 := by unfold sub12; decide +kernel
private theorem t_228638 : sub12 228638 := by unfold sub12; decide +kernel
private theorem t_122204 : sub12 122204 := by unfold sub12; decide +kernel
private theorem t_240302 : sub12 240302 := by unfold sub12; decide +kernel
private theorem t_82838 : sub12 82838 := by unfold sub12; decide +kernel
private theorem t_200936 : sub12 200936 := by unfold sub12; decide +kernel
private theorem t_17228 : sub12 17228 := by unfold sub12; decide +kernel
private theorem t_135326 : sub12 135326 := by unfold sub12; decide +kernel
private theorem t_95960 : sub12 95960 := by unfold sub12; decide +kernel
private theorem t_332156 : sub12 332156 := by unfold sub12; decide +kernel
private theorem t_12854 : sub12 12854 := by unfold sub12; decide +kernel
private theorem t_249050 : sub12 249050 := by unfold sub12; decide +kernel
private theorem t_52220 : sub12 52220 := by unfold sub12; decide +kernel
private theorem t_288416 : sub12 288416 := by unfold sub12; decide +kernel
private theorem t_39098 : sub12 39098 := by unfold sub12; decide +kernel
private theorem t_157196 : sub12 157196 := by unfold sub12; decide +kernel
private theorem t_117830 : sub12 117830 := by unfold sub12; decide +kernel
private theorem t_354026 : sub12 354026 := by unfold sub12; decide +kernel
private def R_218 : List ℕ := [13340, 131438, 92072, 328268, 26462, 262658, 223292, 341390, 8966, 245162, 48332, 284528, 140186, 258284, 179552, 297650, 1676, 119774, 41042, 159140, 14798, 250994, 54164, 290360, 167888, 285986, 207254, 325352, 36668, 272864, 76034, 312230, 40556, 276752, 79922, 316118, 27434, 145532, 66800, 184898, 5564, 123662, 44930, 163028, 149906, 268004, 110540, 228638, 122204, 240302, 82838, 200936, 17228, 135326, 95960, 332156, 12854, 249050, 52220, 288416, 39098, 157196, 117830, 354026]
private theorem lift_218 : treeOk (fun r _ => decide (r ∈ R_218)) 6 729 486 s6 218 (powTwoMod M 9 218) = true := by unfold R_218; decide +kernel
private theorem all_218 : ∀ r ∈ R_218, sub12 r := (mem_cons_ok t_13340 (mem_cons_ok t_131438 (mem_cons_ok t_92072 (mem_cons_ok t_328268 (mem_cons_ok t_26462 (mem_cons_ok t_262658 (mem_cons_ok t_223292 (mem_cons_ok t_341390 (mem_cons_ok t_8966 (mem_cons_ok t_245162 (mem_cons_ok t_48332 (mem_cons_ok t_284528 (mem_cons_ok t_140186 (mem_cons_ok t_258284 (mem_cons_ok t_179552 (mem_cons_ok t_297650 (mem_cons_ok t_1676 (mem_cons_ok t_119774 (mem_cons_ok t_41042 (mem_cons_ok t_159140 (mem_cons_ok t_14798 (mem_cons_ok t_250994 (mem_cons_ok t_54164 (mem_cons_ok t_290360 (mem_cons_ok t_167888 (mem_cons_ok t_285986 (mem_cons_ok t_207254 (mem_cons_ok t_325352 (mem_cons_ok t_36668 (mem_cons_ok t_272864 (mem_cons_ok t_76034 (mem_cons_ok t_312230 (mem_cons_ok t_40556 (mem_cons_ok t_276752 (mem_cons_ok t_79922 (mem_cons_ok t_316118 (mem_cons_ok t_27434 (mem_cons_ok t_145532 (mem_cons_ok t_66800 (mem_cons_ok t_184898 (mem_cons_ok t_5564 (mem_cons_ok t_123662 (mem_cons_ok t_44930 (mem_cons_ok t_163028 (mem_cons_ok t_149906 (mem_cons_ok t_268004 (mem_cons_ok t_110540 (mem_cons_ok t_228638 (mem_cons_ok t_122204 (mem_cons_ok t_240302 (mem_cons_ok t_82838 (mem_cons_ok t_200936 (mem_cons_ok t_17228 (mem_cons_ok t_135326 (mem_cons_ok t_95960 (mem_cons_ok t_332156 (mem_cons_ok t_12854 (mem_cons_ok t_249050 (mem_cons_ok t_52220 (mem_cons_ok t_288416 (mem_cons_ok t_39098 (mem_cons_ok t_157196 (mem_cons_ok t_117830 (mem_cons_ok t_354026 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_41372 : sub12 41372 := by unfold sub12; decide +kernel
private theorem t_277568 : sub12 277568 := by unfold sub12; decide +kernel
private theorem t_80738 : sub12 80738 := by unfold sub12; decide +kernel
private theorem t_316934 : sub12 316934 := by unfold sub12; decide +kernel
private theorem t_146348 : sub12 146348 := by unfold sub12; decide +kernel
private theorem t_264446 : sub12 264446 := by unfold sub12; decide +kernel
private theorem t_185714 : sub12 185714 := by unfold sub12; decide +kernel
private theorem t_303812 : sub12 303812 := by unfold sub12; decide +kernel
private theorem t_124478 : sub12 124478 := by unfold sub12; decide +kernel
private theorem t_242576 : sub12 242576 := by unfold sub12; decide +kernel
private theorem t_85112 : sub12 85112 := by unfold sub12; decide +kernel
private theorem t_203210 : sub12 203210 := by unfold sub12; decide +kernel
private theorem t_71990 : sub12 71990 := by unfold sub12; decide +kernel
private theorem t_308186 : sub12 308186 := by unfold sub12; decide +kernel
private theorem t_111356 : sub12 111356 := by unfold sub12; decide +kernel
private theorem t_347552 : sub12 347552 := by unfold sub12; decide +kernel
private theorem t_3464 : sub12 3464 := by unfold sub12; decide +kernel
private theorem t_121562 : sub12 121562 := by unfold sub12; decide +kernel
private theorem t_82196 : sub12 82196 := by unfold sub12; decide +kernel
private theorem t_318392 : sub12 318392 := by unfold sub12; decide +kernel
private theorem t_134684 : sub12 134684 := by unfold sub12; decide +kernel
private theorem t_252782 : sub12 252782 := by unfold sub12; decide +kernel
private theorem t_95318 : sub12 95318 := by unfold sub12; decide +kernel
private theorem t_213416 : sub12 213416 := by unfold sub12; decide +kernel
private theorem t_125936 : sub12 125936 := by unfold sub12; decide +kernel
private theorem t_244034 : sub12 244034 := by unfold sub12; decide +kernel
private theorem t_165302 : sub12 165302 := by unfold sub12; decide +kernel
private theorem t_283400 : sub12 283400 := by unfold sub12; decide +kernel
private theorem t_20960 : sub12 20960 := by unfold sub12; decide +kernel
private theorem t_257156 : sub12 257156 := by unfold sub12; decide +kernel
private theorem t_60326 : sub12 60326 := by unfold sub12; decide +kernel
private theorem t_296522 : sub12 296522 := by unfold sub12; decide +kernel
private theorem t_124964 : sub12 124964 := by unfold sub12; decide +kernel
private theorem t_243062 : sub12 243062 := by unfold sub12; decide +kernel
private theorem t_85598 : sub12 85598 := by unfold sub12; decide +kernel
private theorem t_203696 : sub12 203696 := by unfold sub12; decide +kernel
private theorem t_19988 : sub12 19988 := by unfold sub12; decide +kernel
private theorem t_256184 : sub12 256184 := by unfold sub12; decide +kernel
private theorem t_216818 : sub12 216818 := by unfold sub12; decide +kernel
private theorem t_334916 : sub12 334916 := by unfold sub12; decide +kernel
private theorem t_11240 : sub12 11240 := by unfold sub12; decide +kernel
private theorem t_247436 : sub12 247436 := by unfold sub12; decide +kernel
private theorem t_50606 : sub12 50606 := by unfold sub12; decide +kernel
private theorem t_286802 : sub12 286802 := by unfold sub12; decide +kernel
private theorem t_24362 : sub12 24362 := by unfold sub12; decide +kernel
private theorem t_142460 : sub12 142460 := by unfold sub12; decide +kernel
private theorem t_63728 : sub12 63728 := by unfold sub12; decide +kernel
private theorem t_181826 : sub12 181826 := by unfold sub12; decide +kernel
private theorem t_21446 : sub12 21446 := by unfold sub12; decide +kernel
private theorem t_257642 : sub12 257642 := by unfold sub12; decide +kernel
private theorem t_60812 : sub12 60812 := by unfold sub12; decide +kernel
private theorem t_297008 : sub12 297008 := by unfold sub12; decide +kernel
private theorem t_34568 : sub12 34568 := by unfold sub12; decide +kernel
private theorem t_152666 : sub12 152666 := by unfold sub12; decide +kernel
private theorem t_73934 : sub12 73934 := by unfold sub12; decide +kernel
private theorem t_192032 : sub12 192032 := by unfold sub12; decide +kernel
private theorem t_65186 : sub12 65186 := by unfold sub12; decide +kernel
private theorem t_183284 : sub12 183284 := by unfold sub12; decide +kernel
private theorem t_104552 : sub12 104552 := by unfold sub12; decide +kernel
private theorem t_222650 : sub12 222650 := by unfold sub12; decide +kernel
private theorem t_196406 : sub12 196406 := by unfold sub12; decide +kernel
private theorem t_314504 : sub12 314504 := by unfold sub12; decide +kernel
private theorem t_235772 : sub12 235772 := by unfold sub12; decide +kernel
private theorem t_353870 : sub12 353870 := by unfold sub12; decide +kernel
private def R_62 : List ℕ := [41372, 277568, 80738, 316934, 146348, 264446, 185714, 303812, 124478, 242576, 85112, 203210, 71990, 308186, 111356, 347552, 3464, 121562, 82196, 318392, 134684, 252782, 95318, 213416, 125936, 244034, 165302, 283400, 20960, 257156, 60326, 296522, 124964, 243062, 85598, 203696, 19988, 256184, 216818, 334916, 11240, 247436, 50606, 286802, 24362, 142460, 63728, 181826, 21446, 257642, 60812, 297008, 34568, 152666, 73934, 192032, 65186, 183284, 104552, 222650, 196406, 314504, 235772, 353870]
private theorem lift_62 : treeOk (fun r _ => decide (r ∈ R_62)) 6 729 486 s6 62 (powTwoMod M 9 62) = true := by unfold R_62; decide +kernel
private theorem all_62 : ∀ r ∈ R_62, sub12 r := (mem_cons_ok t_41372 (mem_cons_ok t_277568 (mem_cons_ok t_80738 (mem_cons_ok t_316934 (mem_cons_ok t_146348 (mem_cons_ok t_264446 (mem_cons_ok t_185714 (mem_cons_ok t_303812 (mem_cons_ok t_124478 (mem_cons_ok t_242576 (mem_cons_ok t_85112 (mem_cons_ok t_203210 (mem_cons_ok t_71990 (mem_cons_ok t_308186 (mem_cons_ok t_111356 (mem_cons_ok t_347552 (mem_cons_ok t_3464 (mem_cons_ok t_121562 (mem_cons_ok t_82196 (mem_cons_ok t_318392 (mem_cons_ok t_134684 (mem_cons_ok t_252782 (mem_cons_ok t_95318 (mem_cons_ok t_213416 (mem_cons_ok t_125936 (mem_cons_ok t_244034 (mem_cons_ok t_165302 (mem_cons_ok t_283400 (mem_cons_ok t_20960 (mem_cons_ok t_257156 (mem_cons_ok t_60326 (mem_cons_ok t_296522 (mem_cons_ok t_124964 (mem_cons_ok t_243062 (mem_cons_ok t_85598 (mem_cons_ok t_203696 (mem_cons_ok t_19988 (mem_cons_ok t_256184 (mem_cons_ok t_216818 (mem_cons_ok t_334916 (mem_cons_ok t_11240 (mem_cons_ok t_247436 (mem_cons_ok t_50606 (mem_cons_ok t_286802 (mem_cons_ok t_24362 (mem_cons_ok t_142460 (mem_cons_ok t_63728 (mem_cons_ok t_181826 (mem_cons_ok t_21446 (mem_cons_ok t_257642 (mem_cons_ok t_60812 (mem_cons_ok t_297008 (mem_cons_ok t_34568 (mem_cons_ok t_152666 (mem_cons_ok t_73934 (mem_cons_ok t_192032 (mem_cons_ok t_65186 (mem_cons_ok t_183284 (mem_cons_ok t_104552 (mem_cons_ok t_222650 (mem_cons_ok t_196406 (mem_cons_ok t_314504 (mem_cons_ok t_235772 (mem_cons_ok t_353870 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_131606 : sub12 131606 := by unfold sub12; decide +kernel
private theorem t_249704 : sub12 249704 := by unfold sub12; decide +kernel
private theorem t_170972 : sub12 170972 := by unfold sub12; decide +kernel
private theorem t_289070 : sub12 289070 := by unfold sub12; decide +kernel
private theorem t_26630 : sub12 26630 := by unfold sub12; decide +kernel
private theorem t_262826 : sub12 262826 := by unfold sub12; decide +kernel
private theorem t_65996 : sub12 65996 := by unfold sub12; decide +kernel
private theorem t_302192 : sub12 302192 := by unfold sub12; decide +kernel
private theorem t_9134 : sub12 9134 := by unfold sub12; decide +kernel
private theorem t_127232 : sub12 127232 := by unfold sub12; decide +kernel
private theorem t_87866 : sub12 87866 := by unfold sub12; decide +kernel
private theorem t_324062 : sub12 324062 := by unfold sub12; decide +kernel
private theorem t_140354 : sub12 140354 := by unfold sub12; decide +kernel
private theorem t_258452 : sub12 258452 := by unfold sub12; decide +kernel
private theorem t_100988 : sub12 100988 := by unfold sub12; decide +kernel
private theorem t_219086 : sub12 219086 := by unfold sub12; decide +kernel
private theorem t_119942 : sub12 119942 := by unfold sub12; decide +kernel
private theorem t_238040 : sub12 238040 := by unfold sub12; decide +kernel
private theorem t_80576 : sub12 80576 := by unfold sub12; decide +kernel
private theorem t_198674 : sub12 198674 := by unfold sub12; decide +kernel
private theorem t_67454 : sub12 67454 := by unfold sub12; decide +kernel
private theorem t_303650 : sub12 303650 := by unfold sub12; decide +kernel
private theorem t_106820 : sub12 106820 := by unfold sub12; decide +kernel
private theorem t_343016 : sub12 343016 := by unfold sub12; decide +kernel
private theorem t_141812 : sub12 141812 := by unfold sub12; decide +kernel
private theorem t_259910 : sub12 259910 := by unfold sub12; decide +kernel
private theorem t_181178 : sub12 181178 := by unfold sub12; decide +kernel
private theorem t_299276 : sub12 299276 := by unfold sub12; decide +kernel
private theorem t_36836 : sub12 36836 := by unfold sub12; decide +kernel
private theorem t_273032 : sub12 273032 := by unfold sub12; decide +kernel
private theorem t_76202 : sub12 76202 := by unfold sub12; decide +kernel
private theorem t_312398 : sub12 312398 := by unfold sub12; decide +kernel
private theorem t_158336 : sub12 158336 := by unfold sub12; decide +kernel
private theorem t_276434 : sub12 276434 := by unfold sub12; decide +kernel
private theorem t_197702 : sub12 197702 := by unfold sub12; decide +kernel
private theorem t_315800 : sub12 315800 := by unfold sub12; decide +kernel
private theorem t_27116 : sub12 27116 := by unfold sub12; decide +kernel
private theorem t_145214 : sub12 145214 := by unfold sub12; decide +kernel
private theorem t_66482 : sub12 66482 := by unfold sub12; decide +kernel
private theorem t_184580 : sub12 184580 := by unfold sub12; decide +kernel
private theorem t_5246 : sub12 5246 := by unfold sub12; decide +kernel
private theorem t_123344 : sub12 123344 := by unfold sub12; decide +kernel
private theorem t_83978 : sub12 83978 := by unfold sub12; decide +kernel
private theorem t_320174 : sub12 320174 := by unfold sub12; decide +kernel
private theorem t_188954 : sub12 188954 := by unfold sub12; decide +kernel
private theorem t_307052 : sub12 307052 := by unfold sub12; decide +kernel
private theorem t_228320 : sub12 228320 := by unfold sub12; decide +kernel
private theorem t_346418 : sub12 346418 := by unfold sub12; decide +kernel
private theorem t_2330 : sub12 2330 := by unfold sub12; decide +kernel
private theorem t_238526 : sub12 238526 := by unfold sub12; decide +kernel
private theorem t_199160 : sub12 199160 := by unfold sub12; decide +kernel
private theorem t_317258 : sub12 317258 := by unfold sub12; decide +kernel
private theorem t_15452 : sub12 15452 := by unfold sub12; decide +kernel
private theorem t_133550 : sub12 133550 := by unfold sub12; decide +kernel
private theorem t_94184 : sub12 94184 := by unfold sub12; decide +kernel
private theorem t_330380 : sub12 330380 := by unfold sub12; decide +kernel
private theorem t_6704 : sub12 6704 := by unfold sub12; decide +kernel
private theorem t_124802 : sub12 124802 := by unfold sub12; decide +kernel
private theorem t_46070 : sub12 46070 := by unfold sub12; decide +kernel
private theorem t_164168 : sub12 164168 := by unfold sub12; decide +kernel
private theorem t_137924 : sub12 137924 := by unfold sub12; decide +kernel
private theorem t_256022 : sub12 256022 := by unfold sub12; decide +kernel
private theorem t_177290 : sub12 177290 := by unfold sub12; decide +kernel
private theorem t_295388 : sub12 295388 := by unfold sub12; decide +kernel
private def R_386 : List ℕ := [131606, 249704, 170972, 289070, 26630, 262826, 65996, 302192, 9134, 127232, 87866, 324062, 140354, 258452, 100988, 219086, 119942, 238040, 80576, 198674, 67454, 303650, 106820, 343016, 141812, 259910, 181178, 299276, 36836, 273032, 76202, 312398, 158336, 276434, 197702, 315800, 27116, 145214, 66482, 184580, 5246, 123344, 83978, 320174, 188954, 307052, 228320, 346418, 2330, 238526, 199160, 317258, 15452, 133550, 94184, 330380, 6704, 124802, 46070, 164168, 137924, 256022, 177290, 295388]
private theorem lift_386 : treeOk (fun r _ => decide (r ∈ R_386)) 6 729 486 s6 386 (powTwoMod M 9 386) = true := by unfold R_386; decide +kernel
private theorem all_386 : ∀ r ∈ R_386, sub12 r := (mem_cons_ok t_131606 (mem_cons_ok t_249704 (mem_cons_ok t_170972 (mem_cons_ok t_289070 (mem_cons_ok t_26630 (mem_cons_ok t_262826 (mem_cons_ok t_65996 (mem_cons_ok t_302192 (mem_cons_ok t_9134 (mem_cons_ok t_127232 (mem_cons_ok t_87866 (mem_cons_ok t_324062 (mem_cons_ok t_140354 (mem_cons_ok t_258452 (mem_cons_ok t_100988 (mem_cons_ok t_219086 (mem_cons_ok t_119942 (mem_cons_ok t_238040 (mem_cons_ok t_80576 (mem_cons_ok t_198674 (mem_cons_ok t_67454 (mem_cons_ok t_303650 (mem_cons_ok t_106820 (mem_cons_ok t_343016 (mem_cons_ok t_141812 (mem_cons_ok t_259910 (mem_cons_ok t_181178 (mem_cons_ok t_299276 (mem_cons_ok t_36836 (mem_cons_ok t_273032 (mem_cons_ok t_76202 (mem_cons_ok t_312398 (mem_cons_ok t_158336 (mem_cons_ok t_276434 (mem_cons_ok t_197702 (mem_cons_ok t_315800 (mem_cons_ok t_27116 (mem_cons_ok t_145214 (mem_cons_ok t_66482 (mem_cons_ok t_184580 (mem_cons_ok t_5246 (mem_cons_ok t_123344 (mem_cons_ok t_83978 (mem_cons_ok t_320174 (mem_cons_ok t_188954 (mem_cons_ok t_307052 (mem_cons_ok t_228320 (mem_cons_ok t_346418 (mem_cons_ok t_2330 (mem_cons_ok t_238526 (mem_cons_ok t_199160 (mem_cons_ok t_317258 (mem_cons_ok t_15452 (mem_cons_ok t_133550 (mem_cons_ok t_94184 (mem_cons_ok t_330380 (mem_cons_ok t_6704 (mem_cons_ok t_124802 (mem_cons_ok t_46070 (mem_cons_ok t_164168 (mem_cons_ok t_137924 (mem_cons_ok t_256022 (mem_cons_ok t_177290 (mem_cons_ok t_295388 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_118170 : sub12 118170 := by unfold sub12; decide +kernel
private theorem t_236268 : sub12 236268 := by unfold sub12; decide +kernel
private theorem t_78804 : sub12 78804 := by unfold sub12; decide +kernel
private theorem t_315000 : sub12 315000 := by unfold sub12; decide +kernel
private theorem t_13194 : sub12 13194 := by unfold sub12; decide +kernel
private theorem t_249390 : sub12 249390 := by unfold sub12; decide +kernel
private theorem t_52560 : sub12 52560 := by unfold sub12; decide +kernel
private theorem t_170658 : sub12 170658 := by unfold sub12; decide +kernel
private theorem t_175032 : sub12 175032 := by unfold sub12; decide +kernel
private theorem t_293130 : sub12 293130 := by unfold sub12; decide +kernel
private theorem t_96300 : sub12 96300 := by unfold sub12; decide +kernel
private theorem t_332496 : sub12 332496 := by unfold sub12; decide +kernel
private theorem t_30690 : sub12 30690 := by unfold sub12; decide +kernel
private theorem t_266886 : sub12 266886 := by unfold sub12; decide +kernel
private theorem t_109422 : sub12 109422 := by unfold sub12; decide +kernel
private theorem t_227520 : sub12 227520 := by unfold sub12; decide +kernel
private theorem t_7362 : sub12 7362 := by unfold sub12; decide +kernel
private theorem t_243558 : sub12 243558 := by unfold sub12; decide +kernel
private theorem t_46728 : sub12 46728 := by unfold sub12; decide +kernel
private theorem t_164826 : sub12 164826 := by unfold sub12; decide +kernel
private theorem t_177948 : sub12 177948 := by unfold sub12; decide +kernel
private theorem t_296046 : sub12 296046 := by unfold sub12; decide +kernel
private theorem t_99216 : sub12 99216 := by unfold sub12; decide +kernel
private theorem t_335412 : sub12 335412 := by unfold sub12; decide +kernel
private theorem t_24858 : sub12 24858 := by unfold sub12; decide +kernel
private theorem t_261054 : sub12 261054 := by unfold sub12; decide +kernel
private theorem t_103590 : sub12 103590 := by unfold sub12; decide +kernel
private theorem t_221688 : sub12 221688 := by unfold sub12; decide +kernel
private theorem t_37980 : sub12 37980 := by unfold sub12; decide +kernel
private theorem t_156078 : sub12 156078 := by unfold sub12; decide +kernel
private theorem t_195444 : sub12 195444 := by unfold sub12; decide +kernel
private theorem t_313542 : sub12 313542 := by unfold sub12; decide +kernel
private theorem t_1044 : sub12 1044 := by unfold sub12; decide +kernel
private theorem t_237240 : sub12 237240 := by unfold sub12; decide +kernel
private theorem t_79776 : sub12 79776 := by unfold sub12; decide +kernel
private theorem t_197874 : sub12 197874 := by unfold sub12; decide +kernel
private theorem t_14166 : sub12 14166 := by unfold sub12; decide +kernel
private theorem t_132264 : sub12 132264 := by unfold sub12; decide +kernel
private theorem t_171630 : sub12 171630 := by unfold sub12; decide +kernel
private theorem t_289728 : sub12 289728 := by unfold sub12; decide +kernel
private theorem t_22914 : sub12 22914 := by unfold sub12; decide +kernel
private theorem t_141012 : sub12 141012 := by unfold sub12; decide +kernel
private theorem t_219744 : sub12 219744 := by unfold sub12; decide +kernel
private theorem t_337842 : sub12 337842 := by unfold sub12; decide +kernel
private theorem t_154134 : sub12 154134 := by unfold sub12; decide +kernel
private theorem t_272232 : sub12 272232 := by unfold sub12; decide +kernel
private theorem t_75402 : sub12 75402 := by unfold sub12; decide +kernel
private theorem t_311598 : sub12 311598 := by unfold sub12; decide +kernel
private theorem t_54990 : sub12 54990 := by unfold sub12; decide +kernel
private theorem t_291186 : sub12 291186 := by unfold sub12; decide +kernel
private theorem t_94356 : sub12 94356 := by unfold sub12; decide +kernel
private theorem t_212454 : sub12 212454 := by unfold sub12; decide +kernel
private theorem t_28746 : sub12 28746 := by unfold sub12; decide +kernel
private theorem t_146844 : sub12 146844 := by unfold sub12; decide +kernel
private theorem t_225576 : sub12 225576 := by unfold sub12; decide +kernel
private theorem t_343674 : sub12 343674 := by unfold sub12; decide +kernel
private theorem t_6876 : sub12 6876 := by unfold sub12; decide +kernel
private theorem t_243072 : sub12 243072 := by unfold sub12; decide +kernel
private theorem t_85608 : sub12 85608 := by unfold sub12; decide +kernel
private theorem t_203706 : sub12 203706 := by unfold sub12; decide +kernel
private theorem t_151218 : sub12 151218 := by unfold sub12; decide +kernel
private theorem t_269316 : sub12 269316 := by unfold sub12; decide +kernel
private theorem t_72486 : sub12 72486 := by unfold sub12; decide +kernel
private theorem t_308682 : sub12 308682 := by unfold sub12; decide +kernel
private def R_72 : List ℕ := [118170, 236268, 78804, 315000, 13194, 249390, 52560, 170658, 175032, 293130, 96300, 332496, 30690, 266886, 109422, 227520, 7362, 243558, 46728, 164826, 177948, 296046, 99216, 335412, 24858, 261054, 103590, 221688, 37980, 156078, 195444, 313542, 1044, 237240, 79776, 197874, 14166, 132264, 171630, 289728, 22914, 141012, 219744, 337842, 154134, 272232, 75402, 311598, 54990, 291186, 94356, 212454, 28746, 146844, 225576, 343674, 6876, 243072, 85608, 203706, 151218, 269316, 72486, 308682]
private theorem lift_72 : treeOk (fun r _ => decide (r ∈ R_72)) 6 729 486 s6 72 (powTwoMod M 9 72) = true := by unfold R_72; decide +kernel
private theorem all_72 : ∀ r ∈ R_72, sub12 r := (mem_cons_ok t_118170 (mem_cons_ok t_236268 (mem_cons_ok t_78804 (mem_cons_ok t_315000 (mem_cons_ok t_13194 (mem_cons_ok t_249390 (mem_cons_ok t_52560 (mem_cons_ok t_170658 (mem_cons_ok t_175032 (mem_cons_ok t_293130 (mem_cons_ok t_96300 (mem_cons_ok t_332496 (mem_cons_ok t_30690 (mem_cons_ok t_266886 (mem_cons_ok t_109422 (mem_cons_ok t_227520 (mem_cons_ok t_7362 (mem_cons_ok t_243558 (mem_cons_ok t_46728 (mem_cons_ok t_164826 (mem_cons_ok t_177948 (mem_cons_ok t_296046 (mem_cons_ok t_99216 (mem_cons_ok t_335412 (mem_cons_ok t_24858 (mem_cons_ok t_261054 (mem_cons_ok t_103590 (mem_cons_ok t_221688 (mem_cons_ok t_37980 (mem_cons_ok t_156078 (mem_cons_ok t_195444 (mem_cons_ok t_313542 (mem_cons_ok t_1044 (mem_cons_ok t_237240 (mem_cons_ok t_79776 (mem_cons_ok t_197874 (mem_cons_ok t_14166 (mem_cons_ok t_132264 (mem_cons_ok t_171630 (mem_cons_ok t_289728 (mem_cons_ok t_22914 (mem_cons_ok t_141012 (mem_cons_ok t_219744 (mem_cons_ok t_337842 (mem_cons_ok t_154134 (mem_cons_ok t_272232 (mem_cons_ok t_75402 (mem_cons_ok t_311598 (mem_cons_ok t_54990 (mem_cons_ok t_291186 (mem_cons_ok t_94356 (mem_cons_ok t_212454 (mem_cons_ok t_28746 (mem_cons_ok t_146844 (mem_cons_ok t_225576 (mem_cons_ok t_343674 (mem_cons_ok t_6876 (mem_cons_ok t_243072 (mem_cons_ok t_85608 (mem_cons_ok t_203706 (mem_cons_ok t_151218 (mem_cons_ok t_269316 (mem_cons_ok t_72486 (mem_cons_ok t_308682 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_14976 : sub12 14976 := by unfold sub12; decide +kernel
private theorem t_133074 : sub12 133074 := by unfold sub12; decide +kernel
private theorem t_172440 : sub12 172440 := by unfold sub12; decide +kernel
private theorem t_290538 : sub12 290538 := by unfold sub12; decide +kernel
private theorem t_67464 : sub12 67464 := by unfold sub12; decide +kernel
private theorem t_303660 : sub12 303660 := by unfold sub12; decide +kernel
private theorem t_106830 : sub12 106830 := by unfold sub12; decide +kernel
private theorem t_224928 : sub12 224928 := by unfold sub12; decide +kernel
private theorem t_163692 : sub12 163692 := by unfold sub12; decide +kernel
private theorem t_281790 : sub12 281790 := by unfold sub12; decide +kernel
private theorem t_84960 : sub12 84960 := by unfold sub12; decide +kernel
private theorem t_321156 : sub12 321156 := by unfold sub12; decide +kernel
private theorem t_32472 : sub12 32472 := by unfold sub12; decide +kernel
private theorem t_150570 : sub12 150570 := by unfold sub12; decide +kernel
private theorem t_229302 : sub12 229302 := by unfold sub12; decide +kernel
private theorem t_347400 : sub12 347400 := by unfold sub12; decide +kernel
private theorem t_7686 : sub12 7686 := by unfold sub12; decide +kernel
private theorem t_243882 : sub12 243882 := by unfold sub12; decide +kernel
private theorem t_86418 : sub12 86418 := by unfold sub12; decide +kernel
private theorem t_204516 : sub12 204516 := by unfold sub12; decide +kernel
private theorem t_20808 : sub12 20808 := by unfold sub12; decide +kernel
private theorem t_138906 : sub12 138906 := by unfold sub12; decide +kernel
private theorem t_178272 : sub12 178272 := by unfold sub12; decide +kernel
private theorem t_296370 : sub12 296370 := by unfold sub12; decide +kernel
private theorem t_64548 : sub12 64548 := by unfold sub12; decide +kernel
private theorem t_300744 : sub12 300744 := by unfold sub12; decide +kernel
private theorem t_103914 : sub12 103914 := by unfold sub12; decide +kernel
private theorem t_222012 : sub12 222012 := by unfold sub12; decide +kernel
private theorem t_38304 : sub12 38304 := by unfold sub12; decide +kernel
private theorem t_156402 : sub12 156402 := by unfold sub12; decide +kernel
private theorem t_235134 : sub12 235134 := by unfold sub12; decide +kernel
private theorem t_353232 : sub12 353232 := by unfold sub12; decide +kernel
private theorem t_162720 : sub12 162720 := by unfold sub12; decide +kernel
private theorem t_280818 : sub12 280818 := by unfold sub12; decide +kernel
private theorem t_83988 : sub12 83988 := by unfold sub12; decide +kernel
private theorem t_320184 : sub12 320184 := by unfold sub12; decide +kernel
private theorem t_31500 : sub12 31500 := by unfold sub12; decide +kernel
private theorem t_149598 : sub12 149598 := by unfold sub12; decide +kernel
private theorem t_228330 : sub12 228330 := by unfold sub12; decide +kernel
private theorem t_346428 : sub12 346428 := by unfold sub12; decide +kernel
private theorem t_9630 : sub12 9630 := by unfold sub12; decide +kernel
private theorem t_245826 : sub12 245826 := by unfold sub12; decide +kernel
private theorem t_88362 : sub12 88362 := by unfold sub12; decide +kernel
private theorem t_206460 : sub12 206460 := by unfold sub12; decide +kernel
private theorem t_22752 : sub12 22752 := by unfold sub12; decide +kernel
private theorem t_140850 : sub12 140850 := by unfold sub12; decide +kernel
private theorem t_180216 : sub12 180216 := by unfold sub12; decide +kernel
private theorem t_298314 : sub12 298314 := by unfold sub12; decide +kernel
private theorem t_16920 : sub12 16920 := by unfold sub12; decide +kernel
private theorem t_135018 : sub12 135018 := by unfold sub12; decide +kernel
private theorem t_174384 : sub12 174384 := by unfold sub12; decide +kernel
private theorem t_292482 : sub12 292482 := by unfold sub12; decide +kernel
private theorem t_69408 : sub12 69408 := by unfold sub12; decide +kernel
private theorem t_305604 : sub12 305604 := by unfold sub12; decide +kernel
private theorem t_108774 : sub12 108774 := by unfold sub12; decide +kernel
private theorem t_226872 : sub12 226872 := by unfold sub12; decide +kernel
private theorem t_12546 : sub12 12546 := by unfold sub12; decide +kernel
private theorem t_248742 : sub12 248742 := by unfold sub12; decide +kernel
private theorem t_91278 : sub12 91278 := by unfold sub12; decide +kernel
private theorem t_209376 : sub12 209376 := by unfold sub12; decide +kernel
private theorem t_156888 : sub12 156888 := by unfold sub12; decide +kernel
private theorem t_274986 : sub12 274986 := by unfold sub12; decide +kernel
private theorem t_78156 : sub12 78156 := by unfold sub12; decide +kernel
private theorem t_314352 : sub12 314352 := by unfold sub12; decide +kernel
private def R_396 : List ℕ := [14976, 133074, 172440, 290538, 67464, 303660, 106830, 224928, 163692, 281790, 84960, 321156, 32472, 150570, 229302, 347400, 7686, 243882, 86418, 204516, 20808, 138906, 178272, 296370, 64548, 300744, 103914, 222012, 38304, 156402, 235134, 353232, 162720, 280818, 83988, 320184, 31500, 149598, 228330, 346428, 9630, 245826, 88362, 206460, 22752, 140850, 180216, 298314, 16920, 135018, 174384, 292482, 69408, 305604, 108774, 226872, 12546, 248742, 91278, 209376, 156888, 274986, 78156, 314352]
private theorem lift_396 : treeOk (fun r _ => decide (r ∈ R_396)) 6 729 486 s6 396 (powTwoMod M 9 396) = true := by unfold R_396; decide +kernel
private theorem all_396 : ∀ r ∈ R_396, sub12 r := (mem_cons_ok t_14976 (mem_cons_ok t_133074 (mem_cons_ok t_172440 (mem_cons_ok t_290538 (mem_cons_ok t_67464 (mem_cons_ok t_303660 (mem_cons_ok t_106830 (mem_cons_ok t_224928 (mem_cons_ok t_163692 (mem_cons_ok t_281790 (mem_cons_ok t_84960 (mem_cons_ok t_321156 (mem_cons_ok t_32472 (mem_cons_ok t_150570 (mem_cons_ok t_229302 (mem_cons_ok t_347400 (mem_cons_ok t_7686 (mem_cons_ok t_243882 (mem_cons_ok t_86418 (mem_cons_ok t_204516 (mem_cons_ok t_20808 (mem_cons_ok t_138906 (mem_cons_ok t_178272 (mem_cons_ok t_296370 (mem_cons_ok t_64548 (mem_cons_ok t_300744 (mem_cons_ok t_103914 (mem_cons_ok t_222012 (mem_cons_ok t_38304 (mem_cons_ok t_156402 (mem_cons_ok t_235134 (mem_cons_ok t_353232 (mem_cons_ok t_162720 (mem_cons_ok t_280818 (mem_cons_ok t_83988 (mem_cons_ok t_320184 (mem_cons_ok t_31500 (mem_cons_ok t_149598 (mem_cons_ok t_228330 (mem_cons_ok t_346428 (mem_cons_ok t_9630 (mem_cons_ok t_245826 (mem_cons_ok t_88362 (mem_cons_ok t_206460 (mem_cons_ok t_22752 (mem_cons_ok t_140850 (mem_cons_ok t_180216 (mem_cons_ok t_298314 (mem_cons_ok t_16920 (mem_cons_ok t_135018 (mem_cons_ok t_174384 (mem_cons_ok t_292482 (mem_cons_ok t_69408 (mem_cons_ok t_305604 (mem_cons_ok t_108774 (mem_cons_ok t_226872 (mem_cons_ok t_12546 (mem_cons_ok t_248742 (mem_cons_ok t_91278 (mem_cons_ok t_209376 (mem_cons_ok t_156888 (mem_cons_ok t_274986 (mem_cons_ok t_78156 (mem_cons_ok t_314352 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift1_26 : treeOk (fun r _ => decide (r = 26 ∨ r = 188)) 1 243 162 s5 26 (powTwoMod M 8 26) = true := by decide +kernel
private theorem lift1_56 : treeOk (fun r _ => decide (r = 56 ∨ r = 218)) 1 243 162 s5 56 (powTwoMod M 8 56) = true := by decide +kernel
private theorem lift1_62 : treeOk (fun r _ => decide (r = 62 ∨ r = 386)) 1 243 162 s5 62 (powTwoMod M 8 62) = true := by decide +kernel
private theorem lift1_72 : treeOk (fun r _ => decide (r = 72 ∨ r = 396)) 1 243 162 s5 72 (powTwoMod M 8 72) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi hr
  have hlt : n < 774840978 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h26 | h56 | h62 | h72
  · exact row162_sound 26 (by decide) 26 188 lift1_26 n h26
      (fun hm => row486_sound 26 (by decide) R_26 lift_26 all_26 n hm hlo hlt)
      (fun hm => row486_sound 188 (by decide) R_188 lift_188 all_188 n hm hlo hlt)
  · exact row162_sound 56 (by decide) 56 218 lift1_56 n h56
      (fun hm => row486_sound 56 (by decide) R_56 lift_56 all_56 n hm hlo hlt)
      (fun hm => row486_sound 218 (by decide) R_218 lift_218 all_218 n hm hlo hlt)
  · exact row162_sound 62 (by decide) 62 386 lift1_62 n h62
      (fun hm => row486_sound 62 (by decide) R_62 lift_62 all_62 n hm hlo hlt)
      (fun hm => row486_sound 386 (by decide) R_386 lift_386 all_386 n hm hlo hlt)
  · exact row162_sound 72 (by decide) 72 396 lift1_72 n h72
      (fun hm => row486_sound 72 (by decide) R_72 lift_72 all_72 n hm hlo hlt)
      (fun hm => row486_sound 396 (by decide) R_396 lift_396 all_396 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2.main
