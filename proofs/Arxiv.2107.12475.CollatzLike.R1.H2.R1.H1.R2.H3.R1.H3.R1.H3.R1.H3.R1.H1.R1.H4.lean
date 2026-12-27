import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.
Verifies exponents in (258280326, 774840978] for classes [96, 126, 150] mod 162
via a Hensel lifting tree modulo 3 ^ 56.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4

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

private theorem t_41568 : sub12 41568 := by unfold sub12; decide +kernel
private theorem t_277764 : sub12 277764 := by unfold sub12; decide +kernel
private theorem t_80934 : sub12 80934 := by unfold sub12; decide +kernel
private theorem t_199032 : sub12 199032 := by unfold sub12; decide +kernel
private theorem t_28446 : sub12 28446 := by unfold sub12; decide +kernel
private theorem t_264642 : sub12 264642 := by unfold sub12; decide +kernel
private theorem t_107178 : sub12 107178 := by unfold sub12; decide +kernel
private theorem t_225276 : sub12 225276 := by unfold sub12; decide +kernel
private theorem t_164040 : sub12 164040 := by unfold sub12; decide +kernel
private theorem t_282138 : sub12 282138 := by unfold sub12; decide +kernel
private theorem t_85308 : sub12 85308 := by unfold sub12; decide +kernel
private theorem t_321504 : sub12 321504 := by unfold sub12; decide +kernel
private theorem t_137796 : sub12 137796 := by unfold sub12; decide +kernel
private theorem t_255894 : sub12 255894 := by unfold sub12; decide +kernel
private theorem t_98430 : sub12 98430 := by unfold sub12; decide +kernel
private theorem t_334626 : sub12 334626 := by unfold sub12; decide +kernel
private theorem t_8034 : sub12 8034 := by unfold sub12; decide +kernel
private theorem t_126132 : sub12 126132 := by unfold sub12; decide +kernel
private theorem t_165498 : sub12 165498 := by unfold sub12; decide +kernel
private theorem t_283596 : sub12 283596 := by unfold sub12; decide +kernel
private theorem t_178620 : sub12 178620 := by unfold sub12; decide +kernel
private theorem t_296718 : sub12 296718 := by unfold sub12; decide +kernel
private theorem t_99888 : sub12 99888 := by unfold sub12; decide +kernel
private theorem t_336084 : sub12 336084 := by unfold sub12; decide +kernel
private theorem t_64896 : sub12 64896 := by unfold sub12; decide +kernel
private theorem t_182994 : sub12 182994 := by unfold sub12; decide +kernel
private theorem t_222360 : sub12 222360 := by unfold sub12; decide +kernel
private theorem t_340458 : sub12 340458 := by unfold sub12; decide +kernel
private theorem t_38652 : sub12 38652 := by unfold sub12; decide +kernel
private theorem t_156750 : sub12 156750 := by unfold sub12; decide +kernel
private theorem t_235482 : sub12 235482 := by unfold sub12; decide +kernel
private theorem t_353580 : sub12 353580 := by unfold sub12; decide +kernel
private theorem t_14352 : sub12 14352 := by unfold sub12; decide +kernel
private theorem t_132450 : sub12 132450 := by unfold sub12; decide +kernel
private theorem t_211182 : sub12 211182 := by unfold sub12; decide +kernel
private theorem t_329280 : sub12 329280 := by unfold sub12; decide +kernel
private theorem t_27474 : sub12 27474 := by unfold sub12; decide +kernel
private theorem t_145572 : sub12 145572 := by unfold sub12; decide +kernel
private theorem t_184938 : sub12 184938 := by unfold sub12; decide +kernel
private theorem t_303036 : sub12 303036 := by unfold sub12; decide +kernel
private theorem t_5604 : sub12 5604 := by unfold sub12; decide +kernel
private theorem t_241800 : sub12 241800 := by unfold sub12; decide +kernel
private theorem t_84336 : sub12 84336 := by unfold sub12; decide +kernel
private theorem t_202434 : sub12 202434 := by unfold sub12; decide +kernel
private theorem t_31848 : sub12 31848 := by unfold sub12; decide +kernel
private theorem t_268044 : sub12 268044 := by unfold sub12; decide +kernel
private theorem t_71214 : sub12 71214 := by unfold sub12; decide +kernel
private theorem t_189312 : sub12 189312 := by unfold sub12; decide +kernel
private theorem t_126618 : sub12 126618 := by unfold sub12; decide +kernel
private theorem t_244716 : sub12 244716 := by unfold sub12; decide +kernel
private theorem t_47886 : sub12 47886 := by unfold sub12; decide +kernel
private theorem t_284082 : sub12 284082 := by unfold sub12; decide +kernel
private theorem t_74130 : sub12 74130 := by unfold sub12; decide +kernel
private theorem t_310326 : sub12 310326 := by unfold sub12; decide +kernel
private theorem t_113496 : sub12 113496 := by unfold sub12; decide +kernel
private theorem t_231594 : sub12 231594 := by unfold sub12; decide +kernel
private theorem t_12894 : sub12 12894 := by unfold sub12; decide +kernel
private theorem t_130992 : sub12 130992 := by unfold sub12; decide +kernel
private theorem t_170358 : sub12 170358 := by unfold sub12; decide +kernel
private theorem t_288456 : sub12 288456 := by unfold sub12; decide +kernel
private theorem t_183480 : sub12 183480 := by unfold sub12; decide +kernel
private theorem t_301578 : sub12 301578 := by unfold sub12; decide +kernel
private theorem t_104748 : sub12 104748 := by unfold sub12; decide +kernel
private theorem t_340944 : sub12 340944 := by unfold sub12; decide +kernel
private def R_258 : List ℕ := [41568, 277764, 80934, 199032, 28446, 264642, 107178, 225276, 164040, 282138, 85308, 321504, 137796, 255894, 98430, 334626, 8034, 126132, 165498, 283596, 178620, 296718, 99888, 336084, 64896, 182994, 222360, 340458, 38652, 156750, 235482, 353580, 14352, 132450, 211182, 329280, 27474, 145572, 184938, 303036, 5604, 241800, 84336, 202434, 31848, 268044, 71214, 189312, 126618, 244716, 47886, 284082, 74130, 310326, 113496, 231594, 12894, 130992, 170358, 288456, 183480, 301578, 104748, 340944]
private theorem lift_258 : treeOk (fun r _ => decide (r ∈ R_258)) 6 729 486 s6 258 (powTwoMod M 9 258) = true := by unfold R_258; decide +kernel
private theorem all_258 : ∀ r ∈ R_258, sub12 r := (mem_cons_ok t_41568 (mem_cons_ok t_277764 (mem_cons_ok t_80934 (mem_cons_ok t_199032 (mem_cons_ok t_28446 (mem_cons_ok t_264642 (mem_cons_ok t_107178 (mem_cons_ok t_225276 (mem_cons_ok t_164040 (mem_cons_ok t_282138 (mem_cons_ok t_85308 (mem_cons_ok t_321504 (mem_cons_ok t_137796 (mem_cons_ok t_255894 (mem_cons_ok t_98430 (mem_cons_ok t_334626 (mem_cons_ok t_8034 (mem_cons_ok t_126132 (mem_cons_ok t_165498 (mem_cons_ok t_283596 (mem_cons_ok t_178620 (mem_cons_ok t_296718 (mem_cons_ok t_99888 (mem_cons_ok t_336084 (mem_cons_ok t_64896 (mem_cons_ok t_182994 (mem_cons_ok t_222360 (mem_cons_ok t_340458 (mem_cons_ok t_38652 (mem_cons_ok t_156750 (mem_cons_ok t_235482 (mem_cons_ok t_353580 (mem_cons_ok t_14352 (mem_cons_ok t_132450 (mem_cons_ok t_211182 (mem_cons_ok t_329280 (mem_cons_ok t_27474 (mem_cons_ok t_145572 (mem_cons_ok t_184938 (mem_cons_ok t_303036 (mem_cons_ok t_5604 (mem_cons_ok t_241800 (mem_cons_ok t_84336 (mem_cons_ok t_202434 (mem_cons_ok t_31848 (mem_cons_ok t_268044 (mem_cons_ok t_71214 (mem_cons_ok t_189312 (mem_cons_ok t_126618 (mem_cons_ok t_244716 (mem_cons_ok t_47886 (mem_cons_ok t_284082 (mem_cons_ok t_74130 (mem_cons_ok t_310326 (mem_cons_ok t_113496 (mem_cons_ok t_231594 (mem_cons_ok t_12894 (mem_cons_ok t_130992 (mem_cons_ok t_170358 (mem_cons_ok t_288456 (mem_cons_ok t_183480 (mem_cons_ok t_301578 (mem_cons_ok t_104748 (mem_cons_ok t_340944 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_1878 : sub12 1878 := by unfold sub12; decide +kernel
private theorem t_119976 : sub12 119976 := by unfold sub12; decide +kernel
private theorem t_159342 : sub12 159342 := by unfold sub12; decide +kernel
private theorem t_277440 : sub12 277440 := by unfold sub12; decide +kernel
private theorem t_172464 : sub12 172464 := by unfold sub12; decide +kernel
private theorem t_290562 : sub12 290562 := by unfold sub12; decide +kernel
private theorem t_93732 : sub12 93732 := by unfold sub12; decide +kernel
private theorem t_329928 : sub12 329928 := by unfold sub12; decide +kernel
private theorem t_63114 : sub12 63114 := by unfold sub12; decide +kernel
private theorem t_299310 : sub12 299310 := by unfold sub12; decide +kernel
private theorem t_102480 : sub12 102480 := by unfold sub12; decide +kernel
private theorem t_220578 : sub12 220578 := by unfold sub12; decide +kernel
private theorem t_36870 : sub12 36870 := by unfold sub12; decide +kernel
private theorem t_273066 : sub12 273066 := by unfold sub12; decide +kernel
private theorem t_115602 : sub12 115602 := by unfold sub12; decide +kernel
private theorem t_233700 : sub12 233700 := by unfold sub12; decide +kernel
private theorem t_3336 : sub12 3336 := by unfold sub12; decide +kernel
private theorem t_121434 : sub12 121434 := by unfold sub12; decide +kernel
private theorem t_200166 : sub12 200166 := by unfold sub12; decide +kernel
private theorem t_318264 : sub12 318264 := by unfold sub12; decide +kernel
private theorem t_16458 : sub12 16458 := by unfold sub12; decide +kernel
private theorem t_134556 : sub12 134556 := by unfold sub12; decide +kernel
private theorem t_173922 : sub12 173922 := by unfold sub12; decide +kernel
private theorem t_292020 : sub12 292020 := by unfold sub12; decide +kernel
private theorem t_20832 : sub12 20832 := by unfold sub12; decide +kernel
private theorem t_257028 : sub12 257028 := by unfold sub12; decide +kernel
private theorem t_60198 : sub12 60198 := by unfold sub12; decide +kernel
private theorem t_178296 : sub12 178296 := by unfold sub12; decide +kernel
private theorem t_73320 : sub12 73320 := by unfold sub12; decide +kernel
private theorem t_191418 : sub12 191418 := by unfold sub12; decide +kernel
private theorem t_230784 : sub12 230784 := by unfold sub12; decide +kernel
private theorem t_348882 : sub12 348882 := by unfold sub12; decide +kernel
private theorem t_171978 : sub12 171978 := by unfold sub12; decide +kernel
private theorem t_290076 : sub12 290076 := by unfold sub12; decide +kernel
private theorem t_93246 : sub12 93246 := by unfold sub12; decide +kernel
private theorem t_329442 : sub12 329442 := by unfold sub12; decide +kernel
private theorem t_145734 : sub12 145734 := by unfold sub12; decide +kernel
private theorem t_263832 : sub12 263832 := by unfold sub12; decide +kernel
private theorem t_106368 : sub12 106368 := by unfold sub12; decide +kernel
private theorem t_342564 : sub12 342564 := by unfold sub12; decide +kernel
private theorem t_49506 : sub12 49506 := by unfold sub12; decide +kernel
private theorem t_285702 : sub12 285702 := by unfold sub12; decide +kernel
private theorem t_88872 : sub12 88872 := by unfold sub12; decide +kernel
private theorem t_206970 : sub12 206970 := by unfold sub12; decide +kernel
private theorem t_36384 : sub12 36384 := by unfold sub12; decide +kernel
private theorem t_272580 : sub12 272580 := by unfold sub12; decide +kernel
private theorem t_115116 : sub12 115116 := by unfold sub12; decide +kernel
private theorem t_233214 : sub12 233214 := by unfold sub12; decide +kernel
private theorem t_17430 : sub12 17430 := by unfold sub12; decide +kernel
private theorem t_135528 : sub12 135528 := by unfold sub12; decide +kernel
private theorem t_214260 : sub12 214260 := by unfold sub12; decide +kernel
private theorem t_332358 : sub12 332358 := by unfold sub12; decide +kernel
private theorem t_30552 : sub12 30552 := by unfold sub12; decide +kernel
private theorem t_148650 : sub12 148650 := by unfold sub12; decide +kernel
private theorem t_188016 : sub12 188016 := by unfold sub12; decide +kernel
private theorem t_306114 : sub12 306114 := by unfold sub12; decide +kernel
private theorem t_8682 : sub12 8682 := by unfold sub12; decide +kernel
private theorem t_244878 : sub12 244878 := by unfold sub12; decide +kernel
private theorem t_87414 : sub12 87414 := by unfold sub12; decide +kernel
private theorem t_205512 : sub12 205512 := by unfold sub12; decide +kernel
private theorem t_34926 : sub12 34926 := by unfold sub12; decide +kernel
private theorem t_271122 : sub12 271122 := by unfold sub12; decide +kernel
private theorem t_74292 : sub12 74292 := by unfold sub12; decide +kernel
private theorem t_192390 : sub12 192390 := by unfold sub12; decide +kernel
private def R_420 : List ℕ := [1878, 119976, 159342, 277440, 172464, 290562, 93732, 329928, 63114, 299310, 102480, 220578, 36870, 273066, 115602, 233700, 3336, 121434, 200166, 318264, 16458, 134556, 173922, 292020, 20832, 257028, 60198, 178296, 73320, 191418, 230784, 348882, 171978, 290076, 93246, 329442, 145734, 263832, 106368, 342564, 49506, 285702, 88872, 206970, 36384, 272580, 115116, 233214, 17430, 135528, 214260, 332358, 30552, 148650, 188016, 306114, 8682, 244878, 87414, 205512, 34926, 271122, 74292, 192390]
private theorem lift_420 : treeOk (fun r _ => decide (r ∈ R_420)) 6 729 486 s6 420 (powTwoMod M 9 420) = true := by unfold R_420; decide +kernel
private theorem all_420 : ∀ r ∈ R_420, sub12 r := (mem_cons_ok t_1878 (mem_cons_ok t_119976 (mem_cons_ok t_159342 (mem_cons_ok t_277440 (mem_cons_ok t_172464 (mem_cons_ok t_290562 (mem_cons_ok t_93732 (mem_cons_ok t_329928 (mem_cons_ok t_63114 (mem_cons_ok t_299310 (mem_cons_ok t_102480 (mem_cons_ok t_220578 (mem_cons_ok t_36870 (mem_cons_ok t_273066 (mem_cons_ok t_115602 (mem_cons_ok t_233700 (mem_cons_ok t_3336 (mem_cons_ok t_121434 (mem_cons_ok t_200166 (mem_cons_ok t_318264 (mem_cons_ok t_16458 (mem_cons_ok t_134556 (mem_cons_ok t_173922 (mem_cons_ok t_292020 (mem_cons_ok t_20832 (mem_cons_ok t_257028 (mem_cons_ok t_60198 (mem_cons_ok t_178296 (mem_cons_ok t_73320 (mem_cons_ok t_191418 (mem_cons_ok t_230784 (mem_cons_ok t_348882 (mem_cons_ok t_171978 (mem_cons_ok t_290076 (mem_cons_ok t_93246 (mem_cons_ok t_329442 (mem_cons_ok t_145734 (mem_cons_ok t_263832 (mem_cons_ok t_106368 (mem_cons_ok t_342564 (mem_cons_ok t_49506 (mem_cons_ok t_285702 (mem_cons_ok t_88872 (mem_cons_ok t_206970 (mem_cons_ok t_36384 (mem_cons_ok t_272580 (mem_cons_ok t_115116 (mem_cons_ok t_233214 (mem_cons_ok t_17430 (mem_cons_ok t_135528 (mem_cons_ok t_214260 (mem_cons_ok t_332358 (mem_cons_ok t_30552 (mem_cons_ok t_148650 (mem_cons_ok t_188016 (mem_cons_ok t_306114 (mem_cons_ok t_8682 (mem_cons_ok t_244878 (mem_cons_ok t_87414 (mem_cons_ok t_205512 (mem_cons_ok t_34926 (mem_cons_ok t_271122 (mem_cons_ok t_74292 (mem_cons_ok t_192390 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39492 : sub12 39492 := by unfold sub12; decide +kernel
private theorem t_275688 : sub12 275688 := by unfold sub12; decide +kernel
private theorem t_78858 : sub12 78858 := by unfold sub12; decide +kernel
private theorem t_196956 : sub12 196956 := by unfold sub12; decide +kernel
private theorem t_13248 : sub12 13248 := by unfold sub12; decide +kernel
private theorem t_131346 : sub12 131346 := by unfold sub12; decide +kernel
private theorem t_210078 : sub12 210078 := by unfold sub12; decide +kernel
private theorem t_328176 : sub12 328176 := by unfold sub12; decide +kernel
private theorem t_61362 : sub12 61362 := by unfold sub12; decide +kernel
private theorem t_179460 : sub12 179460 := by unfold sub12; decide +kernel
private theorem t_218826 : sub12 218826 := by unfold sub12; decide +kernel
private theorem t_336924 : sub12 336924 := by unfold sub12; decide +kernel
private theorem t_153216 : sub12 153216 := by unfold sub12; decide +kernel
private theorem t_271314 : sub12 271314 := by unfold sub12; decide +kernel
private theorem t_113850 : sub12 113850 := by unfold sub12; decide +kernel
private theorem t_350046 : sub12 350046 := by unfold sub12; decide +kernel
private theorem t_14706 : sub12 14706 := by unfold sub12; decide +kernel
private theorem t_132804 : sub12 132804 := by unfold sub12; decide +kernel
private theorem t_172170 : sub12 172170 := by unfold sub12; decide +kernel
private theorem t_290268 : sub12 290268 := by unfold sub12; decide +kernel
private theorem t_67194 : sub12 67194 := by unfold sub12; decide +kernel
private theorem t_303390 : sub12 303390 := by unfold sub12; decide +kernel
private theorem t_106560 : sub12 106560 := by unfold sub12; decide +kernel
private theorem t_224658 : sub12 224658 := by unfold sub12; decide +kernel
private theorem t_163422 : sub12 163422 := by unfold sub12; decide +kernel
private theorem t_281520 : sub12 281520 := by unfold sub12; decide +kernel
private theorem t_84690 : sub12 84690 := by unfold sub12; decide +kernel
private theorem t_320886 : sub12 320886 := by unfold sub12; decide +kernel
private theorem t_32202 : sub12 32202 := by unfold sub12; decide +kernel
private theorem t_150300 : sub12 150300 := by unfold sub12; decide +kernel
private theorem t_229032 : sub12 229032 := by unfold sub12; decide +kernel
private theorem t_347130 : sub12 347130 := by unfold sub12; decide +kernel
private theorem t_45810 : sub12 45810 := by unfold sub12; decide +kernel
private theorem t_163908 : sub12 163908 := by unfold sub12; decide +kernel
private theorem t_203274 : sub12 203274 := by unfold sub12; decide +kernel
private theorem t_321372 : sub12 321372 := by unfold sub12; decide +kernel
private theorem t_137664 : sub12 137664 := by unfold sub12; decide +kernel
private theorem t_255762 : sub12 255762 := by unfold sub12; decide +kernel
private theorem t_98298 : sub12 98298 := by unfold sub12; decide +kernel
private theorem t_334494 : sub12 334494 := by unfold sub12; decide +kernel
private theorem t_23940 : sub12 23940 := by unfold sub12; decide +kernel
private theorem t_260136 : sub12 260136 := by unfold sub12; decide +kernel
private theorem t_63306 : sub12 63306 := by unfold sub12; decide +kernel
private theorem t_181404 : sub12 181404 := by unfold sub12; decide +kernel
private theorem t_194526 : sub12 194526 := by unfold sub12; decide +kernel
private theorem t_312624 : sub12 312624 := by unfold sub12; decide +kernel
private theorem t_115794 : sub12 115794 := by unfold sub12; decide +kernel
private theorem t_351990 : sub12 351990 := by unfold sub12; decide +kernel
private theorem t_16650 : sub12 16650 := by unfold sub12; decide +kernel
private theorem t_134748 : sub12 134748 := by unfold sub12; decide +kernel
private theorem t_213480 : sub12 213480 := by unfold sub12; decide +kernel
private theorem t_331578 : sub12 331578 := by unfold sub12; decide +kernel
private theorem t_147870 : sub12 147870 := by unfold sub12; decide +kernel
private theorem t_265968 : sub12 265968 := by unfold sub12; decide +kernel
private theorem t_69138 : sub12 69138 := by unfold sub12; decide +kernel
private theorem t_305334 : sub12 305334 := by unfold sub12; decide +kernel
private theorem t_51642 : sub12 51642 := by unfold sub12; decide +kernel
private theorem t_287838 : sub12 287838 := by unfold sub12; decide +kernel
private theorem t_91008 : sub12 91008 := by unfold sub12; decide +kernel
private theorem t_209106 : sub12 209106 := by unfold sub12; decide +kernel
private theorem t_156618 : sub12 156618 := by unfold sub12; decide +kernel
private theorem t_274716 : sub12 274716 := by unfold sub12; decide +kernel
private theorem t_117252 : sub12 117252 := by unfold sub12; decide +kernel
private theorem t_353448 : sub12 353448 := by unfold sub12; decide +kernel
private def R_126 : List ℕ := [39492, 275688, 78858, 196956, 13248, 131346, 210078, 328176, 61362, 179460, 218826, 336924, 153216, 271314, 113850, 350046, 14706, 132804, 172170, 290268, 67194, 303390, 106560, 224658, 163422, 281520, 84690, 320886, 32202, 150300, 229032, 347130, 45810, 163908, 203274, 321372, 137664, 255762, 98298, 334494, 23940, 260136, 63306, 181404, 194526, 312624, 115794, 351990, 16650, 134748, 213480, 331578, 147870, 265968, 69138, 305334, 51642, 287838, 91008, 209106, 156618, 274716, 117252, 353448]
private theorem lift_126 : treeOk (fun r _ => decide (r ∈ R_126)) 6 729 486 s6 126 (powTwoMod M 9 126) = true := by unfold R_126; decide +kernel
private theorem all_126 : ∀ r ∈ R_126, sub12 r := (mem_cons_ok t_39492 (mem_cons_ok t_275688 (mem_cons_ok t_78858 (mem_cons_ok t_196956 (mem_cons_ok t_13248 (mem_cons_ok t_131346 (mem_cons_ok t_210078 (mem_cons_ok t_328176 (mem_cons_ok t_61362 (mem_cons_ok t_179460 (mem_cons_ok t_218826 (mem_cons_ok t_336924 (mem_cons_ok t_153216 (mem_cons_ok t_271314 (mem_cons_ok t_113850 (mem_cons_ok t_350046 (mem_cons_ok t_14706 (mem_cons_ok t_132804 (mem_cons_ok t_172170 (mem_cons_ok t_290268 (mem_cons_ok t_67194 (mem_cons_ok t_303390 (mem_cons_ok t_106560 (mem_cons_ok t_224658 (mem_cons_ok t_163422 (mem_cons_ok t_281520 (mem_cons_ok t_84690 (mem_cons_ok t_320886 (mem_cons_ok t_32202 (mem_cons_ok t_150300 (mem_cons_ok t_229032 (mem_cons_ok t_347130 (mem_cons_ok t_45810 (mem_cons_ok t_163908 (mem_cons_ok t_203274 (mem_cons_ok t_321372 (mem_cons_ok t_137664 (mem_cons_ok t_255762 (mem_cons_ok t_98298 (mem_cons_ok t_334494 (mem_cons_ok t_23940 (mem_cons_ok t_260136 (mem_cons_ok t_63306 (mem_cons_ok t_181404 (mem_cons_ok t_194526 (mem_cons_ok t_312624 (mem_cons_ok t_115794 (mem_cons_ok t_351990 (mem_cons_ok t_16650 (mem_cons_ok t_134748 (mem_cons_ok t_213480 (mem_cons_ok t_331578 (mem_cons_ok t_147870 (mem_cons_ok t_265968 (mem_cons_ok t_69138 (mem_cons_ok t_305334 (mem_cons_ok t_51642 (mem_cons_ok t_287838 (mem_cons_ok t_91008 (mem_cons_ok t_209106 (mem_cons_ok t_156618 (mem_cons_ok t_274716 (mem_cons_ok t_117252 (mem_cons_ok t_353448 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_774 : sub12 774 := by unfold sub12; decide +kernel
private theorem t_236970 : sub12 236970 := by unfold sub12; decide +kernel
private theorem t_79506 : sub12 79506 := by unfold sub12; decide +kernel
private theorem t_197604 : sub12 197604 := by unfold sub12; decide +kernel
private theorem t_145116 : sub12 145116 := by unfold sub12; decide +kernel
private theorem t_263214 : sub12 263214 := by unfold sub12; decide +kernel
private theorem t_66384 : sub12 66384 := by unfold sub12; decide +kernel
private theorem t_302580 : sub12 302580 := by unfold sub12; decide +kernel
private theorem t_48888 : sub12 48888 := by unfold sub12; decide +kernel
private theorem t_285084 : sub12 285084 := by unfold sub12; decide +kernel
private theorem t_88254 : sub12 88254 := by unfold sub12; decide +kernel
private theorem t_206352 : sub12 206352 := by unfold sub12; decide +kernel
private theorem t_22644 : sub12 22644 := by unfold sub12; decide +kernel
private theorem t_140742 : sub12 140742 := by unfold sub12; decide +kernel
private theorem t_219474 : sub12 219474 := by unfold sub12; decide +kernel
private theorem t_337572 : sub12 337572 := by unfold sub12; decide +kernel
private theorem t_134910 : sub12 134910 := by unfold sub12; decide +kernel
private theorem t_253008 : sub12 253008 := by unfold sub12; decide +kernel
private theorem t_95544 : sub12 95544 := by unfold sub12; decide +kernel
private theorem t_331740 : sub12 331740 := by unfold sub12; decide +kernel
private theorem t_29934 : sub12 29934 := by unfold sub12; decide +kernel
private theorem t_266130 : sub12 266130 := by unfold sub12; decide +kernel
private theorem t_69300 : sub12 69300 := by unfold sub12; decide +kernel
private theorem t_187398 : sub12 187398 := by unfold sub12; decide +kernel
private theorem t_126162 : sub12 126162 := by unfold sub12; decide +kernel
private theorem t_244260 : sub12 244260 := by unfold sub12; decide +kernel
private theorem t_47430 : sub12 47430 := by unfold sub12; decide +kernel
private theorem t_283626 : sub12 283626 := by unfold sub12; decide +kernel
private theorem t_191772 : sub12 191772 := by unfold sub12; decide +kernel
private theorem t_309870 : sub12 309870 := by unfold sub12; decide +kernel
private theorem t_113040 : sub12 113040 := by unfold sub12; decide +kernel
private theorem t_349236 : sub12 349236 := by unfold sub12; decide +kernel
private theorem t_1260 : sub12 1260 := by unfold sub12; decide +kernel
private theorem t_119358 : sub12 119358 := by unfold sub12; decide +kernel
private theorem t_198090 : sub12 198090 := by unfold sub12; decide +kernel
private theorem t_316188 : sub12 316188 := by unfold sub12; decide +kernel
private theorem t_132480 : sub12 132480 := by unfold sub12; decide +kernel
private theorem t_250578 : sub12 250578 := by unfold sub12; decide +kernel
private theorem t_53748 : sub12 53748 := by unfold sub12; decide +kernel
private theorem t_289944 : sub12 289944 := by unfold sub12; decide +kernel
private theorem t_58122 : sub12 58122 := by unfold sub12; decide +kernel
private theorem t_176220 : sub12 176220 := by unfold sub12; decide +kernel
private theorem t_215586 : sub12 215586 := by unfold sub12; decide +kernel
private theorem t_333684 : sub12 333684 := by unfold sub12; decide +kernel
private theorem t_149976 : sub12 149976 := by unfold sub12; decide +kernel
private theorem t_268074 : sub12 268074 := by unfold sub12; decide +kernel
private theorem t_110610 : sub12 110610 := by unfold sub12; decide +kernel
private theorem t_346806 : sub12 346806 := by unfold sub12; decide +kernel
private theorem t_7092 : sub12 7092 := by unfold sub12; decide +kernel
private theorem t_243288 : sub12 243288 := by unfold sub12; decide +kernel
private theorem t_85824 : sub12 85824 := by unfold sub12; decide +kernel
private theorem t_203922 : sub12 203922 := by unfold sub12; decide +kernel
private theorem t_151434 : sub12 151434 := by unfold sub12; decide +kernel
private theorem t_269532 : sub12 269532 := by unfold sub12; decide +kernel
private theorem t_72702 : sub12 72702 := by unfold sub12; decide +kernel
private theorem t_308898 : sub12 308898 := by unfold sub12; decide +kernel
private theorem t_11466 : sub12 11466 := by unfold sub12; decide +kernel
private theorem t_129564 : sub12 129564 := by unfold sub12; decide +kernel
private theorem t_168930 : sub12 168930 := by unfold sub12; decide +kernel
private theorem t_287028 : sub12 287028 := by unfold sub12; decide +kernel
private theorem t_63954 : sub12 63954 := by unfold sub12; decide +kernel
private theorem t_300150 : sub12 300150 := by unfold sub12; decide +kernel
private theorem t_103320 : sub12 103320 := by unfold sub12; decide +kernel
private theorem t_221418 : sub12 221418 := by unfold sub12; decide +kernel
private def R_288 : List ℕ := [774, 236970, 79506, 197604, 145116, 263214, 66384, 302580, 48888, 285084, 88254, 206352, 22644, 140742, 219474, 337572, 134910, 253008, 95544, 331740, 29934, 266130, 69300, 187398, 126162, 244260, 47430, 283626, 191772, 309870, 113040, 349236, 1260, 119358, 198090, 316188, 132480, 250578, 53748, 289944, 58122, 176220, 215586, 333684, 149976, 268074, 110610, 346806, 7092, 243288, 85824, 203922, 151434, 269532, 72702, 308898, 11466, 129564, 168930, 287028, 63954, 300150, 103320, 221418]
private theorem lift_288 : treeOk (fun r _ => decide (r ∈ R_288)) 6 729 486 s6 288 (powTwoMod M 9 288) = true := by unfold R_288; decide +kernel
private theorem all_288 : ∀ r ∈ R_288, sub12 r := (mem_cons_ok t_774 (mem_cons_ok t_236970 (mem_cons_ok t_79506 (mem_cons_ok t_197604 (mem_cons_ok t_145116 (mem_cons_ok t_263214 (mem_cons_ok t_66384 (mem_cons_ok t_302580 (mem_cons_ok t_48888 (mem_cons_ok t_285084 (mem_cons_ok t_88254 (mem_cons_ok t_206352 (mem_cons_ok t_22644 (mem_cons_ok t_140742 (mem_cons_ok t_219474 (mem_cons_ok t_337572 (mem_cons_ok t_134910 (mem_cons_ok t_253008 (mem_cons_ok t_95544 (mem_cons_ok t_331740 (mem_cons_ok t_29934 (mem_cons_ok t_266130 (mem_cons_ok t_69300 (mem_cons_ok t_187398 (mem_cons_ok t_126162 (mem_cons_ok t_244260 (mem_cons_ok t_47430 (mem_cons_ok t_283626 (mem_cons_ok t_191772 (mem_cons_ok t_309870 (mem_cons_ok t_113040 (mem_cons_ok t_349236 (mem_cons_ok t_1260 (mem_cons_ok t_119358 (mem_cons_ok t_198090 (mem_cons_ok t_316188 (mem_cons_ok t_132480 (mem_cons_ok t_250578 (mem_cons_ok t_53748 (mem_cons_ok t_289944 (mem_cons_ok t_58122 (mem_cons_ok t_176220 (mem_cons_ok t_215586 (mem_cons_ok t_333684 (mem_cons_ok t_149976 (mem_cons_ok t_268074 (mem_cons_ok t_110610 (mem_cons_ok t_346806 (mem_cons_ok t_7092 (mem_cons_ok t_243288 (mem_cons_ok t_85824 (mem_cons_ok t_203922 (mem_cons_ok t_151434 (mem_cons_ok t_269532 (mem_cons_ok t_72702 (mem_cons_ok t_308898 (mem_cons_ok t_11466 (mem_cons_ok t_129564 (mem_cons_ok t_168930 (mem_cons_ok t_287028 (mem_cons_ok t_63954 (mem_cons_ok t_300150 (mem_cons_ok t_103320 (mem_cons_ok t_221418 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_136230 : sub12 136230 := by unfold sub12; decide +kernel
private theorem t_254328 : sub12 254328 := by unfold sub12; decide +kernel
private theorem t_96864 : sub12 96864 := by unfold sub12; decide +kernel
private theorem t_333060 : sub12 333060 := by unfold sub12; decide +kernel
private theorem t_149352 : sub12 149352 := by unfold sub12; decide +kernel
private theorem t_267450 : sub12 267450 := by unfold sub12; decide +kernel
private theorem t_70620 : sub12 70620 := by unfold sub12; decide +kernel
private theorem t_306816 : sub12 306816 := by unfold sub12; decide +kernel
private theorem t_9384 : sub12 9384 := by unfold sub12; decide +kernel
private theorem t_127482 : sub12 127482 := by unfold sub12; decide +kernel
private theorem t_206214 : sub12 206214 := by unfold sub12; decide +kernel
private theorem t_324312 : sub12 324312 := by unfold sub12; decide +kernel
private theorem t_35628 : sub12 35628 := by unfold sub12; decide +kernel
private theorem t_153726 : sub12 153726 := by unfold sub12; decide +kernel
private theorem t_193092 : sub12 193092 := by unfold sub12; decide +kernel
private theorem t_311190 : sub12 311190 := by unfold sub12; decide +kernel
private theorem t_172680 : sub12 172680 := by unfold sub12; decide +kernel
private theorem t_290778 : sub12 290778 := by unfold sub12; decide +kernel
private theorem t_93948 : sub12 93948 := by unfold sub12; decide +kernel
private theorem t_330144 : sub12 330144 := by unfold sub12; decide +kernel
private theorem t_146436 : sub12 146436 := by unfold sub12; decide +kernel
private theorem t_264534 : sub12 264534 := by unfold sub12; decide +kernel
private theorem t_107070 : sub12 107070 := by unfold sub12; decide +kernel
private theorem t_343266 : sub12 343266 := by unfold sub12; decide +kernel
private theorem t_50208 : sub12 50208 := by unfold sub12; decide +kernel
private theorem t_286404 : sub12 286404 := by unfold sub12; decide +kernel
private theorem t_89574 : sub12 89574 := by unfold sub12; decide +kernel
private theorem t_207672 : sub12 207672 := by unfold sub12; decide +kernel
private theorem t_37086 : sub12 37086 := by unfold sub12; decide +kernel
private theorem t_273282 : sub12 273282 := by unfold sub12; decide +kernel
private theorem t_115818 : sub12 115818 := by unfold sub12; decide +kernel
private theorem t_233916 : sub12 233916 := by unfold sub12; decide +kernel
private theorem t_120678 : sub12 120678 := by unfold sub12; decide +kernel
private theorem t_238776 : sub12 238776 := by unfold sub12; decide +kernel
private theorem t_81312 : sub12 81312 := by unfold sub12; decide +kernel
private theorem t_317508 : sub12 317508 := by unfold sub12; decide +kernel
private theorem t_133800 : sub12 133800 := by unfold sub12; decide +kernel
private theorem t_251898 : sub12 251898 := by unfold sub12; decide +kernel
private theorem t_55068 : sub12 55068 := by unfold sub12; decide +kernel
private theorem t_291264 : sub12 291264 := by unfold sub12; decide +kernel
private theorem t_24450 : sub12 24450 := by unfold sub12; decide +kernel
private theorem t_260646 : sub12 260646 := by unfold sub12; decide +kernel
private theorem t_63816 : sub12 63816 := by unfold sub12; decide +kernel
private theorem t_181914 : sub12 181914 := by unfold sub12; decide +kernel
private theorem t_76938 : sub12 76938 := by unfold sub12; decide +kernel
private theorem t_195036 : sub12 195036 := by unfold sub12; decide +kernel
private theorem t_234402 : sub12 234402 := by unfold sub12; decide +kernel
private theorem t_352500 : sub12 352500 := by unfold sub12; decide +kernel
private theorem t_43404 : sub12 43404 := by unfold sub12; decide +kernel
private theorem t_161502 : sub12 161502 := by unfold sub12; decide +kernel
private theorem t_200868 : sub12 200868 := by unfold sub12; decide +kernel
private theorem t_318966 : sub12 318966 := by unfold sub12; decide +kernel
private theorem t_17160 : sub12 17160 := by unfold sub12; decide +kernel
private theorem t_135258 : sub12 135258 := by unfold sub12; decide +kernel
private theorem t_213990 : sub12 213990 := by unfold sub12; decide +kernel
private theorem t_332088 : sub12 332088 := by unfold sub12; decide +kernel
private theorem t_21534 : sub12 21534 := by unfold sub12; decide +kernel
private theorem t_257730 : sub12 257730 := by unfold sub12; decide +kernel
private theorem t_100266 : sub12 100266 := by unfold sub12; decide +kernel
private theorem t_218364 : sub12 218364 := by unfold sub12; decide +kernel
private theorem t_34656 : sub12 34656 := by unfold sub12; decide +kernel
private theorem t_270852 : sub12 270852 := by unfold sub12; decide +kernel
private theorem t_74022 : sub12 74022 := by unfold sub12; decide +kernel
private theorem t_192120 : sub12 192120 := by unfold sub12; decide +kernel
private def R_150 : List ℕ := [136230, 254328, 96864, 333060, 149352, 267450, 70620, 306816, 9384, 127482, 206214, 324312, 35628, 153726, 193092, 311190, 172680, 290778, 93948, 330144, 146436, 264534, 107070, 343266, 50208, 286404, 89574, 207672, 37086, 273282, 115818, 233916, 120678, 238776, 81312, 317508, 133800, 251898, 55068, 291264, 24450, 260646, 63816, 181914, 76938, 195036, 234402, 352500, 43404, 161502, 200868, 318966, 17160, 135258, 213990, 332088, 21534, 257730, 100266, 218364, 34656, 270852, 74022, 192120]
private theorem lift_150 : treeOk (fun r _ => decide (r ∈ R_150)) 6 729 486 s6 150 (powTwoMod M 9 150) = true := by unfold R_150; decide +kernel
private theorem all_150 : ∀ r ∈ R_150, sub12 r := (mem_cons_ok t_136230 (mem_cons_ok t_254328 (mem_cons_ok t_96864 (mem_cons_ok t_333060 (mem_cons_ok t_149352 (mem_cons_ok t_267450 (mem_cons_ok t_70620 (mem_cons_ok t_306816 (mem_cons_ok t_9384 (mem_cons_ok t_127482 (mem_cons_ok t_206214 (mem_cons_ok t_324312 (mem_cons_ok t_35628 (mem_cons_ok t_153726 (mem_cons_ok t_193092 (mem_cons_ok t_311190 (mem_cons_ok t_172680 (mem_cons_ok t_290778 (mem_cons_ok t_93948 (mem_cons_ok t_330144 (mem_cons_ok t_146436 (mem_cons_ok t_264534 (mem_cons_ok t_107070 (mem_cons_ok t_343266 (mem_cons_ok t_50208 (mem_cons_ok t_286404 (mem_cons_ok t_89574 (mem_cons_ok t_207672 (mem_cons_ok t_37086 (mem_cons_ok t_273282 (mem_cons_ok t_115818 (mem_cons_ok t_233916 (mem_cons_ok t_120678 (mem_cons_ok t_238776 (mem_cons_ok t_81312 (mem_cons_ok t_317508 (mem_cons_ok t_133800 (mem_cons_ok t_251898 (mem_cons_ok t_55068 (mem_cons_ok t_291264 (mem_cons_ok t_24450 (mem_cons_ok t_260646 (mem_cons_ok t_63816 (mem_cons_ok t_181914 (mem_cons_ok t_76938 (mem_cons_ok t_195036 (mem_cons_ok t_234402 (mem_cons_ok t_352500 (mem_cons_ok t_43404 (mem_cons_ok t_161502 (mem_cons_ok t_200868 (mem_cons_ok t_318966 (mem_cons_ok t_17160 (mem_cons_ok t_135258 (mem_cons_ok t_213990 (mem_cons_ok t_332088 (mem_cons_ok t_21534 (mem_cons_ok t_257730 (mem_cons_ok t_100266 (mem_cons_ok t_218364 (mem_cons_ok t_34656 (mem_cons_ok t_270852 (mem_cons_ok t_74022 (mem_cons_ok t_192120 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_474 : sub12 474 := by unfold sub12; decide +kernel
private theorem t_118572 : sub12 118572 := by unfold sub12; decide +kernel
private theorem t_197304 : sub12 197304 := by unfold sub12; decide +kernel
private theorem t_315402 : sub12 315402 := by unfold sub12; decide +kernel
private theorem t_26718 : sub12 26718 := by unfold sub12; decide +kernel
private theorem t_144816 : sub12 144816 := by unfold sub12; decide +kernel
private theorem t_184182 : sub12 184182 := by unfold sub12; decide +kernel
private theorem t_302280 : sub12 302280 := by unfold sub12; decide +kernel
private theorem t_127320 : sub12 127320 := by unfold sub12; decide +kernel
private theorem t_245418 : sub12 245418 := by unfold sub12; decide +kernel
private theorem t_87954 : sub12 87954 := by unfold sub12; decide +kernel
private theorem t_324150 : sub12 324150 := by unfold sub12; decide +kernel
private theorem t_140442 : sub12 140442 := by unfold sub12; decide +kernel
private theorem t_258540 : sub12 258540 := by unfold sub12; decide +kernel
private theorem t_61710 : sub12 61710 := by unfold sub12; decide +kernel
private theorem t_297906 : sub12 297906 := by unfold sub12; decide +kernel
private theorem t_41298 : sub12 41298 := by unfold sub12; decide +kernel
private theorem t_277494 : sub12 277494 := by unfold sub12; decide +kernel
private theorem t_80664 : sub12 80664 := by unfold sub12; decide +kernel
private theorem t_198762 : sub12 198762 := by unfold sub12; decide +kernel
private theorem t_28176 : sub12 28176 := by unfold sub12; decide +kernel
private theorem t_264372 : sub12 264372 := by unfold sub12; decide +kernel
private theorem t_106908 : sub12 106908 := by unfold sub12; decide +kernel
private theorem t_225006 : sub12 225006 := by unfold sub12; decide +kernel
private theorem t_163770 : sub12 163770 := by unfold sub12; decide +kernel
private theorem t_281868 : sub12 281868 := by unfold sub12; decide +kernel
private theorem t_85038 : sub12 85038 := by unfold sub12; decide +kernel
private theorem t_321234 : sub12 321234 := by unfold sub12; decide +kernel
private theorem t_137526 : sub12 137526 := by unfold sub12; decide +kernel
private theorem t_255624 : sub12 255624 := by unfold sub12; decide +kernel
private theorem t_98160 : sub12 98160 := by unfold sub12; decide +kernel
private theorem t_334356 : sub12 334356 := by unfold sub12; decide +kernel
private theorem t_42270 : sub12 42270 := by unfold sub12; decide +kernel
private theorem t_278466 : sub12 278466 := by unfold sub12; decide +kernel
private theorem t_81636 : sub12 81636 := by unfold sub12; decide +kernel
private theorem t_199734 : sub12 199734 := by unfold sub12; decide +kernel
private theorem t_16026 : sub12 16026 := by unfold sub12; decide +kernel
private theorem t_252222 : sub12 252222 := by unfold sub12; decide +kernel
private theorem t_94758 : sub12 94758 := by unfold sub12; decide +kernel
private theorem t_212856 : sub12 212856 := by unfold sub12; decide +kernel
private theorem t_138498 : sub12 138498 := by unfold sub12; decide +kernel
private theorem t_256596 : sub12 256596 := by unfold sub12; decide +kernel
private theorem t_99132 : sub12 99132 := by unfold sub12; decide +kernel
private theorem t_335328 : sub12 335328 := by unfold sub12; decide +kernel
private theorem t_151620 : sub12 151620 := by unfold sub12; decide +kernel
private theorem t_269718 : sub12 269718 := by unfold sub12; decide +kernel
private theorem t_72888 : sub12 72888 := by unfold sub12; decide +kernel
private theorem t_309084 : sub12 309084 := by unfold sub12; decide +kernel
private theorem t_61224 : sub12 61224 := by unfold sub12; decide +kernel
private theorem t_179322 : sub12 179322 := by unfold sub12; decide +kernel
private theorem t_218688 : sub12 218688 := by unfold sub12; decide +kernel
private theorem t_336786 : sub12 336786 := by unfold sub12; decide +kernel
private theorem t_34980 : sub12 34980 := by unfold sub12; decide +kernel
private theorem t_153078 : sub12 153078 := by unfold sub12; decide +kernel
private theorem t_231810 : sub12 231810 := by unfold sub12; decide +kernel
private theorem t_349908 : sub12 349908 := by unfold sub12; decide +kernel
private theorem t_52476 : sub12 52476 := by unfold sub12; decide +kernel
private theorem t_288672 : sub12 288672 := by unfold sub12; decide +kernel
private theorem t_91842 : sub12 91842 := by unfold sub12; decide +kernel
private theorem t_209940 : sub12 209940 := by unfold sub12; decide +kernel
private theorem t_39354 : sub12 39354 := by unfold sub12; decide +kernel
private theorem t_275550 : sub12 275550 := by unfold sub12; decide +kernel
private theorem t_118086 : sub12 118086 := by unfold sub12; decide +kernel
private theorem t_236184 : sub12 236184 := by unfold sub12; decide +kernel
private def R_474 : List ℕ := [474, 118572, 197304, 315402, 26718, 144816, 184182, 302280, 127320, 245418, 87954, 324150, 140442, 258540, 61710, 297906, 41298, 277494, 80664, 198762, 28176, 264372, 106908, 225006, 163770, 281868, 85038, 321234, 137526, 255624, 98160, 334356, 42270, 278466, 81636, 199734, 16026, 252222, 94758, 212856, 138498, 256596, 99132, 335328, 151620, 269718, 72888, 309084, 61224, 179322, 218688, 336786, 34980, 153078, 231810, 349908, 52476, 288672, 91842, 209940, 39354, 275550, 118086, 236184]
private theorem lift_474 : treeOk (fun r _ => decide (r ∈ R_474)) 6 729 486 s6 474 (powTwoMod M 9 474) = true := by unfold R_474; decide +kernel
private theorem all_474 : ∀ r ∈ R_474, sub12 r := (mem_cons_ok t_474 (mem_cons_ok t_118572 (mem_cons_ok t_197304 (mem_cons_ok t_315402 (mem_cons_ok t_26718 (mem_cons_ok t_144816 (mem_cons_ok t_184182 (mem_cons_ok t_302280 (mem_cons_ok t_127320 (mem_cons_ok t_245418 (mem_cons_ok t_87954 (mem_cons_ok t_324150 (mem_cons_ok t_140442 (mem_cons_ok t_258540 (mem_cons_ok t_61710 (mem_cons_ok t_297906 (mem_cons_ok t_41298 (mem_cons_ok t_277494 (mem_cons_ok t_80664 (mem_cons_ok t_198762 (mem_cons_ok t_28176 (mem_cons_ok t_264372 (mem_cons_ok t_106908 (mem_cons_ok t_225006 (mem_cons_ok t_163770 (mem_cons_ok t_281868 (mem_cons_ok t_85038 (mem_cons_ok t_321234 (mem_cons_ok t_137526 (mem_cons_ok t_255624 (mem_cons_ok t_98160 (mem_cons_ok t_334356 (mem_cons_ok t_42270 (mem_cons_ok t_278466 (mem_cons_ok t_81636 (mem_cons_ok t_199734 (mem_cons_ok t_16026 (mem_cons_ok t_252222 (mem_cons_ok t_94758 (mem_cons_ok t_212856 (mem_cons_ok t_138498 (mem_cons_ok t_256596 (mem_cons_ok t_99132 (mem_cons_ok t_335328 (mem_cons_ok t_151620 (mem_cons_ok t_269718 (mem_cons_ok t_72888 (mem_cons_ok t_309084 (mem_cons_ok t_61224 (mem_cons_ok t_179322 (mem_cons_ok t_218688 (mem_cons_ok t_336786 (mem_cons_ok t_34980 (mem_cons_ok t_153078 (mem_cons_ok t_231810 (mem_cons_ok t_349908 (mem_cons_ok t_52476 (mem_cons_ok t_288672 (mem_cons_ok t_91842 (mem_cons_ok t_209940 (mem_cons_ok t_39354 (mem_cons_ok t_275550 (mem_cons_ok t_118086 (mem_cons_ok t_236184 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift1_96 : treeOk (fun r _ => decide (r = 258 ∨ r = 420)) 1 243 162 s5 96 (powTwoMod M 8 96) = true := by decide +kernel
private theorem lift1_126 : treeOk (fun r _ => decide (r = 126 ∨ r = 288)) 1 243 162 s5 126 (powTwoMod M 8 126) = true := by decide +kernel
private theorem lift1_150 : treeOk (fun r _ => decide (r = 150 ∨ r = 474)) 1 243 162 s5 150 (powTwoMod M 8 150) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro n hlo hhi hr
  have hlt : n < 774840978 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h96 | h126 | h150
  · exact row162_sound 96 (by decide) 258 420 lift1_96 n h96
      (fun hm => row486_sound 258 (by decide) R_258 lift_258 all_258 n hm hlo hlt)
      (fun hm => row486_sound 420 (by decide) R_420 lift_420 all_420 n hm hlo hlt)
  · exact row162_sound 126 (by decide) 126 288 lift1_126 n h126
      (fun hm => row486_sound 126 (by decide) R_126 lift_126 all_126 n hm hlo hlt)
      (fun hm => row486_sound 288 (by decide) R_288 lift_288 all_288 n hm hlo hlt)
  · exact row162_sound 150 (by decide) 150 474 lift1_150 n h150
      (fun hm => row486_sound 150 (by decide) R_150 lift_150 all_150 n hm hlo hlt)
      (fun hm => row486_sound 474 (by decide) R_474 lift_474 all_474 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4.main
