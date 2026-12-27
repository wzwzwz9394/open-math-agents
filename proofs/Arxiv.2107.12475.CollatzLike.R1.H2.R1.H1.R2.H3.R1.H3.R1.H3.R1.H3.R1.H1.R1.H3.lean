import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.
Verifies exponents in (258280326, 774840978] for classes [74, 78, 80] mod 162
via a Hensel lifting tree modulo 3 ^ 56.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3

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

private theorem t_560 : sub12 560 := by unfold sub12; decide +kernel
private theorem t_236756 : sub12 236756 := by unfold sub12; decide +kernel
private theorem t_197390 : sub12 197390 := by unfold sub12; decide +kernel
private theorem t_315488 : sub12 315488 := by unfold sub12; decide +kernel
private theorem t_66170 : sub12 66170 := by unfold sub12; decide +kernel
private theorem t_302366 : sub12 302366 := by unfold sub12; decide +kernel
private theorem t_105536 : sub12 105536 := by unfold sub12; decide +kernel
private theorem t_341732 : sub12 341732 := by unfold sub12; decide +kernel
private theorem t_162398 : sub12 162398 := by unfold sub12; decide +kernel
private theorem t_280496 : sub12 280496 := by unfold sub12; decide +kernel
private theorem t_201764 : sub12 201764 := by unfold sub12; decide +kernel
private theorem t_319862 : sub12 319862 := by unfold sub12; decide +kernel
private theorem t_31178 : sub12 31178 := by unfold sub12; decide +kernel
private theorem t_267374 : sub12 267374 := by unfold sub12; decide +kernel
private theorem t_70544 : sub12 70544 := by unfold sub12; decide +kernel
private theorem t_306740 : sub12 306740 := by unfold sub12; decide +kernel
private theorem t_54506 : sub12 54506 := by unfold sub12; decide +kernel
private theorem t_172604 : sub12 172604 := by unfold sub12; decide +kernel
private theorem t_93872 : sub12 93872 := by unfold sub12; decide +kernel
private theorem t_211970 : sub12 211970 := by unfold sub12; decide +kernel
private theorem t_67628 : sub12 67628 := by unfold sub12; decide +kernel
private theorem t_303824 : sub12 303824 := by unfold sub12; decide +kernel
private theorem t_106994 : sub12 106994 := by unfold sub12; decide +kernel
private theorem t_343190 : sub12 343190 := by unfold sub12; decide +kernel
private theorem t_19514 : sub12 19514 := by unfold sub12; decide +kernel
private theorem t_137612 : sub12 137612 := by unfold sub12; decide +kernel
private theorem t_58880 : sub12 58880 := by unfold sub12; decide +kernel
private theorem t_176978 : sub12 176978 := by unfold sub12; decide +kernel
private theorem t_32636 : sub12 32636 := by unfold sub12; decide +kernel
private theorem t_268832 : sub12 268832 := by unfold sub12; decide +kernel
private theorem t_72002 : sub12 72002 := by unfold sub12; decide +kernel
private theorem t_308198 : sub12 308198 := by unfold sub12; decide +kernel
private theorem t_119144 : sub12 119144 := by unfold sub12; decide +kernel
private theorem t_237242 : sub12 237242 := by unfold sub12; decide +kernel
private theorem t_79778 : sub12 79778 := by unfold sub12; decide +kernel
private theorem t_197876 : sub12 197876 := by unfold sub12; decide +kernel
private theorem t_184754 : sub12 184754 := by unfold sub12; decide +kernel
private theorem t_302852 : sub12 302852 := by unfold sub12; decide +kernel
private theorem t_224120 : sub12 224120 := by unfold sub12; decide +kernel
private theorem t_342218 : sub12 342218 := by unfold sub12; decide +kernel
private theorem t_22916 : sub12 22916 := by unfold sub12; decide +kernel
private theorem t_259112 : sub12 259112 := by unfold sub12; decide +kernel
private theorem t_219746 : sub12 219746 := by unfold sub12; decide +kernel
private theorem t_337844 : sub12 337844 := by unfold sub12; decide +kernel
private theorem t_154136 : sub12 154136 := by unfold sub12; decide +kernel
private theorem t_272234 : sub12 272234 := by unfold sub12; decide +kernel
private theorem t_114770 : sub12 114770 := by unfold sub12; decide +kernel
private theorem t_232868 : sub12 232868 := by unfold sub12; decide +kernel
private theorem t_54992 : sub12 54992 := by unfold sub12; decide +kernel
private theorem t_291188 : sub12 291188 := by unfold sub12; decide +kernel
private theorem t_94358 : sub12 94358 := by unfold sub12; decide +kernel
private theorem t_330554 : sub12 330554 := by unfold sub12; decide +kernel
private theorem t_186212 : sub12 186212 := by unfold sub12; decide +kernel
private theorem t_304310 : sub12 304310 := by unfold sub12; decide +kernel
private theorem t_225578 : sub12 225578 := by unfold sub12; decide +kernel
private theorem t_343676 : sub12 343676 := by unfold sub12; decide +kernel
private theorem t_11252 : sub12 11252 := by unfold sub12; decide +kernel
private theorem t_129350 : sub12 129350 := by unfold sub12; decide +kernel
private theorem t_89984 : sub12 89984 := by unfold sub12; decide +kernel
private theorem t_326180 : sub12 326180 := by unfold sub12; decide +kernel
private theorem t_24374 : sub12 24374 := by unfold sub12; decide +kernel
private theorem t_260570 : sub12 260570 := by unfold sub12; decide +kernel
private theorem t_221204 : sub12 221204 := by unfold sub12; decide +kernel
private theorem t_339302 : sub12 339302 := by unfold sub12; decide +kernel
private def R_74 : List ℕ := [560, 236756, 197390, 315488, 66170, 302366, 105536, 341732, 162398, 280496, 201764, 319862, 31178, 267374, 70544, 306740, 54506, 172604, 93872, 211970, 67628, 303824, 106994, 343190, 19514, 137612, 58880, 176978, 32636, 268832, 72002, 308198, 119144, 237242, 79778, 197876, 184754, 302852, 224120, 342218, 22916, 259112, 219746, 337844, 154136, 272234, 114770, 232868, 54992, 291188, 94358, 330554, 186212, 304310, 225578, 343676, 11252, 129350, 89984, 326180, 24374, 260570, 221204, 339302]
private theorem lift_74 : treeOk (fun r _ => decide (r ∈ R_74)) 6 729 486 s6 74 (powTwoMod M 9 74) = true := by unfold R_74; decide +kernel
private theorem all_74 : ∀ r ∈ R_74, sub12 r := (mem_cons_ok t_560 (mem_cons_ok t_236756 (mem_cons_ok t_197390 (mem_cons_ok t_315488 (mem_cons_ok t_66170 (mem_cons_ok t_302366 (mem_cons_ok t_105536 (mem_cons_ok t_341732 (mem_cons_ok t_162398 (mem_cons_ok t_280496 (mem_cons_ok t_201764 (mem_cons_ok t_319862 (mem_cons_ok t_31178 (mem_cons_ok t_267374 (mem_cons_ok t_70544 (mem_cons_ok t_306740 (mem_cons_ok t_54506 (mem_cons_ok t_172604 (mem_cons_ok t_93872 (mem_cons_ok t_211970 (mem_cons_ok t_67628 (mem_cons_ok t_303824 (mem_cons_ok t_106994 (mem_cons_ok t_343190 (mem_cons_ok t_19514 (mem_cons_ok t_137612 (mem_cons_ok t_58880 (mem_cons_ok t_176978 (mem_cons_ok t_32636 (mem_cons_ok t_268832 (mem_cons_ok t_72002 (mem_cons_ok t_308198 (mem_cons_ok t_119144 (mem_cons_ok t_237242 (mem_cons_ok t_79778 (mem_cons_ok t_197876 (mem_cons_ok t_184754 (mem_cons_ok t_302852 (mem_cons_ok t_224120 (mem_cons_ok t_342218 (mem_cons_ok t_22916 (mem_cons_ok t_259112 (mem_cons_ok t_219746 (mem_cons_ok t_337844 (mem_cons_ok t_154136 (mem_cons_ok t_272234 (mem_cons_ok t_114770 (mem_cons_ok t_232868 (mem_cons_ok t_54992 (mem_cons_ok t_291188 (mem_cons_ok t_94358 (mem_cons_ok t_330554 (mem_cons_ok t_186212 (mem_cons_ok t_304310 (mem_cons_ok t_225578 (mem_cons_ok t_343676 (mem_cons_ok t_11252 (mem_cons_ok t_129350 (mem_cons_ok t_89984 (mem_cons_ok t_326180 (mem_cons_ok t_24374 (mem_cons_ok t_260570 (mem_cons_ok t_221204 (mem_cons_ok t_339302 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_14978 : sub12 14978 := by unfold sub12; decide +kernel
private theorem t_133076 : sub12 133076 := by unfold sub12; decide +kernel
private theorem t_54344 : sub12 54344 := by unfold sub12; decide +kernel
private theorem t_172442 : sub12 172442 := by unfold sub12; decide +kernel
private theorem t_28100 : sub12 28100 := by unfold sub12; decide +kernel
private theorem t_264296 : sub12 264296 := by unfold sub12; decide +kernel
private theorem t_67466 : sub12 67466 := by unfold sub12; decide +kernel
private theorem t_303662 : sub12 303662 := by unfold sub12; decide +kernel
private theorem t_19352 : sub12 19352 := by unfold sub12; decide +kernel
private theorem t_137450 : sub12 137450 := by unfold sub12; decide +kernel
private theorem t_98084 : sub12 98084 := by unfold sub12; decide +kernel
private theorem t_334280 : sub12 334280 := by unfold sub12; decide +kernel
private theorem t_32474 : sub12 32474 := by unfold sub12; decide +kernel
private theorem t_268670 : sub12 268670 := by unfold sub12; decide +kernel
private theorem t_229304 : sub12 229304 := by unfold sub12; decide +kernel
private theorem t_347402 : sub12 347402 := by unfold sub12; decide +kernel
private theorem t_121412 : sub12 121412 := by unfold sub12; decide +kernel
private theorem t_239510 : sub12 239510 := by unfold sub12; decide +kernel
private theorem t_160778 : sub12 160778 := by unfold sub12; decide +kernel
private theorem t_278876 : sub12 278876 := by unfold sub12; decide +kernel
private theorem t_16436 : sub12 16436 := by unfold sub12; decide +kernel
private theorem t_134534 : sub12 134534 := by unfold sub12; decide +kernel
private theorem t_55802 : sub12 55802 := by unfold sub12; decide +kernel
private theorem t_173900 : sub12 173900 := by unfold sub12; decide +kernel
private theorem t_125786 : sub12 125786 := by unfold sub12; decide +kernel
private theorem t_243884 : sub12 243884 := by unfold sub12; decide +kernel
private theorem t_86420 : sub12 86420 := by unfold sub12; decide +kernel
private theorem t_204518 : sub12 204518 := by unfold sub12; decide +kernel
private theorem t_20810 : sub12 20810 := by unfold sub12; decide +kernel
private theorem t_138908 : sub12 138908 := by unfold sub12; decide +kernel
private theorem t_99542 : sub12 99542 := by unfold sub12; decide +kernel
private theorem t_335738 : sub12 335738 := by unfold sub12; decide +kernel
private theorem t_15464 : sub12 15464 := by unfold sub12; decide +kernel
private theorem t_133562 : sub12 133562 := by unfold sub12; decide +kernel
private theorem t_54830 : sub12 54830 := by unfold sub12; decide +kernel
private theorem t_172928 : sub12 172928 := by unfold sub12; decide +kernel
private theorem t_28586 : sub12 28586 := by unfold sub12; decide +kernel
private theorem t_264782 : sub12 264782 := by unfold sub12; decide +kernel
private theorem t_67952 : sub12 67952 := by unfold sub12; decide +kernel
private theorem t_304148 : sub12 304148 := by unfold sub12; decide +kernel
private theorem t_50456 : sub12 50456 := by unfold sub12; decide +kernel
private theorem t_168554 : sub12 168554 := by unfold sub12; decide +kernel
private theorem t_89822 : sub12 89822 := by unfold sub12; decide +kernel
private theorem t_207920 : sub12 207920 := by unfold sub12; decide +kernel
private theorem t_63578 : sub12 63578 := by unfold sub12; decide +kernel
private theorem t_299774 : sub12 299774 := by unfold sub12; decide +kernel
private theorem t_102944 : sub12 102944 := by unfold sub12; decide +kernel
private theorem t_339140 : sub12 339140 := by unfold sub12; decide +kernel
private theorem t_121898 : sub12 121898 := by unfold sub12; decide +kernel
private theorem t_239996 : sub12 239996 := by unfold sub12; decide +kernel
private theorem t_161264 : sub12 161264 := by unfold sub12; decide +kernel
private theorem t_279362 : sub12 279362 := by unfold sub12; decide +kernel
private theorem t_16922 : sub12 16922 := by unfold sub12; decide +kernel
private theorem t_135020 : sub12 135020 := by unfold sub12; decide +kernel
private theorem t_56288 : sub12 56288 := by unfold sub12; decide +kernel
private theorem t_174386 : sub12 174386 := by unfold sub12; decide +kernel
private theorem t_51914 : sub12 51914 := by unfold sub12; decide +kernel
private theorem t_170012 : sub12 170012 := by unfold sub12; decide +kernel
private theorem t_91280 : sub12 91280 := by unfold sub12; decide +kernel
private theorem t_209378 : sub12 209378 := by unfold sub12; decide +kernel
private theorem t_156890 : sub12 156890 := by unfold sub12; decide +kernel
private theorem t_274988 : sub12 274988 := by unfold sub12; decide +kernel
private theorem t_196256 : sub12 196256 := by unfold sub12; decide +kernel
private theorem t_314354 : sub12 314354 := by unfold sub12; decide +kernel
private def R_398 : List ℕ := [14978, 133076, 54344, 172442, 28100, 264296, 67466, 303662, 19352, 137450, 98084, 334280, 32474, 268670, 229304, 347402, 121412, 239510, 160778, 278876, 16436, 134534, 55802, 173900, 125786, 243884, 86420, 204518, 20810, 138908, 99542, 335738, 15464, 133562, 54830, 172928, 28586, 264782, 67952, 304148, 50456, 168554, 89822, 207920, 63578, 299774, 102944, 339140, 121898, 239996, 161264, 279362, 16922, 135020, 56288, 174386, 51914, 170012, 91280, 209378, 156890, 274988, 196256, 314354]
private theorem lift_398 : treeOk (fun r _ => decide (r ∈ R_398)) 6 729 486 s6 398 (powTwoMod M 9 398) = true := by unfold R_398; decide +kernel
private theorem all_398 : ∀ r ∈ R_398, sub12 r := (mem_cons_ok t_14978 (mem_cons_ok t_133076 (mem_cons_ok t_54344 (mem_cons_ok t_172442 (mem_cons_ok t_28100 (mem_cons_ok t_264296 (mem_cons_ok t_67466 (mem_cons_ok t_303662 (mem_cons_ok t_19352 (mem_cons_ok t_137450 (mem_cons_ok t_98084 (mem_cons_ok t_334280 (mem_cons_ok t_32474 (mem_cons_ok t_268670 (mem_cons_ok t_229304 (mem_cons_ok t_347402 (mem_cons_ok t_121412 (mem_cons_ok t_239510 (mem_cons_ok t_160778 (mem_cons_ok t_278876 (mem_cons_ok t_16436 (mem_cons_ok t_134534 (mem_cons_ok t_55802 (mem_cons_ok t_173900 (mem_cons_ok t_125786 (mem_cons_ok t_243884 (mem_cons_ok t_86420 (mem_cons_ok t_204518 (mem_cons_ok t_20810 (mem_cons_ok t_138908 (mem_cons_ok t_99542 (mem_cons_ok t_335738 (mem_cons_ok t_15464 (mem_cons_ok t_133562 (mem_cons_ok t_54830 (mem_cons_ok t_172928 (mem_cons_ok t_28586 (mem_cons_ok t_264782 (mem_cons_ok t_67952 (mem_cons_ok t_304148 (mem_cons_ok t_50456 (mem_cons_ok t_168554 (mem_cons_ok t_89822 (mem_cons_ok t_207920 (mem_cons_ok t_63578 (mem_cons_ok t_299774 (mem_cons_ok t_102944 (mem_cons_ok t_339140 (mem_cons_ok t_121898 (mem_cons_ok t_239996 (mem_cons_ok t_161264 (mem_cons_ok t_279362 (mem_cons_ok t_16922 (mem_cons_ok t_135020 (mem_cons_ok t_56288 (mem_cons_ok t_174386 (mem_cons_ok t_51914 (mem_cons_ok t_170012 (mem_cons_ok t_91280 (mem_cons_ok t_209378 (mem_cons_ok t_156890 (mem_cons_ok t_274988 (mem_cons_ok t_196256 (mem_cons_ok t_314354 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39606 : sub12 39606 := by unfold sub12; decide +kernel
private theorem t_275802 : sub12 275802 := by unfold sub12; decide +kernel
private theorem t_78972 : sub12 78972 := by unfold sub12; decide +kernel
private theorem t_197070 : sub12 197070 := by unfold sub12; decide +kernel
private theorem t_13362 : sub12 13362 := by unfold sub12; decide +kernel
private theorem t_249558 : sub12 249558 := by unfold sub12; decide +kernel
private theorem t_92094 : sub12 92094 := by unfold sub12; decide +kernel
private theorem t_210192 : sub12 210192 := by unfold sub12; decide +kernel
private theorem t_22110 : sub12 22110 := by unfold sub12; decide +kernel
private theorem t_258306 : sub12 258306 := by unfold sub12; decide +kernel
private theorem t_100842 : sub12 100842 := by unfold sub12; decide +kernel
private theorem t_218940 : sub12 218940 := by unfold sub12; decide +kernel
private theorem t_35232 : sub12 35232 := by unfold sub12; decide +kernel
private theorem t_271428 : sub12 271428 := by unfold sub12; decide +kernel
private theorem t_74598 : sub12 74598 := by unfold sub12; decide +kernel
private theorem t_192696 : sub12 192696 := by unfold sub12; decide +kernel
private theorem t_41064 : sub12 41064 := by unfold sub12; decide +kernel
private theorem t_159162 : sub12 159162 := by unfold sub12; decide +kernel
private theorem t_198528 : sub12 198528 := by unfold sub12; decide +kernel
private theorem t_316626 : sub12 316626 := by unfold sub12; decide +kernel
private theorem t_14820 : sub12 14820 := by unfold sub12; decide +kernel
private theorem t_132918 : sub12 132918 := by unfold sub12; decide +kernel
private theorem t_211650 : sub12 211650 := by unfold sub12; decide +kernel
private theorem t_329748 : sub12 329748 := by unfold sub12; decide +kernel
private theorem t_19194 : sub12 19194 := by unfold sub12; decide +kernel
private theorem t_137292 : sub12 137292 := by unfold sub12; decide +kernel
private theorem t_216024 : sub12 216024 := by unfold sub12; decide +kernel
private theorem t_334122 : sub12 334122 := by unfold sub12; decide +kernel
private theorem t_32316 : sub12 32316 := by unfold sub12; decide +kernel
private theorem t_150414 : sub12 150414 := by unfold sub12; decide +kernel
private theorem t_189780 : sub12 189780 := by unfold sub12; decide +kernel
private theorem t_307878 : sub12 307878 := by unfold sub12; decide +kernel
private theorem t_2184 : sub12 2184 := by unfold sub12; decide +kernel
private theorem t_120282 : sub12 120282 := by unfold sub12; decide +kernel
private theorem t_199014 : sub12 199014 := by unfold sub12; decide +kernel
private theorem t_317112 : sub12 317112 := by unfold sub12; decide +kernel
private theorem t_15306 : sub12 15306 := by unfold sub12; decide +kernel
private theorem t_133404 : sub12 133404 := by unfold sub12; decide +kernel
private theorem t_172770 : sub12 172770 := by unfold sub12; decide +kernel
private theorem t_290868 : sub12 290868 := by unfold sub12; decide +kernel
private theorem t_19680 : sub12 19680 := by unfold sub12; decide +kernel
private theorem t_137778 : sub12 137778 := by unfold sub12; decide +kernel
private theorem t_177144 : sub12 177144 := by unfold sub12; decide +kernel
private theorem t_295242 : sub12 295242 := by unfold sub12; decide +kernel
private theorem t_190266 : sub12 190266 := by unfold sub12; decide +kernel
private theorem t_308364 : sub12 308364 := by unfold sub12; decide +kernel
private theorem t_111534 : sub12 111534 := by unfold sub12; decide +kernel
private theorem t_347730 : sub12 347730 := by unfold sub12; decide +kernel
private theorem t_139236 : sub12 139236 := by unfold sub12; decide +kernel
private theorem t_257334 : sub12 257334 := by unfold sub12; decide +kernel
private theorem t_60504 : sub12 60504 := by unfold sub12; decide +kernel
private theorem t_296700 : sub12 296700 := by unfold sub12; decide +kernel
private theorem t_73626 : sub12 73626 := by unfold sub12; decide +kernel
private theorem t_309822 : sub12 309822 := by unfold sub12; decide +kernel
private theorem t_112992 : sub12 112992 := by unfold sub12; decide +kernel
private theorem t_231090 : sub12 231090 := by unfold sub12; decide +kernel
private theorem t_130488 : sub12 130488 := by unfold sub12; decide +kernel
private theorem t_248586 : sub12 248586 := by unfold sub12; decide +kernel
private theorem t_51756 : sub12 51756 := by unfold sub12; decide +kernel
private theorem t_287952 : sub12 287952 := by unfold sub12; decide +kernel
private theorem t_78000 : sub12 78000 := by unfold sub12; decide +kernel
private theorem t_314196 : sub12 314196 := by unfold sub12; decide +kernel
private theorem t_117366 : sub12 117366 := by unfold sub12; decide +kernel
private theorem t_235464 : sub12 235464 := by unfold sub12; decide +kernel
private def R_240 : List ℕ := [39606, 275802, 78972, 197070, 13362, 249558, 92094, 210192, 22110, 258306, 100842, 218940, 35232, 271428, 74598, 192696, 41064, 159162, 198528, 316626, 14820, 132918, 211650, 329748, 19194, 137292, 216024, 334122, 32316, 150414, 189780, 307878, 2184, 120282, 199014, 317112, 15306, 133404, 172770, 290868, 19680, 137778, 177144, 295242, 190266, 308364, 111534, 347730, 139236, 257334, 60504, 296700, 73626, 309822, 112992, 231090, 130488, 248586, 51756, 287952, 78000, 314196, 117366, 235464]
private theorem lift_240 : treeOk (fun r _ => decide (r ∈ R_240)) 6 729 486 s6 240 (powTwoMod M 9 240) = true := by unfold R_240; decide +kernel
private theorem all_240 : ∀ r ∈ R_240, sub12 r := (mem_cons_ok t_39606 (mem_cons_ok t_275802 (mem_cons_ok t_78972 (mem_cons_ok t_197070 (mem_cons_ok t_13362 (mem_cons_ok t_249558 (mem_cons_ok t_92094 (mem_cons_ok t_210192 (mem_cons_ok t_22110 (mem_cons_ok t_258306 (mem_cons_ok t_100842 (mem_cons_ok t_218940 (mem_cons_ok t_35232 (mem_cons_ok t_271428 (mem_cons_ok t_74598 (mem_cons_ok t_192696 (mem_cons_ok t_41064 (mem_cons_ok t_159162 (mem_cons_ok t_198528 (mem_cons_ok t_316626 (mem_cons_ok t_14820 (mem_cons_ok t_132918 (mem_cons_ok t_211650 (mem_cons_ok t_329748 (mem_cons_ok t_19194 (mem_cons_ok t_137292 (mem_cons_ok t_216024 (mem_cons_ok t_334122 (mem_cons_ok t_32316 (mem_cons_ok t_150414 (mem_cons_ok t_189780 (mem_cons_ok t_307878 (mem_cons_ok t_2184 (mem_cons_ok t_120282 (mem_cons_ok t_199014 (mem_cons_ok t_317112 (mem_cons_ok t_15306 (mem_cons_ok t_133404 (mem_cons_ok t_172770 (mem_cons_ok t_290868 (mem_cons_ok t_19680 (mem_cons_ok t_137778 (mem_cons_ok t_177144 (mem_cons_ok t_295242 (mem_cons_ok t_190266 (mem_cons_ok t_308364 (mem_cons_ok t_111534 (mem_cons_ok t_347730 (mem_cons_ok t_139236 (mem_cons_ok t_257334 (mem_cons_ok t_60504 (mem_cons_ok t_296700 (mem_cons_ok t_73626 (mem_cons_ok t_309822 (mem_cons_ok t_112992 (mem_cons_ok t_231090 (mem_cons_ok t_130488 (mem_cons_ok t_248586 (mem_cons_ok t_51756 (mem_cons_ok t_287952 (mem_cons_ok t_78000 (mem_cons_ok t_314196 (mem_cons_ok t_117366 (mem_cons_ok t_235464 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_54834 : sub12 54834 := by unfold sub12; decide +kernel
private theorem t_172932 : sub12 172932 := by unfold sub12; decide +kernel
private theorem t_212298 : sub12 212298 := by unfold sub12; decide +kernel
private theorem t_330396 : sub12 330396 := by unfold sub12; decide +kernel
private theorem t_28590 : sub12 28590 := by unfold sub12; decide +kernel
private theorem t_146688 : sub12 146688 := by unfold sub12; decide +kernel
private theorem t_225420 : sub12 225420 := by unfold sub12; decide +kernel
private theorem t_343518 : sub12 343518 := by unfold sub12; decide +kernel
private theorem t_46086 : sub12 46086 := by unfold sub12; decide +kernel
private theorem t_164184 : sub12 164184 := by unfold sub12; decide +kernel
private theorem t_203550 : sub12 203550 := by unfold sub12; decide +kernel
private theorem t_321648 : sub12 321648 := by unfold sub12; decide +kernel
private theorem t_32964 : sub12 32964 := by unfold sub12; decide +kernel
private theorem t_151062 : sub12 151062 := by unfold sub12; decide +kernel
private theorem t_229794 : sub12 229794 := by unfold sub12; decide +kernel
private theorem t_347892 : sub12 347892 := by unfold sub12; decide +kernel
private theorem t_165642 : sub12 165642 := by unfold sub12; decide +kernel
private theorem t_283740 : sub12 283740 := by unfold sub12; decide +kernel
private theorem t_86910 : sub12 86910 := by unfold sub12; decide +kernel
private theorem t_323106 : sub12 323106 := by unfold sub12; decide +kernel
private theorem t_152520 : sub12 152520 := by unfold sub12; decide +kernel
private theorem t_270618 : sub12 270618 := by unfold sub12; decide +kernel
private theorem t_113154 : sub12 113154 := by unfold sub12; decide +kernel
private theorem t_349350 : sub12 349350 := by unfold sub12; decide +kernel
private theorem t_170016 : sub12 170016 := by unfold sub12; decide +kernel
private theorem t_288114 : sub12 288114 := by unfold sub12; decide +kernel
private theorem t_91284 : sub12 91284 := by unfold sub12; decide +kernel
private theorem t_327480 : sub12 327480 := by unfold sub12; decide +kernel
private theorem t_143772 : sub12 143772 := by unfold sub12; decide +kernel
private theorem t_261870 : sub12 261870 := by unfold sub12; decide +kernel
private theorem t_104406 : sub12 104406 := by unfold sub12; decide +kernel
private theorem t_340602 : sub12 340602 := by unfold sub12; decide +kernel
private theorem t_132594 : sub12 132594 := by unfold sub12; decide +kernel
private theorem t_250692 : sub12 250692 := by unfold sub12; decide +kernel
private theorem t_93228 : sub12 93228 := by unfold sub12; decide +kernel
private theorem t_329424 : sub12 329424 := by unfold sub12; decide +kernel
private theorem t_145716 : sub12 145716 := by unfold sub12; decide +kernel
private theorem t_263814 : sub12 263814 := by unfold sub12; decide +kernel
private theorem t_66984 : sub12 66984 := by unfold sub12; decide +kernel
private theorem t_303180 : sub12 303180 := by unfold sub12; decide +kernel
private theorem t_123846 : sub12 123846 := by unfold sub12; decide +kernel
private theorem t_241944 : sub12 241944 := by unfold sub12; decide +kernel
private theorem t_84480 : sub12 84480 := by unfold sub12; decide +kernel
private theorem t_320676 : sub12 320676 := by unfold sub12; decide +kernel
private theorem t_150090 : sub12 150090 := by unfold sub12; decide +kernel
private theorem t_268188 : sub12 268188 := by unfold sub12; decide +kernel
private theorem t_71358 : sub12 71358 := by unfold sub12; decide +kernel
private theorem t_307554 : sub12 307554 := by unfold sub12; decide +kernel
private theorem t_8664 : sub12 8664 := by unfold sub12; decide +kernel
private theorem t_126762 : sub12 126762 := by unfold sub12; decide +kernel
private theorem t_205494 : sub12 205494 := by unfold sub12; decide +kernel
private theorem t_323592 : sub12 323592 := by unfold sub12; decide +kernel
private theorem t_34908 : sub12 34908 := by unfold sub12; decide +kernel
private theorem t_153006 : sub12 153006 := by unfold sub12; decide +kernel
private theorem t_192372 : sub12 192372 := by unfold sub12; decide +kernel
private theorem t_310470 : sub12 310470 := by unfold sub12; decide +kernel
private theorem t_13038 : sub12 13038 := by unfold sub12; decide +kernel
private theorem t_131136 : sub12 131136 := by unfold sub12; decide +kernel
private theorem t_209868 : sub12 209868 := by unfold sub12; decide +kernel
private theorem t_327966 : sub12 327966 := by unfold sub12; decide +kernel
private theorem t_26160 : sub12 26160 := by unfold sub12; decide +kernel
private theorem t_144258 : sub12 144258 := by unfold sub12; decide +kernel
private theorem t_183624 : sub12 183624 := by unfold sub12; decide +kernel
private theorem t_301722 : sub12 301722 := by unfold sub12; decide +kernel
private def R_402 : List ℕ := [54834, 172932, 212298, 330396, 28590, 146688, 225420, 343518, 46086, 164184, 203550, 321648, 32964, 151062, 229794, 347892, 165642, 283740, 86910, 323106, 152520, 270618, 113154, 349350, 170016, 288114, 91284, 327480, 143772, 261870, 104406, 340602, 132594, 250692, 93228, 329424, 145716, 263814, 66984, 303180, 123846, 241944, 84480, 320676, 150090, 268188, 71358, 307554, 8664, 126762, 205494, 323592, 34908, 153006, 192372, 310470, 13038, 131136, 209868, 327966, 26160, 144258, 183624, 301722]
private theorem lift_402 : treeOk (fun r _ => decide (r ∈ R_402)) 6 729 486 s6 402 (powTwoMod M 9 402) = true := by unfold R_402; decide +kernel
private theorem all_402 : ∀ r ∈ R_402, sub12 r := (mem_cons_ok t_54834 (mem_cons_ok t_172932 (mem_cons_ok t_212298 (mem_cons_ok t_330396 (mem_cons_ok t_28590 (mem_cons_ok t_146688 (mem_cons_ok t_225420 (mem_cons_ok t_343518 (mem_cons_ok t_46086 (mem_cons_ok t_164184 (mem_cons_ok t_203550 (mem_cons_ok t_321648 (mem_cons_ok t_32964 (mem_cons_ok t_151062 (mem_cons_ok t_229794 (mem_cons_ok t_347892 (mem_cons_ok t_165642 (mem_cons_ok t_283740 (mem_cons_ok t_86910 (mem_cons_ok t_323106 (mem_cons_ok t_152520 (mem_cons_ok t_270618 (mem_cons_ok t_113154 (mem_cons_ok t_349350 (mem_cons_ok t_170016 (mem_cons_ok t_288114 (mem_cons_ok t_91284 (mem_cons_ok t_327480 (mem_cons_ok t_143772 (mem_cons_ok t_261870 (mem_cons_ok t_104406 (mem_cons_ok t_340602 (mem_cons_ok t_132594 (mem_cons_ok t_250692 (mem_cons_ok t_93228 (mem_cons_ok t_329424 (mem_cons_ok t_145716 (mem_cons_ok t_263814 (mem_cons_ok t_66984 (mem_cons_ok t_303180 (mem_cons_ok t_123846 (mem_cons_ok t_241944 (mem_cons_ok t_84480 (mem_cons_ok t_320676 (mem_cons_ok t_150090 (mem_cons_ok t_268188 (mem_cons_ok t_71358 (mem_cons_ok t_307554 (mem_cons_ok t_8664 (mem_cons_ok t_126762 (mem_cons_ok t_205494 (mem_cons_ok t_323592 (mem_cons_ok t_34908 (mem_cons_ok t_153006 (mem_cons_ok t_192372 (mem_cons_ok t_310470 (mem_cons_ok t_13038 (mem_cons_ok t_131136 (mem_cons_ok t_209868 (mem_cons_ok t_327966 (mem_cons_ok t_26160 (mem_cons_ok t_144258 (mem_cons_ok t_183624 (mem_cons_ok t_301722 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13202 : sub12 13202 := by unfold sub12; decide +kernel
private theorem t_249398 : sub12 249398 := by unfold sub12; decide +kernel
private theorem t_52568 : sub12 52568 := by unfold sub12; decide +kernel
private theorem t_288764 : sub12 288764 := by unfold sub12; decide +kernel
private theorem t_26324 : sub12 26324 := by unfold sub12; decide +kernel
private theorem t_144422 : sub12 144422 := by unfold sub12; decide +kernel
private theorem t_65690 : sub12 65690 := by unfold sub12; decide +kernel
private theorem t_183788 : sub12 183788 := by unfold sub12; decide +kernel
private theorem t_8828 : sub12 8828 := by unfold sub12; decide +kernel
private theorem t_245024 : sub12 245024 := by unfold sub12; decide +kernel
private theorem t_205658 : sub12 205658 := by unfold sub12; decide +kernel
private theorem t_323756 : sub12 323756 := by unfold sub12; decide +kernel
private theorem t_21950 : sub12 21950 := by unfold sub12; decide +kernel
private theorem t_140048 : sub12 140048 := by unfold sub12; decide +kernel
private theorem t_100682 : sub12 100682 := by unfold sub12; decide +kernel
private theorem t_336878 : sub12 336878 := by unfold sub12; decide +kernel
private theorem t_125468 : sub12 125468 := by unfold sub12; decide +kernel
private theorem t_243566 : sub12 243566 := by unfold sub12; decide +kernel
private theorem t_86102 : sub12 86102 := by unfold sub12; decide +kernel
private theorem t_204200 : sub12 204200 := by unfold sub12; decide +kernel
private theorem t_72980 : sub12 72980 := by unfold sub12; decide +kernel
private theorem t_309176 : sub12 309176 := by unfold sub12; decide +kernel
private theorem t_112346 : sub12 112346 := by unfold sub12; decide +kernel
private theorem t_348542 : sub12 348542 := by unfold sub12; decide +kernel
private theorem t_129842 : sub12 129842 := by unfold sub12; decide +kernel
private theorem t_247940 : sub12 247940 := by unfold sub12; decide +kernel
private theorem t_169208 : sub12 169208 := by unfold sub12; decide +kernel
private theorem t_287306 : sub12 287306 := by unfold sub12; decide +kernel
private theorem t_37988 : sub12 37988 := by unfold sub12; decide +kernel
private theorem t_156086 : sub12 156086 := by unfold sub12; decide +kernel
private theorem t_116720 : sub12 116720 := by unfold sub12; decide +kernel
private theorem t_352916 : sub12 352916 := by unfold sub12; decide +kernel
private theorem t_171152 : sub12 171152 := by unfold sub12; decide +kernel
private theorem t_289250 : sub12 289250 := by unfold sub12; decide +kernel
private theorem t_210518 : sub12 210518 := by unfold sub12; decide +kernel
private theorem t_328616 : sub12 328616 := by unfold sub12; decide +kernel
private theorem t_66176 : sub12 66176 := by unfold sub12; decide +kernel
private theorem t_302372 : sub12 302372 := by unfold sub12; decide +kernel
private theorem t_105542 : sub12 105542 := by unfold sub12; decide +kernel
private theorem t_341738 : sub12 341738 := by unfold sub12; decide +kernel
private theorem t_18062 : sub12 18062 := by unfold sub12; decide +kernel
private theorem t_254258 : sub12 254258 := by unfold sub12; decide +kernel
private theorem t_214892 : sub12 214892 := by unfold sub12; decide +kernel
private theorem t_332990 : sub12 332990 := by unfold sub12; decide +kernel
private theorem t_31184 : sub12 31184 := by unfold sub12; decide +kernel
private theorem t_149282 : sub12 149282 := by unfold sub12; decide +kernel
private theorem t_109916 : sub12 109916 := by unfold sub12; decide +kernel
private theorem t_346112 : sub12 346112 := by unfold sub12; decide +kernel
private theorem t_3482 : sub12 3482 := by unfold sub12; decide +kernel
private theorem t_121580 : sub12 121580 := by unfold sub12; decide +kernel
private theorem t_82214 : sub12 82214 := by unfold sub12; decide +kernel
private theorem t_318410 : sub12 318410 := by unfold sub12; decide +kernel
private theorem t_134702 : sub12 134702 := by unfold sub12; decide +kernel
private theorem t_252800 : sub12 252800 := by unfold sub12; decide +kernel
private theorem t_95336 : sub12 95336 := by unfold sub12; decide +kernel
private theorem t_213434 : sub12 213434 := by unfold sub12; decide +kernel
private theorem t_51596 : sub12 51596 := by unfold sub12; decide +kernel
private theorem t_169694 : sub12 169694 := by unfold sub12; decide +kernel
private theorem t_90962 : sub12 90962 := by unfold sub12; decide +kernel
private theorem t_209060 : sub12 209060 := by unfold sub12; decide +kernel
private theorem t_38474 : sub12 38474 := by unfold sub12; decide +kernel
private theorem t_274670 : sub12 274670 := by unfold sub12; decide +kernel
private theorem t_77840 : sub12 77840 := by unfold sub12; decide +kernel
private theorem t_314036 : sub12 314036 := by unfold sub12; decide +kernel
private def R_80 : List ℕ := [13202, 249398, 52568, 288764, 26324, 144422, 65690, 183788, 8828, 245024, 205658, 323756, 21950, 140048, 100682, 336878, 125468, 243566, 86102, 204200, 72980, 309176, 112346, 348542, 129842, 247940, 169208, 287306, 37988, 156086, 116720, 352916, 171152, 289250, 210518, 328616, 66176, 302372, 105542, 341738, 18062, 254258, 214892, 332990, 31184, 149282, 109916, 346112, 3482, 121580, 82214, 318410, 134702, 252800, 95336, 213434, 51596, 169694, 90962, 209060, 38474, 274670, 77840, 314036]
private theorem lift_80 : treeOk (fun r _ => decide (r ∈ R_80)) 6 729 486 s6 80 (powTwoMod M 9 80) = true := by unfold R_80; decide +kernel
private theorem all_80 : ∀ r ∈ R_80, sub12 r := (mem_cons_ok t_13202 (mem_cons_ok t_249398 (mem_cons_ok t_52568 (mem_cons_ok t_288764 (mem_cons_ok t_26324 (mem_cons_ok t_144422 (mem_cons_ok t_65690 (mem_cons_ok t_183788 (mem_cons_ok t_8828 (mem_cons_ok t_245024 (mem_cons_ok t_205658 (mem_cons_ok t_323756 (mem_cons_ok t_21950 (mem_cons_ok t_140048 (mem_cons_ok t_100682 (mem_cons_ok t_336878 (mem_cons_ok t_125468 (mem_cons_ok t_243566 (mem_cons_ok t_86102 (mem_cons_ok t_204200 (mem_cons_ok t_72980 (mem_cons_ok t_309176 (mem_cons_ok t_112346 (mem_cons_ok t_348542 (mem_cons_ok t_129842 (mem_cons_ok t_247940 (mem_cons_ok t_169208 (mem_cons_ok t_287306 (mem_cons_ok t_37988 (mem_cons_ok t_156086 (mem_cons_ok t_116720 (mem_cons_ok t_352916 (mem_cons_ok t_171152 (mem_cons_ok t_289250 (mem_cons_ok t_210518 (mem_cons_ok t_328616 (mem_cons_ok t_66176 (mem_cons_ok t_302372 (mem_cons_ok t_105542 (mem_cons_ok t_341738 (mem_cons_ok t_18062 (mem_cons_ok t_254258 (mem_cons_ok t_214892 (mem_cons_ok t_332990 (mem_cons_ok t_31184 (mem_cons_ok t_149282 (mem_cons_ok t_109916 (mem_cons_ok t_346112 (mem_cons_ok t_3482 (mem_cons_ok t_121580 (mem_cons_ok t_82214 (mem_cons_ok t_318410 (mem_cons_ok t_134702 (mem_cons_ok t_252800 (mem_cons_ok t_95336 (mem_cons_ok t_213434 (mem_cons_ok t_51596 (mem_cons_ok t_169694 (mem_cons_ok t_90962 (mem_cons_ok t_209060 (mem_cons_ok t_38474 (mem_cons_ok t_274670 (mem_cons_ok t_77840 (mem_cons_ok t_314036 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39608 : sub12 39608 := by unfold sub12; decide +kernel
private theorem t_275804 : sub12 275804 := by unfold sub12; decide +kernel
private theorem t_78974 : sub12 78974 := by unfold sub12; decide +kernel
private theorem t_315170 : sub12 315170 := by unfold sub12; decide +kernel
private theorem t_144584 : sub12 144584 := by unfold sub12; decide +kernel
private theorem t_262682 : sub12 262682 := by unfold sub12; decide +kernel
private theorem t_183950 : sub12 183950 := by unfold sub12; decide +kernel
private theorem t_302048 : sub12 302048 := by unfold sub12; decide +kernel
private theorem t_140210 : sub12 140210 := by unfold sub12; decide +kernel
private theorem t_258308 : sub12 258308 := by unfold sub12; decide +kernel
private theorem t_100844 : sub12 100844 := by unfold sub12; decide +kernel
private theorem t_218942 : sub12 218942 := by unfold sub12; decide +kernel
private theorem t_35234 : sub12 35234 := by unfold sub12; decide +kernel
private theorem t_271430 : sub12 271430 := by unfold sub12; decide +kernel
private theorem t_232064 : sub12 232064 := by unfold sub12; decide +kernel
private theorem t_350162 : sub12 350162 := by unfold sub12; decide +kernel
private theorem t_41066 : sub12 41066 := by unfold sub12; decide +kernel
private theorem t_159164 : sub12 159164 := by unfold sub12; decide +kernel
private theorem t_80432 : sub12 80432 := by unfold sub12; decide +kernel
private theorem t_198530 : sub12 198530 := by unfold sub12; decide +kernel
private theorem t_172286 : sub12 172286 := by unfold sub12; decide +kernel
private theorem t_290384 : sub12 290384 := by unfold sub12; decide +kernel
private theorem t_211652 : sub12 211652 := by unfold sub12; decide +kernel
private theorem t_329750 : sub12 329750 := by unfold sub12; decide +kernel
private theorem t_128546 : sub12 128546 := by unfold sub12; decide +kernel
private theorem t_246644 : sub12 246644 := by unfold sub12; decide +kernel
private theorem t_167912 : sub12 167912 := by unfold sub12; decide +kernel
private theorem t_286010 : sub12 286010 := by unfold sub12; decide +kernel
private theorem t_36692 : sub12 36692 := by unfold sub12; decide +kernel
private theorem t_154790 : sub12 154790 := by unfold sub12; decide +kernel
private theorem t_115424 : sub12 115424 := by unfold sub12; decide +kernel
private theorem t_351620 : sub12 351620 := by unfold sub12; decide +kernel
private theorem t_118826 : sub12 118826 := by unfold sub12; decide +kernel
private theorem t_236924 : sub12 236924 := by unfold sub12; decide +kernel
private theorem t_79460 : sub12 79460 := by unfold sub12; decide +kernel
private theorem t_197558 : sub12 197558 := by unfold sub12; decide +kernel
private theorem t_66338 : sub12 66338 := by unfold sub12; decide +kernel
private theorem t_302534 : sub12 302534 := by unfold sub12; decide +kernel
private theorem t_105704 : sub12 105704 := by unfold sub12; decide +kernel
private theorem t_341900 : sub12 341900 := by unfold sub12; decide +kernel
private theorem t_123200 : sub12 123200 := by unfold sub12; decide +kernel
private theorem t_241298 : sub12 241298 := by unfold sub12; decide +kernel
private theorem t_162566 : sub12 162566 := by unfold sub12; decide +kernel
private theorem t_280664 : sub12 280664 := by unfold sub12; decide +kernel
private theorem t_31346 : sub12 31346 := by unfold sub12; decide +kernel
private theorem t_149444 : sub12 149444 := by unfold sub12; decide +kernel
private theorem t_110078 : sub12 110078 := by unfold sub12; decide +kernel
private theorem t_346274 : sub12 346274 := by unfold sub12; decide +kernel
private theorem t_2186 : sub12 2186 := by unfold sub12; decide +kernel
private theorem t_238382 : sub12 238382 := by unfold sub12; decide +kernel
private theorem t_199016 : sub12 199016 := by unfold sub12; decide +kernel
private theorem t_317114 : sub12 317114 := by unfold sub12; decide +kernel
private theorem t_15308 : sub12 15308 := by unfold sub12; decide +kernel
private theorem t_133406 : sub12 133406 := by unfold sub12; decide +kernel
private theorem t_94040 : sub12 94040 := by unfold sub12; decide +kernel
private theorem t_330236 : sub12 330236 := by unfold sub12; decide +kernel
private theorem t_6560 : sub12 6560 := by unfold sub12; decide +kernel
private theorem t_242756 : sub12 242756 := by unfold sub12; decide +kernel
private theorem t_45926 : sub12 45926 := by unfold sub12; decide +kernel
private theorem t_282122 : sub12 282122 := by unfold sub12; decide +kernel
private theorem t_19682 : sub12 19682 := by unfold sub12; decide +kernel
private theorem t_137780 : sub12 137780 := by unfold sub12; decide +kernel
private theorem t_59048 : sub12 59048 := by unfold sub12; decide +kernel
private theorem t_177146 : sub12 177146 := by unfold sub12; decide +kernel
private def R_242 : List ℕ := [39608, 275804, 78974, 315170, 144584, 262682, 183950, 302048, 140210, 258308, 100844, 218942, 35234, 271430, 232064, 350162, 41066, 159164, 80432, 198530, 172286, 290384, 211652, 329750, 128546, 246644, 167912, 286010, 36692, 154790, 115424, 351620, 118826, 236924, 79460, 197558, 66338, 302534, 105704, 341900, 123200, 241298, 162566, 280664, 31346, 149444, 110078, 346274, 2186, 238382, 199016, 317114, 15308, 133406, 94040, 330236, 6560, 242756, 45926, 282122, 19682, 137780, 59048, 177146]
private theorem lift_242 : treeOk (fun r _ => decide (r ∈ R_242)) 6 729 486 s6 242 (powTwoMod M 9 242) = true := by unfold R_242; decide +kernel
private theorem all_242 : ∀ r ∈ R_242, sub12 r := (mem_cons_ok t_39608 (mem_cons_ok t_275804 (mem_cons_ok t_78974 (mem_cons_ok t_315170 (mem_cons_ok t_144584 (mem_cons_ok t_262682 (mem_cons_ok t_183950 (mem_cons_ok t_302048 (mem_cons_ok t_140210 (mem_cons_ok t_258308 (mem_cons_ok t_100844 (mem_cons_ok t_218942 (mem_cons_ok t_35234 (mem_cons_ok t_271430 (mem_cons_ok t_232064 (mem_cons_ok t_350162 (mem_cons_ok t_41066 (mem_cons_ok t_159164 (mem_cons_ok t_80432 (mem_cons_ok t_198530 (mem_cons_ok t_172286 (mem_cons_ok t_290384 (mem_cons_ok t_211652 (mem_cons_ok t_329750 (mem_cons_ok t_128546 (mem_cons_ok t_246644 (mem_cons_ok t_167912 (mem_cons_ok t_286010 (mem_cons_ok t_36692 (mem_cons_ok t_154790 (mem_cons_ok t_115424 (mem_cons_ok t_351620 (mem_cons_ok t_118826 (mem_cons_ok t_236924 (mem_cons_ok t_79460 (mem_cons_ok t_197558 (mem_cons_ok t_66338 (mem_cons_ok t_302534 (mem_cons_ok t_105704 (mem_cons_ok t_341900 (mem_cons_ok t_123200 (mem_cons_ok t_241298 (mem_cons_ok t_162566 (mem_cons_ok t_280664 (mem_cons_ok t_31346 (mem_cons_ok t_149444 (mem_cons_ok t_110078 (mem_cons_ok t_346274 (mem_cons_ok t_2186 (mem_cons_ok t_238382 (mem_cons_ok t_199016 (mem_cons_ok t_317114 (mem_cons_ok t_15308 (mem_cons_ok t_133406 (mem_cons_ok t_94040 (mem_cons_ok t_330236 (mem_cons_ok t_6560 (mem_cons_ok t_242756 (mem_cons_ok t_45926 (mem_cons_ok t_282122 (mem_cons_ok t_19682 (mem_cons_ok t_137780 (mem_cons_ok t_59048 (mem_cons_ok t_177146 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift1_74 : treeOk (fun r _ => decide (r = 74 ∨ r = 398)) 1 243 162 s5 74 (powTwoMod M 8 74) = true := by decide +kernel
private theorem lift1_78 : treeOk (fun r _ => decide (r = 240 ∨ r = 402)) 1 243 162 s5 78 (powTwoMod M 8 78) = true := by decide +kernel
private theorem lift1_80 : treeOk (fun r _ => decide (r = 80 ∨ r = 242)) 1 243 162 s5 80 (powTwoMod M 8 80) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro n hlo hhi hr
  have hlt : n < 774840978 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h74 | h78 | h80
  · exact row162_sound 74 (by decide) 74 398 lift1_74 n h74
      (fun hm => row486_sound 74 (by decide) R_74 lift_74 all_74 n hm hlo hlt)
      (fun hm => row486_sound 398 (by decide) R_398 lift_398 all_398 n hm hlo hlt)
  · exact row162_sound 78 (by decide) 240 402 lift1_78 n h78
      (fun hm => row486_sound 240 (by decide) R_240 lift_240 all_240 n hm hlo hlt)
      (fun hm => row486_sound 402 (by decide) R_402 lift_402 all_402 n hm hlo hlt)
  · exact row162_sound 80 (by decide) 80 242 lift1_80 n h80
      (fun hm => row486_sound 80 (by decide) R_80 lift_80 all_80 n hm hlo hlt)
      (fun hm => row486_sound 242 (by decide) R_242 lift_242 all_242 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3.main
