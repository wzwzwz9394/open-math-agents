import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.
Verifies exponents in (258280326, 774840978] for classes [2, 8, 20, 24] mod 162
via a Hensel lifting tree modulo 3 ^ 56.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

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

private theorem t_2 : sub12 2 := by unfold sub12; decide +kernel
private theorem t_118100 : sub12 118100 := by unfold sub12; decide +kernel
private theorem t_39368 : sub12 39368 := by unfold sub12; decide +kernel
private theorem t_157466 : sub12 157466 := by unfold sub12; decide +kernel
private theorem t_13124 : sub12 13124 := by unfold sub12; decide +kernel
private theorem t_249320 : sub12 249320 := by unfold sub12; decide +kernel
private theorem t_52490 : sub12 52490 := by unfold sub12; decide +kernel
private theorem t_288686 : sub12 288686 := by unfold sub12; decide +kernel
private theorem t_122474 : sub12 122474 := by unfold sub12; decide +kernel
private theorem t_240572 : sub12 240572 := by unfold sub12; decide +kernel
private theorem t_83108 : sub12 83108 := by unfold sub12; decide +kernel
private theorem t_201206 : sub12 201206 := by unfold sub12; decide +kernel
private theorem t_17498 : sub12 17498 := by unfold sub12; decide +kernel
private theorem t_135596 : sub12 135596 := by unfold sub12; decide +kernel
private theorem t_96230 : sub12 96230 := by unfold sub12; decide +kernel
private theorem t_332426 : sub12 332426 := by unfold sub12; decide +kernel
private theorem t_40826 : sub12 40826 := by unfold sub12; decide +kernel
private theorem t_158924 : sub12 158924 := by unfold sub12; decide +kernel
private theorem t_80192 : sub12 80192 := by unfold sub12; decide +kernel
private theorem t_198290 : sub12 198290 := by unfold sub12; decide +kernel
private theorem t_145802 : sub12 145802 := by unfold sub12; decide +kernel
private theorem t_263900 : sub12 263900 := by unfold sub12; decide +kernel
private theorem t_185168 : sub12 185168 := by unfold sub12; decide +kernel
private theorem t_303266 : sub12 303266 := by unfold sub12; decide +kernel
private theorem t_123932 : sub12 123932 := by unfold sub12; decide +kernel
private theorem t_242030 : sub12 242030 := by unfold sub12; decide +kernel
private theorem t_163298 : sub12 163298 := by unfold sub12; decide +kernel
private theorem t_281396 : sub12 281396 := by unfold sub12; decide +kernel
private theorem t_32078 : sub12 32078 := by unfold sub12; decide +kernel
private theorem t_268274 : sub12 268274 := by unfold sub12; decide +kernel
private theorem t_228908 : sub12 228908 := by unfold sub12; decide +kernel
private theorem t_347006 : sub12 347006 := by unfold sub12; decide +kernel
private theorem t_13610 : sub12 13610 := by unfold sub12; decide +kernel
private theorem t_131708 : sub12 131708 := by unfold sub12; decide +kernel
private theorem t_52976 : sub12 52976 := by unfold sub12; decide +kernel
private theorem t_171074 : sub12 171074 := by unfold sub12; decide +kernel
private theorem t_26732 : sub12 26732 := by unfold sub12; decide +kernel
private theorem t_262928 : sub12 262928 := by unfold sub12; decide +kernel
private theorem t_66098 : sub12 66098 := by unfold sub12; decide +kernel
private theorem t_302294 : sub12 302294 := by unfold sub12; decide +kernel
private theorem t_48602 : sub12 48602 := by unfold sub12; decide +kernel
private theorem t_284798 : sub12 284798 := by unfold sub12; decide +kernel
private theorem t_87968 : sub12 87968 := by unfold sub12; decide +kernel
private theorem t_324164 : sub12 324164 := by unfold sub12; decide +kernel
private theorem t_179822 : sub12 179822 := by unfold sub12; decide +kernel
private theorem t_297920 : sub12 297920 := by unfold sub12; decide +kernel
private theorem t_219188 : sub12 219188 := by unfold sub12; decide +kernel
private theorem t_337286 : sub12 337286 := by unfold sub12; decide +kernel
private theorem t_159410 : sub12 159410 := by unfold sub12; decide +kernel
private theorem t_277508 : sub12 277508 := by unfold sub12; decide +kernel
private theorem t_198776 : sub12 198776 := by unfold sub12; decide +kernel
private theorem t_316874 : sub12 316874 := by unfold sub12; decide +kernel
private theorem t_54434 : sub12 54434 := by unfold sub12; decide +kernel
private theorem t_172532 : sub12 172532 := by unfold sub12; decide +kernel
private theorem t_93800 : sub12 93800 := by unfold sub12; decide +kernel
private theorem t_211898 : sub12 211898 := by unfold sub12; decide +kernel
private theorem t_10694 : sub12 10694 := by unfold sub12; decide +kernel
private theorem t_128792 : sub12 128792 := by unfold sub12; decide +kernel
private theorem t_89426 : sub12 89426 := by unfold sub12; decide +kernel
private theorem t_325622 : sub12 325622 := by unfold sub12; decide +kernel
private theorem t_76304 : sub12 76304 := by unfold sub12; decide +kernel
private theorem t_194402 : sub12 194402 := by unfold sub12; decide +kernel
private theorem t_115670 : sub12 115670 := by unfold sub12; decide +kernel
private theorem t_233768 : sub12 233768 := by unfold sub12; decide +kernel
private def R_2 : List ℕ := [2, 118100, 39368, 157466, 13124, 249320, 52490, 288686, 122474, 240572, 83108, 201206, 17498, 135596, 96230, 332426, 40826, 158924, 80192, 198290, 145802, 263900, 185168, 303266, 123932, 242030, 163298, 281396, 32078, 268274, 228908, 347006, 13610, 131708, 52976, 171074, 26732, 262928, 66098, 302294, 48602, 284798, 87968, 324164, 179822, 297920, 219188, 337286, 159410, 277508, 198776, 316874, 54434, 172532, 93800, 211898, 10694, 128792, 89426, 325622, 76304, 194402, 115670, 233768]
private theorem lift_2 : treeOk (fun r _ => decide (r ∈ R_2)) 6 729 486 s6 2 (powTwoMod M 9 2) = true := by unfold R_2; decide +kernel
private theorem all_2 : ∀ r ∈ R_2, sub12 r := (mem_cons_ok t_2 (mem_cons_ok t_118100 (mem_cons_ok t_39368 (mem_cons_ok t_157466 (mem_cons_ok t_13124 (mem_cons_ok t_249320 (mem_cons_ok t_52490 (mem_cons_ok t_288686 (mem_cons_ok t_122474 (mem_cons_ok t_240572 (mem_cons_ok t_83108 (mem_cons_ok t_201206 (mem_cons_ok t_17498 (mem_cons_ok t_135596 (mem_cons_ok t_96230 (mem_cons_ok t_332426 (mem_cons_ok t_40826 (mem_cons_ok t_158924 (mem_cons_ok t_80192 (mem_cons_ok t_198290 (mem_cons_ok t_145802 (mem_cons_ok t_263900 (mem_cons_ok t_185168 (mem_cons_ok t_303266 (mem_cons_ok t_123932 (mem_cons_ok t_242030 (mem_cons_ok t_163298 (mem_cons_ok t_281396 (mem_cons_ok t_32078 (mem_cons_ok t_268274 (mem_cons_ok t_228908 (mem_cons_ok t_347006 (mem_cons_ok t_13610 (mem_cons_ok t_131708 (mem_cons_ok t_52976 (mem_cons_ok t_171074 (mem_cons_ok t_26732 (mem_cons_ok t_262928 (mem_cons_ok t_66098 (mem_cons_ok t_302294 (mem_cons_ok t_48602 (mem_cons_ok t_284798 (mem_cons_ok t_87968 (mem_cons_ok t_324164 (mem_cons_ok t_179822 (mem_cons_ok t_297920 (mem_cons_ok t_219188 (mem_cons_ok t_337286 (mem_cons_ok t_159410 (mem_cons_ok t_277508 (mem_cons_ok t_198776 (mem_cons_ok t_316874 (mem_cons_ok t_54434 (mem_cons_ok t_172532 (mem_cons_ok t_93800 (mem_cons_ok t_211898 (mem_cons_ok t_10694 (mem_cons_ok t_128792 (mem_cons_ok t_89426 (mem_cons_ok t_325622 (mem_cons_ok t_76304 (mem_cons_ok t_194402 (mem_cons_ok t_115670 (mem_cons_ok t_233768 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_43904 : sub12 43904 := by unfold sub12; decide +kernel
private theorem t_162002 : sub12 162002 := by unfold sub12; decide +kernel
private theorem t_83270 : sub12 83270 := by unfold sub12; decide +kernel
private theorem t_201368 : sub12 201368 := by unfold sub12; decide +kernel
private theorem t_57026 : sub12 57026 := by unfold sub12; decide +kernel
private theorem t_293222 : sub12 293222 := by unfold sub12; decide +kernel
private theorem t_96392 : sub12 96392 := by unfold sub12; decide +kernel
private theorem t_332588 : sub12 332588 := by unfold sub12; decide +kernel
private theorem t_127010 : sub12 127010 := by unfold sub12; decide +kernel
private theorem t_245108 : sub12 245108 := by unfold sub12; decide +kernel
private theorem t_166376 : sub12 166376 := by unfold sub12; decide +kernel
private theorem t_284474 : sub12 284474 := by unfold sub12; decide +kernel
private theorem t_22034 : sub12 22034 := by unfold sub12; decide +kernel
private theorem t_140132 : sub12 140132 := by unfold sub12; decide +kernel
private theorem t_61400 : sub12 61400 := by unfold sub12; decide +kernel
private theorem t_179498 : sub12 179498 := by unfold sub12; decide +kernel
private theorem t_16202 : sub12 16202 := by unfold sub12; decide +kernel
private theorem t_252398 : sub12 252398 := by unfold sub12; decide +kernel
private theorem t_55568 : sub12 55568 := by unfold sub12; decide +kernel
private theorem t_291764 : sub12 291764 := by unfold sub12; decide +kernel
private theorem t_147422 : sub12 147422 := by unfold sub12; decide +kernel
private theorem t_265520 : sub12 265520 := by unfold sub12; decide +kernel
private theorem t_186788 : sub12 186788 := by unfold sub12; decide +kernel
private theorem t_304886 : sub12 304886 := by unfold sub12; decide +kernel
private theorem t_20576 : sub12 20576 := by unfold sub12; decide +kernel
private theorem t_138674 : sub12 138674 := by unfold sub12; decide +kernel
private theorem t_99308 : sub12 99308 := by unfold sub12; decide +kernel
private theorem t_335504 : sub12 335504 := by unfold sub12; decide +kernel
private theorem t_33698 : sub12 33698 := by unfold sub12; decide +kernel
private theorem t_269894 : sub12 269894 := by unfold sub12; decide +kernel
private theorem t_230528 : sub12 230528 := by unfold sub12; decide +kernel
private theorem t_348626 : sub12 348626 := by unfold sub12; decide +kernel
private theorem t_13772 : sub12 13772 := by unfold sub12; decide +kernel
private theorem t_249968 : sub12 249968 := by unfold sub12; decide +kernel
private theorem t_210602 : sub12 210602 := by unfold sub12; decide +kernel
private theorem t_328700 : sub12 328700 := by unfold sub12; decide +kernel
private theorem t_144992 : sub12 144992 := by unfold sub12; decide +kernel
private theorem t_263090 : sub12 263090 := by unfold sub12; decide +kernel
private theorem t_105626 : sub12 105626 := by unfold sub12; decide +kernel
private theorem t_223724 : sub12 223724 := by unfold sub12; decide +kernel
private theorem t_57512 : sub12 57512 := by unfold sub12; decide +kernel
private theorem t_293708 : sub12 293708 := by unfold sub12; decide +kernel
private theorem t_96878 : sub12 96878 := by unfold sub12; decide +kernel
private theorem t_333074 : sub12 333074 := by unfold sub12; decide +kernel
private theorem t_188732 : sub12 188732 := by unfold sub12; decide +kernel
private theorem t_306830 : sub12 306830 := by unfold sub12; decide +kernel
private theorem t_228098 : sub12 228098 := by unfold sub12; decide +kernel
private theorem t_346196 : sub12 346196 := by unfold sub12; decide +kernel
private theorem t_42932 : sub12 42932 := by unfold sub12; decide +kernel
private theorem t_161030 : sub12 161030 := by unfold sub12; decide +kernel
private theorem t_82298 : sub12 82298 := by unfold sub12; decide +kernel
private theorem t_200396 : sub12 200396 := by unfold sub12; decide +kernel
private theorem t_147908 : sub12 147908 := by unfold sub12; decide +kernel
private theorem t_266006 : sub12 266006 := by unfold sub12; decide +kernel
private theorem t_187274 : sub12 187274 := by unfold sub12; decide +kernel
private theorem t_305372 : sub12 305372 := by unfold sub12; decide +kernel
private theorem t_64802 : sub12 64802 := by unfold sub12; decide +kernel
private theorem t_182900 : sub12 182900 := by unfold sub12; decide +kernel
private theorem t_104168 : sub12 104168 := by unfold sub12; decide +kernel
private theorem t_222266 : sub12 222266 := by unfold sub12; decide +kernel
private theorem t_77924 : sub12 77924 := by unfold sub12; decide +kernel
private theorem t_314120 : sub12 314120 := by unfold sub12; decide +kernel
private theorem t_117290 : sub12 117290 := by unfold sub12; decide +kernel
private theorem t_353486 : sub12 353486 := by unfold sub12; decide +kernel
private def R_164 : List ℕ := [43904, 162002, 83270, 201368, 57026, 293222, 96392, 332588, 127010, 245108, 166376, 284474, 22034, 140132, 61400, 179498, 16202, 252398, 55568, 291764, 147422, 265520, 186788, 304886, 20576, 138674, 99308, 335504, 33698, 269894, 230528, 348626, 13772, 249968, 210602, 328700, 144992, 263090, 105626, 223724, 57512, 293708, 96878, 333074, 188732, 306830, 228098, 346196, 42932, 161030, 82298, 200396, 147908, 266006, 187274, 305372, 64802, 182900, 104168, 222266, 77924, 314120, 117290, 353486]
private theorem lift_164 : treeOk (fun r _ => decide (r ∈ R_164)) 6 729 486 s6 164 (powTwoMod M 9 164) = true := by unfold R_164; decide +kernel
private theorem all_164 : ∀ r ∈ R_164, sub12 r := (mem_cons_ok t_43904 (mem_cons_ok t_162002 (mem_cons_ok t_83270 (mem_cons_ok t_201368 (mem_cons_ok t_57026 (mem_cons_ok t_293222 (mem_cons_ok t_96392 (mem_cons_ok t_332588 (mem_cons_ok t_127010 (mem_cons_ok t_245108 (mem_cons_ok t_166376 (mem_cons_ok t_284474 (mem_cons_ok t_22034 (mem_cons_ok t_140132 (mem_cons_ok t_61400 (mem_cons_ok t_179498 (mem_cons_ok t_16202 (mem_cons_ok t_252398 (mem_cons_ok t_55568 (mem_cons_ok t_291764 (mem_cons_ok t_147422 (mem_cons_ok t_265520 (mem_cons_ok t_186788 (mem_cons_ok t_304886 (mem_cons_ok t_20576 (mem_cons_ok t_138674 (mem_cons_ok t_99308 (mem_cons_ok t_335504 (mem_cons_ok t_33698 (mem_cons_ok t_269894 (mem_cons_ok t_230528 (mem_cons_ok t_348626 (mem_cons_ok t_13772 (mem_cons_ok t_249968 (mem_cons_ok t_210602 (mem_cons_ok t_328700 (mem_cons_ok t_144992 (mem_cons_ok t_263090 (mem_cons_ok t_105626 (mem_cons_ok t_223724 (mem_cons_ok t_57512 (mem_cons_ok t_293708 (mem_cons_ok t_96878 (mem_cons_ok t_333074 (mem_cons_ok t_188732 (mem_cons_ok t_306830 (mem_cons_ok t_228098 (mem_cons_ok t_346196 (mem_cons_ok t_42932 (mem_cons_ok t_161030 (mem_cons_ok t_82298 (mem_cons_ok t_200396 (mem_cons_ok t_147908 (mem_cons_ok t_266006 (mem_cons_ok t_187274 (mem_cons_ok t_305372 (mem_cons_ok t_64802 (mem_cons_ok t_182900 (mem_cons_ok t_104168 (mem_cons_ok t_222266 (mem_cons_ok t_77924 (mem_cons_ok t_314120 (mem_cons_ok t_117290 (mem_cons_ok t_353486 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_8 : sub12 8 := by unfold sub12; decide +kernel
private theorem t_118106 : sub12 118106 := by unfold sub12; decide +kernel
private theorem t_39374 : sub12 39374 := by unfold sub12; decide +kernel
private theorem t_157472 : sub12 157472 := by unfold sub12; decide +kernel
private theorem t_131228 : sub12 131228 := by unfold sub12; decide +kernel
private theorem t_249326 : sub12 249326 := by unfold sub12; decide +kernel
private theorem t_170594 : sub12 170594 := by unfold sub12; decide +kernel
private theorem t_288692 : sub12 288692 := by unfold sub12; decide +kernel
private theorem t_161846 : sub12 161846 := by unfold sub12; decide +kernel
private theorem t_279944 : sub12 279944 := by unfold sub12; decide +kernel
private theorem t_201212 : sub12 201212 := by unfold sub12; decide +kernel
private theorem t_319310 : sub12 319310 := by unfold sub12; decide +kernel
private theorem t_56870 : sub12 56870 := by unfold sub12; decide +kernel
private theorem t_293066 : sub12 293066 := by unfold sub12; decide +kernel
private theorem t_96236 : sub12 96236 := by unfold sub12; decide +kernel
private theorem t_332432 : sub12 332432 := by unfold sub12; decide +kernel
private theorem t_53954 : sub12 53954 := by unfold sub12; decide +kernel
private theorem t_290150 : sub12 290150 := by unfold sub12; decide +kernel
private theorem t_93320 : sub12 93320 := by unfold sub12; decide +kernel
private theorem t_329516 : sub12 329516 := by unfold sub12; decide +kernel
private theorem t_67076 : sub12 67076 := by unfold sub12; decide +kernel
private theorem t_185174 : sub12 185174 := by unfold sub12; decide +kernel
private theorem t_106442 : sub12 106442 := by unfold sub12; decide +kernel
private theorem t_224540 : sub12 224540 := by unfold sub12; decide +kernel
private theorem t_137060 : sub12 137060 := by unfold sub12; decide +kernel
private theorem t_255158 : sub12 255158 := by unfold sub12; decide +kernel
private theorem t_97694 : sub12 97694 := by unfold sub12; decide +kernel
private theorem t_215792 : sub12 215792 := by unfold sub12; decide +kernel
private theorem t_32084 : sub12 32084 := by unfold sub12; decide +kernel
private theorem t_268280 : sub12 268280 := by unfold sub12; decide +kernel
private theorem t_228914 : sub12 228914 := by unfold sub12; decide +kernel
private theorem t_347012 : sub12 347012 := by unfold sub12; decide +kernel
private theorem t_17990 : sub12 17990 := by unfold sub12; decide +kernel
private theorem t_254186 : sub12 254186 := by unfold sub12; decide +kernel
private theorem t_214820 : sub12 214820 := by unfold sub12; decide +kernel
private theorem t_332918 : sub12 332918 := by unfold sub12; decide +kernel
private theorem t_31112 : sub12 31112 := by unfold sub12; decide +kernel
private theorem t_149210 : sub12 149210 := by unfold sub12; decide +kernel
private theorem t_109844 : sub12 109844 := by unfold sub12; decide +kernel
private theorem t_346040 : sub12 346040 := by unfold sub12; decide +kernel
private theorem t_22364 : sub12 22364 := by unfold sub12; decide +kernel
private theorem t_140462 : sub12 140462 := by unfold sub12; decide +kernel
private theorem t_61730 : sub12 61730 := by unfold sub12; decide +kernel
private theorem t_179828 : sub12 179828 := by unfold sub12; decide +kernel
private theorem t_153584 : sub12 153584 := by unfold sub12; decide +kernel
private theorem t_271682 : sub12 271682 := by unfold sub12; decide +kernel
private theorem t_192950 : sub12 192950 := by unfold sub12; decide +kernel
private theorem t_311048 : sub12 311048 := by unfold sub12; decide +kernel
private theorem t_45692 : sub12 45692 := by unfold sub12; decide +kernel
private theorem t_281888 : sub12 281888 := by unfold sub12; decide +kernel
private theorem t_85058 : sub12 85058 := by unfold sub12; decide +kernel
private theorem t_321254 : sub12 321254 := by unfold sub12; decide +kernel
private theorem t_150668 : sub12 150668 := by unfold sub12; decide +kernel
private theorem t_268766 : sub12 268766 := by unfold sub12; decide +kernel
private theorem t_190034 : sub12 190034 := by unfold sub12; decide +kernel
private theorem t_308132 : sub12 308132 := by unfold sub12; decide +kernel
private theorem t_128798 : sub12 128798 := by unfold sub12; decide +kernel
private theorem t_246896 : sub12 246896 := by unfold sub12; decide +kernel
private theorem t_89432 : sub12 89432 := by unfold sub12; decide +kernel
private theorem t_207530 : sub12 207530 := by unfold sub12; decide +kernel
private theorem t_76310 : sub12 76310 := by unfold sub12; decide +kernel
private theorem t_312506 : sub12 312506 := by unfold sub12; decide +kernel
private theorem t_115676 : sub12 115676 := by unfold sub12; decide +kernel
private theorem t_351872 : sub12 351872 := by unfold sub12; decide +kernel
private def R_8 : List ℕ := [8, 118106, 39374, 157472, 131228, 249326, 170594, 288692, 161846, 279944, 201212, 319310, 56870, 293066, 96236, 332432, 53954, 290150, 93320, 329516, 67076, 185174, 106442, 224540, 137060, 255158, 97694, 215792, 32084, 268280, 228914, 347012, 17990, 254186, 214820, 332918, 31112, 149210, 109844, 346040, 22364, 140462, 61730, 179828, 153584, 271682, 192950, 311048, 45692, 281888, 85058, 321254, 150668, 268766, 190034, 308132, 128798, 246896, 89432, 207530, 76310, 312506, 115676, 351872]
private theorem lift_8 : treeOk (fun r _ => decide (r ∈ R_8)) 6 729 486 s6 8 (powTwoMod M 9 8) = true := by unfold R_8; decide +kernel
private theorem all_8 : ∀ r ∈ R_8, sub12 r := (mem_cons_ok t_8 (mem_cons_ok t_118106 (mem_cons_ok t_39374 (mem_cons_ok t_157472 (mem_cons_ok t_131228 (mem_cons_ok t_249326 (mem_cons_ok t_170594 (mem_cons_ok t_288692 (mem_cons_ok t_161846 (mem_cons_ok t_279944 (mem_cons_ok t_201212 (mem_cons_ok t_319310 (mem_cons_ok t_56870 (mem_cons_ok t_293066 (mem_cons_ok t_96236 (mem_cons_ok t_332432 (mem_cons_ok t_53954 (mem_cons_ok t_290150 (mem_cons_ok t_93320 (mem_cons_ok t_329516 (mem_cons_ok t_67076 (mem_cons_ok t_185174 (mem_cons_ok t_106442 (mem_cons_ok t_224540 (mem_cons_ok t_137060 (mem_cons_ok t_255158 (mem_cons_ok t_97694 (mem_cons_ok t_215792 (mem_cons_ok t_32084 (mem_cons_ok t_268280 (mem_cons_ok t_228914 (mem_cons_ok t_347012 (mem_cons_ok t_17990 (mem_cons_ok t_254186 (mem_cons_ok t_214820 (mem_cons_ok t_332918 (mem_cons_ok t_31112 (mem_cons_ok t_149210 (mem_cons_ok t_109844 (mem_cons_ok t_346040 (mem_cons_ok t_22364 (mem_cons_ok t_140462 (mem_cons_ok t_61730 (mem_cons_ok t_179828 (mem_cons_ok t_153584 (mem_cons_ok t_271682 (mem_cons_ok t_192950 (mem_cons_ok t_311048 (mem_cons_ok t_45692 (mem_cons_ok t_281888 (mem_cons_ok t_85058 (mem_cons_ok t_321254 (mem_cons_ok t_150668 (mem_cons_ok t_268766 (mem_cons_ok t_190034 (mem_cons_ok t_308132 (mem_cons_ok t_128798 (mem_cons_ok t_246896 (mem_cons_ok t_89432 (mem_cons_ok t_207530 (mem_cons_ok t_76310 (mem_cons_ok t_312506 (mem_cons_ok t_115676 (mem_cons_ok t_351872 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_332 : sub12 332 := by unfold sub12; decide +kernel
private theorem t_118430 : sub12 118430 := by unfold sub12; decide +kernel
private theorem t_39698 : sub12 39698 := by unfold sub12; decide +kernel
private theorem t_157796 : sub12 157796 := by unfold sub12; decide +kernel
private theorem t_131552 : sub12 131552 := by unfold sub12; decide +kernel
private theorem t_249650 : sub12 249650 := by unfold sub12; decide +kernel
private theorem t_170918 : sub12 170918 := by unfold sub12; decide +kernel
private theorem t_289016 : sub12 289016 := by unfold sub12; decide +kernel
private theorem t_162170 : sub12 162170 := by unfold sub12; decide +kernel
private theorem t_280268 : sub12 280268 := by unfold sub12; decide +kernel
private theorem t_201536 : sub12 201536 := by unfold sub12; decide +kernel
private theorem t_319634 : sub12 319634 := by unfold sub12; decide +kernel
private theorem t_57194 : sub12 57194 := by unfold sub12; decide +kernel
private theorem t_293390 : sub12 293390 := by unfold sub12; decide +kernel
private theorem t_96560 : sub12 96560 := by unfold sub12; decide +kernel
private theorem t_332756 : sub12 332756 := by unfold sub12; decide +kernel
private theorem t_3248 : sub12 3248 := by unfold sub12; decide +kernel
private theorem t_121346 : sub12 121346 := by unfold sub12; decide +kernel
private theorem t_42614 : sub12 42614 := by unfold sub12; decide +kernel
private theorem t_160712 : sub12 160712 := by unfold sub12; decide +kernel
private theorem t_29492 : sub12 29492 := by unfold sub12; decide +kernel
private theorem t_265688 : sub12 265688 := by unfold sub12; decide +kernel
private theorem t_226322 : sub12 226322 := by unfold sub12; decide +kernel
private theorem t_344420 : sub12 344420 := by unfold sub12; decide +kernel
private theorem t_64484 : sub12 64484 := by unfold sub12; decide +kernel
private theorem t_182582 : sub12 182582 := by unfold sub12; decide +kernel
private theorem t_103850 : sub12 103850 := by unfold sub12; decide +kernel
private theorem t_221948 : sub12 221948 := by unfold sub12; decide +kernel
private theorem t_195704 : sub12 195704 := by unfold sub12; decide +kernel
private theorem t_313802 : sub12 313802 := by unfold sub12; decide +kernel
private theorem t_235070 : sub12 235070 := by unfold sub12; decide +kernel
private theorem t_353168 : sub12 353168 := by unfold sub12; decide +kernel
private theorem t_125234 : sub12 125234 := by unfold sub12; decide +kernel
private theorem t_243332 : sub12 243332 := by unfold sub12; decide +kernel
private theorem t_85868 : sub12 85868 := by unfold sub12; decide +kernel
private theorem t_203966 : sub12 203966 := by unfold sub12; decide +kernel
private theorem t_20258 : sub12 20258 := by unfold sub12; decide +kernel
private theorem t_256454 : sub12 256454 := by unfold sub12; decide +kernel
private theorem t_217088 : sub12 217088 := by unfold sub12; decide +kernel
private theorem t_335186 : sub12 335186 := by unfold sub12; decide +kernel
private theorem t_11510 : sub12 11510 := by unfold sub12; decide +kernel
private theorem t_247706 : sub12 247706 := by unfold sub12; decide +kernel
private theorem t_50876 : sub12 50876 := by unfold sub12; decide +kernel
private theorem t_287072 : sub12 287072 := by unfold sub12; decide +kernel
private theorem t_24632 : sub12 24632 := by unfold sub12; decide +kernel
private theorem t_142730 : sub12 142730 := by unfold sub12; decide +kernel
private theorem t_63998 : sub12 63998 := by unfold sub12; decide +kernel
private theorem t_182096 : sub12 182096 := by unfold sub12; decide +kernel
private theorem t_21716 : sub12 21716 := by unfold sub12; decide +kernel
private theorem t_139814 : sub12 139814 := by unfold sub12; decide +kernel
private theorem t_61082 : sub12 61082 := by unfold sub12; decide +kernel
private theorem t_179180 : sub12 179180 := by unfold sub12; decide +kernel
private theorem t_152936 : sub12 152936 := by unfold sub12; decide +kernel
private theorem t_271034 : sub12 271034 := by unfold sub12; decide +kernel
private theorem t_192302 : sub12 192302 := by unfold sub12; decide +kernel
private theorem t_310400 : sub12 310400 := by unfold sub12; decide +kernel
private theorem t_183554 : sub12 183554 := by unfold sub12; decide +kernel
private theorem t_301652 : sub12 301652 := by unfold sub12; decide +kernel
private theorem t_222920 : sub12 222920 := by unfold sub12; decide +kernel
private theorem t_341018 : sub12 341018 := by unfold sub12; decide +kernel
private theorem t_78578 : sub12 78578 := by unfold sub12; decide +kernel
private theorem t_314774 : sub12 314774 := by unfold sub12; decide +kernel
private theorem t_117944 : sub12 117944 := by unfold sub12; decide +kernel
private theorem t_354140 : sub12 354140 := by unfold sub12; decide +kernel
private def R_332 : List ℕ := [332, 118430, 39698, 157796, 131552, 249650, 170918, 289016, 162170, 280268, 201536, 319634, 57194, 293390, 96560, 332756, 3248, 121346, 42614, 160712, 29492, 265688, 226322, 344420, 64484, 182582, 103850, 221948, 195704, 313802, 235070, 353168, 125234, 243332, 85868, 203966, 20258, 256454, 217088, 335186, 11510, 247706, 50876, 287072, 24632, 142730, 63998, 182096, 21716, 139814, 61082, 179180, 152936, 271034, 192302, 310400, 183554, 301652, 222920, 341018, 78578, 314774, 117944, 354140]
private theorem lift_332 : treeOk (fun r _ => decide (r ∈ R_332)) 6 729 486 s6 332 (powTwoMod M 9 332) = true := by unfold R_332; decide +kernel
private theorem all_332 : ∀ r ∈ R_332, sub12 r := (mem_cons_ok t_332 (mem_cons_ok t_118430 (mem_cons_ok t_39698 (mem_cons_ok t_157796 (mem_cons_ok t_131552 (mem_cons_ok t_249650 (mem_cons_ok t_170918 (mem_cons_ok t_289016 (mem_cons_ok t_162170 (mem_cons_ok t_280268 (mem_cons_ok t_201536 (mem_cons_ok t_319634 (mem_cons_ok t_57194 (mem_cons_ok t_293390 (mem_cons_ok t_96560 (mem_cons_ok t_332756 (mem_cons_ok t_3248 (mem_cons_ok t_121346 (mem_cons_ok t_42614 (mem_cons_ok t_160712 (mem_cons_ok t_29492 (mem_cons_ok t_265688 (mem_cons_ok t_226322 (mem_cons_ok t_344420 (mem_cons_ok t_64484 (mem_cons_ok t_182582 (mem_cons_ok t_103850 (mem_cons_ok t_221948 (mem_cons_ok t_195704 (mem_cons_ok t_313802 (mem_cons_ok t_235070 (mem_cons_ok t_353168 (mem_cons_ok t_125234 (mem_cons_ok t_243332 (mem_cons_ok t_85868 (mem_cons_ok t_203966 (mem_cons_ok t_20258 (mem_cons_ok t_256454 (mem_cons_ok t_217088 (mem_cons_ok t_335186 (mem_cons_ok t_11510 (mem_cons_ok t_247706 (mem_cons_ok t_50876 (mem_cons_ok t_287072 (mem_cons_ok t_24632 (mem_cons_ok t_142730 (mem_cons_ok t_63998 (mem_cons_ok t_182096 (mem_cons_ok t_21716 (mem_cons_ok t_139814 (mem_cons_ok t_61082 (mem_cons_ok t_179180 (mem_cons_ok t_152936 (mem_cons_ok t_271034 (mem_cons_ok t_192302 (mem_cons_ok t_310400 (mem_cons_ok t_183554 (mem_cons_ok t_301652 (mem_cons_ok t_222920 (mem_cons_ok t_341018 (mem_cons_ok t_78578 (mem_cons_ok t_314774 (mem_cons_ok t_117944 (mem_cons_ok t_354140 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_119576 : sub12 119576 := by unfold sub12; decide +kernel
private theorem t_237674 : sub12 237674 := by unfold sub12; decide +kernel
private theorem t_158942 : sub12 158942 := by unfold sub12; decide +kernel
private theorem t_277040 : sub12 277040 := by unfold sub12; decide +kernel
private theorem t_14600 : sub12 14600 := by unfold sub12; decide +kernel
private theorem t_132698 : sub12 132698 := by unfold sub12; decide +kernel
private theorem t_53966 : sub12 53966 := by unfold sub12; decide +kernel
private theorem t_172064 : sub12 172064 := by unfold sub12; decide +kernel
private theorem t_49592 : sub12 49592 := by unfold sub12; decide +kernel
private theorem t_167690 : sub12 167690 := by unfold sub12; decide +kernel
private theorem t_88958 : sub12 88958 := by unfold sub12; decide +kernel
private theorem t_207056 : sub12 207056 := by unfold sub12; decide +kernel
private theorem t_154568 : sub12 154568 := by unfold sub12; decide +kernel
private theorem t_272666 : sub12 272666 := by unfold sub12; decide +kernel
private theorem t_193934 : sub12 193934 := by unfold sub12; decide +kernel
private theorem t_312032 : sub12 312032 := by unfold sub12; decide +kernel
private theorem t_2936 : sub12 2936 := by unfold sub12; decide +kernel
private theorem t_239132 : sub12 239132 := by unfold sub12; decide +kernel
private theorem t_42302 : sub12 42302 := by unfold sub12; decide +kernel
private theorem t_278498 : sub12 278498 := by unfold sub12; decide +kernel
private theorem t_29180 : sub12 29180 := by unfold sub12; decide +kernel
private theorem t_147278 : sub12 147278 := by unfold sub12; decide +kernel
private theorem t_107912 : sub12 107912 := by unfold sub12; decide +kernel
private theorem t_344108 : sub12 344108 := by unfold sub12; decide +kernel
private theorem t_24806 : sub12 24806 := by unfold sub12; decide +kernel
private theorem t_142904 : sub12 142904 := by unfold sub12; decide +kernel
private theorem t_64172 : sub12 64172 := by unfold sub12; decide +kernel
private theorem t_182270 : sub12 182270 := by unfold sub12; decide +kernel
private theorem t_37928 : sub12 37928 := by unfold sub12; decide +kernel
private theorem t_274124 : sub12 274124 := by unfold sub12; decide +kernel
private theorem t_77294 : sub12 77294 := by unfold sub12; decide +kernel
private theorem t_313490 : sub12 313490 := by unfold sub12; decide +kernel
private theorem t_992 : sub12 992 := by unfold sub12; decide +kernel
private theorem t_119090 : sub12 119090 := by unfold sub12; decide +kernel
private theorem t_79724 : sub12 79724 := by unfold sub12; decide +kernel
private theorem t_315920 : sub12 315920 := by unfold sub12; decide +kernel
private theorem t_14114 : sub12 14114 := by unfold sub12; decide +kernel
private theorem t_250310 : sub12 250310 := by unfold sub12; decide +kernel
private theorem t_210944 : sub12 210944 := by unfold sub12; decide +kernel
private theorem t_329042 : sub12 329042 := by unfold sub12; decide +kernel
private theorem t_44732 : sub12 44732 := by unfold sub12; decide +kernel
private theorem t_280928 : sub12 280928 := by unfold sub12; decide +kernel
private theorem t_84098 : sub12 84098 := by unfold sub12; decide +kernel
private theorem t_320294 : sub12 320294 := by unfold sub12; decide +kernel
private theorem t_175952 : sub12 175952 := by unfold sub12; decide +kernel
private theorem t_294050 : sub12 294050 := by unfold sub12; decide +kernel
private theorem t_215318 : sub12 215318 := by unfold sub12; decide +kernel
private theorem t_333416 : sub12 333416 := by unfold sub12; decide +kernel
private theorem t_120548 : sub12 120548 := by unfold sub12; decide +kernel
private theorem t_238646 : sub12 238646 := by unfold sub12; decide +kernel
private theorem t_81182 : sub12 81182 := by unfold sub12; decide +kernel
private theorem t_199280 : sub12 199280 := by unfold sub12; decide +kernel
private theorem t_186158 : sub12 186158 := by unfold sub12; decide +kernel
private theorem t_304256 : sub12 304256 := by unfold sub12; decide +kernel
private theorem t_225524 : sub12 225524 := by unfold sub12; decide +kernel
private theorem t_343622 : sub12 343622 := by unfold sub12; decide +kernel
private theorem t_46190 : sub12 46190 := by unfold sub12; decide +kernel
private theorem t_164288 : sub12 164288 := by unfold sub12; decide +kernel
private theorem t_85556 : sub12 85556 := by unfold sub12; decide +kernel
private theorem t_203654 : sub12 203654 := by unfold sub12; decide +kernel
private theorem t_151166 : sub12 151166 := by unfold sub12; decide +kernel
private theorem t_269264 : sub12 269264 := by unfold sub12; decide +kernel
private theorem t_190532 : sub12 190532 := by unfold sub12; decide +kernel
private theorem t_308630 : sub12 308630 := by unfold sub12; decide +kernel
private def R_20 : List ℕ := [119576, 237674, 158942, 277040, 14600, 132698, 53966, 172064, 49592, 167690, 88958, 207056, 154568, 272666, 193934, 312032, 2936, 239132, 42302, 278498, 29180, 147278, 107912, 344108, 24806, 142904, 64172, 182270, 37928, 274124, 77294, 313490, 992, 119090, 79724, 315920, 14114, 250310, 210944, 329042, 44732, 280928, 84098, 320294, 175952, 294050, 215318, 333416, 120548, 238646, 81182, 199280, 186158, 304256, 225524, 343622, 46190, 164288, 85556, 203654, 151166, 269264, 190532, 308630]
private theorem lift_20 : treeOk (fun r _ => decide (r ∈ R_20)) 6 729 486 s6 20 (powTwoMod M 9 20) = true := by unfold R_20; decide +kernel
private theorem all_20 : ∀ r ∈ R_20, sub12 r := (mem_cons_ok t_119576 (mem_cons_ok t_237674 (mem_cons_ok t_158942 (mem_cons_ok t_277040 (mem_cons_ok t_14600 (mem_cons_ok t_132698 (mem_cons_ok t_53966 (mem_cons_ok t_172064 (mem_cons_ok t_49592 (mem_cons_ok t_167690 (mem_cons_ok t_88958 (mem_cons_ok t_207056 (mem_cons_ok t_154568 (mem_cons_ok t_272666 (mem_cons_ok t_193934 (mem_cons_ok t_312032 (mem_cons_ok t_2936 (mem_cons_ok t_239132 (mem_cons_ok t_42302 (mem_cons_ok t_278498 (mem_cons_ok t_29180 (mem_cons_ok t_147278 (mem_cons_ok t_107912 (mem_cons_ok t_344108 (mem_cons_ok t_24806 (mem_cons_ok t_142904 (mem_cons_ok t_64172 (mem_cons_ok t_182270 (mem_cons_ok t_37928 (mem_cons_ok t_274124 (mem_cons_ok t_77294 (mem_cons_ok t_313490 (mem_cons_ok t_992 (mem_cons_ok t_119090 (mem_cons_ok t_79724 (mem_cons_ok t_315920 (mem_cons_ok t_14114 (mem_cons_ok t_250310 (mem_cons_ok t_210944 (mem_cons_ok t_329042 (mem_cons_ok t_44732 (mem_cons_ok t_280928 (mem_cons_ok t_84098 (mem_cons_ok t_320294 (mem_cons_ok t_175952 (mem_cons_ok t_294050 (mem_cons_ok t_215318 (mem_cons_ok t_333416 (mem_cons_ok t_120548 (mem_cons_ok t_238646 (mem_cons_ok t_81182 (mem_cons_ok t_199280 (mem_cons_ok t_186158 (mem_cons_ok t_304256 (mem_cons_ok t_225524 (mem_cons_ok t_343622 (mem_cons_ok t_46190 (mem_cons_ok t_164288 (mem_cons_ok t_85556 (mem_cons_ok t_203654 (mem_cons_ok t_151166 (mem_cons_ok t_269264 (mem_cons_ok t_190532 (mem_cons_ok t_308630 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_54776 : sub12 54776 := by unfold sub12; decide +kernel
private theorem t_172874 : sub12 172874 := by unfold sub12; decide +kernel
private theorem t_94142 : sub12 94142 := by unfold sub12; decide +kernel
private theorem t_212240 : sub12 212240 := by unfold sub12; decide +kernel
private theorem t_67898 : sub12 67898 := by unfold sub12; decide +kernel
private theorem t_304094 : sub12 304094 := by unfold sub12; decide +kernel
private theorem t_107264 : sub12 107264 := by unfold sub12; decide +kernel
private theorem t_343460 : sub12 343460 := by unfold sub12; decide +kernel
private theorem t_19784 : sub12 19784 := by unfold sub12; decide +kernel
private theorem t_137882 : sub12 137882 := by unfold sub12; decide +kernel
private theorem t_59150 : sub12 59150 := by unfold sub12; decide +kernel
private theorem t_177248 : sub12 177248 := by unfold sub12; decide +kernel
private theorem t_32906 : sub12 32906 := by unfold sub12; decide +kernel
private theorem t_269102 : sub12 269102 := by unfold sub12; decide +kernel
private theorem t_72272 : sub12 72272 := by unfold sub12; decide +kernel
private theorem t_308468 : sub12 308468 := by unfold sub12; decide +kernel
private theorem t_43112 : sub12 43112 := by unfold sub12; decide +kernel
private theorem t_279308 : sub12 279308 := by unfold sub12; decide +kernel
private theorem t_82478 : sub12 82478 := by unfold sub12; decide +kernel
private theorem t_318674 : sub12 318674 := by unfold sub12; decide +kernel
private theorem t_174332 : sub12 174332 := by unfold sub12; decide +kernel
private theorem t_292430 : sub12 292430 := by unfold sub12; decide +kernel
private theorem t_213698 : sub12 213698 := by unfold sub12; decide +kernel
private theorem t_331796 : sub12 331796 := by unfold sub12; decide +kernel
private theorem t_8120 : sub12 8120 := by unfold sub12; decide +kernel
private theorem t_244316 : sub12 244316 := by unfold sub12; decide +kernel
private theorem t_47486 : sub12 47486 := by unfold sub12; decide +kernel
private theorem t_283682 : sub12 283682 := by unfold sub12; decide +kernel
private theorem t_139340 : sub12 139340 := by unfold sub12; decide +kernel
private theorem t_257438 : sub12 257438 := by unfold sub12; decide +kernel
private theorem t_178706 : sub12 178706 := by unfold sub12; decide +kernel
private theorem t_296804 : sub12 296804 := by unfold sub12; decide +kernel
private theorem t_15896 : sub12 15896 := by unfold sub12; decide +kernel
private theorem t_133994 : sub12 133994 := by unfold sub12; decide +kernel
private theorem t_94628 : sub12 94628 := by unfold sub12; decide +kernel
private theorem t_330824 : sub12 330824 := by unfold sub12; decide +kernel
private theorem t_29018 : sub12 29018 := by unfold sub12; decide +kernel
private theorem t_265214 : sub12 265214 := by unfold sub12; decide +kernel
private theorem t_225848 : sub12 225848 := by unfold sub12; decide +kernel
private theorem t_343946 : sub12 343946 := by unfold sub12; decide +kernel
private theorem t_11522 : sub12 11522 := by unfold sub12; decide +kernel
private theorem t_129620 : sub12 129620 := by unfold sub12; decide +kernel
private theorem t_50888 : sub12 50888 := by unfold sub12; decide +kernel
private theorem t_168986 : sub12 168986 := by unfold sub12; decide +kernel
private theorem t_24644 : sub12 24644 := by unfold sub12; decide +kernel
private theorem t_260840 : sub12 260840 := by unfold sub12; decide +kernel
private theorem t_64010 : sub12 64010 := by unfold sub12; decide +kernel
private theorem t_300206 : sub12 300206 := by unfold sub12; decide +kernel
private theorem t_4232 : sub12 4232 := by unfold sub12; decide +kernel
private theorem t_240428 : sub12 240428 := by unfold sub12; decide +kernel
private theorem t_201062 : sub12 201062 := by unfold sub12; decide +kernel
private theorem t_319160 : sub12 319160 := by unfold sub12; decide +kernel
private theorem t_135452 : sub12 135452 := by unfold sub12; decide +kernel
private theorem t_253550 : sub12 253550 := by unfold sub12; decide +kernel
private theorem t_96086 : sub12 96086 := by unfold sub12; decide +kernel
private theorem t_214184 : sub12 214184 := by unfold sub12; decide +kernel
private theorem t_131078 : sub12 131078 := by unfold sub12; decide +kernel
private theorem t_249176 : sub12 249176 := by unfold sub12; decide +kernel
private theorem t_170444 : sub12 170444 := by unfold sub12; decide +kernel
private theorem t_288542 : sub12 288542 := by unfold sub12; decide +kernel
private theorem t_39224 : sub12 39224 := by unfold sub12; decide +kernel
private theorem t_275420 : sub12 275420 := by unfold sub12; decide +kernel
private theorem t_236054 : sub12 236054 := by unfold sub12; decide +kernel
private theorem t_354152 : sub12 354152 := by unfold sub12; decide +kernel
private def R_344 : List ℕ := [54776, 172874, 94142, 212240, 67898, 304094, 107264, 343460, 19784, 137882, 59150, 177248, 32906, 269102, 72272, 308468, 43112, 279308, 82478, 318674, 174332, 292430, 213698, 331796, 8120, 244316, 47486, 283682, 139340, 257438, 178706, 296804, 15896, 133994, 94628, 330824, 29018, 265214, 225848, 343946, 11522, 129620, 50888, 168986, 24644, 260840, 64010, 300206, 4232, 240428, 201062, 319160, 135452, 253550, 96086, 214184, 131078, 249176, 170444, 288542, 39224, 275420, 236054, 354152]
private theorem lift_344 : treeOk (fun r _ => decide (r ∈ R_344)) 6 729 486 s6 344 (powTwoMod M 9 344) = true := by unfold R_344; decide +kernel
private theorem all_344 : ∀ r ∈ R_344, sub12 r := (mem_cons_ok t_54776 (mem_cons_ok t_172874 (mem_cons_ok t_94142 (mem_cons_ok t_212240 (mem_cons_ok t_67898 (mem_cons_ok t_304094 (mem_cons_ok t_107264 (mem_cons_ok t_343460 (mem_cons_ok t_19784 (mem_cons_ok t_137882 (mem_cons_ok t_59150 (mem_cons_ok t_177248 (mem_cons_ok t_32906 (mem_cons_ok t_269102 (mem_cons_ok t_72272 (mem_cons_ok t_308468 (mem_cons_ok t_43112 (mem_cons_ok t_279308 (mem_cons_ok t_82478 (mem_cons_ok t_318674 (mem_cons_ok t_174332 (mem_cons_ok t_292430 (mem_cons_ok t_213698 (mem_cons_ok t_331796 (mem_cons_ok t_8120 (mem_cons_ok t_244316 (mem_cons_ok t_47486 (mem_cons_ok t_283682 (mem_cons_ok t_139340 (mem_cons_ok t_257438 (mem_cons_ok t_178706 (mem_cons_ok t_296804 (mem_cons_ok t_15896 (mem_cons_ok t_133994 (mem_cons_ok t_94628 (mem_cons_ok t_330824 (mem_cons_ok t_29018 (mem_cons_ok t_265214 (mem_cons_ok t_225848 (mem_cons_ok t_343946 (mem_cons_ok t_11522 (mem_cons_ok t_129620 (mem_cons_ok t_50888 (mem_cons_ok t_168986 (mem_cons_ok t_24644 (mem_cons_ok t_260840 (mem_cons_ok t_64010 (mem_cons_ok t_300206 (mem_cons_ok t_4232 (mem_cons_ok t_240428 (mem_cons_ok t_201062 (mem_cons_ok t_319160 (mem_cons_ok t_135452 (mem_cons_ok t_253550 (mem_cons_ok t_96086 (mem_cons_ok t_214184 (mem_cons_ok t_131078 (mem_cons_ok t_249176 (mem_cons_ok t_170444 (mem_cons_ok t_288542 (mem_cons_ok t_39224 (mem_cons_ok t_275420 (mem_cons_ok t_236054 (mem_cons_ok t_354152 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39390 : sub12 39390 := by unfold sub12; decide +kernel
private theorem t_275586 : sub12 275586 := by unfold sub12; decide +kernel
private theorem t_78756 : sub12 78756 := by unfold sub12; decide +kernel
private theorem t_196854 : sub12 196854 := by unfold sub12; decide +kernel
private theorem t_13146 : sub12 13146 := by unfold sub12; decide +kernel
private theorem t_249342 : sub12 249342 := by unfold sub12; decide +kernel
private theorem t_91878 : sub12 91878 := by unfold sub12; decide +kernel
private theorem t_209976 : sub12 209976 := by unfold sub12; decide +kernel
private theorem t_21894 : sub12 21894 := by unfold sub12; decide +kernel
private theorem t_258090 : sub12 258090 := by unfold sub12; decide +kernel
private theorem t_100626 : sub12 100626 := by unfold sub12; decide +kernel
private theorem t_218724 : sub12 218724 := by unfold sub12; decide +kernel
private theorem t_35016 : sub12 35016 := by unfold sub12; decide +kernel
private theorem t_271212 : sub12 271212 := by unfold sub12; decide +kernel
private theorem t_74382 : sub12 74382 := by unfold sub12; decide +kernel
private theorem t_192480 : sub12 192480 := by unfold sub12; decide +kernel
private theorem t_158946 : sub12 158946 := by unfold sub12; decide +kernel
private theorem t_277044 : sub12 277044 := by unfold sub12; decide +kernel
private theorem t_80214 : sub12 80214 := by unfold sub12; decide +kernel
private theorem t_316410 : sub12 316410 := by unfold sub12; decide +kernel
private theorem t_132702 : sub12 132702 := by unfold sub12; decide +kernel
private theorem t_250800 : sub12 250800 := by unfold sub12; decide +kernel
private theorem t_93336 : sub12 93336 := by unfold sub12; decide +kernel
private theorem t_329532 : sub12 329532 := by unfold sub12; decide +kernel
private theorem t_137076 : sub12 137076 := by unfold sub12; decide +kernel
private theorem t_255174 : sub12 255174 := by unfold sub12; decide +kernel
private theorem t_97710 : sub12 97710 := by unfold sub12; decide +kernel
private theorem t_333906 : sub12 333906 := by unfold sub12; decide +kernel
private theorem t_150198 : sub12 150198 := by unfold sub12; decide +kernel
private theorem t_268296 : sub12 268296 := by unfold sub12; decide +kernel
private theorem t_71466 : sub12 71466 := by unfold sub12; decide +kernel
private theorem t_307662 : sub12 307662 := by unfold sub12; decide +kernel
private theorem t_2454 : sub12 2454 := by unfold sub12; decide +kernel
private theorem t_120552 : sub12 120552 := by unfold sub12; decide +kernel
private theorem t_199284 : sub12 199284 := by unfold sub12; decide +kernel
private theorem t_317382 : sub12 317382 := by unfold sub12; decide +kernel
private theorem t_15576 : sub12 15576 := by unfold sub12; decide +kernel
private theorem t_133674 : sub12 133674 := by unfold sub12; decide +kernel
private theorem t_173040 : sub12 173040 := by unfold sub12; decide +kernel
private theorem t_291138 : sub12 291138 := by unfold sub12; decide +kernel
private theorem t_19950 : sub12 19950 := by unfold sub12; decide +kernel
private theorem t_138048 : sub12 138048 := by unfold sub12; decide +kernel
private theorem t_177414 : sub12 177414 := by unfold sub12; decide +kernel
private theorem t_295512 : sub12 295512 := by unfold sub12; decide +kernel
private theorem t_190536 : sub12 190536 := by unfold sub12; decide +kernel
private theorem t_308634 : sub12 308634 := by unfold sub12; decide +kernel
private theorem t_111804 : sub12 111804 := by unfold sub12; decide +kernel
private theorem t_348000 : sub12 348000 := by unfold sub12; decide +kernel
private theorem t_21408 : sub12 21408 := by unfold sub12; decide +kernel
private theorem t_257604 : sub12 257604 := by unfold sub12; decide +kernel
private theorem t_60774 : sub12 60774 := by unfold sub12; decide +kernel
private theorem t_178872 : sub12 178872 := by unfold sub12; decide +kernel
private theorem t_73896 : sub12 73896 := by unfold sub12; decide +kernel
private theorem t_191994 : sub12 191994 := by unfold sub12; decide +kernel
private theorem t_231360 : sub12 231360 := by unfold sub12; decide +kernel
private theorem t_349458 : sub12 349458 := by unfold sub12; decide +kernel
private theorem t_12660 : sub12 12660 := by unfold sub12; decide +kernel
private theorem t_248856 : sub12 248856 := by unfold sub12; decide +kernel
private theorem t_52026 : sub12 52026 := by unfold sub12; decide +kernel
private theorem t_170124 : sub12 170124 := by unfold sub12; decide +kernel
private theorem t_78270 : sub12 78270 := by unfold sub12; decide +kernel
private theorem t_196368 : sub12 196368 := by unfold sub12; decide +kernel
private theorem t_235734 : sub12 235734 := by unfold sub12; decide +kernel
private theorem t_353832 : sub12 353832 := by unfold sub12; decide +kernel
private def R_24 : List ℕ := [39390, 275586, 78756, 196854, 13146, 249342, 91878, 209976, 21894, 258090, 100626, 218724, 35016, 271212, 74382, 192480, 158946, 277044, 80214, 316410, 132702, 250800, 93336, 329532, 137076, 255174, 97710, 333906, 150198, 268296, 71466, 307662, 2454, 120552, 199284, 317382, 15576, 133674, 173040, 291138, 19950, 138048, 177414, 295512, 190536, 308634, 111804, 348000, 21408, 257604, 60774, 178872, 73896, 191994, 231360, 349458, 12660, 248856, 52026, 170124, 78270, 196368, 235734, 353832]
private theorem lift_24 : treeOk (fun r _ => decide (r ∈ R_24)) 6 729 486 s6 24 (powTwoMod M 9 24) = true := by unfold R_24; decide +kernel
private theorem all_24 : ∀ r ∈ R_24, sub12 r := (mem_cons_ok t_39390 (mem_cons_ok t_275586 (mem_cons_ok t_78756 (mem_cons_ok t_196854 (mem_cons_ok t_13146 (mem_cons_ok t_249342 (mem_cons_ok t_91878 (mem_cons_ok t_209976 (mem_cons_ok t_21894 (mem_cons_ok t_258090 (mem_cons_ok t_100626 (mem_cons_ok t_218724 (mem_cons_ok t_35016 (mem_cons_ok t_271212 (mem_cons_ok t_74382 (mem_cons_ok t_192480 (mem_cons_ok t_158946 (mem_cons_ok t_277044 (mem_cons_ok t_80214 (mem_cons_ok t_316410 (mem_cons_ok t_132702 (mem_cons_ok t_250800 (mem_cons_ok t_93336 (mem_cons_ok t_329532 (mem_cons_ok t_137076 (mem_cons_ok t_255174 (mem_cons_ok t_97710 (mem_cons_ok t_333906 (mem_cons_ok t_150198 (mem_cons_ok t_268296 (mem_cons_ok t_71466 (mem_cons_ok t_307662 (mem_cons_ok t_2454 (mem_cons_ok t_120552 (mem_cons_ok t_199284 (mem_cons_ok t_317382 (mem_cons_ok t_15576 (mem_cons_ok t_133674 (mem_cons_ok t_173040 (mem_cons_ok t_291138 (mem_cons_ok t_19950 (mem_cons_ok t_138048 (mem_cons_ok t_177414 (mem_cons_ok t_295512 (mem_cons_ok t_190536 (mem_cons_ok t_308634 (mem_cons_ok t_111804 (mem_cons_ok t_348000 (mem_cons_ok t_21408 (mem_cons_ok t_257604 (mem_cons_ok t_60774 (mem_cons_ok t_178872 (mem_cons_ok t_73896 (mem_cons_ok t_191994 (mem_cons_ok t_231360 (mem_cons_ok t_349458 (mem_cons_ok t_12660 (mem_cons_ok t_248856 (mem_cons_ok t_52026 (mem_cons_ok t_170124 (mem_cons_ok t_78270 (mem_cons_ok t_196368 (mem_cons_ok t_235734 (mem_cons_ok t_353832 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_186 : sub12 186 := by unfold sub12; decide +kernel
private theorem t_118284 : sub12 118284 := by unfold sub12; decide +kernel
private theorem t_197016 : sub12 197016 := by unfold sub12; decide +kernel
private theorem t_315114 : sub12 315114 := by unfold sub12; decide +kernel
private theorem t_26430 : sub12 26430 := by unfold sub12; decide +kernel
private theorem t_144528 : sub12 144528 := by unfold sub12; decide +kernel
private theorem t_183894 : sub12 183894 := by unfold sub12; decide +kernel
private theorem t_301992 : sub12 301992 := by unfold sub12; decide +kernel
private theorem t_8934 : sub12 8934 := by unfold sub12; decide +kernel
private theorem t_127032 : sub12 127032 := by unfold sub12; decide +kernel
private theorem t_205764 : sub12 205764 := by unfold sub12; decide +kernel
private theorem t_323862 : sub12 323862 := by unfold sub12; decide +kernel
private theorem t_22056 : sub12 22056 := by unfold sub12; decide +kernel
private theorem t_140154 : sub12 140154 := by unfold sub12; decide +kernel
private theorem t_179520 : sub12 179520 := by unfold sub12; decide +kernel
private theorem t_297618 : sub12 297618 := by unfold sub12; decide +kernel
private theorem t_1644 : sub12 1644 := by unfold sub12; decide +kernel
private theorem t_237840 : sub12 237840 := by unfold sub12; decide +kernel
private theorem t_80376 : sub12 80376 := by unfold sub12; decide +kernel
private theorem t_198474 : sub12 198474 := by unfold sub12; decide +kernel
private theorem t_27888 : sub12 27888 := by unfold sub12; decide +kernel
private theorem t_264084 : sub12 264084 := by unfold sub12; decide +kernel
private theorem t_67254 : sub12 67254 := by unfold sub12; decide +kernel
private theorem t_185352 : sub12 185352 := by unfold sub12; decide +kernel
private theorem t_6018 : sub12 6018 := by unfold sub12; decide +kernel
private theorem t_242214 : sub12 242214 := by unfold sub12; decide +kernel
private theorem t_84750 : sub12 84750 := by unfold sub12; decide +kernel
private theorem t_202848 : sub12 202848 := by unfold sub12; decide +kernel
private theorem t_19140 : sub12 19140 := by unfold sub12; decide +kernel
private theorem t_255336 : sub12 255336 := by unfold sub12; decide +kernel
private theorem t_58506 : sub12 58506 := by unfold sub12; decide +kernel
private theorem t_176604 : sub12 176604 := by unfold sub12; decide +kernel
private theorem t_159594 : sub12 159594 := by unfold sub12; decide +kernel
private theorem t_277692 : sub12 277692 := by unfold sub12; decide +kernel
private theorem t_80862 : sub12 80862 := by unfold sub12; decide +kernel
private theorem t_317058 : sub12 317058 := by unfold sub12; decide +kernel
private theorem t_146472 : sub12 146472 := by unfold sub12; decide +kernel
private theorem t_264570 : sub12 264570 := by unfold sub12; decide +kernel
private theorem t_107106 : sub12 107106 := by unfold sub12; decide +kernel
private theorem t_343302 : sub12 343302 := by unfold sub12; decide +kernel
private theorem t_163968 : sub12 163968 := by unfold sub12; decide +kernel
private theorem t_282066 : sub12 282066 := by unfold sub12; decide +kernel
private theorem t_85236 : sub12 85236 := by unfold sub12; decide +kernel
private theorem t_321432 : sub12 321432 := by unfold sub12; decide +kernel
private theorem t_137724 : sub12 137724 := by unfold sub12; decide +kernel
private theorem t_255822 : sub12 255822 := by unfold sub12; decide +kernel
private theorem t_98358 : sub12 98358 := by unfold sub12; decide +kernel
private theorem t_334554 : sub12 334554 := by unfold sub12; decide +kernel
private theorem t_47328 : sub12 47328 := by unfold sub12; decide +kernel
private theorem t_165426 : sub12 165426 := by unfold sub12; decide +kernel
private theorem t_204792 : sub12 204792 := by unfold sub12; decide +kernel
private theorem t_322890 : sub12 322890 := by unfold sub12; decide +kernel
private theorem t_21084 : sub12 21084 := by unfold sub12; decide +kernel
private theorem t_139182 : sub12 139182 := by unfold sub12; decide +kernel
private theorem t_217914 : sub12 217914 := by unfold sub12; decide +kernel
private theorem t_336012 : sub12 336012 := by unfold sub12; decide +kernel
private theorem t_25458 : sub12 25458 := by unfold sub12; decide +kernel
private theorem t_143556 : sub12 143556 := by unfold sub12; decide +kernel
private theorem t_222288 : sub12 222288 := by unfold sub12; decide +kernel
private theorem t_340386 : sub12 340386 := by unfold sub12; decide +kernel
private theorem t_38580 : sub12 38580 := by unfold sub12; decide +kernel
private theorem t_156678 : sub12 156678 := by unfold sub12; decide +kernel
private theorem t_196044 : sub12 196044 := by unfold sub12; decide +kernel
private theorem t_314142 : sub12 314142 := by unfold sub12; decide +kernel
private def R_186 : List ℕ := [186, 118284, 197016, 315114, 26430, 144528, 183894, 301992, 8934, 127032, 205764, 323862, 22056, 140154, 179520, 297618, 1644, 237840, 80376, 198474, 27888, 264084, 67254, 185352, 6018, 242214, 84750, 202848, 19140, 255336, 58506, 176604, 159594, 277692, 80862, 317058, 146472, 264570, 107106, 343302, 163968, 282066, 85236, 321432, 137724, 255822, 98358, 334554, 47328, 165426, 204792, 322890, 21084, 139182, 217914, 336012, 25458, 143556, 222288, 340386, 38580, 156678, 196044, 314142]
private theorem lift_186 : treeOk (fun r _ => decide (r ∈ R_186)) 6 729 486 s6 186 (powTwoMod M 9 186) = true := by unfold R_186; decide +kernel
private theorem all_186 : ∀ r ∈ R_186, sub12 r := (mem_cons_ok t_186 (mem_cons_ok t_118284 (mem_cons_ok t_197016 (mem_cons_ok t_315114 (mem_cons_ok t_26430 (mem_cons_ok t_144528 (mem_cons_ok t_183894 (mem_cons_ok t_301992 (mem_cons_ok t_8934 (mem_cons_ok t_127032 (mem_cons_ok t_205764 (mem_cons_ok t_323862 (mem_cons_ok t_22056 (mem_cons_ok t_140154 (mem_cons_ok t_179520 (mem_cons_ok t_297618 (mem_cons_ok t_1644 (mem_cons_ok t_237840 (mem_cons_ok t_80376 (mem_cons_ok t_198474 (mem_cons_ok t_27888 (mem_cons_ok t_264084 (mem_cons_ok t_67254 (mem_cons_ok t_185352 (mem_cons_ok t_6018 (mem_cons_ok t_242214 (mem_cons_ok t_84750 (mem_cons_ok t_202848 (mem_cons_ok t_19140 (mem_cons_ok t_255336 (mem_cons_ok t_58506 (mem_cons_ok t_176604 (mem_cons_ok t_159594 (mem_cons_ok t_277692 (mem_cons_ok t_80862 (mem_cons_ok t_317058 (mem_cons_ok t_146472 (mem_cons_ok t_264570 (mem_cons_ok t_107106 (mem_cons_ok t_343302 (mem_cons_ok t_163968 (mem_cons_ok t_282066 (mem_cons_ok t_85236 (mem_cons_ok t_321432 (mem_cons_ok t_137724 (mem_cons_ok t_255822 (mem_cons_ok t_98358 (mem_cons_ok t_334554 (mem_cons_ok t_47328 (mem_cons_ok t_165426 (mem_cons_ok t_204792 (mem_cons_ok t_322890 (mem_cons_ok t_21084 (mem_cons_ok t_139182 (mem_cons_ok t_217914 (mem_cons_ok t_336012 (mem_cons_ok t_25458 (mem_cons_ok t_143556 (mem_cons_ok t_222288 (mem_cons_ok t_340386 (mem_cons_ok t_38580 (mem_cons_ok t_156678 (mem_cons_ok t_196044 (mem_cons_ok t_314142 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift1_2 : treeOk (fun r _ => decide (r = 2 ∨ r = 164)) 1 243 162 s5 2 (powTwoMod M 8 2) = true := by decide +kernel
private theorem lift1_8 : treeOk (fun r _ => decide (r = 8 ∨ r = 332)) 1 243 162 s5 8 (powTwoMod M 8 8) = true := by decide +kernel
private theorem lift1_20 : treeOk (fun r _ => decide (r = 20 ∨ r = 344)) 1 243 162 s5 20 (powTwoMod M 8 20) = true := by decide +kernel
private theorem lift1_24 : treeOk (fun r _ => decide (r = 24 ∨ r = 186)) 1 243 162 s5 24 (powTwoMod M 8 24) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi hr
  have hlt : n < 774840978 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h2 | h8 | h20 | h24
  · exact row162_sound 2 (by decide) 2 164 lift1_2 n h2
      (fun hm => row486_sound 2 (by decide) R_2 lift_2 all_2 n hm hlo hlt)
      (fun hm => row486_sound 164 (by decide) R_164 lift_164 all_164 n hm hlo hlt)
  · exact row162_sound 8 (by decide) 8 332 lift1_8 n h8
      (fun hm => row486_sound 8 (by decide) R_8 lift_8 all_8 n hm hlo hlt)
      (fun hm => row486_sound 332 (by decide) R_332 lift_332 all_332 n hm hlo hlt)
  · exact row162_sound 20 (by decide) 20 344 lift1_20 n h20
      (fun hm => row486_sound 20 (by decide) R_20 lift_20 all_20 n hm hlo hlt)
      (fun hm => row486_sound 344 (by decide) R_344 lift_344 all_344 n hm hlo hlt)
  · exact row162_sound 24 (by decide) 24 186 lift1_24 n h24
      (fun hm => row486_sound 24 (by decide) R_24 lift_24 all_24 n hm hlo hlt)
      (fun hm => row486_sound 186 (by decide) R_186 lift_186 all_186 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1.main
