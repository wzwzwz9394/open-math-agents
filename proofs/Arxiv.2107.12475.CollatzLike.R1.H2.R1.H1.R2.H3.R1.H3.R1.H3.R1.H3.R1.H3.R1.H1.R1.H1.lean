import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.
Verifies exponents in (774840978, 2324522934] for classes [2, 8, 20, 24] mod 162
via a Hensel lifting tree modulo 3 ^ 54.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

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

private theorem t_2 : sub13 2 := by unfold sub13; decide +kernel
private theorem t_354296 : sub13 354296 := by unfold sub13; decide +kernel
private theorem t_118100 : sub13 118100 := by unfold sub13; decide +kernel
private theorem t_472394 : sub13 472394 := by unfold sub13; decide +kernel
private theorem t_39368 : sub13 39368 := by unfold sub13; decide +kernel
private theorem t_747956 : sub13 747956 := by unfold sub13; decide +kernel
private theorem t_157466 : sub13 157466 := by unfold sub13; decide +kernel
private theorem t_866054 : sub13 866054 := by unfold sub13; decide +kernel
private theorem t_367418 : sub13 367418 := by unfold sub13; decide +kernel
private theorem t_721712 : sub13 721712 := by unfold sub13; decide +kernel
private theorem t_249320 : sub13 249320 := by unfold sub13; decide +kernel
private theorem t_603614 : sub13 603614 := by unfold sub13; decide +kernel
private theorem t_52490 : sub13 52490 := by unfold sub13; decide +kernel
private theorem t_406784 : sub13 406784 := by unfold sub13; decide +kernel
private theorem t_288686 : sub13 288686 := by unfold sub13; decide +kernel
private theorem t_997274 : sub13 997274 := by unfold sub13; decide +kernel
private theorem t_122474 : sub13 122474 := by unfold sub13; decide +kernel
private theorem t_476768 : sub13 476768 := by unfold sub13; decide +kernel
private theorem t_240572 : sub13 240572 := by unfold sub13; decide +kernel
private theorem t_594866 : sub13 594866 := by unfold sub13; decide +kernel
private theorem t_437402 : sub13 437402 := by unfold sub13; decide +kernel
private theorem t_791696 : sub13 791696 := by unfold sub13; decide +kernel
private theorem t_555500 : sub13 555500 := by unfold sub13; decide +kernel
private theorem t_909794 : sub13 909794 := by unfold sub13; decide +kernel
private theorem t_371792 : sub13 371792 := by unfold sub13; decide +kernel
private theorem t_726086 : sub13 726086 := by unfold sub13; decide +kernel
private theorem t_489890 : sub13 489890 := by unfold sub13; decide +kernel
private theorem t_844184 : sub13 844184 := by unfold sub13; decide +kernel
private theorem t_96230 : sub13 96230 := by unfold sub13; decide +kernel
private theorem t_804818 : sub13 804818 := by unfold sub13; decide +kernel
private theorem t_686720 : sub13 686720 := by unfold sub13; decide +kernel
private theorem t_1041014 : sub13 1041014 := by unfold sub13; decide +kernel
private theorem t_40826 : sub13 40826 := by unfold sub13; decide +kernel
private theorem t_395120 : sub13 395120 := by unfold sub13; decide +kernel
private theorem t_158924 : sub13 158924 := by unfold sub13; decide +kernel
private theorem t_513218 : sub13 513218 := by unfold sub13; decide +kernel
private theorem t_80192 : sub13 80192 := by unfold sub13; decide +kernel
private theorem t_788780 : sub13 788780 := by unfold sub13; decide +kernel
private theorem t_198290 : sub13 198290 := by unfold sub13; decide +kernel
private theorem t_906878 : sub13 906878 := by unfold sub13; decide +kernel
private theorem t_145802 : sub13 145802 := by unfold sub13; decide +kernel
private theorem t_854390 : sub13 854390 := by unfold sub13; decide +kernel
private theorem t_263900 : sub13 263900 := by unfold sub13; decide +kernel
private theorem t_972488 : sub13 972488 := by unfold sub13; decide +kernel
private theorem t_539462 : sub13 539462 := by unfold sub13; decide +kernel
private theorem t_893756 : sub13 893756 := by unfold sub13; decide +kernel
private theorem t_657560 : sub13 657560 := by unfold sub13; decide +kernel
private theorem t_1011854 : sub13 1011854 := by unfold sub13; decide +kernel
private theorem t_478226 : sub13 478226 := by unfold sub13; decide +kernel
private theorem t_832520 : sub13 832520 := by unfold sub13; decide +kernel
private theorem t_596324 : sub13 596324 := by unfold sub13; decide +kernel
private theorem t_950618 : sub13 950618 := by unfold sub13; decide +kernel
private theorem t_163298 : sub13 163298 := by unfold sub13; decide +kernel
private theorem t_517592 : sub13 517592 := by unfold sub13; decide +kernel
private theorem t_281396 : sub13 281396 := by unfold sub13; decide +kernel
private theorem t_635690 : sub13 635690 := by unfold sub13; decide +kernel
private theorem t_32078 : sub13 32078 := by unfold sub13; decide +kernel
private theorem t_386372 : sub13 386372 := by unfold sub13; decide +kernel
private theorem t_268274 : sub13 268274 := by unfold sub13; decide +kernel
private theorem t_976862 : sub13 976862 := by unfold sub13; decide +kernel
private theorem t_228908 : sub13 228908 := by unfold sub13; decide +kernel
private theorem t_583202 : sub13 583202 := by unfold sub13; decide +kernel
private theorem t_347006 : sub13 347006 := by unfold sub13; decide +kernel
private theorem t_701300 : sub13 701300 := by unfold sub13; decide +kernel
private def R_2 : List ℕ := [2, 354296, 118100, 472394, 39368, 747956, 157466, 866054, 367418, 721712, 249320, 603614, 52490, 406784, 288686, 997274, 122474, 476768, 240572, 594866, 437402, 791696, 555500, 909794, 371792, 726086, 489890, 844184, 96230, 804818, 686720, 1041014, 40826, 395120, 158924, 513218, 80192, 788780, 198290, 906878, 145802, 854390, 263900, 972488, 539462, 893756, 657560, 1011854, 478226, 832520, 596324, 950618, 163298, 517592, 281396, 635690, 32078, 386372, 268274, 976862, 228908, 583202, 347006, 701300]
private theorem lift_2 : treeOk (fun r _ => decide (r ∈ R_2)) 6 2187 1458 s7 2 (powTwoMod M 11 2) = true := by unfold R_2; decide +kernel
private theorem all_2 : ∀ r ∈ R_2, sub13 r := (mem_cons_ok t_2 (mem_cons_ok t_354296 (mem_cons_ok t_118100 (mem_cons_ok t_472394 (mem_cons_ok t_39368 (mem_cons_ok t_747956 (mem_cons_ok t_157466 (mem_cons_ok t_866054 (mem_cons_ok t_367418 (mem_cons_ok t_721712 (mem_cons_ok t_249320 (mem_cons_ok t_603614 (mem_cons_ok t_52490 (mem_cons_ok t_406784 (mem_cons_ok t_288686 (mem_cons_ok t_997274 (mem_cons_ok t_122474 (mem_cons_ok t_476768 (mem_cons_ok t_240572 (mem_cons_ok t_594866 (mem_cons_ok t_437402 (mem_cons_ok t_791696 (mem_cons_ok t_555500 (mem_cons_ok t_909794 (mem_cons_ok t_371792 (mem_cons_ok t_726086 (mem_cons_ok t_489890 (mem_cons_ok t_844184 (mem_cons_ok t_96230 (mem_cons_ok t_804818 (mem_cons_ok t_686720 (mem_cons_ok t_1041014 (mem_cons_ok t_40826 (mem_cons_ok t_395120 (mem_cons_ok t_158924 (mem_cons_ok t_513218 (mem_cons_ok t_80192 (mem_cons_ok t_788780 (mem_cons_ok t_198290 (mem_cons_ok t_906878 (mem_cons_ok t_145802 (mem_cons_ok t_854390 (mem_cons_ok t_263900 (mem_cons_ok t_972488 (mem_cons_ok t_539462 (mem_cons_ok t_893756 (mem_cons_ok t_657560 (mem_cons_ok t_1011854 (mem_cons_ok t_478226 (mem_cons_ok t_832520 (mem_cons_ok t_596324 (mem_cons_ok t_950618 (mem_cons_ok t_163298 (mem_cons_ok t_517592 (mem_cons_ok t_281396 (mem_cons_ok t_635690 (mem_cons_ok t_32078 (mem_cons_ok t_386372 (mem_cons_ok t_268274 (mem_cons_ok t_976862 (mem_cons_ok t_228908 (mem_cons_ok t_583202 (mem_cons_ok t_347006 (mem_cons_ok t_701300 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_367904 : sub13 367904 := by unfold sub13; decide +kernel
private theorem t_722198 : sub13 722198 := by unfold sub13; decide +kernel
private theorem t_486002 : sub13 486002 := by unfold sub13; decide +kernel
private theorem t_840296 : sub13 840296 := by unfold sub13; decide +kernel
private theorem t_52976 : sub13 52976 := by unfold sub13; decide +kernel
private theorem t_407270 : sub13 407270 := by unfold sub13; decide +kernel
private theorem t_171074 : sub13 171074 := by unfold sub13; decide +kernel
private theorem t_525368 : sub13 525368 := by unfold sub13; decide +kernel
private theorem t_26732 : sub13 26732 := by unfold sub13; decide +kernel
private theorem t_735320 : sub13 735320 := by unfold sub13; decide +kernel
private theorem t_617222 : sub13 617222 := by unfold sub13; decide +kernel
private theorem t_971516 : sub13 971516 := by unfold sub13; decide +kernel
private theorem t_420392 : sub13 420392 := by unfold sub13; decide +kernel
private theorem t_774686 : sub13 774686 := by unfold sub13; decide +kernel
private theorem t_302294 : sub13 302294 := by unfold sub13; decide +kernel
private theorem t_656588 : sub13 656588 := by unfold sub13; decide +kernel
private theorem t_48602 : sub13 48602 := by unfold sub13; decide +kernel
private theorem t_402896 : sub13 402896 := by unfold sub13; decide +kernel
private theorem t_284798 : sub13 284798 := by unfold sub13; decide +kernel
private theorem t_993386 : sub13 993386 := by unfold sub13; decide +kernel
private theorem t_87968 : sub13 87968 := by unfold sub13; decide +kernel
private theorem t_796556 : sub13 796556 := by unfold sub13; decide +kernel
private theorem t_678458 : sub13 678458 := by unfold sub13; decide +kernel
private theorem t_1032752 : sub13 1032752 := by unfold sub13; decide +kernel
private theorem t_179822 : sub13 179822 := by unfold sub13; decide +kernel
private theorem t_534116 : sub13 534116 := by unfold sub13; decide +kernel
private theorem t_297920 : sub13 297920 := by unfold sub13; decide +kernel
private theorem t_652214 : sub13 652214 := by unfold sub13; decide +kernel
private theorem t_219188 : sub13 219188 := by unfold sub13; decide +kernel
private theorem t_927776 : sub13 927776 := by unfold sub13; decide +kernel
private theorem t_337286 : sub13 337286 := by unfold sub13; decide +kernel
private theorem t_1045874 : sub13 1045874 := by unfold sub13; decide +kernel
private theorem t_159410 : sub13 159410 := by unfold sub13; decide +kernel
private theorem t_513704 : sub13 513704 := by unfold sub13; decide +kernel
private theorem t_277508 : sub13 277508 := by unfold sub13; decide +kernel
private theorem t_631802 : sub13 631802 := by unfold sub13; decide +kernel
private theorem t_198776 : sub13 198776 := by unfold sub13; decide +kernel
private theorem t_907364 : sub13 907364 := by unfold sub13; decide +kernel
private theorem t_316874 : sub13 316874 := by unfold sub13; decide +kernel
private theorem t_1025462 : sub13 1025462 := by unfold sub13; decide +kernel
private theorem t_408728 : sub13 408728 := by unfold sub13; decide +kernel
private theorem t_763022 : sub13 763022 := by unfold sub13; decide +kernel
private theorem t_526826 : sub13 526826 := by unfold sub13; decide +kernel
private theorem t_881120 : sub13 881120 := by unfold sub13; decide +kernel
private theorem t_93800 : sub13 93800 := by unfold sub13; decide +kernel
private theorem t_448094 : sub13 448094 := by unfold sub13; decide +kernel
private theorem t_211898 : sub13 211898 := by unfold sub13; decide +kernel
private theorem t_566192 : sub13 566192 := by unfold sub13; decide +kernel
private theorem t_10694 : sub13 10694 := by unfold sub13; decide +kernel
private theorem t_719282 : sub13 719282 := by unfold sub13; decide +kernel
private theorem t_128792 : sub13 128792 := by unfold sub13; decide +kernel
private theorem t_837380 : sub13 837380 := by unfold sub13; decide +kernel
private theorem t_89426 : sub13 89426 := by unfold sub13; decide +kernel
private theorem t_443720 : sub13 443720 := by unfold sub13; decide +kernel
private theorem t_325622 : sub13 325622 := by unfold sub13; decide +kernel
private theorem t_1034210 : sub13 1034210 := by unfold sub13; decide +kernel
private theorem t_76304 : sub13 76304 := by unfold sub13; decide +kernel
private theorem t_784892 : sub13 784892 := by unfold sub13; decide +kernel
private theorem t_194402 : sub13 194402 := by unfold sub13; decide +kernel
private theorem t_902990 : sub13 902990 := by unfold sub13; decide +kernel
private theorem t_469964 : sub13 469964 := by unfold sub13; decide +kernel
private theorem t_824258 : sub13 824258 := by unfold sub13; decide +kernel
private theorem t_588062 : sub13 588062 := by unfold sub13; decide +kernel
private theorem t_942356 : sub13 942356 := by unfold sub13; decide +kernel
private def R_488 : List ℕ := [367904, 722198, 486002, 840296, 52976, 407270, 171074, 525368, 26732, 735320, 617222, 971516, 420392, 774686, 302294, 656588, 48602, 402896, 284798, 993386, 87968, 796556, 678458, 1032752, 179822, 534116, 297920, 652214, 219188, 927776, 337286, 1045874, 159410, 513704, 277508, 631802, 198776, 907364, 316874, 1025462, 408728, 763022, 526826, 881120, 93800, 448094, 211898, 566192, 10694, 719282, 128792, 837380, 89426, 443720, 325622, 1034210, 76304, 784892, 194402, 902990, 469964, 824258, 588062, 942356]
private theorem lift_488 : treeOk (fun r _ => decide (r ∈ R_488)) 6 2187 1458 s7 488 (powTwoMod M 11 488) = true := by unfold R_488; decide +kernel
private theorem all_488 : ∀ r ∈ R_488, sub13 r := (mem_cons_ok t_367904 (mem_cons_ok t_722198 (mem_cons_ok t_486002 (mem_cons_ok t_840296 (mem_cons_ok t_52976 (mem_cons_ok t_407270 (mem_cons_ok t_171074 (mem_cons_ok t_525368 (mem_cons_ok t_26732 (mem_cons_ok t_735320 (mem_cons_ok t_617222 (mem_cons_ok t_971516 (mem_cons_ok t_420392 (mem_cons_ok t_774686 (mem_cons_ok t_302294 (mem_cons_ok t_656588 (mem_cons_ok t_48602 (mem_cons_ok t_402896 (mem_cons_ok t_284798 (mem_cons_ok t_993386 (mem_cons_ok t_87968 (mem_cons_ok t_796556 (mem_cons_ok t_678458 (mem_cons_ok t_1032752 (mem_cons_ok t_179822 (mem_cons_ok t_534116 (mem_cons_ok t_297920 (mem_cons_ok t_652214 (mem_cons_ok t_219188 (mem_cons_ok t_927776 (mem_cons_ok t_337286 (mem_cons_ok t_1045874 (mem_cons_ok t_159410 (mem_cons_ok t_513704 (mem_cons_ok t_277508 (mem_cons_ok t_631802 (mem_cons_ok t_198776 (mem_cons_ok t_907364 (mem_cons_ok t_316874 (mem_cons_ok t_1025462 (mem_cons_ok t_408728 (mem_cons_ok t_763022 (mem_cons_ok t_526826 (mem_cons_ok t_881120 (mem_cons_ok t_93800 (mem_cons_ok t_448094 (mem_cons_ok t_211898 (mem_cons_ok t_566192 (mem_cons_ok t_10694 (mem_cons_ok t_719282 (mem_cons_ok t_128792 (mem_cons_ok t_837380 (mem_cons_ok t_89426 (mem_cons_ok t_443720 (mem_cons_ok t_325622 (mem_cons_ok t_1034210 (mem_cons_ok t_76304 (mem_cons_ok t_784892 (mem_cons_ok t_194402 (mem_cons_ok t_902990 (mem_cons_ok t_469964 (mem_cons_ok t_824258 (mem_cons_ok t_588062 (mem_cons_ok t_942356 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_43904 : sub13 43904 := by unfold sub13; decide +kernel
private theorem t_398198 : sub13 398198 := by unfold sub13; decide +kernel
private theorem t_162002 : sub13 162002 := by unfold sub13; decide +kernel
private theorem t_516296 : sub13 516296 := by unfold sub13; decide +kernel
private theorem t_83270 : sub13 83270 := by unfold sub13; decide +kernel
private theorem t_791858 : sub13 791858 := by unfold sub13; decide +kernel
private theorem t_201368 : sub13 201368 := by unfold sub13; decide +kernel
private theorem t_909956 : sub13 909956 := by unfold sub13; decide +kernel
private theorem t_411320 : sub13 411320 := by unfold sub13; decide +kernel
private theorem t_765614 : sub13 765614 := by unfold sub13; decide +kernel
private theorem t_293222 : sub13 293222 := by unfold sub13; decide +kernel
private theorem t_647516 : sub13 647516 := by unfold sub13; decide +kernel
private theorem t_96392 : sub13 96392 := by unfold sub13; decide +kernel
private theorem t_450686 : sub13 450686 := by unfold sub13; decide +kernel
private theorem t_332588 : sub13 332588 := by unfold sub13; decide +kernel
private theorem t_1041176 : sub13 1041176 := by unfold sub13; decide +kernel
private theorem t_481304 : sub13 481304 := by unfold sub13; decide +kernel
private theorem t_835598 : sub13 835598 := by unfold sub13; decide +kernel
private theorem t_599402 : sub13 599402 := by unfold sub13; decide +kernel
private theorem t_953696 : sub13 953696 := by unfold sub13; decide +kernel
private theorem t_166376 : sub13 166376 := by unfold sub13; decide +kernel
private theorem t_520670 : sub13 520670 := by unfold sub13; decide +kernel
private theorem t_284474 : sub13 284474 := by unfold sub13; decide +kernel
private theorem t_638768 : sub13 638768 := by unfold sub13; decide +kernel
private theorem t_22034 : sub13 22034 := by unfold sub13; decide +kernel
private theorem t_730622 : sub13 730622 := by unfold sub13; decide +kernel
private theorem t_140132 : sub13 140132 := by unfold sub13; decide +kernel
private theorem t_848720 : sub13 848720 := by unfold sub13; decide +kernel
private theorem t_415694 : sub13 415694 := by unfold sub13; decide +kernel
private theorem t_769988 : sub13 769988 := by unfold sub13; decide +kernel
private theorem t_533792 : sub13 533792 := by unfold sub13; decide +kernel
private theorem t_888086 : sub13 888086 := by unfold sub13; decide +kernel
private theorem t_16202 : sub13 16202 := by unfold sub13; decide +kernel
private theorem t_724790 : sub13 724790 := by unfold sub13; decide +kernel
private theorem t_606692 : sub13 606692 := by unfold sub13; decide +kernel
private theorem t_960986 : sub13 960986 := by unfold sub13; decide +kernel
private theorem t_409862 : sub13 409862 := by unfold sub13; decide +kernel
private theorem t_764156 : sub13 764156 := by unfold sub13; decide +kernel
private theorem t_291764 : sub13 291764 := by unfold sub13; decide +kernel
private theorem t_646058 : sub13 646058 := by unfold sub13; decide +kernel
private theorem t_147422 : sub13 147422 := by unfold sub13; decide +kernel
private theorem t_856010 : sub13 856010 := by unfold sub13; decide +kernel
private theorem t_265520 : sub13 265520 := by unfold sub13; decide +kernel
private theorem t_974108 : sub13 974108 := by unfold sub13; decide +kernel
private theorem t_541082 : sub13 541082 := by unfold sub13; decide +kernel
private theorem t_895376 : sub13 895376 := by unfold sub13; decide +kernel
private theorem t_659180 : sub13 659180 := by unfold sub13; decide +kernel
private theorem t_1013474 : sub13 1013474 := by unfold sub13; decide +kernel
private theorem t_20576 : sub13 20576 := by unfold sub13; decide +kernel
private theorem t_729164 : sub13 729164 := by unfold sub13; decide +kernel
private theorem t_138674 : sub13 138674 := by unfold sub13; decide +kernel
private theorem t_847262 : sub13 847262 := by unfold sub13; decide +kernel
private theorem t_99308 : sub13 99308 := by unfold sub13; decide +kernel
private theorem t_453602 : sub13 453602 := by unfold sub13; decide +kernel
private theorem t_335504 : sub13 335504 := by unfold sub13; decide +kernel
private theorem t_1044092 : sub13 1044092 := by unfold sub13; decide +kernel
private theorem t_33698 : sub13 33698 := by unfold sub13; decide +kernel
private theorem t_387992 : sub13 387992 := by unfold sub13; decide +kernel
private theorem t_269894 : sub13 269894 := by unfold sub13; decide +kernel
private theorem t_978482 : sub13 978482 := by unfold sub13; decide +kernel
private theorem t_230528 : sub13 230528 := by unfold sub13; decide +kernel
private theorem t_584822 : sub13 584822 := by unfold sub13; decide +kernel
private theorem t_348626 : sub13 348626 := by unfold sub13; decide +kernel
private theorem t_702920 : sub13 702920 := by unfold sub13; decide +kernel
private def R_164 : List ℕ := [43904, 398198, 162002, 516296, 83270, 791858, 201368, 909956, 411320, 765614, 293222, 647516, 96392, 450686, 332588, 1041176, 481304, 835598, 599402, 953696, 166376, 520670, 284474, 638768, 22034, 730622, 140132, 848720, 415694, 769988, 533792, 888086, 16202, 724790, 606692, 960986, 409862, 764156, 291764, 646058, 147422, 856010, 265520, 974108, 541082, 895376, 659180, 1013474, 20576, 729164, 138674, 847262, 99308, 453602, 335504, 1044092, 33698, 387992, 269894, 978482, 230528, 584822, 348626, 702920]
private theorem lift_164 : treeOk (fun r _ => decide (r ∈ R_164)) 6 2187 1458 s7 164 (powTwoMod M 11 164) = true := by unfold R_164; decide +kernel
private theorem all_164 : ∀ r ∈ R_164, sub13 r := (mem_cons_ok t_43904 (mem_cons_ok t_398198 (mem_cons_ok t_162002 (mem_cons_ok t_516296 (mem_cons_ok t_83270 (mem_cons_ok t_791858 (mem_cons_ok t_201368 (mem_cons_ok t_909956 (mem_cons_ok t_411320 (mem_cons_ok t_765614 (mem_cons_ok t_293222 (mem_cons_ok t_647516 (mem_cons_ok t_96392 (mem_cons_ok t_450686 (mem_cons_ok t_332588 (mem_cons_ok t_1041176 (mem_cons_ok t_481304 (mem_cons_ok t_835598 (mem_cons_ok t_599402 (mem_cons_ok t_953696 (mem_cons_ok t_166376 (mem_cons_ok t_520670 (mem_cons_ok t_284474 (mem_cons_ok t_638768 (mem_cons_ok t_22034 (mem_cons_ok t_730622 (mem_cons_ok t_140132 (mem_cons_ok t_848720 (mem_cons_ok t_415694 (mem_cons_ok t_769988 (mem_cons_ok t_533792 (mem_cons_ok t_888086 (mem_cons_ok t_16202 (mem_cons_ok t_724790 (mem_cons_ok t_606692 (mem_cons_ok t_960986 (mem_cons_ok t_409862 (mem_cons_ok t_764156 (mem_cons_ok t_291764 (mem_cons_ok t_646058 (mem_cons_ok t_147422 (mem_cons_ok t_856010 (mem_cons_ok t_265520 (mem_cons_ok t_974108 (mem_cons_ok t_541082 (mem_cons_ok t_895376 (mem_cons_ok t_659180 (mem_cons_ok t_1013474 (mem_cons_ok t_20576 (mem_cons_ok t_729164 (mem_cons_ok t_138674 (mem_cons_ok t_847262 (mem_cons_ok t_99308 (mem_cons_ok t_453602 (mem_cons_ok t_335504 (mem_cons_ok t_1044092 (mem_cons_ok t_33698 (mem_cons_ok t_387992 (mem_cons_ok t_269894 (mem_cons_ok t_978482 (mem_cons_ok t_230528 (mem_cons_ok t_584822 (mem_cons_ok t_348626 (mem_cons_ok t_702920 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_13772 : sub13 13772 := by unfold sub13; decide +kernel
private theorem t_368066 : sub13 368066 := by unfold sub13; decide +kernel
private theorem t_249968 : sub13 249968 := by unfold sub13; decide +kernel
private theorem t_958556 : sub13 958556 := by unfold sub13; decide +kernel
private theorem t_210602 : sub13 210602 := by unfold sub13; decide +kernel
private theorem t_564896 : sub13 564896 := by unfold sub13; decide +kernel
private theorem t_328700 : sub13 328700 := by unfold sub13; decide +kernel
private theorem t_682994 : sub13 682994 := by unfold sub13; decide +kernel
private theorem t_144992 : sub13 144992 := by unfold sub13; decide +kernel
private theorem t_499286 : sub13 499286 := by unfold sub13; decide +kernel
private theorem t_263090 : sub13 263090 := by unfold sub13; decide +kernel
private theorem t_617384 : sub13 617384 := by unfold sub13; decide +kernel
private theorem t_459920 : sub13 459920 := by unfold sub13; decide +kernel
private theorem t_814214 : sub13 814214 := by unfold sub13; decide +kernel
private theorem t_578018 : sub13 578018 := by unfold sub13; decide +kernel
private theorem t_932312 : sub13 932312 := by unfold sub13; decide +kernel
private theorem t_57512 : sub13 57512 := by unfold sub13; decide +kernel
private theorem t_766100 : sub13 766100 := by unfold sub13; decide +kernel
private theorem t_648002 : sub13 648002 := by unfold sub13; decide +kernel
private theorem t_1002296 : sub13 1002296 := by unfold sub13; decide +kernel
private theorem t_451172 : sub13 451172 := by unfold sub13; decide +kernel
private theorem t_805466 : sub13 805466 := by unfold sub13; decide +kernel
private theorem t_333074 : sub13 333074 := by unfold sub13; decide +kernel
private theorem t_687368 : sub13 687368 := by unfold sub13; decide +kernel
private theorem t_188732 : sub13 188732 := by unfold sub13; decide +kernel
private theorem t_897320 : sub13 897320 := by unfold sub13; decide +kernel
private theorem t_306830 : sub13 306830 := by unfold sub13; decide +kernel
private theorem t_1015418 : sub13 1015418 := by unfold sub13; decide +kernel
private theorem t_582392 : sub13 582392 := by unfold sub13; decide +kernel
private theorem t_936686 : sub13 936686 := by unfold sub13; decide +kernel
private theorem t_700490 : sub13 700490 := by unfold sub13; decide +kernel
private theorem t_1054784 : sub13 1054784 := by unfold sub13; decide +kernel
private theorem t_397226 : sub13 397226 := by unfold sub13; decide +kernel
private theorem t_751520 : sub13 751520 := by unfold sub13; decide +kernel
private theorem t_515324 : sub13 515324 := by unfold sub13; decide +kernel
private theorem t_869618 : sub13 869618 := by unfold sub13; decide +kernel
private theorem t_82298 : sub13 82298 := by unfold sub13; decide +kernel
private theorem t_436592 : sub13 436592 := by unfold sub13; decide +kernel
private theorem t_200396 : sub13 200396 := by unfold sub13; decide +kernel
private theorem t_554690 : sub13 554690 := by unfold sub13; decide +kernel
private theorem t_147908 : sub13 147908 := by unfold sub13; decide +kernel
private theorem t_502202 : sub13 502202 := by unfold sub13; decide +kernel
private theorem t_266006 : sub13 266006 := by unfold sub13; decide +kernel
private theorem t_620300 : sub13 620300 := by unfold sub13; decide +kernel
private theorem t_187274 : sub13 187274 := by unfold sub13; decide +kernel
private theorem t_895862 : sub13 895862 := by unfold sub13; decide +kernel
private theorem t_305372 : sub13 305372 := by unfold sub13; decide +kernel
private theorem t_1013960 : sub13 1013960 := by unfold sub13; decide +kernel
private theorem t_64802 : sub13 64802 := by unfold sub13; decide +kernel
private theorem t_773390 : sub13 773390 := by unfold sub13; decide +kernel
private theorem t_182900 : sub13 182900 := by unfold sub13; decide +kernel
private theorem t_891488 : sub13 891488 := by unfold sub13; decide +kernel
private theorem t_458462 : sub13 458462 := by unfold sub13; decide +kernel
private theorem t_812756 : sub13 812756 := by unfold sub13; decide +kernel
private theorem t_576560 : sub13 576560 := by unfold sub13; decide +kernel
private theorem t_930854 : sub13 930854 := by unfold sub13; decide +kernel
private theorem t_77924 : sub13 77924 := by unfold sub13; decide +kernel
private theorem t_432218 : sub13 432218 := by unfold sub13; decide +kernel
private theorem t_314120 : sub13 314120 := by unfold sub13; decide +kernel
private theorem t_1022708 : sub13 1022708 := by unfold sub13; decide +kernel
private theorem t_117290 : sub13 117290 := by unfold sub13; decide +kernel
private theorem t_825878 : sub13 825878 := by unfold sub13; decide +kernel
private theorem t_707780 : sub13 707780 := by unfold sub13; decide +kernel
private theorem t_1062074 : sub13 1062074 := by unfold sub13; decide +kernel
private def R_650 : List ℕ := [13772, 368066, 249968, 958556, 210602, 564896, 328700, 682994, 144992, 499286, 263090, 617384, 459920, 814214, 578018, 932312, 57512, 766100, 648002, 1002296, 451172, 805466, 333074, 687368, 188732, 897320, 306830, 1015418, 582392, 936686, 700490, 1054784, 397226, 751520, 515324, 869618, 82298, 436592, 200396, 554690, 147908, 502202, 266006, 620300, 187274, 895862, 305372, 1013960, 64802, 773390, 182900, 891488, 458462, 812756, 576560, 930854, 77924, 432218, 314120, 1022708, 117290, 825878, 707780, 1062074]
private theorem lift_650 : treeOk (fun r _ => decide (r ∈ R_650)) 6 2187 1458 s7 650 (powTwoMod M 11 650) = true := by unfold R_650; decide +kernel
private theorem all_650 : ∀ r ∈ R_650, sub13 r := (mem_cons_ok t_13772 (mem_cons_ok t_368066 (mem_cons_ok t_249968 (mem_cons_ok t_958556 (mem_cons_ok t_210602 (mem_cons_ok t_564896 (mem_cons_ok t_328700 (mem_cons_ok t_682994 (mem_cons_ok t_144992 (mem_cons_ok t_499286 (mem_cons_ok t_263090 (mem_cons_ok t_617384 (mem_cons_ok t_459920 (mem_cons_ok t_814214 (mem_cons_ok t_578018 (mem_cons_ok t_932312 (mem_cons_ok t_57512 (mem_cons_ok t_766100 (mem_cons_ok t_648002 (mem_cons_ok t_1002296 (mem_cons_ok t_451172 (mem_cons_ok t_805466 (mem_cons_ok t_333074 (mem_cons_ok t_687368 (mem_cons_ok t_188732 (mem_cons_ok t_897320 (mem_cons_ok t_306830 (mem_cons_ok t_1015418 (mem_cons_ok t_582392 (mem_cons_ok t_936686 (mem_cons_ok t_700490 (mem_cons_ok t_1054784 (mem_cons_ok t_397226 (mem_cons_ok t_751520 (mem_cons_ok t_515324 (mem_cons_ok t_869618 (mem_cons_ok t_82298 (mem_cons_ok t_436592 (mem_cons_ok t_200396 (mem_cons_ok t_554690 (mem_cons_ok t_147908 (mem_cons_ok t_502202 (mem_cons_ok t_266006 (mem_cons_ok t_620300 (mem_cons_ok t_187274 (mem_cons_ok t_895862 (mem_cons_ok t_305372 (mem_cons_ok t_1013960 (mem_cons_ok t_64802 (mem_cons_ok t_773390 (mem_cons_ok t_182900 (mem_cons_ok t_891488 (mem_cons_ok t_458462 (mem_cons_ok t_812756 (mem_cons_ok t_576560 (mem_cons_ok t_930854 (mem_cons_ok t_77924 (mem_cons_ok t_432218 (mem_cons_ok t_314120 (mem_cons_ok t_1022708 (mem_cons_ok t_117290 (mem_cons_ok t_825878 (mem_cons_ok t_707780 (mem_cons_ok t_1062074 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_8 : sub13 8 := by unfold sub13; decide +kernel
private theorem t_354302 : sub13 354302 := by unfold sub13; decide +kernel
private theorem t_118106 : sub13 118106 := by unfold sub13; decide +kernel
private theorem t_472400 : sub13 472400 := by unfold sub13; decide +kernel
private theorem t_393668 : sub13 393668 := by unfold sub13; decide +kernel
private theorem t_747962 : sub13 747962 := by unfold sub13; decide +kernel
private theorem t_511766 : sub13 511766 := by unfold sub13; decide +kernel
private theorem t_866060 : sub13 866060 := by unfold sub13; decide +kernel
private theorem t_485522 : sub13 485522 := by unfold sub13; decide +kernel
private theorem t_839816 : sub13 839816 := by unfold sub13; decide +kernel
private theorem t_603620 : sub13 603620 := by unfold sub13; decide +kernel
private theorem t_957914 : sub13 957914 := by unfold sub13; decide +kernel
private theorem t_170594 : sub13 170594 := by unfold sub13; decide +kernel
private theorem t_879182 : sub13 879182 := by unfold sub13; decide +kernel
private theorem t_288692 : sub13 288692 := by unfold sub13; decide +kernel
private theorem t_997280 : sub13 997280 := by unfold sub13; decide +kernel
private theorem t_161846 : sub13 161846 := by unfold sub13; decide +kernel
private theorem t_870434 : sub13 870434 := by unfold sub13; decide +kernel
private theorem t_279944 : sub13 279944 := by unfold sub13; decide +kernel
private theorem t_988532 : sub13 988532 := by unfold sub13; decide +kernel
private theorem t_201212 : sub13 201212 := by unfold sub13; decide +kernel
private theorem t_555506 : sub13 555506 := by unfold sub13; decide +kernel
private theorem t_319310 : sub13 319310 := by unfold sub13; decide +kernel
private theorem t_673604 : sub13 673604 := by unfold sub13; decide +kernel
private theorem t_411164 : sub13 411164 := by unfold sub13; decide +kernel
private theorem t_765458 : sub13 765458 := by unfold sub13; decide +kernel
private theorem t_293066 : sub13 293066 := by unfold sub13; decide +kernel
private theorem t_647360 : sub13 647360 := by unfold sub13; decide +kernel
private theorem t_96236 : sub13 96236 := by unfold sub13; decide +kernel
private theorem t_804824 : sub13 804824 := by unfold sub13; decide +kernel
private theorem t_686726 : sub13 686726 := by unfold sub13; decide +kernel
private theorem t_1041020 : sub13 1041020 := by unfold sub13; decide +kernel
private theorem t_53954 : sub13 53954 := by unfold sub13; decide +kernel
private theorem t_762542 : sub13 762542 := by unfold sub13; decide +kernel
private theorem t_644444 : sub13 644444 := by unfold sub13; decide +kernel
private theorem t_998738 : sub13 998738 := by unfold sub13; decide +kernel
private theorem t_93320 : sub13 93320 := by unfold sub13; decide +kernel
private theorem t_447614 : sub13 447614 := by unfold sub13; decide +kernel
private theorem t_329516 : sub13 329516 := by unfold sub13; decide +kernel
private theorem t_1038104 : sub13 1038104 := by unfold sub13; decide +kernel
private theorem t_67076 : sub13 67076 := by unfold sub13; decide +kernel
private theorem t_421370 : sub13 421370 := by unfold sub13; decide +kernel
private theorem t_185174 : sub13 185174 := by unfold sub13; decide +kernel
private theorem t_539468 : sub13 539468 := by unfold sub13; decide +kernel
private theorem t_460736 : sub13 460736 := by unfold sub13; decide +kernel
private theorem t_815030 : sub13 815030 := by unfold sub13; decide +kernel
private theorem t_578834 : sub13 578834 := by unfold sub13; decide +kernel
private theorem t_933128 : sub13 933128 := by unfold sub13; decide +kernel
private theorem t_137060 : sub13 137060 := by unfold sub13; decide +kernel
private theorem t_845648 : sub13 845648 := by unfold sub13; decide +kernel
private theorem t_255158 : sub13 255158 := by unfold sub13; decide +kernel
private theorem t_963746 : sub13 963746 := by unfold sub13; decide +kernel
private theorem t_451988 : sub13 451988 := by unfold sub13; decide +kernel
private theorem t_806282 : sub13 806282 := by unfold sub13; decide +kernel
private theorem t_570086 : sub13 570086 := by unfold sub13; decide +kernel
private theorem t_924380 : sub13 924380 := by unfold sub13; decide +kernel
private theorem t_386378 : sub13 386378 := by unfold sub13; decide +kernel
private theorem t_740672 : sub13 740672 := by unfold sub13; decide +kernel
private theorem t_268280 : sub13 268280 := by unfold sub13; decide +kernel
private theorem t_622574 : sub13 622574 := by unfold sub13; decide +kernel
private theorem t_228914 : sub13 228914 := by unfold sub13; decide +kernel
private theorem t_937502 : sub13 937502 := by unfold sub13; decide +kernel
private theorem t_347012 : sub13 347012 := by unfold sub13; decide +kernel
private theorem t_1055600 : sub13 1055600 := by unfold sub13; decide +kernel
private def R_8 : List ℕ := [8, 354302, 118106, 472400, 393668, 747962, 511766, 866060, 485522, 839816, 603620, 957914, 170594, 879182, 288692, 997280, 161846, 870434, 279944, 988532, 201212, 555506, 319310, 673604, 411164, 765458, 293066, 647360, 96236, 804824, 686726, 1041020, 53954, 762542, 644444, 998738, 93320, 447614, 329516, 1038104, 67076, 421370, 185174, 539468, 460736, 815030, 578834, 933128, 137060, 845648, 255158, 963746, 451988, 806282, 570086, 924380, 386378, 740672, 268280, 622574, 228914, 937502, 347012, 1055600]
private theorem lift_8 : treeOk (fun r _ => decide (r ∈ R_8)) 6 2187 1458 s7 8 (powTwoMod M 11 8) = true := by unfold R_8; decide +kernel
private theorem all_8 : ∀ r ∈ R_8, sub13 r := (mem_cons_ok t_8 (mem_cons_ok t_354302 (mem_cons_ok t_118106 (mem_cons_ok t_472400 (mem_cons_ok t_393668 (mem_cons_ok t_747962 (mem_cons_ok t_511766 (mem_cons_ok t_866060 (mem_cons_ok t_485522 (mem_cons_ok t_839816 (mem_cons_ok t_603620 (mem_cons_ok t_957914 (mem_cons_ok t_170594 (mem_cons_ok t_879182 (mem_cons_ok t_288692 (mem_cons_ok t_997280 (mem_cons_ok t_161846 (mem_cons_ok t_870434 (mem_cons_ok t_279944 (mem_cons_ok t_988532 (mem_cons_ok t_201212 (mem_cons_ok t_555506 (mem_cons_ok t_319310 (mem_cons_ok t_673604 (mem_cons_ok t_411164 (mem_cons_ok t_765458 (mem_cons_ok t_293066 (mem_cons_ok t_647360 (mem_cons_ok t_96236 (mem_cons_ok t_804824 (mem_cons_ok t_686726 (mem_cons_ok t_1041020 (mem_cons_ok t_53954 (mem_cons_ok t_762542 (mem_cons_ok t_644444 (mem_cons_ok t_998738 (mem_cons_ok t_93320 (mem_cons_ok t_447614 (mem_cons_ok t_329516 (mem_cons_ok t_1038104 (mem_cons_ok t_67076 (mem_cons_ok t_421370 (mem_cons_ok t_185174 (mem_cons_ok t_539468 (mem_cons_ok t_460736 (mem_cons_ok t_815030 (mem_cons_ok t_578834 (mem_cons_ok t_933128 (mem_cons_ok t_137060 (mem_cons_ok t_845648 (mem_cons_ok t_255158 (mem_cons_ok t_963746 (mem_cons_ok t_451988 (mem_cons_ok t_806282 (mem_cons_ok t_570086 (mem_cons_ok t_924380 (mem_cons_ok t_386378 (mem_cons_ok t_740672 (mem_cons_ok t_268280 (mem_cons_ok t_622574 (mem_cons_ok t_228914 (mem_cons_ok t_937502 (mem_cons_ok t_347012 (mem_cons_ok t_1055600 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_17990 : sub13 17990 := by unfold sub13; decide +kernel
private theorem t_726578 : sub13 726578 := by unfold sub13; decide +kernel
private theorem t_608480 : sub13 608480 := by unfold sub13; decide +kernel
private theorem t_962774 : sub13 962774 := by unfold sub13; decide +kernel
private theorem t_214820 : sub13 214820 := by unfold sub13; decide +kernel
private theorem t_569114 : sub13 569114 := by unfold sub13; decide +kernel
private theorem t_332918 : sub13 332918 := by unfold sub13; decide +kernel
private theorem t_687212 : sub13 687212 := by unfold sub13; decide +kernel
private theorem t_31112 : sub13 31112 := by unfold sub13; decide +kernel
private theorem t_385406 : sub13 385406 := by unfold sub13; decide +kernel
private theorem t_149210 : sub13 149210 := by unfold sub13; decide +kernel
private theorem t_503504 : sub13 503504 := by unfold sub13; decide +kernel
private theorem t_109844 : sub13 109844 := by unfold sub13; decide +kernel
private theorem t_818432 : sub13 818432 := by unfold sub13; decide +kernel
private theorem t_700334 : sub13 700334 := by unfold sub13; decide +kernel
private theorem t_1054628 : sub13 1054628 := by unfold sub13; decide +kernel
private theorem t_22364 : sub13 22364 := by unfold sub13; decide +kernel
private theorem t_376658 : sub13 376658 := by unfold sub13; decide +kernel
private theorem t_140462 : sub13 140462 := by unfold sub13; decide +kernel
private theorem t_494756 : sub13 494756 := by unfold sub13; decide +kernel
private theorem t_416024 : sub13 416024 := by unfold sub13; decide +kernel
private theorem t_770318 : sub13 770318 := by unfold sub13; decide +kernel
private theorem t_534122 : sub13 534122 := by unfold sub13; decide +kernel
private theorem t_888416 : sub13 888416 := by unfold sub13; decide +kernel
private theorem t_507878 : sub13 507878 := by unfold sub13; decide +kernel
private theorem t_862172 : sub13 862172 := by unfold sub13; decide +kernel
private theorem t_625976 : sub13 625976 := by unfold sub13; decide +kernel
private theorem t_980270 : sub13 980270 := by unfold sub13; decide +kernel
private theorem t_192950 : sub13 192950 := by unfold sub13; decide +kernel
private theorem t_901538 : sub13 901538 := by unfold sub13; decide +kernel
private theorem t_311048 : sub13 311048 := by unfold sub13; decide +kernel
private theorem t_1019636 : sub13 1019636 := by unfold sub13; decide +kernel
private theorem t_399986 : sub13 399986 := by unfold sub13; decide +kernel
private theorem t_754280 : sub13 754280 := by unfold sub13; decide +kernel
private theorem t_281888 : sub13 281888 := by unfold sub13; decide +kernel
private theorem t_636182 : sub13 636182 := by unfold sub13; decide +kernel
private theorem t_85058 : sub13 85058 := by unfold sub13; decide +kernel
private theorem t_793646 : sub13 793646 := by unfold sub13; decide +kernel
private theorem t_675548 : sub13 675548 := by unfold sub13; decide +kernel
private theorem t_1029842 : sub13 1029842 := by unfold sub13; decide +kernel
private theorem t_150668 : sub13 150668 := by unfold sub13; decide +kernel
private theorem t_859256 : sub13 859256 := by unfold sub13; decide +kernel
private theorem t_268766 : sub13 268766 := by unfold sub13; decide +kernel
private theorem t_977354 : sub13 977354 := by unfold sub13; decide +kernel
private theorem t_190034 : sub13 190034 := by unfold sub13; decide +kernel
private theorem t_544328 : sub13 544328 := by unfold sub13; decide +kernel
private theorem t_308132 : sub13 308132 := by unfold sub13; decide +kernel
private theorem t_662426 : sub13 662426 := by unfold sub13; decide +kernel
private theorem t_483092 : sub13 483092 := by unfold sub13; decide +kernel
private theorem t_837386 : sub13 837386 := by unfold sub13; decide +kernel
private theorem t_601190 : sub13 601190 := by unfold sub13; decide +kernel
private theorem t_955484 : sub13 955484 := by unfold sub13; decide +kernel
private theorem t_89432 : sub13 89432 := by unfold sub13; decide +kernel
private theorem t_443726 : sub13 443726 := by unfold sub13; decide +kernel
private theorem t_207530 : sub13 207530 := by unfold sub13; decide +kernel
private theorem t_561824 : sub13 561824 := by unfold sub13; decide +kernel
private theorem t_76310 : sub13 76310 := by unfold sub13; decide +kernel
private theorem t_784898 : sub13 784898 := by unfold sub13; decide +kernel
private theorem t_666800 : sub13 666800 := by unfold sub13; decide +kernel
private theorem t_1021094 : sub13 1021094 := by unfold sub13; decide +kernel
private theorem t_115676 : sub13 115676 := by unfold sub13; decide +kernel
private theorem t_469970 : sub13 469970 := by unfold sub13; decide +kernel
private theorem t_351872 : sub13 351872 := by unfold sub13; decide +kernel
private theorem t_1060460 : sub13 1060460 := by unfold sub13; decide +kernel
private def R_494 : List ℕ := [17990, 726578, 608480, 962774, 214820, 569114, 332918, 687212, 31112, 385406, 149210, 503504, 109844, 818432, 700334, 1054628, 22364, 376658, 140462, 494756, 416024, 770318, 534122, 888416, 507878, 862172, 625976, 980270, 192950, 901538, 311048, 1019636, 399986, 754280, 281888, 636182, 85058, 793646, 675548, 1029842, 150668, 859256, 268766, 977354, 190034, 544328, 308132, 662426, 483092, 837386, 601190, 955484, 89432, 443726, 207530, 561824, 76310, 784898, 666800, 1021094, 115676, 469970, 351872, 1060460]
private theorem lift_494 : treeOk (fun r _ => decide (r ∈ R_494)) 6 2187 1458 s7 494 (powTwoMod M 11 494) = true := by unfold R_494; decide +kernel
private theorem all_494 : ∀ r ∈ R_494, sub13 r := (mem_cons_ok t_17990 (mem_cons_ok t_726578 (mem_cons_ok t_608480 (mem_cons_ok t_962774 (mem_cons_ok t_214820 (mem_cons_ok t_569114 (mem_cons_ok t_332918 (mem_cons_ok t_687212 (mem_cons_ok t_31112 (mem_cons_ok t_385406 (mem_cons_ok t_149210 (mem_cons_ok t_503504 (mem_cons_ok t_109844 (mem_cons_ok t_818432 (mem_cons_ok t_700334 (mem_cons_ok t_1054628 (mem_cons_ok t_22364 (mem_cons_ok t_376658 (mem_cons_ok t_140462 (mem_cons_ok t_494756 (mem_cons_ok t_416024 (mem_cons_ok t_770318 (mem_cons_ok t_534122 (mem_cons_ok t_888416 (mem_cons_ok t_507878 (mem_cons_ok t_862172 (mem_cons_ok t_625976 (mem_cons_ok t_980270 (mem_cons_ok t_192950 (mem_cons_ok t_901538 (mem_cons_ok t_311048 (mem_cons_ok t_1019636 (mem_cons_ok t_399986 (mem_cons_ok t_754280 (mem_cons_ok t_281888 (mem_cons_ok t_636182 (mem_cons_ok t_85058 (mem_cons_ok t_793646 (mem_cons_ok t_675548 (mem_cons_ok t_1029842 (mem_cons_ok t_150668 (mem_cons_ok t_859256 (mem_cons_ok t_268766 (mem_cons_ok t_977354 (mem_cons_ok t_190034 (mem_cons_ok t_544328 (mem_cons_ok t_308132 (mem_cons_ok t_662426 (mem_cons_ok t_483092 (mem_cons_ok t_837386 (mem_cons_ok t_601190 (mem_cons_ok t_955484 (mem_cons_ok t_89432 (mem_cons_ok t_443726 (mem_cons_ok t_207530 (mem_cons_ok t_561824 (mem_cons_ok t_76310 (mem_cons_ok t_784898 (mem_cons_ok t_666800 (mem_cons_ok t_1021094 (mem_cons_ok t_115676 (mem_cons_ok t_469970 (mem_cons_ok t_351872 (mem_cons_ok t_1060460 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_332 : sub13 332 := by unfold sub13; decide +kernel
private theorem t_354626 : sub13 354626 := by unfold sub13; decide +kernel
private theorem t_118430 : sub13 118430 := by unfold sub13; decide +kernel
private theorem t_472724 : sub13 472724 := by unfold sub13; decide +kernel
private theorem t_393992 : sub13 393992 := by unfold sub13; decide +kernel
private theorem t_748286 : sub13 748286 := by unfold sub13; decide +kernel
private theorem t_512090 : sub13 512090 := by unfold sub13; decide +kernel
private theorem t_866384 : sub13 866384 := by unfold sub13; decide +kernel
private theorem t_485846 : sub13 485846 := by unfold sub13; decide +kernel
private theorem t_840140 : sub13 840140 := by unfold sub13; decide +kernel
private theorem t_603944 : sub13 603944 := by unfold sub13; decide +kernel
private theorem t_958238 : sub13 958238 := by unfold sub13; decide +kernel
private theorem t_170918 : sub13 170918 := by unfold sub13; decide +kernel
private theorem t_879506 : sub13 879506 := by unfold sub13; decide +kernel
private theorem t_289016 : sub13 289016 := by unfold sub13; decide +kernel
private theorem t_997604 : sub13 997604 := by unfold sub13; decide +kernel
private theorem t_162170 : sub13 162170 := by unfold sub13; decide +kernel
private theorem t_870758 : sub13 870758 := by unfold sub13; decide +kernel
private theorem t_280268 : sub13 280268 := by unfold sub13; decide +kernel
private theorem t_988856 : sub13 988856 := by unfold sub13; decide +kernel
private theorem t_201536 : sub13 201536 := by unfold sub13; decide +kernel
private theorem t_555830 : sub13 555830 := by unfold sub13; decide +kernel
private theorem t_319634 : sub13 319634 := by unfold sub13; decide +kernel
private theorem t_673928 : sub13 673928 := by unfold sub13; decide +kernel
private theorem t_411488 : sub13 411488 := by unfold sub13; decide +kernel
private theorem t_765782 : sub13 765782 := by unfold sub13; decide +kernel
private theorem t_293390 : sub13 293390 := by unfold sub13; decide +kernel
private theorem t_647684 : sub13 647684 := by unfold sub13; decide +kernel
private theorem t_96560 : sub13 96560 := by unfold sub13; decide +kernel
private theorem t_805148 : sub13 805148 := by unfold sub13; decide +kernel
private theorem t_687050 : sub13 687050 := by unfold sub13; decide +kernel
private theorem t_1041344 : sub13 1041344 := by unfold sub13; decide +kernel
private theorem t_357542 : sub13 357542 := by unfold sub13; decide +kernel
private theorem t_711836 : sub13 711836 := by unfold sub13; decide +kernel
private theorem t_475640 : sub13 475640 := by unfold sub13; decide +kernel
private theorem t_829934 : sub13 829934 := by unfold sub13; decide +kernel
private theorem t_42614 : sub13 42614 := by unfold sub13; decide +kernel
private theorem t_751202 : sub13 751202 := by unfold sub13; decide +kernel
private theorem t_160712 : sub13 160712 := by unfold sub13; decide +kernel
private theorem t_869300 : sub13 869300 := by unfold sub13; decide +kernel
private theorem t_383786 : sub13 383786 := by unfold sub13; decide +kernel
private theorem t_738080 : sub13 738080 := by unfold sub13; decide +kernel
private theorem t_265688 : sub13 265688 := by unfold sub13; decide +kernel
private theorem t_619982 : sub13 619982 := by unfold sub13; decide +kernel
private theorem t_226322 : sub13 226322 := by unfold sub13; decide +kernel
private theorem t_934910 : sub13 934910 := by unfold sub13; decide +kernel
private theorem t_344420 : sub13 344420 := by unfold sub13; decide +kernel
private theorem t_1053008 : sub13 1053008 := by unfold sub13; decide +kernel
private theorem t_64484 : sub13 64484 := by unfold sub13; decide +kernel
private theorem t_418778 : sub13 418778 := by unfold sub13; decide +kernel
private theorem t_182582 : sub13 182582 := by unfold sub13; decide +kernel
private theorem t_536876 : sub13 536876 := by unfold sub13; decide +kernel
private theorem t_458144 : sub13 458144 := by unfold sub13; decide +kernel
private theorem t_812438 : sub13 812438 := by unfold sub13; decide +kernel
private theorem t_576242 : sub13 576242 := by unfold sub13; decide +kernel
private theorem t_930536 : sub13 930536 := by unfold sub13; decide +kernel
private theorem t_549998 : sub13 549998 := by unfold sub13; decide +kernel
private theorem t_904292 : sub13 904292 := by unfold sub13; decide +kernel
private theorem t_668096 : sub13 668096 := by unfold sub13; decide +kernel
private theorem t_1022390 : sub13 1022390 := by unfold sub13; decide +kernel
private theorem t_235070 : sub13 235070 := by unfold sub13; decide +kernel
private theorem t_943658 : sub13 943658 := by unfold sub13; decide +kernel
private theorem t_353168 : sub13 353168 := by unfold sub13; decide +kernel
private theorem t_1061756 : sub13 1061756 := by unfold sub13; decide +kernel
private def R_332 : List ℕ := [332, 354626, 118430, 472724, 393992, 748286, 512090, 866384, 485846, 840140, 603944, 958238, 170918, 879506, 289016, 997604, 162170, 870758, 280268, 988856, 201536, 555830, 319634, 673928, 411488, 765782, 293390, 647684, 96560, 805148, 687050, 1041344, 357542, 711836, 475640, 829934, 42614, 751202, 160712, 869300, 383786, 738080, 265688, 619982, 226322, 934910, 344420, 1053008, 64484, 418778, 182582, 536876, 458144, 812438, 576242, 930536, 549998, 904292, 668096, 1022390, 235070, 943658, 353168, 1061756]
private theorem lift_332 : treeOk (fun r _ => decide (r ∈ R_332)) 6 2187 1458 s7 332 (powTwoMod M 11 332) = true := by unfold R_332; decide +kernel
private theorem all_332 : ∀ r ∈ R_332, sub13 r := (mem_cons_ok t_332 (mem_cons_ok t_354626 (mem_cons_ok t_118430 (mem_cons_ok t_472724 (mem_cons_ok t_393992 (mem_cons_ok t_748286 (mem_cons_ok t_512090 (mem_cons_ok t_866384 (mem_cons_ok t_485846 (mem_cons_ok t_840140 (mem_cons_ok t_603944 (mem_cons_ok t_958238 (mem_cons_ok t_170918 (mem_cons_ok t_879506 (mem_cons_ok t_289016 (mem_cons_ok t_997604 (mem_cons_ok t_162170 (mem_cons_ok t_870758 (mem_cons_ok t_280268 (mem_cons_ok t_988856 (mem_cons_ok t_201536 (mem_cons_ok t_555830 (mem_cons_ok t_319634 (mem_cons_ok t_673928 (mem_cons_ok t_411488 (mem_cons_ok t_765782 (mem_cons_ok t_293390 (mem_cons_ok t_647684 (mem_cons_ok t_96560 (mem_cons_ok t_805148 (mem_cons_ok t_687050 (mem_cons_ok t_1041344 (mem_cons_ok t_357542 (mem_cons_ok t_711836 (mem_cons_ok t_475640 (mem_cons_ok t_829934 (mem_cons_ok t_42614 (mem_cons_ok t_751202 (mem_cons_ok t_160712 (mem_cons_ok t_869300 (mem_cons_ok t_383786 (mem_cons_ok t_738080 (mem_cons_ok t_265688 (mem_cons_ok t_619982 (mem_cons_ok t_226322 (mem_cons_ok t_934910 (mem_cons_ok t_344420 (mem_cons_ok t_1053008 (mem_cons_ok t_64484 (mem_cons_ok t_418778 (mem_cons_ok t_182582 (mem_cons_ok t_536876 (mem_cons_ok t_458144 (mem_cons_ok t_812438 (mem_cons_ok t_576242 (mem_cons_ok t_930536 (mem_cons_ok t_549998 (mem_cons_ok t_904292 (mem_cons_ok t_668096 (mem_cons_ok t_1022390 (mem_cons_ok t_235070 (mem_cons_ok t_943658 (mem_cons_ok t_353168 (mem_cons_ok t_1061756 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_479528 : sub13 479528 := by unfold sub13; decide +kernel
private theorem t_833822 : sub13 833822 := by unfold sub13; decide +kernel
private theorem t_597626 : sub13 597626 := by unfold sub13; decide +kernel
private theorem t_951920 : sub13 951920 := by unfold sub13; decide +kernel
private theorem t_85868 : sub13 85868 := by unfold sub13; decide +kernel
private theorem t_440162 : sub13 440162 := by unfold sub13; decide +kernel
private theorem t_203966 : sub13 203966 := by unfold sub13; decide +kernel
private theorem t_558260 : sub13 558260 := by unfold sub13; decide +kernel
private theorem t_20258 : sub13 20258 := by unfold sub13; decide +kernel
private theorem t_374552 : sub13 374552 := by unfold sub13; decide +kernel
private theorem t_256454 : sub13 256454 := by unfold sub13; decide +kernel
private theorem t_965042 : sub13 965042 := by unfold sub13; decide +kernel
private theorem t_571382 : sub13 571382 := by unfold sub13; decide +kernel
private theorem t_925676 : sub13 925676 := by unfold sub13; decide +kernel
private theorem t_689480 : sub13 689480 := by unfold sub13; decide +kernel
private theorem t_1043774 : sub13 1043774 := by unfold sub13; decide +kernel
private theorem t_11510 : sub13 11510 := by unfold sub13; decide +kernel
private theorem t_365804 : sub13 365804 := by unfold sub13; decide +kernel
private theorem t_247706 : sub13 247706 := by unfold sub13; decide +kernel
private theorem t_956294 : sub13 956294 := by unfold sub13; decide +kernel
private theorem t_405170 : sub13 405170 := by unfold sub13; decide +kernel
private theorem t_759464 : sub13 759464 := by unfold sub13; decide +kernel
private theorem t_287072 : sub13 287072 := by unfold sub13; decide +kernel
private theorem t_641366 : sub13 641366 := by unfold sub13; decide +kernel
private theorem t_378926 : sub13 378926 := by unfold sub13; decide +kernel
private theorem t_733220 : sub13 733220 := by unfold sub13; decide +kernel
private theorem t_497024 : sub13 497024 := by unfold sub13; decide +kernel
private theorem t_851318 : sub13 851318 := by unfold sub13; decide +kernel
private theorem t_63998 : sub13 63998 := by unfold sub13; decide +kernel
private theorem t_772586 : sub13 772586 := by unfold sub13; decide +kernel
private theorem t_182096 : sub13 182096 := by unfold sub13; decide +kernel
private theorem t_890684 : sub13 890684 := by unfold sub13; decide +kernel
private theorem t_21716 : sub13 21716 := by unfold sub13; decide +kernel
private theorem t_376010 : sub13 376010 := by unfold sub13; decide +kernel
private theorem t_139814 : sub13 139814 := by unfold sub13; decide +kernel
private theorem t_494108 : sub13 494108 := by unfold sub13; decide +kernel
private theorem t_415376 : sub13 415376 := by unfold sub13; decide +kernel
private theorem t_769670 : sub13 769670 := by unfold sub13; decide +kernel
private theorem t_533474 : sub13 533474 := by unfold sub13; decide +kernel
private theorem t_887768 : sub13 887768 := by unfold sub13; decide +kernel
private theorem t_507230 : sub13 507230 := by unfold sub13; decide +kernel
private theorem t_861524 : sub13 861524 := by unfold sub13; decide +kernel
private theorem t_625328 : sub13 625328 := by unfold sub13; decide +kernel
private theorem t_979622 : sub13 979622 := by unfold sub13; decide +kernel
private theorem t_192302 : sub13 192302 := by unfold sub13; decide +kernel
private theorem t_900890 : sub13 900890 := by unfold sub13; decide +kernel
private theorem t_310400 : sub13 310400 := by unfold sub13; decide +kernel
private theorem t_1018988 : sub13 1018988 := by unfold sub13; decide +kernel
private theorem t_183554 : sub13 183554 := by unfold sub13; decide +kernel
private theorem t_892142 : sub13 892142 := by unfold sub13; decide +kernel
private theorem t_301652 : sub13 301652 := by unfold sub13; decide +kernel
private theorem t_1010240 : sub13 1010240 := by unfold sub13; decide +kernel
private theorem t_222920 : sub13 222920 := by unfold sub13; decide +kernel
private theorem t_577214 : sub13 577214 := by unfold sub13; decide +kernel
private theorem t_341018 : sub13 341018 := by unfold sub13; decide +kernel
private theorem t_695312 : sub13 695312 := by unfold sub13; decide +kernel
private theorem t_432872 : sub13 432872 := by unfold sub13; decide +kernel
private theorem t_787166 : sub13 787166 := by unfold sub13; decide +kernel
private theorem t_314774 : sub13 314774 := by unfold sub13; decide +kernel
private theorem t_669068 : sub13 669068 := by unfold sub13; decide +kernel
private theorem t_117944 : sub13 117944 := by unfold sub13; decide +kernel
private theorem t_826532 : sub13 826532 := by unfold sub13; decide +kernel
private theorem t_708434 : sub13 708434 := by unfold sub13; decide +kernel
private theorem t_1062728 : sub13 1062728 := by unfold sub13; decide +kernel
private def R_1304 : List ℕ := [479528, 833822, 597626, 951920, 85868, 440162, 203966, 558260, 20258, 374552, 256454, 965042, 571382, 925676, 689480, 1043774, 11510, 365804, 247706, 956294, 405170, 759464, 287072, 641366, 378926, 733220, 497024, 851318, 63998, 772586, 182096, 890684, 21716, 376010, 139814, 494108, 415376, 769670, 533474, 887768, 507230, 861524, 625328, 979622, 192302, 900890, 310400, 1018988, 183554, 892142, 301652, 1010240, 222920, 577214, 341018, 695312, 432872, 787166, 314774, 669068, 117944, 826532, 708434, 1062728]
private theorem lift_1304 : treeOk (fun r _ => decide (r ∈ R_1304)) 6 2187 1458 s7 1304 (powTwoMod M 11 1304) = true := by unfold R_1304; decide +kernel
private theorem all_1304 : ∀ r ∈ R_1304, sub13 r := (mem_cons_ok t_479528 (mem_cons_ok t_833822 (mem_cons_ok t_597626 (mem_cons_ok t_951920 (mem_cons_ok t_85868 (mem_cons_ok t_440162 (mem_cons_ok t_203966 (mem_cons_ok t_558260 (mem_cons_ok t_20258 (mem_cons_ok t_374552 (mem_cons_ok t_256454 (mem_cons_ok t_965042 (mem_cons_ok t_571382 (mem_cons_ok t_925676 (mem_cons_ok t_689480 (mem_cons_ok t_1043774 (mem_cons_ok t_11510 (mem_cons_ok t_365804 (mem_cons_ok t_247706 (mem_cons_ok t_956294 (mem_cons_ok t_405170 (mem_cons_ok t_759464 (mem_cons_ok t_287072 (mem_cons_ok t_641366 (mem_cons_ok t_378926 (mem_cons_ok t_733220 (mem_cons_ok t_497024 (mem_cons_ok t_851318 (mem_cons_ok t_63998 (mem_cons_ok t_772586 (mem_cons_ok t_182096 (mem_cons_ok t_890684 (mem_cons_ok t_21716 (mem_cons_ok t_376010 (mem_cons_ok t_139814 (mem_cons_ok t_494108 (mem_cons_ok t_415376 (mem_cons_ok t_769670 (mem_cons_ok t_533474 (mem_cons_ok t_887768 (mem_cons_ok t_507230 (mem_cons_ok t_861524 (mem_cons_ok t_625328 (mem_cons_ok t_979622 (mem_cons_ok t_192302 (mem_cons_ok t_900890 (mem_cons_ok t_310400 (mem_cons_ok t_1018988 (mem_cons_ok t_183554 (mem_cons_ok t_892142 (mem_cons_ok t_301652 (mem_cons_ok t_1010240 (mem_cons_ok t_222920 (mem_cons_ok t_577214 (mem_cons_ok t_341018 (mem_cons_ok t_695312 (mem_cons_ok t_432872 (mem_cons_ok t_787166 (mem_cons_ok t_314774 (mem_cons_ok t_669068 (mem_cons_ok t_117944 (mem_cons_ok t_826532 (mem_cons_ok t_708434 (mem_cons_ok t_1062728 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_119576 : sub13 119576 := by unfold sub13; decide +kernel
private theorem t_828164 : sub13 828164 := by unfold sub13; decide +kernel
private theorem t_237674 : sub13 237674 := by unfold sub13; decide +kernel
private theorem t_946262 : sub13 946262 := by unfold sub13; decide +kernel
private theorem t_513236 : sub13 513236 := by unfold sub13; decide +kernel
private theorem t_867530 : sub13 867530 := by unfold sub13; decide +kernel
private theorem t_631334 : sub13 631334 := by unfold sub13; decide +kernel
private theorem t_985628 : sub13 985628 := by unfold sub13; decide +kernel
private theorem t_14600 : sub13 14600 := by unfold sub13; decide +kernel
private theorem t_723188 : sub13 723188 := by unfold sub13; decide +kernel
private theorem t_132698 : sub13 132698 := by unfold sub13; decide +kernel
private theorem t_841286 : sub13 841286 := by unfold sub13; decide +kernel
private theorem t_408260 : sub13 408260 := by unfold sub13; decide +kernel
private theorem t_762554 : sub13 762554 := by unfold sub13; decide +kernel
private theorem t_526358 : sub13 526358 := by unfold sub13; decide +kernel
private theorem t_880652 : sub13 880652 := by unfold sub13; decide +kernel
private theorem t_49592 : sub13 49592 := by unfold sub13; decide +kernel
private theorem t_403886 : sub13 403886 := by unfold sub13; decide +kernel
private theorem t_167690 : sub13 167690 := by unfold sub13; decide +kernel
private theorem t_521984 : sub13 521984 := by unfold sub13; decide +kernel
private theorem t_88958 : sub13 88958 := by unfold sub13; decide +kernel
private theorem t_797546 : sub13 797546 := by unfold sub13; decide +kernel
private theorem t_207056 : sub13 207056 := by unfold sub13; decide +kernel
private theorem t_915644 : sub13 915644 := by unfold sub13; decide +kernel
private theorem t_154568 : sub13 154568 := by unfold sub13; decide +kernel
private theorem t_508862 : sub13 508862 := by unfold sub13; decide +kernel
private theorem t_272666 : sub13 272666 := by unfold sub13; decide +kernel
private theorem t_626960 : sub13 626960 := by unfold sub13; decide +kernel
private theorem t_193934 : sub13 193934 := by unfold sub13; decide +kernel
private theorem t_902522 : sub13 902522 := by unfold sub13; decide +kernel
private theorem t_312032 : sub13 312032 := by unfold sub13; decide +kernel
private theorem t_1020620 : sub13 1020620 := by unfold sub13; decide +kernel
private theorem t_357230 : sub13 357230 := by unfold sub13; decide +kernel
private theorem t_711524 : sub13 711524 := by unfold sub13; decide +kernel
private theorem t_239132 : sub13 239132 := by unfold sub13; decide +kernel
private theorem t_593426 : sub13 593426 := by unfold sub13; decide +kernel
private theorem t_42302 : sub13 42302 := by unfold sub13; decide +kernel
private theorem t_396596 : sub13 396596 := by unfold sub13; decide +kernel
private theorem t_278498 : sub13 278498 := by unfold sub13; decide +kernel
private theorem t_987086 : sub13 987086 := by unfold sub13; decide +kernel
private theorem t_29180 : sub13 29180 := by unfold sub13; decide +kernel
private theorem t_383474 : sub13 383474 := by unfold sub13; decide +kernel
private theorem t_147278 : sub13 147278 := by unfold sub13; decide +kernel
private theorem t_501572 : sub13 501572 := by unfold sub13; decide +kernel
private theorem t_462206 : sub13 462206 := by unfold sub13; decide +kernel
private theorem t_816500 : sub13 816500 := by unfold sub13; decide +kernel
private theorem t_344108 : sub13 344108 := by unfold sub13; decide +kernel
private theorem t_698402 : sub13 698402 := by unfold sub13; decide +kernel
private theorem t_24806 : sub13 24806 := by unfold sub13; decide +kernel
private theorem t_733394 : sub13 733394 := by unfold sub13; decide +kernel
private theorem t_142904 : sub13 142904 := by unfold sub13; decide +kernel
private theorem t_851492 : sub13 851492 := by unfold sub13; decide +kernel
private theorem t_418466 : sub13 418466 := by unfold sub13; decide +kernel
private theorem t_772760 : sub13 772760 := by unfold sub13; decide +kernel
private theorem t_536564 : sub13 536564 := by unfold sub13; decide +kernel
private theorem t_890858 : sub13 890858 := by unfold sub13; decide +kernel
private theorem t_37928 : sub13 37928 := by unfold sub13; decide +kernel
private theorem t_746516 : sub13 746516 := by unfold sub13; decide +kernel
private theorem t_628418 : sub13 628418 := by unfold sub13; decide +kernel
private theorem t_982712 : sub13 982712 := by unfold sub13; decide +kernel
private theorem t_431588 : sub13 431588 := by unfold sub13; decide +kernel
private theorem t_785882 : sub13 785882 := by unfold sub13; decide +kernel
private theorem t_313490 : sub13 313490 := by unfold sub13; decide +kernel
private theorem t_667784 : sub13 667784 := by unfold sub13; decide +kernel
private def R_20 : List ℕ := [119576, 828164, 237674, 946262, 513236, 867530, 631334, 985628, 14600, 723188, 132698, 841286, 408260, 762554, 526358, 880652, 49592, 403886, 167690, 521984, 88958, 797546, 207056, 915644, 154568, 508862, 272666, 626960, 193934, 902522, 312032, 1020620, 357230, 711524, 239132, 593426, 42302, 396596, 278498, 987086, 29180, 383474, 147278, 501572, 462206, 816500, 344108, 698402, 24806, 733394, 142904, 851492, 418466, 772760, 536564, 890858, 37928, 746516, 628418, 982712, 431588, 785882, 313490, 667784]
private theorem lift_20 : treeOk (fun r _ => decide (r ∈ R_20)) 6 2187 1458 s7 20 (powTwoMod M 11 20) = true := by unfold R_20; decide +kernel
private theorem all_20 : ∀ r ∈ R_20, sub13 r := (mem_cons_ok t_119576 (mem_cons_ok t_828164 (mem_cons_ok t_237674 (mem_cons_ok t_946262 (mem_cons_ok t_513236 (mem_cons_ok t_867530 (mem_cons_ok t_631334 (mem_cons_ok t_985628 (mem_cons_ok t_14600 (mem_cons_ok t_723188 (mem_cons_ok t_132698 (mem_cons_ok t_841286 (mem_cons_ok t_408260 (mem_cons_ok t_762554 (mem_cons_ok t_526358 (mem_cons_ok t_880652 (mem_cons_ok t_49592 (mem_cons_ok t_403886 (mem_cons_ok t_167690 (mem_cons_ok t_521984 (mem_cons_ok t_88958 (mem_cons_ok t_797546 (mem_cons_ok t_207056 (mem_cons_ok t_915644 (mem_cons_ok t_154568 (mem_cons_ok t_508862 (mem_cons_ok t_272666 (mem_cons_ok t_626960 (mem_cons_ok t_193934 (mem_cons_ok t_902522 (mem_cons_ok t_312032 (mem_cons_ok t_1020620 (mem_cons_ok t_357230 (mem_cons_ok t_711524 (mem_cons_ok t_239132 (mem_cons_ok t_593426 (mem_cons_ok t_42302 (mem_cons_ok t_396596 (mem_cons_ok t_278498 (mem_cons_ok t_987086 (mem_cons_ok t_29180 (mem_cons_ok t_383474 (mem_cons_ok t_147278 (mem_cons_ok t_501572 (mem_cons_ok t_462206 (mem_cons_ok t_816500 (mem_cons_ok t_344108 (mem_cons_ok t_698402 (mem_cons_ok t_24806 (mem_cons_ok t_733394 (mem_cons_ok t_142904 (mem_cons_ok t_851492 (mem_cons_ok t_418466 (mem_cons_ok t_772760 (mem_cons_ok t_536564 (mem_cons_ok t_890858 (mem_cons_ok t_37928 (mem_cons_ok t_746516 (mem_cons_ok t_628418 (mem_cons_ok t_982712 (mem_cons_ok t_431588 (mem_cons_ok t_785882 (mem_cons_ok t_313490 (mem_cons_ok t_667784 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_992 : sub13 992 := by unfold sub13; decide +kernel
private theorem t_709580 : sub13 709580 := by unfold sub13; decide +kernel
private theorem t_119090 : sub13 119090 := by unfold sub13; decide +kernel
private theorem t_827678 : sub13 827678 := by unfold sub13; decide +kernel
private theorem t_79724 : sub13 79724 := by unfold sub13; decide +kernel
private theorem t_434018 : sub13 434018 := by unfold sub13; decide +kernel
private theorem t_315920 : sub13 315920 := by unfold sub13; decide +kernel
private theorem t_1024508 : sub13 1024508 := by unfold sub13; decide +kernel
private theorem t_14114 : sub13 14114 := by unfold sub13; decide +kernel
private theorem t_722702 : sub13 722702 := by unfold sub13; decide +kernel
private theorem t_604604 : sub13 604604 := by unfold sub13; decide +kernel
private theorem t_958898 : sub13 958898 := by unfold sub13; decide +kernel
private theorem t_210944 : sub13 210944 := by unfold sub13; decide +kernel
private theorem t_919532 : sub13 919532 := by unfold sub13; decide +kernel
private theorem t_329042 : sub13 329042 := by unfold sub13; decide +kernel
private theorem t_1037630 : sub13 1037630 := by unfold sub13; decide +kernel
private theorem t_44732 : sub13 44732 := by unfold sub13; decide +kernel
private theorem t_753320 : sub13 753320 := by unfold sub13; decide +kernel
private theorem t_635222 : sub13 635222 := by unfold sub13; decide +kernel
private theorem t_989516 : sub13 989516 := by unfold sub13; decide +kernel
private theorem t_438392 : sub13 438392 := by unfold sub13; decide +kernel
private theorem t_792686 : sub13 792686 := by unfold sub13; decide +kernel
private theorem t_320294 : sub13 320294 := by unfold sub13; decide +kernel
private theorem t_674588 : sub13 674588 := by unfold sub13; decide +kernel
private theorem t_530246 : sub13 530246 := by unfold sub13; decide +kernel
private theorem t_884540 : sub13 884540 := by unfold sub13; decide +kernel
private theorem t_648344 : sub13 648344 := by unfold sub13; decide +kernel
private theorem t_1002638 : sub13 1002638 := by unfold sub13; decide +kernel
private theorem t_215318 : sub13 215318 := by unfold sub13; decide +kernel
private theorem t_569612 : sub13 569612 := by unfold sub13; decide +kernel
private theorem t_333416 : sub13 333416 := by unfold sub13; decide +kernel
private theorem t_687710 : sub13 687710 := by unfold sub13; decide +kernel
private theorem t_120548 : sub13 120548 := by unfold sub13; decide +kernel
private theorem t_474842 : sub13 474842 := by unfold sub13; decide +kernel
private theorem t_238646 : sub13 238646 := by unfold sub13; decide +kernel
private theorem t_592940 : sub13 592940 := by unfold sub13; decide +kernel
private theorem t_435476 : sub13 435476 := by unfold sub13; decide +kernel
private theorem t_789770 : sub13 789770 := by unfold sub13; decide +kernel
private theorem t_553574 : sub13 553574 := by unfold sub13; decide +kernel
private theorem t_907868 : sub13 907868 := by unfold sub13; decide +kernel
private theorem t_540452 : sub13 540452 := by unfold sub13; decide +kernel
private theorem t_894746 : sub13 894746 := by unfold sub13; decide +kernel
private theorem t_658550 : sub13 658550 := by unfold sub13; decide +kernel
private theorem t_1012844 : sub13 1012844 := by unfold sub13; decide +kernel
private theorem t_225524 : sub13 225524 := by unfold sub13; decide +kernel
private theorem t_579818 : sub13 579818 := by unfold sub13; decide +kernel
private theorem t_343622 : sub13 343622 := by unfold sub13; decide +kernel
private theorem t_697916 : sub13 697916 := by unfold sub13; decide +kernel
private theorem t_46190 : sub13 46190 := by unfold sub13; decide +kernel
private theorem t_400484 : sub13 400484 := by unfold sub13; decide +kernel
private theorem t_164288 : sub13 164288 := by unfold sub13; decide +kernel
private theorem t_518582 : sub13 518582 := by unfold sub13; decide +kernel
private theorem t_85556 : sub13 85556 := by unfold sub13; decide +kernel
private theorem t_794144 : sub13 794144 := by unfold sub13; decide +kernel
private theorem t_203654 : sub13 203654 := by unfold sub13; decide +kernel
private theorem t_912242 : sub13 912242 := by unfold sub13; decide +kernel
private theorem t_151166 : sub13 151166 := by unfold sub13; decide +kernel
private theorem t_505460 : sub13 505460 := by unfold sub13; decide +kernel
private theorem t_269264 : sub13 269264 := by unfold sub13; decide +kernel
private theorem t_623558 : sub13 623558 := by unfold sub13; decide +kernel
private theorem t_190532 : sub13 190532 := by unfold sub13; decide +kernel
private theorem t_899120 : sub13 899120 := by unfold sub13; decide +kernel
private theorem t_308630 : sub13 308630 := by unfold sub13; decide +kernel
private theorem t_1017218 : sub13 1017218 := by unfold sub13; decide +kernel
private def R_992 : List ℕ := [992, 709580, 119090, 827678, 79724, 434018, 315920, 1024508, 14114, 722702, 604604, 958898, 210944, 919532, 329042, 1037630, 44732, 753320, 635222, 989516, 438392, 792686, 320294, 674588, 530246, 884540, 648344, 1002638, 215318, 569612, 333416, 687710, 120548, 474842, 238646, 592940, 435476, 789770, 553574, 907868, 540452, 894746, 658550, 1012844, 225524, 579818, 343622, 697916, 46190, 400484, 164288, 518582, 85556, 794144, 203654, 912242, 151166, 505460, 269264, 623558, 190532, 899120, 308630, 1017218]
private theorem lift_992 : treeOk (fun r _ => decide (r ∈ R_992)) 6 2187 1458 s7 992 (powTwoMod M 11 992) = true := by unfold R_992; decide +kernel
private theorem all_992 : ∀ r ∈ R_992, sub13 r := (mem_cons_ok t_992 (mem_cons_ok t_709580 (mem_cons_ok t_119090 (mem_cons_ok t_827678 (mem_cons_ok t_79724 (mem_cons_ok t_434018 (mem_cons_ok t_315920 (mem_cons_ok t_1024508 (mem_cons_ok t_14114 (mem_cons_ok t_722702 (mem_cons_ok t_604604 (mem_cons_ok t_958898 (mem_cons_ok t_210944 (mem_cons_ok t_919532 (mem_cons_ok t_329042 (mem_cons_ok t_1037630 (mem_cons_ok t_44732 (mem_cons_ok t_753320 (mem_cons_ok t_635222 (mem_cons_ok t_989516 (mem_cons_ok t_438392 (mem_cons_ok t_792686 (mem_cons_ok t_320294 (mem_cons_ok t_674588 (mem_cons_ok t_530246 (mem_cons_ok t_884540 (mem_cons_ok t_648344 (mem_cons_ok t_1002638 (mem_cons_ok t_215318 (mem_cons_ok t_569612 (mem_cons_ok t_333416 (mem_cons_ok t_687710 (mem_cons_ok t_120548 (mem_cons_ok t_474842 (mem_cons_ok t_238646 (mem_cons_ok t_592940 (mem_cons_ok t_435476 (mem_cons_ok t_789770 (mem_cons_ok t_553574 (mem_cons_ok t_907868 (mem_cons_ok t_540452 (mem_cons_ok t_894746 (mem_cons_ok t_658550 (mem_cons_ok t_1012844 (mem_cons_ok t_225524 (mem_cons_ok t_579818 (mem_cons_ok t_343622 (mem_cons_ok t_697916 (mem_cons_ok t_46190 (mem_cons_ok t_400484 (mem_cons_ok t_164288 (mem_cons_ok t_518582 (mem_cons_ok t_85556 (mem_cons_ok t_794144 (mem_cons_ok t_203654 (mem_cons_ok t_912242 (mem_cons_ok t_151166 (mem_cons_ok t_505460 (mem_cons_ok t_269264 (mem_cons_ok t_623558 (mem_cons_ok t_190532 (mem_cons_ok t_899120 (mem_cons_ok t_308630 (mem_cons_ok t_1017218 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_54776 : sub13 54776 := by unfold sub13; decide +kernel
private theorem t_409070 : sub13 409070 := by unfold sub13; decide +kernel
private theorem t_172874 : sub13 172874 := by unfold sub13; decide +kernel
private theorem t_527168 : sub13 527168 := by unfold sub13; decide +kernel
private theorem t_94142 : sub13 94142 := by unfold sub13; decide +kernel
private theorem t_802730 : sub13 802730 := by unfold sub13; decide +kernel
private theorem t_212240 : sub13 212240 := by unfold sub13; decide +kernel
private theorem t_920828 : sub13 920828 := by unfold sub13; decide +kernel
private theorem t_67898 : sub13 67898 := by unfold sub13; decide +kernel
private theorem t_422192 : sub13 422192 := by unfold sub13; decide +kernel
private theorem t_304094 : sub13 304094 := by unfold sub13; decide +kernel
private theorem t_1012682 : sub13 1012682 := by unfold sub13; decide +kernel
private theorem t_107264 : sub13 107264 := by unfold sub13; decide +kernel
private theorem t_815852 : sub13 815852 := by unfold sub13; decide +kernel
private theorem t_697754 : sub13 697754 := by unfold sub13; decide +kernel
private theorem t_1052048 : sub13 1052048 := by unfold sub13; decide +kernel
private theorem t_19784 : sub13 19784 := by unfold sub13; decide +kernel
private theorem t_728372 : sub13 728372 := by unfold sub13; decide +kernel
private theorem t_137882 : sub13 137882 := by unfold sub13; decide +kernel
private theorem t_846470 : sub13 846470 := by unfold sub13; decide +kernel
private theorem t_413444 : sub13 413444 := by unfold sub13; decide +kernel
private theorem t_767738 : sub13 767738 := by unfold sub13; decide +kernel
private theorem t_531542 : sub13 531542 := by unfold sub13; decide +kernel
private theorem t_885836 : sub13 885836 := by unfold sub13; decide +kernel
private theorem t_32906 : sub13 32906 := by unfold sub13; decide +kernel
private theorem t_741494 : sub13 741494 := by unfold sub13; decide +kernel
private theorem t_623396 : sub13 623396 := by unfold sub13; decide +kernel
private theorem t_977690 : sub13 977690 := by unfold sub13; decide +kernel
private theorem t_426566 : sub13 426566 := by unfold sub13; decide +kernel
private theorem t_780860 : sub13 780860 := by unfold sub13; decide +kernel
private theorem t_308468 : sub13 308468 := by unfold sub13; decide +kernel
private theorem t_662762 : sub13 662762 := by unfold sub13; decide +kernel
private theorem t_43112 : sub13 43112 := by unfold sub13; decide +kernel
private theorem t_397406 : sub13 397406 := by unfold sub13; decide +kernel
private theorem t_279308 : sub13 279308 := by unfold sub13; decide +kernel
private theorem t_987896 : sub13 987896 := by unfold sub13; decide +kernel
private theorem t_82478 : sub13 82478 := by unfold sub13; decide +kernel
private theorem t_791066 : sub13 791066 := by unfold sub13; decide +kernel
private theorem t_672968 : sub13 672968 := by unfold sub13; decide +kernel
private theorem t_1027262 : sub13 1027262 := by unfold sub13; decide +kernel
private theorem t_174332 : sub13 174332 := by unfold sub13; decide +kernel
private theorem t_882920 : sub13 882920 := by unfold sub13; decide +kernel
private theorem t_292430 : sub13 292430 := by unfold sub13; decide +kernel
private theorem t_1001018 : sub13 1001018 := by unfold sub13; decide +kernel
private theorem t_567992 : sub13 567992 := by unfold sub13; decide +kernel
private theorem t_922286 : sub13 922286 := by unfold sub13; decide +kernel
private theorem t_686090 : sub13 686090 := by unfold sub13; decide +kernel
private theorem t_1040384 : sub13 1040384 := by unfold sub13; decide +kernel
private theorem t_8120 : sub13 8120 := by unfold sub13; decide +kernel
private theorem t_716708 : sub13 716708 := by unfold sub13; decide +kernel
private theorem t_598610 : sub13 598610 := by unfold sub13; decide +kernel
private theorem t_952904 : sub13 952904 := by unfold sub13; decide +kernel
private theorem t_401780 : sub13 401780 := by unfold sub13; decide +kernel
private theorem t_756074 : sub13 756074 := by unfold sub13; decide +kernel
private theorem t_283682 : sub13 283682 := by unfold sub13; decide +kernel
private theorem t_637976 : sub13 637976 := by unfold sub13; decide +kernel
private theorem t_493634 : sub13 493634 := by unfold sub13; decide +kernel
private theorem t_847928 : sub13 847928 := by unfold sub13; decide +kernel
private theorem t_611732 : sub13 611732 := by unfold sub13; decide +kernel
private theorem t_966026 : sub13 966026 := by unfold sub13; decide +kernel
private theorem t_178706 : sub13 178706 := by unfold sub13; decide +kernel
private theorem t_533000 : sub13 533000 := by unfold sub13; decide +kernel
private theorem t_296804 : sub13 296804 := by unfold sub13; decide +kernel
private theorem t_651098 : sub13 651098 := by unfold sub13; decide +kernel
private def R_830 : List ℕ := [54776, 409070, 172874, 527168, 94142, 802730, 212240, 920828, 67898, 422192, 304094, 1012682, 107264, 815852, 697754, 1052048, 19784, 728372, 137882, 846470, 413444, 767738, 531542, 885836, 32906, 741494, 623396, 977690, 426566, 780860, 308468, 662762, 43112, 397406, 279308, 987896, 82478, 791066, 672968, 1027262, 174332, 882920, 292430, 1001018, 567992, 922286, 686090, 1040384, 8120, 716708, 598610, 952904, 401780, 756074, 283682, 637976, 493634, 847928, 611732, 966026, 178706, 533000, 296804, 651098]
private theorem lift_830 : treeOk (fun r _ => decide (r ∈ R_830)) 6 2187 1458 s7 830 (powTwoMod M 11 830) = true := by unfold R_830; decide +kernel
private theorem all_830 : ∀ r ∈ R_830, sub13 r := (mem_cons_ok t_54776 (mem_cons_ok t_409070 (mem_cons_ok t_172874 (mem_cons_ok t_527168 (mem_cons_ok t_94142 (mem_cons_ok t_802730 (mem_cons_ok t_212240 (mem_cons_ok t_920828 (mem_cons_ok t_67898 (mem_cons_ok t_422192 (mem_cons_ok t_304094 (mem_cons_ok t_1012682 (mem_cons_ok t_107264 (mem_cons_ok t_815852 (mem_cons_ok t_697754 (mem_cons_ok t_1052048 (mem_cons_ok t_19784 (mem_cons_ok t_728372 (mem_cons_ok t_137882 (mem_cons_ok t_846470 (mem_cons_ok t_413444 (mem_cons_ok t_767738 (mem_cons_ok t_531542 (mem_cons_ok t_885836 (mem_cons_ok t_32906 (mem_cons_ok t_741494 (mem_cons_ok t_623396 (mem_cons_ok t_977690 (mem_cons_ok t_426566 (mem_cons_ok t_780860 (mem_cons_ok t_308468 (mem_cons_ok t_662762 (mem_cons_ok t_43112 (mem_cons_ok t_397406 (mem_cons_ok t_279308 (mem_cons_ok t_987896 (mem_cons_ok t_82478 (mem_cons_ok t_791066 (mem_cons_ok t_672968 (mem_cons_ok t_1027262 (mem_cons_ok t_174332 (mem_cons_ok t_882920 (mem_cons_ok t_292430 (mem_cons_ok t_1001018 (mem_cons_ok t_567992 (mem_cons_ok t_922286 (mem_cons_ok t_686090 (mem_cons_ok t_1040384 (mem_cons_ok t_8120 (mem_cons_ok t_716708 (mem_cons_ok t_598610 (mem_cons_ok t_952904 (mem_cons_ok t_401780 (mem_cons_ok t_756074 (mem_cons_ok t_283682 (mem_cons_ok t_637976 (mem_cons_ok t_493634 (mem_cons_ok t_847928 (mem_cons_ok t_611732 (mem_cons_ok t_966026 (mem_cons_ok t_178706 (mem_cons_ok t_533000 (mem_cons_ok t_296804 (mem_cons_ok t_651098 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_370190 : sub13 370190 := by unfold sub13; decide +kernel
private theorem t_724484 : sub13 724484 := by unfold sub13; decide +kernel
private theorem t_488288 : sub13 488288 := by unfold sub13; decide +kernel
private theorem t_842582 : sub13 842582 := by unfold sub13; decide +kernel
private theorem t_94628 : sub13 94628 := by unfold sub13; decide +kernel
private theorem t_803216 : sub13 803216 := by unfold sub13; decide +kernel
private theorem t_685118 : sub13 685118 := by unfold sub13; decide +kernel
private theorem t_1039412 : sub13 1039412 := by unfold sub13; decide +kernel
private theorem t_383312 : sub13 383312 := by unfold sub13; decide +kernel
private theorem t_737606 : sub13 737606 := by unfold sub13; decide +kernel
private theorem t_265214 : sub13 265214 := by unfold sub13; decide +kernel
private theorem t_619508 : sub13 619508 := by unfold sub13; decide +kernel
private theorem t_580142 : sub13 580142 := by unfold sub13; decide +kernel
private theorem t_934436 : sub13 934436 := by unfold sub13; decide +kernel
private theorem t_698240 : sub13 698240 := by unfold sub13; decide +kernel
private theorem t_1052534 : sub13 1052534 := by unfold sub13; decide +kernel
private theorem t_11522 : sub13 11522 := by unfold sub13; decide +kernel
private theorem t_365816 : sub13 365816 := by unfold sub13; decide +kernel
private theorem t_129620 : sub13 129620 := by unfold sub13; decide +kernel
private theorem t_483914 : sub13 483914 := by unfold sub13; decide +kernel
private theorem t_50888 : sub13 50888 := by unfold sub13; decide +kernel
private theorem t_759476 : sub13 759476 := by unfold sub13; decide +kernel
private theorem t_168986 : sub13 168986 := by unfold sub13; decide +kernel
private theorem t_877574 : sub13 877574 := by unfold sub13; decide +kernel
private theorem t_24644 : sub13 24644 := by unfold sub13; decide +kernel
private theorem t_378938 : sub13 378938 := by unfold sub13; decide +kernel
private theorem t_260840 : sub13 260840 := by unfold sub13; decide +kernel
private theorem t_969428 : sub13 969428 := by unfold sub13; decide +kernel
private theorem t_64010 : sub13 64010 := by unfold sub13; decide +kernel
private theorem t_772598 : sub13 772598 := by unfold sub13; decide +kernel
private theorem t_654500 : sub13 654500 := by unfold sub13; decide +kernel
private theorem t_1008794 : sub13 1008794 := by unfold sub13; decide +kernel
private theorem t_358526 : sub13 358526 := by unfold sub13; decide +kernel
private theorem t_712820 : sub13 712820 := by unfold sub13; decide +kernel
private theorem t_240428 : sub13 240428 := by unfold sub13; decide +kernel
private theorem t_594722 : sub13 594722 := by unfold sub13; decide +kernel
private theorem t_555356 : sub13 555356 := by unfold sub13; decide +kernel
private theorem t_909650 : sub13 909650 := by unfold sub13; decide +kernel
private theorem t_673454 : sub13 673454 := by unfold sub13; decide +kernel
private theorem t_1027748 : sub13 1027748 := by unfold sub13; decide +kernel
private theorem t_135452 : sub13 135452 := by unfold sub13; decide +kernel
private theorem t_489746 : sub13 489746 := by unfold sub13; decide +kernel
private theorem t_253550 : sub13 253550 := by unfold sub13; decide +kernel
private theorem t_607844 : sub13 607844 := by unfold sub13; decide +kernel
private theorem t_450380 : sub13 450380 := by unfold sub13; decide +kernel
private theorem t_804674 : sub13 804674 := by unfold sub13; decide +kernel
private theorem t_568478 : sub13 568478 := by unfold sub13; decide +kernel
private theorem t_922772 : sub13 922772 := by unfold sub13; decide +kernel
private theorem t_131078 : sub13 131078 := by unfold sub13; decide +kernel
private theorem t_839666 : sub13 839666 := by unfold sub13; decide +kernel
private theorem t_249176 : sub13 249176 := by unfold sub13; decide +kernel
private theorem t_957764 : sub13 957764 := by unfold sub13; decide +kernel
private theorem t_524738 : sub13 524738 := by unfold sub13; decide +kernel
private theorem t_879032 : sub13 879032 := by unfold sub13; decide +kernel
private theorem t_642836 : sub13 642836 := by unfold sub13; decide +kernel
private theorem t_997130 : sub13 997130 := by unfold sub13; decide +kernel
private theorem t_39224 : sub13 39224 := by unfold sub13; decide +kernel
private theorem t_747812 : sub13 747812 := by unfold sub13; decide +kernel
private theorem t_629714 : sub13 629714 := by unfold sub13; decide +kernel
private theorem t_984008 : sub13 984008 := by unfold sub13; decide +kernel
private theorem t_236054 : sub13 236054 := by unfold sub13; decide +kernel
private theorem t_944642 : sub13 944642 := by unfold sub13; decide +kernel
private theorem t_354152 : sub13 354152 := by unfold sub13; decide +kernel
private theorem t_1062740 : sub13 1062740 := by unfold sub13; decide +kernel
private def R_1316 : List ℕ := [370190, 724484, 488288, 842582, 94628, 803216, 685118, 1039412, 383312, 737606, 265214, 619508, 580142, 934436, 698240, 1052534, 11522, 365816, 129620, 483914, 50888, 759476, 168986, 877574, 24644, 378938, 260840, 969428, 64010, 772598, 654500, 1008794, 358526, 712820, 240428, 594722, 555356, 909650, 673454, 1027748, 135452, 489746, 253550, 607844, 450380, 804674, 568478, 922772, 131078, 839666, 249176, 957764, 524738, 879032, 642836, 997130, 39224, 747812, 629714, 984008, 236054, 944642, 354152, 1062740]
private theorem lift_1316 : treeOk (fun r _ => decide (r ∈ R_1316)) 6 2187 1458 s7 1316 (powTwoMod M 11 1316) = true := by unfold R_1316; decide +kernel
private theorem all_1316 : ∀ r ∈ R_1316, sub13 r := (mem_cons_ok t_370190 (mem_cons_ok t_724484 (mem_cons_ok t_488288 (mem_cons_ok t_842582 (mem_cons_ok t_94628 (mem_cons_ok t_803216 (mem_cons_ok t_685118 (mem_cons_ok t_1039412 (mem_cons_ok t_383312 (mem_cons_ok t_737606 (mem_cons_ok t_265214 (mem_cons_ok t_619508 (mem_cons_ok t_580142 (mem_cons_ok t_934436 (mem_cons_ok t_698240 (mem_cons_ok t_1052534 (mem_cons_ok t_11522 (mem_cons_ok t_365816 (mem_cons_ok t_129620 (mem_cons_ok t_483914 (mem_cons_ok t_50888 (mem_cons_ok t_759476 (mem_cons_ok t_168986 (mem_cons_ok t_877574 (mem_cons_ok t_24644 (mem_cons_ok t_378938 (mem_cons_ok t_260840 (mem_cons_ok t_969428 (mem_cons_ok t_64010 (mem_cons_ok t_772598 (mem_cons_ok t_654500 (mem_cons_ok t_1008794 (mem_cons_ok t_358526 (mem_cons_ok t_712820 (mem_cons_ok t_240428 (mem_cons_ok t_594722 (mem_cons_ok t_555356 (mem_cons_ok t_909650 (mem_cons_ok t_673454 (mem_cons_ok t_1027748 (mem_cons_ok t_135452 (mem_cons_ok t_489746 (mem_cons_ok t_253550 (mem_cons_ok t_607844 (mem_cons_ok t_450380 (mem_cons_ok t_804674 (mem_cons_ok t_568478 (mem_cons_ok t_922772 (mem_cons_ok t_131078 (mem_cons_ok t_839666 (mem_cons_ok t_249176 (mem_cons_ok t_957764 (mem_cons_ok t_524738 (mem_cons_ok t_879032 (mem_cons_ok t_642836 (mem_cons_ok t_997130 (mem_cons_ok t_39224 (mem_cons_ok t_747812 (mem_cons_ok t_629714 (mem_cons_ok t_984008 (mem_cons_ok t_236054 (mem_cons_ok t_944642 (mem_cons_ok t_354152 (mem_cons_ok t_1062740 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_39390 : sub13 39390 := by unfold sub13; decide +kernel
private theorem t_747978 : sub13 747978 := by unfold sub13; decide +kernel
private theorem t_275586 : sub13 275586 := by unfold sub13; decide +kernel
private theorem t_629880 : sub13 629880 := by unfold sub13; decide +kernel
private theorem t_78756 : sub13 78756 := by unfold sub13; decide +kernel
private theorem t_787344 : sub13 787344 := by unfold sub13; decide +kernel
private theorem t_196854 : sub13 196854 := by unfold sub13; decide +kernel
private theorem t_551148 : sub13 551148 := by unfold sub13; decide +kernel
private theorem t_13146 : sub13 13146 := by unfold sub13; decide +kernel
private theorem t_721734 : sub13 721734 := by unfold sub13; decide +kernel
private theorem t_249342 : sub13 249342 := by unfold sub13; decide +kernel
private theorem t_603636 : sub13 603636 := by unfold sub13; decide +kernel
private theorem t_91878 : sub13 91878 := by unfold sub13; decide +kernel
private theorem t_800466 : sub13 800466 := by unfold sub13; decide +kernel
private theorem t_209976 : sub13 209976 := by unfold sub13; decide +kernel
private theorem t_564270 : sub13 564270 := by unfold sub13; decide +kernel
private theorem t_21894 : sub13 21894 := by unfold sub13; decide +kernel
private theorem t_376188 : sub13 376188 := by unfold sub13; decide +kernel
private theorem t_612384 : sub13 612384 := by unfold sub13; decide +kernel
private theorem t_966678 : sub13 966678 := by unfold sub13; decide +kernel
private theorem t_100626 : sub13 100626 := by unfold sub13; decide +kernel
private theorem t_454920 : sub13 454920 := by unfold sub13; decide +kernel
private theorem t_573018 : sub13 573018 := by unfold sub13; decide +kernel
private theorem t_927312 : sub13 927312 := by unfold sub13; decide +kernel
private theorem t_35016 : sub13 35016 := by unfold sub13; decide +kernel
private theorem t_389310 : sub13 389310 := by unfold sub13; decide +kernel
private theorem t_625506 : sub13 625506 := by unfold sub13; decide +kernel
private theorem t_979800 : sub13 979800 := by unfold sub13; decide +kernel
private theorem t_74382 : sub13 74382 := by unfold sub13; decide +kernel
private theorem t_428676 : sub13 428676 := by unfold sub13; decide +kernel
private theorem t_546774 : sub13 546774 := by unfold sub13; decide +kernel
private theorem t_901068 : sub13 901068 := by unfold sub13; decide +kernel
private theorem t_158946 : sub13 158946 := by unfold sub13; decide +kernel
private theorem t_867534 : sub13 867534 := by unfold sub13; decide +kernel
private theorem t_277044 : sub13 277044 := by unfold sub13; decide +kernel
private theorem t_631338 : sub13 631338 := by unfold sub13; decide +kernel
private theorem t_80214 : sub13 80214 := by unfold sub13; decide +kernel
private theorem t_788802 : sub13 788802 := by unfold sub13; decide +kernel
private theorem t_316410 : sub13 316410 := by unfold sub13; decide +kernel
private theorem t_670704 : sub13 670704 := by unfold sub13; decide +kernel
private theorem t_132702 : sub13 132702 := by unfold sub13; decide +kernel
private theorem t_841290 : sub13 841290 := by unfold sub13; decide +kernel
private theorem t_250800 : sub13 250800 := by unfold sub13; decide +kernel
private theorem t_605094 : sub13 605094 := by unfold sub13; decide +kernel
private theorem t_93336 : sub13 93336 := by unfold sub13; decide +kernel
private theorem t_801924 : sub13 801924 := by unfold sub13; decide +kernel
private theorem t_329532 : sub13 329532 := by unfold sub13; decide +kernel
private theorem t_683826 : sub13 683826 := by unfold sub13; decide +kernel
private theorem t_491370 : sub13 491370 := by unfold sub13; decide +kernel
private theorem t_845664 : sub13 845664 := by unfold sub13; decide +kernel
private theorem t_255174 : sub13 255174 := by unfold sub13; decide +kernel
private theorem t_963762 : sub13 963762 := by unfold sub13; decide +kernel
private theorem t_452004 : sub13 452004 := by unfold sub13; decide +kernel
private theorem t_806298 : sub13 806298 := by unfold sub13; decide +kernel
private theorem t_333906 : sub13 333906 := by unfold sub13; decide +kernel
private theorem t_1042494 : sub13 1042494 := by unfold sub13; decide +kernel
private theorem t_504492 : sub13 504492 := by unfold sub13; decide +kernel
private theorem t_858786 : sub13 858786 := by unfold sub13; decide +kernel
private theorem t_268296 : sub13 268296 := by unfold sub13; decide +kernel
private theorem t_976884 : sub13 976884 := by unfold sub13; decide +kernel
private theorem t_425760 : sub13 425760 := by unfold sub13; decide +kernel
private theorem t_780054 : sub13 780054 := by unfold sub13; decide +kernel
private theorem t_307662 : sub13 307662 := by unfold sub13; decide +kernel
private theorem t_1016250 : sub13 1016250 := by unfold sub13; decide +kernel
private def R_24 : List ℕ := [39390, 747978, 275586, 629880, 78756, 787344, 196854, 551148, 13146, 721734, 249342, 603636, 91878, 800466, 209976, 564270, 21894, 376188, 612384, 966678, 100626, 454920, 573018, 927312, 35016, 389310, 625506, 979800, 74382, 428676, 546774, 901068, 158946, 867534, 277044, 631338, 80214, 788802, 316410, 670704, 132702, 841290, 250800, 605094, 93336, 801924, 329532, 683826, 491370, 845664, 255174, 963762, 452004, 806298, 333906, 1042494, 504492, 858786, 268296, 976884, 425760, 780054, 307662, 1016250]
private theorem lift_24 : treeOk (fun r _ => decide (r ∈ R_24)) 6 2187 1458 s7 24 (powTwoMod M 11 24) = true := by unfold R_24; decide +kernel
private theorem all_24 : ∀ r ∈ R_24, sub13 r := (mem_cons_ok t_39390 (mem_cons_ok t_747978 (mem_cons_ok t_275586 (mem_cons_ok t_629880 (mem_cons_ok t_78756 (mem_cons_ok t_787344 (mem_cons_ok t_196854 (mem_cons_ok t_551148 (mem_cons_ok t_13146 (mem_cons_ok t_721734 (mem_cons_ok t_249342 (mem_cons_ok t_603636 (mem_cons_ok t_91878 (mem_cons_ok t_800466 (mem_cons_ok t_209976 (mem_cons_ok t_564270 (mem_cons_ok t_21894 (mem_cons_ok t_376188 (mem_cons_ok t_612384 (mem_cons_ok t_966678 (mem_cons_ok t_100626 (mem_cons_ok t_454920 (mem_cons_ok t_573018 (mem_cons_ok t_927312 (mem_cons_ok t_35016 (mem_cons_ok t_389310 (mem_cons_ok t_625506 (mem_cons_ok t_979800 (mem_cons_ok t_74382 (mem_cons_ok t_428676 (mem_cons_ok t_546774 (mem_cons_ok t_901068 (mem_cons_ok t_158946 (mem_cons_ok t_867534 (mem_cons_ok t_277044 (mem_cons_ok t_631338 (mem_cons_ok t_80214 (mem_cons_ok t_788802 (mem_cons_ok t_316410 (mem_cons_ok t_670704 (mem_cons_ok t_132702 (mem_cons_ok t_841290 (mem_cons_ok t_250800 (mem_cons_ok t_605094 (mem_cons_ok t_93336 (mem_cons_ok t_801924 (mem_cons_ok t_329532 (mem_cons_ok t_683826 (mem_cons_ok t_491370 (mem_cons_ok t_845664 (mem_cons_ok t_255174 (mem_cons_ok t_963762 (mem_cons_ok t_452004 (mem_cons_ok t_806298 (mem_cons_ok t_333906 (mem_cons_ok t_1042494 (mem_cons_ok t_504492 (mem_cons_ok t_858786 (mem_cons_ok t_268296 (mem_cons_ok t_976884 (mem_cons_ok t_425760 (mem_cons_ok t_780054 (mem_cons_ok t_307662 (mem_cons_ok t_1016250 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_2454 : sub13 2454 := by unfold sub13; decide +kernel
private theorem t_356748 : sub13 356748 := by unfold sub13; decide +kernel
private theorem t_474846 : sub13 474846 := by unfold sub13; decide +kernel
private theorem t_829140 : sub13 829140 := by unfold sub13; decide +kernel
private theorem t_553578 : sub13 553578 := by unfold sub13; decide +kernel
private theorem t_907872 : sub13 907872 := by unfold sub13; decide +kernel
private theorem t_317382 : sub13 317382 := by unfold sub13; decide +kernel
private theorem t_1025970 : sub13 1025970 := by unfold sub13; decide +kernel
private theorem t_15576 : sub13 15576 := by unfold sub13; decide +kernel
private theorem t_369870 : sub13 369870 := by unfold sub13; decide +kernel
private theorem t_487968 : sub13 487968 := by unfold sub13; decide +kernel
private theorem t_842262 : sub13 842262 := by unfold sub13; decide +kernel
private theorem t_527334 : sub13 527334 := by unfold sub13; decide +kernel
private theorem t_881628 : sub13 881628 := by unfold sub13; decide +kernel
private theorem t_291138 : sub13 291138 := by unfold sub13; decide +kernel
private theorem t_999726 : sub13 999726 := by unfold sub13; decide +kernel
private theorem t_19950 : sub13 19950 := by unfold sub13; decide +kernel
private theorem t_728538 : sub13 728538 := by unfold sub13; decide +kernel
private theorem t_138048 : sub13 138048 := by unfold sub13; decide +kernel
private theorem t_492342 : sub13 492342 := by unfold sub13; decide +kernel
private theorem t_177414 : sub13 177414 := by unfold sub13; decide +kernel
private theorem t_531708 : sub13 531708 := by unfold sub13; decide +kernel
private theorem t_649806 : sub13 649806 := by unfold sub13; decide +kernel
private theorem t_1004100 : sub13 1004100 := by unfold sub13; decide +kernel
private theorem t_190536 : sub13 190536 := by unfold sub13; decide +kernel
private theorem t_544830 : sub13 544830 := by unfold sub13; decide +kernel
private theorem t_662928 : sub13 662928 := by unfold sub13; decide +kernel
private theorem t_1017222 : sub13 1017222 := by unfold sub13; decide +kernel
private theorem t_111804 : sub13 111804 := by unfold sub13; decide +kernel
private theorem t_466098 : sub13 466098 := by unfold sub13; decide +kernel
private theorem t_702294 : sub13 702294 := by unfold sub13; decide +kernel
private theorem t_1056588 : sub13 1056588 := by unfold sub13; decide +kernel
private theorem t_21408 : sub13 21408 := by unfold sub13; decide +kernel
private theorem t_729996 : sub13 729996 := by unfold sub13; decide +kernel
private theorem t_257604 : sub13 257604 := by unfold sub13; decide +kernel
private theorem t_611898 : sub13 611898 := by unfold sub13; decide +kernel
private theorem t_60774 : sub13 60774 := by unfold sub13; decide +kernel
private theorem t_769362 : sub13 769362 := by unfold sub13; decide +kernel
private theorem t_178872 : sub13 178872 := by unfold sub13; decide +kernel
private theorem t_533166 : sub13 533166 := by unfold sub13; decide +kernel
private theorem t_73896 : sub13 73896 := by unfold sub13; decide +kernel
private theorem t_782484 : sub13 782484 := by unfold sub13; decide +kernel
private theorem t_191994 : sub13 191994 := by unfold sub13; decide +kernel
private theorem t_546288 : sub13 546288 := by unfold sub13; decide +kernel
private theorem t_231360 : sub13 231360 := by unfold sub13; decide +kernel
private theorem t_585654 : sub13 585654 := by unfold sub13; decide +kernel
private theorem t_703752 : sub13 703752 := by unfold sub13; decide +kernel
private theorem t_1058046 : sub13 1058046 := by unfold sub13; decide +kernel
private theorem t_366954 : sub13 366954 := by unfold sub13; decide +kernel
private theorem t_721248 : sub13 721248 := by unfold sub13; decide +kernel
private theorem t_248856 : sub13 248856 := by unfold sub13; decide +kernel
private theorem t_957444 : sub13 957444 := by unfold sub13; decide +kernel
private theorem t_406320 : sub13 406320 := by unfold sub13; decide +kernel
private theorem t_760614 : sub13 760614 := by unfold sub13; decide +kernel
private theorem t_170124 : sub13 170124 := by unfold sub13; decide +kernel
private theorem t_878712 : sub13 878712 := by unfold sub13; decide +kernel
private theorem t_432564 : sub13 432564 := by unfold sub13; decide +kernel
private theorem t_786858 : sub13 786858 := by unfold sub13; decide +kernel
private theorem t_196368 : sub13 196368 := by unfold sub13; decide +kernel
private theorem t_904956 : sub13 904956 := by unfold sub13; decide +kernel
private theorem t_235734 : sub13 235734 := by unfold sub13; decide +kernel
private theorem t_944322 : sub13 944322 := by unfold sub13; decide +kernel
private theorem t_353832 : sub13 353832 := by unfold sub13; decide +kernel
private theorem t_708126 : sub13 708126 := by unfold sub13; decide +kernel
private def R_996 : List ℕ := [2454, 356748, 474846, 829140, 553578, 907872, 317382, 1025970, 15576, 369870, 487968, 842262, 527334, 881628, 291138, 999726, 19950, 728538, 138048, 492342, 177414, 531708, 649806, 1004100, 190536, 544830, 662928, 1017222, 111804, 466098, 702294, 1056588, 21408, 729996, 257604, 611898, 60774, 769362, 178872, 533166, 73896, 782484, 191994, 546288, 231360, 585654, 703752, 1058046, 366954, 721248, 248856, 957444, 406320, 760614, 170124, 878712, 432564, 786858, 196368, 904956, 235734, 944322, 353832, 708126]
private theorem lift_996 : treeOk (fun r _ => decide (r ∈ R_996)) 6 2187 1458 s7 996 (powTwoMod M 11 996) = true := by unfold R_996; decide +kernel
private theorem all_996 : ∀ r ∈ R_996, sub13 r := (mem_cons_ok t_2454 (mem_cons_ok t_356748 (mem_cons_ok t_474846 (mem_cons_ok t_829140 (mem_cons_ok t_553578 (mem_cons_ok t_907872 (mem_cons_ok t_317382 (mem_cons_ok t_1025970 (mem_cons_ok t_15576 (mem_cons_ok t_369870 (mem_cons_ok t_487968 (mem_cons_ok t_842262 (mem_cons_ok t_527334 (mem_cons_ok t_881628 (mem_cons_ok t_291138 (mem_cons_ok t_999726 (mem_cons_ok t_19950 (mem_cons_ok t_728538 (mem_cons_ok t_138048 (mem_cons_ok t_492342 (mem_cons_ok t_177414 (mem_cons_ok t_531708 (mem_cons_ok t_649806 (mem_cons_ok t_1004100 (mem_cons_ok t_190536 (mem_cons_ok t_544830 (mem_cons_ok t_662928 (mem_cons_ok t_1017222 (mem_cons_ok t_111804 (mem_cons_ok t_466098 (mem_cons_ok t_702294 (mem_cons_ok t_1056588 (mem_cons_ok t_21408 (mem_cons_ok t_729996 (mem_cons_ok t_257604 (mem_cons_ok t_611898 (mem_cons_ok t_60774 (mem_cons_ok t_769362 (mem_cons_ok t_178872 (mem_cons_ok t_533166 (mem_cons_ok t_73896 (mem_cons_ok t_782484 (mem_cons_ok t_191994 (mem_cons_ok t_546288 (mem_cons_ok t_231360 (mem_cons_ok t_585654 (mem_cons_ok t_703752 (mem_cons_ok t_1058046 (mem_cons_ok t_366954 (mem_cons_ok t_721248 (mem_cons_ok t_248856 (mem_cons_ok t_957444 (mem_cons_ok t_406320 (mem_cons_ok t_760614 (mem_cons_ok t_170124 (mem_cons_ok t_878712 (mem_cons_ok t_432564 (mem_cons_ok t_786858 (mem_cons_ok t_196368 (mem_cons_ok t_904956 (mem_cons_ok t_235734 (mem_cons_ok t_944322 (mem_cons_ok t_353832 (mem_cons_ok t_708126 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_186 : sub13 186 := by unfold sub13; decide +kernel
private theorem t_354480 : sub13 354480 := by unfold sub13; decide +kernel
private theorem t_472578 : sub13 472578 := by unfold sub13; decide +kernel
private theorem t_826872 : sub13 826872 := by unfold sub13; decide +kernel
private theorem t_551310 : sub13 551310 := by unfold sub13; decide +kernel
private theorem t_905604 : sub13 905604 := by unfold sub13; decide +kernel
private theorem t_315114 : sub13 315114 := by unfold sub13; decide +kernel
private theorem t_1023702 : sub13 1023702 := by unfold sub13; decide +kernel
private theorem t_26430 : sub13 26430 := by unfold sub13; decide +kernel
private theorem t_380724 : sub13 380724 := by unfold sub13; decide +kernel
private theorem t_498822 : sub13 498822 := by unfold sub13; decide +kernel
private theorem t_853116 : sub13 853116 := by unfold sub13; decide +kernel
private theorem t_538188 : sub13 538188 := by unfold sub13; decide +kernel
private theorem t_892482 : sub13 892482 := by unfold sub13; decide +kernel
private theorem t_301992 : sub13 301992 := by unfold sub13; decide +kernel
private theorem t_1010580 : sub13 1010580 := by unfold sub13; decide +kernel
private theorem t_363228 : sub13 363228 := by unfold sub13; decide +kernel
private theorem t_717522 : sub13 717522 := by unfold sub13; decide +kernel
private theorem t_127032 : sub13 127032 := by unfold sub13; decide +kernel
private theorem t_835620 : sub13 835620 := by unfold sub13; decide +kernel
private theorem t_205764 : sub13 205764 := by unfold sub13; decide +kernel
private theorem t_914352 : sub13 914352 := by unfold sub13; decide +kernel
private theorem t_323862 : sub13 323862 := by unfold sub13; decide +kernel
private theorem t_678156 : sub13 678156 := by unfold sub13; decide +kernel
private theorem t_376350 : sub13 376350 := by unfold sub13; decide +kernel
private theorem t_730644 : sub13 730644 := by unfold sub13; decide +kernel
private theorem t_140154 : sub13 140154 := by unfold sub13; decide +kernel
private theorem t_848742 : sub13 848742 := by unfold sub13; decide +kernel
private theorem t_179520 : sub13 179520 := by unfold sub13; decide +kernel
private theorem t_888108 : sub13 888108 := by unfold sub13; decide +kernel
private theorem t_297618 : sub13 297618 := by unfold sub13; decide +kernel
private theorem t_651912 : sub13 651912 := by unfold sub13; decide +kernel
private theorem t_1644 : sub13 1644 := by unfold sub13; decide +kernel
private theorem t_710232 : sub13 710232 := by unfold sub13; decide +kernel
private theorem t_237840 : sub13 237840 := by unfold sub13; decide +kernel
private theorem t_592134 : sub13 592134 := by unfold sub13; decide +kernel
private theorem t_80376 : sub13 80376 := by unfold sub13; decide +kernel
private theorem t_788964 : sub13 788964 := by unfold sub13; decide +kernel
private theorem t_198474 : sub13 198474 := by unfold sub13; decide +kernel
private theorem t_552768 : sub13 552768 := by unfold sub13; decide +kernel
private theorem t_27888 : sub13 27888 := by unfold sub13; decide +kernel
private theorem t_736476 : sub13 736476 := by unfold sub13; decide +kernel
private theorem t_264084 : sub13 264084 := by unfold sub13; decide +kernel
private theorem t_618378 : sub13 618378 := by unfold sub13; decide +kernel
private theorem t_67254 : sub13 67254 := by unfold sub13; decide +kernel
private theorem t_775842 : sub13 775842 := by unfold sub13; decide +kernel
private theorem t_185352 : sub13 185352 := by unfold sub13; decide +kernel
private theorem t_539646 : sub13 539646 := by unfold sub13; decide +kernel
private theorem t_360312 : sub13 360312 := by unfold sub13; decide +kernel
private theorem t_714606 : sub13 714606 := by unfold sub13; decide +kernel
private theorem t_242214 : sub13 242214 := by unfold sub13; decide +kernel
private theorem t_950802 : sub13 950802 := by unfold sub13; decide +kernel
private theorem t_439044 : sub13 439044 := by unfold sub13; decide +kernel
private theorem t_793338 : sub13 793338 := by unfold sub13; decide +kernel
private theorem t_202848 : sub13 202848 := by unfold sub13; decide +kernel
private theorem t_911436 : sub13 911436 := by unfold sub13; decide +kernel
private theorem t_373434 : sub13 373434 := by unfold sub13; decide +kernel
private theorem t_727728 : sub13 727728 := by unfold sub13; decide +kernel
private theorem t_255336 : sub13 255336 := by unfold sub13; decide +kernel
private theorem t_963924 : sub13 963924 := by unfold sub13; decide +kernel
private theorem t_412800 : sub13 412800 := by unfold sub13; decide +kernel
private theorem t_767094 : sub13 767094 := by unfold sub13; decide +kernel
private theorem t_176604 : sub13 176604 := by unfold sub13; decide +kernel
private theorem t_885192 : sub13 885192 := by unfold sub13; decide +kernel
private def R_186 : List ℕ := [186, 354480, 472578, 826872, 551310, 905604, 315114, 1023702, 26430, 380724, 498822, 853116, 538188, 892482, 301992, 1010580, 363228, 717522, 127032, 835620, 205764, 914352, 323862, 678156, 376350, 730644, 140154, 848742, 179520, 888108, 297618, 651912, 1644, 710232, 237840, 592134, 80376, 788964, 198474, 552768, 27888, 736476, 264084, 618378, 67254, 775842, 185352, 539646, 360312, 714606, 242214, 950802, 439044, 793338, 202848, 911436, 373434, 727728, 255336, 963924, 412800, 767094, 176604, 885192]
private theorem lift_186 : treeOk (fun r _ => decide (r ∈ R_186)) 6 2187 1458 s7 186 (powTwoMod M 11 186) = true := by unfold R_186; decide +kernel
private theorem all_186 : ∀ r ∈ R_186, sub13 r := (mem_cons_ok t_186 (mem_cons_ok t_354480 (mem_cons_ok t_472578 (mem_cons_ok t_826872 (mem_cons_ok t_551310 (mem_cons_ok t_905604 (mem_cons_ok t_315114 (mem_cons_ok t_1023702 (mem_cons_ok t_26430 (mem_cons_ok t_380724 (mem_cons_ok t_498822 (mem_cons_ok t_853116 (mem_cons_ok t_538188 (mem_cons_ok t_892482 (mem_cons_ok t_301992 (mem_cons_ok t_1010580 (mem_cons_ok t_363228 (mem_cons_ok t_717522 (mem_cons_ok t_127032 (mem_cons_ok t_835620 (mem_cons_ok t_205764 (mem_cons_ok t_914352 (mem_cons_ok t_323862 (mem_cons_ok t_678156 (mem_cons_ok t_376350 (mem_cons_ok t_730644 (mem_cons_ok t_140154 (mem_cons_ok t_848742 (mem_cons_ok t_179520 (mem_cons_ok t_888108 (mem_cons_ok t_297618 (mem_cons_ok t_651912 (mem_cons_ok t_1644 (mem_cons_ok t_710232 (mem_cons_ok t_237840 (mem_cons_ok t_592134 (mem_cons_ok t_80376 (mem_cons_ok t_788964 (mem_cons_ok t_198474 (mem_cons_ok t_552768 (mem_cons_ok t_27888 (mem_cons_ok t_736476 (mem_cons_ok t_264084 (mem_cons_ok t_618378 (mem_cons_ok t_67254 (mem_cons_ok t_775842 (mem_cons_ok t_185352 (mem_cons_ok t_539646 (mem_cons_ok t_360312 (mem_cons_ok t_714606 (mem_cons_ok t_242214 (mem_cons_ok t_950802 (mem_cons_ok t_439044 (mem_cons_ok t_793338 (mem_cons_ok t_202848 (mem_cons_ok t_911436 (mem_cons_ok t_373434 (mem_cons_ok t_727728 (mem_cons_ok t_255336 (mem_cons_ok t_963924 (mem_cons_ok t_412800 (mem_cons_ok t_767094 (mem_cons_ok t_176604 (mem_cons_ok t_885192 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem t_513888 : sub13 513888 := by unfold sub13; decide +kernel
private theorem t_868182 : sub13 868182 := by unfold sub13; decide +kernel
private theorem t_277692 : sub13 277692 := by unfold sub13; decide +kernel
private theorem t_986280 : sub13 986280 := by unfold sub13; decide +kernel
private theorem t_435156 : sub13 435156 := by unfold sub13; decide +kernel
private theorem t_789450 : sub13 789450 := by unfold sub13; decide +kernel
private theorem t_317058 : sub13 317058 := by unfold sub13; decide +kernel
private theorem t_1025646 : sub13 1025646 := by unfold sub13; decide +kernel
private theorem t_500766 : sub13 500766 := by unfold sub13; decide +kernel
private theorem t_855060 : sub13 855060 := by unfold sub13; decide +kernel
private theorem t_264570 : sub13 264570 := by unfold sub13; decide +kernel
private theorem t_973158 : sub13 973158 := by unfold sub13; decide +kernel
private theorem t_461400 : sub13 461400 := by unfold sub13; decide +kernel
private theorem t_815694 : sub13 815694 := by unfold sub13; decide +kernel
private theorem t_343302 : sub13 343302 := by unfold sub13; decide +kernel
private theorem t_1051890 : sub13 1051890 := by unfold sub13; decide +kernel
private theorem t_163968 : sub13 163968 := by unfold sub13; decide +kernel
private theorem t_518262 : sub13 518262 := by unfold sub13; decide +kernel
private theorem t_636360 : sub13 636360 := by unfold sub13; decide +kernel
private theorem t_990654 : sub13 990654 := by unfold sub13; decide +kernel
private theorem t_85236 : sub13 85236 := by unfold sub13; decide +kernel
private theorem t_439530 : sub13 439530 := by unfold sub13; decide +kernel
private theorem t_675726 : sub13 675726 := by unfold sub13; decide +kernel
private theorem t_1030020 : sub13 1030020 := by unfold sub13; decide +kernel
private theorem t_137724 : sub13 137724 := by unfold sub13; decide +kernel
private theorem t_492018 : sub13 492018 := by unfold sub13; decide +kernel
private theorem t_610116 : sub13 610116 := by unfold sub13; decide +kernel
private theorem t_964410 : sub13 964410 := by unfold sub13; decide +kernel
private theorem t_98358 : sub13 98358 := by unfold sub13; decide +kernel
private theorem t_452652 : sub13 452652 := by unfold sub13; decide +kernel
private theorem t_688848 : sub13 688848 := by unfold sub13; decide +kernel
private theorem t_1043142 : sub13 1043142 := by unfold sub13; decide +kernel
private theorem t_401622 : sub13 401622 := by unfold sub13; decide +kernel
private theorem t_755916 : sub13 755916 := by unfold sub13; decide +kernel
private theorem t_165426 : sub13 165426 := by unfold sub13; decide +kernel
private theorem t_874014 : sub13 874014 := by unfold sub13; decide +kernel
private theorem t_204792 : sub13 204792 := by unfold sub13; decide +kernel
private theorem t_913380 : sub13 913380 := by unfold sub13; decide +kernel
private theorem t_322890 : sub13 322890 := by unfold sub13; decide +kernel
private theorem t_677184 : sub13 677184 := by unfold sub13; decide +kernel
private theorem t_375378 : sub13 375378 := by unfold sub13; decide +kernel
private theorem t_729672 : sub13 729672 := by unfold sub13; decide +kernel
private theorem t_139182 : sub13 139182 := by unfold sub13; decide +kernel
private theorem t_847770 : sub13 847770 := by unfold sub13; decide +kernel
private theorem t_217914 : sub13 217914 := by unfold sub13; decide +kernel
private theorem t_926502 : sub13 926502 := by unfold sub13; decide +kernel
private theorem t_336012 : sub13 336012 := by unfold sub13; decide +kernel
private theorem t_690306 : sub13 690306 := by unfold sub13; decide +kernel
private theorem t_25458 : sub13 25458 := by unfold sub13; decide +kernel
private theorem t_379752 : sub13 379752 := by unfold sub13; decide +kernel
private theorem t_497850 : sub13 497850 := by unfold sub13; decide +kernel
private theorem t_852144 : sub13 852144 := by unfold sub13; decide +kernel
private theorem t_576582 : sub13 576582 := by unfold sub13; decide +kernel
private theorem t_930876 : sub13 930876 := by unfold sub13; decide +kernel
private theorem t_340386 : sub13 340386 := by unfold sub13; decide +kernel
private theorem t_1048974 : sub13 1048974 := by unfold sub13; decide +kernel
private theorem t_38580 : sub13 38580 := by unfold sub13; decide +kernel
private theorem t_392874 : sub13 392874 := by unfold sub13; decide +kernel
private theorem t_510972 : sub13 510972 := by unfold sub13; decide +kernel
private theorem t_865266 : sub13 865266 := by unfold sub13; decide +kernel
private theorem t_550338 : sub13 550338 := by unfold sub13; decide +kernel
private theorem t_904632 : sub13 904632 := by unfold sub13; decide +kernel
private theorem t_314142 : sub13 314142 := by unfold sub13; decide +kernel
private theorem t_1022730 : sub13 1022730 := by unfold sub13; decide +kernel
private def R_672 : List ℕ := [513888, 868182, 277692, 986280, 435156, 789450, 317058, 1025646, 500766, 855060, 264570, 973158, 461400, 815694, 343302, 1051890, 163968, 518262, 636360, 990654, 85236, 439530, 675726, 1030020, 137724, 492018, 610116, 964410, 98358, 452652, 688848, 1043142, 401622, 755916, 165426, 874014, 204792, 913380, 322890, 677184, 375378, 729672, 139182, 847770, 217914, 926502, 336012, 690306, 25458, 379752, 497850, 852144, 576582, 930876, 340386, 1048974, 38580, 392874, 510972, 865266, 550338, 904632, 314142, 1022730]
private theorem lift_672 : treeOk (fun r _ => decide (r ∈ R_672)) 6 2187 1458 s7 672 (powTwoMod M 11 672) = true := by unfold R_672; decide +kernel
private theorem all_672 : ∀ r ∈ R_672, sub13 r := (mem_cons_ok t_513888 (mem_cons_ok t_868182 (mem_cons_ok t_277692 (mem_cons_ok t_986280 (mem_cons_ok t_435156 (mem_cons_ok t_789450 (mem_cons_ok t_317058 (mem_cons_ok t_1025646 (mem_cons_ok t_500766 (mem_cons_ok t_855060 (mem_cons_ok t_264570 (mem_cons_ok t_973158 (mem_cons_ok t_461400 (mem_cons_ok t_815694 (mem_cons_ok t_343302 (mem_cons_ok t_1051890 (mem_cons_ok t_163968 (mem_cons_ok t_518262 (mem_cons_ok t_636360 (mem_cons_ok t_990654 (mem_cons_ok t_85236 (mem_cons_ok t_439530 (mem_cons_ok t_675726 (mem_cons_ok t_1030020 (mem_cons_ok t_137724 (mem_cons_ok t_492018 (mem_cons_ok t_610116 (mem_cons_ok t_964410 (mem_cons_ok t_98358 (mem_cons_ok t_452652 (mem_cons_ok t_688848 (mem_cons_ok t_1043142 (mem_cons_ok t_401622 (mem_cons_ok t_755916 (mem_cons_ok t_165426 (mem_cons_ok t_874014 (mem_cons_ok t_204792 (mem_cons_ok t_913380 (mem_cons_ok t_322890 (mem_cons_ok t_677184 (mem_cons_ok t_375378 (mem_cons_ok t_729672 (mem_cons_ok t_139182 (mem_cons_ok t_847770 (mem_cons_ok t_217914 (mem_cons_ok t_926502 (mem_cons_ok t_336012 (mem_cons_ok t_690306 (mem_cons_ok t_25458 (mem_cons_ok t_379752 (mem_cons_ok t_497850 (mem_cons_ok t_852144 (mem_cons_ok t_576582 (mem_cons_ok t_930876 (mem_cons_ok t_340386 (mem_cons_ok t_1048974 (mem_cons_ok t_38580 (mem_cons_ok t_392874 (mem_cons_ok t_510972 (mem_cons_ok t_865266 (mem_cons_ok t_550338 (mem_cons_ok t_904632 (mem_cons_ok t_314142 (mem_cons_ok t_1022730 mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem lift2_2 : treeOk (fun r _ => decide (r = 2 ∨ r = 488 ∨ r = 164 ∨ r = 650)) 2 243 162 s5 2 (powTwoMod M 8 2) = true := by decide +kernel
private theorem lift2_8 : treeOk (fun r _ => decide (r = 8 ∨ r = 494 ∨ r = 332 ∨ r = 1304)) 2 243 162 s5 8 (powTwoMod M 8 8) = true := by decide +kernel
private theorem lift2_20 : treeOk (fun r _ => decide (r = 20 ∨ r = 992 ∨ r = 830 ∨ r = 1316)) 2 243 162 s5 20 (powTwoMod M 8 20) = true := by decide +kernel
private theorem lift2_24 : treeOk (fun r _ => decide (r = 24 ∨ r = 996 ∨ r = 186 ∨ r = 672)) 2 243 162 s5 24 (powTwoMod M 8 24) = true := by decide +kernel

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi hr
  have hlt : n < 2324522934 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h2 | h8 | h20 | h24
  · exact row162_sound 2 (by decide) 2 488 164 650 lift2_2 n h2
      (fun hm => row1458_sound 2 (by decide) R_2 lift_2 all_2 n hm hlo hlt)
      (fun hm => row1458_sound 488 (by decide) R_488 lift_488 all_488 n hm hlo hlt)
      (fun hm => row1458_sound 164 (by decide) R_164 lift_164 all_164 n hm hlo hlt)
      (fun hm => row1458_sound 650 (by decide) R_650 lift_650 all_650 n hm hlo hlt)
  · exact row162_sound 8 (by decide) 8 494 332 1304 lift2_8 n h8
      (fun hm => row1458_sound 8 (by decide) R_8 lift_8 all_8 n hm hlo hlt)
      (fun hm => row1458_sound 494 (by decide) R_494 lift_494 all_494 n hm hlo hlt)
      (fun hm => row1458_sound 332 (by decide) R_332 lift_332 all_332 n hm hlo hlt)
      (fun hm => row1458_sound 1304 (by decide) R_1304 lift_1304 all_1304 n hm hlo hlt)
  · exact row162_sound 20 (by decide) 20 992 830 1316 lift2_20 n h20
      (fun hm => row1458_sound 20 (by decide) R_20 lift_20 all_20 n hm hlo hlt)
      (fun hm => row1458_sound 992 (by decide) R_992 lift_992 all_992 n hm hlo hlt)
      (fun hm => row1458_sound 830 (by decide) R_830 lift_830 all_830 n hm hlo hlt)
      (fun hm => row1458_sound 1316 (by decide) R_1316 lift_1316 all_1316 n hm hlo hlt)
  · exact row162_sound 24 (by decide) 24 996 186 672 lift2_24 n h24
      (fun hm => row1458_sound 24 (by decide) R_24 lift_24 all_24 n hm hlo hlt)
      (fun hm => row1458_sound 996 (by decide) R_996 lift_996 all_996 n hm hlo hlt)
      (fun hm => row1458_sound 186 (by decide) R_186 lift_186 all_186 n hm hlo hlt)
      (fun hm => row1458_sound 672 (by decide) R_672 lift_672 all_672 n hm hlo hlt)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1.main
