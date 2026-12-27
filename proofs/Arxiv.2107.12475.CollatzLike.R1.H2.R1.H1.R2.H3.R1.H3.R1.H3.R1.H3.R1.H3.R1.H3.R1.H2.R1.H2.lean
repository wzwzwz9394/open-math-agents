import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Block 83: exponents 2381918562 < n <= 2410616376 in the fourteen classes modulo 162.
Split each class into classes modulo 2 * 3 ^ 15; each meets the block once.
Check the digits 16 to 53 by one modular multiplication by the power at the lower bound. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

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

private def startPower : ℕ := 42851523353682420903408409

private theorem startPower_eq : startPower = 2 ^ 2381918562 % M := by
  rw [← powTwoMod_eq M 32 2381918562 (by decide)]
  decide +kernel

private def leafWindow (_ x : ℕ) : Bool :=
  hasTwo 38 (((startPower * x) % M) / 3 ^ 16)

private def block (k d r : ℕ) (leaf : ℕ → ℕ → Bool) : Prop :=
  treeOk leaf d (3 ^ k) (2 * 3 ^ (k - 1)) (stepPow (k - 1)) r (powTwoMod M 32 r) = true

private def resolved (k r : ℕ) : Prop :=
  ∀ n : ℕ, n % (2 * 3 ^ (k - 1)) = r → 2381918562 < n → n < 2410616376 →
    2 ∈ Nat.digits 3 (2 ^ n)

private theorem block_sound (k d r n : ℕ) (hk : 1 ≤ k) (hkd : k + d ≤ K) (hr : r < 2 ^ 32)
    (hmod : n % (2 * 3 ^ (k - 1)) = r) (leaf : ℕ → ℕ → Bool) (hc : block k d r leaf)
    (hh : ∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + d - 1)) = r' →
      leaf r' x' = true → 2 ∈ Nat.digits 3 (2 ^ n)) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have h := treeOk_sound leaf (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    d k (3 ^ k) (2 * 3 ^ (k - 1)) (stepPow (k - 1)) r (powTwoMod M 32 r) n
    hk hkd rfl rfl (stepPow_eq _) (powTwoMod_eq _ _ _ hr) hmod hc hh
  exact h.elim id id

private theorem window (r : ℕ) (hr : r < 2 ^ 32) (hc : block 12 4 r leafWindow) :
    resolved 12 r := by
  intro n hmod hlo hhi
  apply block_sound 12 4 r n (by decide) (by decide) hr hmod leafWindow hc
  intro r' x' hx hmod' hleaf
  change n % 28697814 = r' at hmod'
  have heq : n = 2381918562 + r' := by omega
  have hz : 2 ^ n % M = (startPower * x') % M := by
    rw [heq, pow_add, startPower_eq, hx]
    exact (((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)) :
      (2 ^ 2381918562 % M * (2 ^ r' % M)) ≡ 2 ^ 2381918562 * 2 ^ r' [MOD M]).symm
  obtain ⟨i, hi, hd⟩ := hasTwoSound 38 _ hleaf
  apply digitTwo (i := 16 + i)
  rw [digitModPow (2 ^ n) K (16 + i) (by unfold K; omega), M_eq, hz, pow_add,
    ← Nat.div_div_eq_div_mul]
  exact hd

private theorem combine (k d r next : ℕ) (hk : 1 ≤ k) (hkd : k + d ≤ K)
    (hr : r < 2 ^ 32) (hnext : k + d = next) (roots : List ℕ)
    (hc : block k d r (fun r' _ => decide (r' ∈ roots)))
    (hall : ∀ r' ∈ roots, resolved next r') : resolved k r := by
  intro n hn hlo hhi
  apply block_sound k d r n hk hkd hr hn _ hc
  intro r' x' _ hmod hleaf
  rw [hnext] at hmod
  exact hall r' (of_decide_eq_true hleaf) n hmod hlo hhi

private theorem cover_nil (k : ℕ) : ∀ r ∈ ([] : List ℕ), resolved k r := by
  simp

private theorem cover_cons {k r : ℕ} {rs : List ℕ}
    (hr : resolved k r) (hrs : ∀ r' ∈ rs, resolved k r') :
    ∀ r' ∈ r :: rs, resolved k r' := by
  intro r' h
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ hr
  · exact hrs r' h


private def roots_8_2 : List ℕ := [2, 118100, 39368, 157466, 13124, 249320, 52490, 288686, 122474, 240572, 83108, 201206, 17498, 135596, 96230, 332426]
private theorem cert_8_2 : resolved 8 2 :=
  combine 8 4 2 12 (by decide) (by decide) (by decide) rfl roots_8_2
    (by unfold block roots_8_2; decide +kernel)
    (cover_cons (window 2 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 118100 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 39368 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 157466 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 13124 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249320 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52490 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288686 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 122474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 240572 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 83108 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 201206 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 17498 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135596 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96230 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332426 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1460 : List ℕ := [40826, 158924, 80192, 198290, 145802, 263900, 185168, 303266, 123932, 242030, 163298, 281396, 32078, 268274, 228908, 347006]
private theorem cert_8_1460 : resolved 8 1460 :=
  combine 8 4 1460 12 (by decide) (by decide) (by decide) rfl roots_8_1460
    (by unfold block roots_8_1460; decide +kernel)
    (cover_cons (window 40826 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 158924 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80192 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198290 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 263900 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 185168 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303266 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 123932 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 242030 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163298 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 281396 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32078 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268274 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347006 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_488 : List ℕ := [13610, 131708, 52976, 171074, 26732, 262928, 66098, 302294, 48602, 284798, 87968, 324164, 179822, 297920, 219188, 337286]
private theorem cert_8_488 : resolved 8 488 :=
  combine 8 4 488 12 (by decide) (by decide) (by decide) rfl roots_8_488
    (by unfold block roots_8_488; decide +kernel)
    (cover_cons (window 13610 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131708 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52976 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 171074 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26732 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 262928 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66098 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302294 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 48602 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 284798 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 87968 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 324164 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179822 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 297920 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 219188 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 337286 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1946 : List ℕ := [159410, 277508, 198776, 316874, 54434, 172532, 93800, 211898, 10694, 128792, 89426, 325622, 76304, 194402, 115670, 233768]
private theorem cert_8_1946 : resolved 8 1946 :=
  combine 8 4 1946 12 (by decide) (by decide) (by decide) rfl roots_8_1946
    (by unfold block roots_8_1946; decide +kernel)
    (cover_cons (window 159410 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277508 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198776 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 316874 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 54434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172532 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 211898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 10694 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 128792 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 89426 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 325622 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 76304 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 194402 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115670 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 233768 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_164 : List ℕ := [43904, 162002, 83270, 201368, 57026, 293222, 96392, 332588, 127010, 245108, 166376, 284474, 22034, 140132, 61400, 179498]
private theorem cert_8_164 : resolved 8 164 :=
  combine 8 4 164 12 (by decide) (by decide) (by decide) rfl roots_8_164
    (by unfold block roots_8_164; decide +kernel)
    (cover_cons (window 43904 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 162002 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 83270 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 201368 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 57026 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 293222 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96392 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332588 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 127010 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 245108 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 166376 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 284474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22034 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140132 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 61400 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179498 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3080 : List ℕ := [16202, 252398, 55568, 291764, 147422, 265520, 186788, 304886, 20576, 138674, 99308, 335504, 33698, 269894, 230528, 348626]
private theorem cert_8_3080 : resolved 8 3080 :=
  combine 8 4 3080 12 (by decide) (by decide) (by decide) rfl roots_8_3080
    (by unfold block roots_8_3080; decide +kernel)
    (cover_cons (window 16202 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 252398 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 55568 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 291764 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 147422 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 265520 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 186788 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 304886 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 138674 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 99308 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 335504 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 33698 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269894 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 230528 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 348626 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_650 : List ℕ := [13772, 249968, 210602, 328700, 144992, 263090, 105626, 223724, 57512, 293708, 96878, 333074, 188732, 306830, 228098, 346196]
private theorem cert_8_650 : resolved 8 650 :=
  combine 8 4 650 12 (by decide) (by decide) (by decide) rfl roots_8_650
    (by unfold block roots_8_650; decide +kernel)
    (cover_cons (window 13772 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249968 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 210602 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 328700 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144992 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 263090 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 105626 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 223724 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 57512 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 293708 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96878 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 333074 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 188732 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 306830 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228098 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346196 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3566 : List ℕ := [42932, 161030, 82298, 200396, 147908, 266006, 187274, 305372, 64802, 182900, 104168, 222266, 77924, 314120, 117290, 353486]
private theorem cert_8_3566 : resolved 8 3566 :=
  combine 8 4 3566 12 (by decide) (by decide) (by decide) rfl roots_8_3566
    (by unfold block roots_8_3566; decide +kernel)
    (cover_cons (window 42932 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 161030 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 82298 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 200396 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 147908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 266006 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 187274 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 305372 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 182900 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 104168 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 222266 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 77924 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314120 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 117290 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353486 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_2 : List ℕ := [2, 1460, 488, 1946, 164, 3080, 650, 3566]
private theorem cert_5_2 : resolved 5 2 :=
  combine 5 3 2 8 (by decide) (by decide) (by decide) rfl roots_5_2
    (by unfold block roots_5_2; decide +kernel)
    (cover_cons cert_8_2 (cover_cons cert_8_1460 (cover_cons cert_8_488 (cover_cons cert_8_1946 (cover_cons cert_8_164 (cover_cons cert_8_3080 (cover_cons cert_8_650 (cover_cons cert_8_3566 (cover_nil 8)))))))))

private def roots_8_8 : List ℕ := [8, 118106, 39374, 157472, 131228, 249326, 170594, 288692, 161846, 279944, 201212, 319310, 56870, 293066, 96236, 332432]
private theorem cert_8_8 : resolved 8 8 :=
  combine 8 4 8 12 (by decide) (by decide) (by decide) rfl roots_8_8
    (by unfold block roots_8_8; decide +kernel)
    (cover_cons (window 8 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 118106 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 39374 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 157472 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131228 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249326 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170594 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288692 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 161846 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 279944 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 201212 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 319310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 56870 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 293066 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96236 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332432 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1466 : List ℕ := [53954, 290150, 93320, 329516, 67076, 185174, 106442, 224540, 137060, 255158, 97694, 215792, 32084, 268280, 228914, 347012]
private theorem cert_8_1466 : resolved 8 1466 :=
  combine 8 4 1466 12 (by decide) (by decide) (by decide) rfl roots_8_1466
    (by unfold block roots_8_1466; decide +kernel)
    (cover_cons (window 53954 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290150 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93320 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329516 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67076 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 185174 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106442 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 224540 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137060 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255158 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 97694 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 215792 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268280 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347012 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_494 : List ℕ := [17990, 254186, 214820, 332918, 31112, 149210, 109844, 346040, 22364, 140462, 61730, 179828, 153584, 271682, 192950, 311048]
private theorem cert_8_494 : resolved 8 494 :=
  combine 8 4 494 12 (by decide) (by decide) (by decide) rfl roots_8_494
    (by unfold block roots_8_494; decide +kernel)
    (cover_cons (window 17990 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 254186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 214820 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332918 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31112 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149210 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 109844 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22364 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140462 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 61730 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179828 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 153584 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192950 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 311048 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1952 : List ℕ := [45692, 281888, 85058, 321254, 150668, 268766, 190034, 308132, 128798, 246896, 89432, 207530, 76310, 312506, 115676, 351872]
private theorem cert_8_1952 : resolved 8 1952 :=
  combine 8 4 1952 12 (by decide) (by decide) (by decide) rfl roots_8_1952
    (by unfold block roots_8_1952; decide +kernel)
    (cover_cons (window 45692 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 281888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85058 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321254 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 150668 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268766 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 190034 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308132 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 128798 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 246896 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 89432 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 207530 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 76310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 312506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115676 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 351872 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_332 : List ℕ := [332, 118430, 39698, 157796, 131552, 249650, 170918, 289016, 162170, 280268, 201536, 319634, 57194, 293390, 96560, 332756]
private theorem cert_8_332 : resolved 8 332 :=
  combine 8 4 332 12 (by decide) (by decide) (by decide) rfl roots_8_332
    (by unfold block roots_8_332; decide +kernel)
    (cover_cons (window 332 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 118430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 39698 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 157796 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131552 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249650 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170918 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 289016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 162170 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 280268 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 201536 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 319634 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 57194 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 293390 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96560 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332756 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3248 : List ℕ := [3248, 121346, 42614, 160712, 29492, 265688, 226322, 344420, 64484, 182582, 103850, 221948, 195704, 313802, 235070, 353168]
private theorem cert_8_3248 : resolved 8 3248 :=
  combine 8 4 3248 12 (by decide) (by decide) (by decide) rfl roots_8_3248
    (by unfold block roots_8_3248; decide +kernel)
    (cover_cons (window 3248 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 121346 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 42614 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 160712 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 29492 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 265688 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 226322 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 344420 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64484 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 182582 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 103850 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 221948 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 195704 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 313802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 235070 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353168 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2762 : List ℕ := [125234, 243332, 85868, 203966, 20258, 256454, 217088, 335186, 11510, 247706, 50876, 287072, 24632, 142730, 63998, 182096]
private theorem cert_8_2762 : resolved 8 2762 :=
  combine 8 4 2762 12 (by decide) (by decide) (by decide) rfl roots_8_2762
    (by unfold block roots_8_2762; decide +kernel)
    (cover_cons (window 125234 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243332 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85868 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203966 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20258 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 256454 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 217088 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 335186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 11510 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 247706 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 50876 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 287072 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24632 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 142730 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63998 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 182096 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4220 : List ℕ := [21716, 139814, 61082, 179180, 152936, 271034, 192302, 310400, 183554, 301652, 222920, 341018, 78578, 314774, 117944, 354140]
private theorem cert_8_4220 : resolved 8 4220 :=
  combine 8 4 4220 12 (by decide) (by decide) (by decide) rfl roots_8_4220
    (by unfold block roots_8_4220; decide +kernel)
    (cover_cons (window 21716 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 139814 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 61082 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179180 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 152936 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271034 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192302 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 310400 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183554 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 301652 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 222920 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 341018 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314774 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 117944 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 354140 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_8 : List ℕ := [8, 1466, 494, 1952, 332, 3248, 2762, 4220]
private theorem cert_5_8 : resolved 5 8 :=
  combine 5 3 8 8 (by decide) (by decide) (by decide) rfl roots_5_8
    (by unfold block roots_5_8; decide +kernel)
    (cover_cons cert_8_8 (cover_cons cert_8_1466 (cover_cons cert_8_494 (cover_cons cert_8_1952 (cover_cons cert_8_332 (cover_cons cert_8_3248 (cover_cons cert_8_2762 (cover_cons cert_8_4220 (cover_nil 8)))))))))

private def roots_8_1478 : List ℕ := [119576, 237674, 158942, 277040, 14600, 132698, 53966, 172064, 49592, 167690, 88958, 207056, 154568, 272666, 193934, 312032]
private theorem cert_8_1478 : resolved 8 1478 :=
  combine 8 4 1478 12 (by decide) (by decide) (by decide) rfl roots_8_1478
    (by unfold block roots_8_1478; decide +kernel)
    (cover_cons (window 119576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 237674 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 158942 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 14600 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132698 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 53966 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172064 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 49592 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 167690 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 88958 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 207056 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 154568 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 272666 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 193934 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 312032 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2936 : List ℕ := [2936, 239132, 42302, 278498, 29180, 147278, 107912, 344108, 24806, 142904, 64172, 182270, 37928, 274124, 77294, 313490]
private theorem cert_8_2936 : resolved 8 2936 :=
  combine 8 4 2936 12 (by decide) (by decide) (by decide) rfl roots_8_2936
    (by unfold block roots_8_2936; decide +kernel)
    (cover_cons (window 2936 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 239132 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 42302 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 278498 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 29180 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 147278 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 107912 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 344108 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24806 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 142904 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64172 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 182270 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 37928 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 274124 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 77294 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 313490 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_992 : List ℕ := [992, 119090, 79724, 315920, 14114, 250310, 210944, 329042, 44732, 280928, 84098, 320294, 175952, 294050, 215318, 333416]
private theorem cert_8_992 : resolved 8 992 :=
  combine 8 4 992 12 (by decide) (by decide) (by decide) rfl roots_8_992
    (by unfold block roots_8_992; decide +kernel)
    (cover_cons (window 992 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 119090 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 79724 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315920 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 14114 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 250310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 210944 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329042 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 44732 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 280928 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84098 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 320294 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 175952 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 294050 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 215318 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 333416 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2450 : List ℕ := [120548, 238646, 81182, 199280, 186158, 304256, 225524, 343622, 46190, 164288, 85556, 203654, 151166, 269264, 190532, 308630]
private theorem cert_8_2450 : resolved 8 2450 :=
  combine 8 4 2450 12 (by decide) (by decide) (by decide) rfl roots_8_2450
    (by unfold block roots_8_2450; decide +kernel)
    (cover_cons (window 120548 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238646 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 81182 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199280 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 186158 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 304256 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225524 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343622 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 46190 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 164288 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85556 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203654 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 151166 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269264 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 190532 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308630 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2288 : List ℕ := [54776, 172874, 94142, 212240, 67898, 304094, 107264, 343460, 19784, 137882, 59150, 177248, 32906, 269102, 72272, 308468]
private theorem cert_8_2288 : resolved 8 2288 :=
  combine 8 4 2288 12 (by decide) (by decide) (by decide) rfl roots_8_2288
    (by unfold block roots_8_2288; decide +kernel)
    (cover_cons (window 54776 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172874 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94142 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 212240 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 304094 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 107264 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343460 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19784 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137882 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 59150 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177248 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32906 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269102 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 72272 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308468 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3746 : List ℕ := [43112, 279308, 82478, 318674, 174332, 292430, 213698, 331796, 8120, 244316, 47486, 283682, 139340, 257438, 178706, 296804]
private theorem cert_8_3746 : resolved 8 3746 :=
  combine 8 4 3746 12 (by decide) (by decide) (by decide) rfl roots_8_3746
    (by unfold block roots_8_3746; decide +kernel)
    (cover_cons (window 43112 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 279308 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 82478 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 318674 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 174332 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 292430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 213698 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 331796 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 8120 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 244316 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 47486 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 283682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 139340 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257438 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 178706 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296804 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2774 : List ℕ := [15896, 133994, 94628, 330824, 29018, 265214, 225848, 343946, 11522, 129620, 50888, 168986, 24644, 260840, 64010, 300206]
private theorem cert_8_2774 : resolved 8 2774 :=
  combine 8 4 2774 12 (by decide) (by decide) (by decide) rfl roots_8_2774
    (by unfold block roots_8_2774; decide +kernel)
    (cover_cons (window 15896 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133994 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94628 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330824 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 29018 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 265214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225848 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343946 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 11522 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 129620 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 50888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 168986 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24644 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 260840 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64010 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 300206 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4232 : List ℕ := [4232, 240428, 201062, 319160, 135452, 253550, 96086, 214184, 131078, 249176, 170444, 288542, 39224, 275420, 236054, 354152]
private theorem cert_8_4232 : resolved 8 4232 :=
  combine 8 4 4232 12 (by decide) (by decide) (by decide) rfl roots_8_4232
    (by unfold block roots_8_4232; decide +kernel)
    (cover_cons (window 4232 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 240428 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 201062 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 319160 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135452 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 253550 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 214184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131078 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249176 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170444 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288542 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 39224 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275420 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 236054 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 354152 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_20 : List ℕ := [1478, 2936, 992, 2450, 2288, 3746, 2774, 4232]
private theorem cert_5_20 : resolved 5 20 :=
  combine 5 3 20 8 (by decide) (by decide) (by decide) rfl roots_5_20
    (by unfold block roots_5_20; decide +kernel)
    (cover_cons cert_8_1478 (cover_cons cert_8_2936 (cover_cons cert_8_992 (cover_cons cert_8_2450 (cover_cons cert_8_2288 (cover_cons cert_8_3746 (cover_cons cert_8_2774 (cover_cons cert_8_4232 (cover_nil 8)))))))))

private def roots_8_24 : List ℕ := [39390, 275586, 78756, 196854, 13146, 249342, 91878, 209976, 21894, 258090, 100626, 218724, 35016, 271212, 74382, 192480]
private theorem cert_8_24 : resolved 8 24 :=
  combine 8 4 24 12 (by decide) (by decide) (by decide) rfl roots_8_24
    (by unfold block roots_8_24; decide +kernel)
    (cover_cons (window 39390 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275586 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78756 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 196854 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 13146 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249342 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 91878 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209976 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 21894 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258090 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100626 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218724 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 35016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271212 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 74382 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192480 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1482 : List ℕ := [158946, 277044, 80214, 316410, 132702, 250800, 93336, 329532, 137076, 255174, 97710, 333906, 150198, 268296, 71466, 307662]
private theorem cert_8_1482 : resolved 8 1482 :=
  combine 8 4 1482 12 (by decide) (by decide) (by decide) rfl roots_8_1482
    (by unfold block roots_8_1482; decide +kernel)
    (cover_cons (window 158946 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277044 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 316410 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132702 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 250800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93336 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329532 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137076 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255174 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 97710 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 333906 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 150198 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268296 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 71466 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 307662 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2454 : List ℕ := [2454, 120552, 199284, 317382, 15576, 133674, 173040, 291138, 19950, 138048, 177414, 295512, 190536, 308634, 111804, 348000]
private theorem cert_8_2454 : resolved 8 2454 :=
  combine 8 4 2454 12 (by decide) (by decide) (by decide) rfl roots_8_2454
    (by unfold block roots_8_2454; decide +kernel)
    (cover_cons (window 2454 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 120552 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199284 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317382 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 15576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133674 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 173040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 291138 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19950 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 138048 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177414 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 295512 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 190536 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308634 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 111804 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 348000 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3912 : List ℕ := [21408, 257604, 60774, 178872, 73896, 191994, 231360, 349458, 12660, 248856, 52026, 170124, 78270, 196368, 235734, 353832]
private theorem cert_8_3912 : resolved 8 3912 :=
  combine 8 4 3912 12 (by decide) (by decide) (by decide) rfl roots_8_3912
    (by unfold block roots_8_3912; decide +kernel)
    (cover_cons (window 21408 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257604 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60774 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 178872 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 73896 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 191994 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 231360 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 349458 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 12660 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 248856 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52026 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170124 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78270 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 196368 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 235734 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353832 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_186 : List ℕ := [186, 118284, 197016, 315114, 26430, 144528, 183894, 301992, 8934, 127032, 205764, 323862, 22056, 140154, 179520, 297618]
private theorem cert_8_186 : resolved 8 186 :=
  combine 8 4 186 12 (by decide) (by decide) (by decide) rfl roots_8_186
    (by unfold block roots_8_186; decide +kernel)
    (cover_cons (window 186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 118284 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315114 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144528 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183894 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 301992 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 8934 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 127032 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 205764 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 323862 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22056 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140154 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179520 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 297618 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1644 : List ℕ := [1644, 237840, 80376, 198474, 27888, 264084, 67254, 185352, 6018, 242214, 84750, 202848, 19140, 255336, 58506, 176604]
private theorem cert_8_1644 : resolved 8 1644 :=
  combine 8 4 1644 12 (by decide) (by decide) (by decide) rfl roots_8_1644
    (by unfold block roots_8_1644; decide +kernel)
    (cover_cons (window 1644 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 237840 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80376 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 27888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67254 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 185352 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 6018 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 242214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84750 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 202848 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19140 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255336 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 58506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 176604 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2130 : List ℕ := [159594, 277692, 80862, 317058, 146472, 264570, 107106, 343302, 163968, 282066, 85236, 321432, 137724, 255822, 98358, 334554]
private theorem cert_8_2130 : resolved 8 2130 :=
  combine 8 4 2130 12 (by decide) (by decide) (by decide) rfl roots_8_2130
    (by unfold block roots_8_2130; decide +kernel)
    (cover_cons (window 159594 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277692 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80862 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317058 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 146472 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264570 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 107106 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343302 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163968 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 282066 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85236 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321432 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137724 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255822 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 98358 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334554 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3588 : List ℕ := [47328, 165426, 204792, 322890, 21084, 139182, 217914, 336012, 25458, 143556, 222288, 340386, 38580, 156678, 196044, 314142]
private theorem cert_8_3588 : resolved 8 3588 :=
  combine 8 4 3588 12 (by decide) (by decide) (by decide) rfl roots_8_3588
    (by unfold block roots_8_3588; decide +kernel)
    (cover_cons (window 47328 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 165426 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 204792 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 322890 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 21084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 139182 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 217914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 336012 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 25458 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 143556 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 222288 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 340386 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 38580 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156678 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 196044 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314142 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_24 : List ℕ := [24, 1482, 2454, 3912, 186, 1644, 2130, 3588]
private theorem cert_5_24 : resolved 5 24 :=
  combine 5 3 24 8 (by decide) (by decide) (by decide) rfl roots_5_24
    (by unfold block roots_5_24; decide +kernel)
    (cover_cons cert_8_24 (cover_cons cert_8_1482 (cover_cons cert_8_2454 (cover_cons cert_8_3912 (cover_cons cert_8_186 (cover_cons cert_8_1644 (cover_cons cert_8_2130 (cover_cons cert_8_3588 (cover_nil 8)))))))))

private def roots_8_26 : List ℕ := [39392, 275588, 78758, 314954, 144368, 262466, 183734, 301832, 139994, 258092, 100628, 218726, 35018, 271214, 231848, 349946]
private theorem cert_8_26 : resolved 8 26 :=
  combine 8 4 26 12 (by decide) (by decide) (by decide) rfl roots_8_26
    (by unfold block roots_8_26; decide +kernel)
    (cover_cons (window 39392 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275588 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78758 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314954 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144368 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 262466 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183734 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 301832 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 139994 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258092 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100628 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218726 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 35018 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 231848 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 349946 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2942 : List ℕ := [125414, 243512, 86048, 204146, 20438, 256634, 217268, 335366, 129788, 247886, 169154, 287252, 24812, 261008, 64178, 300374]
private theorem cert_8_2942 : resolved 8 2942 :=
  combine 8 4 2942 12 (by decide) (by decide) (by decide) rfl roots_8_2942
    (by unfold block roots_8_2942; decide +kernel)
    (cover_cons (window 125414 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243512 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 86048 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 204146 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20438 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 256634 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 217268 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 335366 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 129788 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 247886 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 169154 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 287252 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24812 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 261008 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64178 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 300374 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2456 : List ℕ := [2456, 238652, 199286, 317384, 15578, 133676, 94310, 330506, 6830, 243026, 46196, 282392, 19952, 138050, 59318, 177416]
private theorem cert_8_2456 : resolved 8 2456 :=
  combine 8 4 2456 12 (by decide) (by decide) (by decide) rfl roots_8_2456
    (by unfold block roots_8_2456; decide +kernel)
    (cover_cons (window 2456 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238652 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199286 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317384 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 15578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133676 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 6830 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243026 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 46196 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 282392 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19952 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 138050 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 59318 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177416 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3914 : List ℕ := [17036, 253232, 213866, 331964, 30158, 148256, 108890, 345086, 21410, 257606, 60776, 296972, 34532, 152630, 73898, 191996]
private theorem cert_8_3914 : resolved 8 3914 :=
  combine 8 4 3914 12 (by decide) (by decide) (by decide) rfl roots_8_3914
    (by unfold block roots_8_3914; decide +kernel)
    (cover_cons (window 17036 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 253232 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 213866 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 331964 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 30158 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 148256 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 108890 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 345086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 21410 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257606 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60776 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296972 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 34532 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 152630 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 73898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 191996 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_188 : List ℕ := [13310, 249506, 52676, 288872, 26432, 144530, 65798, 183896, 8936, 245132, 205766, 323864, 22058, 140156, 100790, 336986]
private theorem cert_8_188 : resolved 8 188 :=
  combine 8 4 188 12 (by decide) (by decide) (by decide) rfl roots_8_188
    (by unfold block roots_8_188; decide +kernel)
    (cover_cons (window 13310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52676 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288872 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26432 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144530 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 65798 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183896 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 8936 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 245132 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 205766 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 323864 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22058 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140156 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100790 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 336986 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1646 : List ℕ := [41012, 159110, 80378, 198476, 27890, 264086, 67256, 303452, 23516, 259712, 220346, 338444, 36638, 154736, 115370, 351566]
private theorem cert_8_1646 : resolved 8 1646 :=
  combine 8 4 1646 12 (by decide) (by decide) (by decide) rfl roots_8_1646
    (by unfold block roots_8_1646; decide +kernel)
    (cover_cons (window 41012 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 159110 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80378 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198476 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 27890 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67256 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303452 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 23516 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 259712 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 220346 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 338444 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36638 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 154736 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115370 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 351566 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1160 : List ℕ := [136754, 254852, 97388, 215486, 31778, 267974, 228608, 346706, 141128, 259226, 180494, 298592, 36152, 272348, 75518, 311714]
private theorem cert_8_1160 : resolved 8 1160 :=
  combine 8 4 1160 12 (by decide) (by decide) (by decide) rfl roots_8_1160
    (by unfold block roots_8_1160; decide +kernel)
    (cover_cons (window 136754 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 254852 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 97388 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 215486 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31778 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 267974 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228608 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346706 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 141128 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 259226 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 180494 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 298592 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36152 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 272348 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 75518 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 311714 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4076 : List ℕ := [122174, 240272, 82808, 200906, 17198, 253394, 214028, 332126, 126548, 244646, 165914, 284012, 21572, 257768, 60938, 297134]
private theorem cert_8_4076 : resolved 8 4076 :=
  combine 8 4 4076 12 (by decide) (by decide) (by decide) rfl roots_8_4076
    (by unfold block roots_8_4076; decide +kernel)
    (cover_cons (window 122174 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 240272 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 82808 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 200906 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 17198 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 253394 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 214028 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332126 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 126548 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 244646 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 165914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 284012 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 21572 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257768 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60938 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 297134 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_26 : List ℕ := [26, 2942, 2456, 3914, 188, 1646, 1160, 4076]
private theorem cert_5_26 : resolved 5 26 :=
  combine 5 3 26 8 (by decide) (by decide) (by decide) rfl roots_5_26
    (by unfold block roots_5_26; decide +kernel)
    (cover_cons cert_8_26 (cover_cons cert_8_2942 (cover_cons cert_8_2456 (cover_cons cert_8_3914 (cover_cons cert_8_188 (cover_cons cert_8_1646 (cover_cons cert_8_1160 (cover_cons cert_8_4076 (cover_nil 8)))))))))

private def roots_8_1514 : List ℕ := [123986, 242084, 84620, 202718, 19010, 137108, 97742, 333938, 167726, 285824, 207092, 325190, 62750, 180848, 102116, 220214]
private theorem cert_8_1514 : resolved 8 1514 :=
  combine 8 4 1514 12 (by decide) (by decide) (by decide) rfl roots_8_1514
    (by unfold block roots_8_1514; decide +kernel)
    (cover_cons (window 123986 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 242084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84620 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 202718 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19010 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137108 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 97742 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 333938 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 167726 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 285824 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 207092 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 325190 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 62750 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 180848 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 102116 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 220214 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2972 : List ℕ := [7346, 125444, 46712, 164810, 151688, 269786, 112322, 230420, 129818, 247916, 90452, 208550, 195428, 313526, 234794, 352892]
private theorem cert_8_2972 : resolved 8 2972 :=
  combine 8 4 2972 12 (by decide) (by decide) (by decide) rfl roots_8_2972
    (by unfold block roots_8_2972; decide +kernel)
    (cover_cons (window 7346 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 125444 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 46712 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 164810 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 151688 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269786 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 112322 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 230420 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 129818 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 247916 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 90452 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 208550 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 195428 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 313526 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 234794 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 352892 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1028 : List ℕ := [158492, 276590, 197858, 315956, 53516, 171614, 92882, 210980, 9776, 127874, 88508, 324704, 75386, 193484, 114752, 232850]
private theorem cert_8_1028 : resolved 8 1028 :=
  combine 8 4 1028 12 (by decide) (by decide) (by decide) rfl roots_8_1028
    (by unfold block roots_8_1028; decide +kernel)
    (cover_cons (window 158492 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 276590 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197858 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315956 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 53516 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 171614 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 92882 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 210980 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 9776 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 127874 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 88508 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 324704 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 75386 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 193484 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 114752 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 232850 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2486 : List ℕ := [120584, 238682, 81218, 199316, 186194, 304292, 225560, 343658, 142454, 260552, 103088, 221186, 37478, 155576, 116210, 352406]
private theorem cert_8_2486 : resolved 8 2486 :=
  combine 8 4 2486 12 (by decide) (by decide) (by decide) rfl roots_8_2486
    (by unfold block roots_8_2486; decide +kernel)
    (cover_cons (window 120584 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 81218 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199316 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 186194 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 304292 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225560 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343658 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 142454 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 260552 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 103088 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 221186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 37478 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 155576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 116210 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 352406 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_218 : List ℕ := [13340, 131438, 92072, 328268, 26462, 262658, 223292, 341390, 8966, 245162, 48332, 284528, 140186, 258284, 179552, 297650]
private theorem cert_8_218 : resolved 8 218 :=
  combine 8 4 218 12 (by decide) (by decide) (by decide) rfl roots_8_218
    (by unfold block roots_8_218; decide +kernel)
    (cover_cons (window 13340 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131438 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 92072 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 328268 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26462 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 262658 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 223292 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 341390 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 8966 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 245162 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 48332 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 284528 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258284 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179552 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 297650 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1676 : List ℕ := [1676, 119774, 41042, 159140, 14798, 250994, 54164, 290360, 167888, 285986, 207254, 325352, 36668, 272864, 76034, 312230]
private theorem cert_8_1676 : resolved 8 1676 :=
  combine 8 4 1676 12 (by decide) (by decide) (by decide) rfl roots_8_1676
    (by unfold block roots_8_1676; decide +kernel)
    (cover_cons (window 1676 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 119774 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 41042 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 159140 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 14798 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 250994 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 54164 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290360 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 167888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 285986 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 207254 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 325352 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36668 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 272864 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 76034 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 312230 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1190 : List ℕ := [40556, 276752, 79922, 316118, 27434, 145532, 66800, 184898, 5564, 123662, 44930, 163028, 149906, 268004, 110540, 228638]
private theorem cert_8_1190 : resolved 8 1190 :=
  combine 8 4 1190 12 (by decide) (by decide) (by decide) rfl roots_8_1190
    (by unfold block roots_8_1190; decide +kernel)
    (cover_cons (window 40556 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 276752 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 79922 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 316118 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 27434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145532 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 184898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 5564 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 123662 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 44930 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163028 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149906 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268004 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 110540 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228638 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4106 : List ℕ := [122204, 240302, 82838, 200936, 17228, 135326, 95960, 332156, 12854, 249050, 52220, 288416, 39098, 157196, 117830, 354026]
private theorem cert_8_4106 : resolved 8 4106 :=
  combine 8 4 4106 12 (by decide) (by decide) (by decide) rfl roots_8_4106
    (by unfold block roots_8_4106; decide +kernel)
    (cover_cons (window 122204 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 240302 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 82838 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 200936 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 17228 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135326 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 95960 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332156 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 12854 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249050 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52220 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288416 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 39098 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 157196 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 117830 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 354026 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_56 : List ℕ := [1514, 2972, 1028, 2486, 218, 1676, 1190, 4106]
private theorem cert_5_56 : resolved 5 56 :=
  combine 5 3 56 8 (by decide) (by decide) (by decide) rfl roots_5_56
    (by unfold block roots_5_56; decide +kernel)
    (cover_cons cert_8_1514 (cover_cons cert_8_2972 (cover_cons cert_8_1028 (cover_cons cert_8_2486 (cover_cons cert_8_218 (cover_cons cert_8_1676 (cover_cons cert_8_1190 (cover_cons cert_8_4106 (cover_nil 8)))))))))

private def roots_8_2006 : List ℕ := [41372, 277568, 80738, 316934, 146348, 264446, 185714, 303812, 124478, 242576, 85112, 203210, 71990, 308186, 111356, 347552]
private theorem cert_8_2006 : resolved 8 2006 :=
  combine 8 4 2006 12 (by decide) (by decide) (by decide) rfl roots_8_2006
    (by unfold block roots_8_2006; decide +kernel)
    (cover_cons (window 41372 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277568 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80738 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 316934 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 146348 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264446 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 185714 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303812 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 124478 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 242576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85112 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203210 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 71990 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 111356 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347552 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3464 : List ℕ := [3464, 121562, 82196, 318392, 134684, 252782, 95318, 213416, 125936, 244034, 165302, 283400, 20960, 257156, 60326, 296522]
private theorem cert_8_3464 : resolved 8 3464 :=
  combine 8 4 3464 12 (by decide) (by decide) (by decide) rfl roots_8_3464
    (by unfold block roots_8_3464; decide +kernel)
    (cover_cons (window 3464 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 121562 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 82196 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 318392 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 134684 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 252782 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 95318 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 213416 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 125936 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 244034 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 165302 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 283400 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20960 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257156 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60326 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296522 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2492 : List ℕ := [124964, 243062, 85598, 203696, 19988, 256184, 216818, 334916, 11240, 247436, 50606, 286802, 24362, 142460, 63728, 181826]
private theorem cert_8_2492 : resolved 8 2492 :=
  combine 8 4 2492 12 (by decide) (by decide) (by decide) rfl roots_8_2492
    (by unfold block roots_8_2492; decide +kernel)
    (cover_cons (window 124964 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243062 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85598 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203696 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19988 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 256184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 216818 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334916 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 11240 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 247436 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 50606 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 286802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24362 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 142460 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63728 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 181826 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3950 : List ℕ := [21446, 257642, 60812, 297008, 34568, 152666, 73934, 192032, 65186, 183284, 104552, 222650, 196406, 314504, 235772, 353870]
private theorem cert_8_3950 : resolved 8 3950 :=
  combine 8 4 3950 12 (by decide) (by decide) (by decide) rfl roots_8_3950
    (by unfold block roots_8_3950; decide +kernel)
    (cover_cons (window 21446 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257642 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60812 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 297008 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 34568 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 152666 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 73934 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192032 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 65186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183284 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 104552 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 222650 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 196406 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314504 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 235772 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353870 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_386 : List ℕ := [131606, 249704, 170972, 289070, 26630, 262826, 65996, 302192, 9134, 127232, 87866, 324062, 140354, 258452, 100988, 219086]
private theorem cert_8_386 : resolved 8 386 :=
  combine 8 4 386 12 (by decide) (by decide) (by decide) rfl roots_8_386
    (by unfold block roots_8_386; decide +kernel)
    (cover_cons (window 131606 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249704 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170972 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 289070 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26630 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 262826 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 65996 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302192 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 9134 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 127232 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 87866 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 324062 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140354 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258452 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100988 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 219086 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1844 : List ℕ := [119942, 238040, 80576, 198674, 67454, 303650, 106820, 343016, 141812, 259910, 181178, 299276, 36836, 273032, 76202, 312398]
private theorem cert_8_1844 : resolved 8 1844 :=
  combine 8 4 1844 12 (by decide) (by decide) (by decide) rfl roots_8_1844
    (by unfold block roots_8_1844; decide +kernel)
    (cover_cons (window 119942 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198674 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67454 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303650 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106820 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 141812 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 259910 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 181178 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 299276 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36836 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 273032 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 76202 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 312398 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_872 : List ℕ := [158336, 276434, 197702, 315800, 27116, 145214, 66482, 184580, 5246, 123344, 83978, 320174, 188954, 307052, 228320, 346418]
private theorem cert_8_872 : resolved 8 872 :=
  combine 8 4 872 12 (by decide) (by decide) (by decide) rfl roots_8_872
    (by unfold block roots_8_872; decide +kernel)
    (cover_cons (window 158336 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 276434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197702 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 27116 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66482 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 184580 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 5246 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 123344 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 83978 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 320174 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 188954 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 307052 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228320 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346418 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2330 : List ℕ := [2330, 238526, 199160, 317258, 15452, 133550, 94184, 330380, 6704, 124802, 46070, 164168, 137924, 256022, 177290, 295388]
private theorem cert_8_2330 : resolved 8 2330 :=
  combine 8 4 2330 12 (by decide) (by decide) (by decide) rfl roots_8_2330
    (by unfold block roots_8_2330; decide +kernel)
    (cover_cons (window 2330 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238526 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199160 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317258 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 15452 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133550 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330380 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 6704 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 124802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 46070 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 164168 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137924 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 256022 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177290 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 295388 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_62 : List ℕ := [2006, 3464, 2492, 3950, 386, 1844, 872, 2330]
private theorem cert_5_62 : resolved 5 62 :=
  combine 5 3 62 8 (by decide) (by decide) (by decide) rfl roots_5_62
    (by unfold block roots_5_62; decide +kernel)
    (cover_cons cert_8_2006 (cover_cons cert_8_3464 (cover_cons cert_8_2492 (cover_cons cert_8_3950 (cover_cons cert_8_386 (cover_cons cert_8_1844 (cover_cons cert_8_872 (cover_cons cert_8_2330 (cover_nil 8)))))))))

private def roots_8_72 : List ℕ := [118170, 236268, 78804, 315000, 13194, 249390, 52560, 170658, 175032, 293130, 96300, 332496, 30690, 266886, 109422, 227520]
private theorem cert_8_72 : resolved 8 72 :=
  combine 8 4 72 12 (by decide) (by decide) (by decide) rfl roots_8_72
    (by unfold block roots_8_72; decide +kernel)
    (cover_cons (window 118170 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 236268 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78804 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315000 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 13194 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249390 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52560 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170658 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 175032 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 293130 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96300 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332496 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 30690 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 266886 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 109422 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 227520 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2988 : List ℕ := [7362, 243558, 46728, 164826, 177948, 296046, 99216, 335412, 24858, 261054, 103590, 221688, 37980, 156078, 195444, 313542]
private theorem cert_8_2988 : resolved 8 2988 :=
  combine 8 4 2988 12 (by decide) (by decide) (by decide) rfl roots_8_2988
    (by unfold block roots_8_2988; decide +kernel)
    (cover_cons (window 7362 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243558 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 46728 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 164826 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177948 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296046 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 99216 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 335412 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24858 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 261054 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 103590 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 221688 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 37980 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156078 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 195444 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 313542 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1044 : List ℕ := [1044, 237240, 79776, 197874, 14166, 132264, 171630, 289728, 22914, 141012, 219744, 337842, 154134, 272232, 75402, 311598]
private theorem cert_8_1044 : resolved 8 1044 :=
  combine 8 4 1044 12 (by decide) (by decide) (by decide) rfl roots_8_1044
    (by unfold block roots_8_1044; decide +kernel)
    (cover_cons (window 1044 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 237240 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 79776 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197874 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 14166 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132264 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 171630 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 289728 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 141012 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 219744 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 337842 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 154134 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 272232 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 75402 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 311598 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2502 : List ℕ := [54990, 291186, 94356, 212454, 28746, 146844, 225576, 343674, 6876, 243072, 85608, 203706, 151218, 269316, 72486, 308682]
private theorem cert_8_2502 : resolved 8 2502 :=
  combine 8 4 2502 12 (by decide) (by decide) (by decide) rfl roots_8_2502
    (by unfold block roots_8_2502; decide +kernel)
    (cover_cons (window 54990 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 291186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94356 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 212454 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 28746 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 146844 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225576 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343674 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 6876 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243072 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85608 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203706 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 151218 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269316 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 72486 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308682 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1854 : List ℕ := [14976, 133074, 172440, 290538, 67464, 303660, 106830, 224928, 163692, 281790, 84960, 321156, 32472, 150570, 229302, 347400]
private theorem cert_8_1854 : resolved 8 1854 :=
  combine 8 4 1854 12 (by decide) (by decide) (by decide) rfl roots_8_1854
    (by unfold block roots_8_1854; decide +kernel)
    (cover_cons (window 14976 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133074 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172440 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290538 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67464 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303660 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106830 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 224928 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163692 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 281790 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84960 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321156 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32472 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 150570 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 229302 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347400 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3312 : List ℕ := [7686, 243882, 86418, 204516, 20808, 138906, 178272, 296370, 64548, 300744, 103914, 222012, 38304, 156402, 235134, 353232]
private theorem cert_8_3312 : resolved 8 3312 :=
  combine 8 4 3312 12 (by decide) (by decide) (by decide) rfl roots_8_3312
    (by unfold block roots_8_3312; decide +kernel)
    (cover_cons (window 7686 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243882 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 86418 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 204516 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20808 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 138906 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 178272 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296370 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64548 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 300744 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 103914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 222012 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 38304 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156402 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 235134 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353232 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_882 : List ℕ := [162720, 280818, 83988, 320184, 31500, 149598, 228330, 346428, 9630, 245826, 88362, 206460, 22752, 140850, 180216, 298314]
private theorem cert_8_882 : resolved 8 882 :=
  combine 8 4 882 12 (by decide) (by decide) (by decide) rfl roots_8_882
    (by unfold block roots_8_882; decide +kernel)
    (cover_cons (window 162720 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 280818 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 83988 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 320184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31500 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149598 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 228330 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346428 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 9630 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 245826 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 88362 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 206460 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22752 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140850 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 180216 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 298314 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3798 : List ℕ := [16920, 135018, 174384, 292482, 69408, 305604, 108774, 226872, 12546, 248742, 91278, 209376, 156888, 274986, 78156, 314352]
private theorem cert_8_3798 : resolved 8 3798 :=
  combine 8 4 3798 12 (by decide) (by decide) (by decide) rfl roots_8_3798
    (by unfold block roots_8_3798; decide +kernel)
    (cover_cons (window 16920 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135018 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 174384 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 292482 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 69408 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 305604 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 108774 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 226872 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 12546 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 248742 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 91278 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209376 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 274986 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78156 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314352 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_72 : List ℕ := [72, 2988, 1044, 2502, 1854, 3312, 882, 3798]
private theorem cert_5_72 : resolved 5 72 :=
  combine 5 3 72 8 (by decide) (by decide) (by decide) rfl roots_5_72
    (by unfold block roots_5_72; decide +kernel)
    (cover_cons cert_8_72 (cover_cons cert_8_2988 (cover_cons cert_8_1044 (cover_cons cert_8_2502 (cover_cons cert_8_1854 (cover_cons cert_8_3312 (cover_cons cert_8_882 (cover_cons cert_8_3798 (cover_nil 8)))))))))

private def roots_8_560 : List ℕ := [560, 236756, 197390, 315488, 66170, 302366, 105536, 341732, 162398, 280496, 201764, 319862, 31178, 267374, 70544, 306740]
private theorem cert_8_560 : resolved 8 560 :=
  combine 8 4 560 12 (by decide) (by decide) (by decide) rfl roots_8_560
    (by unfold block roots_8_560; decide +kernel)
    (cover_cons (window 560 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 236756 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197390 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315488 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66170 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302366 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 105536 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 341732 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 162398 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 280496 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 201764 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 319862 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31178 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 267374 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 70544 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 306740 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2018 : List ℕ := [54506, 172604, 93872, 211970, 67628, 303824, 106994, 343190, 19514, 137612, 58880, 176978, 32636, 268832, 72002, 308198]
private theorem cert_8_2018 : resolved 8 2018 :=
  combine 8 4 2018 12 (by decide) (by decide) (by decide) rfl roots_8_2018
    (by unfold block roots_8_2018; decide +kernel)
    (cover_cons (window 54506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172604 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93872 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 211970 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67628 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303824 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106994 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343190 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19514 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137612 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 58880 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 176978 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32636 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268832 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 72002 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308198 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1046 : List ℕ := [119144, 237242, 79778, 197876, 184754, 302852, 224120, 342218, 22916, 259112, 219746, 337844, 154136, 272234, 114770, 232868]
private theorem cert_8_1046 : resolved 8 1046 :=
  combine 8 4 1046 12 (by decide) (by decide) (by decide) rfl roots_8_1046
    (by unfold block roots_8_1046; decide +kernel)
    (cover_cons (window 119144 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 237242 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 79778 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197876 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 184754 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302852 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 224120 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 342218 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22916 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 259112 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 219746 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 337844 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 154136 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 272234 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 114770 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 232868 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2504 : List ℕ := [54992, 291188, 94358, 330554, 186212, 304310, 225578, 343676, 11252, 129350, 89984, 326180, 24374, 260570, 221204, 339302]
private theorem cert_8_2504 : resolved 8 2504 :=
  combine 8 4 2504 12 (by decide) (by decide) (by decide) rfl roots_8_2504
    (by unfold block roots_8_2504; decide +kernel)
    (cover_cons (window 54992 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 291188 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94358 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330554 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 186212 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 304310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343676 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 11252 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 129350 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 89984 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 326180 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24374 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 260570 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 221204 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 339302 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1856 : List ℕ := [14978, 133076, 54344, 172442, 28100, 264296, 67466, 303662, 19352, 137450, 98084, 334280, 32474, 268670, 229304, 347402]
private theorem cert_8_1856 : resolved 8 1856 :=
  combine 8 4 1856 12 (by decide) (by decide) (by decide) rfl roots_8_1856
    (by unfold block roots_8_1856; decide +kernel)
    (cover_cons (window 14978 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133076 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 54344 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172442 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 28100 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264296 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67466 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303662 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19352 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137450 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 98084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334280 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268670 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 229304 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347402 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3314 : List ℕ := [121412, 239510, 160778, 278876, 16436, 134534, 55802, 173900, 125786, 243884, 86420, 204518, 20810, 138908, 99542, 335738]
private theorem cert_8_3314 : resolved 8 3314 :=
  combine 8 4 3314 12 (by decide) (by decide) (by decide) rfl roots_8_3314
    (by unfold block roots_8_3314; decide +kernel)
    (cover_cons (window 121412 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 239510 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 160778 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 278876 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 16436 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 134534 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 55802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 173900 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 125786 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243884 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 86420 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 204518 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20810 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 138908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 99542 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 335738 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2342 : List ℕ := [15464, 133562, 54830, 172928, 28586, 264782, 67952, 304148, 50456, 168554, 89822, 207920, 63578, 299774, 102944, 339140]
private theorem cert_8_2342 : resolved 8 2342 :=
  combine 8 4 2342 12 (by decide) (by decide) (by decide) rfl roots_8_2342
    (by unfold block roots_8_2342; decide +kernel)
    (cover_cons (window 15464 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133562 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 54830 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172928 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 28586 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264782 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67952 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 304148 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 50456 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 168554 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 89822 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 207920 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 299774 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 102944 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 339140 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3800 : List ℕ := [121898, 239996, 161264, 279362, 16922, 135020, 56288, 174386, 51914, 170012, 91280, 209378, 156890, 274988, 196256, 314354]
private theorem cert_8_3800 : resolved 8 3800 :=
  combine 8 4 3800 12 (by decide) (by decide) (by decide) rfl roots_8_3800
    (by unfold block roots_8_3800; decide +kernel)
    (cover_cons (window 121898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 239996 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 161264 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 279362 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 16922 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135020 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 56288 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 174386 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 51914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170012 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 91280 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209378 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156890 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 274988 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 196256 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314354 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_74 : List ℕ := [560, 2018, 1046, 2504, 1856, 3314, 2342, 3800]
private theorem cert_5_74 : resolved 5 74 :=
  combine 5 3 74 8 (by decide) (by decide) (by decide) rfl roots_5_74
    (by unfold block roots_5_74; decide +kernel)
    (cover_cons cert_8_560 (cover_cons cert_8_2018 (cover_cons cert_8_1046 (cover_cons cert_8_2504 (cover_cons cert_8_1856 (cover_cons cert_8_3314 (cover_cons cert_8_2342 (cover_cons cert_8_3800 (cover_nil 8)))))))))

private def roots_8_240 : List ℕ := [39606, 275802, 78972, 197070, 13362, 249558, 92094, 210192, 22110, 258306, 100842, 218940, 35232, 271428, 74598, 192696]
private theorem cert_8_240 : resolved 8 240 :=
  combine 8 4 240 12 (by decide) (by decide) (by decide) rfl roots_8_240
    (by unfold block roots_8_240; decide +kernel)
    (cover_cons (window 39606 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275802 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78972 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197070 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 13362 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249558 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 92094 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 210192 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22110 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258306 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100842 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218940 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 35232 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271428 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 74598 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192696 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1698 : List ℕ := [41064, 159162, 198528, 316626, 14820, 132918, 211650, 329748, 19194, 137292, 216024, 334122, 32316, 150414, 189780, 307878]
private theorem cert_8_1698 : resolved 8 1698 :=
  combine 8 4 1698 12 (by decide) (by decide) (by decide) rfl roots_8_1698
    (by unfold block roots_8_1698; decide +kernel)
    (cover_cons (window 41064 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 159162 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198528 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 316626 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 14820 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132918 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 211650 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329748 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19194 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137292 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 216024 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334122 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32316 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 150414 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 189780 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 307878 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2184 : List ℕ := [2184, 120282, 199014, 317112, 15306, 133404, 172770, 290868, 19680, 137778, 177144, 295242, 190266, 308364, 111534, 347730]
private theorem cert_8_2184 : resolved 8 2184 :=
  combine 8 4 2184 12 (by decide) (by decide) (by decide) rfl roots_8_2184
    (by unfold block roots_8_2184; decide +kernel)
    (cover_cons (window 2184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 120282 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199014 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317112 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 15306 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133404 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172770 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290868 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19680 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137778 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177144 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 295242 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 190266 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308364 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 111534 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347730 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3642 : List ℕ := [139236, 257334, 60504, 296700, 73626, 309822, 112992, 231090, 130488, 248586, 51756, 287952, 78000, 314196, 117366, 235464]
private theorem cert_8_3642 : resolved 8 3642 :=
  combine 8 4 3642 12 (by decide) (by decide) (by decide) rfl roots_8_3642
    (by unfold block roots_8_3642; decide +kernel)
    (cover_cons (window 139236 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257334 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60504 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296700 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 73626 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 309822 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 112992 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 231090 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 130488 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 248586 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 51756 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 287952 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78000 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314196 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 117366 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 235464 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2346 : List ℕ := [54834, 172932, 212298, 330396, 28590, 146688, 225420, 343518, 46086, 164184, 203550, 321648, 32964, 151062, 229794, 347892]
private theorem cert_8_2346 : resolved 8 2346 :=
  combine 8 4 2346 12 (by decide) (by decide) (by decide) rfl roots_8_2346
    (by unfold block roots_8_2346; decide +kernel)
    (cover_cons (window 54834 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172932 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 212298 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330396 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 28590 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 146688 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225420 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343518 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 46086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 164184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203550 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321648 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32964 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 151062 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 229794 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347892 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3804 : List ℕ := [165642, 283740, 86910, 323106, 152520, 270618, 113154, 349350, 170016, 288114, 91284, 327480, 143772, 261870, 104406, 340602]
private theorem cert_8_3804 : resolved 8 3804 :=
  combine 8 4 3804 12 (by decide) (by decide) (by decide) rfl roots_8_3804
    (by unfold block roots_8_3804; decide +kernel)
    (cover_cons (window 165642 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 283740 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 86910 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 323106 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 152520 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 270618 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 113154 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 349350 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288114 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 91284 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 327480 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 143772 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 261870 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 104406 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 340602 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1374 : List ℕ := [132594, 250692, 93228, 329424, 145716, 263814, 66984, 303180, 123846, 241944, 84480, 320676, 150090, 268188, 71358, 307554]
private theorem cert_8_1374 : resolved 8 1374 :=
  combine 8 4 1374 12 (by decide) (by decide) (by decide) rfl roots_8_1374
    (by unfold block roots_8_1374; decide +kernel)
    (cover_cons (window 132594 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 250692 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93228 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329424 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145716 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 263814 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66984 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303180 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 123846 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 241944 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84480 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 320676 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 150090 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268188 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 71358 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 307554 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4290 : List ℕ := [8664, 126762, 205494, 323592, 34908, 153006, 192372, 310470, 13038, 131136, 209868, 327966, 26160, 144258, 183624, 301722]
private theorem cert_8_4290 : resolved 8 4290 :=
  combine 8 4 4290 12 (by decide) (by decide) (by decide) rfl roots_8_4290
    (by unfold block roots_8_4290; decide +kernel)
    (cover_cons (window 8664 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 126762 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 205494 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 323592 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 34908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 153006 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192372 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 310470 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 13038 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131136 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209868 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 327966 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26160 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144258 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183624 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 301722 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_78 : List ℕ := [240, 1698, 2184, 3642, 2346, 3804, 1374, 4290]
private theorem cert_5_78 : resolved 5 78 :=
  combine 5 3 78 8 (by decide) (by decide) (by decide) rfl roots_5_78
    (by unfold block roots_5_78; decide +kernel)
    (cover_cons cert_8_240 (cover_cons cert_8_1698 (cover_cons cert_8_2184 (cover_cons cert_8_3642 (cover_cons cert_8_2346 (cover_cons cert_8_3804 (cover_cons cert_8_1374 (cover_cons cert_8_4290 (cover_nil 8)))))))))

private def roots_8_80 : List ℕ := [13202, 249398, 52568, 288764, 26324, 144422, 65690, 183788, 8828, 245024, 205658, 323756, 21950, 140048, 100682, 336878]
private theorem cert_8_80 : resolved 8 80 :=
  combine 8 4 80 12 (by decide) (by decide) (by decide) rfl roots_8_80
    (by unfold block roots_8_80; decide +kernel)
    (cover_cons (window 13202 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 249398 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52568 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288764 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26324 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144422 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 65690 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183788 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 8828 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 245024 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 205658 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 323756 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 21950 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140048 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 336878 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2996 : List ℕ := [125468, 243566, 86102, 204200, 72980, 309176, 112346, 348542, 129842, 247940, 169208, 287306, 37988, 156086, 116720, 352916]
private theorem cert_8_2996 : resolved 8 2996 :=
  combine 8 4 2996 12 (by decide) (by decide) (by decide) rfl roots_8_2996
    (by unfold block roots_8_2996; decide +kernel)
    (cover_cons (window 125468 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243566 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 86102 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 204200 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 72980 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 309176 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 112346 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 348542 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 129842 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 247940 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 169208 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 287306 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 37988 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 116720 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 352916 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_566 : List ℕ := [171152, 289250, 210518, 328616, 66176, 302372, 105542, 341738, 18062, 254258, 214892, 332990, 31184, 149282, 109916, 346112]
private theorem cert_8_566 : resolved 8 566 :=
  combine 8 4 566 12 (by decide) (by decide) (by decide) rfl roots_8_566
    (by unfold block roots_8_566; decide +kernel)
    (cover_cons (window 171152 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 289250 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 210518 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 328616 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66176 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302372 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 105542 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 341738 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 18062 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 254258 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 214892 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332990 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31184 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149282 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 109916 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346112 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3482 : List ℕ := [3482, 121580, 82214, 318410, 134702, 252800, 95336, 213434, 51596, 169694, 90962, 209060, 38474, 274670, 77840, 314036]
private theorem cert_8_3482 : resolved 8 3482 :=
  combine 8 4 3482 12 (by decide) (by decide) (by decide) rfl roots_8_3482
    (by unfold block roots_8_3482; decide +kernel)
    (cover_cons (window 3482 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 121580 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 82214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 318410 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 134702 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 252800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 95336 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 213434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 51596 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 169694 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 90962 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209060 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 38474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 274670 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 77840 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 314036 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_242 : List ℕ := [39608, 275804, 78974, 315170, 144584, 262682, 183950, 302048, 140210, 258308, 100844, 218942, 35234, 271430, 232064, 350162]
private theorem cert_8_242 : resolved 8 242 :=
  combine 8 4 242 12 (by decide) (by decide) (by decide) rfl roots_8_242
    (by unfold block roots_8_242; decide +kernel)
    (cover_cons (window 39608 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275804 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78974 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315170 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144584 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 262682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183950 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302048 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140210 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258308 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100844 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218942 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 35234 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 232064 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 350162 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1700 : List ℕ := [41066, 159164, 80432, 198530, 172286, 290384, 211652, 329750, 128546, 246644, 167912, 286010, 36692, 154790, 115424, 351620]
private theorem cert_8_1700 : resolved 8 1700 :=
  combine 8 4 1700 12 (by decide) (by decide) (by decide) rfl roots_8_1700
    (by unfold block roots_8_1700; decide +kernel)
    (cover_cons (window 41066 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 159164 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80432 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198530 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172286 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290384 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 211652 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329750 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 128546 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 246644 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 167912 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 286010 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36692 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 154790 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115424 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 351620 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_728 : List ℕ := [118826, 236924, 79460, 197558, 66338, 302534, 105704, 341900, 123200, 241298, 162566, 280664, 31346, 149444, 110078, 346274]
private theorem cert_8_728 : resolved 8 728 :=
  combine 8 4 728 12 (by decide) (by decide) (by decide) rfl roots_8_728
    (by unfold block roots_8_728; decide +kernel)
    (cover_cons (window 118826 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 236924 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 79460 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197558 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66338 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302534 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 105704 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 341900 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 123200 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 241298 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 162566 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 280664 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31346 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149444 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 110078 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346274 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2186 : List ℕ := [2186, 238382, 199016, 317114, 15308, 133406, 94040, 330236, 6560, 242756, 45926, 282122, 19682, 137780, 59048, 177146]
private theorem cert_8_2186 : resolved 8 2186 :=
  combine 8 4 2186 12 (by decide) (by decide) (by decide) rfl roots_8_2186
    (by unfold block roots_8_2186; decide +kernel)
    (cover_cons (window 2186 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238382 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317114 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 15308 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133406 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330236 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 6560 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 242756 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 45926 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 282122 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 19682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137780 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 59048 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 177146 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_80 : List ℕ := [80, 2996, 566, 3482, 242, 1700, 728, 2186]
private theorem cert_5_80 : resolved 5 80 :=
  combine 5 3 80 8 (by decide) (by decide) (by decide) rfl roots_5_80
    (by unfold block roots_5_80; decide +kernel)
    (cover_cons cert_8_80 (cover_cons cert_8_2996 (cover_cons cert_8_566 (cover_cons cert_8_3482 (cover_cons cert_8_242 (cover_cons cert_8_1700 (cover_cons cert_8_728 (cover_cons cert_8_2186 (cover_nil 8)))))))))

private def roots_8_2202 : List ℕ := [41568, 277764, 80934, 199032, 28446, 264642, 107178, 225276, 164040, 282138, 85308, 321504, 137796, 255894, 98430, 334626]
private theorem cert_8_2202 : resolved 8 2202 :=
  combine 8 4 2202 12 (by decide) (by decide) (by decide) rfl roots_8_2202
    (by unfold block roots_8_2202; decide +kernel)
    (cover_cons (window 41568 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277764 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80934 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199032 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 28446 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264642 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 107178 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225276 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 164040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 282138 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85308 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321504 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137796 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255894 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 98430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334626 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3660 : List ℕ := [8034, 126132, 165498, 283596, 178620, 296718, 99888, 336084, 64896, 182994, 222360, 340458, 38652, 156750, 235482, 353580]
private theorem cert_8_3660 : resolved 8 3660 :=
  combine 8 4 3660 12 (by decide) (by decide) (by decide) rfl roots_8_3660
    (by unfold block roots_8_3660; decide +kernel)
    (cover_cons (window 8034 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 126132 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 165498 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 283596 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 178620 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 296718 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 99888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 336084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 64896 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 182994 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 222360 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 340458 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 38652 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156750 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 235482 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353580 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1230 : List ℕ := [14352, 132450, 211182, 329280, 27474, 145572, 184938, 303036, 5604, 241800, 84336, 202434, 31848, 268044, 71214, 189312]
private theorem cert_8_1230 : resolved 8 1230 :=
  combine 8 4 1230 12 (by decide) (by decide) (by decide) rfl roots_8_1230
    (by unfold block roots_8_1230; decide +kernel)
    (cover_cons (window 14352 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132450 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 211182 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329280 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 27474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145572 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 184938 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303036 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 5604 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 241800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84336 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 202434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 31848 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268044 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 71214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 189312 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4146 : List ℕ := [126618, 244716, 47886, 284082, 74130, 310326, 113496, 231594, 12894, 130992, 170358, 288456, 183480, 301578, 104748, 340944]
private theorem cert_8_4146 : resolved 8 4146 :=
  combine 8 4 4146 12 (by decide) (by decide) (by decide) rfl roots_8_4146
    (by unfold block roots_8_4146; decide +kernel)
    (cover_cons (window 126618 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 244716 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 47886 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 284082 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 74130 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 310326 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 113496 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 231594 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 12894 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 130992 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 170358 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288456 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 183480 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 301578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 104748 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 340944 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1878 : List ℕ := [1878, 119976, 159342, 277440, 172464, 290562, 93732, 329928, 63114, 299310, 102480, 220578, 36870, 273066, 115602, 233700]
private theorem cert_8_1878 : resolved 8 1878 :=
  combine 8 4 1878 12 (by decide) (by decide) (by decide) rfl roots_8_1878
    (by unfold block roots_8_1878; decide +kernel)
    (cover_cons (window 1878 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 119976 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 159342 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277440 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172464 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290562 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93732 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329928 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63114 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 299310 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 102480 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 220578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36870 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 273066 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115602 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 233700 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3336 : List ℕ := [3336, 121434, 200166, 318264, 16458, 134556, 173922, 292020, 20832, 257028, 60198, 178296, 73320, 191418, 230784, 348882]
private theorem cert_8_3336 : resolved 8 3336 :=
  combine 8 4 3336 12 (by decide) (by decide) (by decide) rfl roots_8_3336
    (by unfold block roots_8_3336; decide +kernel)
    (cover_cons (window 3336 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 121434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 200166 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 318264 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 16458 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 134556 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 173922 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 292020 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 20832 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257028 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 60198 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 178296 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 73320 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 191418 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 230784 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 348882 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1392 : List ℕ := [171978, 290076, 93246, 329442, 145734, 263832, 106368, 342564, 49506, 285702, 88872, 206970, 36384, 272580, 115116, 233214]
private theorem cert_8_1392 : resolved 8 1392 :=
  combine 8 4 1392 12 (by decide) (by decide) (by decide) rfl roots_8_1392
    (by unfold block roots_8_1392; decide +kernel)
    (cover_cons (window 171978 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290076 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93246 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 329442 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145734 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 263832 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106368 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 342564 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 49506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 285702 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 88872 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 206970 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 36384 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 272580 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115116 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 233214 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4308 : List ℕ := [17430, 135528, 214260, 332358, 30552, 148650, 188016, 306114, 8682, 244878, 87414, 205512, 34926, 271122, 74292, 192390]
private theorem cert_8_4308 : resolved 8 4308 :=
  combine 8 4 4308 12 (by decide) (by decide) (by decide) rfl roots_8_4308
    (by unfold block roots_8_4308; decide +kernel)
    (cover_cons (window 17430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135528 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 214260 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332358 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 30552 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 148650 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 188016 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 306114 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 8682 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 244878 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 87414 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 205512 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 34926 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271122 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 74292 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192390 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_96 : List ℕ := [2202, 3660, 1230, 4146, 1878, 3336, 1392, 4308]
private theorem cert_5_96 : resolved 5 96 :=
  combine 5 3 96 8 (by decide) (by decide) (by decide) rfl roots_5_96
    (by unfold block roots_5_96; decide +kernel)
    (cover_cons cert_8_2202 (cover_cons cert_8_3660 (cover_cons cert_8_1230 (cover_cons cert_8_4146 (cover_cons cert_8_1878 (cover_cons cert_8_3336 (cover_cons cert_8_1392 (cover_cons cert_8_4308 (cover_nil 8)))))))))

private def roots_8_126 : List ℕ := [39492, 275688, 78858, 196956, 13248, 131346, 210078, 328176, 61362, 179460, 218826, 336924, 153216, 271314, 113850, 350046]
private theorem cert_8_126 : resolved 8 126 :=
  combine 8 4 126 12 (by decide) (by decide) (by decide) rfl roots_8_126
    (by unfold block roots_8_126; decide +kernel)
    (cover_cons (window 39492 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275688 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 78858 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 196956 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 13248 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 131346 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 210078 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 328176 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 61362 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179460 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218826 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 336924 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 153216 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 271314 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 113850 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 350046 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1584 : List ℕ := [14706, 132804, 172170, 290268, 67194, 303390, 106560, 224658, 163422, 281520, 84690, 320886, 32202, 150300, 229032, 347130]
private theorem cert_8_1584 : resolved 8 1584 :=
  combine 8 4 1584 12 (by decide) (by decide) (by decide) rfl roots_8_1584
    (by unfold block roots_8_1584; decide +kernel)
    (cover_cons (window 14706 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132804 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 172170 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290268 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 67194 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 303390 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106560 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 224658 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163422 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 281520 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 84690 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 320886 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 32202 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 150300 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 229032 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 347130 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2070 : List ℕ := [45810, 163908, 203274, 321372, 137664, 255762, 98298, 334494, 23940, 260136, 63306, 181404, 194526, 312624, 115794, 351990]
private theorem cert_8_2070 : resolved 8 2070 :=
  combine 8 4 2070 12 (by decide) (by decide) (by decide) rfl roots_8_2070
    (by unfold block roots_8_2070; decide +kernel)
    (cover_cons (window 45810 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203274 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321372 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137664 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255762 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 98298 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334494 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 23940 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 260136 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63306 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 181404 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 194526 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 312624 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115794 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 351990 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3528 : List ℕ := [16650, 134748, 213480, 331578, 147870, 265968, 69138, 305334, 51642, 287838, 91008, 209106, 156618, 274716, 117252, 353448]
private theorem cert_8_3528 : resolved 8 3528 :=
  combine 8 4 3528 12 (by decide) (by decide) (by decide) rfl roots_8_3528
    (by unfold block roots_8_3528; decide +kernel)
    (cover_cons (window 16650 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 134748 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 213480 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 331578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 147870 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 265968 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 69138 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 305334 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 51642 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 287838 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 91008 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209106 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 156618 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 274716 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 117252 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 353448 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_774 : List ℕ := [774, 236970, 79506, 197604, 145116, 263214, 66384, 302580, 48888, 285084, 88254, 206352, 22644, 140742, 219474, 337572]
private theorem cert_8_774 : resolved 8 774 :=
  combine 8 4 774 12 (by decide) (by decide) (by decide) rfl roots_8_774
    (by unfold block roots_8_774; decide +kernel)
    (cover_cons (window 774 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 236970 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 79506 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197604 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 145116 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 263214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 66384 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302580 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 48888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 285084 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 88254 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 206352 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 22644 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140742 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 219474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 337572 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_3690 : List ℕ := [134910, 253008, 95544, 331740, 29934, 266130, 69300, 187398, 126162, 244260, 47430, 283626, 191772, 309870, 113040, 349236]
private theorem cert_8_3690 : resolved 8 3690 :=
  combine 8 4 3690 12 (by decide) (by decide) (by decide) rfl roots_8_3690
    (by unfold block roots_8_3690; decide +kernel)
    (cover_cons (window 134910 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 253008 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 95544 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 331740 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 29934 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 266130 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 69300 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 187398 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 126162 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 244260 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 47430 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 283626 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 191772 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 309870 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 113040 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 349236 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1260 : List ℕ := [1260, 119358, 198090, 316188, 132480, 250578, 53748, 289944, 58122, 176220, 215586, 333684, 149976, 268074, 110610, 346806]
private theorem cert_8_1260 : resolved 8 1260 :=
  combine 8 4 1260 12 (by decide) (by decide) (by decide) rfl roots_8_1260
    (by unfold block roots_8_1260; decide +kernel)
    (cover_cons (window 1260 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 119358 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198090 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 316188 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 132480 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 250578 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 53748 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 289944 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 58122 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 176220 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 215586 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 333684 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149976 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 268074 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 110610 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 346806 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2718 : List ℕ := [7092, 243288, 85824, 203922, 151434, 269532, 72702, 308898, 11466, 129564, 168930, 287028, 63954, 300150, 103320, 221418]
private theorem cert_8_2718 : resolved 8 2718 :=
  combine 8 4 2718 12 (by decide) (by decide) (by decide) rfl roots_8_2718
    (by unfold block roots_8_2718; decide +kernel)
    (cover_cons (window 7092 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 243288 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85824 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 203922 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 151434 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269532 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 72702 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 308898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 11466 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 129564 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 168930 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 287028 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63954 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 300150 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 103320 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 221418 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_126 : List ℕ := [126, 1584, 2070, 3528, 774, 3690, 1260, 2718]
private theorem cert_5_126 : resolved 5 126 :=
  combine 5 3 126 8 (by decide) (by decide) (by decide) rfl roots_5_126
    (by unfold block roots_5_126; decide +kernel)
    (cover_cons cert_8_126 (cover_cons cert_8_1584 (cover_cons cert_8_2070 (cover_cons cert_8_3528 (cover_cons cert_8_774 (cover_cons cert_8_3690 (cover_cons cert_8_1260 (cover_cons cert_8_2718 (cover_nil 8)))))))))

private def roots_8_636 : List ℕ := [136230, 254328, 96864, 333060, 149352, 267450, 70620, 306816, 9384, 127482, 206214, 324312, 35628, 153726, 193092, 311190]
private theorem cert_8_636 : resolved 8 636 :=
  combine 8 4 636 12 (by decide) (by decide) (by decide) rfl roots_8_636
    (by unfold block roots_8_636; decide +kernel)
    (cover_cons (window 136230 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 254328 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 96864 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 333060 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 149352 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 267450 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 70620 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 306816 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 9384 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 127482 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 206214 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 324312 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 35628 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 153726 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 193092 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 311190 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2094 : List ℕ := [172680, 290778, 93948, 330144, 146436, 264534, 107070, 343266, 50208, 286404, 89574, 207672, 37086, 273282, 115818, 233916]
private theorem cert_8_2094 : resolved 8 2094 :=
  combine 8 4 2094 12 (by decide) (by decide) (by decide) rfl roots_8_2094
    (by unfold block roots_8_2094; decide +kernel)
    (cover_cons (window 172680 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 290778 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 93948 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 330144 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 146436 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264534 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 107070 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 343266 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 50208 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 286404 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 89574 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 207672 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 37086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 273282 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 115818 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 233916 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2580 : List ℕ := [120678, 238776, 81312, 317508, 133800, 251898, 55068, 291264, 24450, 260646, 63816, 181914, 76938, 195036, 234402, 352500]
private theorem cert_8_2580 : resolved 8 2580 :=
  combine 8 4 2580 12 (by decide) (by decide) (by decide) rfl roots_8_2580
    (by unfold block roots_8_2580; decide +kernel)
    (cover_cons (window 120678 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 238776 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 81312 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 317508 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 133800 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 251898 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 55068 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 291264 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 24450 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 260646 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 63816 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 181914 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 76938 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 195036 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 234402 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 352500 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4038 : List ℕ := [43404, 161502, 200868, 318966, 17160, 135258, 213990, 332088, 21534, 257730, 100266, 218364, 34656, 270852, 74022, 192120]
private theorem cert_8_4038 : resolved 8 4038 :=
  combine 8 4 4038 12 (by decide) (by decide) (by decide) rfl roots_8_4038
    (by unfold block roots_8_4038; decide +kernel)
    (cover_cons (window 43404 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 161502 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 200868 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 318966 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 17160 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 135258 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 213990 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 332088 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 21534 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 257730 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 100266 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218364 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 34656 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 270852 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 74022 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 192120 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_474 : List ℕ := [474, 118572, 197304, 315402, 26718, 144816, 184182, 302280, 127320, 245418, 87954, 324150, 140442, 258540, 61710, 297906]
private theorem cert_8_474 : resolved 8 474 :=
  combine 8 4 474 12 (by decide) (by decide) (by decide) rfl roots_8_474
    (by unfold block roots_8_474; decide +kernel)
    (cover_cons (window 474 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 118572 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 197304 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 315402 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 26718 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 144816 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 184182 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 302280 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 127320 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 245418 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 87954 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 324150 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 140442 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 258540 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 61710 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 297906 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_1932 : List ℕ := [41298, 277494, 80664, 198762, 28176, 264372, 106908, 225006, 163770, 281868, 85038, 321234, 137526, 255624, 98160, 334356]
private theorem cert_8_1932 : resolved 8 1932 :=
  combine 8 4 1932 12 (by decide) (by decide) (by decide) rfl roots_8_1932
    (by unfold block roots_8_1932; decide +kernel)
    (cover_cons (window 41298 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 277494 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 80664 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 198762 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 28176 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 264372 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 106908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 225006 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 163770 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 281868 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 85038 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 321234 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 137526 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 255624 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 98160 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 334356 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_2904 : List ℕ := [42270, 278466, 81636, 199734, 16026, 252222, 94758, 212856, 138498, 256596, 99132, 335328, 151620, 269718, 72888, 309084]
private theorem cert_8_2904 : resolved 8 2904 :=
  combine 8 4 2904 12 (by decide) (by decide) (by decide) rfl roots_8_2904
    (by unfold block roots_8_2904; decide +kernel)
    (cover_cons (window 42270 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 278466 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 81636 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 199734 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 16026 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 252222 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 94758 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 212856 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 138498 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 256596 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 99132 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 335328 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 151620 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 269718 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 72888 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 309084 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_8_4362 : List ℕ := [61224, 179322, 218688, 336786, 34980, 153078, 231810, 349908, 52476, 288672, 91842, 209940, 39354, 275550, 118086, 236184]
private theorem cert_8_4362 : resolved 8 4362 :=
  combine 8 4 4362 12 (by decide) (by decide) (by decide) rfl roots_8_4362
    (by unfold block roots_8_4362; decide +kernel)
    (cover_cons (window 61224 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 179322 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 218688 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 336786 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 34980 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 153078 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 231810 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 349908 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 52476 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 288672 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 91842 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 209940 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 39354 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 275550 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 118086 (by decide) (by unfold block; decide +kernel)) (cover_cons (window 236184 (by decide) (by unfold block; decide +kernel)) (cover_nil 12)))))))))))))))))

private def roots_5_150 : List ℕ := [636, 2094, 2580, 4038, 474, 1932, 2904, 4362]
private theorem cert_5_150 : resolved 5 150 :=
  combine 5 3 150 8 (by decide) (by decide) (by decide) rfl roots_5_150
    (by unfold block roots_5_150; decide +kernel)
    (cover_cons cert_8_636 (cover_cons cert_8_2094 (cover_cons cert_8_2580 (cover_cons cert_8_4038 (cover_cons cert_8_474 (cover_cons cert_8_1932 (cover_cons cert_8_2904 (cover_cons cert_8_4362 (cover_nil 8)))))))))

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro n hlo hhi hr
  change n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have hlt : n < 2410616376 := by omega
  rcases hr with h2 | h8 | h20 | h24 | h26 | h56 | h62 | h72 | h74 | h78 | h80 | h96 | h126 | h150
  · exact cert_5_2 n h2 hlo hlt
  · exact cert_5_8 n h8 hlo hlt
  · exact cert_5_20 n h20 hlo hlt
  · exact cert_5_24 n h24 hlo hlt
  · exact cert_5_26 n h26 hlo hlt
  · exact cert_5_56 n h56 hlo hlt
  · exact cert_5_62 n h62 hlo hlt
  · exact cert_5_72 n h72 hlo hlt
  · exact cert_5_74 n h74 hlo hlt
  · exact cert_5_78 n h78 hlo hlt
  · exact cert_5_80 n h80 hlo hlt
  · exact cert_5_96 n h96 hlo hlt
  · exact cert_5_126 n h126 hlo hlt
  · exact cert_5_150 n h150 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2.main
