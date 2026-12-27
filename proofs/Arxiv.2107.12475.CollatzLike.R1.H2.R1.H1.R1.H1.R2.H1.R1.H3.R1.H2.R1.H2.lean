import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
At level j, each node represents offsets in one class modulo 2 * 3 ^ j.
Ternary digit j is constant on that class. A digit 2 closes the node.
Otherwise the checker tests three lifts. At the last level the period
exceeds the interval width, so each class contains at most one exponent.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1 (H2)

private def classes : List ℕ := [
  2, 8, 186, 332, 992, 1260, 1644, 1878, 2454, 2456, 3336, 3464,
  3482, 5246, 6560, 6830, 6876, 7362, 7686, 8034, 8120, 8664, 8682, 8966,
  39368, 39390, 39492, 39606, 40826, 41042, 41064, 41066, 41298, 41372, 41568, 42270,
  42302, 42614, 43112, 43404, 43904, 44732, 44930, 45810, 45926, 46070, 46086, 46190,
  46196, 46712, 47430, 47886, 78756, 78758, 78804, 78972, 78974, 79506, 79724, 79776,
  79778, 79922, 80192, 80214, 80376, 80378, 80432, 80576, 80664, 80934, 81312, 81636,
  82298, 82478, 82808, 83270, 83978, 83988, 84620, 85038, 85058, 85236, 85308, 85556,
  85608, 85824, 85868, 86102, 86418, 86420, 86910, 87414, 87866, 118100, 118106, 118430,
  118572, 118826, 119090, 119144, 119358, 119576, 120282, 120548, 120584, 120678, 121562, 121580,
  121898, 122174, 122204, 122474]

private def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, e, acc =>
    if e = 0 then acc
    else powModAux ((b * b) % m) m k (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

private lemma powModAux_eq : ∀ (k b m e acc : ℕ), e < 2 ^ k →
    powModAux b m k e acc % m = (acc * b ^ e) % m
  | 0, b, m, e, acc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModAux]
  | k + 1, b, m, e, acc, he => by
    unfold powModAux
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      rw [powModAux_eq k ((b * b) % m) m (e / 2) ((acc * b) % m) hlt]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hpow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow, mul_assoc, ← pow_succ']
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]
    · have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      rw [powModAux_eq k ((b * b) % m) m (e / 2) acc hlt]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hpow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private lemma powMod_eq (k b m e : ℕ) (he : e < 2 ^ k) :
    b ^ e % m = powModAux b m k e 1 % m := by
  rw [powModAux_eq k b m e 1 he, Nat.one_mul]

private def lower : ℕ := 42113510604
private def width : ℕ := 20920706405
private def lastLevel : ℕ := 21
private def digitCount : ℕ := 64
private def modulus : ℕ := 3 ^ digitCount
private def period (j : ℕ) : ℕ := 2 * 3 ^ j

private lemma period_succ (j : ℕ) : period (j + 1) = 3 * period j := by
  unfold period
  rw [pow_succ]
  ring

private lemma period_pos (j : ℕ) : 0 < period j := by unfold period; positivity

private lemma period_pow (j : ℕ) : 2 ^ period j ≡ 1 [MOD 3 ^ (j+1)] := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    change 2 ^ period j % 3 ^ (j + 1) = 1 % 3 ^ (j + 1) at ih
    rw [Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero j) (by decide))] at ih
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ period j = 1 + 3 ^ (j+1) * q :=
      ⟨2 ^ period j / 3 ^ (j+1), by
        have h := Nat.div_add_mod (2 ^ period j) (3 ^ (j + 1))
        rw [ih] at h
        linarith only [h]⟩
    rw [period_succ, mul_comm, pow_mul, hq]
    have he : (1 + 3 ^ (j + 1) * q) ^ 3 =
        1 + 3 ^ (j + 1 + 1) * (q + 3 ^ (j + 1) * q ^ 2 + 3 ^ (2 * j + 1) * q ^ 3) := by
      rw [show 2 * j + 1 = j + j + 1 by omega, pow_succ 3 (j + j), pow_add 3 j j]
      simp only [pow_succ]
      ring
    change (1 + 3 ^ (j + 1) * q) ^ 3 % 3 ^ (j + 1 + 1) = 1 % 3 ^ (j + 1 + 1)
    rw [he, Nat.add_mul_mod_self_left]

private lemma pow_period (j n : ℕ) :
    2 ^ n ≡ 2 ^ (n % period j) [MOD 3 ^ (j+1)] := by
  have hq := (period_pow j).pow (n / period j)
  rw [← pow_mul, one_pow] at hq
  have h := hq.mul (Nat.ModEq.refl (2 ^ (n % period j)))
  simpa only [one_mul, ← pow_add, Nat.div_add_mod] using h

private theorem digitMod (x k i : ℕ) (hi : i < k) :
    x / 3 ^ i % 3 = (x % 3 ^ k) / 3 ^ i % 3 := by
  have hd : 3 ^ i * 3 ∣ 3 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3 ^ k),
    Nat.mod_mod_of_dvd x hd]

private lemma digit_from_period {j d r x : ℕ}
    (hmod : d % period j = r) (hx : x = 2 ^ (lower + r) % modulus)
    (hj : j < digitCount) (hd : x / 3 ^ j % 3 = 2) :
    (2 ^ (lower + d)) / 3 ^ j % 3 = 2 := by
  have hcong : d ≡ r [MOD period j] := by
    change d % period j = r % period j
    rw [← hmod, Nat.mod_mod]
  have hshift := (Nat.ModEq.refl lower).add hcong
  have he := (pow_period j (lower + d)).trans
    ((show 2 ^ ((lower + d) % period j) = 2 ^ ((lower + r) % period j) by
      rw [show (lower + d) % period j = (lower + r) % period j from hshift]) ▸
      (pow_period j (lower + r)).symm)
  change 2 ^ (lower + d) % 3 ^ (j + 1) = 2 ^ (lower + r) % 3 ^ (j + 1) at he
  rw [digitMod _ (j + 1) j (by omega), he, ← digitMod _ (j + 1) j (by omega),
    digitMod _ digitCount j hj, ← show x = _ % 3 ^ digitCount from hx]
  exact hd

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => (x % 3 == 2) || hasTwo k (x / 3)

private lemma hasTwo_sound : ∀ (k x : ℕ), hasTwo k x = true → ∃ i < k, x / 3 ^ i % 3 = 2
  | 0, _, h => by simp [hasTwo] at h
  | k + 1, x, h => by
    simp only [hasTwo, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.succ_pos _, by simpa using h⟩
    · obtain ⟨i, hi, hval⟩ := hasTwo_sound k _ h
      refine ⟨i + 1, by omega, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]

private def advance (x s t : ℕ) : ℕ := (x * s ^ t) % modulus

private lemma advance_eq {r j x s : ℕ}
    (hx : x = 2 ^ (lower + r) % modulus) (hs : s = 2 ^ period j % modulus) (t : ℕ) :
    advance x s t = 2 ^ (lower + (r + t * period j)) % modulus := by
  have he : 2 ^ (lower + (r + t * period j)) =
      2 ^ (lower + r) * (2 ^ period j) ^ t := by
    rw [show lower + (r + t * period j) = (lower + r) + period j * t by ac_rfl,
      pow_add, pow_mul]
  rw [advance, hx, hs, he]
  exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow t)

private def cube (s : ℕ) : ℕ := s ^ 3 % modulus

private lemma cube_eq {j s : ℕ} (hs : s = 2 ^ period j % modulus) :
    cube s = 2 ^ period (j+1) % modulus := by
  rw [cube, hs, ← Nat.pow_mod, period_succ, mul_comm, pow_mul]

private def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, j, r, x, _ =>
    decide (width < r) || (x / 3 ^ j % 3 == 2) ||
      hasTwo (digitCount - (j + 1)) (x / 3 ^ (j + 1))
  | f + 1, j, r, x, s =>
    decide (width < r) || (x / 3 ^ j % 3 == 2) ||
      (tree f (j+1) r x (cube s) &&
       tree f (j+1) (r + period j) (advance x s 1) (cube s) &&
       tree f (j+1) (r + 2 * period j) (advance x s 2) (cube s))

private lemma tree_join {f j r x s : ℕ}
    (h0 : tree f (j+1) r x (cube s) = true)
    (h1 : tree f (j+1) (r + period j) (advance x s 1) (cube s) = true)
    (h2 : tree f (j+1) (r + 2 * period j) (advance x s 2) (cube s) = true) :
    tree (f+1) j r x s = true := by
  rw [tree, h0, h1, h2]
  simp

private lemma child_mod {j d r : ℕ} (hmod : d % period j = r) :
    ∃ t < 3, d % period (j+1) = r + t * period j := by
  let u := d % period (j+1)
  have hu : u % period j = r := by
    dsimp [u]
    rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [period_succ, mul_comm]⟩, hmod]
  refine ⟨u / period j, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (period_pos j)).2
    rw [← period_succ]
    exact Nat.mod_lt _ (period_pos _)
  · have h := Nat.div_add_mod u (period j)
    rw [hu] at h
    exact h.symm.trans (by ac_rfl)

private lemma tree_sound :
    ∀ (f j r x s d : ℕ), j + f = lastLevel → d ≤ width →
      d % period j = r →
      x = 2 ^ (lower + r) % modulus →
      s = 2 ^ period j % modulus →
      tree f j r x s = true →
      ∃ i < digitCount, 2 ^ (lower + d) / 3 ^ i % 3 = 2
  | 0, j, r, x, _, d, hj, hbound, hmod, hx, _, h => by
    simp only [Nat.add_zero] at hj
    subst j
    have hwidth : width < period lastLevel := by decide +kernel
    rw [Nat.mod_eq_of_lt (hbound.trans_lt hwidth)] at hmod
    subst r
    simp only [tree, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (h | h) | h
    · omega
    · refine ⟨lastLevel, by unfold lastLevel digitCount; omega, ?_⟩
      rwa [digitMod _ digitCount _ (by decide), ← show x = _ % 3 ^ digitCount from hx]
    · obtain ⟨i, hi, hd⟩ := hasTwo_sound _ _ h
      have hil : i + (lastLevel + 1) < digitCount := by
        unfold digitCount lastLevel at *
        omega
      refine ⟨i + (lastLevel + 1), hil, ?_⟩
      rw [digitMod _ digitCount _ hil, ← show x = _ % 3 ^ digitCount from hx, pow_add, mul_comm, ← Nat.div_div_eq_div_mul]
      exact hd
  | f + 1, j, r, x, s, d, hj, hbound, hmod, hx, hs, h => by
    simp only [tree, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (hout | hd) | ⟨⟨h0, h1⟩, h2⟩
    · have hr := Nat.mod_le d (period j)
      omega
    · have hjK : j < digitCount := by unfold lastLevel digitCount at *; omega
      exact ⟨j, hjK, digit_from_period hmod hx hjK hd⟩
    · obtain ⟨t, ht, hmod'⟩ := child_mod hmod
      have nextLevel : j + 1 + f = lastLevel := by omega
      interval_cases t
      · rw [zero_mul, add_zero] at hmod'
        exact tree_sound f (j+1) r x (cube s) d nextLevel hbound hmod' hx (cube_eq hs) h0
      · rw [one_mul] at hmod'
        apply tree_sound f (j+1) _ (advance x s 1) (cube s) d nextLevel hbound hmod' _ (cube_eq hs) h1
        simpa only [one_mul] using advance_eq hx hs 1
      · exact tree_sound f (j+1) _ (advance x s 2) (cube s) d nextLevel hbound hmod'
          (advance_eq hx hs 2) (cube_eq hs) h2

private def firstStep : ℕ := 2407442156873744555285087832424

private lemma firstStep_eq : firstStep = 2 ^ period 12 % modulus := by
  rw [powMod_eq 21 2 modulus (period 12) (by decide +kernel)]
  decide +kernel

private def Checked (r : ℕ) : Prop :=
  ∃ x, x = 2 ^ (lower + r) % modulus ∧ tree 9 12 r x firstStep = true

private theorem class_2 : tree 9 12 2 1703744284172439604054184786272 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_8 : tree 9 12 8 2595435757968247635074504553697 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_186 : tree 9 12 186 1680244310079576094603058999632 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_332 : tree 9 12 332 1237619252960188130718094997299 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_992 : tree 9 12 992 1291374201517580296676579481949 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_1260 : tree 9 12 1260 768643231269398360799918824839 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_1644 : tree 9 12 1644 2590272424819977783094746259039 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_1878 : tree 9 12 1878 1472556371494974606082282181203 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_2454 : tree 9 12 2454 3093890321941190018271495398629 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_2456 : tree 9 12 2456 2074509826887222619112434326673 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_3336 : tree 9 12 3336 1944820470449456736602383819405 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_3464 : tree 9 12 3464 1034483009560610550495047523751 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel))

private theorem class_3482 : tree 9 12 3482 1466983014933648150790542036607 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_5246 : tree 9 12 5246 797935581988977034143476456620 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_6560 : tree 9 12 6560 2043935204301184708801895396161 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_6830 : tree 9 12 6830 2393411818626171729703782892021 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_6876 : tree 9 12 6876 2609152583234946535995191467147 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_7362 : tree 9 12 7362 2933350336870491375106415464492 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_7686 : tree 9 12 7686 1126671884311040191207561913092 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_8034 : tree 9 12 8034 402089518288202052511517870422 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_8120 : tree 9 12 8120 2871580960857177120843214124926 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_8664 : tree 9 12 8664 1830165055815373331569864919029 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_8682 : tree 9 12 8682 2183968934504737202021032329013 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel))

private theorem class_8966 : tree 9 12 8966 1476622538125892149458377005681 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_39368 : tree 9 12 39368 571303474184756445368579331718 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_39390 : tree 9 12 39390 157209148812829341173443763455 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_39492 : tree 9 12 39492 2771976164216728231470912015619 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_39606 : tree 9 12 39606 3117235929951973524620841777655 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel))

private theorem class_40826 : tree 9 12 40826 1423194674410103014668820902007 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_41042 : tree 9 12 41042 65997967566782370825470679331 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_41064 : tree 9 12 41064 2250816704086107093152170164247 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_41066 : tree 9 12 41066 2135899175759403403292982478426 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_41298 : tree 9 12 41298 1841475287702371665246942377692 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_41372 : tree 9 12 41372 1803603290127369353684602922821 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_41568 : tree 9 12 41568 3160580645494004576976241694983 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_42270 : tree 9 12 42270 1271983023042994057555022360401 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_42302 : tree 9 12 42302 2086775095976400932213329594678 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_42614 : tree 9 12 42614 846535937645712042147356222107 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_43112 : tree 9 12 43112 3321709128635628719312754316474 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_43404 : tree 9 12 43404 3247169689895280198601642008625 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_43904 : tree 9 12 43904 1075848301471851786418562037892 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_44732 : tree 9 12 44732 1854871453116702610908969739315 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_44930 : tree 9 12 44930 1591623625468578634904626869511 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_45810 : tree 9 12 45810 3120683976437558419137349812826 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_45926 : tree 9 12 45926 2403269004288532353461089176244 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_46070 : tree 9 12 46070 2826568362243762048308895137776 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_46086 : tree 9 12 46086 1609450866726075650109080756548 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_46190 : tree 9 12 46190 1671107948454014674033505837944 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_46196 : tree 9 12 46196 506710271989052113751051860705 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)))

private theorem class_46712 : tree 9 12 46712 2913341639849888557113240657907 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_47430 : tree 9 12 47430 661907960037107894042250317767 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_47886 : tree 9 12 47886 641052790886759586701492723536 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_78756 : tree 9 12 78756 861606970956633612612745345717 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))))

private theorem class_78758 : tree 9 12 78758 12744063534021965793132293587 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_78804 : tree 9 12 78804 821645071071144502108953016693 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_78972 : tree 9 12 78972 2744369995586105102544795053089 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_78974 : tree 9 12 78974 676428521466882956205632944513 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_79506 : tree 9 12 79506 2650162353075530391350197333360 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))))

private theorem class_79724 : tree 9 12 79724 664348847274919512231584266435 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_79776 : tree 9 12 79776 1259574017079258376640539289425 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_79778 : tree 9 12 79778 1604612248024521021904308068419 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)))

private theorem class_79922 : tree 9 12 79922 414851833067813352665407845643 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_80192 : tree 9 12 80192 883288824889254987409156835041 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_80214 : tree 9 12 80214 1826116054820363620559261892952 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_80376 : tree 9 12 80376 399952090691469976974017181661 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))))

private theorem class_80378 : tree 9 12 80378 1599808362765879907896068726644 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_80432 : tree 9 12 80432 2915165689524031111815483840649 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_80576 : tree 9 12 80576 1037788447616283472024286974378 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_80664 : tree 9 12 80664 1662351431687562092599266875587 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel))

private theorem class_80934 : tree 9 12 80934 2554457780005005702887034306085 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_81312 : tree 9 12 81312 2341241501080347826096134437353 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_81636 : tree 9 12 81636 3387088359875024974401441603337 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_82298 : tree 9 12 82298 2620069751898919359418012205314 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_82478 : tree 9 12 82478 1329710592182343160865098729936 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_82808 : tree 9 12 82808 1833665693218598711037065382940 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))))

private theorem class_83270 : tree 9 12 83270 3381182368777894026227643267421 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_83978 : tree 9 12 83978 767386913805369807332987200900 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_83988 : tree 9 12 83988 2924288710005836206989301365532 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_84620 : tree 9 12 84620 3086478273103370915294143054957 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)))

private theorem class_85038 : tree 9 12 85038 1343439584711937064775245149514 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_85058 : tree 9 12 85058 2249233338532703007606226547566 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_85236 : tree 9 12 85236 1071134683603618213925956609813 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_85308 : tree 9 12 85308 3343644034260899551751699066674 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_85556 : tree 9 12 85556 836680254049406570515189037302 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel))

private theorem class_85608 : tree 9 12 85608 933668179945221436299557319466 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_85824 : tree 9 12 85824 2981349020924858640283150232881 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_85868 : tree 9 12 85868 2511886792947526161887840749651 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)))

private theorem class_86102 : tree 9 12 86102 89967021481886141570210257225 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_86418 : tree 9 12 86418 3009393792530087761871784045586 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_86420 : tree 9 12 86420 1736523709242813593513588914501 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel))

private theorem class_86910 : tree 9 12 86910 2175767060367561272556857122186 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_87414 : tree 9 12 87414 2286143161252953570108327250927 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_87866 : tree 9 12 87866 3257481268544602673918473668823 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_118100 : tree 9 12 118100 2228611663983535438152019559377 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_118106 : tree 9 12 118106 1850109862953256170757439139607 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_118430 : tree 9 12 118430 758574799684459136487609166390 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))))

private theorem class_118572 : tree 9 12 118572 3423965863373697060009733966102 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel))

private theorem class_118826 : tree 9 12 118826 2515343255576622226046243706664 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_119090 : tree 9 12 119090 1941954211019864900657555079925 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_119144 : tree 9 12 119144 1493562071976008338509413832256 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)))

private theorem class_119358 : tree 9 12 119358 1437587640332969596751168648353 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_119576 : tree 9 12 119576 2207130372616317456150582344959 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_120282 : tree 9 12 120282 3206953863082929478045731250141 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_120548 : tree 9 12 120548 1771261652344338052351219987240 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)))

private theorem class_120584 : tree 9 12 120584 3049817178874820301292549345069 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)))

private theorem class_120678 : tree 9 12 120678 357050277459534577306104020998 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_121562 : tree 9 12 121562 1098798643208640368959456667737 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)))

private theorem class_121580 : tree 9 12 121580 2036892407826080014822154732881 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel))
    (by decide +kernel)
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem class_121898 : tree 9 12 121898 3236214127240581303203710031218 firstStep = true :=
  (tree_join
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel))

private theorem class_122174 : tree 9 12 122174 3369263180755042500453421048678 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)))
    (tree_join
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))))

private theorem class_122204 : tree 9 12 122204 3216473230839483003794316483565 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))))
    (tree_join
      (tree_join
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)))
    (by decide +kernel))

private theorem class_122474 : tree 9 12 122474 856316030553640873091227736299 firstStep = true :=
  (tree_join
    (tree_join
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (by decide +kernel)
      (tree_join
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))))
    (by decide +kernel)
    (tree_join
      (by decide +kernel)
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel)
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))
      (tree_join
        (tree_join
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)))
        (by decide +kernel)
        (tree_join
          (by decide +kernel)
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
          (tree_join
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))))))

private theorem row_2 : Checked 2 :=
  ⟨1703744284172439604054184786272, by
    rw [powMod_eq 44 2 modulus (lower + 2) (by decide +kernel)]
    decide +kernel, class_2⟩

private theorem row_8 : Checked 8 :=
  ⟨2595435757968247635074504553697, by
    rw [powMod_eq 44 2 modulus (lower + 8) (by decide +kernel)]
    decide +kernel, class_8⟩

private theorem row_186 : Checked 186 :=
  ⟨1680244310079576094603058999632, by
    rw [powMod_eq 44 2 modulus (lower + 186) (by decide +kernel)]
    decide +kernel, class_186⟩

private theorem row_332 : Checked 332 :=
  ⟨1237619252960188130718094997299, by
    rw [powMod_eq 44 2 modulus (lower + 332) (by decide +kernel)]
    decide +kernel, class_332⟩

private theorem row_992 : Checked 992 :=
  ⟨1291374201517580296676579481949, by
    rw [powMod_eq 44 2 modulus (lower + 992) (by decide +kernel)]
    decide +kernel, class_992⟩

private theorem row_1260 : Checked 1260 :=
  ⟨768643231269398360799918824839, by
    rw [powMod_eq 44 2 modulus (lower + 1260) (by decide +kernel)]
    decide +kernel, class_1260⟩

private theorem row_1644 : Checked 1644 :=
  ⟨2590272424819977783094746259039, by
    rw [powMod_eq 44 2 modulus (lower + 1644) (by decide +kernel)]
    decide +kernel, class_1644⟩

private theorem row_1878 : Checked 1878 :=
  ⟨1472556371494974606082282181203, by
    rw [powMod_eq 44 2 modulus (lower + 1878) (by decide +kernel)]
    decide +kernel, class_1878⟩

private theorem row_2454 : Checked 2454 :=
  ⟨3093890321941190018271495398629, by
    rw [powMod_eq 44 2 modulus (lower + 2454) (by decide +kernel)]
    decide +kernel, class_2454⟩

private theorem row_2456 : Checked 2456 :=
  ⟨2074509826887222619112434326673, by
    rw [powMod_eq 44 2 modulus (lower + 2456) (by decide +kernel)]
    decide +kernel, class_2456⟩

private theorem row_3336 : Checked 3336 :=
  ⟨1944820470449456736602383819405, by
    rw [powMod_eq 44 2 modulus (lower + 3336) (by decide +kernel)]
    decide +kernel, class_3336⟩

private theorem row_3464 : Checked 3464 :=
  ⟨1034483009560610550495047523751, by
    rw [powMod_eq 44 2 modulus (lower + 3464) (by decide +kernel)]
    decide +kernel, class_3464⟩

private theorem row_3482 : Checked 3482 :=
  ⟨1466983014933648150790542036607, by
    rw [powMod_eq 44 2 modulus (lower + 3482) (by decide +kernel)]
    decide +kernel, class_3482⟩

private theorem row_5246 : Checked 5246 :=
  ⟨797935581988977034143476456620, by
    rw [powMod_eq 44 2 modulus (lower + 5246) (by decide +kernel)]
    decide +kernel, class_5246⟩

private theorem row_6560 : Checked 6560 :=
  ⟨2043935204301184708801895396161, by
    rw [powMod_eq 44 2 modulus (lower + 6560) (by decide +kernel)]
    decide +kernel, class_6560⟩

private theorem row_6830 : Checked 6830 :=
  ⟨2393411818626171729703782892021, by
    rw [powMod_eq 44 2 modulus (lower + 6830) (by decide +kernel)]
    decide +kernel, class_6830⟩

private theorem row_6876 : Checked 6876 :=
  ⟨2609152583234946535995191467147, by
    rw [powMod_eq 44 2 modulus (lower + 6876) (by decide +kernel)]
    decide +kernel, class_6876⟩

private theorem row_7362 : Checked 7362 :=
  ⟨2933350336870491375106415464492, by
    rw [powMod_eq 44 2 modulus (lower + 7362) (by decide +kernel)]
    decide +kernel, class_7362⟩

private theorem row_7686 : Checked 7686 :=
  ⟨1126671884311040191207561913092, by
    rw [powMod_eq 44 2 modulus (lower + 7686) (by decide +kernel)]
    decide +kernel, class_7686⟩

private theorem row_8034 : Checked 8034 :=
  ⟨402089518288202052511517870422, by
    rw [powMod_eq 44 2 modulus (lower + 8034) (by decide +kernel)]
    decide +kernel, class_8034⟩

private theorem row_8120 : Checked 8120 :=
  ⟨2871580960857177120843214124926, by
    rw [powMod_eq 44 2 modulus (lower + 8120) (by decide +kernel)]
    decide +kernel, class_8120⟩

private theorem row_8664 : Checked 8664 :=
  ⟨1830165055815373331569864919029, by
    rw [powMod_eq 44 2 modulus (lower + 8664) (by decide +kernel)]
    decide +kernel, class_8664⟩

private theorem row_8682 : Checked 8682 :=
  ⟨2183968934504737202021032329013, by
    rw [powMod_eq 44 2 modulus (lower + 8682) (by decide +kernel)]
    decide +kernel, class_8682⟩

private theorem row_8966 : Checked 8966 :=
  ⟨1476622538125892149458377005681, by
    rw [powMod_eq 44 2 modulus (lower + 8966) (by decide +kernel)]
    decide +kernel, class_8966⟩

private theorem row_39368 : Checked 39368 :=
  ⟨571303474184756445368579331718, by
    rw [powMod_eq 44 2 modulus (lower + 39368) (by decide +kernel)]
    decide +kernel, class_39368⟩

private theorem row_39390 : Checked 39390 :=
  ⟨157209148812829341173443763455, by
    rw [powMod_eq 44 2 modulus (lower + 39390) (by decide +kernel)]
    decide +kernel, class_39390⟩

private theorem row_39492 : Checked 39492 :=
  ⟨2771976164216728231470912015619, by
    rw [powMod_eq 44 2 modulus (lower + 39492) (by decide +kernel)]
    decide +kernel, class_39492⟩

private theorem row_39606 : Checked 39606 :=
  ⟨3117235929951973524620841777655, by
    rw [powMod_eq 44 2 modulus (lower + 39606) (by decide +kernel)]
    decide +kernel, class_39606⟩

private theorem row_40826 : Checked 40826 :=
  ⟨1423194674410103014668820902007, by
    rw [powMod_eq 44 2 modulus (lower + 40826) (by decide +kernel)]
    decide +kernel, class_40826⟩

private theorem row_41042 : Checked 41042 :=
  ⟨65997967566782370825470679331, by
    rw [powMod_eq 44 2 modulus (lower + 41042) (by decide +kernel)]
    decide +kernel, class_41042⟩

private theorem row_41064 : Checked 41064 :=
  ⟨2250816704086107093152170164247, by
    rw [powMod_eq 44 2 modulus (lower + 41064) (by decide +kernel)]
    decide +kernel, class_41064⟩

private theorem row_41066 : Checked 41066 :=
  ⟨2135899175759403403292982478426, by
    rw [powMod_eq 44 2 modulus (lower + 41066) (by decide +kernel)]
    decide +kernel, class_41066⟩

private theorem row_41298 : Checked 41298 :=
  ⟨1841475287702371665246942377692, by
    rw [powMod_eq 44 2 modulus (lower + 41298) (by decide +kernel)]
    decide +kernel, class_41298⟩

private theorem row_41372 : Checked 41372 :=
  ⟨1803603290127369353684602922821, by
    rw [powMod_eq 44 2 modulus (lower + 41372) (by decide +kernel)]
    decide +kernel, class_41372⟩

private theorem row_41568 : Checked 41568 :=
  ⟨3160580645494004576976241694983, by
    rw [powMod_eq 44 2 modulus (lower + 41568) (by decide +kernel)]
    decide +kernel, class_41568⟩

private theorem row_42270 : Checked 42270 :=
  ⟨1271983023042994057555022360401, by
    rw [powMod_eq 44 2 modulus (lower + 42270) (by decide +kernel)]
    decide +kernel, class_42270⟩

private theorem row_42302 : Checked 42302 :=
  ⟨2086775095976400932213329594678, by
    rw [powMod_eq 44 2 modulus (lower + 42302) (by decide +kernel)]
    decide +kernel, class_42302⟩

private theorem row_42614 : Checked 42614 :=
  ⟨846535937645712042147356222107, by
    rw [powMod_eq 44 2 modulus (lower + 42614) (by decide +kernel)]
    decide +kernel, class_42614⟩

private theorem row_43112 : Checked 43112 :=
  ⟨3321709128635628719312754316474, by
    rw [powMod_eq 44 2 modulus (lower + 43112) (by decide +kernel)]
    decide +kernel, class_43112⟩

private theorem row_43404 : Checked 43404 :=
  ⟨3247169689895280198601642008625, by
    rw [powMod_eq 44 2 modulus (lower + 43404) (by decide +kernel)]
    decide +kernel, class_43404⟩

private theorem row_43904 : Checked 43904 :=
  ⟨1075848301471851786418562037892, by
    rw [powMod_eq 44 2 modulus (lower + 43904) (by decide +kernel)]
    decide +kernel, class_43904⟩

private theorem row_44732 : Checked 44732 :=
  ⟨1854871453116702610908969739315, by
    rw [powMod_eq 44 2 modulus (lower + 44732) (by decide +kernel)]
    decide +kernel, class_44732⟩

private theorem row_44930 : Checked 44930 :=
  ⟨1591623625468578634904626869511, by
    rw [powMod_eq 44 2 modulus (lower + 44930) (by decide +kernel)]
    decide +kernel, class_44930⟩

private theorem row_45810 : Checked 45810 :=
  ⟨3120683976437558419137349812826, by
    rw [powMod_eq 44 2 modulus (lower + 45810) (by decide +kernel)]
    decide +kernel, class_45810⟩

private theorem row_45926 : Checked 45926 :=
  ⟨2403269004288532353461089176244, by
    rw [powMod_eq 44 2 modulus (lower + 45926) (by decide +kernel)]
    decide +kernel, class_45926⟩

private theorem row_46070 : Checked 46070 :=
  ⟨2826568362243762048308895137776, by
    rw [powMod_eq 44 2 modulus (lower + 46070) (by decide +kernel)]
    decide +kernel, class_46070⟩

private theorem row_46086 : Checked 46086 :=
  ⟨1609450866726075650109080756548, by
    rw [powMod_eq 44 2 modulus (lower + 46086) (by decide +kernel)]
    decide +kernel, class_46086⟩

private theorem row_46190 : Checked 46190 :=
  ⟨1671107948454014674033505837944, by
    rw [powMod_eq 44 2 modulus (lower + 46190) (by decide +kernel)]
    decide +kernel, class_46190⟩

private theorem row_46196 : Checked 46196 :=
  ⟨506710271989052113751051860705, by
    rw [powMod_eq 44 2 modulus (lower + 46196) (by decide +kernel)]
    decide +kernel, class_46196⟩

private theorem row_46712 : Checked 46712 :=
  ⟨2913341639849888557113240657907, by
    rw [powMod_eq 44 2 modulus (lower + 46712) (by decide +kernel)]
    decide +kernel, class_46712⟩

private theorem row_47430 : Checked 47430 :=
  ⟨661907960037107894042250317767, by
    rw [powMod_eq 44 2 modulus (lower + 47430) (by decide +kernel)]
    decide +kernel, class_47430⟩

private theorem row_47886 : Checked 47886 :=
  ⟨641052790886759586701492723536, by
    rw [powMod_eq 44 2 modulus (lower + 47886) (by decide +kernel)]
    decide +kernel, class_47886⟩

private theorem row_78756 : Checked 78756 :=
  ⟨861606970956633612612745345717, by
    rw [powMod_eq 44 2 modulus (lower + 78756) (by decide +kernel)]
    decide +kernel, class_78756⟩

private theorem row_78758 : Checked 78758 :=
  ⟨12744063534021965793132293587, by
    rw [powMod_eq 44 2 modulus (lower + 78758) (by decide +kernel)]
    decide +kernel, class_78758⟩

private theorem row_78804 : Checked 78804 :=
  ⟨821645071071144502108953016693, by
    rw [powMod_eq 44 2 modulus (lower + 78804) (by decide +kernel)]
    decide +kernel, class_78804⟩

private theorem row_78972 : Checked 78972 :=
  ⟨2744369995586105102544795053089, by
    rw [powMod_eq 44 2 modulus (lower + 78972) (by decide +kernel)]
    decide +kernel, class_78972⟩

private theorem row_78974 : Checked 78974 :=
  ⟨676428521466882956205632944513, by
    rw [powMod_eq 44 2 modulus (lower + 78974) (by decide +kernel)]
    decide +kernel, class_78974⟩

private theorem row_79506 : Checked 79506 :=
  ⟨2650162353075530391350197333360, by
    rw [powMod_eq 44 2 modulus (lower + 79506) (by decide +kernel)]
    decide +kernel, class_79506⟩

private theorem row_79724 : Checked 79724 :=
  ⟨664348847274919512231584266435, by
    rw [powMod_eq 44 2 modulus (lower + 79724) (by decide +kernel)]
    decide +kernel, class_79724⟩

private theorem row_79776 : Checked 79776 :=
  ⟨1259574017079258376640539289425, by
    rw [powMod_eq 44 2 modulus (lower + 79776) (by decide +kernel)]
    decide +kernel, class_79776⟩

private theorem row_79778 : Checked 79778 :=
  ⟨1604612248024521021904308068419, by
    rw [powMod_eq 44 2 modulus (lower + 79778) (by decide +kernel)]
    decide +kernel, class_79778⟩

private theorem row_79922 : Checked 79922 :=
  ⟨414851833067813352665407845643, by
    rw [powMod_eq 44 2 modulus (lower + 79922) (by decide +kernel)]
    decide +kernel, class_79922⟩

private theorem row_80192 : Checked 80192 :=
  ⟨883288824889254987409156835041, by
    rw [powMod_eq 44 2 modulus (lower + 80192) (by decide +kernel)]
    decide +kernel, class_80192⟩

private theorem row_80214 : Checked 80214 :=
  ⟨1826116054820363620559261892952, by
    rw [powMod_eq 44 2 modulus (lower + 80214) (by decide +kernel)]
    decide +kernel, class_80214⟩

private theorem row_80376 : Checked 80376 :=
  ⟨399952090691469976974017181661, by
    rw [powMod_eq 44 2 modulus (lower + 80376) (by decide +kernel)]
    decide +kernel, class_80376⟩

private theorem row_80378 : Checked 80378 :=
  ⟨1599808362765879907896068726644, by
    rw [powMod_eq 44 2 modulus (lower + 80378) (by decide +kernel)]
    decide +kernel, class_80378⟩

private theorem row_80432 : Checked 80432 :=
  ⟨2915165689524031111815483840649, by
    rw [powMod_eq 44 2 modulus (lower + 80432) (by decide +kernel)]
    decide +kernel, class_80432⟩

private theorem row_80576 : Checked 80576 :=
  ⟨1037788447616283472024286974378, by
    rw [powMod_eq 44 2 modulus (lower + 80576) (by decide +kernel)]
    decide +kernel, class_80576⟩

private theorem row_80664 : Checked 80664 :=
  ⟨1662351431687562092599266875587, by
    rw [powMod_eq 44 2 modulus (lower + 80664) (by decide +kernel)]
    decide +kernel, class_80664⟩

private theorem row_80934 : Checked 80934 :=
  ⟨2554457780005005702887034306085, by
    rw [powMod_eq 44 2 modulus (lower + 80934) (by decide +kernel)]
    decide +kernel, class_80934⟩

private theorem row_81312 : Checked 81312 :=
  ⟨2341241501080347826096134437353, by
    rw [powMod_eq 44 2 modulus (lower + 81312) (by decide +kernel)]
    decide +kernel, class_81312⟩

private theorem row_81636 : Checked 81636 :=
  ⟨3387088359875024974401441603337, by
    rw [powMod_eq 44 2 modulus (lower + 81636) (by decide +kernel)]
    decide +kernel, class_81636⟩

private theorem row_82298 : Checked 82298 :=
  ⟨2620069751898919359418012205314, by
    rw [powMod_eq 44 2 modulus (lower + 82298) (by decide +kernel)]
    decide +kernel, class_82298⟩

private theorem row_82478 : Checked 82478 :=
  ⟨1329710592182343160865098729936, by
    rw [powMod_eq 44 2 modulus (lower + 82478) (by decide +kernel)]
    decide +kernel, class_82478⟩

private theorem row_82808 : Checked 82808 :=
  ⟨1833665693218598711037065382940, by
    rw [powMod_eq 44 2 modulus (lower + 82808) (by decide +kernel)]
    decide +kernel, class_82808⟩

private theorem row_83270 : Checked 83270 :=
  ⟨3381182368777894026227643267421, by
    rw [powMod_eq 44 2 modulus (lower + 83270) (by decide +kernel)]
    decide +kernel, class_83270⟩

private theorem row_83978 : Checked 83978 :=
  ⟨767386913805369807332987200900, by
    rw [powMod_eq 44 2 modulus (lower + 83978) (by decide +kernel)]
    decide +kernel, class_83978⟩

private theorem row_83988 : Checked 83988 :=
  ⟨2924288710005836206989301365532, by
    rw [powMod_eq 44 2 modulus (lower + 83988) (by decide +kernel)]
    decide +kernel, class_83988⟩

private theorem row_84620 : Checked 84620 :=
  ⟨3086478273103370915294143054957, by
    rw [powMod_eq 44 2 modulus (lower + 84620) (by decide +kernel)]
    decide +kernel, class_84620⟩

private theorem row_85038 : Checked 85038 :=
  ⟨1343439584711937064775245149514, by
    rw [powMod_eq 44 2 modulus (lower + 85038) (by decide +kernel)]
    decide +kernel, class_85038⟩

private theorem row_85058 : Checked 85058 :=
  ⟨2249233338532703007606226547566, by
    rw [powMod_eq 44 2 modulus (lower + 85058) (by decide +kernel)]
    decide +kernel, class_85058⟩

private theorem row_85236 : Checked 85236 :=
  ⟨1071134683603618213925956609813, by
    rw [powMod_eq 44 2 modulus (lower + 85236) (by decide +kernel)]
    decide +kernel, class_85236⟩

private theorem row_85308 : Checked 85308 :=
  ⟨3343644034260899551751699066674, by
    rw [powMod_eq 44 2 modulus (lower + 85308) (by decide +kernel)]
    decide +kernel, class_85308⟩

private theorem row_85556 : Checked 85556 :=
  ⟨836680254049406570515189037302, by
    rw [powMod_eq 44 2 modulus (lower + 85556) (by decide +kernel)]
    decide +kernel, class_85556⟩

private theorem row_85608 : Checked 85608 :=
  ⟨933668179945221436299557319466, by
    rw [powMod_eq 44 2 modulus (lower + 85608) (by decide +kernel)]
    decide +kernel, class_85608⟩

private theorem row_85824 : Checked 85824 :=
  ⟨2981349020924858640283150232881, by
    rw [powMod_eq 44 2 modulus (lower + 85824) (by decide +kernel)]
    decide +kernel, class_85824⟩

private theorem row_85868 : Checked 85868 :=
  ⟨2511886792947526161887840749651, by
    rw [powMod_eq 44 2 modulus (lower + 85868) (by decide +kernel)]
    decide +kernel, class_85868⟩

private theorem row_86102 : Checked 86102 :=
  ⟨89967021481886141570210257225, by
    rw [powMod_eq 44 2 modulus (lower + 86102) (by decide +kernel)]
    decide +kernel, class_86102⟩

private theorem row_86418 : Checked 86418 :=
  ⟨3009393792530087761871784045586, by
    rw [powMod_eq 44 2 modulus (lower + 86418) (by decide +kernel)]
    decide +kernel, class_86418⟩

private theorem row_86420 : Checked 86420 :=
  ⟨1736523709242813593513588914501, by
    rw [powMod_eq 44 2 modulus (lower + 86420) (by decide +kernel)]
    decide +kernel, class_86420⟩

private theorem row_86910 : Checked 86910 :=
  ⟨2175767060367561272556857122186, by
    rw [powMod_eq 44 2 modulus (lower + 86910) (by decide +kernel)]
    decide +kernel, class_86910⟩

private theorem row_87414 : Checked 87414 :=
  ⟨2286143161252953570108327250927, by
    rw [powMod_eq 44 2 modulus (lower + 87414) (by decide +kernel)]
    decide +kernel, class_87414⟩

private theorem row_87866 : Checked 87866 :=
  ⟨3257481268544602673918473668823, by
    rw [powMod_eq 44 2 modulus (lower + 87866) (by decide +kernel)]
    decide +kernel, class_87866⟩

private theorem row_118100 : Checked 118100 :=
  ⟨2228611663983535438152019559377, by
    rw [powMod_eq 44 2 modulus (lower + 118100) (by decide +kernel)]
    decide +kernel, class_118100⟩

private theorem row_118106 : Checked 118106 :=
  ⟨1850109862953256170757439139607, by
    rw [powMod_eq 44 2 modulus (lower + 118106) (by decide +kernel)]
    decide +kernel, class_118106⟩

private theorem row_118430 : Checked 118430 :=
  ⟨758574799684459136487609166390, by
    rw [powMod_eq 44 2 modulus (lower + 118430) (by decide +kernel)]
    decide +kernel, class_118430⟩

private theorem row_118572 : Checked 118572 :=
  ⟨3423965863373697060009733966102, by
    rw [powMod_eq 44 2 modulus (lower + 118572) (by decide +kernel)]
    decide +kernel, class_118572⟩

private theorem row_118826 : Checked 118826 :=
  ⟨2515343255576622226046243706664, by
    rw [powMod_eq 44 2 modulus (lower + 118826) (by decide +kernel)]
    decide +kernel, class_118826⟩

private theorem row_119090 : Checked 119090 :=
  ⟨1941954211019864900657555079925, by
    rw [powMod_eq 44 2 modulus (lower + 119090) (by decide +kernel)]
    decide +kernel, class_119090⟩

private theorem row_119144 : Checked 119144 :=
  ⟨1493562071976008338509413832256, by
    rw [powMod_eq 44 2 modulus (lower + 119144) (by decide +kernel)]
    decide +kernel, class_119144⟩

private theorem row_119358 : Checked 119358 :=
  ⟨1437587640332969596751168648353, by
    rw [powMod_eq 44 2 modulus (lower + 119358) (by decide +kernel)]
    decide +kernel, class_119358⟩

private theorem row_119576 : Checked 119576 :=
  ⟨2207130372616317456150582344959, by
    rw [powMod_eq 44 2 modulus (lower + 119576) (by decide +kernel)]
    decide +kernel, class_119576⟩

private theorem row_120282 : Checked 120282 :=
  ⟨3206953863082929478045731250141, by
    rw [powMod_eq 44 2 modulus (lower + 120282) (by decide +kernel)]
    decide +kernel, class_120282⟩

private theorem row_120548 : Checked 120548 :=
  ⟨1771261652344338052351219987240, by
    rw [powMod_eq 44 2 modulus (lower + 120548) (by decide +kernel)]
    decide +kernel, class_120548⟩

private theorem row_120584 : Checked 120584 :=
  ⟨3049817178874820301292549345069, by
    rw [powMod_eq 44 2 modulus (lower + 120584) (by decide +kernel)]
    decide +kernel, class_120584⟩

private theorem row_120678 : Checked 120678 :=
  ⟨357050277459534577306104020998, by
    rw [powMod_eq 44 2 modulus (lower + 120678) (by decide +kernel)]
    decide +kernel, class_120678⟩

private theorem row_121562 : Checked 121562 :=
  ⟨1098798643208640368959456667737, by
    rw [powMod_eq 44 2 modulus (lower + 121562) (by decide +kernel)]
    decide +kernel, class_121562⟩

private theorem row_121580 : Checked 121580 :=
  ⟨2036892407826080014822154732881, by
    rw [powMod_eq 44 2 modulus (lower + 121580) (by decide +kernel)]
    decide +kernel, class_121580⟩

private theorem row_121898 : Checked 121898 :=
  ⟨3236214127240581303203710031218, by
    rw [powMod_eq 44 2 modulus (lower + 121898) (by decide +kernel)]
    decide +kernel, class_121898⟩

private theorem row_122174 : Checked 122174 :=
  ⟨3369263180755042500453421048678, by
    rw [powMod_eq 44 2 modulus (lower + 122174) (by decide +kernel)]
    decide +kernel, class_122174⟩

private theorem row_122204 : Checked 122204 :=
  ⟨3216473230839483003794316483565, by
    rw [powMod_eq 44 2 modulus (lower + 122204) (by decide +kernel)]
    decide +kernel, class_122204⟩

private theorem row_122474 : Checked 122474 :=
  ⟨856316030553640873091227736299, by
    rw [powMod_eq 44 2 modulus (lower + 122474) (by decide +kernel)]
    decide +kernel, class_122474⟩

private theorem all_checked : ∀ r ∈ classes, Checked r := by
  simp only [classes, List.forall_mem_cons]
  exact ⟨row_2, row_8, row_186, row_332, row_992, row_1260, row_1644, row_1878,
    row_2454, row_2456, row_3336, row_3464, row_3482, row_5246, row_6560, row_6830,
    row_6876, row_7362, row_7686, row_8034, row_8120, row_8664, row_8682, row_8966,
    row_39368, row_39390, row_39492, row_39606, row_40826, row_41042, row_41064, row_41066,
    row_41298, row_41372, row_41568, row_42270, row_42302, row_42614, row_43112, row_43404,
    row_43904, row_44732, row_44930, row_45810, row_45926, row_46070, row_46086, row_46190,
    row_46196, row_46712, row_47430, row_47886, row_78756, row_78758, row_78804, row_78972,
    row_78974, row_79506, row_79724, row_79776, row_79778, row_79922, row_80192, row_80214,
    row_80376, row_80378, row_80432, row_80576, row_80664, row_80934, row_81312, row_81636,
    row_82298, row_82478, row_82808, row_83270, row_83978, row_83988, row_84620, row_85038,
    row_85058, row_85236, row_85308, row_85556, row_85608, row_85824, row_85868, row_86102,
    row_86418, row_86420, row_86910, row_87414, row_87866, row_118100, row_118106, row_118430,
    row_118572, row_118826, row_119090, row_119144, row_119358, row_119576, row_120282, row_120548,
    row_120584, row_120678, row_121562, row_121580, row_121898, row_122174, row_122204, row_122474, List.forall_mem_nil _⟩

theorem bounded : H2 := by
  intro n hlo hhi hc
  have hdec : lower + (n - lower) = n := by unfold lower; omega
  have hbound : n - lower ≤ width := by unfold lower width; omega
  have hmod : (n - lower) % period 12 = n % 1062882 := by
    rw [show period 12 = 1062882 by decide +kernel]
    conv_rhs => rw [← hdec]
    rw [Nat.add_mod, show lower % 1062882 = 0 by decide +kernel, zero_add, Nat.mod_mod]
  obtain ⟨x, hx, hok⟩ := all_checked _ hc
  simpa only [hdec, digitCount] using
    tree_sound 9 12 _ x firstStep (n - lower) (by decide +kernel)
      hbound hmod hx firstStep_eq hok

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H2.bounded
