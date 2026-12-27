import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
At level j, each node represents offsets in one class modulo 2 * 3 ^ j.
Ternary digit j is constant on that class. A digit 2 closes the node.
Otherwise the checker tests three lifts. At the last level the period
exceeds the interval width, so each class contains at most one exponent.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1 (H1)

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

private def lower : ℕ := 63034217010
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

private theorem class_2 : tree 9 12 2 1465279374652272592144641830236 firstStep = true :=
  (tree_join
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
    (by decide +kernel)))
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_2 : Checked 2 :=
  ⟨1465279374652272592144641830236, by
    rw [powMod_eq 44 2 modulus (lower + 2) (by decide +kernel)]
    decide +kernel, class_2⟩

private theorem class_8 : tree 9 12 8 1068416829847608811495151724517 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))
    (by decide +kernel)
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
    (by decide +kernel)))))

private theorem row_8 : Checked 8 :=
  ⟨1068416829847608811495151724517, by
    rw [powMod_eq 44 2 modulus (lower + 8) (by decide +kernel)]
    decide +kernel, class_8⟩

private theorem class_186 : tree 9 12 186 1267407378451648494287536344058 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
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
    (by decide +kernel))

private theorem row_186 : Checked 186 :=
  ⟨1267407378451648494287536344058, by
    rw [powMod_eq 44 2 modulus (lower + 186) (by decide +kernel)]
    decide +kernel, class_186⟩

private theorem class_332 : tree 9 12 332 2384440200766858991284835026627 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)))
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
    (by decide +kernel))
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
    (by decide +kernel)))

private theorem row_332 : Checked 332 :=
  ⟨2384440200766858991284835026627, by
    rw [powMod_eq 44 2 modulus (lower + 332) (by decide +kernel)]
    decide +kernel, class_332⟩

private theorem class_992 : tree 9 12 992 2091292435061534422187410888084 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))

private theorem row_992 : Checked 992 :=
  ⟨2091292435061534422187410888084, by
    rw [powMod_eq 44 2 modulus (lower + 992) (by decide +kernel)]
    decide +kernel, class_992⟩

private theorem class_1260 : tree 9 12 1260 2076925449012069947657307214609 firstStep = true :=
  (tree_join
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
    (by decide +kernel))

private theorem row_1260 : Checked 1260 :=
  ⟨2076925449012069947657307214609, by
    rw [powMod_eq 44 2 modulus (lower + 1260) (by decide +kernel)]
    decide +kernel, class_1260⟩

private theorem class_1644 : tree 9 12 1644 2532007264138146065279274522535 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))

private theorem row_1644 : Checked 1644 :=
  ⟨2532007264138146065279274522535, by
    rw [powMod_eq 44 2 modulus (lower + 1644) (by decide +kernel)]
    decide +kernel, class_1644⟩

private theorem class_1878 : tree 9 12 1878 2491785207898684942825957184758 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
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
    (by decide +kernel)))

private theorem row_1878 : Checked 1878 :=
  ⟨2491785207898684942825957184758, by
    rw [powMod_eq 44 2 modulus (lower + 1878) (by decide +kernel)]
    decide +kernel, class_1878⟩

private theorem class_2454 : tree 9 12 2454 3251805829908094682881819815592 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))
    (by decide +kernel))

private theorem row_2454 : Checked 2454 :=
  ⟨3251805829908094682881819815592, by
    rw [powMod_eq 44 2 modulus (lower + 2454) (by decide +kernel)]
    decide +kernel, class_2454⟩

private theorem class_2456 : tree 9 12 2456 2706171858754841277553731994525 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))))
    (by decide +kernel))

private theorem row_2456 : Checked 2456 :=
  ⟨2706171858754841277553731994525, by
    rw [powMod_eq 44 2 modulus (lower + 2456) (by decide +kernel)]
    decide +kernel, class_2456⟩

private theorem class_3336 : tree 9 12 3336 3038229316093766811080987666017 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_3336 : Checked 3336 :=
  ⟨3038229316093766811080987666017, by
    rw [powMod_eq 44 2 modulus (lower + 3336) (by decide +kernel)]
    decide +kernel, class_3336⟩

private theorem class_3464 : tree 9 12 3464 600734274663340656239162598418 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))
    (by decide +kernel))

private theorem row_3464 : Checked 3464 :=
  ⟨600734274663340656239162598418, by
    rw [powMod_eq 44 2 modulus (lower + 3464) (by decide +kernel)]
    decide +kernel, class_3464⟩

private theorem class_3482 : tree 9 12 3482 3278331091565417780765267082970 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)))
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
    (by decide +kernel)))))

private theorem row_3482 : Checked 3482 :=
  ⟨3278331091565417780765267082970, by
    rw [powMod_eq 44 2 modulus (lower + 3482) (by decide +kernel)]
    decide +kernel, class_3482⟩

private theorem class_5246 : tree 9 12 5246 614376501412391915675961419770 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel)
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
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))))

private theorem row_5246 : Checked 5246 :=
  ⟨614376501412391915675961419770, by
    rw [powMod_eq 44 2 modulus (lower + 5246) (by decide +kernel)]
    decide +kernel, class_5246⟩

private theorem class_6560 : tree 9 12 6560 2732271359613870272267535178423 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))))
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
    (by decide +kernel)))))
    (by decide +kernel))

private theorem row_6560 : Checked 6560 :=
  ⟨2732271359613870272267535178423, by
    rw [powMod_eq 44 2 modulus (lower + 6560) (by decide +kernel)]
    decide +kernel, class_6560⟩

private theorem class_6830 : tree 9 12 6830 3101155367874731987580679126729 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)))
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))))))

private theorem row_6830 : Checked 6830 :=
  ⟨3101155367874731987580679126729, by
    rw [powMod_eq 44 2 modulus (lower + 6830) (by decide +kernel)]
    decide +kernel, class_6830⟩

private theorem class_6876 : tree 9 12 6876 142596199548106865448826277665 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))))
    (tree_join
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
    (by decide +kernel)))))

private theorem row_6876 : Checked 6876 :=
  ⟨142596199548106865448826277665, by
    rw [powMod_eq 44 2 modulus (lower + 6876) (by decide +kernel)]
    decide +kernel, class_6876⟩

private theorem class_7362 : tree 9 12 7362 798270770026112126488884854695 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))))
    (by decide +kernel))

private theorem row_7362 : Checked 7362 :=
  ⟨798270770026112126488884854695, by
    rw [powMod_eq 44 2 modulus (lower + 7362) (by decide +kernel)]
    decide +kernel, class_7362⟩

private theorem class_7686 : tree 9 12 7686 838411176095676655065560283940 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
    (by decide +kernel)))
    (by decide +kernel)
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))
    (by decide +kernel))))

private theorem row_7686 : Checked 7686 :=
  ⟨838411176095676655065560283940, by
    rw [powMod_eq 44 2 modulus (lower + 7686) (by decide +kernel)]
    decide +kernel, class_7686⟩

private theorem class_8034 : tree 9 12 8034 1811735363929547673519730081642 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))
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
    (by decide +kernel))

private theorem row_8034 : Checked 8034 :=
  ⟨1811735363929547673519730081642, by
    rw [powMod_eq 44 2 modulus (lower + 8034) (by decide +kernel)]
    decide +kernel, class_8034⟩

private theorem class_8120 : tree 9 12 8120 2670135949181723164399348777003 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))))
    (by decide +kernel)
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
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_8120 : Checked 8120 :=
  ⟨2670135949181723164399348777003, by
    rw [powMod_eq 44 2 modulus (lower + 8120) (by decide +kernel)]
    decide +kernel, class_8120⟩

private theorem class_8664 : tree 9 12 8664 855547559603116727144411895742 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))))
    (by decide +kernel))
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
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))
    (by decide +kernel))))

private theorem row_8664 : Checked 8664 :=
  ⟨855547559603116727144411895742, by
    rw [powMod_eq 44 2 modulus (lower + 8664) (by decide +kernel)]
    decide +kernel, class_8664⟩

private theorem class_8682 : tree 9 12 8682 2167058373685872632640881913052 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))

private theorem row_8682 : Checked 8682 :=
  ⟨2167058373685872632640881913052, by
    rw [powMod_eq 44 2 modulus (lower + 8682) (by decide +kernel)]
    decide +kernel, class_8682⟩

private theorem class_8966 : tree 9 12 8966 2299656049024001386719677457352 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))))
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
    (by decide +kernel))))

private theorem row_8966 : Checked 8966 :=
  ⟨2299656049024001386719677457352, by
    rw [powMod_eq 44 2 modulus (lower + 8966) (by decide +kernel)]
    decide +kernel, class_8966⟩

private theorem class_39368 : tree 9 12 39368 124743569026458315532487174302 firstStep = true :=
  (tree_join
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
    (by decide +kernel))

private theorem row_39368 : Checked 39368 :=
  ⟨124743569026458315532487174302, by
    rw [powMod_eq 44 2 modulus (lower + 39368) (by decide +kernel)]
    decide +kernel, class_39368⟩

private theorem class_39390 : tree 9 12 39390 1444741058336308948672295294152 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))))
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_39390 : Checked 39390 :=
  ⟨1444741058336308948672295294152, by
    rw [powMod_eq 44 2 modulus (lower + 39390) (by decide +kernel)]
    decide +kernel, class_39390⟩

private theorem class_39492 : tree 9 12 39492 1527633518822469109278131645080 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))))

private theorem row_39492 : Checked 39492 :=
  ⟨1527633518822469109278131645080, by
    rw [powMod_eq 44 2 modulus (lower + 39492) (by decide +kernel)]
    decide +kernel, class_39492⟩

private theorem class_39606 : tree 9 12 39606 1997798713292150613840504023992 firstStep = true :=
  (tree_join
    (tree_join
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
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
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
    (by decide +kernel))

private theorem row_39606 : Checked 39606 :=
  ⟨1997798713292150613840504023992, by
    rw [powMod_eq 44 2 modulus (lower + 39606) (by decide +kernel)]
    decide +kernel, class_39606⟩

private theorem class_40826 : tree 9 12 40826 1319539720927418822369640093907 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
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
    (by decide +kernel)))

private theorem row_40826 : Checked 40826 :=
  ⟨1319539720927418822369640093907, by
    rw [powMod_eq 44 2 modulus (lower + 40826) (by decide +kernel)]
    decide +kernel, class_40826⟩

private theorem class_41042 : tree 9 12 41042 1269356205821945253925985549365 firstStep = true :=
  (tree_join
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))))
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
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))))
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
    (by decide +kernel))

private theorem row_41042 : Checked 41042 :=
  ⟨1269356205821945253925985549365, by
    rw [powMod_eq 44 2 modulus (lower + 41042) (by decide +kernel)]
    decide +kernel, class_41042⟩

private theorem class_41064 : tree 9 12 41064 1700787455958361395566750055220 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))
    (by decide +kernel))))

private theorem row_41064 : Checked 41064 :=
  ⟨1700787455958361395566750055220, by
    rw [powMod_eq 44 2 modulus (lower + 41064) (by decide +kernel)]
    decide +kernel, class_41064⟩

private theorem class_41066 : tree 9 12 41066 3369466003540933097609151131599 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))
    (by decide +kernel))

private theorem row_41066 : Checked 41066 :=
  ⟨3369466003540933097609151131599, by
    rw [powMod_eq 44 2 modulus (lower + 41066) (by decide +kernel)]
    decide +kernel, class_41066⟩

private theorem class_41298 : tree 9 12 41298 1400303426111280130880203205743 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))

private theorem row_41298 : Checked 41298 :=
  ⟨1400303426111280130880203205743, by
    rw [powMod_eq 44 2 modulus (lower + 41298) (by decide +kernel)]
    decide +kernel, class_41298⟩

private theorem class_41372 : tree 9 12 41372 1245799335571517482388812459642 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)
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
    (by decide +kernel)))))

private theorem row_41372 : Checked 41372 :=
  ⟨1245799335571517482388812459642, by
    rw [powMod_eq 44 2 modulus (lower + 41372) (by decide +kernel)]
    decide +kernel, class_41372⟩

private theorem class_41568 : tree 9 12 41568 752550731898508753653677207113 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_41568 : Checked 41568 :=
  ⟨752550731898508753653677207113, by
    rw [powMod_eq 44 2 modulus (lower + 41568) (by decide +kernel)]
    decide +kernel, class_41568⟩

private theorem class_42270 : tree 9 12 42270 649426506153202339181746533892 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))))
    (by decide +kernel)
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))))

private theorem row_42270 : Checked 42270 :=
  ⟨649426506153202339181746533892, by
    rw [powMod_eq 44 2 modulus (lower + 42270) (by decide +kernel)]
    decide +kernel, class_42270⟩

private theorem class_42302 : tree 9 12 42302 2728459505252456321650681054540 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (by decide +kernel)))

private theorem row_42302 : Checked 42302 :=
  ⟨2728459505252456321650681054540, by
    rw [powMod_eq 44 2 modulus (lower + 42302) (by decide +kernel)]
    decide +kernel, class_42302⟩

private theorem class_42614 : tree 9 12 42614 1266396837551362581665387393407 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)))))

private theorem row_42614 : Checked 42614 :=
  ⟨1266396837551362581665387393407, by
    rw [powMod_eq 44 2 modulus (lower + 42614) (by decide +kernel)]
    decide +kernel, class_42614⟩

private theorem class_43112 : tree 9 12 43112 222736557241602542308541198134 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_43112 : Checked 43112 :=
  ⟨222736557241602542308541198134, by
    rw [powMod_eq 44 2 modulus (lower + 43112) (by decide +kernel)]
    decide +kernel, class_43112⟩

private theorem class_43404 : tree 9 12 43404 1585598687037566196064520614786 firstStep = true :=
  (tree_join
    (tree_join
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
    (by decide +kernel))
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
    (by decide +kernel))

private theorem row_43404 : Checked 43404 :=
  ⟨1585598687037566196064520614786, by
    rw [powMod_eq 44 2 modulus (lower + 43404) (by decide +kernel)]
    decide +kernel, class_43404⟩

private theorem class_43904 : tree 9 12 43904 1593963805310508210408069723247 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (by decide +kernel))

private theorem row_43904 : Checked 43904 :=
  ⟨1593963805310508210408069723247, by
    rw [powMod_eq 44 2 modulus (lower + 43904) (by decide +kernel)]
    decide +kernel, class_43904⟩

private theorem class_44732 : tree 9 12 44732 260128505755070855941467005959 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_44732 : Checked 44732 :=
  ⟨260128505755070855941467005959, by
    rw [powMod_eq 44 2 modulus (lower + 44732) (by decide +kernel)]
    decide +kernel, class_44732⟩

private theorem class_44930 : tree 9 12 44930 1954181452251030047639397251878 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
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
    (by decide +kernel))
    (by decide +kernel))

private theorem row_44930 : Checked 44930 :=
  ⟨1954181452251030047639397251878, by
    rw [powMod_eq 44 2 modulus (lower + 44930) (by decide +kernel)]
    decide +kernel, class_44930⟩

private theorem class_45810 : tree 9 12 45810 303761048701321089473918131441 firstStep = true :=
  (tree_join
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
    (by decide +kernel)))
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))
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
    (by decide +kernel))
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
    (by decide +kernel))))))
    (by decide +kernel))

private theorem row_45810 : Checked 45810 :=
  ⟨303761048701321089473918131441, by
    rw [powMod_eq 44 2 modulus (lower + 45810) (by decide +kernel)]
    decide +kernel, class_45810⟩

private theorem class_45926 : tree 9 12 45926 1324366580301652485952595791312 firstStep = true :=
  (tree_join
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
    (by decide +kernel)))
    (by decide +kernel))

private theorem row_45926 : Checked 45926 :=
  ⟨1324366580301652485952595791312, by
    rw [powMod_eq 44 2 modulus (lower + 45926) (by decide +kernel)]
    decide +kernel, class_45926⟩

private theorem class_46070 : tree 9 12 46070 1978663259142592833021033995059 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)))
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
    (by decide +kernel))))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))))

private theorem row_46070 : Checked 46070 :=
  ⟨1978663259142592833021033995059, by
    rw [powMod_eq 44 2 modulus (lower + 46070) (by decide +kernel)]
    decide +kernel, class_46070⟩

private theorem class_46086 : tree 9 12 46086 605877822229921762813043489659 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_46086 : Checked 46086 :=
  ⟨605877822229921762813043489659, by
    rw [powMod_eq 44 2 modulus (lower + 46086) (by decide +kernel)]
    decide +kernel, class_46086⟩

private theorem class_46190 : tree 9 12 46190 1596343452712987163376017215786 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))))
    (by decide +kernel))

private theorem row_46190 : Checked 46190 :=
  ⟨1596343452712987163376017215786, by
    rw [powMod_eq 44 2 modulus (lower + 46190) (by decide +kernel)]
    decide +kernel, class_46190⟩

private theorem class_46196 : tree 9 12 46196 2589150185148316400987478221155 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel)))
    (by decide +kernel)))

private theorem row_46196 : Checked 46196 :=
  ⟨2589150185148316400987478221155, by
    rw [powMod_eq 44 2 modulus (lower + 46196) (by decide +kernel)]
    decide +kernel, class_46196⟩

private theorem class_46712 : tree 9 12 46712 2949315798818012275201448479918 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))

private theorem row_46712 : Checked 46712 :=
  ⟨2949315798818012275201448479918, by
    rw [powMod_eq 44 2 modulus (lower + 46712) (by decide +kernel)]
    decide +kernel, class_46712⟩

private theorem class_47430 : tree 9 12 47430 392550401291254672437335334385 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (by decide +kernel))
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_47430 : Checked 47430 :=
  ⟨392550401291254672437335334385, by
    rw [powMod_eq 44 2 modulus (lower + 47430) (by decide +kernel)]
    decide +kernel, class_47430⟩

private theorem class_47886 : tree 9 12 47886 1908289447623968225505200117479 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))
    (by decide +kernel))

private theorem row_47886 : Checked 47886 :=
  ⟨1908289447623968225505200117479, by
    rw [powMod_eq 44 2 modulus (lower + 47886) (by decide +kernel)]
    decide +kernel, class_47886⟩

private theorem class_78756 : tree 9 12 78756 200710799994132185368044700981 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel))))

private theorem row_78756 : Checked 78756 :=
  ⟨200710799994132185368044700981, by
    rw [powMod_eq 44 2 modulus (lower + 78756) (by decide +kernel)]
    decide +kernel, class_78756⟩

private theorem class_78758 : tree 9 12 78758 802843199976528741472178803924 firstStep = true :=
  (tree_join
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel)))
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
    (by decide +kernel))))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))))
    (by decide +kernel))

private theorem row_78758 : Checked 78758 :=
  ⟨802843199976528741472178803924, by
    rw [powMod_eq 44 2 modulus (lower + 78758) (by decide +kernel)]
    decide +kernel, class_78758⟩

private theorem class_78804 : tree 9 12 78804 806780325067689821526517970494 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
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
    (by decide +kernel))

private theorem row_78804 : Checked 78804 :=
  ⟨806780325067689821526517970494, by
    rw [powMod_eq 44 2 modulus (lower + 78804) (by decide +kernel)]
    decide +kernel, class_78804⟩

private theorem class_78972 : tree 9 12 78972 2078922027761185339434000721672 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (by decide +kernel))

private theorem row_78972 : Checked 78972 :=
  ⟨2078922027761185339434000721672, by
    rw [powMod_eq 44 2 modulus (lower + 78972) (by decide +kernel)]
    decide +kernel, class_78972⟩

private theorem class_78974 : tree 9 12 78974 1448320470459716388420304708126 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))))
    (by decide +kernel)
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
    (by decide +kernel)))

private theorem row_78974 : Checked 78974 :=
  ⟨1448320470459716388420304708126, by
    rw [powMod_eq 44 2 modulus (lower + 78974) (by decide +kernel)]
    decide +kernel, class_78974⟩

private theorem class_79506 : tree 9 12 79506 1645167877711105782635450969140 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))))

private theorem row_79506 : Checked 79506 :=
  ⟨1645167877711105782635450969140, by
    rw [powMod_eq 44 2 modulus (lower + 79506) (by decide +kernel)]
    decide +kernel, class_79506⟩

private theorem class_79724 : tree 9 12 79724 902910084089543634362859767281 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)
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
    (by decide +kernel)))))

private theorem row_79724 : Checked 79724 :=
  ⟨902910084089543634362859767281, by
    rw [powMod_eq 44 2 modulus (lower + 79724) (by decide +kernel)]
    decide +kernel, class_79724⟩

private theorem class_79776 : tree 9 12 79776 3343589003950785318359471672881 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))))

private theorem row_79776 : Checked 79776 :=
  ⟨3343589003950785318359471672881, by
    rw [powMod_eq 44 2 modulus (lower + 79776) (by decide +kernel)]
    decide +kernel, class_79776⟩

private theorem class_79778 : tree 9 12 79778 3073304554925603819464339423681 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (by decide +kernel)))

private theorem row_79778 : Checked 79778 :=
  ⟨3073304554925603819464339423681, by
    rw [powMod_eq 44 2 modulus (lower + 79778) (by decide +kernel)]
    decide +kernel, class_79778⟩

private theorem class_79922 : tree 9 12 79922 2673270552978211179658353247444 firstStep = true :=
  (tree_join
    (tree_join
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
    (by decide +kernel)))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel))

private theorem row_79922 : Checked 79922 :=
  ⟨2673270552978211179658353247444, by
    rw [powMod_eq 44 2 modulus (lower + 79922) (by decide +kernel)]
    decide +kernel, class_79922⟩

private theorem class_80192 : tree 9 12 80192 3211129249286210726832621619546 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (by decide +kernel))

private theorem row_80192 : Checked 80192 :=
  ⟨3211129249286210726832621619546, by
    rw [powMod_eq 44 2 modulus (lower + 80192) (by decide +kernel)]
    decide +kernel, class_80192⟩

private theorem class_80214 : tree 9 12 80214 2587575605493463276686947096815 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))

private theorem row_80214 : Checked 80214 :=
  ⟨2587575605493463276686947096815, by
    rw [powMod_eq 44 2 modulus (lower + 80214) (by decide +kernel)]
    decide +kernel, class_80214⟩

private theorem class_80376 : tree 9 12 80376 840699901867912117581335297806 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))

private theorem row_80376 : Checked 80376 :=
  ⟨840699901867912117581335297806, by
    rw [powMod_eq 44 2 modulus (lower + 80376) (by decide +kernel)]
    decide +kernel, class_80376⟩

private theorem class_80378 : tree 9 12 80378 3362799607471648470325341191224 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel))

private theorem row_80378 : Checked 80378 :=
  ⟨3362799607471648470325341191224, by
    rw [powMod_eq 44 2 modulus (lower + 80378) (by decide +kernel)]
    decide +kernel, class_80378⟩

private theorem class_80432 : tree 9 12 80432 3390482681591421602299922692303 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))))
    (by decide +kernel))

private theorem row_80432 : Checked 80432 :=
  ⟨3390482681591421602299922692303, by
    rw [powMod_eq 44 2 modulus (lower + 80432) (by decide +kernel)]
    decide +kernel, class_80432⟩

private theorem class_80576 : tree 9 12 80576 3226722859400139610280964448654 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))))

private theorem row_80576 : Checked 80576 :=
  ⟨3226722859400139610280964448654, by
    rw [powMod_eq 44 2 modulus (lower + 80576) (by decide +kernel)]
    decide +kernel, class_80576⟩

private theorem class_80664 : tree 9 12 80664 1261912318939976020198781731570 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))
    (by decide +kernel))

private theorem row_80664 : Checked 80664 :=
  ⟨1261912318939976020198781731570, by
    rw [powMod_eq 44 2 modulus (lower + 80664) (by decide +kernel)]
    decide +kernel, class_80664⟩

private theorem class_80934 : tree 9 12 80934 1777888164245259492160901640478 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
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
    (by decide +kernel)))))

private theorem row_80934 : Checked 80934 :=
  ⟨1777888164245259492160901640478, by
    rw [powMod_eq 44 2 modulus (lower + 80934) (by decide +kernel)]
    decide +kernel, class_80934⟩

private theorem class_81312 : tree 9 12 81312 1357525687615513402461455217340 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))
    (by decide +kernel)))
    (by decide +kernel)
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_81312 : Checked 81312 :=
  ⟨1357525687615513402461455217340, by
    rw [powMod_eq 44 2 modulus (lower + 81312) (by decide +kernel)]
    decide +kernel, class_81312⟩

private theorem class_81636 : tree 9 12 81636 1470224365430603286052834513822 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))

private theorem row_81636 : Checked 81636 :=
  ⟨1470224365430603286052834513822, by
    rw [powMod_eq 44 2 modulus (lower + 81636) (by decide +kernel)]
    decide +kernel, class_81636⟩

private theorem class_82298 : tree 9 12 82298 1835494205753676420520921912045 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))
    (by decide +kernel))

private theorem row_82298 : Checked 82298 :=
  ⟨1835494205753676420520921912045, by
    rw [powMod_eq 44 2 modulus (lower + 82298) (by decide +kernel)]
    decide +kernel, class_82298⟩

private theorem class_82478 : tree 9 12 82478 2235561287472784815816604222714 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))

private theorem row_82478 : Checked 82478 :=
  ⟨2235561287472784815816604222714, by
    rw [powMod_eq 44 2 modulus (lower + 82478) (by decide +kernel)]
    decide +kernel, class_82478⟩

private theorem class_82808 : tree 9 12 82808 997775524226044660109818729747 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))

private theorem row_82808 : Checked 82808 :=
  ⟨997775524226044660109818729747, by
    rw [powMod_eq 44 2 modulus (lower + 82808) (by decide +kernel)]
    decide +kernel, class_82808⟩

private theorem class_83270 : tree 9 12 83270 2639464849251016054388736344554 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))))

private theorem row_83270 : Checked 83270 :=
  ⟨2639464849251016054388736344554, by
    rw [powMod_eq 44 2 modulus (lower + 83270) (by decide +kernel)]
    decide +kernel, class_83270⟩

private theorem class_83978 : tree 9 12 83978 446000553132110292317911482820 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel)))))

private theorem row_83978 : Checked 83978 :=
  ⟨446000553132110292317911482820, by
    rw [powMod_eq 44 2 modulus (lower + 83978) (by decide +kernel)]
    decide +kernel, class_83978⟩

private theorem class_83988 : tree 9 12 83988 24618308376778874047429533307 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))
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
    (by decide +kernel))))

private theorem row_83988 : Checked 83988 :=
  ⟨24618308376778874047429533307, by
    rw [powMod_eq 44 2 modulus (lower + 83988) (by decide +kernel)]
    decide +kernel, class_83988⟩

private theorem class_84620 : tree 9 12 84620 1589527742430791540857724206213 firstStep = true :=
  (tree_join
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))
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
    (by decide +kernel)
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
    (by decide +kernel)))

private theorem row_84620 : Checked 84620 :=
  ⟨1589527742430791540857724206213, by
    rw [powMod_eq 44 2 modulus (lower + 84620) (by decide +kernel)]
    decide +kernel, class_84620⟩

private theorem class_85038 : tree 9 12 85038 1132566425445826622724955137982 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))))
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_85038 : Checked 85038 :=
  ⟨1132566425445826622724955137982, by
    rw [powMod_eq 44 2 modulus (lower + 85038) (by decide +kernel)]
    decide +kernel, class_85038⟩

private theorem class_85058 : tree 9 12 85058 1218674274143781709557047708410 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel)))

private theorem row_85058 : Checked 85058 :=
  ⟨1218674274143781709557047708410, by
    rw [powMod_eq 44 2 modulus (lower + 85058) (by decide +kernel)]
    decide +kernel, class_85058⟩

private theorem class_85236 : tree 9 12 85236 704140152184263291976401589765 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))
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
    (by decide +kernel))))))

private theorem row_85236 : Checked 85236 :=
  ⟨704140152184263291976401589765, by
    rw [powMod_eq 44 2 modulus (lower + 85236) (by decide +kernel)]
    decide +kernel, class_85236⟩

private theorem class_85308 : tree 9 12 85308 839071433624314463478015039136 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))

private theorem row_85308 : Checked 85308 :=
  ⟨839071433624314463478015039136, by
    rw [powMod_eq 44 2 modulus (lower + 85308) (by decide +kernel)]
    decide +kernel, class_85308⟩

private theorem class_85556 : tree 9 12 85556 2265278856517925089072793888179 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))
    (by decide +kernel))

private theorem row_85556 : Checked 85556 :=
  ⟨2265278856517925089072793888179, by
    rw [powMod_eq 44 2 modulus (lower + 85556) (by decide +kernel)]
    decide +kernel, class_85556⟩

private theorem class_85608 : tree 9 12 85608 862573284921859240409639004124 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))

private theorem row_85608 : Checked 85608 :=
  ⟨862573284921859240409639004124, by
    rw [powMod_eq 44 2 modulus (lower + 85608) (by decide +kernel)]
    decide +kernel, class_85608⟩

private theorem class_85824 : tree 9 12 85824 2490955281656576566862611015603 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))

private theorem row_85824 : Checked 85824 :=
  ⟨2490955281656576566862611015603, by
    rw [powMod_eq 44 2 modulus (lower + 85824) (by decide +kernel)]
    decide +kernel, class_85824⟩

private theorem class_85868 : tree 9 12 85868 2509299639376302285644107635805 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))

private theorem row_85868 : Checked 85868 :=
  ⟨2509299639376302285644107635805, by
    rw [powMod_eq 44 2 modulus (lower + 85868) (by decide +kernel)]
    decide +kernel, class_85868⟩

private theorem class_86102 : tree 9 12 86102 2858159741502145500033482475544 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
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
    (by decide +kernel)))))

private theorem row_86102 : Checked 86102 :=
  ⟨2858159741502145500033482475544, by
    rw [powMod_eq 44 2 modulus (lower + 86102) (by decide +kernel)]
    decide +kernel, class_86102⟩

private theorem class_86418 : tree 9 12 86418 1291067626285791164098745720830 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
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
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))
    (by decide +kernel))))

private theorem row_86418 : Checked 86418 :=
  ⟨1291067626285791164098745720830, by
    rw [powMod_eq 44 2 modulus (lower + 86418) (by decide +kernel)]
    decide +kernel, class_86418⟩

private theorem class_86420 : tree 9 12 86420 1730586684850652171737133794039 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))))))
    (by decide +kernel))

private theorem row_86420 : Checked 86420 :=
  ⟨1730586684850652171737133794039, by
    rw [powMod_eq 44 2 modulus (lower + 86420) (by decide +kernel)]
    decide +kernel, class_86420⟩

private theorem class_86910 : tree 9 12 86910 1944781949811597477201538722496 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel)))
    (by decide +kernel))

private theorem row_86910 : Checked 86910 :=
  ⟨1944781949811597477201538722496, by
    rw [powMod_eq 44 2 modulus (lower + 86910) (by decide +kernel)]
    decide +kernel, class_86910⟩

private theorem class_87414 : tree 9 12 87414 1768882499788069981841892278761 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))))

private theorem row_87414 : Checked 87414 :=
  ⟨1768882499788069981841892278761, by
    rw [powMod_eq 44 2 modulus (lower + 87414) (by decide +kernel)]
    decide +kernel, class_87414⟩

private theorem class_87866 : tree 9 12 87866 6889446656356361084613240439 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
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
    (by decide +kernel)))

private theorem row_87866 : Checked 87866 :=
  ⟨6889446656356361084613240439, by
    rw [powMod_eq 44 2 modulus (lower + 87866) (by decide +kernel)]
    decide +kernel, class_87866⟩

private theorem class_118100 : tree 9 12 118100 2171670465732759572863317016243 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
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
    (by decide +kernel)))))))

private theorem row_118100 : Checked 118100 :=
  ⟨2171670465732759572863317016243, by
    rw [powMod_eq 44 2 modulus (lower + 118100) (by decide +kernel)]
    decide +kernel, class_118100⟩

private theorem class_118106 : tree 9 12 118106 1639556995196113276938325468312 firstStep = true :=
  (tree_join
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
    (by decide +kernel))

private theorem row_118106 : Checked 118106 :=
  ⟨1639556995196113276938325468312, by
    rw [powMod_eq 44 2 modulus (lower + 118106) (by decide +kernel)]
    decide +kernel, class_118106⟩

private theorem class_118430 : tree 9 12 118430 3122715518294723573981594967706 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))))
    (by decide +kernel)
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
    (by decide +kernel))))

private theorem row_118430 : Checked 118430 :=
  ⟨3122715518294723573981594967706, by
    rw [powMod_eq 44 2 modulus (lower + 118430) (by decide +kernel)]
    decide +kernel, class_118430⟩

private theorem class_118572 : tree 9 12 118572 1222234995281675841794487307600 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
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
    (by decide +kernel)))
    (by decide +kernel))
    (by decide +kernel))

private theorem row_118572 : Checked 118572 :=
  ⟨1222234995281675841794487307600, by
    rw [powMod_eq 44 2 modulus (lower + 118572) (by decide +kernel)]
    decide +kernel, class_118572⟩

private theorem class_118826 : tree 9 12 118826 2429573389879299736322994998710 firstStep = true :=
  (tree_join
    (tree_join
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
    (by decide +kernel))
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_118826 : Checked 118826 :=
  ⟨2429573389879299736322994998710, by
    rw [powMod_eq 44 2 modulus (lower + 118826) (by decide +kernel)]
    decide +kernel, class_118826⟩

private theorem class_119090 : tree 9 12 119090 2996124749500665768311999311843 firstStep = true :=
  (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))))))

private theorem row_119090 : Checked 119090 :=
  ⟨2996124749500665768311999311843, by
    rw [powMod_eq 44 2 modulus (lower + 119090) (by decide +kernel)]
    decide +kernel, class_119090⟩

private theorem class_119144 : tree 9 12 119144 2016774388368409573272388344385 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))

private theorem row_119144 : Checked 119144 :=
  ⟨2016774388368409573272388344385, by
    rw [powMod_eq 44 2 modulus (lower + 119144) (by decide +kernel)]
    decide +kernel, class_119144⟩

private theorem class_119358 : tree 9 12 119358 2318803136949725172854648336593 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))

private theorem row_119358 : Checked 119358 :=
  ⟨2318803136949725172854648336593, by
    rw [powMod_eq 44 2 modulus (lower + 119358) (by decide +kernel)]
    decide +kernel, class_119358⟩

private theorem class_119576 : tree 9 12 119576 3302575983273902278960306306084 firstStep = true :=
  (tree_join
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
    (by decide +kernel)
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel)))

private theorem row_119576 : Checked 119576 :=
  ⟨3302575983273902278960306306084, by
    rw [powMod_eq 44 2 modulus (lower + 119576) (by decide +kernel)]
    decide +kernel, class_119576⟩

private theorem class_120282 : tree 9 12 120282 1422914039685305865763667334415 firstStep = true :=
  (tree_join
    (by decide +kernel)
    (tree_join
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))))
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel)))))

private theorem row_120282 : Checked 120282 :=
  ⟨1422914039685305865763667334415, by
    rw [powMod_eq 44 2 modulus (lower + 120282) (by decide +kernel)]
    decide +kernel, class_120282⟩

private theorem class_120548 : tree 9 12 120548 1176295410822044421085432645156 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
    (by decide +kernel))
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
    (by decide +kernel)))

private theorem row_120548 : Checked 120548 :=
  ⟨1176295410822044421085432645156, by
    rw [powMod_eq 44 2 modulus (lower + 120548) (by decide +kernel)]
    decide +kernel, class_120548⟩

private theorem class_120584 : tree 9 12 120584 787003225039230018575529054136 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))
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
    (by decide +kernel)))

private theorem row_120584 : Checked 120584 :=
  ⟨787003225039230018575529054136, by
    rw [powMod_eq 44 2 modulus (lower + 120584) (by decide +kernel)]
    decide +kernel, class_120584⟩

private theorem class_120678 : tree 9 12 120678 3244632847595121316490156056438 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (by decide +kernel))))))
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
    (by decide +kernel))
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
    (by decide +kernel))))))

private theorem row_120678 : Checked 120678 :=
  ⟨3244632847595121316490156056438, by
    rw [powMod_eq 44 2 modulus (lower + 120678) (by decide +kernel)]
    decide +kernel, class_120678⟩

private theorem class_121562 : tree 9 12 121562 3043637741906756055063905042047 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))
    (by decide +kernel)))

private theorem row_121562 : Checked 121562 :=
  ⟨3043637741906756055063905042047, by
    rw [powMod_eq 44 2 modulus (lower + 121562) (by decide +kernel)]
    decide +kernel, class_121562⟩

private theorem class_121580 : tree 9 12 121580 3431312134995801151219711589203 firstStep = true :=
  (tree_join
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
    (by decide +kernel))
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (by decide +kernel)
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))))))

private theorem row_121580 : Checked 121580 :=
  ⟨3431312134995801151219711589203, by
    rw [powMod_eq 44 2 modulus (lower + 121580) (by decide +kernel)]
    decide +kernel, class_121580⟩

private theorem class_121898 : tree 9 12 121898 3122774367797306493252093182341 firstStep = true :=
  (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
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
    (tree_join
    (by decide +kernel)
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (by decide +kernel))

private theorem row_121898 : Checked 121898 :=
  ⟨3122774367797306493252093182341, by
    rw [powMod_eq 44 2 modulus (lower + 121898) (by decide +kernel)]
    decide +kernel, class_121898⟩

private theorem class_122174 : tree 9 12 122174 278873040257033481601182296833 firstStep = true :=
  (tree_join
    (by decide +kernel)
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))))
    (by decide +kernel))
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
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
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)))
    (tree_join
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel))
    (by decide +kernel)))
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
    (by decide +kernel)))))

private theorem row_122174 : Checked 122174 :=
  ⟨278873040257033481601182296833, by
    rw [powMod_eq 44 2 modulus (lower + 122174) (by decide +kernel)]
    decide +kernel, class_122174⟩

private theorem class_122204 : tree 9 12 122204 1096510011422125703801986778566 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))))
    (tree_join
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
    (by decide +kernel)))
    (by decide +kernel))

private theorem row_122204 : Checked 122204 :=
  ⟨1096510011422125703801986778566, by
    rw [powMod_eq 44 2 modulus (lower + 122204) (by decide +kernel)]
    decide +kernel, class_122204⟩

private theorem class_122474 : tree 9 12 122474 1109439659239529293574462370595 firstStep = true :=
  (tree_join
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
    (by decide +kernel))))
    (by decide +kernel)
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
    (by decide +kernel)))))))

private theorem row_122474 : Checked 122474 :=
  ⟨1109439659239529293574462370595, by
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

theorem bounded : H1 := by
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

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H1.bounded
