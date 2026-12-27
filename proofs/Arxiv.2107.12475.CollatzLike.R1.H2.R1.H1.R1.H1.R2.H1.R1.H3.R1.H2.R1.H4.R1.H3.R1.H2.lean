import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy for the period tree and soundness proof.
-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/b77b2c2dfe15c1698a590fefc585bd21bdbbda01/proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3.R1.H2.R1.H4.R1.H1.lean

/-!
For 83954923415 < n ≤ 104875629821, check the 112 residue classes modulo 2 * 3^12.
Use 83954923416 as origin, a multiple of that modulus. The largest offset,
20920706405, is below 2 * 3^21. After nine lifts each surviving class has
at most one exponent in range. A single kernel check per starting class
verifies the entire tree and the low 64 digits at its surviving leaves.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1 (H2)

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

private def lower : ℕ := 83954923416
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

private theorem row_2 : Checked 2 :=
  ⟨2357881541062829312430228173347, by
    rw [powMod_eq 37 2 modulus (lower + 2) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_8 : Checked 8 :=
  ⟨3256014355443039155247092255125, by
    rw [powMod_eq 37 2 modulus (lower + 8) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_186 : Checked 186 :=
  ⟨3029720434844085419345307258238, by
    rw [powMod_eq 37 2 modulus (lower + 186) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_332 : Checked 332 :=
  ⟨3213266327424186218000835170908, by
    rw [powMod_eq 37 2 modulus (lower + 332) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_992 : Checked 992 :=
  ⟨3027916390942167772547594494282, by
    rw [powMod_eq 37 2 modulus (lower + 992) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_1260 : Checked 1260 :=
  ⟨309605658929859673659185869546, by
    rw [powMod_eq 37 2 modulus (lower + 1260) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_1644 : Checked 1644 :=
  ⟨2531197122993929054590233491890, by
    rw [powMod_eq 37 2 modulus (lower + 1644) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_1878 : Checked 1878 :=
  ⟨3200694577787986723032139694197, by
    rw [powMod_eq 37 2 modulus (lower + 1878) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_2454 : Checked 2454 :=
  ⟨3111404540760882669173817970405, by
    rw [powMod_eq 37 2 modulus (lower + 2454) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_2456 : Checked 2456 :=
  ⟨2144566702165993222721724613777, by
    rw [powMod_eq 37 2 modulus (lower + 2456) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_3336 : Checked 3336 :=
  ⟨1915114320220975207869185199271, by
    rw [powMod_eq 37 2 modulus (lower + 3336) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_3464 : Checked 3464 :=
  ⟨51585678598407926054014950610, by
    rw [powMod_eq 37 2 modulus (lower + 3464) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_3482 : Checked 3482 :=
  ⟨1029246189133202921085499119262, by
    rw [powMod_eq 37 2 modulus (lower + 3482) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_5246 : Checked 5246 :=
  ⟨2144754204135378119577171018427, by
    rw [powMod_eq 37 2 modulus (lower + 5246) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_6560 : Checked 6560 :=
  ⟨100645629280748086415163480004, by
    rw [powMod_eq 37 2 modulus (lower + 6560) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_6830 : Checked 6830 :=
  ⟨158889334352942957018171791720, by
    rw [powMod_eq 37 2 modulus (lower + 6830) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_6876 : Checked 6876 :=
  ⟨476951558473527675063080854933, by
    rw [powMod_eq 37 2 modulus (lower + 6876) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_7362 : Checked 7362 :=
  ⟨2901907599747260339115851168350, by
    rw [powMod_eq 37 2 modulus (lower + 7362) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_7686 : Checked 7686 :=
  ⟨1508752670789089203272053483960, by
    rw [powMod_eq 37 2 modulus (lower + 7686) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_8034 : Checked 8034 :=
  ⟨1013315402845447793420897463139, by
    rw [powMod_eq 37 2 modulus (lower + 8034) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_8120 : Checked 8120 :=
  ⟨1140985031370516780458425913920, by
    rw [powMod_eq 37 2 modulus (lower + 8120) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_8664 : Checked 8664 :=
  ⟨2513748234508417591301802105892, by
    rw [powMod_eq 37 2 modulus (lower + 8664) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_8682 : Checked 8682 :=
  ⟨2321550818257611047134673946457, by
    rw [powMod_eq 37 2 modulus (lower + 8682) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_8966 : Checked 8966 :=
  ⟨613137843177271517207625347668, by
    rw [powMod_eq 37 2 modulus (lower + 8966) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_39368 : Checked 39368 :=
  ⟨1154369428911926672153989969048, by
    rw [powMod_eq 37 2 modulus (lower + 39368) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_39390 : Checked 39390 :=
  ⟨564477303099330859583626371550, by
    rw [powMod_eq 37 2 modulus (lower + 39390) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_39492 : Checked 39492 :=
  ⟨1303227009981211804845471780472, by
    rw [powMod_eq 37 2 modulus (lower + 39492) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_39606 : Checked 39606 :=
  ⟨2476088983366873663695927946768, by
    rw [powMod_eq 37 2 modulus (lower + 39606) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_40826 : Checked 40826 :=
  ⟨227325011407829768702344981000, by
    rw [powMod_eq 37 2 modulus (lower + 40826) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_41042 : Checked 41042 :=
  ⟨2223845745411531279720913836763, by
    rw [powMod_eq 37 2 modulus (lower + 41042) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_41064 : Checked 41064 :=
  ⟨3186471667366022463762876686287, by
    rw [powMod_eq 37 2 modulus (lower + 41064) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_41066 : Checked 41066 :=
  ⟨2444835208586552401077959477305, by
    rw [powMod_eq 37 2 modulus (lower + 41066) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_41298 : Checked 41298 :=
  ⟨3093530498690254853005267023655, by
    rw [powMod_eq 37 2 modulus (lower + 41298) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_41372 : Checked 41372 :=
  ⟨1735988693291972947158330142183, by
    rw [powMod_eq 37 2 modulus (lower + 41372) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_41568 : Checked 41568 :=
  ⟨2884200028371486693525568247461, by
    rw [powMod_eq 37 2 modulus (lower + 41568) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_42270 : Checked 42270 :=
  ⟨1590472540807611035084581338838, by
    rw [powMod_eq 37 2 modulus (lower + 42270) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_42302 : Checked 42302 :=
  ⟨1351263294694077446202639338101, by
    rw [powMod_eq 37 2 modulus (lower + 42302) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_42614 : Checked 42614 :=
  ⟨1411543550189635896204459451372, by
    rw [powMod_eq 37 2 modulus (lower + 42614) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_43112 : Checked 43112 :=
  ⟨872446126012661202025446199201, by
    rw [powMod_eq 37 2 modulus (lower + 43112) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_43404 : Checked 43404 :=
  ⟨1160772239125269046606533843034, by
    rw [powMod_eq 37 2 modulus (lower + 43404) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_43904 : Checked 43904 :=
  ⟨625353867098495579689775197051, by
    rw [powMod_eq 37 2 modulus (lower + 43904) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_44732 : Checked 44732 :=
  ⟨1245627223662421580766397493179, by
    rw [powMod_eq 37 2 modulus (lower + 44732) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_44930 : Checked 44930 :=
  ⟨120329639233914609854276294947, by
    rw [powMod_eq 37 2 modulus (lower + 44930) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_45810 : Checked 45810 :=
  ⟨1210022719661694959847923416732, by
    rw [powMod_eq 37 2 modulus (lower + 45810) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_45926 : Checked 45926 :=
  ⟨2175958324147457938690800065047, by
    rw [powMod_eq 37 2 modulus (lower + 45926) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_46070 : Checked 46070 :=
  ⟨3056601195755925219844744506673, by
    rw [powMod_eq 37 2 modulus (lower + 46070) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_46086 : Checked 46086 :=
  ⟨3169256835721877775575818846750, by
    rw [powMod_eq 37 2 modulus (lower + 46086) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_46190 : Checked 46190 :=
  ⟨2704762422273089320660506450244, by
    rw [powMod_eq 37 2 modulus (lower + 46190) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_46196 : Checked 46196 :=
  ⟨1420604010852092289379958351566, by
    rw [powMod_eq 37 2 modulus (lower + 46196) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_46712 : Checked 46712 :=
  ⟨2963932224794617984831486050547, by
    rw [powMod_eq 37 2 modulus (lower + 46712) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_47430 : Checked 47430 :=
  ⟨1259063282328077465623166728276, by
    rw [powMod_eq 37 2 modulus (lower + 47430) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_47886 : Checked 47886 :=
  ⟨15317221845941117684002824742, by
    rw [powMod_eq 37 2 modulus (lower + 47886) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_78756 : Checked 78756 :=
  ⟨2283171302336927382807106106179, by
    rw [powMod_eq 37 2 modulus (lower + 78756) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_78758 : Checked 78758 :=
  ⟨2265317568762684561912726246154, by
    rw [powMod_eq 37 2 modulus (lower + 78758) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_78804 : Checked 78804 :=
  ⟨2866791960294155883240742918630, by
    rw [powMod_eq 37 2 modulus (lower + 78804) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_78972 : Checked 78972 :=
  ⟨84699732518814452920702031431, by
    rw [powMod_eq 37 2 modulus (lower + 78972) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_78974 : Checked 78974 :=
  ⟨338798930075257811682808125724, by
    rw [powMod_eq 37 2 modulus (lower + 78974) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_79506 : Checked 79506 :=
  ⟨517711531405090279262369764744, by
    rw [powMod_eq 37 2 modulus (lower + 79506) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_79724 : Checked 79724 :=
  ⟨487863967632529530091394681311, by
    rw [powMod_eq 37 2 modulus (lower + 79724) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_79776 : Checked 79776 :=
  ⟨2309639221575949562322111244819, by
    rw [powMod_eq 37 2 modulus (lower + 79776) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_79778 : Checked 79778 :=
  ⟨2371189245718773279972746800714, by
    rw [powMod_eq 37 2 modulus (lower + 79778) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_79922 : Checked 79922 :=
  ⟨322214152346331892466090737990, by
    rw [powMod_eq 37 2 modulus (lower + 79922) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80192 : Checked 80192 :=
  ⟨1589018261292440485035471962581, by
    rw [powMod_eq 37 2 modulus (lower + 80192) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80214 : Checked 80214 :=
  ⟨716334497760763034560208756971, by
    rw [powMod_eq 37 2 modulus (lower + 80214) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80376 : Checked 80376 :=
  ⟨2329716101376768542379642209401, by
    rw [powMod_eq 37 2 modulus (lower + 80376) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80378 : Checked 80378 :=
  ⟨2451496764922049200202870659042, by
    rw [powMod_eq 37 2 modulus (lower + 80378) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80432 : Checked 80432 :=
  ⟨1574381003448936925186317359311, by
    rw [powMod_eq 37 2 modulus (lower + 80432) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80576 : Checked 80576 :=
  ⟨3379885078927211849998554927115, by
    rw [powMod_eq 37 2 modulus (lower + 80576) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80664 : Checked 80664 :=
  ⟨3236146853659017730930791755722, by
    rw [powMod_eq 37 2 modulus (lower + 80664) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_80934 : Checked 80934 :=
  ⟨435276400476060683633896494382, by
    rw [powMod_eq 37 2 modulus (lower + 80934) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_81312 : Checked 81312 :=
  ⟨2717490668992003332614411565751, by
    rw [powMod_eq 37 2 modulus (lower + 81312) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_81636 : Checked 81636 :=
  ⟨2713754700633862051078452096502, by
    rw [powMod_eq 37 2 modulus (lower + 81636) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_82298 : Checked 82298 :=
  ⟨3033723838069694186888943339823, by
    rw [powMod_eq 37 2 modulus (lower + 82298) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_82478 : Checked 82478 :=
  ⟨821587569291050678200109798059, by
    rw [powMod_eq 37 2 modulus (lower + 82478) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_82808 : Checked 82808 :=
  ⟨289453787201023489764570794422, by
    rw [powMod_eq 37 2 modulus (lower + 82808) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_83270 : Checked 83270 :=
  ⟨2677873085262979674752507168263, by
    rw [powMod_eq 37 2 modulus (lower + 83270) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_83978 : Checked 83978 :=
  ⟨975492579159301533746789511949, by
    rw [powMod_eq 37 2 modulus (lower + 83978) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_83988 : Checked 83988 :=
  ⟨3136093174296150005936224344286, by
    rw [powMod_eq 37 2 modulus (lower + 83988) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_84620 : Checked 84620 :=
  ⟨2141419034281738700789547066391, by
    rw [powMod_eq 37 2 modulus (lower + 84620) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85038 : Checked 85038 :=
  ⟨2899152521260466542735403982421, by
    rw [powMod_eq 37 2 modulus (lower + 85038) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85058 : Checked 85058 :=
  ⟨686991621669835854195717952675, by
    rw [powMod_eq 37 2 modulus (lower + 85058) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85236 : Checked 85236 :=
  ⟨3108727410653627101708229319418, by
    rw [powMod_eq 37 2 modulus (lower + 85236) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85308 : Checked 85308 :=
  ⟨2118528671783586789395465225902, by
    rw [powMod_eq 37 2 modulus (lower + 85308) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85556 : Checked 85556 :=
  ⟨3273756375639752749788938856004, by
    rw [powMod_eq 37 2 modulus (lower + 85556) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85608 : Checked 85608 :=
  ⟨1584944911691808584048691041314, by
    rw [powMod_eq 37 2 modulus (lower + 85608) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85824 : Checked 85824 :=
  ⟨2360435228233203981305981694277, by
    rw [powMod_eq 37 2 modulus (lower + 85824) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_85868 : Checked 85868 :=
  ⟨2247760466755463499860454995668, by
    rw [powMod_eq 37 2 modulus (lower + 85868) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_86102 : Checked 86102 :=
  ⟨3109837355870407772924858115433, by
    rw [powMod_eq 37 2 modulus (lower + 86102) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_86418 : Checked 86418 :=
  ⟨3328229713322491441662588573808, by
    rw [powMod_eq 37 2 modulus (lower + 86418) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_86420 : Checked 86420 :=
  ⟨3011867392412428312676807027389, by
    rw [powMod_eq 37 2 modulus (lower + 86420) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_86910 : Checked 86910 :=
  ⟨2957610907929253232772021615814, by
    rw [powMod_eq 37 2 modulus (lower + 86910) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_87414 : Checked 87414 :=
  ⟨1286547410967654357356054029318, by
    rw [powMod_eq 37 2 modulus (lower + 87414) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_87866 : Checked 87866 :=
  ⟨402670057642647093513467395015, by
    rw [powMod_eq 37 2 modulus (lower + 87866) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_118100 : Checked 118100 :=
  ⟨847468590459323217899291642020, by
    rw [powMod_eq 37 2 modulus (lower + 118100) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_118106 : Checked 118106 :=
  ⟨2732732485008998675686928750065, by
    rw [powMod_eq 37 2 modulus (lower + 118106) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_118430 : Checked 118430 :=
  ⟨172112664821415088489304051974, by
    rw [powMod_eq 37 2 modulus (lower + 118430) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_118572 : Checked 118572 :=
  ⟨2554448777854925961141587915704, by
    rw [powMod_eq 37 2 modulus (lower + 118572) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_118826 : Checked 118826 :=
  ⟨1020959896802171138423924192428, by
    rw [powMod_eq 37 2 modulus (lower + 118826) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_119090 : Checked 119090 :=
  ⟨1284689486759413441608732018865, by
    rw [powMod_eq 37 2 modulus (lower + 119090) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_119144 : Checked 119144 :=
  ⟨2712962388297430116864605029999, by
    rw [powMod_eq 37 2 modulus (lower + 119144) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_119358 : Checked 119358 :=
  ⟨942583425374372527946407967830, by
    rw [powMod_eq 37 2 modulus (lower + 119358) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_119576 : Checked 119576 :=
  ⟨3379966866126190682004773843302, by
    rw [powMod_eq 37 2 modulus (lower + 119576) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_120282 : Checked 120282 :=
  ⟨3035389155820552507970352867247, by
    rw [powMod_eq 37 2 modulus (lower + 120282) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_120548 : Checked 120548 :=
  ⟨2763208523300536576250878583299, by
    rw [powMod_eq 37 2 modulus (lower + 120548) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_120584 : Checked 120584 :=
  ⟨1253214310635627383245954440910, by
    rw [powMod_eq 37 2 modulus (lower + 120584) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_120678 : Checked 120678 :=
  ⟨1608586721724010480205835871909, by
    rw [powMod_eq 37 2 modulus (lower + 120678) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_121562 : Checked 121562 :=
  ⟨2349145794557258154437395798606, by
    rw [powMod_eq 37 2 modulus (lower + 121562) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_121580 : Checked 121580 :=
  ⟨450418057230075874739312670319, by
    rw [powMod_eq 37 2 modulus (lower + 121580) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_121898 : Checked 121898 :=
  ⟨1187237085692254208395405973914, by
    rw [powMod_eq 37 2 modulus (lower + 121898) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_122174 : Checked 122174 :=
  ⟨272674709646129178288830405661, by
    rw [powMod_eq 37 2 modulus (lower + 122174) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_122204 : Checked 122204 :=
  ⟨618960958667709511599394684708, by
    rw [powMod_eq 37 2 modulus (lower + 122204) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

private theorem row_122474 : Checked 122474 :=
  ⟨1871686621199181874497608785378, by
    rw [powMod_eq 37 2 modulus (lower + 122474) (by decide +kernel)]
    decide +kernel, by decide +kernel⟩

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

theorem bounded : ∀ n : ℕ, 83954923415 < n → n ≤ 104875629821 →
    n % 1062882 ∈ classes → ∃ i < 64, 2 ^ n / 3 ^ i % 3 = 2 := by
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

theorem half2 : H2 := by
  intro n hlo hhi hc
  exact bounded n (by omega) hhi hc

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2.half2
