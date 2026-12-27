import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Verify the bounded slice by lifting exponent residues through powers of three. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1 (digitTwo digitModPow)

private def classes : List ℕ := [
  123200, 123344, 123986, 124478, 124964, 125414, 125936, 126132, 126548, 126618, 126762,
  127032, 157466, 158336, 158492, 158924, 158946, 159140, 159162, 159164, 159410, 160712,
  160778, 161846, 162002, 162170, 162398, 163028, 163298, 163422, 163692, 163770, 163968,
  164040, 164168, 164288, 164810, 164826, 165302, 165426, 165498, 165642, 165914, 166376,
  196854, 196956, 197070, 197304, 197858, 197876, 198090, 198290, 198474, 198476, 198528,
  198530, 198674, 198776, 199014, 199016, 199032, 199160, 200396, 200906, 201212, 201368,
  201536, 202434, 202718, 202848, 203274, 203654, 203706, 203966, 204200, 204516, 204518,
  204792, 205494, 205512, 205658, 205764, 205766, 236268, 236756, 236924, 236970, 237240,
  237242, 237674, 237840, 238382, 238526, 238646, 238652, 238682, 239132, 239996, 240272,
  240302, 240428, 240572, 241298, 241800, 241944, 242084, 242214, 242576, 243062, 243288,
  243512, 244034]

private def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, e, acc =>
    if e = 0 then acc
    else powModAux ((b * b) % m) m k (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

private theorem powModAux_eq : ∀ (k b m e acc : ℕ), e < 2 ^ k →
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

private theorem powMod_eq (k b m e : ℕ) (he : e < 2 ^ k) :
    b ^ e % m = powModAux b m k e 1 % m := by
  rw [powModAux_eq k b m e 1 he, Nat.one_mul]

private def offset : ℕ := 1694577218886

private def modulus : ℕ := 22528399544939174411840147874772641

private theorem modulus_eq : (3 : ℕ) ^ 72 = modulus := by
  decide +kernel

private def step : ℕ := 6581345641837327665159723942894820

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => (x % 3 == 2) || hasTwo k (x / 3)

private def period (j : ℕ) : ℕ := 2 * 3 ^ j

private def advance (x s : ℕ) : ℕ := (x * s) % modulus

private def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, x, _ => hasTwo 46 (x / 2541865828329)
  | k + 1, j, r, x, s =>
    (x / 3 ^ j % 3 == 2) ||
      (tree k (j + 1) r x (s ^ 3 % modulus) &&
       tree k (j + 1) (r + period j) (advance x s) (s ^ 3 % modulus) &&
       tree k (j + 1) (r + period j + period j) (advance (advance x s) s) (s ^ 3 % modulus))

private theorem tree_prune (k j r x s : ℕ) (h : x / 3 ^ j % 3 = 2) :
    tree (k + 1) j r x s = true := by
  simp [tree, h]

private theorem tree_join (k j r x s : ℕ)
    (h0 : tree k (j + 1) r x (s ^ 3 % modulus) = true)
    (h1 : tree k (j + 1) (r + period j) (advance x s) (s ^ 3 % modulus) = true)
    (h2 : tree k (j + 1) (r + period j + period j) (advance (advance x s) s) (s ^ 3 % modulus) = true) :
    tree (k + 1) j r x s = true := by
  simp only [tree, h0, h1, h2, Bool.and_true, Bool.or_true]

private def initial (r : ℕ) : ℕ := powModAux 2 modulus 42 (offset + r) 1 % modulus

private def checked (r : ℕ) : Bool := tree 14 12 r (initial r) step

private theorem step_eq : 2 ^ 1062882 % modulus = step := by
  rw [powMod_eq 21 2 modulus 1062882 (by norm_num)]
  decide +kernel

private theorem hasTwo_sound (k x : ℕ) (h : hasTwo k x = true) :
    ∃ i < k, x / 3 ^ i % 3 = 2 := by
  induction k generalizing x with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    simp only [hasTwo, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih (x / 3) h
      refine ⟨i + 1, by omega, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]

private theorem period_succ (j : ℕ) : period (j + 1) = period j * 3 := by
  simp only [period, pow_succ, mul_assoc]

private theorem pow_period (j n : ℕ) :
    2 ^ n % 3 ^ (j + 1) = 2 ^ (n % period j) % 3 ^ (j + 1) := by
  obtain ⟨u, hu, _⟩ := OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1.four_pow_three_pow j
  have h1 : 2 ^ period j ≡ 1 [MOD 3 ^ (j + 1)] := by
    change 2 ^ (2 * 3 ^ j) % 3 ^ (j + 1) = 1 % 3 ^ (j + 1)
    rw [pow_mul, show (2 : ℕ)^2 = 4 by decide, hu, Nat.add_mul_mod_self_left]
  have hq : 2 ^ (period j * (n / period j)) ≡ 1 [MOD 3 ^ (j + 1)] := by
    rw [pow_mul]
    simpa only [one_pow] using h1.pow (n / period j)
  have hfull : 2 ^ n ≡ 2 ^ (n % period j) [MOD 3 ^ (j + 1)] := by
    conv_lhs => rw [← Nat.div_add_mod n (period j), pow_add]
    simpa only [one_mul] using hq.mul (Nat.ModEq.refl (2 ^ (n % period j)))
  exact hfull

private theorem tree_sound (k j r x s u : ℕ) (hj : j + k = 26)
    (hr : u % period j = r) (hx : x = 2 ^ (offset + r) % modulus)
    (hs : s = 2 ^ period j % modulus) (h : tree k j r x s = true)
    (hhi : u < 5083731656658) :
    2 ∈ Nat.digits 3 (2 ^ (offset + u)) := by
  induction k generalizing j r x s with
  | zero =>
    have hjl : j = 26 := by omega
    subst j
    have hn : u % period 26 = u := Nat.mod_eq_of_lt hhi
    have hrn : r = u := hr.symm.trans hn
    clear hr
    subst r
    change hasTwo 46 (x / 2541865828329) = true at h
    obtain ⟨i, hi, hd⟩ := hasTwo_sound 46 _ h
    apply digitTwo (i := 26 + i)
    rw [digitModPow (2 ^ (offset + u)) 72 (26 + i) (by omega), modulus_eq, ← hx,
      pow_add, ← Nat.div_div_eq_div_mul, show (3 : ℕ) ^ 26 = 2541865828329 by norm_num]
    exact hd
  | succ k ih =>
    simp only [tree, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · apply digitTwo (i := j)
      have hm : (offset + u) % period j = (offset + r) % period j := by
        rw [← hr]
        exact (Nat.ModEq.add_left offset (Nat.mod_modEq u (period j))).symm
      rw [digitModPow (2 ^ (offset + u)) (j + 1) j (by omega), pow_period j (offset + u), hm,
        ← pow_period j (offset + r),
        ← digitModPow (2 ^ (offset + r)) (j + 1) j (by omega),
        digitModPow (2 ^ (offset + r)) 72 j (by omega), modulus_eq, ← hx]
      exact h
    · let t := u % period (j + 1) / period j
      have hpos : 0 < period j := by unfold period; positivity
      have ht : t < 3 := by
        change u % period (j + 1) / period j < 3
        apply (Nat.div_lt_iff_lt_mul hpos).2
        simpa only [period_succ, mul_comm (period j)] using
          (Nat.mod_lt u (show 0 < period (j + 1) by unfold period; positivity))
      have hm : u % period (j + 1) % period j = r := by
        rwa [Nat.mod_mod_of_dvd _ ⟨3, period_succ j⟩]
      have hr' : u % period (j + 1) = r + t * period j := by
        have hd := Nat.mod_add_div (u % period (j + 1)) (period j)
        rw [hm, mul_comm (period j)] at hd
        exact hd.symm
      have step_sound (e y : ℕ) (hy : y = 2 ^ (offset + e) % modulus) :
          advance y s = 2 ^ (offset + (e + period j)) % modulus := by
        rw [advance, hy, hs, ← add_assoc, pow_add 2 (offset + e) (period j)]
        exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have hs' : s ^ 3 % modulus = 2 ^ period (j + 1) % modulus := by
        rw [period_succ, pow_mul, hs]
        exact (Nat.mod_modEq _ _).pow 3
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨h0, h1⟩, h2⟩
      clear_value t
      have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hcases with htc | htc | htc
      · rw [htc, zero_mul, add_zero] at hr'
        exact ih (j + 1) _ _ _ (by omega) hr' hx hs' h0
      · rw [htc, one_mul] at hr'
        exact ih (j + 1) _ _ _ (by omega) hr' (step_sound r x hx) hs' h1
      · rw [htc, two_mul, ← add_assoc] at hr'
        exact ih (j + 1) _ _ _ (by omega) hr'
          (step_sound _ _ (step_sound r x hx)) hs' h2

set_option maxHeartbeats 3000000 in
private theorem cert0 : checked 204200 = true := by
  unfold checked
  have seed : initial 204200 = 17515014435106634960150226051175753 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert1 : checked 204516 = true := by
  unfold checked
  have seed : initial 204516 = 279542573833045770889341571551979 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert2 : checked 204518 = true := by
  unfold checked
  have seed : initial 204518 = 1118170295332183083557366286207916 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert3 : checked 204792 = true := by
  unfold checked
  have seed : initial 204792 = 19765532576632380825927913114369492 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert4 : checked 205494 = true := by
  unfold checked
  have seed : initial 205494 = 392608231862147189028036925286248 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert5 : checked 205512 = true := by
  unfold checked
  have seed : initial 205512 = 10163211988564007279916250276771624 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert6 : checked 205658 = true := by
  unfold checked
  have seed : initial 205658 = 11282950022648303033757884299865089 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert7 : checked 205764 = true := by
  unfold checked
  have seed : initial 205764 = 9929933121245162758085622250108378 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert8 : checked 205766 = true := by
  unfold checked
  have seed : initial 205766 = 17191332940041476620502341125660871 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert9 : checked 236268 = true := by
  unfold checked
  have seed : initial 236268 = 11559513345108989655032189826876379 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert10 : checked 236756 = true := by
  unfold checked
  have seed : initial 236756 = 3475210832674837396545942340898089 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert11 : checked 236924 = true := by
  unfold checked
  have seed : initial 236924 = 11152407988521234283086582495062647 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert12 : checked 236970 = true := by
  unfold checked
  have seed : initial 236970 = 5868239192840417322988211964231718 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert13 : checked 237240 = true := by
  unfold checked
  have seed : initial 237240 = 4202847182735101964931572746460359 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert14 : checked 237242 = true := by
  unfold checked
  have seed : initial 237242 = 16811388730940407859726290985841436 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert15 : checked 237674 = true := by
  unfold checked
  have seed : initial 237674 = 18458309260623485650259895551401117 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert16 : checked 237840 = true := by
  unfold checked
  have seed : initial 237840 = 12397762920086077251805592357496169 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert17 : checked 238382 = true := by
  unfold checked
  have seed : initial 238382 = 21787729278147743011958118800854075 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert18 : checked 238526 = true := by
  unfold checked
  have seed : initial 238526 = 16982731425587309441626767027420217 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert19 : checked 238646 = true := by
  unfold checked
  have seed : initial 238646 = 11030786506674569440544506377020428 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert20 : checked 238652 = true := by
  unfold checked
  have seed : initial 238652 = 7589950534058037427803824011355521 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert21 : checked 238682 = true := by
  unfold checked
  have seed : initial 238682 = 11661080312822591053796856186982918 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert22 : checked 239132 = true := by
  unfold checked
  have seed : initial 239132 = 9611945471942534504109876799579078 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert23 : checked 239996 = true := by
  unfold checked
  have seed : initial 239996 = 19195858115513724423843964107989086 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert24 : checked 240272 = true := by
  unfold checked
  have seed : initial 240272 = 15256767129299321978674204458190663 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert25 : checked 240302 = true := by
  unfold checked
  have seed : initial 240302 = 4396702268487782501155253886491452 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert26 : checked 240428 = true := by
  unfold checked
  have seed : initial 240428 = 11323831002498394278295365660026263 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert27 : checked 240572 = true := by
  unfold checked
  have seed : initial 240572 = 16201505245778760294317513545621609 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert28 : checked 241298 = true := by
  unfold checked
  have seed : initial 241298 = 3998595573460324206467959329937453 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert29 : checked 241800 = true := by
  unfold checked
  have seed : initial 241800 = 8759373949774327141660005210881404 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert30 : checked 241944 = true := by
  unfold checked
  have seed : initial 241944 = 14158533599467420024145791031294665 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert31 : checked 242084 = true := by
  unfold checked
  have seed : initial 242084 = 9990889185027154372423040240835241 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert32 : checked 242214 = true := by
  unfold checked
  have seed : initial 242214 = 4585165989324752176185735344709739 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert33 : checked 242576 = true := by
  unfold checked
  have seed : initial 242576 = 19559458930190156121976088954527543 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert34 : checked 243062 = true := by
  unfold checked
  have seed : initial 243062 = 1619773785853477311367378996550167 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert35 : checked 243288 = true := by
  unfold checked
  have seed : initial 243288 = 16587666208890565201553542767041014 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert36 : checked 243512 = true := by
  unfold checked
  have seed : initial 243512 = 4872235795271924511957163267681975 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cert37 : checked 244034 = true := by
  unfold checked
  have seed : initial 244034 = 16717107862971543209690753236732036 := by decide +kernel
  rw [seed]
  iterate 10
    all_goals first
      | apply tree_prune
        rfl
      | apply tree_join
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
private theorem checked_all (r : ℕ) (hr : r ∈ classes)
    (hpart : 204200 ≤ r) : checked r = true := by
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [h]; exact cert0
  · rw [h]; exact cert1
  · rw [h]; exact cert2
  · rw [h]; exact cert3
  · rw [h]; exact cert4
  · rw [h]; exact cert5
  · rw [h]; exact cert6
  · rw [h]; exact cert7
  · rw [h]; exact cert8
  · rw [h]; exact cert9
  · rw [h]; exact cert10
  · rw [h]; exact cert11
  · rw [h]; exact cert12
  · rw [h]; exact cert13
  · rw [h]; exact cert14
  · rw [h]; exact cert15
  · rw [h]; exact cert16
  · rw [h]; exact cert17
  · rw [h]; exact cert18
  · rw [h]; exact cert19
  · rw [h]; exact cert20
  · rw [h]; exact cert21
  · rw [h]; exact cert22
  · rw [h]; exact cert23
  · rw [h]; exact cert24
  · rw [h]; exact cert25
  · rw [h]; exact cert26
  · rw [h]; exact cert27
  · rw [h]; exact cert28
  · rw [h]; exact cert29
  · rw [h]; exact cert30
  · rw [h]; exact cert31
  · rw [h]; exact cert32
  · rw [h]; exact cert33
  · rw [h]; exact cert34
  · rw [h]; exact cert35
  · rw [h]; exact cert36
  · rw [h]; exact cert37

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro n hlo hhi hc hpart
  let u := n - offset
  let r := u % 1062882
  have he : offset + u = n := by dsimp [u, offset]; omega
  have hu : u < 5083731656658 := by dsimp [u, offset]; omega
  have hrn : r = n % 1062882 := by dsimp [r, u, offset]; omega
  have hr : offset + r < 2 ^ 42 := by
    have hb : r < 1062882 := Nat.mod_lt u (by decide)
    norm_num [offset]
    omega
  have hx : initial r = 2 ^ (offset + r) % modulus :=
    (powMod_eq 42 2 modulus (offset + r) hr).symm
  have hp : period 12 = 1062882 := by decide
  have hs : step = 2 ^ period 12 % modulus := by rw [hp]; exact step_eq.symm
  have hmod : u % period 12 = r := by rw [hp]
  have hcheck := checked_all r (hrn ▸ hc) (hrn ▸ hpart)
  have hd := tree_sound 14 12 r (initial r) step u (by decide) hmod hx hs hcheck hu
  rwa [he] at hd
