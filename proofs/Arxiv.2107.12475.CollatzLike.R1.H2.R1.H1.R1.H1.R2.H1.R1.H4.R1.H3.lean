import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1
import Mathlib

/-! Verify the bounded range by lifting ternary residue classes. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H3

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
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1 (digitTwo digitModPow)

private def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, e, acc =>
    if e = 0 then acc
    else powModAux ((b * b) % m) m k (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

lemma powModAux_eq : ∀ (k b m e acc : ℕ), e < 2 ^ k →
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

lemma powMod_eq (k b m e : ℕ) (he : e < 2 ^ k) :
    b ^ e % m = powModAux b m k e 1 % m := by
  rw [powModAux_eq k b m e 1 he, Nat.one_mul]

private def offset : ℕ := 125524238436

private def modulus : ℕ := 523347633027360537213511521

private theorem modulus_eq : (3 : ℕ) ^ 56 = modulus := by
  decide +kernel

private def step : ℕ := 43044947886084102934835824

private theorem step_eq : 2 ^ 1062882 % modulus = step := by
  rw [powMod_eq 36 2 modulus 1062882 (by norm_num)]
  decide +kernel

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => (x % 3 == 2) || hasTwo k (x / 3)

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

private def period (j : ℕ) : ℕ := 2 * 3 ^ j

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

private def advance (x s t : ℕ) : ℕ := (x * s ^ t) % modulus

private def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, x, _ => hasTwo 34 (x / 31381059609)
  | k + 1, j, r, x, s =>
    (x / 3 ^ j % 3 == 2) ||
      ([0, 1, 2] : List ℕ).all (fun t =>
        tree k (j + 1) (r + t * period j) (advance x s t) (s ^ 3 % modulus))

private theorem tree_prune (k j r x s : ℕ) (h : x / 3 ^ j % 3 = 2) :
    tree (k + 1) j r x s = true := by
  simp [tree, h]

private theorem tree_join (k j r x s : ℕ)
    (h0 : tree k (j + 1) (r + 0 * period j) (advance x s 0) (s ^ 3 % modulus) = true)
    (h1 : tree k (j + 1) (r + 1 * period j) (advance x s 1) (s ^ 3 % modulus) = true)
    (h2 : tree k (j + 1) (r + 2 * period j) (advance x s 2) (s ^ 3 % modulus) = true) :
    tree (k + 1) j r x s = true := by
  simp only [tree, List.all_cons, List.all_nil, h0, h1, h2, Bool.and_true, Bool.or_true]

private theorem tree_sound (k j r x s n : ℕ) (hj : j + k = 22)
    (hr : n % period j = r) (hx : x = 2 ^ (r + offset) % modulus)
    (hs : s = 2 ^ period j % modulus) (h : tree k j r x s = true)
    (hhi : n < 62762119218) :
    2 ∈ Nat.digits 3 (2 ^ (n + offset)) := by
  induction k generalizing j r x s with
  | zero =>
    have h22 : j = 22 := by omega
    subst j
    have hn : n % period 22 = n := Nat.mod_eq_of_lt hhi
    have hrn : r = n := hr.symm.trans hn
    rw [hrn] at hx
    subst r
    change hasTwo 34 (x / 31381059609) = true at h
    obtain ⟨i, hi, hd⟩ := hasTwo_sound 34 _ h
    apply digitTwo (i := 22 + i)
    rw [digitModPow (2 ^ (n + offset)) 56 (22 + i) (by omega), modulus_eq, ← hx,
      pow_add, ← Nat.div_div_eq_div_mul, show (3 : ℕ) ^ 22 = 31381059609 by norm_num]
    exact hd
  | succ k ih =>
    simp only [tree, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have hrlt : r < period j := hr ▸ Nat.mod_lt n (by unfold period; positivity)
      have hm : (n + offset) % period j = (r + offset) % period j := by
        rw [Nat.add_mod n, Nat.add_mod r, hr, Nat.mod_eq_of_lt hrlt]
      apply digitTwo (i := j)
      rw [digitModPow (2 ^ (n + offset)) (j + 1) j (by omega), pow_period j (n + offset), hm,
        ← pow_period j (r + offset), ← digitModPow (2 ^ (r + offset)) (j + 1) j (by omega),
        digitModPow (2 ^ (r + offset)) 56 j (by omega), modulus_eq, ← hx]
      exact h
    · let t := n % period (j + 1) / period j
      have hpos : 0 < period j := by unfold period; positivity
      have ht : t < 3 := by
        change n % period (j + 1) / period j < 3
        apply (Nat.div_lt_iff_lt_mul hpos).2
        simpa only [period_succ, mul_comm (period j)] using
          (Nat.mod_lt n (show 0 < period (j + 1) by unfold period; positivity))
      have hm : n % period (j + 1) % period j = r := by
        rwa [Nat.mod_mod_of_dvd _ ⟨3, period_succ j⟩]
      have hr' : n % period (j + 1) = r + t * period j := by
        have hd := Nat.mod_add_div (n % period (j + 1)) (period j)
        rw [hm, mul_comm (period j)] at hd
        exact hd.symm
      have hx' : advance x s t = 2 ^ (r + t * period j + offset) % modulus := by
        rw [advance, hx, hs, show r + t * period j + offset =
          (r + offset) + period j * t by ring, pow_add 2 (r + offset) (period j * t),
          pow_mul 2 (period j) t]
        exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow t)
      have hs' : s ^ 3 % modulus = 2 ^ period (j + 1) % modulus := by
        rw [period_succ, pow_mul, hs]
        exact (Nat.mod_modEq _ _).pow 3
      have htmem : t ∈ ([0, 1, 2] : List ℕ) := by
        clear_value t
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact ih (j + 1) _ _ _ (by omega) hr' hx' hs' (List.all_eq_true.mp h t htmem)

private def initial (r : ℕ) : ℕ := powModAux 2 modulus 38 (r + offset) 1 % modulus

private def checked (r : ℕ) : Bool := tree 10 12 r (initial r) step

private theorem seed0 : initial 123200 = 143990701722718903025031343 := by decide +kernel

private theorem cert0 : checked 123200 = true := by
  unfold checked
  rw [seed0]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed1 : initial 123344 = 265668840733282200025037446 := by decide +kernel

private theorem cert1 : checked 123344 = true := by
  unfold checked
  rw [seed1]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed2 : initial 123986 = 444566061333024671462425798 := by decide +kernel

private theorem cert2 : checked 123986 = true := by
  unfold checked
  rw [seed2]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed3 : initial 124478 = 419454438317208264947204434 := by decide +kernel

private theorem cert3 : checked 124478 = true := by
  unfold checked
  rw [seed3]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed4 : initial 124964 = 192432363561358117308865543 := by decide +kernel

private theorem cert4 : checked 124964 = true := by
  unfold checked
  rw [seed4]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed5 : initial 125414 = 282780975106994399007576889 := by decide +kernel

private theorem cert5 : checked 125414 = true := by
  unfold checked
  rw [seed5]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed6 : initial 125936 = 44143075493157251358856552 := by decide +kernel

private theorem cert6 : checked 125936 = true := by
  unfold checked
  rw [seed6]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed7 : initial 126132 = 444597512395249838390057497 := by decide +kernel

private theorem cert7 : checked 126132 = true := by
  unfold checked
  rw [seed7]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed8 : initial 126548 = 143421739661438589880563817 := by decide +kernel

private theorem cert8 : checked 126548 = true := by
  unfold checked
  rw [seed8]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed9 : initial 126618 = 53984715685942073044939273 := by decide +kernel

private theorem cert9 : checked 126618 = true := by
  unfold checked
  rw [seed9]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed10 : initial 126762 = 12125989923055598798835400 := by decide +kernel

private theorem cert10 : checked 126762 = true := by
  unfold checked
  rw [seed10]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed11 : initial 127032 = 510894338799582352236582820 := by decide +kernel

private theorem cert11 : checked 127032 = true := by
  unfold checked
  rw [seed11]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed12 : initial 157466 = 275763189904005586197622216 := by decide +kernel

private theorem cert12 : checked 157466 = true := by
  unfold checked
  rw [seed12]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed13 : initial 158336 = 410515291860441240698554837 := by decide +kernel

private theorem cert13 : checked 158336 = true := by
  unfold checked
  rw [seed13]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed14 : initial 158492 = 520493072602949045452062238 := by decide +kernel

private theorem cert14 : checked 158492 = true := by
  unfold checked
  rw [seed14]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed15 : initial 158924 = 158999854332758716628334220 := by decide +kernel

private theorem cert15 : checked 158924 = true := by
  unfold checked
  rw [seed15]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed16 : initial 158946 = 209822670121386506417256916 := by decide +kernel

private theorem cert16 : checked 158946 = true := by
  unfold checked
  rw [seed16]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed17 : initial 159140 = 402369549890955875607309448 := by decide +kernel

private theorem cert17 : checked 159140 = true := by
  unfold checked
  rw [seed17]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed18 : initial 159162 = 166457185174109341304754652 := by decide +kernel

private theorem cert18 : checked 159162 = true := by
  unfold checked
  rw [seed18]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed19 : initial 159164 = 142481107669076828005507087 := by decide +kernel

private theorem cert19 : checked 159164 = true := by
  unfold checked
  rw [seed19]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed20 : initial 159410 = 54981044266744344011686249 := by decide +kernel

private theorem cert20 : checked 159410 = true := by
  unfold checked
  rw [seed20]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed21 : initial 160712 = 395905194486193512316667206 := by decide +kernel

private theorem cert21 : checked 160712 = true := by
  unfold checked
  rw [seed21]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed22 : initial 160778 = 239489360540219301292088716 := by decide +kernel

private theorem cert22 : checked 160778 = true := by
  unfold checked
  rw [seed22]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed23 : initial 161846 = 44527697016585278919730942 := by decide +kernel

private theorem cert23 : checked 161846 = true := by
  unfold checked
  rw [seed23]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed24 : initial 162002 = 455166078162877331469157873 := by decide +kernel

private theorem cert24 : checked 162002 = true := by
  unfold checked
  rw [seed24]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed25 : initial 162170 = 466957279382493801531877492 := by decide +kernel

private theorem cert25 : checked 162170 = true := by
  unfold checked
  rw [seed25]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed26 : initial 162398 = 117244731257413392023808772 := by decide +kernel

private theorem cert26 : checked 162398 = true := by
  unfold checked
  rw [seed26]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed27 : initial 163028 = 198405522401463459301294903 := by decide +kernel

private theorem cert27 : checked 163028 = true := by
  unfold checked
  rw [seed27]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed28 : initial 163298 = 163371800884054164606546817 := by decide +kernel

private theorem cert28 : checked 163298 = true := by
  unfold checked
  rw [seed28]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed29 : initial 163422 = 336357465384012036816761857 := by decide +kernel

private theorem cert29 : checked 163422 = true := by
  unfold checked
  rw [seed29]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed30 : initial 163692 = 389349196224799689668909530 := by decide +kernel

private theorem cert30 : checked 163692 = true := by
  unfold checked
  rw [seed30]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed31 : initial 163770 = 154421385635595357027705835 := by decide +kernel

private theorem cert31 : checked 163770 = true := by
  unfold checked
  rw [seed31]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed32 : initial 163968 = 407765299828548853382541004 := by decide +kernel

private theorem cert32 : checked 163968 = true := by
  unfold checked
  rw [seed32]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed33 : initial 164040 = 318925360880862840610464556 := by decide +kernel

private theorem cert33 : checked 164040 = true := by
  unfold checked
  rw [seed33]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed34 : initial 164168 = 373469086471371501004062187 := by decide +kernel

private theorem cert34 : checked 164168 = true := by
  unfold checked
  rw [seed34]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed35 : initial 164288 = 504493574136808855303637122 := by decide +kernel

private theorem cert35 : checked 164288 = true := by
  unfold checked
  rw [seed35]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed36 : initial 164810 = 76124846336264265819872074 := by decide +kernel

private theorem cert36 : checked 164810 = true := by
  unfold checked
  rw [seed36]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed37 : initial 164826 = 368291476614284051944423492 := by decide +kernel

private theorem cert37 : checked 164826 = true := by
  unfold checked
  rw [seed37]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed38 : initial 165302 = 48122130183929909761128988 := by decide +kernel

private theorem cert38 : checked 165302 = true := by
  unfold checked
  rw [seed38]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed39 : initial 165426 = 340696837519103398657582495 := by decide +kernel

private theorem cert39 : checked 165426 = true := by
  unfold checked
  rw [seed39]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed40 : initial 165498 = 260034588318391094871774622 := by decide +kernel

private theorem cert40 : checked 165498 = true := by
  unfold checked
  rw [seed40]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed41 : initial 165642 = 42959073938559766611053356 := by decide +kernel

private theorem cert41 : checked 165642 = true := by
  unfold checked
  rw [seed41]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed42 : initial 165914 = 293547922785929234352685180 := by decide +kernel

private theorem cert42 : checked 165914 = true := by
  unfold checked
  rw [seed42]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed43 : initial 166376 = 273107634357404382447682633 := by decide +kernel

private theorem cert43 : checked 166376 = true := by
  unfold checked
  rw [seed43]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed44 : initial 196854 = 351610531447365263483540065 := by decide +kernel

private theorem cert44 : checked 196854 = true := by
  unfold checked
  rw [seed44]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed45 : initial 196956 = 251477000045512130279364859 := by decide +kernel

private theorem cert45 : checked 196956 = true := by
  unfold checked
  rw [seed45]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed46 : initial 197070 = 473946021148387563990792604 := by decide +kernel

private theorem cert46 : checked 197070 = true := by
  unfold checked
  rw [seed46]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed47 : initial 197304 = 48289413416885746654666564 := by decide +kernel

private theorem cert47 : checked 197304 = true := by
  unfold checked
  rw [seed47]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed48 : initial 197858 = 97096889442656438453227054 := by decide +kernel

private theorem cert48 : checked 197858 = true := by
  unfold checked
  rw [seed48]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed49 : initial 197876 = 354853770049674503620019941 := by decide +kernel

private theorem cert49 : checked 197876 = true := by
  unfold checked
  rw [seed49]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed50 : initial 198090 = 74339998683015607778668483 := by decide +kernel

private theorem cert50 : checked 198090 = true := by
  unfold checked
  rw [seed50]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed51 : initial 198290 = 497455845338468492700049831 := by decide +kernel

private theorem cert51 : checked 198290 = true := by
  unfold checked
  rw [seed51]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed52 : initial 198474 = 14753205142457305641705622 := by decide +kernel

private theorem cert52 : checked 198474 = true := by
  unfold checked
  rw [seed52]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed53 : initial 198476 = 59012820569829222566822488 := by decide +kernel

private theorem cert53 : checked 198476 = true := by
  unfold checked
  rw [seed53]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed54 : initial 198528 = 357856942468146896214593695 := by decide +kernel

private theorem cert54 : checked 198528 = true := by
  unfold checked
  rw [seed54]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed55 : initial 198530 = 384732503817866510431351738 := by decide +kernel

private theorem cert55 : checked 198530 = true := by
  unfold checked
  rw [seed55]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed56 : initial 198674 = 477819290207299195229796778 := by decide +kernel

private theorem cert56 : checked 198674 = true := by
  unfold checked
  rw [seed56]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed57 : initial 198776 = 179087195984828819591974693 := by decide +kernel

private theorem cert57 : checked 198776 = true := by
  unfold checked
  rw [seed57]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed58 : initial 199014 = 113458893430792988182115143 := by decide +kernel

private theorem cert58 : checked 199014 = true := by
  unfold checked
  rw [seed58]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed59 : initial 199016 = 453835573723171952728460572 := by decide +kernel

private theorem cert59 : checked 199016 = true := by
  unfold checked
  rw [seed59]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed60 : initial 199032 = 198826943870403631318796641 := by decide +kernel

private theorem cert60 : checked 199032 = true := by
  unfold checked
  rw [seed60]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed61 : initial 199160 = 346346265365921225689279897 := by decide +kernel

private theorem cert61 : checked 199160 = true := by
  unfold checked
  rw [seed61]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed62 : initial 200396 = 75865310582364567494612509 := by decide +kernel

private theorem cert62 : checked 200396 = true := by
  unfold checked
  rw [seed62]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed63 : initial 200906 = 101539562757807884644884478 := by decide +kernel

private theorem cert63 : checked 200906 = true := by
  unfold checked
  rw [seed63]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed64 : initial 201212 = 238513287320563101973756447 := by decide +kernel

private theorem cert64 : checked 201212 = true := by
  unfold checked
  rw [seed64]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed65 : initial 201368 = 365172356231881912314708223 := by decide +kernel

private theorem cert65 : checked 201368 = true := by
  unfold checked
  rw [seed65]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed66 : initial 201536 = 405974510040214564156882993 := by decide +kernel

private theorem cert66 : checked 201536 = true := by
  unfold checked
  rw [seed66]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed67 : initial 202434 = 516067940499885468693778186 := by decide +kernel

private theorem cert67 : checked 202434 = true := by
  unfold checked
  rw [seed67]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed68 : initial 202718 = 304155179591816687382699727 := by decide +kernel

private theorem cert68 : checked 202718 = true := by
  unfold checked
  rw [seed68]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed69 : initial 202848 = 160088309858367248023647685 := by decide +kernel

private theorem cert69 : checked 202848 = true := by
  unfold checked
  rw [seed69]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed70 : initial 203274 = 288122696534973279234265255 := by decide +kernel

private theorem cert70 : checked 203274 = true := by
  unfold checked
  rw [seed70]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed71 : initial 203654 = 13825434904688293573428706 := by decide +kernel

private theorem cert71 : checked 203654 = true := by
  unfold checked
  rw [seed71]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed72 : initial 203706 = 138032213848665442675834258 := by decide +kernel

private theorem cert72 : checked 203706 = true := by
  unfold checked
  rw [seed72]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed73 : initial 203966 = 124401076889766081212024383 := by decide +kernel

private theorem cert73 : checked 203966 = true := by
  unfold checked
  rw [seed73]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed74 : initial 204200 = 69927224835129041055050140 := by decide +kernel

private theorem cert74 : checked 204200 = true := by
  unfold checked
  rw [seed74]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed75 : initial 204516 = 204103772678439192214967860 := by decide +kernel

private theorem cert75 : checked 204516 = true := by
  unfold checked
  rw [seed75]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed76 : initial 204518 = 293067457686396231646359919 := by decide +kernel

private theorem cert76 : checked 204518 = true := by
  unfold checked
  rw [seed76]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed77 : initial 204792 = 393042224630468269209301417 := by decide +kernel

private theorem cert77 : checked 204792 = true := by
  unfold checked
  rw [seed77]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed78 : initial 205494 = 429246991916151815139581575 := by decide +kernel

private theorem cert78 : checked 205494 = true := by
  unfold checked
  rw [seed78]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed79 : initial 205512 = 72219287939682210573778111 := by decide +kernel

private theorem cert79 : checked 205512 = true := by
  unfold checked
  rw [seed79]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed80 : initial 205658 = 304861069449511772807130943 := by decide +kernel

private theorem cert80 : checked 205658 = true := by
  unfold checked
  rw [seed80]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed81 : initial 205764 = 349590649856900256777690289 := by decide +kernel

private theorem cert81 : checked 205764 = true := by
  unfold checked
  rw [seed81]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed82 : initial 205766 = 351667333372879952683738114 := by decide +kernel

private theorem cert82 : checked 205766 = true := by
  unfold checked
  rw [seed82]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed83 : initial 236268 = 5767107435605933319078802 := by decide +kernel

private theorem cert83 : checked 236268 = true := by
  unfold checked
  rw [seed83]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed84 : initial 236756 = 154161595281267112940948029 := by decide +kernel

private theorem cert84 : checked 236756 = true := by
  unfold checked
  rw [seed84]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed85 : initial 236924 = 378467096239916742175282552 := by decide +kernel

private theorem cert85 : checked 236924 = true := by
  unfold checked
  rw [seed85]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed86 : initial 236970 = 40636247689129462712701597 := by decide +kernel

private theorem cert86 : checked 236970 = true := by
  unfold checked
  rw [seed86]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed87 : initial 237240 = 240531155615614750505723566 := by decide +kernel

private theorem cert87 : checked 237240 = true := by
  unfold checked
  rw [seed87]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed88 : initial 237242 = 438776989435098464809382743 := by decide +kernel

private theorem cert88 : checked 237242 = true := by
  unfold checked
  rw [seed88]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed89 : initial 237674 = 213942426683955018991661839 := by decide +kernel

private theorem cert89 : checked 237674 = true := by
  unfold checked
  rw [seed89]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed90 : initial 237840 = 443243700900979890401758879 := by decide +kernel

private theorem cert90 : checked 237840 = true := by
  unfold checked
  rw [seed90]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed91 : initial 238382 = 69346520503001877289881658 := by decide +kernel

private theorem cert91 : checked 238382 = true := by
  unfold checked
  rw [seed91]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed92 : initial 238526 = 230788036957807708596610978 := by decide +kernel

private theorem cert92 : checked 238526 = true := by
  unfold checked
  rw [seed92]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed93 : initial 238646 = 448949310885130214571572758 := by decide +kernel

private theorem cert93 : checked 238646 = true := by
  unfold checked
  rw [seed93]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed94 : initial 238652 = 471983713170864723051034378 := by decide +kernel

private theorem cert94 : checked 238652 = true := by
  unfold checked
  rw [seed94]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed95 : initial 238682 = 310471142222904551187114451 := by decide +kernel

private theorem cert95 : checked 238682 = true := by
  unfold checked
  rw [seed95]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed96 : initial 239132 = 319172768510991365827670998 := by decide +kernel

private theorem cert96 : checked 239132 = true := by
  unfold checked
  rw [seed96]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed97 : initial 239996 = 102686763536134085108146522 := by decide +kernel

private theorem cert97 : checked 239996 = true := by
  unfold checked
  rw [seed97]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed98 : initial 240272 = 511764051268557416362638145 := by decide +kernel

private theorem cert98 : checked 240272 = true := by
  unfold checked
  rw [seed98]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed99 : initial 240302 = 17546520070720735793527018 := by decide +kernel

private theorem cert99 : checked 240302 = true := by
  unfold checked
  rw [seed99]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed100 : initial 240428 = 474308174180841986347503754 := by decide +kernel

private theorem cert100 : checked 240428 = true := by
  unfold checked
  rw [seed100]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed101 : initial 240572 = 208807850925512584289031658 := by decide +kernel

private theorem cert101 : checked 240572 = true := by
  unfold checked
  rw [seed101]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed102 : initial 241298 = 96496447697443086273781852 := by decide +kernel

private theorem cert102 : checked 241298 = true := by
  unfold checked
  rw [seed102]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed103 : initial 241800 = 521160040143029024434902403 := by decide +kernel

private theorem cert103 : checked 241800 = true := by
  unfold checked
  rw [seed103]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed104 : initial 241944 = 152183993265513115114157326 := by decide +kernel

private theorem cert104 : checked 241944 = true := by
  unfold checked
  rw [seed104]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed105 : initial 242084 = 499119654883149056647077430 := by decide +kernel

private theorem cert105 : checked 242084 = true := by
  unfold checked
  rw [seed105]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed106 : initial 242214 = 309095581129560009841017088 := by decide +kernel

private theorem cert106 : checked 242214 = true := by
  unfold checked
  rw [seed106]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed107 : initial 242576 = 251788206231906155918298202 := by decide +kernel

private theorem cert107 : checked 242576 = true := by
  unfold checked
  rw [seed107]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed108 : initial 243062 = 201076056820017834699775342 := by decide +kernel

private theorem cert108 : checked 243062 = true := by
  unfold checked
  rw [seed108]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed109 : initial 243288 = 380556103850953203890790271 := by decide +kernel

private theorem cert109 : checked 243288 = true := by
  unfold checked
  rw [seed109]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed110 : initial 243512 = 461959787654116872937276621 := by decide +kernel

private theorem cert110 : checked 243512 = true := by
  unfold checked
  rw [seed110]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem seed111 : initial 244034 = 236831949742336576387365802 := by decide +kernel

private theorem cert111 : checked 244034 = true := by
  unfold checked
  rw [seed111]
  iterate 6
    all_goals first
      | apply tree_prune
        decide +kernel
      | apply tree_join
  all_goals decide +kernel

private theorem checked_all (r : ℕ) (hr : r ∈ classes) : checked r = true := by
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rw [h]; exact cert38
  · rw [h]; exact cert39
  · rw [h]; exact cert40
  · rw [h]; exact cert41
  · rw [h]; exact cert42
  · rw [h]; exact cert43
  · rw [h]; exact cert44
  · rw [h]; exact cert45
  · rw [h]; exact cert46
  · rw [h]; exact cert47
  · rw [h]; exact cert48
  · rw [h]; exact cert49
  · rw [h]; exact cert50
  · rw [h]; exact cert51
  · rw [h]; exact cert52
  · rw [h]; exact cert53
  · rw [h]; exact cert54
  · rw [h]; exact cert55
  · rw [h]; exact cert56
  · rw [h]; exact cert57
  · rw [h]; exact cert58
  · rw [h]; exact cert59
  · rw [h]; exact cert60
  · rw [h]; exact cert61
  · rw [h]; exact cert62
  · rw [h]; exact cert63
  · rw [h]; exact cert64
  · rw [h]; exact cert65
  · rw [h]; exact cert66
  · rw [h]; exact cert67
  · rw [h]; exact cert68
  · rw [h]; exact cert69
  · rw [h]; exact cert70
  · rw [h]; exact cert71
  · rw [h]; exact cert72
  · rw [h]; exact cert73
  · rw [h]; exact cert74
  · rw [h]; exact cert75
  · rw [h]; exact cert76
  · rw [h]; exact cert77
  · rw [h]; exact cert78
  · rw [h]; exact cert79
  · rw [h]; exact cert80
  · rw [h]; exact cert81
  · rw [h]; exact cert82
  · rw [h]; exact cert83
  · rw [h]; exact cert84
  · rw [h]; exact cert85
  · rw [h]; exact cert86
  · rw [h]; exact cert87
  · rw [h]; exact cert88
  · rw [h]; exact cert89
  · rw [h]; exact cert90
  · rw [h]; exact cert91
  · rw [h]; exact cert92
  · rw [h]; exact cert93
  · rw [h]; exact cert94
  · rw [h]; exact cert95
  · rw [h]; exact cert96
  · rw [h]; exact cert97
  · rw [h]; exact cert98
  · rw [h]; exact cert99
  · rw [h]; exact cert100
  · rw [h]; exact cert101
  · rw [h]; exact cert102
  · rw [h]; exact cert103
  · rw [h]; exact cert104
  · rw [h]; exact cert105
  · rw [h]; exact cert106
  · rw [h]; exact cert107
  · rw [h]; exact cert108
  · rw [h]; exact cert109
  · rw [h]; exact cert110
  · rw [h]; exact cert111

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H3

open OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1.H3 := by
  intro n hlo hhi hc
  let u := n - offset
  let r := u % 1062882
  have he : u + offset = n := by dsimp [u, offset]; omega
  have hu : u < 62762119218 := by dsimp [u, offset]; omega
  have hr : r + offset < 2 ^ 38 := by
    have h : r < 1062882 := Nat.mod_lt u (by decide)
    norm_num [offset]
    omega
  have hx : initial r = 2 ^ (r + offset) % modulus := (powMod_eq 38 2 modulus (r + offset) hr).symm
  have hp : period 12 = 1062882 := by decide
  have hs : step = 2 ^ period 12 % modulus := by rw [hp]; exact step_eq.symm
  have hmod : u % period 12 = r := by rw [hp]
  have hrn : r = n % 1062882 := by dsimp [r, u, offset]; omega
  have hcr : r ∈ classes := by rw [hrn]; exact hc
  have hd := tree_sound 10 12 r (initial r) step u (by decide) hmod hx hs
    (checked_all r hcr) hu
  rwa [he] at hd
