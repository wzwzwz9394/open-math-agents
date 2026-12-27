import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

-- The prime-counting bound removes primes below the new cutoff.
-- Above it, pairs with small gap product have an injective dyadic count.
-- The two remaining limits distinguish the size of the prime gap.

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Filter
open scoped Topology

private noncomputable def scale (k m : ℕ) : ℝ := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))

private noncomputable def modulus (m : ℕ) : ℕ := max 1 ⌊Real.log (m : ℝ)⌋₊

private noncomputable def cofactor (k m p : ℕ) : ℕ := (m + ⌊scale k m⌋₊) / p ^ 2

private def core (k m : ℕ) : Set ℕ :=
  let M := scale k m
  let h := ⌊M⌋₊
  let L := Real.log (m : ℝ)
  let P := ⌊2 * M * Real.sqrt L⌋₊
  let Q := ⌊M / L⌋₊
  let B := ⌊M * L / Real.sqrt (Real.sqrt L)⌋₊
  let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
  let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
  {p : ℕ | (p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧
    (m - 1) / p ^ 2 < cofactor k m p ∧ P < p ∧ Q < cofactor k m p ∧
    ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
      (2 * uv.1 * p + uv.2 * cofactor k m p - Nat.sqrt h) ^ 3 ≤
        27 * (uv.1 ^ 2 * uv.2 * m))) ∧ B < p}

private def upwardPartner (k m p p' : ℕ) : Prop :=
  let h := ⌊scale k m⌋₊
  let f := max 1 ⌊scale k m / Real.log (m : ℝ) ^ 3⌋₊
  let q := cofactor k m
  p' ∈ core k m ∧
    ((p < p' ∧ (p' - p) * f < p') ∧ q p' < q p ∧ ¬ p ∣ q p' ∧ ¬ p' ∣ q p) ∧
    ∃ j : ℕ, 0 < j ∧ modulus m * j ≤ h ∧ q p' * p' ^ 2 = q p * p ^ 2 + modulus m * j

private def upwardPair (k m p p' : ℕ) : Prop := p ∈ core k m ∧ upwardPartner k m p p'

/-- A gap product below this bound gives a negligible count after dyadic counting. -/
private noncomputable def gapBudget (k m : ℕ) : ℕ := ⌊scale k m⌋₊ / modulus m ^ 2

private noncomputable def primeGapThreshold (k m : ℕ) : ℕ :=
  Nat.sqrt (gapBudget k m / modulus m ^ 2)

private noncomputable def gapProduct (k m p p' : ℕ) : ℕ :=
  (p' - p) * (cofactor k m p - cofactor k m p')

private noncomputable def primeCutoff (k m : ℕ) : ℝ :=
  let L := Real.log (m : ℝ)
  scale k m * L / Real.log L

private def smallPrimeSet (k m : ℕ) : Set ℕ :=
  Nat.primesLE ⌊primeCutoff k m⌋₊

private def largePrimeGap (k m : ℕ) : Set ℕ :=
  {p | ⌊primeCutoff k m⌋₊ < p ∧ ∃ p', upwardPair k m p p' ∧ gapBudget k m < gapProduct k m p p' ∧
    primeGapThreshold k m < p' - p}

private def largeCofactorGap (k m : ℕ) : Set ℕ :=
  {p | ⌊primeCutoff k m⌋₊ < p ∧ ∃ p', upwardPair k m p p' ∧ gapBudget k m < gapProduct k m p p' ∧
    p' - p ≤ primeGapThreshold k m ∧
    modulus m ^ 2 * p ^ 3 < 2 * (m + ⌊scale k m⌋₊) ∧
    p ^ 4 ≤ 2 * (m + ⌊scale k m⌋₊) * (p' - p) ^ 3 + (4 * ⌊scale k m⌋₊) ^ 4}

private def smallProduct (k m : ℕ) : Set ℕ :=
  {p | ∃ p', upwardPair k m p p' ∧ gapProduct k m p p' ≤ gapBudget k m}

private def upward (k m : ℕ) : Set ℕ := {p ∈ core k m | ∃ p', upwardPartner k m p p'}


-- At fixed prime and cofactor gaps, the shifted-square identities cannot
-- hold for two distinct left endpoints with shifts below the interval length.
private lemma same_gaps_contradiction {h p u d e a b x y : ℕ}
    (hp : h < p) (hpu : p < u) (hd : 0 < d) (hab : b ≤ a) (hub : u ≤ b)
    (hx : x ≤ h)
    (heq : a * (p + d) ^ 2 = (a + e) * p ^ 2 + x)
    (heq' : b * (u + d) ^ 2 = (b + e) * u ^ 2 + y) : False := by
  have hpR : (h : ℝ) < p := by exact_mod_cast hp
  have huR : (0 : ℝ) < u := by exact_mod_cast (Nat.zero_lt_of_lt hpu)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiff : (1 : ℝ) ≤ (u : ℝ) - p := by
    have hsucc : p + 1 ≤ u := hpu
    have ht : (p : ℝ) + 1 ≤ u := by exact_mod_cast hsucc
    linarith only [ht]
  have habR : (b : ℝ) ≤ a := by exact_mod_cast hab
  have hubR : (u : ℝ) ≤ b := by exact_mod_cast hub
  have hxR : (x : ℝ) ≤ h := by exact_mod_cast hx
  have eqP : (e : ℝ) * (p : ℝ) ^ 2 + x = a * d * (2 * p + d) := by
    have t : (a : ℝ) * ((p : ℝ) + d) ^ 2 =
        ((a : ℝ) + e) * (p : ℝ) ^ 2 + x := by exact_mod_cast heq
    linear_combination -t
  have eqU : (e : ℝ) * (u : ℝ) ^ 2 + y = b * d * (2 * u + d) := by
    have t : (b : ℝ) * ((u : ℝ) + d) ^ 2 =
        ((b : ℝ) + e) * (u : ℝ) ^ 2 + y := by exact_mod_cast heq'
    linear_combination -t
  have hmon := mul_le_mul_of_nonneg_right habR
    (by positivity : 0 ≤ (d : ℝ) * (2 * p + d) * (u : ℝ) ^ 2)
  have hfirst : (p : ℝ) * u ^ 2 ≤ b * d * p * u * ((u : ℝ) - p) := by
    have hbd : (u : ℝ) ≤ b * d :=
      hubR.trans (le_mul_of_one_le_right (by positivity) hdR)
    have ht := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ (p : ℝ) * u)
    calc
      (p : ℝ) * u ^ 2 ≤ b * d * p * u := by linarith only [ht]
      _ ≤ b * d * p * u * ((u : ℝ) - p) := le_mul_of_one_le_right (by positivity) hdiff
  have hsecond : 0 ≤ (b : ℝ) * d ^ 2 * ((u : ℝ) ^ 2 - (p : ℝ) ^ 2) := by
    have hp_le : (p : ℝ) ≤ u := by linarith only [hdiff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hp_le 2))
  have hshift : (x : ℝ) * (u : ℝ) ^ 2 < (p : ℝ) * (u : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (hxR.trans_lt hpR) (sq_pos_of_pos huR)
  have hshift' : 0 ≤ (y : ℝ) * (p : ℝ) ^ 2 := by positivity
  have hmulP := congrArg (fun z : ℝ => z * (u : ℝ) ^ 2) eqP
  have hmulU := congrArg (fun z : ℝ => z * (p : ℝ) ^ 2) eqU
  have hpos : 0 ≤ (p : ℝ) * (u : ℝ) ^ 2 := by positivity
  ring_nf at hmon hfirst hsecond hshift hshift' hmulP hmulU
  linarith only [hmon, hfirst, hsecond, hshift, hshift', hmulP, hmulU, hpos]

private lemma left_prime_eq_of_gaps_eq {k m p p' u u' : ℕ}
    (hp : upwardPair k m p p') (hu : upwardPair k m u u')
    (hd : p' - p = u' - u)
    (he : cofactor k m p - cofactor k m p' = cofactor k m u - cofactor k m u') :
    p = u := by
  have step {p p' u u' : ℕ} (hp : upwardPair k m p p') (hu : upwardPair k m u u')
      (hd : p' - p = u' - u)
      (he : cofactor k m p - cofactor k m p' = cofactor k m u - cofactor k m u')
      (hlt : p < u) : False := by
    rcases hp with ⟨hpC, _, ⟨⟨hpp', _⟩, hpq, _, _⟩, j, _, hj, heqp⟩
    rcases hu with ⟨_, huC', ⟨⟨huu', _⟩, huq, _, _⟩, l, _, _, hequ⟩
    have hpH : ⌊scale k m⌋₊ < p := hpC.1.2.1
    have huCube : u' ^ 3 ≤ m + ⌊scale k m⌋₊ := huC'.1.2.2.1
    have hcmp : p' ≤ u' := by omega
    have hcof : cofactor k m u' ≤ cofactor k m p' :=
      Nat.div_le_div_left (Nat.pow_le_pow_left hcmp 2) (pow_pos (by omega) _)
    have huCof : u ≤ cofactor k m u' := by
      have hu'Cof : u' ≤ cofactor k m u' := by
        apply (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).2
        simpa only [pow_succ, mul_comm] using huCube
      exact huu'.le.trans hu'Cof
    have heqp' : cofactor k m p' * (p + (p' - p)) ^ 2 =
        (cofactor k m p' + (cofactor k m p - cofactor k m p')) * p ^ 2 +
          modulus m * j := by
      simpa only [Nat.add_sub_of_le hpp'.le, Nat.add_sub_of_le hpq.le] using heqp
    have hequ' : cofactor k m u' * (u + (p' - p)) ^ 2 =
        (cofactor k m u' + (cofactor k m p - cofactor k m p')) * u ^ 2 +
          modulus m * l := by
      simpa only [hd, he, Nat.add_sub_of_le huu'.le, Nat.add_sub_of_le huq.le] using hequ
    exact same_gaps_contradiction hpH hlt (by omega) hcof huCof hj heqp' hequ'
  rcases lt_trichotomy p u with hlt | heq | hgt
  · exact (step hp hu hd he hlt).elim
  · exact heq
  · exact (step hu hp hd.symm he.symm hgt).elim

-- Encode a positive gap pair by the dyadic interval of the first gap and
-- the quotient and remainder in that interval.
private def gapCode (d e : ℕ) : ℕ × ℕ :=
  let i := Nat.log 2 d
  let b := 2 ^ i
  (i, (d - b) + b * (e - 1))

private lemma gapCode_lt {d e N : ℕ} (hd : 0 < d) (he : 0 < e) (h : d * e ≤ N) :
    (gapCode d e).1 ≤ Nat.log 2 N ∧ (gapCode d e).2 < N := by
  let b : ℕ := 2 ^ Nat.log 2 d
  have hb : b ≤ d := Nat.pow_log_le_self 2 hd.ne'
  have hdb : d < b + b := by
    simpa only [b, pow_succ, Nat.mul_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have h₁ : d ≤ N := (Nat.le_mul_of_pos_right d he).trans h
  have he' : e - 1 + 1 = e := by omega
  refine ⟨Nat.log_mono_right (b := 2) h₁, ?_⟩
  change (d - b) + b * (e - 1) < N
  calc
    _ < b + b * (e - 1) := Nat.add_lt_add_right (by omega) _
    _ = b * e := by rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, he']
    _ ≤ d * e := Nat.mul_le_mul_right e hb
    _ ≤ N := h

private lemma gapCode_inj {d e d' e' : ℕ} (hd : 0 < d) (hd' : 0 < d')
    (he : 0 < e) (he' : 0 < e') (h : gapCode d e = gapCode d' e') :
    d = d' ∧ e = e' := by
  have hi : Nat.log 2 d = Nat.log 2 d' := congrArg Prod.fst h
  let b : ℕ := 2 ^ Nat.log 2 d
  have hb : b ≤ d := Nat.pow_log_le_self 2 hd.ne'
  have hb' : b ≤ d' := by
    simpa only [b, hi] using Nat.pow_log_le_self 2 hd'.ne'
  have hdb : d < b + b := by
    simpa only [b, pow_succ, Nat.mul_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have hdb' : d' < b + b := by
    simpa only [b, hi, pow_succ, Nat.mul_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) d'
  have code : (d - b) + b * (e - 1) = (d' - b) + b * (e' - 1) := by
    simpa only [gapCode, b, ← hi] using congrArg Prod.snd h
  have hrem := congrArg (fun n => n % b) code
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show d - b < b by omega),
    Nat.mod_eq_of_lt (show d' - b < b by omega)] at hrem
  have hdd' : d = d' := by omega
  subst d'
  have hmul : b * (e - 1) = b * (e' - 1) := Nat.add_left_cancel code
  have hee' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b) hmul
  exact ⟨rfl, by omega⟩

private lemma small_bound (k m : ℕ) :
    (smallProduct k m).ncard ≤ (Nat.log 2 (gapBudget k m) + 1) * gapBudget k m := by
  classical
  let N := gapBudget k m
  let S : Set ℕ := Set.Icc 0 (Nat.log 2 N)
  let T : Set ℕ := Set.Ico 0 N
  let choose : ℕ → ℕ := fun p =>
    if hp : p ∈ smallProduct k m then Classical.choose hp else 0
  let d : ℕ → ℕ := fun p => choose p - p
  let e : ℕ → ℕ := fun p => cofactor k m p - cofactor k m (choose p)
  have hs (p : ℕ) (hp : p ∈ smallProduct k m) :
      upwardPair k m p (choose p) ∧ d p * e p ≤ N := by
    simpa only [choose, dif_pos hp, d, e, gapProduct] using (Classical.choose_spec hp)
  have hpos (p : ℕ) (hp : p ∈ smallProduct k m) : 0 < d p ∧ 0 < e p := by
    have hpair := (hs p hp).1
    have hlt : p < choose p := hpair.2.2.1.1.1
    have hq : cofactor k m (choose p) < cofactor k m p := hpair.2.2.1.2.1
    exact ⟨Nat.sub_pos_of_lt hlt, Nat.sub_pos_of_lt hq⟩
  have hfinite : (S ×ˢ T).Finite := (Set.finite_Icc _ _).prod (Set.finite_Ico _ _)
  have hcard : (smallProduct k m).ncard ≤ (S ×ˢ T).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun p => gapCode (d p) (e p)) _ _ hfinite
    · intro p hp
      obtain ⟨hi, hc⟩ := gapCode_lt (hpos p hp).1 (hpos p hp).2 (hs p hp).2
      exact ⟨⟨Nat.zero_le _, hi⟩, ⟨Nat.zero_le _, hc⟩⟩
    · intro p hp u hu h
      obtain ⟨hd, he⟩ := gapCode_inj (hpos p hp).1 (hpos u hu).1
        (hpos p hp).2 (hpos u hu).2 h
      exact left_prime_eq_of_gaps_eq (hs p hp).1 (hs u hu).1 hd he
  have hS : S.ncard = Nat.log 2 N + 1 := by
    change (Set.Icc 0 (Nat.log 2 N)).ncard = _
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.sub_zero]
  have hT : T.ncard = N := by
    change (Set.Ico 0 N).ncard = _
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, Nat.sub_zero]
  rwa [Set.ncard_prod, hS, hT] at hcard

private lemma nonneg_ratio (k m : ℕ) (s : Set ℕ) : 0 ≤ (s.ncard : ℝ) / scale k m :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tendsto_small {k : ℕ} (hk : 6 ≤ k) :
    Tendsto (fun m : ℕ => ((smallProduct k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
  let C : ℝ := 1 + 2 / Real.log 2
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => (2 * C) / Real.log (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => nonneg_ratio k m _) ?_ hlim
  filter_upwards [hlog.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
    with m hlog2 hm
  let W : ℝ := modulus m
  let N := gapBudget k m
  have hw1 : 1 ≤ W := by
    change (1 : ℝ) ≤ (modulus m : ℝ)
    exact_mod_cast (show 1 ≤ modulus m by exact le_max_left _ _)
  have hw : 0 < W := by linarith only [hw1]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : 0 < scale k m := Real.rpow_pos_of_pos (by positivity) _
  have hlogm : 0 < Real.log (m : ℝ) := by linarith only [hlog2]
  have hlogw : Real.log (m : ℝ) ≤ 2 * W := by
    have hlt := Nat.lt_floor_add_one (Real.log (m : ℝ))
    have hle : (⌊Real.log (m : ℝ)⌋₊ : ℝ) ≤ W := by
      change (⌊Real.log (m : ℝ)⌋₊ : ℝ) ≤ (modulus m : ℝ)
      exact_mod_cast (le_max_right 1 ⌊Real.log (m : ℝ)⌋₊)
    linarith only [hlog2, hlt, hle]
  have hN : (N : ℝ) * W ^ 2 ≤ scale k m := by
    have hnat := Nat.div_mul_le_self ⌊scale k m⌋₊ (modulus m ^ 2)
    have hcast : (N : ℝ) * W ^ 2 ≤ (⌊scale k m⌋₊ : ℝ) := by
      change ((⌊scale k m⌋₊ / modulus m ^ 2 : ℕ) : ℝ) * (modulus m : ℝ) ^ 2 ≤ _
      exact_mod_cast hnat
    exact hcast.trans (Nat.floor_le hM.le)
  have hNm : N ≤ m := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hMm : scale k m ≤ m := Real.rpow_le_self_of_one_le hm1
      (div_le_self (by norm_num) hk1)
    exact (Nat.div_le_self _ _).trans (by exact_mod_cast (Nat.floor_le hM.le).trans hMm)
  have hlogN : (Nat.log 2 N : ℝ) + 1 ≤ C * W := by
    have hlog' : (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 :=
      Real.natLog_le_logb m 2
    have hlog'' : (Nat.log 2 N : ℝ) ≤ 2 * W / Real.log 2 := by
      have hmono : (Nat.log 2 N : ℝ) ≤ (Nat.log 2 m : ℝ) := by
        exact_mod_cast Nat.log_mono_right hNm
      exact hmono.trans (hlog'.trans (div_le_div_of_nonneg_right hlogw hlogTwo.le))
    calc
      _ ≤ 2 * W / Real.log 2 + W := add_le_add hlog'' hw1
      _ = C * W := by unfold C; ring
  have hcount : ((smallProduct k m).ncard : ℝ) ≤ ((Nat.log 2 N : ℝ) + 1) * (N : ℝ) := by
    exact_mod_cast small_bound k m
  calc
    _ ≤ C / W := by
      rw [div_le_div_iff₀ hM hw]
      calc
        _ ≤ ((Nat.log 2 N : ℝ) + 1) * N * W := by gcongr
        _ ≤ C * W * N * W := by gcongr
        _ = C * ((N : ℝ) * W ^ 2) := by ring
        _ ≤ C * scale k m := mul_le_mul_of_nonneg_left hN hC.le
    _ ≤ 2 * C / Real.log (m : ℝ) := by
      rw [div_le_div_iff₀ hw hlogm]
      nlinarith only [mul_le_mul_of_nonneg_left hlogw hC.le]

private lemma tendsto_prime_count {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => (Nat.primeCounting ⌊primeCutoff k m⌋₊ : ℝ) / scale k m)
      atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hInv : Tendsto (fun m : ℕ => 2 * (k : ℝ) * Real.log 4 / Real.log (Real.log (m : ℝ)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hq
  have hlogScale : Tendsto (fun m : ℕ => Real.log (m : ℝ) / scale k m) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (one_div_pos.mpr hk')).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (Real.log (m : ℝ) / scale k m))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlogScale
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => by
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    (by simpa only [add_zero] using hInv.add hSqrt)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 2,
    hq.eventually_ge_atTop 1] with m hm hL2 hD1
  let M := scale k m
  let L := Real.log (m : ℝ)
  let D := Real.log L
  let X := primeCutoff k m
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hL : 0 < L := by change 2 ≤ L at hL2; linarith only [hL2]
  have hM1 : 1 < M := Real.one_lt_rpow hm1 (one_div_pos.mpr hk')
  have hM : 0 < M := by linarith only [hM1]
  have hD : 0 < D := by change 1 ≤ D at hD1; linarith only [hD1]
  have hDL : D ≤ L := by
    have h := Real.log_le_sub_one_of_pos hL
    change D ≤ L - 1 at h
    linarith only [h]
  have hXdef : X = M * L / D := rfl
  have hMX : M ≤ X := by
    rw [hXdef, le_div_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hDL hM.le
  have hX1 : 1 < X := hM1.trans_le hMX
  have hX : 0 < X := by linarith
  have hlogM : Real.log M = L / (k : ℝ) := by
    unfold M scale L
    rw [Real.log_rpow (by positivity)]
    ring
  have hlogX : L / (2 * (k : ℝ)) ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX.le]
    have hh := Real.log_le_log hM hMX
    rw [hlogM] at hh
    calc
      _ = (L / (k : ℝ)) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hh (by norm_num)
  have hpart1 : Real.log 4 * X / Real.log (Real.sqrt X) / M ≤
      2 * (k : ℝ) * Real.log 4 / D := by
    have hb := div_le_div_of_nonneg_left
      (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hX.le)
      (by positivity : 0 < L / (2 * (k : ℝ))) hlogX
    calc
      _ ≤ (Real.log 4 * X / (L / (2 * (k : ℝ)))) / M :=
        div_le_div_of_nonneg_right hb hM.le
      _ = _ := by rw [hXdef]; field_simp
  have hpart2 : Real.sqrt X / M ≤ Real.sqrt (L / M) := by
    have hXL : X ≤ M * L := by
      rw [hXdef]
      exact div_le_self (by positivity) hD1
    have hh : X / M ^ 2 ≤ L / M := by
      apply (div_le_iff₀ (sq_pos_of_pos hM)).2
      calc
        X ≤ M * L := hXL
        _ = (L / M) * M ^ 2 := by field_simp
    have hrew : Real.sqrt X / M = Real.sqrt (X / M ^ 2) := by
      rw [Real.sqrt_div hX.le, Real.sqrt_sq hM.le]
    rw [hrew]
    exact Real.sqrt_le_sqrt hh
  have hpi := div_le_div_of_nonneg_right (Chebyshev.pi_le_log4_mul_div hX1) hM.le
  rw [add_div] at hpi
  exact hpi.trans (add_le_add hpart1 hpart2)

-- A large gap product with a small prime gap restricts the prime range.
private lemma gap_product_cube_bound {k m p p' : ℕ} (hp : upwardPair k m p p') :
    gapProduct k m p p' * p ^ 3 ≤
      2 * (m + ⌊scale k m⌋₊) * (p' - p) ^ 2 := by
  let N := m + ⌊scale k m⌋₊
  let d := p' - p
  let a := cofactor k m p'
  let e := cofactor k m p - a
  rcases hp with ⟨hpCore, _, ⟨⟨hpp', _⟩, hq, _, _⟩, j, _, _, hshift⟩
  have hp0 : 0 < p := Nat.zero_lt_of_lt (show ⌊scale k m⌋₊ < p from hpCore.1.2.1)
  have hd : p + d = p' := Nat.add_sub_of_le hpp'.le
  have he : a + e = cofactor k m p := Nat.add_sub_of_le hq.le
  have hshift' : a * (p + d) ^ 2 = (a + e) * p ^ 2 + modulus m * j := by
    simpa only [hd, he] using hshift
  have hpoly : a * (p + d) ^ 2 = a * p ^ 2 + a * d * (2 * p + d) := by ring
  have hloc : e * p ^ 2 ≤ a * d * (p + p') := by
    rw [hpoly, Nat.add_mul] at hshift'
    have hadd : 2 * p + d = p + p' := by omega
    rw [hadd] at hshift'
    omega
  have han : a * p' ^ 2 ≤ N := Nat.div_mul_le_self _ _
  have hprod : e * p ^ 2 * p' ^ 2 ≤ N * d * (p + p') := by
    calc
      _ ≤ (a * d * (p + p')) * p' ^ 2 := Nat.mul_le_mul_right _ hloc
      _ = (a * p' ^ 2) * d * (p + p') := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ han)
  have hpp : (p + p') * p ≤ 2 * p' ^ 2 := by
    calc
      _ ≤ (p' + p') * p' := Nat.mul_le_mul (Nat.add_le_add_right hpp'.le _) hpp'.le
      _ = _ := by ring
  have hc : (e * p ^ 3) * p' ^ 2 ≤ (2 * N * d) * p' ^ 2 := by
    calc
      _ = (e * p ^ 2 * p' ^ 2) * p := by ring
      _ ≤ (N * d * (p + p')) * p := Nat.mul_le_mul_right _ hprod
      _ = N * d * ((p + p') * p) := by ring
      _ ≤ N * d * (2 * p' ^ 2) := Nat.mul_le_mul_left _ hpp
      _ = _ := by ring
  have hbound := Nat.le_of_mul_le_mul_right hc (pow_pos (hp0.trans hpp') 2)
  change d * e * p ^ 3 ≤ 2 * N * d ^ 2
  calc
    _ = d * (e * p ^ 3) := by ring
    _ ≤ d * (2 * N * d) := Nat.mul_le_mul_left _ hbound
    _ = _ := by ring

private lemma small_prime_gap_range {k m p p' : ℕ} (hp : upwardPair k m p p')
    (hprod : gapBudget k m < gapProduct k m p p')
    (hd : p' - p ≤ primeGapThreshold k m) :
    modulus m ^ 2 * p ^ 3 < 2 * (m + ⌊scale k m⌋₊) := by
  have hp0 : 0 < p :=
    Nat.zero_lt_of_lt (show ⌊scale k m⌋₊ < p from hp.1.1.2.1)
  have hlt := (Nat.mul_lt_mul_right (pow_pos hp0 3)).2 hprod
  have hsq : (p' - p) ^ 2 ≤ gapBudget k m / modulus m ^ 2 :=
    Nat.le_sqrt'.mp hd
  have hdsq : (p' - p) ^ 2 * modulus m ^ 2 ≤ gapBudget k m :=
    (Nat.mul_le_mul_right _ hsq).trans (Nat.div_mul_le_self _ _)
  have hmod : 0 < modulus m ^ 2 :=
    pow_pos (show 0 < modulus m by unfold modulus; omega) 2
  have hcut : (modulus m ^ 2 * p ^ 3) * gapBudget k m <
      (2 * (m + ⌊scale k m⌋₊)) * gapBudget k m := by
    calc
      _ = (gapBudget k m * p ^ 3) * modulus m ^ 2 := by ring
      _ < (2 * (m + ⌊scale k m⌋₊) * (p' - p) ^ 2) * modulus m ^ 2 :=
        (Nat.mul_lt_mul_right hmod).mpr (hlt.trans_le (gap_product_cube_bound hp))
      _ = (2 * (m + ⌊scale k m⌋₊)) * ((p' - p) ^ 2 * modulus m ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdsq
  exact Nat.lt_of_mul_lt_mul_right hcut

-- A positive shift forces the cubic differencing expression to be a positive integer.
private lemma small_gap_fourth_power_bound {k m p p' : ℕ} (hp : upwardPair k m p p')
    (hd : p' - p ≤ primeGapThreshold k m) :
    p ^ 4 ≤ 2 * (m + ⌊scale k m⌋₊) * (p' - p) ^ 3 + (4 * ⌊scale k m⌋₊) ^ 4 := by
  let h := ⌊scale k m⌋₊
  let N := m + h
  let d := p' - p
  let q := cofactor k m p
  let q' := cofactor k m p'
  rcases hp with ⟨hpC, _, ⟨⟨hlt, _⟩, _, _, _⟩, j, hj0, hj, hshift⟩
  have hpH : h < p := hpC.1.2.1
  have hd0 : 0 < d := Nat.sub_pos_of_lt hlt
  have hdle : d ≤ h := hd.trans ((Nat.sqrt_le_self _).trans
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
  by_cases hp4 : 4 * h ≤ p
  swap
  · exact (Nat.pow_le_pow_left (le_of_not_ge hp4) 4).trans (Nat.le_add_left _ _)
  let a := 2 * p + 3 * d
  let b := 2 * p - d
  let K := p ^ 2 * p' ^ 2
  let δ := modulus m * j
  have hδ : δ ≤ h := hj
  have hδ0 : 0 < δ := Nat.mul_pos (show 0 < modulus m by unfold modulus; omega) hj0
  have hp' : p + d = p' := Nat.add_sub_of_le hlt.le
  have hb : b + d = 2 * p := Nat.sub_add_cancel (by omega)
  have hpoly : a * p ^ 2 = b * p' ^ 2 + d ^ 3 := by
    rw [← hp']
    change (2 * p + 3 * d) * p ^ 2 = b * (p + d) ^ 2 + d ^ 3
    have hb' := congrArg (fun n : ℕ => n * (p + d) ^ 2) hb
    nlinarith only [hb']
  have hidentity : (a * q') * K = (b * q) * K + q' * p' ^ 2 * d ^ 3 + b * δ * p' ^ 2 := by
    calc
      _ = (a * p ^ 2) * (q' * p' ^ 2) := by unfold K; ring
      _ = (b * p' ^ 2 + d ^ 3) * (q' * p' ^ 2) := by rw [hpoly]
      _ = (b * p' ^ 2) * (q * p ^ 2 + δ) + q' * p' ^ 2 * d ^ 3 := by
        have hn' : q' * p' ^ 2 = q * p ^ 2 + δ := hshift
        rw [Nat.add_mul, hn']
        ring
      _ = _ := by unfold K; ring
  have hp'0 : 0 < p' := (Nat.zero_lt_of_lt hpH).trans hlt
  have htail : 0 < b * δ * p' ^ 2 := by
    have hb0 : 0 < b := by omega
    exact Nat.mul_pos (Nat.mul_pos hb0 hδ0) (pow_pos hp'0 2)
  have hab : b * q < a * q' := by
    apply Nat.lt_of_mul_lt_mul_right (a := K)
    omega
  have hmul := Nat.mul_le_mul_right K (show b * q + 1 ≤ a * q' from hab)
  rw [Nat.add_mul, one_mul, hidentity] at hmul
  have hle : K ≤ q' * p' ^ 2 * d ^ 3 + b * δ * p' ^ 2 := by omega
  have hN : q' * p' ^ 2 ≤ N := Nat.div_mul_le_self _ _
  have hterm : 2 * (b * δ) ≤ p ^ 2 := by
    have hb_le : b ≤ 2 * p := Nat.sub_le _ _
    calc
      _ ≤ 2 * ((2 * p) * h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb_le hδ)
      _ = (4 * h) * p := by ring
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_right p hp4
  have hterm' := Nat.mul_le_mul_right (p' ^ 2) hterm
  have hrem : 2 * (b * δ * p' ^ 2) ≤ K := by
    simpa only [Nat.mul_assoc, K] using hterm'
  have hK : K ≤ 2 * (q' * p' ^ 2 * d ^ 3) := by omega
  calc
    p ^ 4 = p ^ 2 * p ^ 2 := by ring
    _ ≤ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 2)
    _ ≤ 2 * (q' * p' ^ 2 * d ^ 3) := hK
    _ ≤ 2 * (N * d ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
    _ ≤ _ := by
      rw [← Nat.mul_assoc]
      exact Nat.le_add_right _ _

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Tendsto (fun m : ℕ =>
    let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    let h := ⌊M⌋₊
    let L := Real.log (m : ℝ)
    let w := max 1 ⌊L⌋₊
    let f := max 1 ⌊M / L ^ 3⌋₊
    let q := fun p : ℕ => (m + h) / p ^ 2
    let P := ⌊2 * M * Real.sqrt L⌋₊
    let Q := ⌊M / L⌋₊
    let B := ⌊M * L / Real.sqrt (Real.sqrt L)⌋₊
    let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
    let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
    let C : Set ℕ := {p : ℕ | (p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧
      (m - 1) / p ^ 2 < q p ∧ P < p ∧ Q < q p ∧
      ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
        (2 * uv.1 * p + uv.2 * q p - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))) ∧ B < p}
    let N := h / w ^ 2
    let D := Nat.sqrt (N / w ^ 2)
    ({p : ℕ | ⌊M * L / Real.log L⌋₊ < p ∧ ∃ p', (p ∈ C ∧ p' ∈ C ∧
      ((p < p' ∧ (p' - p) * f < p') ∧ q p' < q p ∧ ¬ p ∣ q p' ∧ ¬ p' ∣ q p) ∧
      (∃ j : ℕ, 0 < j ∧ w * j ≤ h ∧ q p' * p' ^ 2 = q p * p ^ 2 + w * j)) ∧
      N < (p' - p) * (q p - q p') ∧ D < p' - p}.ncard : ℝ) / M)
    atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Tendsto (fun m : ℕ =>
    let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    let h := ⌊M⌋₊
    let L := Real.log (m : ℝ)
    let w := max 1 ⌊L⌋₊
    let f := max 1 ⌊M / L ^ 3⌋₊
    let q := fun p : ℕ => (m + h) / p ^ 2
    let P := ⌊2 * M * Real.sqrt L⌋₊
    let Q := ⌊M / L⌋₊
    let B := ⌊M * L / Real.sqrt (Real.sqrt L)⌋₊
    let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
    let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
    let C : Set ℕ := {p : ℕ | (p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧
      (m - 1) / p ^ 2 < q p ∧ P < p ∧ Q < q p ∧
      ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
        (2 * uv.1 * p + uv.2 * q p - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))) ∧ B < p}
    let N := h / w ^ 2
    let D := Nat.sqrt (N / w ^ 2)
    ({p : ℕ | ⌊M * L / Real.log L⌋₊ < p ∧ ∃ p', (p ∈ C ∧ p' ∈ C ∧
      ((p < p' ∧ (p' - p) * f < p') ∧ q p' < q p ∧ ¬ p ∣ q p' ∧ ¬ p' ∣ q p) ∧
      (∃ j : ℕ, 0 < j ∧ w * j ≤ h ∧ q p' * p' ^ 2 = q p * p ^ 2 + w * j)) ∧
      N < (p' - p) * (q p - q p') ∧ p' - p ≤ D ∧ w ^ 2 * p ^ 3 < 2 * (m + h) ∧
      p ^ 4 ≤ 2 * (m + h) * (p' - p) ^ 3 + (4 * h) ^ 4}.ncard : ℝ) / M)
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 k hk
  change Tendsto (fun m : ℕ => ((upward k m).ncard : ℝ) / scale k m) atTop (𝓝 0)
  have hsubset (m : ℕ) :
      upward k m ⊆ ((smallPrimeSet k m ∪ largePrimeGap k m) ∪ largeCofactorGap k m) ∪
        smallProduct k m := by
    rintro p ⟨hpC, p', hp'⟩
    have hp : upwardPair k m p p' := ⟨hpC, hp'⟩
    by_cases hprime : ⌊primeCutoff k m⌋₊ < p
    swap
    · exact Or.inl (Or.inl (Or.inl (Nat.mem_primesLE.mpr ⟨le_of_not_gt hprime, hpC.1.1⟩)))
    by_cases hprod : gapBudget k m < gapProduct k m p p'
    · by_cases hd : primeGapThreshold k m < p' - p
      · exact Or.inl (Or.inl (Or.inr ⟨hprime, p', hp, hprod, hd⟩))
      · have hdle : p' - p ≤ primeGapThreshold k m := le_of_not_gt hd
        exact Or.inl (Or.inr ⟨hprime, p', hp, hprod, hdle, small_prime_gap_range hp hprod hdle,
          small_gap_fourth_power_bound hp hdle⟩)
    · exact Or.inr ⟨p', hp, le_of_not_gt hprod⟩
  have hfinite (m : ℕ) :
      (((smallPrimeSet k m ∪ largePrimeGap k m) ∪ largeCofactorGap k m) ∪ smallProduct k m).Finite := by
    have hc : (core k m).Finite := by
      apply (Set.finite_Iic (m + ⌊scale k m⌋₊)).subset
      intro p hp
      have hcube : p ^ 3 ≤ m + ⌊scale k m⌋₊ := hp.1.2.2.1
      exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hcube
    have hP : (smallPrimeSet k m).Finite := Finset.finite_toSet _
    have hA : (largePrimeGap k m).Finite :=
      hc.subset fun _ ⟨_, _, hp, _⟩ => hp.1
    have hB : (largeCofactorGap k m).Finite :=
      hc.subset fun _ ⟨_, _, hp, _⟩ => hp.1
    have hC : (smallProduct k m).Finite :=
      hc.subset fun _ ⟨_, hp, _⟩ => hp.1
    exact ((hP.union hA).union hB).union hC
  have hprime_lim :
      Tendsto (fun m : ℕ => ((smallPrimeSet k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
    simpa only [smallPrimeSet, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]
      using tendsto_prime_count (k := k) (by omega)
  have hA : Tendsto (fun m : ℕ => ((largePrimeGap k m).ncard : ℝ) / scale k m)
      atTop (𝓝 0) := h1 k hk
  have hB : Tendsto (fun m : ℕ => ((largeCofactorGap k m).ncard : ℝ) / scale k m)
      atTop (𝓝 0) := h2 k hk
  have hlim := ((hprime_lim.add hA).add hB).add (tendsto_small hk)
  simp only [add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => nonneg_ratio k m _) ?_ hlim
  refine Filter.Eventually.of_forall fun m => ?_
  have hc := Set.ncard_le_ncard (hsubset m) (hfinite m)
  have hcount : (upward k m).ncard ≤
      (smallPrimeSet k m).ncard + (largePrimeGap k m).ncard +
        (largeCofactorGap k m).ncard + (smallProduct k m).ncard := by
    have h1' := Set.ncard_union_le (smallPrimeSet k m) (largePrimeGap k m)
    have h2' := Set.ncard_union_le (smallPrimeSet k m ∪ largePrimeGap k m) (largeCofactorGap k m)
    have h3' := Set.ncard_union_le ((smallPrimeSet k m ∪ largePrimeGap k m) ∪
      largeCofactorGap k m) (smallProduct k m)
    omega
  have hM : 0 ≤ scale k m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) hM

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
