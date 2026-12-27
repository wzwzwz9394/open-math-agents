import OMAReductions.R_OeisA166944_conjecture_R1_H2_R1

/- A sparse certificate for the aligned-index ratio in the recurrence A166944. -/
namespace OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1

open OeisA166944

private def Aligned (r : ℕ) : Prop := r % 2 = 1 ∧ a (r + 1) = 2 * r

private def Safe (lo hi c : ℕ) : Bool :=
  ((c - 1).primeFactorsList.all fun p => decide (lo / (2 * p) = hi / (2 * p))) &&
  ((c + 1).primeFactorsList.all fun p =>
    decide ((lo + (p - 2)) / (2 * p) = (hi + (p - 2)) / (2 * p)))

private theorem no_multiple {lo hi m d : ℕ} (h : lo / d = hi / d)
    (hlo : lo < m) (hhi : m ≤ hi) : ¬ d ∣ m := by
  intro hd
  have le := Nat.div_le_div_right (c := d) hhi
  rw [← h] at le
  have hh := (Nat.mul_le_mul_right d le).trans (Nat.div_mul_le_self lo d)
  rw [Nat.div_mul_cancel hd] at hh
  omega

private theorem gcd_one {x c : ℕ} (hc : c ≠ 0)
    (h : ∀ p ∈ c.primeFactorsList, ¬ p ∣ x) : x.gcd c = 1 := by
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  exact h p ((Nat.mem_primeFactorsList_iff_dvd hc hp).2 (hd.trans (Nat.gcd_dvd_right ..)))
    (hd.trans (Nat.gcd_dvd_left ..))

private theorem even_gcd {lo hi c m : ℕ} (hc : 2 ≤ c) (hce : c % 2 = 0)
    (hs : Safe lo hi c = true) (hl : lo < m) (hh : m ≤ hi) (hme : m % 2 = 0) :
    m.gcd (c - 1) = 1 := by
  apply gcd_one (by omega)
  intro p hp hd
  have pOdd := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (c - 1) % 2 = 1))
    (Nat.dvd_of_mem_primeFactorsList hp)
  have hmul := (Nat.coprime_two_left.mpr pOdd).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero hme) hd
  have hf := (Bool.and_eq_true_iff.mp hs).1
  have hq := of_decide_eq_true (List.all_eq_true.mp hf p hp)
  exact no_multiple hq hl hh hmul

private theorem odd_gcd {lo hi c m : ℕ} (hce : c % 2 = 0)
    (hs : Safe lo hi c = true) (hl : lo < m) (hh : m ≤ hi) (hm : 2 ≤ m)
    (hmo : m % 2 = 1) : (m - 2).gcd (c + 1) = 1 := by
  apply gcd_one (by omega)
  intro p hp hd
  have ptwo := (Nat.prime_of_mem_primeFactorsList hp).two_le
  have pOdd := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (c + 1) % 2 = 1))
    (Nat.dvd_of_mem_primeFactorsList hp)
  have hp2 := Nat.odd_iff.mp pOdd
  have hd' : p ∣ m + (p - 2) := by
    rw [show m + (p - 2) = m - 2 + p by omega]
    exact dvd_add hd (dvd_refl p)
  have hmul := (Nat.coprime_two_left.mpr pOdd).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero (by omega : (m + (p - 2)) % 2 = 0)) hd'
  have hf := (Bool.and_eq_true_iff.mp hs).2
  have hq := of_decide_eq_true (List.all_eq_true.mp hf p hp)
  exact no_multiple hq (by omega) (by omega) hmul

private def advance (m v : ℕ) : ℕ :=
  v + (if m % 2 = 0 then m else m - 2).gcd v

private theorem step_at {m : ℕ} (hm : 2 ≤ m) : a m = advance m (a (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [OMA.R_OeisA166944_conjecture_R1_H2_R1.step]
  rfl

private theorem advance_unit {lo hi c m : ℕ} (hc : 2 ≤ c) (hce : c % 2 = 0)
    (hs : Safe lo hi c = true) (hl : lo < m) (hh : m ≤ hi) (hm : 2 ≤ m) :
    advance m (m - 1 + c) = m + c := by
  unfold advance
  by_cases he : m % 2 = 0
  · rw [if_pos he, show m - 1 + c = m + (c - 1) by omega, Nat.gcd_self_add_right,
      even_gcd hc hce hs hl hh he]
    omega
  · rw [if_neg he, show m - 1 + c = m - 2 + (c + 1) by omega,
      Nat.gcd_self_add_right, odd_gcd hce hs hl hh hm (by omega)]
    omega

private theorem unit_gap {lo hi c : ℕ} (hn : 2 ≤ lo) (hc : 2 ≤ c) (hce : c % 2 = 0)
    (hs : Safe lo hi c = true) (hstart : a lo = lo + c) :
    ∀ m, lo ≤ m → m ≤ hi → a m = m + c := by
  have key (t : ℕ) : lo + t ≤ hi → a (lo + t) = lo + t + c := by
    induction t with
    | zero => simpa using (fun _ : lo ≤ hi => hstart)
    | succ t ih =>
      intro h
      rw [step_at (show 2 ≤ lo + (t + 1) by omega),
        show lo + (t + 1) - 1 = lo + t by omega, ih (by omega)]
      exact advance_unit hc hce hs (by omega) h (by omega)
  intro m h₁ h₂
  simpa only [Nat.add_sub_of_le h₁] using key (m - lo) (by omega)

private def Covers (n v : ℕ) (rs : List ℕ) : Prop :=
  2 ≤ n ∧ n + 2 ≤ v ∧ a n = v ∧ ∀ r, r ∈ rs ↔ r + 1 ≤ n ∧ Aligned r

private def addGap (lo hi c : ℕ) (rs : List ℕ) : List ℕ :=
  if lo < c + 2 ∧ c + 2 ≤ hi ∧ c % 2 = 0 then (c + 1) :: rs else rs

private def addPoint (n v : ℕ) (rs : List ℕ) : List ℕ :=
  if n % 2 = 0 ∧ v = 2 * (n - 1) then (n - 1) :: rs else rs

private theorem gap_covers {lo hi v : ℕ} {rs : List ℕ} (h : Covers lo v rs)
    (hle : lo ≤ hi) (hs : Safe lo hi (v - lo) = true) :
    Covers hi (hi + (v - lo)) (addGap lo hi (v - lo) rs) := by
  obtain ⟨hlo, hv, ha, hrs⟩ := h
  let c := v - lo
  have hce : c % 2 = 0 := by
    have he := OMA.R_OeisA166944_conjecture_R1_H2_R1.parity (lo - 2)
    rw [show lo - 2 + 2 = lo by omega, ha] at he
    dsimp [c]
    omega
  have hrun := unit_gap hlo (show 2 ≤ c by dsimp [c]; omega) hce hs
    (show a lo = lo + c by rw [ha]; dsimp [c]; omega)
  refine ⟨by omega, by omega, hrun hi hle (Nat.le_refl _), ?_⟩
  intro r
  have hsegment (h₁ : lo < r + 1) (h₂ : r + 1 ≤ hi) : Aligned r ↔ r = c + 1 := by
    rw [Aligned, hrun (r + 1) (by omega) h₂]
    omega
  change r ∈ addGap lo hi c rs ↔ r + 1 ≤ hi ∧ Aligned r
  unfold addGap
  split
  · rename_i hnew
    rw [List.mem_cons, hrs]
    constructor
    · rintro (rfl | ⟨h₁, h₂⟩)
      · exact ⟨hnew.2.1, (hsegment hnew.1 hnew.2.1).2 rfl⟩
      · exact ⟨h₁.trans hle, h₂⟩
    · rintro ⟨h₁, h₂⟩
      by_cases h₃ : r + 1 ≤ lo
      · exact Or.inr ⟨h₃, h₂⟩
      · exact Or.inl ((hsegment (by omega) h₁).1 h₂)
  · rename_i hnew
    rw [hrs]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.trans hle, h₂⟩
    · rintro ⟨h₁, h₂⟩
      by_cases h₃ : r + 1 ≤ lo
      · exact ⟨h₃, h₂⟩
      · have hr := (hsegment (by omega) h₁).1 h₂
        exact False.elim (hnew (by omega))

private theorem point_covers {n v : ℕ} {rs : List ℕ} (h : Covers n v rs) :
    Covers (n + 1) (advance (n + 1) v) (addPoint (n + 1) (advance (n + 1) v) rs) := by
  obtain ⟨hn, hv, ha, hrs⟩ := h
  have hstep : a (n + 1) = advance (n + 1) v := by
    rw [step_at (show 2 ≤ n + 1 by omega), Nat.add_sub_cancel, ha]
  have hpos : 0 < (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd v :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have ht : Aligned n ↔ (n + 1) % 2 = 0 ∧ advance (n + 1) v = 2 * n := by
    rw [Aligned, hstep]
    omega
  refine ⟨by omega, by unfold advance; omega, hstep, ?_⟩
  intro r
  unfold addPoint
  simp only [Nat.add_sub_cancel]
  split
  · rename_i hnew
    rw [List.mem_cons, hrs]
    constructor
    · rintro (rfl | ⟨h₁, h₂⟩)
      · exact ⟨by omega, ht.2 hnew⟩
      · exact ⟨by omega, h₂⟩
    · rintro ⟨h₁, h₂⟩
      by_cases he : r = n
      · exact Or.inl he
      · exact Or.inr ⟨by omega, h₂⟩
  · rename_i hnew
    rw [hrs]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by omega, h₂⟩
    · rintro ⟨h₁, h₂⟩
      by_cases he : r = n
      · subst r
        exact False.elim (hnew (ht.1 h₂))
      · exact ⟨by omega, h₂⟩

private def scan (n v : ℕ) (rs : List ℕ) : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => some (n, v, rs)
  | j :: js =>
    let c := v - n
    if n < j ∧ Safe n (j - 1) c = true then
      let y := advance j (j - 1 + c)
      scan j y (addPoint j y (addGap n (j - 1) c rs)) js
    else none

private theorem scan_sound {js : List ℕ} {n v k w : ℕ} {rs ss : List ℕ}
    (h : Covers n v rs) (he : scan n v rs js = some (k, w, ss)) : Covers k w ss := by
  induction js generalizing n v rs with
  | nil =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    exact h
  | cons j js ih =>
    rw [scan] at he
    split at he
    · rename_i hs
      have hg := gap_covers h (show n ≤ j - 1 by omega) hs.2
      have hp := point_covers hg
      rw [show j - 1 + 1 = j by omega] at hp
      exact ih hp he
    · contradiction

private theorem start_covers : Covers 2 4 [] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro r
  simp only [List.not_mem_nil, false_iff]
  rintro ⟨hr, ha⟩
  have he : r = 0 ∨ r = 1 := by omega
  rcases he with rfl | rfl <;> unfold Aligned at ha <;> exact absurd ha (by decide)

/- Index 12000001 is the endpoint. Every other entry is a nonunit update. -/
private def checkpoints : List ℕ := [
  5, 6, 9, 15, 17, 18, 20, 24, 45,
  47, 48, 51, 60, 66, 79, 141, 150, 156,
  315, 317, 318, 340, 342, 343, 348, 663, 1323,
  1326, 1339, 2661, 2667, 2674, 2675, 2676, 2680, 2682,
  2705, 2706, 2710, 2711, 2712, 5421, 5430, 5436, 5441,
  5455, 5460, 5466, 5474, 5491, 5496, 10893, 10904, 10908,
  10910, 10914, 10983, 10990, 10991, 10992, 11007, 11013, 11041,
  22041, 22050, 22066, 22068, 22294, 22297, 22302, 22307, 22308,
  22321, 22326, 22357, 22362, 22386, 44385, 44387, 44388, 44390,
  44394, 44396, 44400, 44403, 88803, 88808, 88810, 88811, 88812,
  88817, 88818, 88826, 88830, 88849, 88854, 88868, 88877, 88878,
  89050, 89052, 89076, 177843, 177861, 177870, 177876, 355725, 355727,
  355728, 355747, 355796, 355800, 355807, 355810, 355811, 355812, 355817,
  355818, 355861, 355866, 355887, 355894, 355897, 355902, 355903, 355910,
  355913, 355914, 355948, 355950, 355964, 356024, 356028, 356044, 356048,
  356241, 356250, 356267, 356268, 356624, 356628, 356631, 356640, 356646,
  356857, 356862, 356873, 356874, 356883, 356890, 356892, 356902, 356918,
  356922, 356930, 356934, 357004, 357006, 357007, 357011, 357016, 357021,
  357038, 357042, 713835, 713837, 713838, 713841, 713849, 713850, 713857,
  713862, 713868, 713870, 713874, 713888, 1427751, 1427760, 1427766, 1427769,
  1427776, 1427934, 1427944, 1427945, 1427946, 1427950, 1427952, 1427960, 1427964,
  1427967, 1428085, 1428090, 1428096, 1428097, 1428102, 1428112, 1428117, 1428120,
  1428130, 1428131, 1428132, 1428135, 1428137, 1428138, 1428140, 1428144, 1428672,
  1428677, 1428678, 1428680, 1428684, 1428699, 1428709, 1428745, 1428750, 1429314,
  1429473, 1429481, 1429482, 1429512, 1429517, 1429518, 1429521, 1429530, 1429536,
  1429549, 1429552, 1429553, 1429554, 1429573, 1429578, 1430854, 1430856, 1430857,
  1430858, 1430862, 1430876, 1430877, 1430879, 1430880, 1430890, 1430892, 1430928,
  1430930, 1430934, 1430940, 1430983, 1431003, 1431006, 2860773, 2860783, 2860790,
  2860794, 2860814, 2860818, 2860827, 2860830, 2860840, 2860844, 2860848, 2860850,
  2860854, 2860866, 2860903, 2860907, 2860913, 2860914, 2860920, 2860926, 2860927,
  2860930, 2860932, 2860940, 2860944, 2860946, 2860950, 2860957, 2860962, 2860994,
  2860998, 2861003, 2861004, 2861007, 2861041, 2861046, 2861075, 2861076, 2861078,
  2861080, 2861081, 2861082, 2861087, 2861088, 2861091, 2861100, 2861110, 2861120,
  2861124, 2861133, 2861134, 2861136, 2861140, 2861142, 2861152, 2861155, 2861160,
  2861166, 2862610, 2862612, 2862618, 2862622, 2862624, 2862630, 2862631, 2862636,
  2862672, 2862678, 2862693, 2862730, 2863565, 2863567, 2863578, 2863599, 2863602,
  2863614, 2863686, 2863692, 2863695, 2863697, 2863698, 2863707, 2863742, 2863746,
  2863750, 2863751, 5725455, 5725457, 5725458, 5725460, 5725464, 5725469, 5725470,
  5725477, 5725481, 5725482, 5725496, 5725497, 5725500, 5725510, 5725520, 5725524,
  5725529, 5725530, 5725576, 5725590, 5725619, 5725620, 5725641, 5725650, 5727376,
  5727378, 5727570, 5728718, 5728720, 5728721, 5728722, 5728727, 5728728, 5728764,
  5730952, 5730960, 5730966, 5730970, 5730972, 5731025, 5731035, 5731040, 5731044,
  5731057, 5731062, 5731067, 5731068, 5731076, 5731184, 5731262, 5731266, 5731267,
  5731272, 5731280, 5731284, 5731316, 5731317, 5731319, 5731320, 5731334, 5731352,
  5731356, 5731360, 5731362, 5731371, 5731380, 5731386, 5731404, 5731409, 5731410,
  5731417, 5731418, 5731422, 5731430, 5731434, 5731437, 5731567, 5731572, 5731577,
  5731578, 5731580, 5731584, 5731774, 5731776, 5731793, 5731794, 5731797, 5731800,
  5731805, 5731810, 5731812, 5732763, 5732782, 5732784, 5732790, 5732796, 5732897,
  5732898, 5732907, 5732910, 5732914, 5732916, 5732929, 11461143, 11461246, 11461247,
  11461248, 11461250, 11461254, 11461268, 11461357, 11461361, 11461366, 11461568, 11461608,
  11461610, 11461613, 11461614, 11461617, 11461619, 11461620, 11461636, 11461638, 11461647,
  11461650, 11461740, 11461753, 11461760, 11461764, 11463115, 11463120, 11463125, 11463190,
  11463221, 11463222, 11463244, 11464811, 11464849, 11464851, 11464854, 11464877, 11464881,
  11464882, 11464883, 11464884, 11464894, 11464982, 11464986, 11464990, 11464992, 11465358,
  11465365, 11465367, 11465368, 11465369, 11465370, 11465381, 11465412, 11465413, 11465418,
  11465427, 11465430, 11465431, 11465436, 11465479, 11465583, 11465586, 11465592, 11465599,
  11465747, 11465762, 11465766, 11465778, 11465805, 11465807, 11465813, 11465814, 11465870,
  11465874, 11465875, 11465885, 11465888, 11465890, 11465892, 11465897, 11465900, 11465904,
  11465941, 11465953, 11465973, 11465976, 11466057, 11466060, 11466078, 11466080, 11466083,
  11466084, 11466104, 11466114, 11466120, 11466121, 11466127, 11466132, 11466225, 11466228,
  11466233, 11466246, 11466252, 11466265, 11466266, 11466395, 11466397, 11466402, 11466548,
  11466550, 11466552, 11466572, 11466577, 11466582, 11466589, 11466594, 11466597, 11466719,
  11466724, 11466730, 11466732, 11466800, 11466804, 11466810, 11466816, 11466821, 11466840,
  11466847, 11466852, 11466863, 11466870, 11466876, 11466897, 11466900, 11466933, 11466941,
  11466942, 11467074, 11467091, 11467095, 11467098, 11467146, 11467154, 11467157, 11467160,
  11467161, 11467163, 11467164, 11467167, 11467170, 11467176, 11467192, 11467194, 11467196,
  11467238, 11467240, 11467242, 11467247, 11467248, 11467318, 11467320, 11467326, 11467337,
  11467338, 11467347, 11467350, 11467354, 11467356, 11467357, 11467358, 11467876, 11467880,
  11467884, 11467894, 11467896, 11467899, 11467900, 11467902, 11467908, 11467913, 11467920,
  11467926, 11467930, 11467932, 11467941, 11467944, 11467962, 11467968, 11467984, 11467986,
  11468540, 11468574, 11468580, 11468613, 11468616, 11468653, 11468658, 11468669, 11468687,
  11468690, 11468694, 11468702, 11468710, 11468712, 12000001]

private def records : List ℕ :=
  [11461141, 5725453, 2860771, 1427749, 713833, 355723, 177841, 88801, 44383,
    22039, 10891, 5419, 2659, 1321, 661, 313, 139, 43, 13, 7, 3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem certificate : scan 2 4 [] checkpoints = some (12000001, 34933441, records) := by
  decide +kernel

private def ratioCheck (r : ℕ) : Bool :=
  if 100000 < r then records.any (fun p => decide (p < r ∧ 5 * r + 6 * r.sqrt + 25 ≤ 13 * p))
  else true

private theorem ratios : records.all ratioCheck = true := by decide +kernel

/-- The ratio inequality on the finite interval checked by the sparse certificate. -/
def H1 : Prop := ∀ r : ℕ, 100000 < r → r ≤ 12000000 → r % 2 = 1 → a (r + 1) = 2 * r →
  ∃ p, p < r ∧ p % 2 = 1 ∧ a (p + 1) = 2 * p ∧ 5 * r + 6 * r.sqrt + 25 ≤ 13 * p

/-- The ratio inequality for all remaining aligned indices. -/
def H2 : Prop := ∀ r : ℕ, 12000000 < r → r % 2 = 1 → a (r + 1) = 2 * r →
  ∃ p, p < r ∧ p % 2 = 1 ∧ a (p + 1) = 2 * p ∧ 5 * r + 6 * r.sqrt + 25 ≤ 13 * p

theorem H1_holds : H1 := by
  intro r hlo hhi ho he
  have hr := (scan_sound start_covers certificate).2.2.2
  have hmem := (hr r).2 ⟨by omega, ho, he⟩
  have hcheck := List.all_eq_true.mp ratios r hmem
  simp only [ratioCheck, if_pos hlo] at hcheck
  obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp hcheck
  obtain ⟨hl, hh⟩ := of_decide_eq_true hp'
  have ha := ((hr p).1 hp).2
  exact ⟨p, hl, ha.1, ha.2, hh⟩

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R1_H2_R1.H2 := by
  intro hfinite htail r hlo ho he
  rcases le_or_gt r 12000000 with hhi | hhi
  · exact hfinite r hlo hhi ho he
  · exact htail r hhi ho he

end OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1
