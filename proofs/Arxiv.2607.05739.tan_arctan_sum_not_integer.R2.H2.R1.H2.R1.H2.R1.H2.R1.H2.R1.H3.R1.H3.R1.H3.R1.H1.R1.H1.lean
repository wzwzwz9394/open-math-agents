import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

open OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
open Arxiv.«2607.05739» Finset Filter
open scoped Topology


private def S : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 142
private def piLo : ℕ := 31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870066063155881748815209209628292540917153643678925903600113305305488204665213841469519415116094330572703657595919530921861173819326117931051185480744623799627495673518857527248912279381830119491298336733624406566430860213949463952247371907021798609437027705392171762931767523846748184676694051320005681271452635608277857713427577896091736371787214684409012249534301465495853710507922796892589235420199561121290219608640344181598136292968
private def piHi : ℕ := 31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870066063155881748815209209628292540917153643678925903600113305305488204665213841469519415116094330572703657595919530921861173819326117931051185480744623799627495673518857527248912279381830119491298336733624406566430860213949463952247371907021798609437027705392171762931767523846748184676694051320005681271452635608277857713427577896091736371787214684409012249534301465495853710507922796892589235420199561121290219608640344181598136302344

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  have h' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h
  linarith

-- Section 1: Pure-integer alternating arctan series and pi enclosure

private def evalAtan (k pairs : ℕ) : ℤ × ℤ :=
  let k2 := k * k
  let u0 := S / k
  match (Nat.rec (u0, u0 + 1, 0, 0, 0, 0) (fun n acc =>
    let d0 := 4 * n + 1
    let d1 := 4 * n + 3
    let ul1 := acc.1 / k2
    let uh1 := acc.2.1 / k2 + 1
    (ul1 / k2, uh1 / k2 + 1, acc.2.2.1 + acc.1 / d0, acc.2.2.2.1 + acc.2.1 / d0 + 1,
      acc.2.2.2.2.1 + ul1 / d1, acc.2.2.2.2.2 + uh1 / d1 + 1)) pairs : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) with
  | (_, uh, evl, evh, odl, odh) =>
    let last := uh / (4 * pairs + 1) + 1
    ((evl : ℤ) - (odh : ℤ), (evh : ℤ) - (odl : ℤ) + (last : ℤ))

private lemma evalAtan_spec (k pairs : ℕ) (hk : 2 ≤ k) :
    ((evalAtan k pairs).1 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (k : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (k : ℝ)) ≤ ((evalAtan k pairs).2 : ℝ) := by
  let k2 := k * k
  let u0 := S / k
  let step : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := Nat.rec (u0, u0 + 1, 0, 0, 0, 0) (fun n acc =>
    let d0 := 4 * n + 1
    let d1 := 4 * n + 3
    let ul1 := acc.1 / k2
    let uh1 := acc.2.1 / k2 + 1
    (ul1 / k2, uh1 / k2 + 1, acc.2.2.1 + acc.1 / d0, acc.2.2.2.1 + acc.2.1 / d0 + 1,
      acc.2.2.2.2.1 + ul1 / d1, acc.2.2.2.2.2 + uh1 / d1 + 1))
  let x : ℝ := 1 / (k : ℝ)
  have hk_pos : 0 < k := by omega
  have hk2_pos : 0 < k2 := Nat.mul_pos hk_pos hk_pos
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk1
  have hx2 : x ^ 2 = 1 / ((k2 : ℕ) : ℝ) := by
    dsimp only [x, k2]; push_cast; ring
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  have hspec (n : ℕ) :
      ((step n).1 : ℝ) ≤ (S : ℝ) * x ^ (4 * n + 1) ∧
      (S : ℝ) * x ^ (4 * n + 1) ≤ ((step n).2.1 : ℝ) ∧
      ((step n).2.2.1 : ℝ) ≤ ∑ i ∈ range n, (S : ℝ) * f (2 * i) ∧
      ∑ i ∈ range n, (S : ℝ) * f (2 * i) ≤ ((step n).2.2.2.1 : ℝ) ∧
      ((step n).2.2.2.2.1 : ℝ) ≤ ∑ i ∈ range n, (S : ℝ) * f (2 * i + 1) ∧
      ∑ i ∈ range n, (S : ℝ) * f (2 * i + 1) ≤ ((step n).2.2.2.2.2 : ℝ) := by
    induction n with
    | zero =>
      change ((u0 : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (4 * 0 + 1) ∧
        (S : ℝ) * x ^ (4 * 0 + 1) ≤ ((u0 + 1 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * f (2 * i) ∧
        ∑ i ∈ range 0, (S : ℝ) * f (2 * i) ≤ ((0 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * f (2 * i + 1) ∧
        ∑ i ∈ range 0, (S : ℝ) * f (2 * i + 1) ≤ ((0 : ℕ) : ℝ)
      simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, zero_add, pow_one, le_refl,
        and_true]
      constructor
      · simpa only [u0, x, mul_one_div] using nat_div_le_real S k hk_pos
      · simpa only [u0, x, mul_one_div, Nat.cast_add, Nat.cast_one] using
          real_div_le_nat_div_add_one S k hk_pos
    | succ n ih =>
      obtain ⟨hul, huh, hevl, hevh, hodl, hodh⟩ := ih
      set st := step n
      have hpow1 : x ^ (4 * n + 3) = x ^ (4 * n + 1) * x ^ 2 := by ring
      have hpow2 : x ^ (4 * (n + 1) + 1) = x ^ (4 * n + 3) * x ^ 2 := by ring
      have hul1 : ((st.1 / k2 : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (4 * n + 3) := by
        calc ((st.1 / k2 : ℕ) : ℝ) ≤ (st.1 : ℝ) / (k2 : ℝ) := nat_div_le_real st.1 k2 hk2_pos
          _ = (st.1 : ℝ) * x ^ 2 := by rw [hx2, mul_one_div]
          _ ≤ ((S : ℝ) * x ^ (4 * n + 1)) * x ^ 2 := mul_le_mul_of_nonneg_right hul (sq_nonneg x)
          _ = (S : ℝ) * x ^ (4 * n + 3) := by rw [hpow1, mul_assoc]
      have huh1 : (S : ℝ) * x ^ (4 * n + 3) ≤ ((st.2.1 / k2 + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (4 * n + 3) = ((S : ℝ) * x ^ (4 * n + 1)) * x ^ 2 := by rw [hpow1, mul_assoc]
          _ ≤ (st.2.1 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right huh (sq_nonneg x)
          _ = (st.2.1 : ℝ) / (k2 : ℝ) := by rw [hx2, mul_one_div]
          _ ≤ ((st.2.1 / k2 : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one st.2.1 k2 hk2_pos
          _ = ((st.2.1 / k2 + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hul2 : (((st.1 / k2) / k2 : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (4 * (n + 1) + 1) := by
        calc (((st.1 / k2) / k2 : ℕ) : ℝ) ≤ ((st.1 / k2 : ℕ) : ℝ) / (k2 : ℝ) := nat_div_le_real _ k2 hk2_pos
          _ = ((st.1 / k2 : ℕ) : ℝ) * x ^ 2 := by rw [hx2, mul_one_div]
          _ ≤ ((S : ℝ) * x ^ (4 * n + 3)) * x ^ 2 := mul_le_mul_of_nonneg_right hul1 (sq_nonneg x)
          _ = (S : ℝ) * x ^ (4 * (n + 1) + 1) := by rw [hpow2, mul_assoc]
      have huh2 : (S : ℝ) * x ^ (4 * (n + 1) + 1) ≤ (((st.2.1 / k2 + 1) / k2 + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (4 * (n + 1) + 1) = ((S : ℝ) * x ^ (4 * n + 3)) * x ^ 2 := by rw [hpow2, mul_assoc]
          _ ≤ ((st.2.1 / k2 + 1 : ℕ) : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right huh1 (sq_nonneg x)
          _ = ((st.2.1 / k2 + 1 : ℕ) : ℝ) / (k2 : ℝ) := by rw [hx2, mul_one_div]
          _ ≤ (((st.2.1 / k2 + 1) / k2 : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ k2 hk2_pos
          _ = (((st.2.1 / k2 + 1) / k2 + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hd0 : 0 < 4 * n + 1 := by omega
      have hd1 : 0 < 4 * n + 3 := by omega
      have hfev : (S : ℝ) * f (2 * n) = ((S : ℝ) * x ^ (4 * n + 1)) / ((4 * n + 1 : ℕ) : ℝ) := by
        dsimp only [f]; rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega, mul_div_assoc]
      have hfod : (S : ℝ) * f (2 * n + 1) = ((S : ℝ) * x ^ (4 * n + 3)) / ((4 * n + 3 : ℕ) : ℝ) := by
        dsimp only [f]; rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega, mul_div_assoc]
      have ht0l : ((st.1 / (4 * n + 1) : ℕ) : ℝ) ≤ (S : ℝ) * f (2 * n) := by
        rw [hfev]
        exact (nat_div_le_real _ _ hd0).trans (div_le_div_of_nonneg_right hul (by positivity))
      have ht0h : (S : ℝ) * f (2 * n) ≤ ((st.2.1 / (4 * n + 1) + 1 : ℕ) : ℝ) := by
        rw [hfev]
        exact (div_le_div_of_nonneg_right huh (by positivity)).trans
          ((real_div_le_nat_div_add_one _ _ hd0).trans_eq (by push_cast; rfl))
      have ht1l : (((st.1 / k2) / (4 * n + 3) : ℕ) : ℝ) ≤ (S : ℝ) * f (2 * n + 1) := by
        rw [hfod]
        exact (nat_div_le_real _ _ hd1).trans (div_le_div_of_nonneg_right hul1 (by positivity))
      have ht1h : (S : ℝ) * f (2 * n + 1) ≤ (((st.2.1 / k2 + 1) / (4 * n + 3) + 1 : ℕ) : ℝ) := by
        rw [hfod]
        exact (div_le_div_of_nonneg_right huh1 (by positivity)).trans
          ((real_div_le_nat_div_add_one _ _ hd1).trans_eq (by push_cast; rfl))
      refine ⟨hul2, huh2, ?_, ?_, ?_, ?_⟩
      · change ((st.2.2.1 + st.1 / (4 * n + 1) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add, sum_range_succ]; exact add_le_add hevl ht0l
      · change _ ≤ ((st.2.2.2.1 + st.2.1 / (4 * n + 1) + 1 : ℕ) : ℝ)
        rw [sum_range_succ]
        exact (add_le_add hevh ht0h).trans_eq (by push_cast; ring)
      · change ((st.2.2.2.2.1 + (st.1 / k2) / (4 * n + 3) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add, sum_range_succ]; exact add_le_add hodl ht1l
      · change _ ≤ ((st.2.2.2.2.2 + (st.2.1 / k2 + 1) / (4 * n + 3) + 1 : ℕ) : ℝ)
        rw [sum_range_succ]
        exact (add_le_add hodh ht1h).trans_eq (by push_cast; ring)
  have ha : Antitone f := by
    intro i j hij; dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  have hlo := ha.alternating_series_le_tendsto hconv pairs
  have hhi := ha.tendsto_le_alternating_series hconv pairs
  have hpair (n : ℕ) : ∑ i ∈ range (2 * n), (-1) ^ i * f i =
      (∑ i ∈ range n, f (2 * i)) - (∑ i ∈ range n, f (2 * i + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      simp [pow_mul, pow_succ]; ring
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  obtain ⟨_, huh, hevl, hevh, hodl, hodh⟩ := hspec pairs
  have hlast : (S : ℝ) * f (2 * pairs) ≤ (((step pairs).2.1 / (4 * pairs + 1) + 1 : ℕ) : ℝ) := by
    have hf : (S : ℝ) * f (2 * pairs) = ((S : ℝ) * x ^ (4 * pairs + 1)) / ((4 * pairs + 1 : ℕ) : ℝ) := by
      dsimp only [f]; rw [show 2 * (2 * pairs) + 1 = 4 * pairs + 1 by omega, mul_div_assoc]
    rw [hf]
    exact (div_le_div_of_nonneg_right huh (by positivity)).trans
      ((real_div_le_nat_div_add_one _ _ (by omega)).trans_eq (by push_cast; rfl))
  have hlo' : (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - ∑ i ∈ range pairs, f (2 * i + 1)) ≤
      (S : ℝ) * Real.arctan x := by
    rw [← hpair]; exact mul_le_mul_of_nonneg_left hlo hSpos
  have hhi' : (S : ℝ) * Real.arctan x ≤
      (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs)) := by
    have hsum : ∑ i ∈ range (2 * pairs + 1), (-1) ^ i * f i =
        (∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs) := by
      rw [sum_range_succ, hpair]; simp [pow_mul]
    rw [← hsum]; exact mul_le_mul_of_nonneg_left hhi hSpos
  rw [mul_sub, mul_sum, mul_sum] at hlo'
  rw [mul_add, mul_sub, mul_sum, mul_sum] at hhi'
  rcases hst : step pairs with ⟨ul, uh, evl, evh, odl, odh⟩
  rw [hst] at hlast hevl hevh hodl hodh
  have heval : evalAtan k pairs =
      ((evl : ℤ) - (odh : ℤ), (evh : ℤ) - (odl : ℤ) + ((uh / (4 * pairs + 1) + 1 : ℕ) : ℤ)) := by
    unfold evalAtan
    change (match step pairs with
      | (_, uh, evl, evh, odl, odh) =>
        let last := uh / (4 * pairs + 1) + 1
        ((evl : ℤ) - (odh : ℤ), (evh : ℤ) - (odl : ℤ) + (last : ℤ))) = _
    rw [hst]
  rw [heval]
  dsimp only
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  exact ⟨(sub_le_sub hevl hodh).trans hlo', hhi'.trans (add_le_add (sub_le_sub hevh hodl) hlast)⟩


private def a5Lo : ℤ := 1973955598498807583700497651947902934475851037878521015176889402410339699782437857326978280372880441126281180736913601044564798867942393557475654952163032700522107470015645015560061286185526633257318692806643896806189528405825931124251613297313993397113233537821796084176648310525473039665725650488878155309384290579311695934192851806364919697519401708560949527368673738508400812367856158009329822514023246675549211026704574378815474839079978985020075223696837961392278354193255722328413846477441352909705465122438302697560518377574220877835853152464749330914587633823112490332030126805100670223312575050942448460267162254894079226140467995062365969282873058287872053603034570766066681374312566267431408992605741703545394046813622411076807823
private def a5Hi : ℤ := 1973955598498807583700497651947902934475851037878521015176889402410339699782437857326978280372880441126281180736913601044564798867942393557475654952163032700522107470015645015560061286185526633257318692806643896806189528405825931124251613297313993397113233537821796084176648310525473039665725650488878155309384290579311695934192851806364919697519401708560949527368673738508400812367856158009329822514023246675549211026704574378815474839079978985020075223696837961392278354193255722328413846477441352909705465122438302697560518377574220877835853152464749330914587633823112490332030126805100670223312575050942448460267162254894079226140467995062365969282873058287872053603034570766066681374312566267431408992605741703545394046813622411076808367
private def a239Lo : ℤ := 41840760020747238645382149592854527410480653076319508270196128871817783414228932737826058136229094549754506664448637560524583947893118650589221288330928008462719623307733759476346033184734145703319860154548148059924498302114603912539495276077968815588812733978533465180457425481358674644751979102328309770020646528276346532969104818386543560789195914512322209446368627661552083167964264657465511032510343526282445126935567049968444524790433177283930708631401938695195037058641077085585540452235538814237677083651569182527020022930895449500435854409344964401424187249509228386239545533356511719737470202349475977909746950111888547667397957315370930327821130898425830836771909100839098516551041922416780920532686491626674027168444244773157882
private def a239Hi : ℤ := 41840760020747238645382149592854527410480653076319508270196128871817783414228932737826058136229094549754506664448637560524583947893118650589221288330928008462719623307733759476346033184734145703319860154548148059924498302114603912539495276077968815588812733978533465180457425481358674644751979102328309770020646528276346532969104818386543560789195914512322209446368627661552083167964264657465511032510343526282445126935567049968444524790433177283930708631401938695195037058641077085585540452235538814237677083651569182527020022930895449500435854409344964401424187249509228386239545533356511719737470202349475977909746950111888547667397957315370930327821130898425830836771909100839098516551041922416780920532686491626674027168444244773158050

private theorem evalAtan_5 : evalAtan 5 270 = (a5Lo, a5Hi) := by
  dsimp -iota only [evalAtan, a5Lo, a5Hi, S]; decide +kernel

private theorem evalAtan_239 : evalAtan 239 80 = (a239Lo, a239Hi) := by
  dsimp -iota only [evalAtan, a239Lo, a239Hi, S]; decide +kernel

theorem pi_bounds :
    (piLo : ℝ) ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ (piHi : ℝ) := by
  have h5 := evalAtan_spec 5 270 (by decide)
  have h239 := evalAtan_spec 239 80 (by decide)
  rw [evalAtan_5] at h5
  rw [evalAtan_239] at h239
  dsimp only at h5 h239
  have hmach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi : (S : ℝ) * Real.pi =
      16 * ((S : ℝ) * Real.arctan (1 / (5 : ℝ))) - 4 * ((S : ℝ) * Real.arctan (1 / (239 : ℝ))) := by
    have h1 : (5 : ℝ)⁻¹ = 1 / (5 : ℝ) := by ring
    have h2 : (239 : ℝ)⁻¹ = 1 / (239 : ℝ) := by ring
    rw [h1, h2] at hmach
    linarith [congrArg (fun z : ℝ => 4 * (S : ℝ) * z) hmach]
  have hloZ : (piLo : ℤ) ≤ 16 * a5Lo - 4 * a239Hi := by
    dsimp only [piLo, a5Lo, a239Hi]; decide +kernel
  have hhiZ : 16 * a5Hi - 4 * a239Lo ≤ (piHi : ℤ) := by
    dsimp only [piHi, a5Hi, a239Lo]; decide +kernel
  have hloR : (piLo : ℝ) ≤ 16 * (a5Lo : ℝ) - 4 * (a239Hi : ℝ) := by exact_mod_cast hloZ
  have hhiR : 16 * (a5Hi : ℝ) - 4 * (a239Lo : ℝ) ≤ (piHi : ℝ) := by exact_mod_cast hhiZ
  rw [hpi]
  constructor <;> linarith only [h5.1, h5.2, h239.1, h239.2, hloR, hhiR]



end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1.pi_bounds
