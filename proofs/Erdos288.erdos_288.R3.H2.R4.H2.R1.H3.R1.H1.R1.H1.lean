import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1

-- Credit: @damred
-- In each interval choose a common multiple L of 1,...,b and a product
-- P of admissible primes. Write L = y*z. The given congruences fix y
-- modulo P^2, and multiplying them by z fixes z modulo P. Since
-- L < 121 P^3, one of these two residue classes needs only 11 trials.

namespace SingletonDivisor

private def product : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * product ps

private def valid (lo hi L R S : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    decide (p.Prime ∧ 3*hi < 5*p ∧ p ≤ lo ∧
        p.Coprime (product ps) ∧ (p^2).Coprime ((product ps)^2) ∧
        p^2 ∣ p + R ∧ p^2 ∣ p*S + L) && valid lo hi L R S ps

private theorem combine {lo hi L R S y z : ℕ} (ps : List ℕ)
    (hz : L = y * z) (v : valid lo hi L R S ps = true)
    (hp : ∀ p : ℕ, p.Prime → 3*hi < 5*p → p ≤ lo → p^2 ∣ p + y) :
    y ≡ R [MOD (product ps)^2] ∧ z ≡ S [MOD product ps] := by
  induction ps with
  | nil =>
    change y % 1 = R % 1 ∧ z % 1 = S % 1
    omega
  | cons p ps ih =>
    rw [valid] at v
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨hpr, hhi, hlo, hco, hsq, hR, hS⟩ := of_decide_eq_true head
    obtain ⟨iy, iz⟩ := ih tail
    have h := hp p hpr hhi hlo
    have hy : y ≡ R [MOD p^2] :=
      Nat.ModEq.add_left_cancel' p (h.modEq_zero_nat.trans hR.modEq_zero_nat.symm)
    have h' : p^2 ∣ p*z + L := by
      rw [hz, ← Nat.add_mul]
      exact dvd_mul_of_dvd_left h z
    have hm : p*z ≡ p*S [MOD p^2] :=
      Nat.ModEq.add_right_cancel' L (h'.modEq_zero_nat.trans hS.modEq_zero_nat.symm)
    have hs : z ≡ S [MOD p] := by
      rw [Nat.ModEq, Nat.pow_two, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hm
      exact Nat.eq_of_mul_eq_mul_left hpr.pos hm
    rw [product, Nat.mul_pow]
    exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul hsq).mp ⟨hy, iy⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hs, iz⟩⟩

private theorem large {L a r m : ℕ} (ha : a ∣ L) (hr : a ≡ r [MOD m])
    (h : ∀ i : Fin 11, ¬ (r % m + m*i.val) ∣ L) : m*11 ≤ a := by
  have he : a % m + m*(a/m) = a := Nat.mod_add_div a m
  have hq : 11 ≤ a/m := by
    apply Nat.le_of_not_gt
    intro ht
    apply h ⟨a/m, ht⟩
    change (r % m + m*(a/m)) ∣ L
    rw [← (show a % m = r % m from hr), he]
    exact ha
  have := Nat.mul_le_mul_left m hq
  omega

private def cert (lo hi L R S : ℕ) (ps : List ℕ) : Prop :=
  valid lo hi L R S ps = true ∧
  (∀ i : Fin hi, i.val + 1 ∣ L) ∧
  (∀ i : Fin 11, ¬ (R % (product ps)^2 + (product ps)^2*i.val) ∣ L) ∧
  (∀ i : Fin 11, ¬ (S % product ps + product ps*i.val) ∣ L) ∧
  L < ((product ps)^2*11) * (product ps*11)

private theorem band {lo hi L R S b y : ℕ} {ps : List ℕ} (hc : cert lo hi L R S ps)
    (hy : y ∣ Nat.lcmUpto b)
    (hp : ∀ p : ℕ, p.Prime → 3*b < 5*p → p ≤ b → p ∣ y ∧ p^2 ∣ p + y)
    (hl : lo ≤ b) (hu : b ≤ hi) : False := by
  obtain ⟨v, hd, ht, ht', hb⟩ := hc
  have hL : Nat.lcmUpto b ∣ L := by
    apply Finset.lcm_dvd
    intro i hi'
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi'
    have h := hd ⟨i-1, by omega⟩
    change i - 1 + 1 ∣ L at h
    rw [Nat.sub_add_cancel h1] at h
    exact h
  have hyl := Nat.dvd_trans hy hL
  obtain ⟨z, hz⟩ := hyl
  have hzl : z ∣ L := ⟨y, hz.trans (Nat.mul_comm _ _)⟩
  obtain ⟨my, mz⟩ := combine ps hz v (fun p hpr hhi hlo =>
    (hp p hpr (by omega) (by omega)).2)
  exact (Nat.not_le_of_lt hb) ((Nat.mul_le_mul (large (Nat.dvd_trans hy hL) my ht)
    (large hzl mz ht')).trans (Nat.le_of_eq hz.symm))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block50 : cert 50 52
    3099044504245996706400
    5753062265358
    2135906
    [37, 41, 43, 47] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block53 : cert 53 60
    9690712164777231700912800
    22094529051720508
    23002515
    [37, 41, 43, 47, 53] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block61 : cert 61 68
    79211881234889091923261227200
    216588241664255253345
    1075132433
    [41, 43, 47, 53, 59, 61] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block69 : cert 69 71
    5624043567677125526551547131200
    1846779125848688140
    25448444059
    [43, 47, 53, 59, 61, 67] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block72 : cert 72 78
    410555180440430163438262940577600
    1745209196374963413228
    40732949732
    [47, 53, 59, 61, 67, 71] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block79 : cert 79 88
    8076030954443701744994070304101969600
    650279893935929995450431
    230607518720
    [53, 59, 61, 67, 71, 73, 79] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block89 : cert 89 100
    69720375229712477164533808935312303556800
    104027854005136369001968826
    4676247479984
    [61, 67, 71, 73, 79, 83, 89] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block101 : cert 101 108
    77607213796072782293863037935883766647448772800
    1276778443121601093785753102342
    1391752077155554
    [67, 71, 73, 79, 83, 89, 97, 101] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block109 : cert 109 121
    10514768575588513054648621420819083891762891880353600
    90177750667229460846324418933005735
    214393871792518603
    [73, 79, 83, 89, 97, 101, 103, 107, 109] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block122 : cert 122 130
    13353756090997411579403749204440236542538872688049072000
    111829065886887036221932939659338514
    564952502607994152
    [79, 83, 89, 97, 101, 103, 107, 109, 113] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block131 : cert 131 138
    239659860565130545615559086972088925228945148132416695184000
    26405191780093047201416186562747155364586
    13181907488328022386
    [83, 89, 97, 101, 103, 107, 109, 113, 127, 131] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block139 : cert 139 150
    4963595372164418730243844250278933730416682962970482173955824000
    44953713039867451296163084421946675696957
    152587761834796775504
    [97, 101, 103, 107, 109, 113, 127, 131, 137, 139] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block151 : cert 151 166
    19180528744528005598576202949542117157359093389512019006369227289584000
    729223885598984900913553223168891329365267897
    82559138474663666048780
    [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block167 : cert 167 178
    7203880527456061926730046032397876988312400372513092634469173493103827472000
    628460659731667712954676284973688200536228942701872
    7789019617943603075263303
    [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block179 : cert 179 181
    233398525209048950364126761403658816544333459669051688264166752003070906265328000
    110512288244071964741083661802208470865636883377225360469
    525567480951131370310132896
    [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block182 : cert 182 190
    233398525209048950364126761403658816544333459669051688264166752003070906265328000
    2363124617713006259597095389205672206009414226196371
    88792802348432450736935363
    [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block191 : cert 191 198
    1694942657451890777082742546707745765991931571784709719742949858880572955078780854608000
    926746005228292841842035305921922482622593408497838289438
    15923390935620060968424136002
    [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block199 : cert 199 226
    15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000
    139769039813038005668250147658247496988437709587855706265001539
    14326949452082765044633963648415
    [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block227 : cert 227 240
    45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000
    45828531180344053621114382703302512805215895993154582168359989584427
    7473164502917896672522688670836286
    [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block241 : cert 241 262
    4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000
    38088358539674207762634306496646982500237305337626440097227918200478894923
    3648522674390165074234472650193194312
    [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block263 : cert 263 278
    22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000
    386184089089467377258164147904351714958432216253576391414227812238595370079999832471
    385706713705145312305484281360458870193954
    [167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block279 : cert 279 298
    9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
    194349894425206053011646383685984468489849458745369216549475273080754718170527243304719553
    57960441454037674047493171223159819502163807
    [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block299 : cert 299 300
    9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
    3236366148922747780711646685773576136274123097306506033819335457311638413756955450097058547788011903
    5880571012447525416726393738019114756514151274747
    [181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := by
  unfold cert
  decide +kernel

end SingletonDivisor

open SingletonDivisor

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H1_R1.H1 := by
  intro b y htop hbot _ _ hy _ hp
  by_cases hu50 : b ≤ 52
  · exact band block50 hy hp (by omega) hu50
  by_cases hu53 : b ≤ 60
  · exact band block53 hy hp (by omega) hu53
  by_cases hu61 : b ≤ 68
  · exact band block61 hy hp (by omega) hu61
  by_cases hu69 : b ≤ 71
  · exact band block69 hy hp (by omega) hu69
  by_cases hu72 : b ≤ 78
  · exact band block72 hy hp (by omega) hu72
  by_cases hu79 : b ≤ 88
  · exact band block79 hy hp (by omega) hu79
  by_cases hu89 : b ≤ 100
  · exact band block89 hy hp (by omega) hu89
  by_cases hu101 : b ≤ 108
  · exact band block101 hy hp (by omega) hu101
  by_cases hu109 : b ≤ 121
  · exact band block109 hy hp (by omega) hu109
  by_cases hu122 : b ≤ 130
  · exact band block122 hy hp (by omega) hu122
  by_cases hu131 : b ≤ 138
  · exact band block131 hy hp (by omega) hu131
  by_cases hu139 : b ≤ 150
  · exact band block139 hy hp (by omega) hu139
  by_cases hu151 : b ≤ 166
  · exact band block151 hy hp (by omega) hu151
  by_cases hu167 : b ≤ 178
  · exact band block167 hy hp (by omega) hu167
  by_cases hu179 : b ≤ 181
  · exact band block179 hy hp (by omega) hu179
  by_cases hu182 : b ≤ 190
  · exact band block182 hy hp (by omega) hu182
  by_cases hu191 : b ≤ 198
  · exact band block191 hy hp (by omega) hu191
  by_cases hu199 : b ≤ 226
  · exact band block199 hy hp (by omega) hu199
  by_cases hu227 : b ≤ 240
  · exact band block227 hy hp (by omega) hu227
  by_cases hu241 : b ≤ 262
  · exact band block241 hy hp (by omega) hu241
  by_cases hu263 : b ≤ 278
  · exact band block263 hy hp (by omega) hu263
  by_cases hu279 : b ≤ 298
  · exact band block279 hy hp (by omega) hu279
  exact band block299 hy hp (by omega) htop
