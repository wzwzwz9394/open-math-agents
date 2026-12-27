import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1

-- Credit: @damred
-- Choose L divisible by all positive integers through b, and write L = yz.
-- For a product P of primes in (2b/3, b], the conditions on y fix y modulo
-- P², and multiplying by z fixes z modulo P. Compare the two quotients.

namespace SingletonDivisor

private def product : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * product ps

private def valid (lo hi L R S : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    decide (p.Prime ∧ 2*hi < 3*p ∧ p ≤ lo ∧
        p.Coprime (product ps) ∧ (p^2).Coprime ((product ps)^2) ∧
        p^2 ∣ p + R ∧ p^2 ∣ p*S + L) && valid lo hi L R S ps

private theorem combine {lo hi L R S y z : ℕ} (ps : List ℕ)
    (hz : L = y * z) (v : valid lo hi L R S ps = true)
    (hp : ∀ p : ℕ, p.Prime → 2*hi < 3*p → p ≤ lo → p^2 ∣ p + y) :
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

-- For y = R + P² i and z = S + P j, reducing yz modulo P³
-- eliminates the product ij. A multiplier c gives a lower bound for
-- a nonnegative linear combination of i and j.
private theorem weighted {P L R S i j : ℕ}
    (h : L = (R + P^2*i)*(S + P*j)) (c : ℕ) :
    c*(L-R*S) % P^3 ≤ (c*(S*P^2) % P^3)*i + (c*(R*P) % P^3)*j := by
  have hex : L = R*S + ((S*P^2)*i+(R*P)*j+P^3*(i*j)) := by rw [h]; ring
  have hd : L-R*S = (S*P^2)*i+(R*P)*j+P^3*(i*j) := by omega
  have hm : c*(L-R*S) ≡ (c*(S*P^2) % P^3)*i + (c*(R*P) % P^3)*j [MOD P^3] := by
    rw [hd, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc c (S*P^2),
      ← Nat.mul_assoc c (R*P)]
    have hs : c*(P^3*(i*j)) ≡ 0 [MOD P^3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have h1 := (Nat.mod_modEq (c*(S*P^2)) (P^3)).symm.mul_right i
    have h2 := (Nat.mod_modEq (c*(R*P)) (P^3)).symm.mul_right j
    exact (h1.add h2).add hs |>.trans (by rw [Nat.add_zero])
  rw [show c*(L-R*S) % P^3 = _ from hm]
  exact Nat.mod_le _ _

-- A pair (u,c) rules out t ≤ i ≤ u. Indeed j ≤ K/t on this interval.
-- Each successful test raises the lower bound for i to u+1.
private def cuts (P L R S K d : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | t, [] => decide (K/d < t)
  | t, (u,c) :: cs =>
    decide ((c*(S*P^2) % P^3)*u + (c*(R*P) % P^3)*(K/t) < c*(L-R*S) % P^3) &&
      cuts P L R S K d (u+1) cs

private theorem cuts_sound {P L R S K i j d : ℕ}
    (h : L = (R + P^2*i)*(S + P*j)) (hd : 0 < d) (hj : d ≤ j)
    (hk : i*j ≤ K) (cs : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (hi : t ≤ i)
    (hc : cuts P L R S K d t cs = true) : False := by
  induction cs generalizing t with
  | nil =>
    rw [cuts] at hc
    have he : K/d < t := of_decide_eq_true hc
    have hm : i ≤ K/d := (Nat.le_div_iff_mul_le hd).mpr
      ((Nat.mul_le_mul_left i hj).trans hk)
    omega
  | cons a cs ih =>
    obtain ⟨u,c⟩ := a
    rw [cuts] at hc
    obtain ⟨hlt, hr⟩ := Bool.and_eq_true_iff.mp hc
    have hu : u+1 ≤ i := by
      apply Nat.le_of_not_gt
      intro hi'
      have hiu : i ≤ u := by omega
      have hj' : j ≤ K/t := (Nat.le_div_iff_mul_le ht).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right j hi).trans hk)
      exact (Nat.not_le_of_lt (of_decide_eq_true hlt))
        ((weighted h c).trans (Nat.add_le_add (Nat.mul_le_mul_left _ hiu)
          (Nat.mul_le_mul_left _ hj')))
    exact ih (by omega) hu hr

private theorem quotient {L a r m d : ℕ} (ha : a ∣ L) (hr : a ≡ r [MOD m])
    (h : ∀ i : Fin d, ¬ (r % m + m*i.val) ∣ L) :
    d ≤ a/m ∧ a = r % m + m*(a/m) := by
  have he : a = r % m + m*(a/m) := by
    rw [← (show a % m = r % m from hr), Nat.mod_add_div]
  refine ⟨?_, he⟩
  apply Nat.le_of_not_gt
  intro ht
  apply h ⟨a/m, ht⟩
  change (r % m + m*(a/m)) ∣ L
  rw [← he]
  exact ha

private def cert (lo hi L R S d : ℕ) (ps : List ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  valid lo hi L R S ps = true ∧
  (∀ i : Fin hi, i.val + 1 ∣ L) ∧
  (∀ i : Fin d, ¬ (R % (product ps)^2 + (product ps)^2*i.val) ∣ L) ∧
  (∀ i : Fin d, ¬ (S % product ps + product ps*i.val) ∣ L) ∧
  0 < product ps ∧ 0 < d ∧
  cuts (product ps) L (R % (product ps)^2) (S % product ps)
    (L/(product ps)^3) d d cs = true

private theorem band {lo hi L R S b y d : ℕ} {ps : List ℕ} {cs : List (ℕ × ℕ)}
    (hc : cert lo hi L R S d ps cs) (hy : y ∣ Nat.lcmUpto b)
    (hp : ∀ p : ℕ, p.Prime → 2*b < 3*p → p ≤ b → p^2 ∣ p + y)
    (hl : lo ≤ b) (hu : b ≤ hi) : False := by
  obtain ⟨v, hd, ht, ht', hP, hpos, hc'⟩ := hc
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
    hp p hpr (by omega) (by omega))
  obtain ⟨hi, hey⟩ := quotient (Nat.dvd_trans hy hL) my ht
  obtain ⟨hj, hez⟩ := quotient hzl mz ht'
  let P := product ps
  let i := y / P^2
  let j := z / P
  have h : L = (R % P^2 + P^2*i)*(S % P + P*j) := by
    exact hz.trans (congrArg₂ Nat.mul hey hez)
  have hk : i*j ≤ L/P^3 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hP)).mpr
    calc
      i*j*P^3 = P^2*i*(P*j) := by ring
      _ ≤ (R % P^2 + P^2*i)*(S % P + P*j) :=
        Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
      _ = L := h.symm
  exact cuts_sound h hpos hj hk cs hpos hi hc'

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block50 : cert 50 55
    164249358725037825439200
    5753062265358
    2832166 1
    [37, 41, 43, 47]
    [(140, 2751178),
     (5699, 606924)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block56 : cert 56 58
    164249358725037825439200
    11554786061603
    1506390 1
    [41, 43, 47, 53]
    [(376, 3681979),
     (1939, 1814785)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block59 : cert 59 61
    591133442051411133755680800
    7186110617349911
    2222488 1
    [41, 43, 47, 53, 59]
    [(33, 29277718)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block62 : cert 62 66
    1182266884102822267511361600
    44583191208403
    4004069 100
    [47, 53, 59, 61]
    [(19883, 787745)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block67 : cert 67 70
    79211881234889091923261227200
    42803114622369095
    366888822 1
    [47, 53, 59, 61, 67]
    [(365, 64900589)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block71 : cert 71 78
    410555180440430163438262940577600
    541611873181461749
    808076656 1
    [53, 59, 61, 67, 71]
    [(272, 893351351),
     (509741, 769453726),
     (549539, 817175903)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block79 : cert 79 88
    8076030954443701744994070304101969600
    6890593202935106545005
    33140329158 1
    [59, 61, 67, 71, 73, 79]
    [(8390, 34863678916)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block89 : cert 89 100
    69720375229712477164533808935312303556800
    2885376113421600140629
    15248178265 1
    [67, 71, 73, 79, 83, 89]
    [(8331, 25676916036),
     (3136158, 153639983755),
     (8377339, 43920305454)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block101 : cert 101 106
    725301063514698899942645214354053893901390400
    35632752946241690900518776
    11622328625677 1
    [71, 73, 79, 83, 89, 97, 101]
    [(27874, 9719933433199)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block107 : cert 107 118
    955888052326228459513511038256280353796626534577600
    1079902085131470397882843006
    54639076658210 1
    [79, 83, 89, 97, 101, 103, 107]
    [(9748, 13969325562342),
     (1938280, 60502180732407),
     (3821018418, 42384952295592)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block119 : cert 119 126
    52573842877942565273243107104095419458814459401768000
    12068208771796292944748631898
    5184484070845 1
    [89, 97, 101, 103, 107, 109, 113]
    [(19, 66398559708443),
     (14445, 14385393260221),
     (15029890, 66284591886811),
     (25593488773, 46248992851177),
     (31706079726, 8193651070838)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block127 : cert 127 133
    1749342047920660916901891145781670987072592322134428432000
    214887543560078113516674668588916
    2186874250468871 1
    [89, 97, 101, 103, 107, 109, 113, 127]
    [(4143588, 2010268859310681),
     (515034589, 6135274314430369)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block134 : cert 134 145
    33312720618553145840562713089120360606823375590405920630576000
    333614031617447445156672201406534
    1997339348065505 1
    [97, 101, 103, 107, 109, 113, 127, 131]
    [(3955, 20018722582964463),
     (1897969, 17206572512359672),
     (1748853864, 5312830058106788),
     (529640175636, 12196574196437353),
     (3075586154374, 4603696193301098)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block146 : cert 146 151
    749502901196827228266820481792118993292919127408542808267329424000
    11219943272218679229922352469924445599
    1879765478415123656 1
    [101, 103, 107, 109, 113, 127, 131, 137, 139]
    [(100106059, 3606986159990760492),
     (9145347525, 3588885069422376647)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block152 : cert 152 160
    117671955487901874837890815641362681946988303003141220897970719568000
    32299380683589901229146139498518704886
    9005730834669256716 1
    [107, 109, 113, 127, 131, 137, 139, 149, 151]
    [(85797249, 5665574538086522376),
     (141933860086, 2445917643953968885)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block161 : cert 161 163
    19180528744528005598576202949542117157359093389512019006369227289584000
    76691324365194644187008322642044848917
    6556881216982815023 1
    [109, 113, 127, 131, 137, 139, 149, 151, 157]
    [(5648, 1547474165409797309),
     (482333626, 2504166076663972028),
     (7323623244169, 5016608417066548487)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block164 : cert 164 169
    41640927904370300154508936603455936348626591748630593262827592445686864000
    217117273646323392300002217929135805858
    7023069417691174743 1
    [113, 127, 131, 137, 139, 149, 151, 157, 163]
    [(461, 20245965199584169600),
     (11034403, 5225478827128520333),
     (9130291025, 3840274133411855734),
     (7685326511236, 8521929145834031739),
     (2339222527437308, 14856264760890856462),
     (4754474237285180, 18265785218827968962)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block170 : cert 170 172
    41640927904370300154508936603455936348626591748630593262827592445686864000
    97991772760053844798351151918092177478
    3192351692051227944 1
    [127, 131, 137, 139, 149, 151, 157, 163, 167]
    [(2327, 20941554494831018767),
     (6191326, 13409366532032490230),
     (64664406822, 12674718543592507615),
     (439725602795932, 18202604006676817710),
     (1472951392969965, 16908274333647644359)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block173 : cert 173 190
    233398525209048950364126761403658816544333459669051688264166752003070906265328000
    1246421159240263183453003115653543872844525
    1222234549571325648371 1
    [127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
    [(545040, 589815360462220832722),
     (180369574471, 4550061557723591521750),
     (1594512084628083, 1723211359148835921640)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block191 : cert 191 205
    337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000
    1237373172456955456253927135671351987773593148540
    547940032069300718226004 1
    [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191]
    [(3105779, 1401746664413265321785960),
     (47751623927078, 664278317254050846990966),
     (44778333281239814, 1123225609418792920304068)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block206 : cert 206 226
    15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000
    11886236801725238144897678523269548512868975428754
    3208219800661113813783565 1
    [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
    [(4022, 2362103734178460363869713),
     (32134002, 3782576958631693498848339),
     (3601036149450, 1166128093177550926426831),
     (6372388741849203, 3853609252323709247978343),
     (111119509454810257669, 2398391216612982378880716)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block227 : cert 227 244
    33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000
    5048613624849332058089580010422552034762030033405743934
    1576760553767290839840479084 1
    [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]
    [(116, 1907012921907868446355732297),
     (17586, 1983499241710789755709112273),
     (1320338, 119777937291670174682640459),
     (51323287, 630152313087458497431256798),
     (3737726982, 30380417752044513217864399),
     (1538777179224, 1112392979166425862761229284),
     (57332315940025, 840813377156626896063109349),
     (30525158711387003, 1418419492952220423174695576),
     (25805923348276738963, 28770943966361837794825021),
     (144491127213604842353, 971683198946870339480961947),
     (8499978324613357617194, 1408719307071310860833924165),
     (2542927900378354762385970, 930650454513701116657892244)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block245 : cert 245 268
    1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000
    537563178698054461042579360433479850766212559968899956853555
    696407369222856801392898602475 1
    [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
    [(341815, 1207929581987550260500094180968),
     (154791146495, 463009148265092611844840428565),
     (3676978612196400, 808034830521084939808453933958),
     (10644060111022557860594, 189735197734005001770304243274),
     (310426030249076090117064, 1067766900007076828315902172205)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block269 : cert 269 289
    30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000
    1076772362211420826022683379573501339196560598689065919205563817957
    594637040251695986020211663593027 1
    [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
    [(30512, 684909896745086788505337156218991),
     (2151855306, 714595831071583805999056692640555),
     (82047699587501, 841319941743413099726758265505145),
     (1693935039778417150, 1071652820771303029451804089645076),
     (25169881621708451159104, 1007269330170448757298778649186222),
     (68651572814721519601657314, 856272357996608568173497704503737),
     (21127662333191288373345478478, 38010335332096947946052752898428)] := by
  unfold cert
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem block290 : cert 290 300
    9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000
    463111273944530541166118483084575942788935311823387035308833897007048481
    355613275840423455710846641584914108 1
    [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]
    [(22263205516252, 516519459386962029569935767537059467),
     (12604437126468576887806, 877263223482263912742444673349244079)] := by
  unfold cert
  decide +kernel

end SingletonDivisor

open SingletonDivisor

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro b y htop hbot _ _ hy _
  apply Classical.byContradiction
  intro hn
  have hp (p : ℕ) (hpr : p.Prime) (hh : 2*b < 3*p) (hl : p ≤ b) : p^2 ∣ p+y :=
    Classical.byContradiction fun h => hn ⟨p,hpr,hl,hh,h⟩
  by_cases hu50 : b ≤ 55
  · exact band block50 hy hp (by omega) hu50
  by_cases hu56 : b ≤ 58
  · exact band block56 hy hp (by omega) hu56
  by_cases hu59 : b ≤ 61
  · exact band block59 hy hp (by omega) hu59
  by_cases hu62 : b ≤ 66
  · exact band block62 hy hp (by omega) hu62
  by_cases hu67 : b ≤ 70
  · exact band block67 hy hp (by omega) hu67
  by_cases hu71 : b ≤ 78
  · exact band block71 hy hp (by omega) hu71
  by_cases hu79 : b ≤ 88
  · exact band block79 hy hp (by omega) hu79
  by_cases hu89 : b ≤ 100
  · exact band block89 hy hp (by omega) hu89
  by_cases hu101 : b ≤ 106
  · exact band block101 hy hp (by omega) hu101
  by_cases hu107 : b ≤ 118
  · exact band block107 hy hp (by omega) hu107
  by_cases hu119 : b ≤ 126
  · exact band block119 hy hp (by omega) hu119
  by_cases hu127 : b ≤ 133
  · exact band block127 hy hp (by omega) hu127
  by_cases hu134 : b ≤ 145
  · exact band block134 hy hp (by omega) hu134
  by_cases hu146 : b ≤ 151
  · exact band block146 hy hp (by omega) hu146
  by_cases hu152 : b ≤ 160
  · exact band block152 hy hp (by omega) hu152
  by_cases hu161 : b ≤ 163
  · exact band block161 hy hp (by omega) hu161
  by_cases hu164 : b ≤ 169
  · exact band block164 hy hp (by omega) hu164
  by_cases hu170 : b ≤ 172
  · exact band block170 hy hp (by omega) hu170
  by_cases hu173 : b ≤ 190
  · exact band block173 hy hp (by omega) hu173
  by_cases hu191 : b ≤ 205
  · exact band block191 hy hp (by omega) hu191
  by_cases hu206 : b ≤ 226
  · exact band block206 hy hp (by omega) hu206
  by_cases hu227 : b ≤ 244
  · exact band block227 hy hp (by omega) hu227
  by_cases hu245 : b ≤ 268
  · exact band block245 hy hp (by omega) hu245
  by_cases hu269 : b ≤ 289
  · exact band block269 hy hp (by omega) hu269
  exact band block290 hy hp (by omega) htop
