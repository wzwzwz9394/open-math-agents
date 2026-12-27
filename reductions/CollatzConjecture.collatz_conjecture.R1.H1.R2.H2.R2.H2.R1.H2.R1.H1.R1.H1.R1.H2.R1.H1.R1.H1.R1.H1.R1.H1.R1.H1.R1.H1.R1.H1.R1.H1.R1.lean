import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Three short contractions followed by a terminal repair.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open CollatzConjecture

private theorem halve (x : ℕ) : collatzStep (2*x) = x := by
  simp [collatzStep]

private theorem halvePow (e x : ℕ) : (collatzStep^[e]) (2^e*x) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_add_apply, Function.iterate_one]
    have he : 2^(e+1)*x = 2*(2^e*x) := by
      rw [pow_succ]
      ring
    rw [he, halve, ih]

-- One odd step and e halvings, uniformly for all q.
private theorem affineEdge (e a b c d q : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hc : 3*a = 2^e*c) (hd : 3*b+1 = 2^e*d) :
    (collatzStep^[e+1]) (a*q+b) = c*q+d := by
  have hp : (a*q+b)%2 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hb]
    simp
  have ho : ¬ Even (a*q+b) := by
    intro hh
    have hz := Nat.even_iff.mp hh
    omega
  have hcalc : 3*(a*q+b)+1 = 2^e*(c*q+d) := by
    calc
      3*(a*q+b)+1 = (3*a)*q+(3*b+1) := by ring
      _ = 2^e*c*q+2^e*d := by rw [hc,hd]
      _ = 2^e*(c*q+d) := by ring
  rw [Function.iterate_add_apply, Function.iterate_one,
    collatzStep, if_neg ho, hcalc, halvePow]

private theorem fourCases (a : ℕ) (h : a < 4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega

private theorem replay_n_15292692555074276 (q : ℕ) :
    (collatzStep^[2]) (66708726798666276*q+65324237654073983) = 100063090197999414*q+97986356481110975 := by
  exact affineEdge 1 66708726798666276 65324237654073983 100063090197999414 97986356481110975 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_15292692555074276_prefix (q : ℕ) :
    (collatzStep^[31]) (54043195528445952*q+52921569901051903) = 11832592569282330624*q+11587016064517104685 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 54043195528445952 52921569901051903 81064793292668928 79382354851577855 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 81064793292668928 79382354851577855 121597189939003392 119073532277366783 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 121597189939003392 119073532277366783 182395784908505088 178610298416050175 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 182395784908505088 178610298416050175 273593677362757632 267915447624075263 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 273593677362757632 267915447624075263 410390516044136448 401873171436112895 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 410390516044136448 401873171436112895 615585774066204672 602809757154169343 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=17+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 615585774066204672 602809757154169343 923378661099307008 904214635731254015 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=15+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 923378661099307008 904214635731254015 1385067991648960512 1356321953596881023 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1385067991648960512 1356321953596881023 2077601987473440768 2034482930395321535 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2077601987473440768 2034482930395321535 3116402981210161152 3051724395592982303 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3116402981210161152 3051724395592982303 4674604471815241728 4577586593389473455 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4674604471815241728 4577586593389473455 7011906707722862592 6866379890084210183 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=5+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7011906707722862592 6866379890084210183 10517860061584293888 10299569835126315275 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=3+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10517860061584293888 10299569835126315275 15776790092376440832 15449354752689472913 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 15776790092376440832 15449354752689472913 11832592569282330624 11587016064517104685 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_15292692555074276_suffix (q : ℕ) :
    (collatzStep^[56]) (11832592569282330624*q+11587016064517104685) = 100063090197999414*q+97986356481110975 := by
  rw [show (56:ℕ)=52+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 11832592569282330624 11587016064517104685 4437222213480873984 4345131024193914257 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (52:ℕ)=49+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 4437222213480873984 4345131024193914257 3327916660110655488 3258848268145435693 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (49:ℕ)=45+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3327916660110655488 3258848268145435693 1247968747541495808 1222068100554538385 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (45:ℕ)=42+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1247968747541495808 1222068100554538385 935976560656121856 916551075415903789 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=38+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 935976560656121856 916551075415903789 350991210246045696 343706653280963921 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (38:ℕ)=35+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 350991210246045696 343706653280963921 263243407684534272 257779989960722941 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=31+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 263243407684534272 257779989960722941 98716277881700352 96667496235271103 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 98716277881700352 96667496235271103 148074416822550528 145001244352906655 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 148074416822550528 145001244352906655 222111625233825792 217501866529359983 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 222111625233825792 217501866529359983 333167437850738688 326252799794039975 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 333167437850738688 326252799794039975 499751156776108032 489379199691059963 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 499751156776108032 489379199691059963 749626735164162048 734068799536589945 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 749626735164162048 734068799536589945 562220051373121536 550551599652442459 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 562220051373121536 550551599652442459 843330077059682304 825827399478663689 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 843330077059682304 825827399478663689 632497557794761728 619370549608997767 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 632497557794761728 619370549608997767 948746336692142592 929055824413496651 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 948746336692142592 929055824413496651 1423119505038213888 1393583736620244977 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1423119505038213888 1393583736620244977 1067339628778660416 1045187802465183733 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 1067339628778660416 1045187802465183733 100063090197999414 97986356481110975 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_15292692555074276 (q : ℕ) :
    (collatzStep^[87]) (54043195528445952*q+52921569901051903) = 100063090197999414*q+97986356481110975 := by
  rw [show (87:ℕ)=56+31 by decide,Function.iterate_add_apply,
    replay_m_15292692555074276_prefix,replay_m_15292692555074276_suffix]

private theorem crt_15292692555074276 (n : ℕ) (hb : n%4=3) (hr : n%16677181699666569=15292692555074276) :
    ∃ q : ℕ, n=66708726798666276*q+65324237654073983 := by
  let k := n/16677181699666569
  have hk : n=16677181699666569*k+15292692555074276 := by
    calc
      n = n%16677181699666569+16677181699666569*(n/16677181699666569) := (Nat.mod_add_div n 16677181699666569).symm
      _ = 16677181699666569*k+15292692555074276 := by rw [hr, Nat.add_comm]
  have hh : (16677181699666569*k+15292692555074276)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=3 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · exact hc
  let q := k/4
  have hq : k=4*q+3 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+3 := by rw [hkmod,Nat.add_comm]
  refine ⟨q,?_⟩
  calc
    n = 16677181699666569*k+15292692555074276 := hk
    _ = 16677181699666569*(4*q+3)+15292692555074276 := by rw [hq]
    _ = 66708726798666276*q+65324237654073983 := by ring

private theorem witness_15292692555074276 (n : ℕ) (hb : n%4=3) (hr : n%16677181699666569=15292692555074276) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[87]) m := by
  obtain ⟨q,hq⟩ := crt_15292692555074276 n hb hr
  refine ⟨54043195528445952*q+52921569901051903,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 54043195528445952 ≤ 66708726798666276)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_15292692555074276,replay_m_15292692555074276]

private theorem replay_n_4174571421963230 (q : ℕ) :
    (collatzStep^[2]) (66708726798666276*q+20851753121629799) = 100063090197999414*q+31277629682444699 := by
  exact affineEdge 1 66708726798666276 20851753121629799 100063090197999414 31277629682444699 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_4174571421963230_prefix (q : ℕ) :
    (collatzStep^[31]) (54043195528445952*q+16892772882087935) = 11832592569282330624*q+3698621018328884269 := by
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 54043195528445952 16892772882087935 81064793292668928 25339159323131903 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 81064793292668928 25339159323131903 121597189939003392 38008738984697855 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 121597189939003392 38008738984697855 182395784908505088 57013108477046783 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 182395784908505088 57013108477046783 273593677362757632 85519662715570175 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 273593677362757632 85519662715570175 410390516044136448 128279494073355263 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=19+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 410390516044136448 128279494073355263 615585774066204672 192419241110032895 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (19:ℕ)=17+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 615585774066204672 192419241110032895 923378661099307008 288628861665049343 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (17:ℕ)=15+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 923378661099307008 288628861665049343 1385067991648960512 432943292497574015 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1385067991648960512 432943292497574015 2077601987473440768 649414938746361023 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2077601987473440768 649414938746361023 3116402981210161152 974122408119541535 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3116402981210161152 974122408119541535 4674604471815241728 1461183612179312303 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=7+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 4674604471815241728 1461183612179312303 7011906707722862592 2191775418268968455 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=5+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 7011906707722862592 2191775418268968455 10517860061584293888 3287663127403452683 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (5:ℕ)=3+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 10517860061584293888 3287663127403452683 15776790092376440832 4931494691105179025 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 15776790092376440832 4931494691105179025 11832592569282330624 3698621018328884269 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_4174571421963230_suffix (q : ℕ) :
    (collatzStep^[56]) (11832592569282330624*q+3698621018328884269) = 100063090197999414*q+31277629682444699 := by
  rw [show (56:ℕ)=52+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 11832592569282330624 3698621018328884269 4437222213480873984 1386982881873331601 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (52:ℕ)=49+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 4437222213480873984 1386982881873331601 3327916660110655488 1040237161404998701 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (49:ℕ)=45+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3327916660110655488 1040237161404998701 1247968747541495808 390088935526874513 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (45:ℕ)=42+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1247968747541495808 390088935526874513 935976560656121856 292566701645155885 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=38+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 935976560656121856 292566701645155885 350991210246045696 109712513116933457 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (38:ℕ)=35+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 350991210246045696 109712513116933457 263243407684534272 82284384837700093 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=31+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 263243407684534272 82284384837700093 98716277881700352 30856644314137535 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 98716277881700352 30856644314137535 148074416822550528 46284966471206303 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 148074416822550528 46284966471206303 222111625233825792 69427449706809455 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 222111625233825792 69427449706809455 333167437850738688 104141174560214183 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 333167437850738688 104141174560214183 499751156776108032 156211761840321275 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 499751156776108032 156211761840321275 749626735164162048 234317642760481913 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 749626735164162048 234317642760481913 562220051373121536 175738232070361435 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 562220051373121536 175738232070361435 843330077059682304 263607348105542153 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 843330077059682304 263607348105542153 632497557794761728 197705511079156615 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 632497557794761728 197705511079156615 948746336692142592 296558266618734923 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 948746336692142592 296558266618734923 1423119505038213888 444837399928102385 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1423119505038213888 444837399928102385 1067339628778660416 333628049946076789 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 1067339628778660416 333628049946076789 100063090197999414 31277629682444699 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_4174571421963230 (q : ℕ) :
    (collatzStep^[87]) (54043195528445952*q+16892772882087935) = 100063090197999414*q+31277629682444699 := by
  rw [show (87:ℕ)=56+31 by decide,Function.iterate_add_apply,
    replay_m_4174571421963230_prefix,replay_m_4174571421963230_suffix]

private theorem crt_4174571421963230 (n : ℕ) (hb : n%4=3) (hr : n%16677181699666569=4174571421963230) :
    ∃ q : ℕ, n=66708726798666276*q+20851753121629799 := by
  let k := n/16677181699666569
  have hk : n=16677181699666569*k+4174571421963230 := by
    calc
      n = n%16677181699666569+16677181699666569*(n/16677181699666569) := (Nat.mod_add_div n 16677181699666569).symm
      _ = 16677181699666569*k+4174571421963230 := by rw [hr, Nat.add_comm]
  have hh : (16677181699666569*k+4174571421963230)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=1 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · exact hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
  let q := k/4
  have hq : k=4*q+1 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+1 := by rw [hkmod,Nat.add_comm]
  refine ⟨q,?_⟩
  calc
    n = 16677181699666569*k+4174571421963230 := hk
    _ = 16677181699666569*(4*q+1)+4174571421963230 := by rw [hq]
    _ = 66708726798666276*q+20851753121629799 := by ring

private theorem witness_4174571421963230 (n : ℕ) (hb : n%4=3) (hr : n%16677181699666569=4174571421963230) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[87]) m := by
  obtain ⟨q,hq⟩ := crt_4174571421963230 n hb hr
  refine ⟨54043195528445952*q+16892772882087935,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 54043195528445952 ≤ 66708726798666276)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_4174571421963230,replay_m_4174571421963230]

private theorem cut_bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%16677181699666569=15292692555074276 ∨ n%16677181699666569=4174571421963230) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[87]) m := by
  rcases hr with h | h
  · exact witness_15292692555074276 n hb h
  · exact witness_4174571421963230 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401≠1363943975→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev g hfail
  by_cases hbranch : n%3486784401=1363943975
  · by_cases hr : n%16677181699666569∈([15292692555074276,4174571421963230]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := cut_bridge_witness n h4 hr
      exact Or.inr ⟨m,2,87,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hbranch hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hbranch hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
