import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Two short unsuccessful contractions among three terminal repairs.
-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

private theorem replay_n_18468148972649 (q : ℕ) :
    (collatzStep^[2]) (274521509459532*q+155728903702415) = 411782264189298*q+233593355553623 := by
  exact affineEdge 1 274521509459532 155728903702415 411782264189298 233593355553623 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_18468148972649_prefix (q : ℕ) :
    (collatzStep^[32]) (211106232532992*q+119755068452863) = 3851755393646592*q+2185000534068781 := by
  rw [show (32:ℕ)=30+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 211106232532992 119755068452863 316659348799488 179632602679295 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 316659348799488 179632602679295 474989023199232 269448904018943 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 474989023199232 269448904018943 712483534798848 404173356028415 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 712483534798848 404173356028415 1068725302198272 606260034042623 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1068725302198272 606260034042623 1603087953297408 909390051063935 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1603087953297408 909390051063935 2404631929946112 1364085076595903 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2404631929946112 1364085076595903 3606947894919168 2046127614893855 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3606947894919168 2046127614893855 5410421842378752 3069191422340783 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5410421842378752 3069191422340783 8115632763568128 4603787133511175 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=12+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 8115632763568128 4603787133511175 12173449145352192 6905680700266763 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=10+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 12173449145352192 6905680700266763 18260173718028288 10358521050400145 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=7+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 18260173718028288 10358521050400145 13695130288521216 7768890787800109 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=3+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 13695130288521216 7768890787800109 5135673858195456 2913334045425041 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 5135673858195456 2913334045425041 3851755393646592 2185000534068781 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_18468148972649_suffix (q : ℕ) :
    (collatzStep^[42]) (3851755393646592*q+2185000534068781) = 411782264189298*q+233593355553623 := by
  rw [show (42:ℕ)=38+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3851755393646592 2185000534068781 1444408272617472 819375200275793 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (38:ℕ)=35+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1444408272617472 819375200275793 1083306204463104 614531400206845 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=31+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 1083306204463104 614531400206845 406239826673664 230449275077567 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 406239826673664 230449275077567 609359740010496 345673912616351 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 609359740010496 345673912616351 914039610015744 518510868924527 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 914039610015744 518510868924527 1371059415023616 777766303386791 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1371059415023616 777766303386791 2056589122535424 1166649455080187 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2056589122535424 1166649455080187 3084883683803136 1749974182620281 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 3084883683803136 1749974182620281 2313662762852352 1312480636965211 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2313662762852352 1312480636965211 3470494144278528 1968720955447817 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 3470494144278528 1968720955447817 2602870608208896 1476540716585863 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2602870608208896 1476540716585863 3904305912313344 2214811074878795 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3904305912313344 2214811074878795 5856458868470016 3322216612318193 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 5856458868470016 3322216612318193 4392344151352512 2491662459238645 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 4392344151352512 2491662459238645 411782264189298 233593355553623 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_18468148972649 (q : ℕ) :
    (collatzStep^[74]) (211106232532992*q+119755068452863) = 411782264189298*q+233593355553623 := by
  rw [show (74:ℕ)=42+32 by decide,Function.iterate_add_apply,
    replay_m_18468148972649_prefix,replay_m_18468148972649_suffix]

private theorem crt_18468148972649 (n : ℕ) (hb : n%4=3) (hr : n%68630377364883=18468148972649) :
    ∃ q : ℕ, n=274521509459532*q+155728903702415 := by
  let k := n/68630377364883
  have hk : n=68630377364883*k+18468148972649 := by
    calc
      n = n%68630377364883+68630377364883*(n/68630377364883) := (Nat.mod_add_div n 68630377364883).symm
      _ = 68630377364883*k+18468148972649 := by rw [hr, Nat.add_comm]
  have hh : (68630377364883*k+18468148972649)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=2 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · exact hc
    · norm_num [hc] at hh
  let q := k/4
  have hq : k=4*q+2 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+2 := by rw [hkmod,Nat.add_comm]
  refine ⟨q,?_⟩
  calc
    n = 68630377364883*k+18468148972649 := hk
    _ = 68630377364883*(4*q+2)+18468148972649 := by rw [hq]
    _ = 274521509459532*q+155728903702415 := by ring

private theorem witness_18468148972649 (n : ℕ) (hb : n%4=3) (hr : n%68630377364883=18468148972649) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[74]) m := by
  obtain ⟨q,hq⟩ := crt_18468148972649 n hb hr
  refine ⟨211106232532992*q+119755068452863,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 211106232532992 ≤ 274521509459532)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_18468148972649,replay_m_18468148972649]

private theorem replay_n_41344941427610 (q : ℕ) :
    (collatzStep^[2]) (274521509459532*q+247236073522259) = 411782264189298*q+370854110283389 := by
  exact affineEdge 1 274521509459532 247236073522259 411782264189298 370854110283389 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_41344941427610_prefix (q : ℕ) :
    (collatzStep^[32]) (211106232532992*q+190123812630527) = 3851755393646592*q+3468918998617645 := by
  rw [show (32:ℕ)=30+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 211106232532992 190123812630527 316659348799488 285185718945791 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (30:ℕ)=28+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 316659348799488 285185718945791 474989023199232 427778578418687 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 474989023199232 427778578418687 712483534798848 641667867628031 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 712483534798848 641667867628031 1068725302198272 962501801442047 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1068725302198272 962501801442047 1603087953297408 1443752702163071 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1603087953297408 1443752702163071 2404631929946112 2165629053244607 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2404631929946112 2165629053244607 3606947894919168 3248443579866911 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3606947894919168 3248443579866911 5410421842378752 4872665369800367 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=14+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 5410421842378752 4872665369800367 8115632763568128 7308998054700551 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (14:ℕ)=12+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 8115632763568128 7308998054700551 12173449145352192 10963497082050827 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (12:ℕ)=10+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 12173449145352192 10963497082050827 18260173718028288 16445245623076241 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (10:ℕ)=7+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 18260173718028288 16445245623076241 13695130288521216 12333934217307181 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (7:ℕ)=3+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 13695130288521216 12333934217307181 5135673858195456 4625225331490193 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 2 5135673858195456 4625225331490193 3851755393646592 3468918998617645 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_41344941427610_suffix (q : ℕ) :
    (collatzStep^[42]) (3851755393646592*q+3468918998617645) = 411782264189298*q+370854110283389 := by
  rw [show (42:ℕ)=38+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 3851755393646592 3468918998617645 1444408272617472 1300844624481617 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (38:ℕ)=35+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1444408272617472 1300844624481617 1083306204463104 975633468361213 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=31+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 1083306204463104 975633468361213 406239826673664 365862550635455 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 406239826673664 365862550635455 609359740010496 548793825953183 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 609359740010496 548793825953183 914039610015744 823190738929775 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 914039610015744 823190738929775 1371059415023616 1234786108394663 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1371059415023616 1234786108394663 2056589122535424 1852179162591995 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2056589122535424 1852179162591995 3084883683803136 2778268743887993 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 3084883683803136 2778268743887993 2313662762852352 2083701557915995 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2313662762852352 2083701557915995 3470494144278528 3125552336873993 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 3470494144278528 3125552336873993 2602870608208896 2344164252655495 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 2602870608208896 2344164252655495 3904305912313344 3516246378983243 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 3904305912313344 3516246378983243 5856458868470016 5274369568474865 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 5856458868470016 5274369568474865 4392344151352512 3955777176356149 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 4392344151352512 3955777176356149 411782264189298 370854110283389 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_41344941427610 (q : ℕ) :
    (collatzStep^[74]) (211106232532992*q+190123812630527) = 411782264189298*q+370854110283389 := by
  rw [show (74:ℕ)=42+32 by decide,Function.iterate_add_apply,
    replay_m_41344941427610_prefix,replay_m_41344941427610_suffix]

private theorem crt_41344941427610 (n : ℕ) (hb : n%4=3) (hr : n%68630377364883=41344941427610) :
    ∃ q : ℕ, n=274521509459532*q+247236073522259 := by
  let k := n/68630377364883
  have hk : n=68630377364883*k+41344941427610 := by
    calc
      n = n%68630377364883+68630377364883*(n/68630377364883) := (Nat.mod_add_div n 68630377364883).symm
      _ = 68630377364883*k+41344941427610 := by rw [hr, Nat.add_comm]
  have hh : (68630377364883*k+41344941427610)%4=3 := by rw [←hk]; exact hb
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
    n = 68630377364883*k+41344941427610 := hk
    _ = 68630377364883*(4*q+3)+41344941427610 := by rw [hq]
    _ = 274521509459532*q+247236073522259 := by ring

private theorem witness_41344941427610 (n : ℕ) (hb : n%4=3) (hr : n%68630377364883=41344941427610) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[74]) m := by
  obtain ⟨q,hq⟩ := crt_41344941427610 n hb hr
  refine ⟨211106232532992*q+190123812630527,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 211106232532992 ≤ 274521509459532)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_41344941427610,replay_m_41344941427610]

private theorem cut_bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%68630377364883=18468148972649 ∨ n%68630377364883=41344941427610) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[74]) m := by
  rcases hr with h | h
  · exact witness_18468148972649 n hb h
  · exact witness_41344941427610 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163≠72542345→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev g hfail
  by_cases hbranch : n%129140163=72542345
  · by_cases hr : n%68630377364883∈([18468148972649,41344941427610]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := cut_bridge_witness n h4 hr
      exact Or.inr ⟨m,2,74,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hbranch hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hbranch hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
