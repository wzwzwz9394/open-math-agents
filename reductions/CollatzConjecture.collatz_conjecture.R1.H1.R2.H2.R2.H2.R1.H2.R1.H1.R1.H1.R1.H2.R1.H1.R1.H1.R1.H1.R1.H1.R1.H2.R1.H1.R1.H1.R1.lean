import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Exact H1 descendant of #382499. Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

private theorem replay_n_6136096394462 (q : ℕ) :
    (collatzStep^[2]) (30502389939948*q+29012888849423) = 45753584909922*q+43519333274135 := by
  exact affineEdge 1 30502389939948 29012888849423 45753584909922 43519333274135 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_6136096394462 (q : ℕ) :
    (collatzStep^[69]) (26388279066624*q+25099679369215) = 45753584909922*q+43519333274135 := by
  rw [show (69:ℕ)=67+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 26388279066624 25099679369215 39582418599936 37649519053823 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (67:ℕ)=65+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 39582418599936 37649519053823 59373627899904 56474278580735 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (65:ℕ)=63+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 59373627899904 56474278580735 89060441849856 84711417871103 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (63:ℕ)=61+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 89060441849856 84711417871103 133590662774784 127067126806655 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (61:ℕ)=59+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 133590662774784 127067126806655 200385994162176 190600690209983 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (59:ℕ)=57+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 200385994162176 190600690209983 300578991243264 285901035314975 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (57:ℕ)=55+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 300578991243264 285901035314975 450868486864896 428851552972463 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (55:ℕ)=53+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 450868486864896 428851552972463 676302730297344 643277329458695 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (53:ℕ)=51+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 676302730297344 643277329458695 1014454095446016 964915994188043 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (51:ℕ)=49+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1014454095446016 964915994188043 1521681143169024 1447373991282065 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (49:ℕ)=46+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1521681143169024 1447373991282065 1141260857376768 1085530493461549 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (46:ℕ)=42+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 1141260857376768 1085530493461549 427972821516288 407073935048081 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=39+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 427972821516288 407073935048081 320979616137216 305305451286061 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=35+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 320979616137216 305305451286061 120367356051456 114489544232273 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 120367356051456 114489544232273 90275517038592 85867158174205 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 90275517038592 85867158174205 33853318889472 32200184315327 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 33853318889472 32200184315327 50779978334208 48300276472991 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 50779978334208 48300276472991 76169967501312 72450414709487 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 76169967501312 72450414709487 114254951251968 108675622064231 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 114254951251968 108675622064231 171382426877952 163013433096347 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 171382426877952 163013433096347 257073640316928 244520149644521 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 257073640316928 244520149644521 192805230237696 183390112233391 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 192805230237696 183390112233391 289207845356544 275085168350087 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 289207845356544 275085168350087 433811768034816 412627752525131 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 433811768034816 412627752525131 650717652052224 618941628787697 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 650717652052224 618941628787697 488038239039168 464206221590773 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 488038239039168 464206221590773 45753584909922 43519333274135 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_6136096394462 (n : ℕ) (hb : n%4=3) (hr : n%7625597484987=6136096394462) :
    ∃ q : ℕ, n=30502389939948*q+29012888849423 := by
  let k := n/7625597484987
  have hk : n=7625597484987*k+6136096394462 := by
    calc
      n = n%7625597484987+7625597484987*(n/7625597484987) := (Nat.mod_add_div n 7625597484987).symm
      _ = 7625597484987*k+6136096394462 := by rw [hr, Nat.add_comm]
  have hh : (7625597484987*k+6136096394462)%4=3 := by rw [←hk]; exact hb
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
    n = 7625597484987*k+6136096394462 := hk
    _ = 7625597484987*(4*q+3)+6136096394462 := by rw [hq]
    _ = 30502389939948*q+29012888849423 := by ring

private theorem witness_6136096394462 (n : ℕ) (hb : n%4=3) (hr : n%7625597484987=6136096394462) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[69]) m := by
  obtain ⟨q,hq⟩ := crt_6136096394462 n hb hr
  refine ⟨26388279066624*q+25099679369215,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 26388279066624 ≤ 30502389939948)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_6136096394462,replay_m_6136096394462]

private theorem replay_n_3594230566133 (q : ℕ) :
    (collatzStep^[2]) (30502389939948*q+18845425536107) = 45753584909922*q+28268138304161 := by
  exact affineEdge 1 30502389939948 18845425536107 45753584909922 28268138304161 q (by decide) (by decide) (by decide) (by decide)

private theorem replay_m_3594230566133 (q : ℕ) :
    (collatzStep^[69]) (26388279066624*q+16303586347007) = 45753584909922*q+28268138304161 := by
  rw [show (69:ℕ)=67+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 26388279066624 16303586347007 39582418599936 24455379520511 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (67:ℕ)=65+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 39582418599936 24455379520511 59373627899904 36683069280767 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (65:ℕ)=63+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 59373627899904 36683069280767 89060441849856 55024603921151 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (63:ℕ)=61+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 89060441849856 55024603921151 133590662774784 82536905881727 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (61:ℕ)=59+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 133590662774784 82536905881727 200385994162176 123805358822591 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (59:ℕ)=57+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 200385994162176 123805358822591 300578991243264 185708038233887 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (57:ℕ)=55+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 300578991243264 185708038233887 450868486864896 278562057350831 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (55:ℕ)=53+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 450868486864896 278562057350831 676302730297344 417843086026247 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (53:ℕ)=51+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 676302730297344 417843086026247 1014454095446016 626764629039371 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (51:ℕ)=49+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 1014454095446016 626764629039371 1521681143169024 940146943559057 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (49:ℕ)=46+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 1521681143169024 940146943559057 1141260857376768 705110207669293 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (46:ℕ)=42+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 1141260857376768 705110207669293 427972821516288 264416327875985 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (42:ℕ)=39+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 427972821516288 264416327875985 320979616137216 198312245906989 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (39:ℕ)=35+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 320979616137216 198312245906989 120367356051456 74367092215121 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (35:ℕ)=32+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 120367356051456 74367092215121 90275517038592 55775319161341 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (32:ℕ)=28+(3+1) by decide,
    Function.iterate_add_apply,affineEdge 3 90275517038592 55775319161341 33853318889472 20915744685503 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 33853318889472 20915744685503 50779978334208 31373617028255 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 50779978334208 31373617028255 76169967501312 47060425542383 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 76169967501312 47060425542383 114254951251968 70590638313575 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 114254951251968 70590638313575 171382426877952 105885957470363 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 171382426877952 105885957470363 257073640316928 158828936205545 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 257073640316928 158828936205545 192805230237696 119121702154159 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 192805230237696 119121702154159 289207845356544 178682553231239 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 289207845356544 178682553231239 433811768034816 268023829846859 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 433811768034816 268023829846859 650717652052224 402035744770289 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 650717652052224 402035744770289 488038239039168 301526808577717 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 488038239039168 301526808577717 45753584909922 28268138304161 q (by decide) (by decide) (by decide) (by decide)

private theorem crt_3594230566133 (n : ℕ) (hb : n%4=3) (hr : n%7625597484987=3594230566133) :
    ∃ q : ℕ, n=30502389939948*q+18845425536107 := by
  let k := n/7625597484987
  have hk : n=7625597484987*k+3594230566133 := by
    calc
      n = n%7625597484987+7625597484987*(n/7625597484987) := (Nat.mod_add_div n 7625597484987).symm
      _ = 7625597484987*k+3594230566133 := by rw [hr, Nat.add_comm]
  have hh : (7625597484987*k+3594230566133)%4=3 := by rw [←hk]; exact hb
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
    n = 7625597484987*k+3594230566133 := hk
    _ = 7625597484987*(4*q+2)+3594230566133 := by rw [hq]
    _ = 30502389939948*q+18845425536107 := by ring

private theorem witness_3594230566133 (n : ℕ) (hb : n%4=3) (hr : n%7625597484987=3594230566133) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[69]) m := by
  obtain ⟨q,hq⟩ := crt_3594230566133 n hb hr
  refine ⟨26388279066624*q+16303586347007,?_,?_,?_,?_⟩
  · positivity
  · rw [hq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 26388279066624 ≤ 30502389939948)) (by decide)
  · rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [hq,replay_n_3594230566133,replay_m_3594230566133]

private theorem bridge_witness (n : ℕ) (hb : n%4=3)
    (hr : n%7625597484987=6136096394462 ∨ n%7625597484987=3594230566133) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (collatzStep^[2]) n=(collatzStep^[69]) m := by
  rcases hr with h | h
  · exact witness_6136096394462 n hb h
  · exact witness_3594230566133 n hb h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969=1549517→n%7625597484987∉[6136096394462,3594230566133]→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 g hfail
  by_cases hx : n%4782969=1549517
  · by_cases hr : n%7625597484987∈([6136096394462,3594230566133]:List ℕ)
    · have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      obtain ⟨m, hw⟩ := bridge_witness n h4 hr
      exact Or.inr ⟨m,2,69,hw⟩
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hx hr hfail
  · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hx hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
