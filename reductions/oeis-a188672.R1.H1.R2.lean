import OMAReductions.R_oeis_a188672_R1

-- Credit: @qtyan0721 with OpenAI Codex (GPT-6).
-- For Shevelev and Moses' positive direction, a single short interval theorem
-- suffices for all columns. The small rectangles are proved below.
-- H1 is the finite chain of Proth primes. H2 is the analytic part, using the
-- threshold of #326082 and #331054. Each fits separately under the file cap.
-- H2 matches Six.prime_interval from #331054 exactly. The proof below
-- derives the strict upper endpoint and joins the ranges without a gap.
namespace OMA.R_oeis_a188672_R1_H1_R2

def H1 : Prop := ∀ x : ℕ, 3275 ≤ x → x < 2^626 →
  ∃ q : ℕ, q.Prime ∧ x < q ∧ 56*q < 57*x

def H2 : Prop := ∀ x : ℝ, (2:ℝ)^626 ≤ x → 1 < Real.log x →
  ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/Real.log x)

theorem tail56
    (H : H2)
    (x : Nat) (hx : 2^626 ≤ x) :
    ∃ q : Nat, q.Prime ∧ x < q ∧ 56*q < 57*x := by
  have hxr : (2 : ℝ)^626 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxp : 0 < (x : ℝ) := lt_of_lt_of_le (by positivity) hxr
  have hlog : 300 ≤ Real.log (x : ℝ) := by
    have he := Real.log_le_log (by positivity) hxr
    rw [Real.log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    have hl := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ) / 2 by norm_num)
    rw [one_div, Real.log_inv] at hl
    linarith only [he, hl]
  obtain ⟨q,hq,hlo,hhi⟩ := H x hxr (by linarith)
  have hfrac : 2 / Real.log (x:ℝ) < 1 / 56 :=
    (div_lt_iff₀ (by linarith : 0 < Real.log (x:ℝ))).mpr (by linarith)
  have hb : (x:ℝ) * (1 + 2 / Real.log (x:ℝ)) < (x:ℝ) * (1 + 1 / 56) :=
    mul_lt_mul_of_pos_left (by linarith only [hfrac]) hxp
  have htop : (56:ℝ)*q < 57*x := by linarith only [hb,hhi]
  exact ⟨q,hq,by exact_mod_cast hlo,by exact_mod_cast htop⟩

theorem above (h1 : H1) (h2 : H2) {n r : ℕ} (hn : n ≤ 56) (h : 3275 ≤ r*n) :
    ∃ q : ℕ, q.Prime ∧ r*n < q ∧ q < r*(n+1) := by
  have i : ∃ q : ℕ, q.Prime ∧ r*n < q ∧ 56*q < 57*(r*n) := by
    by_cases hi : r*n < 2^626
    · exact h1 _ h hi
    · exact tail56 h2 _ (Nat.le_of_not_gt hi)
  obtain ⟨q,hq,lo,hi⟩ := i
  refine ⟨q,hq,lo,?_⟩
  have := Nat.mul_le_mul_left r hn
  rw [Nat.mul_add, Nat.mul_one]
  omega

-- A triple (p,e,t) uses p or its square for all remaining multipliers up to t.
-- Monotonicity of the two endpoints reduces that range to two strict checks.
theorem finite_rows {n a b r : ℕ} (rows : List (ℕ × ℕ × ℕ))
    (h : rows.foldr (fun c (f : ℕ → Bool) u =>
        decide ((2 ≤ c.1 ∧ c.1.minFac = c.1) ∧ c.2.2*n < c.1^(2^c.2.1) ∧ c.1^(2^c.2.1) < u*(n+1)) &&
        f (c.2.2+1)) (fun u => decide (b < u)) a = true)
    (lo : a ≤ r) (hi : r ≤ b) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*n < q ∧ q < r*(n+1) := by
  induction rows generalizing a with
  | nil =>
    simp only [List.foldr_nil, decide_eq_true_eq] at h
    omega
  | cons c cs ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hr : r ≤ c.2.2
    · exact ⟨_, ⟨c.1,c.2.1,Nat.prime_def_minFac.mpr h.1.1,rfl⟩,
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n hr) h.1.2.1,
        Nat.lt_of_lt_of_le h.1.2.2 (Nat.mul_le_mul_right (n+1) lo)⟩
    · exact ih h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small2 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 1637) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*2 < q ∧ q < r*(2+1) :=
  finite_rows (n:=2) (a:=2) (b:=1637) [(5,0,2),(7,0,3),(11,0,5),(17,0,8),(5,1,12),(37,0,18),(53,0,26),(79,0,39),(113,0,56),(13,1,84),(251,0,125),(373,0,186),(557,0,278),(829,0,414),(1237,0,618),(43,1,924),(2767,0,1383),(4139,0,2069)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small3 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 1091) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*3 < q ∧ q < r*(3+1) :=
  finite_rows (n:=3) (a:=2) (b:=1091) [(7,0,2),(11,0,3),(13,0,4),(19,0,6),(5,1,8),(31,0,10),(43,0,14),(59,0,19),(79,0,26),(107,0,35),(139,0,46),(181,0,60),(241,0,80),(317,0,105),(421,0,140),(563,0,187),(751,0,250),(997,0,332),(1327,0,442),(1759,0,586),(2347,0,782),(3121,0,1040),(4159,0,1386)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small4 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 818) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*4 < q ∧ q < r*(4+1) :=
  finite_rows (n:=4) (a:=2) (b:=818) [(3,1,2),(13,0,3),(19,0,4),(23,0,5),(29,0,7),(37,0,9),(7,1,12),(61,0,15),(79,0,19),(97,0,24),(11,1,30),(151,0,37),(181,0,45),(229,0,57),(17,1,72),(19,1,90),(449,0,112),(563,0,140),(701,0,175),(877,0,219),(1097,0,274),(1373,0,343),(1709,0,427),(2137,0,534),(2671,0,667),(3331,0,832)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small5 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 654) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*5 < q ∧ q < r*(5+1) :=
  finite_rows (n:=5) (a:=2) (b:=654) [(11,0,2),(17,0,3),(23,0,4),(29,0,5),(31,0,6),(41,0,8),(53,0,10),(61,0,12),(73,0,14),(89,0,17),(107,0,21),(131,0,26),(157,0,31),(191,0,38),(233,0,46),(281,0,56),(337,0,67),(401,0,80),(479,0,95),(571,0,114),(683,0,136),(821,0,164),(983,0,196),(1181,0,236),(1409,0,281),(41,1,336),(2017,0,403),(2423,0,484),(2909,0,581),(3491,0,698)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small6 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 545) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*6 < q ∧ q < r*(6+1) :=
  finite_rows (n:=6) (a:=2) (b:=545) [(13,0,2),(19,0,3),(5,1,4),(31,0,5),(41,0,6),(47,0,7),(53,0,8),(61,0,10),(73,0,12),(89,0,14),(103,0,17),(11,1,20),(139,0,23),(167,0,27),(193,0,32),(229,0,38),(271,0,45),(317,0,52),(367,0,61),(433,0,72),(509,0,84),(593,0,98),(691,0,115),(811,0,135),(947,0,157),(1103,0,183),(1283,0,213),(1493,0,248),(1741,0,290),(2029,0,338),(2371,0,395),(2767,0,461),(3229,0,538),(3769,0,628)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small9 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 363) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*9 < q ∧ q < r*(9+1) :=
  finite_rows (n:=9) (a:=2) (b:=363) [(19,0,2),(29,0,3),(37,0,4),(7,1,5),(59,0,6),(67,0,7),(79,0,8),(89,0,9),(97,0,10),(109,0,12),(127,0,14),(149,0,16),(13,1,18),(181,0,20),(199,0,22),(229,0,25),(257,0,28),(17,1,32),(317,0,35),(359,0,39),(397,0,44),(449,0,49),(499,0,55),(557,0,61),(619,0,68),(683,0,75),(757,0,84),(29,1,93),(937,0,104),(1049,0,116),(1163,0,129),(1297,0,144),(1447,0,160),(1609,0,178),(1789,0,198),(1987,0,220),(47,1,245),(2459,0,273),(2731,0,303),(3037,0,337),(3373,0,374)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small12 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 272) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*12 < q ∧ q < r*(12+1) :=
  finite_rows (n:=12) (a:=2) (b:=272) [(5,1,2),(37,0,3),(7,1,4),(61,0,5),(73,0,6),(89,0,7),(103,0,8),(113,0,9),(127,0,10),(139,0,11),(151,0,12),(167,0,13),(181,0,15),(199,0,16),(211,0,17),(233,0,19),(257,0,21),(283,0,23),(311,0,25),(337,0,28),(373,0,31),(409,0,34),(449,0,37),(491,0,40),(23,1,44),(577,0,48),(631,0,52),(683,0,56),(739,0,61),(797,0,66),(863,0,71),(929,0,77),(1013,0,84),(1103,0,91),(1193,0,99),(1297,0,108),(1409,0,117),(1531,0,127),(1663,0,138),(1801,0,150),(1951,0,162),(2113,0,176),(2297,0,191),(2477,0,206),(2689,0,224),(2917,0,243),(3169,0,264),(3433,0,286)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small13 {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 251) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*13 < q ∧ q < r*(13+1) :=
  finite_rows (n:=13) (a:=3) (b:=251) [(41,0,3),(53,0,4),(67,0,5),(83,0,6),(97,0,7),(109,0,8),(11,1,9),(139,0,10),(151,0,11),(167,0,12),(181,0,13),(193,0,14),(199,0,15),(223,0,17),(251,0,19),(277,0,21),(307,0,23),(331,0,25),(19,1,27),(389,0,29),(419,0,32),(461,0,35),(503,0,38),(541,0,41),(587,0,45),(643,0,49),(691,0,53),(751,0,57),(811,0,62),(881,0,67),(947,0,72),(1021,0,78),(1103,0,84),(1187,0,91),(1283,0,98),(1381,0,106),(1493,0,114),(1609,0,123),(1733,0,133),(1873,0,144),(2029,0,156),(2179,0,167),(2351,0,180),(2531,0,194),(2729,0,209),(2939,0,226),(3169,0,243),(3413,0,262)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small14 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 233) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*14 < q ∧ q < r*(14+1) :=
  finite_rows (n:=14) (a:=2) (b:=233) [(29,0,2),(43,0,3),(59,0,4),(73,0,5),(89,0,6),(103,0,7),(113,0,8),(131,0,9),(149,0,10),(163,0,11),(179,0,12),(193,0,13),(199,0,14),(223,0,15),(239,0,17),(269,0,19),(293,0,20),(313,0,22),(337,0,24),(373,0,26),(401,0,28),(433,0,30),(463,0,33),(509,0,36),(547,0,39),(599,0,42),(643,0,45),(683,0,48),(733,0,52),(787,0,56),(853,0,60),(911,0,65),(983,0,70),(1063,0,75),(1129,0,80),(1213,0,86),(1303,0,93),(1409,0,100),(1511,0,107),(1619,0,115),(1733,0,123),(43,1,132),(1993,0,142),(2143,0,153),(2309,0,164),(2473,0,176),(2647,0,189),(2843,0,203),(3049,0,217),(3259,0,232),(3491,0,249)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small24 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 136) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*24 < q ∧ q < r*(24+1) :=
  finite_rows (n:=24) (a:=2) (b:=136) [(7,1,2),(73,0,3),(97,0,4),(11,1,5),(149,0,6),(173,0,7),(199,0,8),(223,0,9),(241,0,10),(271,0,11),(293,0,12),(317,0,13),(349,0,14),(373,0,15),(397,0,16),(421,0,17),(449,0,18),(467,0,19),(499,0,20),(523,0,21),(547,0,22),(571,0,23),(599,0,24),(619,0,25),(647,0,26),(673,0,28),(719,0,29),(743,0,30),(773,0,32),(823,0,34),(863,0,35),(887,0,36),(919,0,38),(971,0,40),(1021,0,42),(1069,0,44),(1123,0,46),(1171,0,48),(1223,0,50),(1259,0,52),(1321,0,55),(1399,0,58),(1471,0,61),(1549,0,64),(1621,0,67),(1699,0,70),(1759,0,73),(43,1,77),(1949,0,81),(2039,0,84),(2113,0,88),(2221,0,92),(2311,0,96),(2423,0,100),(2521,0,105),(2647,0,110),(2767,0,115),(2897,0,120),(3023,0,125),(3137,0,130),(3271,0,136)] (by decide +kernel) lo hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small56 {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 58) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*56 < q ∧ q < r*(56+1) :=
  finite_rows (n:=56) (a:=2) (b:=58) [(113,0,2),(13,1,3),(227,0,4),(283,0,5),(337,0,6),(397,0,7),(449,0,8),(509,0,9),(569,0,10),(619,0,11),(683,0,12),(739,0,13),(797,0,14),(853,0,15),(911,0,16),(967,0,17),(1021,0,18),(1069,0,19),(1129,0,20),(1193,0,21),(1249,0,22),(1307,0,23),(1367,0,24),(1423,0,25),(1481,0,26),(1531,0,27),(1583,0,28),(1637,0,29),(1709,0,30),(1759,0,31),(1823,0,32),(1879,0,33),(1933,0,34),(1993,0,35),(2039,0,36),(2099,0,37),(2161,0,38),(2221,0,39),(2273,0,40),(2333,0,41),(2393,0,42),(2447,0,43),(2503,0,44),(2557,0,45),(2621,0,46),(2677,0,47),(2731,0,48),(2791,0,49),(2843,0,50),(2903,0,51),(2963,0,52),(3019,0,53),(3067,0,54),(3121,0,55),(3191,0,56),(3229,0,57),(3301,0,58)] (by decide +kernel) lo hi

theorem main : H1 → H2 → OMA.R_oeis_a188672_R1.H1 := by
  intro h1 h2 n hn r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  by_cases hex : n = 13 ∧ r = 2
  · obtain ⟨rfl,rfl⟩ := hex
    exact ⟨27,(isPrimePow_nat_iff 27).mpr ⟨3,3,Nat.prime_three,by decide,by decide⟩,by decide,by decide⟩
  suffices hw : ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) ∧ r*n < q ∧ q < r*(n+1) by
    obtain ⟨q,⟨p,k,hp,hq⟩,lo,hi⟩ := hw
    exact ⟨q,(isPrimePow_nat_iff q).mpr ⟨p,2^k,hp,Nat.pow_pos (by decide +kernel),hq.symm⟩,lo,hi⟩
  by_cases h : 3275 ≤ r*n
  · obtain ⟨q,hq,lo,hi⟩ := above h1 h2 (by omega) h
    exact ⟨q,⟨q,0,hq,by simp⟩,lo,hi⟩
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small2 (by omega) (by omega)
  · exact small3 (by omega) (by omega)
  · exact small4 (by omega) (by omega)
  · exact small5 (by omega) (by omega)
  · exact small6 (by omega) (by omega)
  · exact small9 (by omega) (by omega)
  · exact small12 (by omega) (by omega)
  · exact small13 (by omega) (by omega)
  · exact small14 (by omega) (by omega)
  · exact small24 (by omega) (by omega)
  · exact small56 (by omega) (by omega)

end OMA.R_oeis_a188672_R1_H1_R2
