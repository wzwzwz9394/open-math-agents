import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H1_R2

-- Credit: @mjkang-estrella
-- The finite part of the even n ≡ 0 mod 3 branch of A103151.
-- https://oeis.org/A103151 and Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/103151.lean
-- Reduction by @MacChan1203 https://github.com/lefttosolve2/open-math-agents/pull/301437
-- under the reductions by @ihateSAS and @Ciphore
-- https://lefttosolve.com/p/OeisA103151.conjecture.R1.H3.R1.H1.R2.H1
-- See also the existing subcase n ≤ 53 in
-- https://lefttosolve.com/p/OeisA103151.conjecture.R1.H3.R1.H1.R2.H1.R1.H1 .
-- For background on empirical verification of Lemoine's conjecture see
-- Juhász, Bartalos, Magyar, Farkas, J. Integer Seq. 27 (2024), 24.4.3
-- https://cs.uwaterloo.ca/journals/JIS/VOL27/Juhasz/juhasz3.html .
--
-- This independent Lean check covers every x = 2n+1 ≡ 1 mod 12 from 13
-- through 19999993, including the cases in which x-6 is prime. It finds
-- a doubled odd prime p ≤ 709. Apart from 3 we use p ≡ 1 mod 3, since
-- p ≡ 2 mod 3 would leave x-2p divisible by 3. For x ≥ 6145 the remainder
-- is large enough for one gcd with a common multiple of 1 through 4500.
-- Lean checks both the divisibility and the searches. The finite list
-- and common multiple were generated with Python and SymPy using the
-- approach from my proof for
-- https://lefttosolve.com/p/Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H2 .

namespace Lemoine

private def wheel : ℕ := 0x38051aa59d2238b18c2dc5665a461ed3092cac465dfbbacd321bf1b0fcdf704d3b29f0373ede5ab42c14db3d796106c0e34cc684b266ab69718640c9934a788cb0b84aeced9642cf36712882148a4de604cddb2d40c258183a27741848b332ea5d24862ddf4b17b86368e901566d1531937d1adac3369202b34a41726e510acbb460f477cebe25624eb7f3081ca07e0b3ae80fb8418f006c8f778a62fd44b3759491c26c84c02cd32d1dd5bf6d594694ae5f83c48be1c52c9fa421edc984d11bb91cd02e54c519575d6bad8d4df4492a266fb790347b31a401d100c62a3ddbd765ecbe50c50b33a22978d5b26a3c1c704896b071d45f3ddfdd4203407a84db4706eaa19a4ade02399a1eb153d02f55883482525fe7f1ccdb5d196f76a569ba6ef69e846489d2e93e40247d0b126a3947034e4eca0a708f09dfc141db405426e5f04c588e3dbce27e121152ed1913ae28b51844b4c7c3834f8ddb0e45dd77a26c694907f75754a8effd3aca16276abd940543b0b697b13be203808da6192db0dbb7602421d7fff8080797ca67b6d4701d2cb11f5785f32d31324ea82f791e99705bcfd6d62fcfc622b50c1efb9c9fff9fa805e68c791d4c6c08982b0cf1708e83454f6fc74296334357d6b4157c7a4e79ad52afd6469c2bbdcbde9bd5d8e8e04d82d5218bc9514279c041925b7a01e16e1ca7f0d848b801819af5d014024ea1486a2edd490f06be7f89da4705a8db0521898b6ef49b39b049ab3749ea93fa3f58c752108a36a84393318f0f3ef1f754920b8be40ec1598d0e4739a41ad56d9d69f09cbc3a33d4ddaf62baebacc10c2303f6400ab487e242c6f7e0c31b6ad3efac7a9354728df8fb65498b0a68325fc2ecf04cb2f2ef2df61da8b7e5191c434af5c260e4511435338423d1581bbbd2647de14783a2dab5abf71b4a975f79523babd541bfae3d32e32d4e1b9ea21a6a471eef46a25a744b76a7d132d076ac64d50dd8fa36945c17a45de5c7cc826baf328b5202099c7d64c7ca4077b2e0cc791a1aa19b053f6074c4f432f1e2de5525cd10b166b8c74cf3f01c440e7449ebbc7c66f76717a82ba7dd3fd6f157af4a76260467dca06cacadd3872a2070906a285533a1b1071c5d2f64f07e5000

private def table : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => wheel % y == 0 && table n (y+1)

private lemma table_sound {n y : ℕ} (ht : table n y = true)
    {d : ℕ} (hy : y ≤ d) (hd : d < y+n) : d ∣ wheel := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [table,Bool.and_eq_true,beq_iff_eq] at ht
    rcases hy.eq_or_lt with rfl | hl
    · exact Nat.dvd_of_mod_eq_zero ht.1
    exact ih ht.2 hl (by omega)

private def wide : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => table 900 y && wide n (y+900)

private lemma wide_sound {n y : ℕ} (ht : wide n y = true)
    {d : ℕ} (hy : y ≤ d) (hd : d < y+900*n) : d ∣ wheel := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [wide,Bool.and_eq_true] at ht
    by_cases h : d < y+900
    · exact table_sound ht.1 hy h
    exact ih ht.2 (by omega) (by omega)

private lemma prime_of_check {q : ℕ} (hl : 2 ≤ q) (hu : q ≤ 4500^2)
    (hg : q.Coprime wheel) (ht : wide 5 1 = true) : q.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hl, ?_⟩
  intro d h₁ h₂ hd
  have t : Nat.sqrt q < 4501 := Nat.sqrt_lt.mpr (by omega)
  have hw : d ∣ wheel := wide_sound ht (by omega) (by omega)
  have := Nat.le_of_dvd (by decide : 0 < 1) (show d ∣ 1 by rw [← hg.gcd_eq_one]; exact Nat.dvd_gcd hd hw)
  omega


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
private lemma wheel_ok : wide 5 1 = true := by decide +kernel


private def pass (x : ℕ) : Bool := Nat.beq (Nat.gcd x wheel) 1
private def ps : List ℕ := [3,7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577,601,607,613,619,631,643,661,673,691,709]
private def seek (x : ℕ) : List ℕ → Bool
  | [] => false
  | p::qs => pass (x-2*p) || seek x qs

private def line : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, x => seek x ps && line t (x+12)

private def pad : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, x => line 256 x && pad t (x+3072)

private def Good (x : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2*p < x ∧ (x-2*p).Prime

private lemma seek_ok {x : ℕ} {qs : List ℕ} (h : seek x qs = true)
    (hp : ∀ p ∈ qs, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ 709)
    (hl : 6145 ≤ x) (hu : x ≤ 4500^2) : Good x := by
  induction qs with
  | nil => simp [seek] at h
  | cons p qs ih =>
    rw [seek, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨h₁,h₂,h₃⟩ := hp p (by simp)
      refine ⟨p,h₁,h₂,by omega,prime_of_check (by omega) (by omega) ?_ wheel_ok⟩
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_beq_eq_true h)
    exact ih h (fun p h => hp p (by simp [h]))

private lemma ps_ok : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ 709 := by
  have h : ps.all (fun p => decide (p.Prime ∧ p ≠ 2 ∧ p ≤ 709)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

private def Band (x y : ℕ) : Prop :=
  ∀ n : ℕ, x ≤ n → n < y → n % 12 = 1 → Good n

private lemma line_ok {t x : ℕ} (h : line t x = true)
    (hx : x % 12 = 1) (hl : 6145 ≤ x) (hu : x + 12*t ≤ 4500^2) :
    Band x (x+12*t) := by
  intro n hn hm hr
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [line, Bool.and_eq_true] at h
    rcases hn.eq_or_lt with rfl | ht
    · exact seek_ok h.1 ps_ok hl (by omega)
    exact ih h.2 (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxRecDepth 4000 in
private lemma pad_ok {t x : ℕ} (h : pad t x = true)
    (hx : x % 12 = 1) (hl : 6145 ≤ x) (hu : x + 3072*t ≤ 4500^2) :
    Band x (x+3072*t) := by
  intro n hn hm hr
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [pad, Bool.and_eq_true] at h
    rw [Nat.mul_succ, add_comm (3072*t), ← add_assoc] at hu hm
    by_cases ht : n < x+3072
    · have hb : x+3072 ≤ 4500^2 := (Nat.le_add_right _ _).trans hu
      exact line_ok h.1 hx hl hb n hn ht hr
    have hm' : (x+3072) % 12 = 1 := by rw [Nat.add_mod, hx]
    exact ih h.2 hm' (hl.trans (Nat.le_add_right _ _)) hu (Nat.le_of_not_gt ht) hm

private lemma link {x y z : ℕ} (l : Band x y) (r : Band y z) : Band x z := by
  intro n hn hm hr
  rcases lt_or_ge n y with ht|ht
  · exact l n hn ht hr
  exact r n ht hm hr

private def lowTest (q : ℕ) :=
  if q ≤ 80 then decide q.Prime
  else Nat.beq (q.gcd (Nat.factorial 80)) 1

private lemma low_ok {q : ℕ} (h : lowTest q = true) (hu : q ≤ 6400) : q.Prime := by
  unfold lowTest at h
  split at h
  · exact of_decide_eq_true h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by omega,?_⟩
  intro d hd hl he
  have hs : Nat.sqrt q < 81 := Nat.sqrt_lt.mpr (by omega)
  have hg : Nat.gcd q (Nat.factorial 80) = 1 := Nat.eq_of_beq_eq_true h
  have hw := Nat.dvd_gcd he (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 80))
  rw [hg] at hw
  have := Nat.eq_one_of_dvd_one hw
  omega

private def firstFew : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, x => ps.any (fun p => lowTest (x-2*p)) && firstFew t (x+12)

private lemma first_ok {t x : ℕ} (h : firstFew t x = true) (hx : x % 12 = 1) (hu : x + 12*t ≤ 6400) :
    Band x (x+12*t) := by
  intro n hn hm hr
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [firstFew, Bool.and_eq_true] at h
    rcases hn.eq_or_lt with rfl | ht
    · obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp h.1
      have q := low_ok hq (by omega)
      exact ⟨p,(ps_ok p hp).1,(ps_ok p hp).2.1,by have := q.two_le; omega,q⟩
    exact ih h.2 (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma initial : Band 13 6145 :=
  first_ok (t:=511) (x:=13) (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg0 : Band 6145 104449 :=
  pad_ok (x:=6145) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg1 : Band 104449 202753 :=
  pad_ok (x:=104449) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg2 : Band 202753 301057 :=
  pad_ok (x:=202753) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg3 : Band 301057 399361 :=
  pad_ok (x:=301057) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg4 : Band 399361 497665 :=
  pad_ok (x:=399361) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg5 : Band 497665 595969 :=
  pad_ok (x:=497665) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg6 : Band 595969 694273 :=
  pad_ok (x:=595969) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg7 : Band 694273 792577 :=
  pad_ok (x:=694273) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg8 : Band 792577 890881 :=
  pad_ok (x:=792577) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg9 : Band 890881 989185 :=
  pad_ok (x:=890881) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg10 : Band 989185 1087489 :=
  pad_ok (x:=989185) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg11 : Band 1087489 1185793 :=
  pad_ok (x:=1087489) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg12 : Band 1185793 1284097 :=
  pad_ok (x:=1185793) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg13 : Band 1284097 1382401 :=
  pad_ok (x:=1284097) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg14 : Band 1382401 1480705 :=
  pad_ok (x:=1382401) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg15 : Band 1480705 1579009 :=
  pad_ok (x:=1480705) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg16 : Band 1579009 1677313 :=
  pad_ok (x:=1579009) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg17 : Band 1677313 1775617 :=
  pad_ok (x:=1677313) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg18 : Band 1775617 1873921 :=
  pad_ok (x:=1775617) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg19 : Band 1873921 1972225 :=
  pad_ok (x:=1873921) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg20 : Band 1972225 2070529 :=
  pad_ok (x:=1972225) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg21 : Band 2070529 2168833 :=
  pad_ok (x:=2070529) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg22 : Band 2168833 2267137 :=
  pad_ok (x:=2168833) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg23 : Band 2267137 2365441 :=
  pad_ok (x:=2267137) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg24 : Band 2365441 2463745 :=
  pad_ok (x:=2365441) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg25 : Band 2463745 2562049 :=
  pad_ok (x:=2463745) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg26 : Band 2562049 2660353 :=
  pad_ok (x:=2562049) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg27 : Band 2660353 2758657 :=
  pad_ok (x:=2660353) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg28 : Band 2758657 2856961 :=
  pad_ok (x:=2758657) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg29 : Band 2856961 2955265 :=
  pad_ok (x:=2856961) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg30 : Band 2955265 3053569 :=
  pad_ok (x:=2955265) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg31 : Band 3053569 3151873 :=
  pad_ok (x:=3053569) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg32 : Band 3151873 3250177 :=
  pad_ok (x:=3151873) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg33 : Band 3250177 3348481 :=
  pad_ok (x:=3250177) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg34 : Band 3348481 3446785 :=
  pad_ok (x:=3348481) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg35 : Band 3446785 3545089 :=
  pad_ok (x:=3446785) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg36 : Band 3545089 3643393 :=
  pad_ok (x:=3545089) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg37 : Band 3643393 3741697 :=
  pad_ok (x:=3643393) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg38 : Band 3741697 3840001 :=
  pad_ok (x:=3741697) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg39 : Band 3840001 3938305 :=
  pad_ok (x:=3840001) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg40 : Band 3938305 4036609 :=
  pad_ok (x:=3938305) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg41 : Band 4036609 4134913 :=
  pad_ok (x:=4036609) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg42 : Band 4134913 4233217 :=
  pad_ok (x:=4134913) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg43 : Band 4233217 4331521 :=
  pad_ok (x:=4233217) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg44 : Band 4331521 4429825 :=
  pad_ok (x:=4331521) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg45 : Band 4429825 4528129 :=
  pad_ok (x:=4429825) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg46 : Band 4528129 4626433 :=
  pad_ok (x:=4528129) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg47 : Band 4626433 4724737 :=
  pad_ok (x:=4626433) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg48 : Band 4724737 4823041 :=
  pad_ok (x:=4724737) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg49 : Band 4823041 4921345 :=
  pad_ok (x:=4823041) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg50 : Band 4921345 5019649 :=
  pad_ok (x:=4921345) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg51 : Band 5019649 5117953 :=
  pad_ok (x:=5019649) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg52 : Band 5117953 5216257 :=
  pad_ok (x:=5117953) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg53 : Band 5216257 5314561 :=
  pad_ok (x:=5216257) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg54 : Band 5314561 5412865 :=
  pad_ok (x:=5314561) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg55 : Band 5412865 5511169 :=
  pad_ok (x:=5412865) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg56 : Band 5511169 5609473 :=
  pad_ok (x:=5511169) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg57 : Band 5609473 5707777 :=
  pad_ok (x:=5609473) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg58 : Band 5707777 5806081 :=
  pad_ok (x:=5707777) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg59 : Band 5806081 5904385 :=
  pad_ok (x:=5806081) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg60 : Band 5904385 6002689 :=
  pad_ok (x:=5904385) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg61 : Band 6002689 6100993 :=
  pad_ok (x:=6002689) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg62 : Band 6100993 6199297 :=
  pad_ok (x:=6100993) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg63 : Band 6199297 6297601 :=
  pad_ok (x:=6199297) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg64 : Band 6297601 6395905 :=
  pad_ok (x:=6297601) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg65 : Band 6395905 6494209 :=
  pad_ok (x:=6395905) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg66 : Band 6494209 6592513 :=
  pad_ok (x:=6494209) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg67 : Band 6592513 6690817 :=
  pad_ok (x:=6592513) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg68 : Band 6690817 6789121 :=
  pad_ok (x:=6690817) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg69 : Band 6789121 6887425 :=
  pad_ok (x:=6789121) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg70 : Band 6887425 6985729 :=
  pad_ok (x:=6887425) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg71 : Band 6985729 7084033 :=
  pad_ok (x:=6985729) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg72 : Band 7084033 7182337 :=
  pad_ok (x:=7084033) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg73 : Band 7182337 7280641 :=
  pad_ok (x:=7182337) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg74 : Band 7280641 7378945 :=
  pad_ok (x:=7280641) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg75 : Band 7378945 7477249 :=
  pad_ok (x:=7378945) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg76 : Band 7477249 7575553 :=
  pad_ok (x:=7477249) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg77 : Band 7575553 7673857 :=
  pad_ok (x:=7575553) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg78 : Band 7673857 7772161 :=
  pad_ok (x:=7673857) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg79 : Band 7772161 7870465 :=
  pad_ok (x:=7772161) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg80 : Band 7870465 7968769 :=
  pad_ok (x:=7870465) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg81 : Band 7968769 8067073 :=
  pad_ok (x:=7968769) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg82 : Band 8067073 8165377 :=
  pad_ok (x:=8067073) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg83 : Band 8165377 8263681 :=
  pad_ok (x:=8165377) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg84 : Band 8263681 8361985 :=
  pad_ok (x:=8263681) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg85 : Band 8361985 8460289 :=
  pad_ok (x:=8361985) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg86 : Band 8460289 8558593 :=
  pad_ok (x:=8460289) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg87 : Band 8558593 8656897 :=
  pad_ok (x:=8558593) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg88 : Band 8656897 8755201 :=
  pad_ok (x:=8656897) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg89 : Band 8755201 8853505 :=
  pad_ok (x:=8755201) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg90 : Band 8853505 8951809 :=
  pad_ok (x:=8853505) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg91 : Band 8951809 9050113 :=
  pad_ok (x:=8951809) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg92 : Band 9050113 9148417 :=
  pad_ok (x:=9050113) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg93 : Band 9148417 9246721 :=
  pad_ok (x:=9148417) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg94 : Band 9246721 9345025 :=
  pad_ok (x:=9246721) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg95 : Band 9345025 9443329 :=
  pad_ok (x:=9345025) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg96 : Band 9443329 9541633 :=
  pad_ok (x:=9443329) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg97 : Band 9541633 9639937 :=
  pad_ok (x:=9541633) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg98 : Band 9639937 9738241 :=
  pad_ok (x:=9639937) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg99 : Band 9738241 9836545 :=
  pad_ok (x:=9738241) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg100 : Band 9836545 9934849 :=
  pad_ok (x:=9836545) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg101 : Band 9934849 10033153 :=
  pad_ok (x:=9934849) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg102 : Band 10033153 10131457 :=
  pad_ok (x:=10033153) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg103 : Band 10131457 10229761 :=
  pad_ok (x:=10131457) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg104 : Band 10229761 10328065 :=
  pad_ok (x:=10229761) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg105 : Band 10328065 10426369 :=
  pad_ok (x:=10328065) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg106 : Band 10426369 10524673 :=
  pad_ok (x:=10426369) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg107 : Band 10524673 10622977 :=
  pad_ok (x:=10524673) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg108 : Band 10622977 10721281 :=
  pad_ok (x:=10622977) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg109 : Band 10721281 10819585 :=
  pad_ok (x:=10721281) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg110 : Band 10819585 10917889 :=
  pad_ok (x:=10819585) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg111 : Band 10917889 11016193 :=
  pad_ok (x:=10917889) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg112 : Band 11016193 11114497 :=
  pad_ok (x:=11016193) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg113 : Band 11114497 11212801 :=
  pad_ok (x:=11114497) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg114 : Band 11212801 11311105 :=
  pad_ok (x:=11212801) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg115 : Band 11311105 11409409 :=
  pad_ok (x:=11311105) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg116 : Band 11409409 11507713 :=
  pad_ok (x:=11409409) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg117 : Band 11507713 11606017 :=
  pad_ok (x:=11507713) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg118 : Band 11606017 11704321 :=
  pad_ok (x:=11606017) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg119 : Band 11704321 11802625 :=
  pad_ok (x:=11704321) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg120 : Band 11802625 11900929 :=
  pad_ok (x:=11802625) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg121 : Band 11900929 11999233 :=
  pad_ok (x:=11900929) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg122 : Band 11999233 12097537 :=
  pad_ok (x:=11999233) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg123 : Band 12097537 12195841 :=
  pad_ok (x:=12097537) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg124 : Band 12195841 12294145 :=
  pad_ok (x:=12195841) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg125 : Band 12294145 12392449 :=
  pad_ok (x:=12294145) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg126 : Band 12392449 12490753 :=
  pad_ok (x:=12392449) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg127 : Band 12490753 12589057 :=
  pad_ok (x:=12490753) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg128 : Band 12589057 12687361 :=
  pad_ok (x:=12589057) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg129 : Band 12687361 12785665 :=
  pad_ok (x:=12687361) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg130 : Band 12785665 12883969 :=
  pad_ok (x:=12785665) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg131 : Band 12883969 12982273 :=
  pad_ok (x:=12883969) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg132 : Band 12982273 13080577 :=
  pad_ok (x:=12982273) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg133 : Band 13080577 13178881 :=
  pad_ok (x:=13080577) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg134 : Band 13178881 13277185 :=
  pad_ok (x:=13178881) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg135 : Band 13277185 13375489 :=
  pad_ok (x:=13277185) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg136 : Band 13375489 13473793 :=
  pad_ok (x:=13375489) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg137 : Band 13473793 13572097 :=
  pad_ok (x:=13473793) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg138 : Band 13572097 13670401 :=
  pad_ok (x:=13572097) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg139 : Band 13670401 13768705 :=
  pad_ok (x:=13670401) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg140 : Band 13768705 13867009 :=
  pad_ok (x:=13768705) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg141 : Band 13867009 13965313 :=
  pad_ok (x:=13867009) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg142 : Band 13965313 14063617 :=
  pad_ok (x:=13965313) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg143 : Band 14063617 14161921 :=
  pad_ok (x:=14063617) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg144 : Band 14161921 14260225 :=
  pad_ok (x:=14161921) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg145 : Band 14260225 14358529 :=
  pad_ok (x:=14260225) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg146 : Band 14358529 14456833 :=
  pad_ok (x:=14358529) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg147 : Band 14456833 14555137 :=
  pad_ok (x:=14456833) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg148 : Band 14555137 14653441 :=
  pad_ok (x:=14555137) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg149 : Band 14653441 14751745 :=
  pad_ok (x:=14653441) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg150 : Band 14751745 14850049 :=
  pad_ok (x:=14751745) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg151 : Band 14850049 14948353 :=
  pad_ok (x:=14850049) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg152 : Band 14948353 15046657 :=
  pad_ok (x:=14948353) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg153 : Band 15046657 15144961 :=
  pad_ok (x:=15046657) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg154 : Band 15144961 15243265 :=
  pad_ok (x:=15144961) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg155 : Band 15243265 15341569 :=
  pad_ok (x:=15243265) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg156 : Band 15341569 15439873 :=
  pad_ok (x:=15341569) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg157 : Band 15439873 15538177 :=
  pad_ok (x:=15439873) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg158 : Band 15538177 15636481 :=
  pad_ok (x:=15538177) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg159 : Band 15636481 15734785 :=
  pad_ok (x:=15636481) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg160 : Band 15734785 15833089 :=
  pad_ok (x:=15734785) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg161 : Band 15833089 15931393 :=
  pad_ok (x:=15833089) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg162 : Band 15931393 16029697 :=
  pad_ok (x:=15931393) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg163 : Band 16029697 16128001 :=
  pad_ok (x:=16029697) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg164 : Band 16128001 16226305 :=
  pad_ok (x:=16128001) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg165 : Band 16226305 16324609 :=
  pad_ok (x:=16226305) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg166 : Band 16324609 16422913 :=
  pad_ok (x:=16324609) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg167 : Band 16422913 16521217 :=
  pad_ok (x:=16422913) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg168 : Band 16521217 16619521 :=
  pad_ok (x:=16521217) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg169 : Band 16619521 16717825 :=
  pad_ok (x:=16619521) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg170 : Band 16717825 16816129 :=
  pad_ok (x:=16717825) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg171 : Band 16816129 16914433 :=
  pad_ok (x:=16816129) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg172 : Band 16914433 17012737 :=
  pad_ok (x:=16914433) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg173 : Band 17012737 17111041 :=
  pad_ok (x:=17012737) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg174 : Band 17111041 17209345 :=
  pad_ok (x:=17111041) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg175 : Band 17209345 17307649 :=
  pad_ok (x:=17209345) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg176 : Band 17307649 17405953 :=
  pad_ok (x:=17307649) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg177 : Band 17405953 17504257 :=
  pad_ok (x:=17405953) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg178 : Band 17504257 17602561 :=
  pad_ok (x:=17504257) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg179 : Band 17602561 17700865 :=
  pad_ok (x:=17602561) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg180 : Band 17700865 17799169 :=
  pad_ok (x:=17700865) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg181 : Band 17799169 17897473 :=
  pad_ok (x:=17799169) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg182 : Band 17897473 17995777 :=
  pad_ok (x:=17897473) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg183 : Band 17995777 18094081 :=
  pad_ok (x:=17995777) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg184 : Band 18094081 18192385 :=
  pad_ok (x:=18094081) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg185 : Band 18192385 18290689 :=
  pad_ok (x:=18192385) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg186 : Band 18290689 18388993 :=
  pad_ok (x:=18290689) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg187 : Band 18388993 18487297 :=
  pad_ok (x:=18388993) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg188 : Band 18487297 18585601 :=
  pad_ok (x:=18487297) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg189 : Band 18585601 18683905 :=
  pad_ok (x:=18585601) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg190 : Band 18683905 18782209 :=
  pad_ok (x:=18683905) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg191 : Band 18782209 18880513 :=
  pad_ok (x:=18782209) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg192 : Band 18880513 18978817 :=
  pad_ok (x:=18880513) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg193 : Band 18978817 19077121 :=
  pad_ok (x:=18978817) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg194 : Band 19077121 19175425 :=
  pad_ok (x:=19077121) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg195 : Band 19175425 19273729 :=
  pad_ok (x:=19175425) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg196 : Band 19273729 19372033 :=
  pad_ok (x:=19273729) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg197 : Band 19372033 19470337 :=
  pad_ok (x:=19372033) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg198 : Band 19470337 19568641 :=
  pad_ok (x:=19470337) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg199 : Band 19568641 19666945 :=
  pad_ok (x:=19568641) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg200 : Band 19666945 19765249 :=
  pad_ok (x:=19666945) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg201 : Band 19765249 19863553 :=
  pad_ok (x:=19765249) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg202 : Band 19863553 19961857 :=
  pad_ok (x:=19863553) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma seg203 : Band 19961857 20060161 :=
  pad_ok (x:=19961857) (t:=32) (by decide +kernel) (by decide) (by decide) (by decide)

private lemma all_ok : Band 13 20060161 :=
  link initial (link (link (link (link (link (link (link seg0 (link seg1 seg2)) (link seg3 (link seg4 seg5))) (link (link seg6 (link seg7 seg8)) (link seg9 (link seg10 seg11)))) (link (link (link seg12 (link seg13 seg14)) (link seg15 (link seg16 seg17))) (link (link seg18 (link seg19 seg20)) (link (link seg21 seg22) (link seg23 seg24))))) (link (link (link (link seg25 (link seg26 seg27)) (link seg28 (link seg29 seg30))) (link (link seg31 (link seg32 seg33)) (link (link seg34 seg35) (link seg36 seg37)))) (link (link (link seg38 (link seg39 seg40)) (link seg41 (link seg42 seg43))) (link (link seg44 (link seg45 seg46)) (link (link seg47 seg48) (link seg49 seg50)))))) (link (link (link (link (link seg51 (link seg52 seg53)) (link seg54 (link seg55 seg56))) (link (link seg57 (link seg58 seg59)) (link seg60 (link seg61 seg62)))) (link (link (link seg63 (link seg64 seg65)) (link seg66 (link seg67 seg68))) (link (link seg69 (link seg70 seg71)) (link (link seg72 seg73) (link seg74 seg75))))) (link (link (link (link seg76 (link seg77 seg78)) (link seg79 (link seg80 seg81))) (link (link seg82 (link seg83 seg84)) (link (link seg85 seg86) (link seg87 seg88)))) (link (link (link seg89 (link seg90 seg91)) (link seg92 (link seg93 seg94))) (link (link seg95 (link seg96 seg97)) (link (link seg98 seg99) (link seg100 seg101))))))) (link (link (link (link (link (link seg102 (link seg103 seg104)) (link seg105 (link seg106 seg107))) (link (link seg108 (link seg109 seg110)) (link seg111 (link seg112 seg113)))) (link (link (link seg114 (link seg115 seg116)) (link seg117 (link seg118 seg119))) (link (link seg120 (link seg121 seg122)) (link (link seg123 seg124) (link seg125 seg126))))) (link (link (link (link seg127 (link seg128 seg129)) (link seg130 (link seg131 seg132))) (link (link seg133 (link seg134 seg135)) (link (link seg136 seg137) (link seg138 seg139)))) (link (link (link seg140 (link seg141 seg142)) (link seg143 (link seg144 seg145))) (link (link seg146 (link seg147 seg148)) (link (link seg149 seg150) (link seg151 seg152)))))) (link (link (link (link (link seg153 (link seg154 seg155)) (link seg156 (link seg157 seg158))) (link (link seg159 (link seg160 seg161)) (link seg162 (link seg163 seg164)))) (link (link (link seg165 (link seg166 seg167)) (link seg168 (link seg169 seg170))) (link (link seg171 (link seg172 seg173)) (link (link seg174 seg175) (link seg176 seg177))))) (link (link (link (link seg178 (link seg179 seg180)) (link seg181 (link seg182 seg183))) (link (link seg184 (link seg185 seg186)) (link (link seg187 seg188) (link seg189 seg190)))) (link (link (link seg191 (link seg192 seg193)) (link seg194 (link seg195 seg196))) (link (link seg197 (link seg198 seg199)) (link (link seg200 seg201) (link seg202 seg203))))))))

end Lemoine

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R2.H1 := by
  intro n hn hu hm _
  exact Lemoine.all_ok (2*n+1) (by omega) (by omega) (by omega)
