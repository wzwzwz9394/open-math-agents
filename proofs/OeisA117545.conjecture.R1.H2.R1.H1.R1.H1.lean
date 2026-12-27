import OMAReductions.R_OeisA117545_conjecture_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

-- Step OeisA117545.conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA117545.conjecture.R1.H2.R1.H1.R1
-- Credit: @Stewasev

private lemma zmod_sq {p a e e2 r s : ℕ} (h : (a : ZMod p) ^ e = (r : ZMod p))
    (he : e2 = e + e) (hs : (r * r) % p = s) :
    (a : ZMod p) ^ e2 = (s : ZMod p) := by
  rw [he, pow_add, h, ← Nat.cast_mul, ← ZMod.natCast_mod, hs]

private lemma zmod_mul {p a e1 e2 e3 r1 r2 s : ℕ}
    (h1 : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (h2 : (a : ZMod p) ^ e2 = (r2 : ZMod p))
    (he : e3 = e1 + e2) (hs : (r1 * r2) % p = s) :
    (a : ZMod p) ^ e3 = (s : ZMod p) := by
  rw [he, pow_add, h1, h2, ← Nat.cast_mul, ← ZMod.natCast_mod, hs]

private lemma zmod_natCast_ne_one {m n : ℕ} [Fact (1 < m)] (h : n % m ≠ 1) :
    ((n : ℕ) : ZMod m) ≠ 1 := by
  intro heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_one] at hv
  exact h hv

private lemma pow2_0 : (2 : ZMod 741239451810901) ^ (1 : ℕ) = ((2 : ℕ) : ZMod 741239451810901) := by simp
private lemma pow2_1 : (2 : ZMod 741239451810901) ^ (2 : ℕ) = ((4 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_0 (by norm_num) (by norm_num)
private lemma pow2_2 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_1 (by norm_num) (by norm_num)
private lemma pow2_3 : (2 : ZMod 741239451810901) ^ (8 : ℕ) = ((256 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_2 (by norm_num) (by norm_num)
private lemma pow2_4 : (2 : ZMod 741239451810901) ^ (16 : ℕ) = ((65536 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_3 (by norm_num) (by norm_num)
private lemma pow2_5 : (2 : ZMod 741239451810901) ^ (32 : ℕ) = ((4294967296 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_4 (by norm_num) (by norm_num)
private lemma pow2_6 : (2 : ZMod 741239451810901) ^ (64 : ℕ) = ((259075943469330 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_5 (by norm_num) (by norm_num)
private lemma pow2_7 : (2 : ZMod 741239451810901) ^ (128 : ℕ) = ((28201150678217 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_6 (by norm_num) (by norm_num)
private lemma pow2_8 : (2 : ZMod 741239451810901) ^ (256 : ℕ) = ((392557407904481 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_7 (by norm_num) (by norm_num)
private lemma pow2_9 : (2 : ZMod 741239451810901) ^ (512 : ℕ) = ((244257826049973 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_8 (by norm_num) (by norm_num)
private lemma pow2_10 : (2 : ZMod 741239451810901) ^ (1024 : ℕ) = ((235173920416728 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_9 (by norm_num) (by norm_num)
private lemma pow2_11 : (2 : ZMod 741239451810901) ^ (2048 : ℕ) = ((425313227154553 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_10 (by norm_num) (by norm_num)
private lemma pow2_12 : (2 : ZMod 741239451810901) ^ (4096 : ℕ) = ((125366668134726 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_11 (by norm_num) (by norm_num)
private lemma pow2_13 : (2 : ZMod 741239451810901) ^ (8192 : ℕ) = ((68637340056803 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_12 (by norm_num) (by norm_num)
private lemma pow2_14 : (2 : ZMod 741239451810901) ^ (16384 : ℕ) = ((680880241269329 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_13 (by norm_num) (by norm_num)
private lemma pow2_15 : (2 : ZMod 741239451810901) ^ (32768 : ℕ) = ((277418449060094 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_14 (by norm_num) (by norm_num)
private lemma pow2_16 : (2 : ZMod 741239451810901) ^ (65536 : ℕ) = ((204670664776688 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_15 (by norm_num) (by norm_num)
private lemma pow2_17 : (2 : ZMod 741239451810901) ^ (131072 : ℕ) = ((207147563605362 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_16 (by norm_num) (by norm_num)
private lemma pow2_18 : (2 : ZMod 741239451810901) ^ (262144 : ℕ) = ((56248803362272 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_17 (by norm_num) (by norm_num)
private lemma pow2_19 : (2 : ZMod 741239451810901) ^ (524288 : ℕ) = ((378837152186495 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_18 (by norm_num) (by norm_num)
private lemma pow2_20 : (2 : ZMod 741239451810901) ^ (1048576 : ℕ) = ((709835032376269 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_19 (by norm_num) (by norm_num)
private lemma pow2_21 : (2 : ZMod 741239451810901) ^ (2097152 : ℕ) = ((367740626415821 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_20 (by norm_num) (by norm_num)
private lemma pow2_22 : (2 : ZMod 741239451810901) ^ (4194304 : ℕ) = ((495941120236825 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_21 (by norm_num) (by norm_num)
private lemma pow2_23 : (2 : ZMod 741239451810901) ^ (8388608 : ℕ) = ((446115658703787 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_22 (by norm_num) (by norm_num)
private lemma pow2_24 : (2 : ZMod 741239451810901) ^ (16777216 : ℕ) = ((728533522698939 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_23 (by norm_num) (by norm_num)
private lemma pow2_25 : (2 : ZMod 741239451810901) ^ (33554432 : ℕ) = ((553358516288356 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_24 (by norm_num) (by norm_num)
private lemma pow2_26 : (2 : ZMod 741239451810901) ^ (67108864 : ℕ) = ((25981315995688 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_25 (by norm_num) (by norm_num)
private lemma pow2_27 : (2 : ZMod 741239451810901) ^ (134217728 : ℕ) = ((61788752270466 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_26 (by norm_num) (by norm_num)
private lemma pow2_28 : (2 : ZMod 741239451810901) ^ (268435456 : ℕ) = ((653443374016958 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_27 (by norm_num) (by norm_num)
private lemma pow2_29 : (2 : ZMod 741239451810901) ^ (536870912 : ℕ) = ((508930761107928 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_28 (by norm_num) (by norm_num)
private lemma pow2_30 : (2 : ZMod 741239451810901) ^ (1073741824 : ℕ) = ((362717343764586 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_29 (by norm_num) (by norm_num)
private lemma pow2_31 : (2 : ZMod 741239451810901) ^ (2147483648 : ℕ) = ((586993696174544 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_30 (by norm_num) (by norm_num)
private lemma pow2_32 : (2 : ZMod 741239451810901) ^ (4294967296 : ℕ) = ((679800441171305 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_31 (by norm_num) (by norm_num)
private lemma pow2_33 : (2 : ZMod 741239451810901) ^ (8589934592 : ℕ) = ((100418387985008 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_32 (by norm_num) (by norm_num)
private lemma pow2_34 : (2 : ZMod 741239451810901) ^ (17179869184 : ℕ) = ((307538680771204 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_33 (by norm_num) (by norm_num)
private lemma pow2_35 : (2 : ZMod 741239451810901) ^ (34359738368 : ℕ) = ((327216350777782 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_34 (by norm_num) (by norm_num)
private lemma pow2_36 : (2 : ZMod 741239451810901) ^ (68719476736 : ℕ) = ((472051805725235 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_35 (by norm_num) (by norm_num)
private lemma pow2_37 : (2 : ZMod 741239451810901) ^ (137438953472 : ℕ) = ((539449634112310 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_36 (by norm_num) (by norm_num)
private lemma pow2_38 : (2 : ZMod 741239451810901) ^ (274877906944 : ℕ) = ((344884373596022 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_37 (by norm_num) (by norm_num)
private lemma pow2_39 : (2 : ZMod 741239451810901) ^ (549755813888 : ℕ) = ((225466447333894 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_38 (by norm_num) (by norm_num)
private lemma pow2_40 : (2 : ZMod 741239451810901) ^ (1099511627776 : ℕ) = ((472599558201544 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_39 (by norm_num) (by norm_num)
private lemma pow2_41 : (2 : ZMod 741239451810901) ^ (2199023255552 : ℕ) = ((404369506748681 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_40 (by norm_num) (by norm_num)
private lemma pow2_42 : (2 : ZMod 741239451810901) ^ (4398046511104 : ℕ) = ((511876213684272 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_41 (by norm_num) (by norm_num)
private lemma pow2_43 : (2 : ZMod 741239451810901) ^ (8796093022208 : ℕ) = ((561168743223357 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_42 (by norm_num) (by norm_num)
private lemma pow2_44 : (2 : ZMod 741239451810901) ^ (17592186044416 : ℕ) = ((131916693566420 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_43 (by norm_num) (by norm_num)
private lemma pow2_45 : (2 : ZMod 741239451810901) ^ (35184372088832 : ℕ) = ((409007576424955 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_44 (by norm_num) (by norm_num)
private lemma pow2_46 : (2 : ZMod 741239451810901) ^ (70368744177664 : ℕ) = ((654210152824921 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_45 (by norm_num) (by norm_num)
private lemma pow2_47 : (2 : ZMod 741239451810901) ^ (140737488355328 : ℕ) = ((353452366362421 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_46 (by norm_num) (by norm_num)
private lemma pow2_48 : (2 : ZMod 741239451810901) ^ (281474976710656 : ℕ) = ((402476574784729 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_47 (by norm_num) (by norm_num)
private lemma pow2_49 : (2 : ZMod 741239451810901) ^ (562949953421312 : ℕ) = ((101300363965459 : ℕ) : ZMod 741239451810901) := zmod_sq pow2_48 (by norm_num) (by norm_num)

private lemma pow_pm1 : (2 : ZMod 741239451810901) ^ (741239451810900 : ℕ) = ((1 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (20 : ℕ) = ((1048576 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_4 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (84 : ℕ) = ((263607860012085 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_6 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (1108 : ℕ) = ((186868648868156 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_10 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (3156 : ℕ) = ((587425031508239 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_11 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (7252 : ℕ) = ((15985761793936 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_12 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (15444 : ℕ) = ((503296879841640 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_13 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (31828 : ℕ) = ((396265177158839 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_14 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (64596 : ℕ) = ((146077352867370 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_15 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (130132 : ℕ) = ((733670621654 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_16 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (261204 : ℕ) = ((537024110879349 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_17 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (523348 : ℕ) = ((124470781017272 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_18 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (1571924 : ℕ) = ((318340261767367 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_20 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (3669076 : ℕ) = ((602395678310444 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_21 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (37223508 : ℕ) = ((341326852060184 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_25 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (1110965332 : ℕ) = ((38591328056736 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_30 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (5405932628 : ℕ) = ((667152681758981 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_32 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (13995867220 : ℕ) = ((239811066877911 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_33 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (31175736404 : ℕ) = ((531661203781214 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_34 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (168614689876 : ℕ) = ((363548958490349 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_37 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (2367637945428 : ℕ) = ((314078062631137 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_41 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (37552010034260 : ℕ) = ((315705358823379 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_45 (by norm_num) (by norm_num)
  have h22 : (2 : ZMod 741239451810901) ^ (178289498389588 : ℕ) = ((696730800836318 : ℕ) : ZMod 741239451810901) := zmod_mul h21 pow2_47 (by norm_num) (by norm_num)
  have h23 : (2 : ZMod 741239451810901) ^ (741239451810900 : ℕ) = ((1 : ℕ) : ZMod 741239451810901) := zmod_mul h22 pow2_49 (by norm_num) (by norm_num)
  exact h23

private lemma pow_q_2 : (2 : ZMod 741239451810901) ^ (370619725905450 : ℕ) = ((741239451810900 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (2 : ℕ) = ((4 : ℕ) : ZMod 741239451810901) := pow2_1
  have h1 : (2 : ZMod 741239451810901) ^ (10 : ℕ) = ((1024 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_3 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (42 : ℕ) = ((4398046511104 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_5 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (554 : ℕ) = ((588337265662251 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_9 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (1578 : ℕ) = ((717360577000119 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_10 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (3626 : ℕ) = ((585452176520816 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_11 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (7722 : ℕ) = ((380833547605242 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_12 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (15914 : ℕ) = ((9864834332371 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_13 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (32298 : ℕ) = ((480157750680518 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_14 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (65066 : ℕ) = ((74721501423139 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_15 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (130602 : ℕ) = ((432597289835030 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_16 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (261674 : ℕ) = ((201876565417036 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_17 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (785962 : ℕ) = ((612996262863819 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_19 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (1834538 : ℕ) = ((333939856599732 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_20 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (18611754 : ℕ) = ((305310843738063 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_24 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (555482666 : ℕ) = ((22298090648122 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_29 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (2702966314 : ℕ) = ((739703538073020 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_31 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (6997933610 : ℕ) = ((339002792026473 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_32 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (15587868202 : ℕ) = ((566370940820533 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_33 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (84307344938 : ℕ) = ((592361264547450 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_36 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (1183818972714 : ℕ) = ((576379203028952 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_40 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (18776005017130 : ℕ) = ((556408825783095 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_44 (by norm_num) (by norm_num)
  have h22 : (2 : ZMod 741239451810901) ^ (89144749194794 : ℕ) = ((616868492993358 : ℕ) : ZMod 741239451810901) := zmod_mul h21 pow2_46 (by norm_num) (by norm_num)
  have h23 : (2 : ZMod 741239451810901) ^ (370619725905450 : ℕ) = ((741239451810900 : ℕ) : ZMod 741239451810901) := zmod_mul h22 pow2_48 (by norm_num) (by norm_num)
  exact h23

private lemma pow_q_3 : (2 : ZMod 741239451810901) ^ (247079817270300 : ℕ) = ((298757069976919 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (12 : ℕ) = ((4096 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_3 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (28 : ℕ) = ((268435456 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_4 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (1052 : ℕ) = ((478502634039633 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_10 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (5148 : ℕ) = ((393792140259102 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_12 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (21532 : ℕ) = ((681081416949215 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_14 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (87068 : ℕ) = ((483642592445454 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_16 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (349212 : ℕ) = ((526434364266399 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_18 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (873500 : ℕ) = ((681271171594258 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_19 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (1922076 : ℕ) = ((531974516645148 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_20 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (4019228 : ℕ) = ((91079147578455 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_21 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (12407836 : ℕ) = ((567856235742369 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_23 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (1086149660 : ℕ) = ((714757339733808 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_30 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (3233633308 : ℕ) = ((172050673190708 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_31 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (7528600604 : ℕ) = ((494860349823635 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_32 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (16118535196 : ℕ) = ((407539355539522 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_33 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (33298404380 : ℕ) = ((673976691282700 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_34 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (102017881116 : ℕ) = ((663111029726569 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_36 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (239456834588 : ℕ) = ((527539753672332 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_37 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (789212648476 : ℕ) = ((515946637645049 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_39 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (35973584737308 : ℕ) = ((229512195553535 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_45 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (106342328914972 : ℕ) = ((181737849790982 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_46 (by norm_num) (by norm_num)
  have h22 : (2 : ZMod 741239451810901) ^ (247079817270300 : ℕ) = ((298757069976919 : ℕ) : ZMod 741239451810901) := zmod_mul h21 pow2_47 (by norm_num) (by norm_num)
  exact h22

private lemma pow_q_5 : (2 : ZMod 741239451810901) ^ (148247890362180 : ℕ) = ((477924742809679 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (68 : ℕ) = ((439017836454775 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_6 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (324 : ℕ) = ((260376448700435 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_8 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (836 : ℕ) = ((50903032960490 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_9 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (1860 : ℕ) = ((529323606375572 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_10 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (3908 : ℕ) = ((639922189509561 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_11 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (8004 : ℕ) = ((379092222426513 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_12 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (16196 : ℕ) = ((593252429294496 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_13 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (32580 : ℕ) = ((80202091564979 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_14 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (65348 : ℕ) = ((247734339152565 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_15 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (130884 : ℕ) = ((306398369726387 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_16 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (261956 : ℕ) = ((69465025752801 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_17 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (524100 : ℕ) = ((4823511809738 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_18 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (1572676 : ℕ) = ((349883775310807 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_20 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (5766980 : ℕ) = ((48154939879487 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_22 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (14155588 : ℕ) = ((554689762917373 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_23 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (47710020 : ℕ) = ((125328087799930 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_25 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (114818884 : ℕ) = ((566355098925554 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_26 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (651689796 : ℕ) = ((509816637670773 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_29 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (2799173444 : ℕ) = ((403202071215615 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_31 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (19979042628 : ℕ) = ((714234800634932 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_34 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (88698519364 : ℕ) = ((671464816383833 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_36 (by norm_num) (by norm_num)
  have h22 : (2 : ZMod 741239451810901) ^ (363576426308 : ℕ) = ((334918144617447 : ℕ) : ZMod 741239451810901) := zmod_mul h21 pow2_38 (by norm_num) (by norm_num)
  have h23 : (2 : ZMod 741239451810901) ^ (913332240196 : ℕ) = ((2392673086893 : ℕ) : ZMod 741239451810901) := zmod_mul h22 pow2_39 (by norm_num) (by norm_num)
  have h24 : (2 : ZMod 741239451810901) ^ (3112355495748 : ℕ) = ((541687818586027 : ℕ) : ZMod 741239451810901) := zmod_mul h23 pow2_41 (by norm_num) (by norm_num)
  have h25 : (2 : ZMod 741239451810901) ^ (7510402006852 : ℕ) = ((573703996900788 : ℕ) : ZMod 741239451810901) := zmod_mul h24 pow2_42 (by norm_num) (by norm_num)
  have h26 : (2 : ZMod 741239451810901) ^ (148247890362180 : ℕ) = ((477924742809679 : ℕ) : ZMod 741239451810901) := zmod_mul h25 pow2_47 (by norm_num) (by norm_num)
  exact h26

private lemma pow_q_7 : (2 : ZMod 741239451810901) ^ (105891350258700 : ℕ) = ((2462589540900 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (12 : ℕ) = ((4096 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_3 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (1036 : ℕ) = ((402330124557489 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_10 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (9228 : ℕ) = ((569853197799204 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_13 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (74764 : ℕ) = ((211479009033419 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_16 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (1123340 : ℕ) = ((43571683260516 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_20 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (5317644 : ℕ) = ((285451435522037 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_22 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (1079059468 : ℕ) = ((71758558279670 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_30 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (3226543116 : ℕ) = ((48921531014170 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_31 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (11816477708 : ℕ) = ((513859244509577 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_33 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (28996346892 : ℕ) = ((727488871404346 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_34 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (63356085260 : ℕ) = ((448943455910035 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_35 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (338233992204 : ℕ) = ((710230125005095 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_38 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (35522606081036 : ℕ) = ((106545282049329 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_45 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (105891350258700 : ℕ) = ((2462589540900 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_46 (by norm_num) (by norm_num)
  exact h14

private lemma pow_q_43 : (2 : ZMod 741239451810901) ^ (17238126786300 : ℕ) = ((659840612836207 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (12 : ℕ) = ((4096 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_3 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (28 : ℕ) = ((268435456 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_4 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (60 : ℕ) = ((294157040895921 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_5 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (124 : ℕ) = ((511364695037383 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_6 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (252 : ℕ) = ((163517235208574 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_7 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (764 : ℕ) = ((311176448869972 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_9 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (1788 : ℕ) = ((699820620066665 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_10 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (5884 : ℕ) = ((242257741188661 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_12 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (14076 : ℕ) = ((429349239030728 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_13 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (30460 : ℕ) = ((727219639868109 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_14 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (292604 : ℕ) = ((692251731834834 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_18 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (816892 : ℕ) = ((364148025701995 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_19 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (2914044 : ℕ) = ((235636983519052 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_21 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (7108348 : ℕ) = ((193395454125436 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_22 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (275543804 : ℕ) = ((203677333069325 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_28 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (2423027452 : ℕ) = ((456215195464829 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_31 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (6717994748 : ℕ) = ((338119969812653 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_32 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (23897863932 : ℕ) = ((231796553322435 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_34 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (58257602300 : ℕ) = ((86991126299920 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_35 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (195696555772 : ℕ) = ((657291369073703 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_37 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (745452369660 : ℕ) = ((21751303571677 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_39 (by norm_num) (by norm_num)
  have h22 : (2 : ZMod 741239451810901) ^ (1844963997436 : ℕ) = ((349563840175312 : ℕ) : ZMod 741239451810901) := zmod_mul h21 pow2_40 (by norm_num) (by norm_num)
  have h23 : (2 : ZMod 741239451810901) ^ (4043987252988 : ℕ) = ((66416159857359 : ℕ) : ZMod 741239451810901) := zmod_mul h22 pow2_41 (by norm_num) (by norm_num)
  have h24 : (2 : ZMod 741239451810901) ^ (8442033764092 : ℕ) = ((283840052803039 : ℕ) : ZMod 741239451810901) := zmod_mul h23 pow2_42 (by norm_num) (by norm_num)
  have h25 : (2 : ZMod 741239451810901) ^ (17238126786300 : ℕ) = ((659840612836207 : ℕ) : ZMod 741239451810901) := zmod_mul h24 pow2_43 (by norm_num) (by norm_num)
  exact h25

private lemma pow_q_73 : (2 : ZMod 741239451810901) ^ (10153965093300 : ℕ) = ((709283083848859 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (20 : ℕ) = ((1048576 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_4 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (52 : ℕ) = ((56162916505090 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_5 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (180 : ℕ) = ((655567216658872 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_7 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (436 : ℕ) = ((435507342824536 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_8 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (33204 : ℕ) = ((444809444249430 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_15 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (98740 : ℕ) = ((321812339935358 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_16 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (229812 : ℕ) = ((118936335995979 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_17 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (754100 : ℕ) = ((453696227678193 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_19 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (1802676 : ℕ) = ((688175227195572 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_20 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (3899828 : ℕ) = ((110948827533642 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_21 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (8094132 : ℕ) = ((43779355425223 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_22 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (24871348 : ℕ) = ((287154695476991 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_24 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (58425780 : ℕ) = ((437942314301542 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_25 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (125534644 : ℕ) = ((240516394195868 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_26 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (662405556 : ℕ) = ((116766152189173 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_29 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (17842274740 : ℕ) = ((537167601634551 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_34 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (52202013108 : ℕ) = ((282892884103546 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_35 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (120921489844 : ℕ) = ((50941438468717 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_36 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (258360443316 : ℕ) = ((236170556691210 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_37 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (1357872071092 : ℕ) = ((248012817544269 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_40 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (10153965093300 : ℕ) = ((709283083848859 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_43 (by norm_num) (by norm_num)
  exact h21

private lemma pow_q_157 : (2 : ZMod 741239451810901) ^ (4721270393700 : ℕ) = ((31392169847807 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (36 : ℕ) = ((68719476736 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_5 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (100 : ℕ) = ((478049847143854 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_6 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (356 : ℕ) = ((250157781823260 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_8 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (868 : ℕ) = ((7741398799053 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_9 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (2916 : ℕ) = ((506782913766343 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_11 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (68452 : ℕ) = ((176835863340087 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_16 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (330596 : ℕ) = ((447648756582895 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_18 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (2427748 : ℕ) = ((362386853717895 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_21 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (10816356 : ℕ) = ((21996231386953 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_23 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (27593572 : ℕ) = ((170495337887457 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_24 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (1101335396 : ℕ) = ((647623991483260 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_30 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (5396302692 : ℕ) = ((461394288293003 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_32 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (13986237284 : ℕ) = ((438230663833054 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_33 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (48345975652 : ℕ) = ((569940230496161 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_35 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (323223882596 : ℕ) = ((618320252297169 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_38 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (4721270393700 : ℕ) = ((31392169847807 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_42 (by norm_num) (by norm_num)
  exact h16

private lemma pow_q_193 : (2 : ZMod 741239451810901) ^ (3840618921300 : ℕ) = ((578833121990485 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (20 : ℕ) = ((1048576 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_4 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (84 : ℕ) = ((263607860012085 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_6 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (340 : ℕ) = ((698761344767140 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_8 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (1364 : ℕ) = ((218923398643383 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_10 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (3412 : ℕ) = ((359282790415110 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_11 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (7508 : ℕ) = ((309244549564060 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_12 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (15700 : ℕ) = ((28111750576451 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_13 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (32084 : ℕ) = ((683025291192311 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_14 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (64852 : ℕ) = ((413811073215254 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_15 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (130388 : ℕ) = ((362260913264929 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_16 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (654676 : ℕ) = ((691591783456058 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_19 (by norm_num) (by norm_num)
  have h12 : (2 : ZMod 741239451810901) ^ (1703252 : ℕ) = ((598832548022338 : ℕ) : ZMod 741239451810901) := zmod_mul h11 pow2_20 (by norm_num) (by norm_num)
  have h13 : (2 : ZMod 741239451810901) ^ (3800404 : ℕ) = ((611834263335904 : ℕ) : ZMod 741239451810901) := zmod_mul h12 pow2_21 (by norm_num) (by norm_num)
  have h14 : (2 : ZMod 741239451810901) ^ (12189012 : ℕ) = ((62931333448817 : ℕ) : ZMod 741239451810901) := zmod_mul h13 pow2_23 (by norm_num) (by norm_num)
  have h15 : (2 : ZMod 741239451810901) ^ (45743444 : ℕ) = ((571819208420419 : ℕ) : ZMod 741239451810901) := zmod_mul h14 pow2_25 (by norm_num) (by norm_num)
  have h16 : (2 : ZMod 741239451810901) ^ (112852308 : ℕ) = ((656629852856143 : ℕ) : ZMod 741239451810901) := zmod_mul h15 pow2_26 (by norm_num) (by norm_num)
  have h17 : (2 : ZMod 741239451810901) ^ (381287764 : ℕ) = ((728002412566088 : ℕ) : ZMod 741239451810901) := zmod_mul h16 pow2_28 (by norm_num) (by norm_num)
  have h18 : (2 : ZMod 741239451810901) ^ (918158676 : ℕ) = ((150351727266016 : ℕ) : ZMod 741239451810901) := zmod_mul h17 pow2_29 (by norm_num) (by norm_num)
  have h19 : (2 : ZMod 741239451810901) ^ (9508093268 : ℕ) = ((565245337298570 : ℕ) : ZMod 741239451810901) := zmod_mul h18 pow2_33 (by norm_num) (by norm_num)
  have h20 : (2 : ZMod 741239451810901) ^ (26687962452 : ℕ) = ((56447886692966 : ℕ) : ZMod 741239451810901) := zmod_mul h19 pow2_34 (by norm_num) (by norm_num)
  have h21 : (2 : ZMod 741239451810901) ^ (61047700820 : ℕ) = ((41948328280967 : ℕ) : ZMod 741239451810901) := zmod_mul h20 pow2_35 (by norm_num) (by norm_num)
  have h22 : (2 : ZMod 741239451810901) ^ (129767177556 : ℕ) = ((317059794812813 : ℕ) : ZMod 741239451810901) := zmod_mul h21 pow2_36 (by norm_num) (by norm_num)
  have h23 : (2 : ZMod 741239451810901) ^ (267206131028 : ℕ) = ((452724020208337 : ℕ) : ZMod 741239451810901) := zmod_mul h22 pow2_37 (by norm_num) (by norm_num)
  have h24 : (2 : ZMod 741239451810901) ^ (542084037972 : ℕ) = ((581270357022934 : ℕ) : ZMod 741239451810901) := zmod_mul h23 pow2_38 (by norm_num) (by norm_num)
  have h25 : (2 : ZMod 741239451810901) ^ (1641595665748 : ℕ) = ((399188977539715 : ℕ) : ZMod 741239451810901) := zmod_mul h24 pow2_40 (by norm_num) (by norm_num)
  have h26 : (2 : ZMod 741239451810901) ^ (3840618921300 : ℕ) = ((578833121990485 : ℕ) : ZMod 741239451810901) := zmod_mul h25 pow2_41 (by norm_num) (by norm_num)
  exact h26

private lemma pow_q_1237 : (2 : ZMod 741239451810901) ^ (599223485700 : ℕ) = ((454426084320964 : ℕ) : ZMod 741239451810901) := by
  have h0 : (2 : ZMod 741239451810901) ^ (4 : ℕ) = ((16 : ℕ) : ZMod 741239451810901) := pow2_2
  have h1 : (2 : ZMod 741239451810901) ^ (260 : ℕ) = ((351002911984488 : ℕ) : ZMod 741239451810901) := zmod_mul h0 pow2_8 (by norm_num) (by norm_num)
  have h2 : (2 : ZMod 741239451810901) ^ (1284 : ℕ) = ((491206497288544 : ℕ) : ZMod 741239451810901) := zmod_mul h1 pow2_10 (by norm_num) (by norm_num)
  have h3 : (2 : ZMod 741239451810901) ^ (17668 : ℕ) = ((545922480168964 : ℕ) : ZMod 741239451810901) := zmod_mul h2 pow2_14 (by norm_num) (by norm_num)
  have h4 : (2 : ZMod 741239451810901) ^ (50436 : ℕ) = ((739027729265415 : ℕ) : ZMod 741239451810901) := zmod_mul h3 pow2_15 (by norm_num) (by norm_num)
  have h5 : (2 : ZMod 741239451810901) ^ (8439044 : ℕ) = ((439639921059772 : ℕ) : ZMod 741239451810901) := zmod_mul h4 pow2_23 (by norm_num) (by norm_num)
  have h6 : (2 : ZMod 741239451810901) ^ (75547908 : ℕ) = ((691851354099784 : ℕ) : ZMod 741239451810901) := zmod_mul h5 pow2_26 (by norm_num) (by norm_num)
  have h7 : (2 : ZMod 741239451810901) ^ (2223031556 : ℕ) = ((244387673417306 : ℕ) : ZMod 741239451810901) := zmod_mul h6 pow2_31 (by norm_num) (by norm_num)
  have h8 : (2 : ZMod 741239451810901) ^ (6517998852 : ℕ) = ((395293946230086 : ℕ) : ZMod 741239451810901) := zmod_mul h7 pow2_32 (by norm_num) (by norm_num)
  have h9 : (2 : ZMod 741239451810901) ^ (15107933444 : ℕ) = ((327285623435908 : ℕ) : ZMod 741239451810901) := zmod_mul h8 pow2_33 (by norm_num) (by norm_num)
  have h10 : (2 : ZMod 741239451810901) ^ (49467671812 : ℕ) = ((366920100121655 : ℕ) : ZMod 741239451810901) := zmod_mul h9 pow2_35 (by norm_num) (by norm_num)
  have h11 : (2 : ZMod 741239451810901) ^ (599223485700 : ℕ) = ((454426084320964 : ℕ) : ZMod 741239451810901) := zmod_mul h10 pow2_39 (by norm_num) (by norm_num)
  exact h11


private lemma prime_741239451810901 : Nat.Prime 741239451810901 := by
  have : Fact (1 < 741239451810901) := ⟨by norm_num⟩
  apply lucas_primality 741239451810901 (2 : ZMod 741239451810901)
  · simpa using pow_pm1
  · intro q hq hdvd
    have hfac : (741239451810901 - 1 : ℕ) = 2 * 2 * 3 * 3 * 5 * 5 * 7 * 43 * 73 * 157 * 193 * 1237 := by
      norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 43 ∨ q = 73 ∨ q = 157 ∨ q = 193 ∨ q = 1237 := by
      have hp2 : Nat.Prime 2 := by norm_num
      have hp3 : Nat.Prime 3 := by norm_num
      have hp5 : Nat.Prime 5 := by norm_num
      have hp7 : Nat.Prime 7 := by norm_num
      have hp43 : Nat.Prime 43 := by norm_num
      have hp73 : Nat.Prime 73 := by norm_num
      have hp157 : Nat.Prime 157 := by norm_num
      have hp193 : Nat.Prime 193 := by norm_num
      have hp1237 : Nat.Prime 1237 := by norm_num
      simp only [hq.dvd_mul] at hdvd
      rcases hdvd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp2).mp h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp2).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp3).mp h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp3).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp5).mp h)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp5).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp7).mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp43).mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp73).mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp157).mp h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp193).mp h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp1237).mp h))))))))
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (741239451810901 - 1) / 2 = 370619725905450 by norm_num, pow_q_2]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 3 = 247079817270300 by norm_num, pow_q_3]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 5 = 148247890362180 by norm_num, pow_q_5]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 7 = 105891350258700 by norm_num, pow_q_7]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 43 = 17238126786300 by norm_num, pow_q_43]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 73 = 10153965093300 by norm_num, pow_q_73]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 157 = 4721270393700 by norm_num, pow_q_157]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 193 = 3840618921300 by norm_num, pow_q_193]; exact zmod_natCast_ne_one (by norm_num)
    · rw [show (741239451810901 - 1) / 1237 = 599223485700 by norm_num, pow_q_1237]; exact zmod_natCast_ne_one (by norm_num)

private lemma eval_cyc14_301 : (Polynomial.cyclotomic 14 ℤ).eval (301 : ℤ) = 741239451810901 := by
  have hprod := congrArg (Polynomial.eval (301 : ℤ))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num : 0 < 14) ℤ)
  rw [Polynomial.eval_prod] at hprod
  have hdiv : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide
  rw [hdiv] at hprod
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at hprod
  have h1 : (Polynomial.cyclotomic 1 ℤ).eval (301 : ℤ) = 300 := by
    rw [Polynomial.cyclotomic_one]; norm_num
  have h2 : (Polynomial.cyclotomic 2 ℤ).eval (301 : ℤ) = 302 := by
    rw [Polynomial.cyclotomic_two]; norm_num
  have h7 : (Polynomial.cyclotomic 7 ℤ).eval (301 : ℤ) = 746181048156307 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [Polynomial.cyclotomic_prime, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h1, h2, h7] at hprod
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hprod
  linarith

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n _ _ _ _ hn
  subst hn
  refine ⟨14, by norm_num, ?_⟩
  rw [show ((301 : ℕ) : ℤ) = (301 : ℤ) from rfl, eval_cyc14_301]
  exact prime_741239451810901
