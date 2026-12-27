import OMAReductions.R_oeis_a074482_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a074482.R1.H2.R1.H1.R1.H1.R1.H1: the case n = 16.
-- Computing b(k, 16) in chunks of 1000 steps gives b(68265, 16) = 17143 * (68265 + 17). From there
-- b(k, 16) = 17143 * (k + 17) for every k >= 68265 (the remainder mod k + 16 stays 17143), so
-- b(k, 16) / (k + 17) = 17143 and 8 * (17143 + 1) <= k + 16 once k is large.

namespace OMA.P_a074482_n16

open OMA.S_oeis_a074482

def g (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, p.2 + p.2 % (p.1 + 16))

theorem bstep (k : ℕ) (hk : 1 ≤ k) : b 16 (k + 1) = b 16 k + b 16 k % (k + 16) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show b 16 (j + 2) = _
  rw [b]

theorem iter (m : ℕ) : ∀ k, 1 ≤ k → g^[m] (k, b 16 k) = (k + m, b 16 (k + m)) := by
  induction m with
  | zero => intro k _; rfl
  | succ m ih =>
    intro k hk
    rw [Function.iterate_succ_apply]
    have h1 : g (k, b 16 k) = (k + 1, b 16 (k + 1)) := by
      rw [bstep k hk]; rfl
    rw [h1, ih (k + 1) (by omega), show k + 1 + m = k + (m + 1) by omega]

theorem adv (k v k2 v2 m : ℕ) (hk : 1 ≤ k) (h : b 16 k = v) (hs : g^[m] (k, v) = (k2, v2)) :
    b 16 k2 = v2 := by
  have e := iter m k hk
  rw [h, hs] at e
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  subst h1
  exact h2.symm

theorem c1 : g^[1000] (1, 1) = (1001, 254308) := by decide +kernel

theorem c2 : g^[1000] (1001, 254308) = (2001, 1011698) := by decide +kernel

theorem c3 : g^[1000] (2001, 1011698) = (3001, 2296880) := by decide +kernel

theorem c4 : g^[1000] (3001, 2296880) = (4001, 4010570) := by decide +kernel

theorem c5 : g^[1000] (4001, 4010570) = (5001, 6286966) := by decide +kernel

theorem c6 : g^[1000] (5001, 6286966) = (6001, 9062442) := by decide +kernel

theorem c7 : g^[1000] (6001, 9062442) = (7001, 12363634) := by decide +kernel

theorem c8 : g^[1000] (7001, 12363634) = (8001, 16093132) := by decide +kernel

theorem c9 : g^[1000] (8001, 16093132) = (9001, 20407550) := by decide +kernel

theorem c10 : g^[1000] (9001, 20407550) = (10001, 25217832) := by decide +kernel

theorem c11 : g^[1000] (10001, 25217832) = (11001, 30454318) := by decide +kernel

theorem c12 : g^[1000] (11001, 30454318) = (12001, 36320562) := by decide +kernel

theorem c13 : g^[1000] (12001, 36320562) = (13001, 42462610) := by decide +kernel

theorem c14 : g^[1000] (13001, 42462610) = (14001, 49442604) := by decide +kernel

theorem c15 : g^[1000] (14001, 49442604) = (15001, 56670636) := by decide +kernel

theorem c16 : g^[1000] (15001, 56670636) = (16001, 64368988) := by decide +kernel

theorem c17 : g^[1000] (16001, 64368988) = (17001, 72605978) := by decide +kernel

theorem c18 : g^[1000] (17001, 72605978) = (18001, 81478716) := by decide +kernel

theorem c19 : g^[1000] (18001, 81478716) = (19001, 90652668) := by decide +kernel

theorem c20 : g^[1000] (19001, 90652668) = (20001, 100685836) := by decide +kernel

theorem c21 : g^[1000] (20001, 100685836) = (21001, 110891448) := by decide +kernel

theorem c22 : g^[1000] (21001, 110891448) = (22001, 121574818) := by decide +kernel

theorem c23 : g^[1000] (22001, 121574818) = (23001, 132547484) := by decide +kernel

theorem c24 : g^[1000] (23001, 132547484) = (24001, 144276492) := by decide +kernel

theorem c25 : g^[1000] (24001, 144276492) = (25001, 156750240) := by decide +kernel

theorem c26 : g^[1000] (25001, 156750240) = (26001, 169393470) := by decide +kernel

theorem c27 : g^[1000] (26001, 169393470) = (27001, 182242594) := by decide +kernel

theorem c28 : g^[1000] (27001, 182242594) = (28001, 196073012) := by decide +kernel

theorem c29 : g^[1000] (28001, 196073012) = (29001, 210445616) := by decide +kernel

theorem c30 : g^[1000] (29001, 210445616) = (30001, 225520282) := by decide +kernel

theorem c31 : g^[1000] (30001, 225520282) = (31001, 240682356) := by decide +kernel

theorem c32 : g^[1000] (31001, 240682356) = (32001, 256616620) := by decide +kernel

theorem c33 : g^[1000] (32001, 256616620) = (33001, 273275880) := by decide +kernel

theorem c34 : g^[1000] (33001, 273275880) = (34001, 289953014) := by decide +kernel

theorem c35 : g^[1000] (34001, 289953014) = (35001, 307372922) := by decide +kernel

theorem c36 : g^[1000] (35001, 307372922) = (36001, 324943778) := by decide +kernel

theorem c37 : g^[1000] (36001, 324943778) = (37001, 343716760) := by decide +kernel

theorem c38 : g^[1000] (37001, 343716760) = (38001, 362248790) := by decide +kernel

theorem c39 : g^[1000] (38001, 362248790) = (39001, 381356482) := by decide +kernel

theorem c40 : g^[1000] (39001, 381356482) = (40001, 401242972) := by decide +kernel

theorem c41 : g^[1000] (40001, 401242972) = (41001, 420893450) := by decide +kernel

theorem c42 : g^[1000] (41001, 420893450) = (42001, 441514752) := by decide +kernel

theorem c43 : g^[1000] (42001, 441514752) = (43001, 463103128) := by decide +kernel

theorem c44 : g^[1000] (43001, 463103128) = (44001, 485003436) := by decide +kernel

theorem c45 : g^[1000] (44001, 485003436) = (45001, 507588950) := by decide +kernel

theorem c46 : g^[1000] (45001, 507588950) = (46001, 530631532) := by decide +kernel

theorem c47 : g^[1000] (46001, 530631532) = (47001, 554737996) := by decide +kernel

theorem c48 : g^[1000] (47001, 554737996) = (48001, 578687278) := by decide +kernel

theorem c49 : g^[1000] (48001, 578687278) = (49001, 603456982) := by decide +kernel

theorem c50 : g^[1000] (49001, 603456982) = (50001, 628380292) := by decide +kernel

theorem c51 : g^[1000] (50001, 628380292) = (51001, 654054736) := by decide +kernel

theorem c52 : g^[1000] (51001, 654054736) = (52001, 679269268) := by decide +kernel

theorem c53 : g^[1000] (52001, 679269268) = (53001, 706026512) := by decide +kernel

theorem c54 : g^[1000] (53001, 706026512) = (54001, 732964480) := by decide +kernel

theorem c55 : g^[1000] (54001, 732964480) = (55001, 760457946) := by decide +kernel

theorem c56 : g^[1000] (55001, 760457946) = (56001, 787825598) := by decide +kernel

theorem c57 : g^[1000] (56001, 787825598) = (57001, 816200830) := by decide +kernel

theorem c58 : g^[1000] (57001, 816200830) = (58001, 845374742) := by decide +kernel

theorem c59 : g^[1000] (58001, 845374742) = (59001, 873800168) := by decide +kernel

theorem c60 : g^[1000] (59001, 873800168) = (60001, 904390514) := by decide +kernel

theorem c61 : g^[1000] (60001, 904390514) = (61001, 934788630) := by decide +kernel

theorem c62 : g^[1000] (61001, 934788630) = (62001, 966185014) := by decide +kernel

theorem c63 : g^[1000] (62001, 966185014) = (63001, 997305628) := by decide +kernel

theorem c64 : g^[1000] (63001, 997305628) = (64001, 1028246180) := by decide +kernel

theorem c65 : g^[1000] (64001, 1028246180) = (65001, 1060934378) := by decide +kernel

theorem c66 : g^[1000] (65001, 1060934378) = (66001, 1093682612) := by decide +kernel

theorem c67 : g^[1000] (66001, 1093682612) = (67001, 1126684892) := by decide +kernel

theorem c68 : g^[1000] (67001, 1126684892) = (68001, 1161344074) := by decide +kernel

theorem c69 : g^[264] (68001, 1161344074) = (68265, 1170558326) := by decide +kernel

theorem b0 : b 16 68265 = 17143 * (68265 + 17) := by
  have h0 : b 16 1 = 1 := rfl
  have h1 := adv 1 1 1001 254308 1000 (by norm_num) h0 c1
  have h2 := adv 1001 254308 2001 1011698 1000 (by norm_num) h1 c2
  have h3 := adv 2001 1011698 3001 2296880 1000 (by norm_num) h2 c3
  have h4 := adv 3001 2296880 4001 4010570 1000 (by norm_num) h3 c4
  have h5 := adv 4001 4010570 5001 6286966 1000 (by norm_num) h4 c5
  have h6 := adv 5001 6286966 6001 9062442 1000 (by norm_num) h5 c6
  have h7 := adv 6001 9062442 7001 12363634 1000 (by norm_num) h6 c7
  have h8 := adv 7001 12363634 8001 16093132 1000 (by norm_num) h7 c8
  have h9 := adv 8001 16093132 9001 20407550 1000 (by norm_num) h8 c9
  have h10 := adv 9001 20407550 10001 25217832 1000 (by norm_num) h9 c10
  have h11 := adv 10001 25217832 11001 30454318 1000 (by norm_num) h10 c11
  have h12 := adv 11001 30454318 12001 36320562 1000 (by norm_num) h11 c12
  have h13 := adv 12001 36320562 13001 42462610 1000 (by norm_num) h12 c13
  have h14 := adv 13001 42462610 14001 49442604 1000 (by norm_num) h13 c14
  have h15 := adv 14001 49442604 15001 56670636 1000 (by norm_num) h14 c15
  have h16 := adv 15001 56670636 16001 64368988 1000 (by norm_num) h15 c16
  have h17 := adv 16001 64368988 17001 72605978 1000 (by norm_num) h16 c17
  have h18 := adv 17001 72605978 18001 81478716 1000 (by norm_num) h17 c18
  have h19 := adv 18001 81478716 19001 90652668 1000 (by norm_num) h18 c19
  have h20 := adv 19001 90652668 20001 100685836 1000 (by norm_num) h19 c20
  have h21 := adv 20001 100685836 21001 110891448 1000 (by norm_num) h20 c21
  have h22 := adv 21001 110891448 22001 121574818 1000 (by norm_num) h21 c22
  have h23 := adv 22001 121574818 23001 132547484 1000 (by norm_num) h22 c23
  have h24 := adv 23001 132547484 24001 144276492 1000 (by norm_num) h23 c24
  have h25 := adv 24001 144276492 25001 156750240 1000 (by norm_num) h24 c25
  have h26 := adv 25001 156750240 26001 169393470 1000 (by norm_num) h25 c26
  have h27 := adv 26001 169393470 27001 182242594 1000 (by norm_num) h26 c27
  have h28 := adv 27001 182242594 28001 196073012 1000 (by norm_num) h27 c28
  have h29 := adv 28001 196073012 29001 210445616 1000 (by norm_num) h28 c29
  have h30 := adv 29001 210445616 30001 225520282 1000 (by norm_num) h29 c30
  have h31 := adv 30001 225520282 31001 240682356 1000 (by norm_num) h30 c31
  have h32 := adv 31001 240682356 32001 256616620 1000 (by norm_num) h31 c32
  have h33 := adv 32001 256616620 33001 273275880 1000 (by norm_num) h32 c33
  have h34 := adv 33001 273275880 34001 289953014 1000 (by norm_num) h33 c34
  have h35 := adv 34001 289953014 35001 307372922 1000 (by norm_num) h34 c35
  have h36 := adv 35001 307372922 36001 324943778 1000 (by norm_num) h35 c36
  have h37 := adv 36001 324943778 37001 343716760 1000 (by norm_num) h36 c37
  have h38 := adv 37001 343716760 38001 362248790 1000 (by norm_num) h37 c38
  have h39 := adv 38001 362248790 39001 381356482 1000 (by norm_num) h38 c39
  have h40 := adv 39001 381356482 40001 401242972 1000 (by norm_num) h39 c40
  have h41 := adv 40001 401242972 41001 420893450 1000 (by norm_num) h40 c41
  have h42 := adv 41001 420893450 42001 441514752 1000 (by norm_num) h41 c42
  have h43 := adv 42001 441514752 43001 463103128 1000 (by norm_num) h42 c43
  have h44 := adv 43001 463103128 44001 485003436 1000 (by norm_num) h43 c44
  have h45 := adv 44001 485003436 45001 507588950 1000 (by norm_num) h44 c45
  have h46 := adv 45001 507588950 46001 530631532 1000 (by norm_num) h45 c46
  have h47 := adv 46001 530631532 47001 554737996 1000 (by norm_num) h46 c47
  have h48 := adv 47001 554737996 48001 578687278 1000 (by norm_num) h47 c48
  have h49 := adv 48001 578687278 49001 603456982 1000 (by norm_num) h48 c49
  have h50 := adv 49001 603456982 50001 628380292 1000 (by norm_num) h49 c50
  have h51 := adv 50001 628380292 51001 654054736 1000 (by norm_num) h50 c51
  have h52 := adv 51001 654054736 52001 679269268 1000 (by norm_num) h51 c52
  have h53 := adv 52001 679269268 53001 706026512 1000 (by norm_num) h52 c53
  have h54 := adv 53001 706026512 54001 732964480 1000 (by norm_num) h53 c54
  have h55 := adv 54001 732964480 55001 760457946 1000 (by norm_num) h54 c55
  have h56 := adv 55001 760457946 56001 787825598 1000 (by norm_num) h55 c56
  have h57 := adv 56001 787825598 57001 816200830 1000 (by norm_num) h56 c57
  have h58 := adv 57001 816200830 58001 845374742 1000 (by norm_num) h57 c58
  have h59 := adv 58001 845374742 59001 873800168 1000 (by norm_num) h58 c59
  have h60 := adv 59001 873800168 60001 904390514 1000 (by norm_num) h59 c60
  have h61 := adv 60001 904390514 61001 934788630 1000 (by norm_num) h60 c61
  have h62 := adv 61001 934788630 62001 966185014 1000 (by norm_num) h61 c62
  have h63 := adv 62001 966185014 63001 997305628 1000 (by norm_num) h62 c63
  have h64 := adv 63001 997305628 64001 1028246180 1000 (by norm_num) h63 c64
  have h65 := adv 64001 1028246180 65001 1060934378 1000 (by norm_num) h64 c65
  have h66 := adv 65001 1060934378 66001 1093682612 1000 (by norm_num) h65 c66
  have h67 := adv 66001 1093682612 67001 1126684892 1000 (by norm_num) h66 c67
  have h68 := adv 67001 1126684892 68001 1161344074 1000 (by norm_num) h67 c68
  have h69 := adv 68001 1161344074 68265 1170558326 264 (by norm_num) h68 c69
  rw [h69]

theorem stable (j : ℕ) : b 16 (68265 + j) = 17143 * (68265 + j + 17) := by
  induction j with
  | zero => exact b0
  | succ j ih =>
    rw [← add_assoc, bstep _ (by omega), ih]
    have hm : 17143 * (68265 + j + 17) % (68265 + j + 16) = 17143 := by
      rw [show 17143 * (68265 + j + 17) = 17143 + (68265 + j + 16) * 17143 by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    ring

end OMA.P_a074482_n16

theorem OMA.solution : OMA.R_oeis_a074482_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a074482_R1_H2_R1_H1_R1_H1_R1.H1
  intro n _ hn N
  subst hn
  refine ⟨68265 + (N + 137152), by omega, ?_⟩
  rw [OMA.P_a074482_n16.stable]
  rw [show 68265 + (N + 137152) + 16 + 1 = 68265 + (N + 137152) + 17 by ring,
    Nat.mul_div_cancel _ (by omega)]
  omega
