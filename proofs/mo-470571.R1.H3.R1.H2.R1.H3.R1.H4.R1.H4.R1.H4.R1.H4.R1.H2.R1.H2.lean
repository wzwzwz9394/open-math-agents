import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

private def p (m : ℕ) : ℕ := (2 * m) ^ 4 + 1

private def numerator : ℕ := 510403509694646909303666150085058441524219464631908759825103305408133948375519280724359572728062183329211990447881362595934399708370182776040325391193687404271476501676502772381162543192963682617652843827674785708242495577214086988902761650232641268589432766773846267249744402555532438502939617463352343101199282831187270457050570413892342960393830320880438427606317902930342726570272692096019599586727782346941662528558433151023734761455615

private theorem numerator_eq : numerator = (2 : ℕ) ^ (8 * 183) - 1 := by
  decide +kernel

private def check (j : ℕ) : ℕ :=
  numerator % p (183 * (2 * (j + 331) + 1))

private theorem chunk0 : ∀ j : Fin 64, check (0 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk1 : ∀ j : Fin 64, check (64 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk2 : ∀ j : Fin 64, check (128 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk3 : ∀ j : Fin 64, check (192 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk4 : ∀ j : Fin 64, check (256 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk5 : ∀ j : Fin 64, check (320 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk6 : ∀ j : Fin 64, check (384 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk7 : ∀ j : Fin 64, check (448 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk8 : ∀ j : Fin 64, check (512 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk9 : ∀ j : Fin 64, check (576 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk10 : ∀ j : Fin 64, check (640 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk11 : ∀ j : Fin 64, check (704 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk12 : ∀ j : Fin 64, check (768 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk13 : ∀ j : Fin 64, check (832 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk14 : ∀ j : Fin 64, check (896 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk15 : ∀ j : Fin 64, check (960 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk16 : ∀ j : Fin 64, check (1024 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk17 : ∀ j : Fin 64, check (1088 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk18 : ∀ j : Fin 64, check (1152 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk19 : ∀ j : Fin 64, check (1216 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk20 : ∀ j : Fin 64, check (1280 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk21 : ∀ j : Fin 64, check (1344 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk22 : ∀ j : Fin 64, check (1408 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk23 : ∀ j : Fin 64, check (1472 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk24 : ∀ j : Fin 64, check (1536 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk25 : ∀ j : Fin 64, check (1600 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk26 : ∀ j : Fin 64, check (1664 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk27 : ∀ j : Fin 64, check (1728 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk28 : ∀ j : Fin 64, check (1792 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk29 : ∀ j : Fin 64, check (1856 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk30 : ∀ j : Fin 64, check (1920 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk31 : ∀ j : Fin 64, check (1984 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk32 : ∀ j : Fin 64, check (2048 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk33 : ∀ j : Fin 64, check (2112 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk34 : ∀ j : Fin 64, check (2176 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk35 : ∀ j : Fin 64, check (2240 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk36 : ∀ j : Fin 64, check (2304 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk37 : ∀ j : Fin 64, check (2368 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk38 : ∀ j : Fin 64, check (2432 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk39 : ∀ j : Fin 64, check (2496 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk40 : ∀ j : Fin 64, check (2560 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk41 : ∀ j : Fin 64, check (2624 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk42 : ∀ j : Fin 64, check (2688 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk43 : ∀ j : Fin 64, check (2752 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk44 : ∀ j : Fin 64, check (2816 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk45 : ∀ j : Fin 64, check (2880 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk46 : ∀ j : Fin 64, check (2944 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk47 : ∀ j : Fin 64, check (3008 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk48 : ∀ j : Fin 64, check (3072 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk49 : ∀ j : Fin 64, check (3136 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk50 : ∀ j : Fin 64, check (3200 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk51 : ∀ j : Fin 64, check (3264 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk52 : ∀ j : Fin 64, check (3328 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk53 : ∀ j : Fin 64, check (3392 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk54 : ∀ j : Fin 64, check (3456 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk55 : ∀ j : Fin 64, check (3520 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk56 : ∀ j : Fin 64, check (3584 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk57 : ∀ j : Fin 64, check (3648 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk58 : ∀ j : Fin 64, check (3712 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk59 : ∀ j : Fin 64, check (3776 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk60 : ∀ j : Fin 64, check (3840 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk61 : ∀ j : Fin 64, check (3904 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk62 : ∀ j : Fin 64, check (3968 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk63 : ∀ j : Fin 64, check (4032 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk64 : ∀ j : Fin 64, check (4096 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk65 : ∀ j : Fin 64, check (4160 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk66 : ∀ j : Fin 64, check (4224 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk67 : ∀ j : Fin 64, check (4288 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk68 : ∀ j : Fin 64, check (4352 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk69 : ∀ j : Fin 64, check (4416 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk70 : ∀ j : Fin 64, check (4480 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk71 : ∀ j : Fin 64, check (4544 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk72 : ∀ j : Fin 64, check (4608 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk73 : ∀ j : Fin 64, check (4672 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk74 : ∀ j : Fin 64, check (4736 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk75 : ∀ j : Fin 64, check (4800 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk76 : ∀ j : Fin 64, check (4864 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk77 : ∀ j : Fin 64, check (4928 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk78 : ∀ j : Fin 64, check (4992 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk79 : ∀ j : Fin 64, check (5056 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk80 : ∀ j : Fin 64, check (5120 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk81 : ∀ j : Fin 64, check (5184 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk82 : ∀ j : Fin 64, check (5248 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk83 : ∀ j : Fin 64, check (5312 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk84 : ∀ j : Fin 64, check (5376 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk85 : ∀ j : Fin 64, check (5440 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk86 : ∀ j : Fin 64, check (5504 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk87 : ∀ j : Fin 64, check (5568 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk88 : ∀ j : Fin 64, check (5632 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk89 : ∀ j : Fin 64, check (5696 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk90 : ∀ j : Fin 64, check (5760 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk91 : ∀ j : Fin 64, check (5824 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk92 : ∀ j : Fin 64, check (5888 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk93 : ∀ j : Fin 64, check (5952 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk94 : ∀ j : Fin 64, check (6016 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk95 : ∀ j : Fin 64, check (6080 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk96 : ∀ j : Fin 64, check (6144 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk97 : ∀ j : Fin 64, check (6208 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk98 : ∀ j : Fin 64, check (6272 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk99 : ∀ j : Fin 64, check (6336 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk100 : ∀ j : Fin 64, check (6400 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk101 : ∀ j : Fin 64, check (6464 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk102 : ∀ j : Fin 64, check (6528 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk103 : ∀ j : Fin 64, check (6592 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk104 : ∀ j : Fin 64, check (6656 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk105 : ∀ j : Fin 64, check (6720 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk106 : ∀ j : Fin 64, check (6784 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk107 : ∀ j : Fin 64, check (6848 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk108 : ∀ j : Fin 64, check (6912 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk109 : ∀ j : Fin 64, check (6976 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk110 : ∀ j : Fin 64, check (7040 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk111 : ∀ j : Fin 64, check (7104 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk112 : ∀ j : Fin 64, check (7168 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk113 : ∀ j : Fin 64, check (7232 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk114 : ∀ j : Fin 64, check (7296 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk115 : ∀ j : Fin 64, check (7360 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk116 : ∀ j : Fin 64, check (7424 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk117 : ∀ j : Fin 64, check (7488 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk118 : ∀ j : Fin 64, check (7552 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk119 : ∀ j : Fin 64, check (7616 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk120 : ∀ j : Fin 64, check (7680 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk121 : ∀ j : Fin 64, check (7744 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk122 : ∀ j : Fin 64, check (7808 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk123 : ∀ j : Fin 64, check (7872 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk124 : ∀ j : Fin 64, check (7936 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk125 : ∀ j : Fin 64, check (8000 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk126 : ∀ j : Fin 64, check (8064 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk127 : ∀ j : Fin 64, check (8128 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk128 : ∀ j : Fin 64, check (8192 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk129 : ∀ j : Fin 64, check (8256 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk130 : ∀ j : Fin 64, check (8320 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk131 : ∀ j : Fin 64, check (8384 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk132 : ∀ j : Fin 64, check (8448 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk133 : ∀ j : Fin 64, check (8512 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk134 : ∀ j : Fin 64, check (8576 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk135 : ∀ j : Fin 64, check (8640 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk136 : ∀ j : Fin 64, check (8704 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk137 : ∀ j : Fin 64, check (8768 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk138 : ∀ j : Fin 64, check (8832 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk139 : ∀ j : Fin 64, check (8896 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk140 : ∀ j : Fin 64, check (8960 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk141 : ∀ j : Fin 64, check (9024 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk142 : ∀ j : Fin 64, check (9088 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk143 : ∀ j : Fin 64, check (9152 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk144 : ∀ j : Fin 64, check (9216 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk145 : ∀ j : Fin 64, check (9280 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk146 : ∀ j : Fin 64, check (9344 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk147 : ∀ j : Fin 64, check (9408 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk148 : ∀ j : Fin 64, check (9472 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk149 : ∀ j : Fin 64, check (9536 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk150 : ∀ j : Fin 64, check (9600 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk151 : ∀ j : Fin 64, check (9664 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk152 : ∀ j : Fin 64, check (9728 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk153 : ∀ j : Fin 64, check (9792 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk154 : ∀ j : Fin 64, check (9856 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk155 : ∀ j : Fin 64, check (9920 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk156 : ∀ j : Fin 64, check (9984 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk157 : ∀ j : Fin 64, check (10048 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk158 : ∀ j : Fin 64, check (10112 + j.val) ≠ 0 := by
  decide +kernel

private theorem chunk159 : ∀ j : Fin 64, check (10176 + j.val) ≠ 0 := by
  decide +kernel

private theorem check_ne (j : ℕ) (hj : j < 10178) : check j ≠ 0 := by
  have hb : j / 64 ≤ 159 := by omega
  let r : Fin 64 := ⟨j % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * (j / 64) + r.val = j := Nat.div_add_mod j 64
  interval_cases hd : j / 64
  · exact he ▸ chunk0 r
  · exact he ▸ chunk1 r
  · exact he ▸ chunk2 r
  · exact he ▸ chunk3 r
  · exact he ▸ chunk4 r
  · exact he ▸ chunk5 r
  · exact he ▸ chunk6 r
  · exact he ▸ chunk7 r
  · exact he ▸ chunk8 r
  · exact he ▸ chunk9 r
  · exact he ▸ chunk10 r
  · exact he ▸ chunk11 r
  · exact he ▸ chunk12 r
  · exact he ▸ chunk13 r
  · exact he ▸ chunk14 r
  · exact he ▸ chunk15 r
  · exact he ▸ chunk16 r
  · exact he ▸ chunk17 r
  · exact he ▸ chunk18 r
  · exact he ▸ chunk19 r
  · exact he ▸ chunk20 r
  · exact he ▸ chunk21 r
  · exact he ▸ chunk22 r
  · exact he ▸ chunk23 r
  · exact he ▸ chunk24 r
  · exact he ▸ chunk25 r
  · exact he ▸ chunk26 r
  · exact he ▸ chunk27 r
  · exact he ▸ chunk28 r
  · exact he ▸ chunk29 r
  · exact he ▸ chunk30 r
  · exact he ▸ chunk31 r
  · exact he ▸ chunk32 r
  · exact he ▸ chunk33 r
  · exact he ▸ chunk34 r
  · exact he ▸ chunk35 r
  · exact he ▸ chunk36 r
  · exact he ▸ chunk37 r
  · exact he ▸ chunk38 r
  · exact he ▸ chunk39 r
  · exact he ▸ chunk40 r
  · exact he ▸ chunk41 r
  · exact he ▸ chunk42 r
  · exact he ▸ chunk43 r
  · exact he ▸ chunk44 r
  · exact he ▸ chunk45 r
  · exact he ▸ chunk46 r
  · exact he ▸ chunk47 r
  · exact he ▸ chunk48 r
  · exact he ▸ chunk49 r
  · exact he ▸ chunk50 r
  · exact he ▸ chunk51 r
  · exact he ▸ chunk52 r
  · exact he ▸ chunk53 r
  · exact he ▸ chunk54 r
  · exact he ▸ chunk55 r
  · exact he ▸ chunk56 r
  · exact he ▸ chunk57 r
  · exact he ▸ chunk58 r
  · exact he ▸ chunk59 r
  · exact he ▸ chunk60 r
  · exact he ▸ chunk61 r
  · exact he ▸ chunk62 r
  · exact he ▸ chunk63 r
  · exact he ▸ chunk64 r
  · exact he ▸ chunk65 r
  · exact he ▸ chunk66 r
  · exact he ▸ chunk67 r
  · exact he ▸ chunk68 r
  · exact he ▸ chunk69 r
  · exact he ▸ chunk70 r
  · exact he ▸ chunk71 r
  · exact he ▸ chunk72 r
  · exact he ▸ chunk73 r
  · exact he ▸ chunk74 r
  · exact he ▸ chunk75 r
  · exact he ▸ chunk76 r
  · exact he ▸ chunk77 r
  · exact he ▸ chunk78 r
  · exact he ▸ chunk79 r
  · exact he ▸ chunk80 r
  · exact he ▸ chunk81 r
  · exact he ▸ chunk82 r
  · exact he ▸ chunk83 r
  · exact he ▸ chunk84 r
  · exact he ▸ chunk85 r
  · exact he ▸ chunk86 r
  · exact he ▸ chunk87 r
  · exact he ▸ chunk88 r
  · exact he ▸ chunk89 r
  · exact he ▸ chunk90 r
  · exact he ▸ chunk91 r
  · exact he ▸ chunk92 r
  · exact he ▸ chunk93 r
  · exact he ▸ chunk94 r
  · exact he ▸ chunk95 r
  · exact he ▸ chunk96 r
  · exact he ▸ chunk97 r
  · exact he ▸ chunk98 r
  · exact he ▸ chunk99 r
  · exact he ▸ chunk100 r
  · exact he ▸ chunk101 r
  · exact he ▸ chunk102 r
  · exact he ▸ chunk103 r
  · exact he ▸ chunk104 r
  · exact he ▸ chunk105 r
  · exact he ▸ chunk106 r
  · exact he ▸ chunk107 r
  · exact he ▸ chunk108 r
  · exact he ▸ chunk109 r
  · exact he ▸ chunk110 r
  · exact he ▸ chunk111 r
  · exact he ▸ chunk112 r
  · exact he ▸ chunk113 r
  · exact he ▸ chunk114 r
  · exact he ▸ chunk115 r
  · exact he ▸ chunk116 r
  · exact he ▸ chunk117 r
  · exact he ▸ chunk118 r
  · exact he ▸ chunk119 r
  · exact he ▸ chunk120 r
  · exact he ▸ chunk121 r
  · exact he ▸ chunk122 r
  · exact he ▸ chunk123 r
  · exact he ▸ chunk124 r
  · exact he ▸ chunk125 r
  · exact he ▸ chunk126 r
  · exact he ▸ chunk127 r
  · exact he ▸ chunk128 r
  · exact he ▸ chunk129 r
  · exact he ▸ chunk130 r
  · exact he ▸ chunk131 r
  · exact he ▸ chunk132 r
  · exact he ▸ chunk133 r
  · exact he ▸ chunk134 r
  · exact he ▸ chunk135 r
  · exact he ▸ chunk136 r
  · exact he ▸ chunk137 r
  · exact he ▸ chunk138 r
  · exact he ▸ chunk139 r
  · exact he ▸ chunk140 r
  · exact he ▸ chunk141 r
  · exact he ▸ chunk142 r
  · exact he ▸ chunk143 r
  · exact he ▸ chunk144 r
  · exact he ▸ chunk145 r
  · exact he ▸ chunk146 r
  · exact he ▸ chunk147 r
  · exact he ▸ chunk148 r
  · exact he ▸ chunk149 r
  · exact he ▸ chunk150 r
  · exact he ▸ chunk151 r
  · exact he ▸ chunk152 r
  · exact he ▸ chunk153 r
  · exact he ▸ chunk154 r
  · exact he ▸ chunk155 r
  · exact he ▸ chunk156 r
  · exact he ▸ chunk157 r
  · exact he ▸ chunk158 r
  · exact he ▸ chunk159 r

private theorem checked (m : ℕ) (hmLow : 121000 < m) (hmOdd : Odd m)
    (hm183 : 183 ∣ m) (hpow : p m ^ 2 < (2 : ℕ) ^ 183) :
    ¬ (p m ∣ (2 : ℕ) ^ (8 * 183) - 1) := by
  have hmHi : m < 3846194 := by
    by_contra! hm
    have hp : p 3846194 ≤ p m := by
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hm) 4) 1
    have hp2 : p 3846194 ^ 2 ≤ p m ^ 2 := Nat.pow_le_pow_left hp 2
    have hbig : (2 : ℕ) ^ 183 ≤ p 3846194 ^ 2 := by decide +kernel
    exact (not_lt_of_ge (hbig.trans hp2)) hpow
  obtain ⟨t, ht⟩ := hm183
  have htOdd : Odd t := by
    have hh : Odd (183 * t) := by rw [← ht]; exact hmOdd
    exact (Nat.odd_mul.mp hh).2
  obtain ⟨j, hj⟩ := htOdd
  have hjLow : 331 ≤ j := by omega
  let i := j - 331
  have hi : i < 10178 := by omega
  have hm : m = 183 * (2 * (i + 331) + 1) := by dsimp [i]; omega
  intro hd
  have hz : numerator % p m = 0 := by
    rw [numerator_eq]
    exact Nat.mod_eq_zero_of_dvd hd
  apply check_ne i hi
  simpa only [check, ← hm] using hz

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

open OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := checked
