-- Credit: @longvvy
import OMAReductions.R_oeis_a240809_R1_H2_R1

namespace OeisA240809R1H2R1H1

private inductive T where
  | l : ℕ → T
  | n : T → T → T

private def getAux : T → ℕ → ℕ → ℕ
  | T.l v, _, _ => v
  | T.n l r, i, half =>
    if i < half then getAux l i (half / 2) else getAux r (i - half) (half / 2)

private def tbl : T :=
  (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 1)) (T.n (T.l 2) (T.l 3))) (T.n (T.n (T.l 4) (T.l 6)) (T.n (T.l 6) (T.l 5)))) (T.n (T.n (T.n (T.l 6) (T.l 7)) (T.n (T.l 8) (T.l 10))) (T.n (T.n (T.l 10) (T.l 9)) (T.n (T.l 10) (T.l 12))))) (T.n (T.n (T.n (T.n (T.l 12) (T.l 12)) (T.n (T.l 12) (T.l 10))) (T.n (T.n (T.l 12) (T.l 17)) (T.n (T.l 16) (T.l 15)))) (T.n (T.n (T.n (T.l 16) (T.l 14)) (T.n (T.l 16) (T.l 19))) (T.n (T.n (T.l 20) (T.l 20)) (T.n (T.l 18) (T.l 20)))))) (T.n (T.n (T.n (T.n (T.n (T.l 20) (T.l 18)) (T.n (T.l 22) (T.l 24))) (T.n (T.n (T.l 22) (T.l 19)) (T.n (T.l 24) (T.l 24)))) (T.n (T.n (T.n (T.l 24) (T.l 28)) (T.n (T.l 24) (T.l 22))) (T.n (T.n (T.l 24) (T.l 27)) (T.n (T.l 32) (T.l 26))))) (T.n (T.n (T.n (T.n (T.l 28) (T.l 31)) (T.n (T.l 28) (T.l 26))) (T.n (T.n (T.l 32) (T.l 35)) (T.n (T.l 32) (T.l 32)))) (T.n (T.n (T.n (T.l 32) (T.l 30)) (T.n (T.l 32) (T.l 39))) (T.n (T.n (T.l 40) (T.l 36)) (T.n (T.l 34) (T.l 35))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 34) (T.l 38)) (T.n (T.l 40) (T.l 40))) (T.n (T.n (T.l 42) (T.l 40)) (T.n (T.l 38) (T.l 40)))) (T.n (T.n (T.n (T.l 40) (T.l 36)) (T.n (T.l 44) (T.l 48))) (T.n (T.n (T.l 42) (T.l 48)) (T.n (T.l 44) (T.l 40))))) (T.n (T.n (T.n (T.n (T.l 46) (T.l 46)) (T.n (T.l 46) (T.l 41))) (T.n (T.n (T.l 48) (T.l 48)) (T.n (T.l 48) (T.l 56)))) (T.n (T.n (T.n (T.l 48) (T.l 46)) (T.n (T.l 48) (T.l 51))) (T.n (T.n (T.l 48) (T.l 50)) (T.n (T.l 64) (T.l 51)))))) (T.n (T.n (T.n (T.n (T.n (T.l 48) (T.l 58)) (T.n (T.l 50) (T.l 56))) (T.n (T.n (T.l 60) (T.l 49)) (T.n (T.l 56) (T.l 58)))) (T.n (T.n (T.n (T.l 52) (T.l 58)) (T.n (T.l 60) (T.l 62))) (T.n (T.n (T.l 60) (T.l 52)) (T.n (T.l 56) (T.l 70))))) (T.n (T.n (T.n (T.n (T.l 64) (T.l 58)) (T.n (T.l 60) (T.l 57))) (T.n (T.n (T.l 64) (T.l 79)) (T.n (T.l 64) (T.l 58)))) (T.n (T.n (T.n (T.l 64) (T.l 59)) (T.n (T.l 64) (T.l 72))) (T.n (T.n (T.l 80) (T.l 75)) (T.n (T.l 66) (T.l 64)))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 62) (T.l 70)) (T.n (T.l 76) (T.l 76))) (T.n (T.n (T.l 70) (T.l 65)) (T.n (T.l 66) (T.l 77)))) (T.n (T.n (T.n (T.l 78) (T.l 80)) (T.n (T.l 80) (T.l 73))) (T.n (T.n (T.l 74) (T.l 78)) (T.n (T.l 76) (T.l 76))))) (T.n (T.n (T.n (T.n (T.l 80) (T.l 80)) (T.n (T.l 78) (T.l 80))) (T.n (T.n (T.l 80) (T.l 80)) (T.n (T.l 78) (T.l 80)))) (T.n (T.n (T.n (T.l 84) (T.l 72)) (T.n (T.l 80) (T.l 89))) (T.n (T.n (T.l 82) (T.l 90)) (T.n (T.l 86) (T.l 78)))))) (T.n (T.n (T.n (T.n (T.n (T.l 88) (T.l 81)) (T.n (T.l 86) (T.l 94))) (T.n (T.n (T.l 86) (T.l 88)) (T.n (T.l 92) (T.l 76)))) (T.n (T.n (T.n (T.l 88) (T.l 96)) (T.n (T.l 90) (T.l 99))) (T.n (T.n (T.l 94) (T.l 92)) (T.n (T.l 94) (T.l 83))))) (T.n (T.n (T.n (T.n (T.l 92) (T.l 112)) (T.n (T.l 96) (T.l 88))) (T.n (T.n (T.l 96) (T.l 90)) (T.n (T.l 96) (T.l 101)))) (T.n (T.n (T.n (T.l 96) (T.l 99)) (T.n (T.l 96) (T.l 96))) (T.n (T.n (T.l 96) (T.l 98)) (T.n (T.l 128) (T.l 101))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 82) (T.l 99)) (T.n (T.l 104) (T.l 112))) (T.n (T.n (T.l 108) (T.l 98)) (T.n (T.l 112) (T.l 105)))) (T.n (T.n (T.n (T.l 96) (T.l 106)) (T.n (T.l 108) (T.l 108))) (T.n (T.n (T.l 108) (T.l 114)) (T.n (T.l 100) (T.l 106))))) (T.n (T.n (T.n (T.n (T.l 120) (T.l 109)) (T.n (T.l 104) (T.l 114))) (T.n (T.n (T.l 108) (T.l 108)) (T.n (T.l 116) (T.l 111)))) (T.n (T.n (T.n (T.l 120) (T.l 112)) (T.n (T.l 106) (T.l 122))) (T.n (T.n (T.l 120) (T.l 108)) (T.n (T.l 120) (T.l 106)))))) (T.n (T.n (T.n (T.n (T.n (T.l 104) (T.l 137)) (T.n (T.l 124) (T.l 107))) (T.n (T.n (T.l 132) (T.l 112)) (T.n (T.l 110) (T.l 138)))) (T.n (T.n (T.n (T.l 124) (T.l 110)) (T.n (T.l 136) (T.l 133))) (T.n (T.n (T.l 124) (T.l 116)) (T.n (T.l 116) (T.l 132))))) (T.n (T.n (T.n (T.n (T.l 144) (T.l 127)) (T.n (T.l 116) (T.l 134))) (T.n (T.n (T.l 122) (T.l 134)) (T.n (T.l 156) (T.l 116)))) (T.n (T.n (T.n (T.l 114) (T.l 122)) (T.n (T.l 142) (T.l 147))) (T.n (T.n (T.l 136) (T.l 136)) (T.n (T.l 128) (T.l 118))))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 126) (T.l 132)) (T.n (T.l 146) (T.l 142))) (T.n (T.n (T.l 126) (T.l 128)) (T.n (T.l 142) (T.l 136)))) (T.n (T.n (T.n (T.l 144) (T.l 150)) (T.n (T.l 144) (T.l 155))) (T.n (T.n (T.l 160) (T.l 118)) (T.n (T.l 122) (T.l 136))))) (T.n (T.n (T.n (T.n (T.l 142) (T.l 169)) (T.n (T.l 154) (T.l 133))) (T.n (T.n (T.l 130) (T.l 140)) (T.n (T.l 160) (T.l 151)))) (T.n (T.n (T.n (T.l 142) (T.l 154)) (T.n (T.l 138) (T.l 140))) (T.n (T.n (T.l 154) (T.l 156)) (T.n (T.l 150) (T.l 156)))))) (T.n (T.n (T.n (T.n (T.n (T.l 146) (T.l 130)) (T.n (T.l 154) (T.l 158))) (T.n (T.n (T.l 158) (T.l 171)) (T.n (T.l 152) (T.l 160)))) (T.n (T.n (T.n (T.l 160) (T.l 146)) (T.n (T.l 158) (T.l 145))) (T.n (T.n (T.l 150) (T.l 171)) (T.n (T.l 164) (T.l 156))))) (T.n (T.n (T.n (T.n (T.l 154) (T.l 146)) (T.n (T.l 160) (T.l 161))) (T.n (T.n (T.l 160) (T.l 174)) (T.n (T.l 156) (T.l 158)))) (T.n (T.n (T.n (T.l 166) (T.l 162)) (T.n (T.l 166) (T.l 162))) (T.n (T.n (T.l 156) (T.l 178)) (T.n (T.l 170) (T.l 168))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 164) (T.l 148)) (T.n (T.l 170) (T.l 172))) (T.n (T.n (T.l 168) (T.l 184)) (T.n (T.l 168) (T.l 165)))) (T.n (T.n (T.n (T.l 176) (T.l 166)) (T.n (T.l 166) (T.l 180))) (T.n (T.n (T.l 174) (T.l 148)) (T.n (T.l 176) (T.l 185))))) (T.n (T.n (T.n (T.n (T.l 174) (T.l 182)) (T.n (T.l 172) (T.l 170))) (T.n (T.n (T.l 180) (T.l 177)) (T.n (T.l 176) (T.l 184)))) (T.n (T.n (T.n (T.l 174) (T.l 169)) (T.n (T.l 184) (T.l 190))) (T.n (T.n (T.l 180) (T.l 174)) (T.n (T.l 182) (T.l 193)))))) (T.n (T.n (T.n (T.n (T.n (T.l 184) (T.l 176)) (T.n (T.l 184) (T.l 174))) (T.n (T.n (T.l 188) (T.l 191)) (T.n (T.l 184) (T.l 187)))) (T.n (T.n (T.n (T.l 186) (T.l 184)) (T.n (T.l 188) (T.l 180))) (T.n (T.n (T.l 188) (T.l 189)) (T.n (T.l 192) (T.l 192))))) (T.n (T.n (T.n (T.n (T.l 188) (T.l 208)) (T.n (T.l 192) (T.l 182))) (T.n (T.n (T.l 192) (T.l 189)) (T.n (T.l 192) (T.l 195)))) (T.n (T.n (T.n (T.l 192) (T.l 192)) (T.n (T.l 192) (T.l 192))) (T.n (T.n (T.l 192) (T.l 196)) (T.n (T.l 256) (T.l 197)))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 144) (T.l 194)) (T.n (T.l 192) (T.l 227))) (T.n (T.n (T.l 230) (T.l 198)) (T.n (T.l 200) (T.l 185)))) (T.n (T.n (T.n (T.l 168) (T.l 232)) (T.n (T.l 228) (T.l 198))) (T.n (T.n (T.l 220) (T.l 193)) (T.n (T.l 186) (T.l 206))))) (T.n (T.n (T.n (T.n (T.l 212) (T.l 232)) (T.n (T.l 248) (T.l 197))) (T.n (T.n (T.l 164) (T.l 212)) (T.n (T.l 202) (T.l 216)))) (T.n (T.n (T.n (T.l 222) (T.l 197)) (T.n (T.l 216) (T.l 228))) (T.n (T.n (T.l 236) (T.l 219)) (T.n (T.l 208) (T.l 204)))))) (T.n (T.n (T.n (T.n (T.n (T.l 216) (T.l 220)) (T.n (T.l 212) (T.l 216))) (T.n (T.n (T.l 228) (T.l 220)) (T.n (T.l 208) (T.l 214)))) (T.n (T.n (T.n (T.l 228) (T.l 228)) (T.n (T.l 218) (T.l 213))) (T.n (T.n (T.l 200) (T.l 226)) (T.n (T.l 218) (T.l 220))))) (T.n (T.n (T.n (T.n (T.l 240) (T.l 214)) (T.n (T.l 224) (T.l 219))) (T.n (T.n (T.l 216) (T.l 212)) (T.n (T.l 236) (T.l 227)))) (T.n (T.n (T.n (T.l 212) (T.l 228)) (T.n (T.l 210) (T.l 231))) (T.n (T.n (T.l 260) (T.l 228)) (T.n (T.l 220) (T.l 242))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 228) (T.l 214)) (T.n (T.l 230) (T.l 225))) (T.n (T.n (T.l 224) (T.l 264)) (T.n (T.l 214) (T.l 211)))) (T.n (T.n (T.n (T.l 240) (T.l 255)) (T.n (T.l 228) (T.l 222))) (T.n (T.n (T.l 244) (T.l 232)) (T.n (T.l 242) (T.l 265))))) (T.n (T.n (T.n (T.n (T.l 240) (T.l 206)) (T.n (T.l 228) (T.l 236))) (T.n (T.n (T.l 276) (T.l 246)) (T.n (T.l 220) (T.l 270)))) (T.n (T.n (T.n (T.l 244) (T.l 215)) (T.n (T.l 238) (T.l 240))) (T.n (T.n (T.l 240) (T.l 258)) (T.n (T.l 260) (T.l 240)))))) (T.n (T.n (T.n (T.n (T.n (T.l 264) (T.l 233)) (T.n (T.l 226) (T.l 276))) (T.n (T.n (T.l 266) (T.l 245)) (T.n (T.l 246) (T.l 230)))) (T.n (T.n (T.n (T.l 236) (T.l 264)) (T.n (T.l 250) (T.l 235))) (T.n (T.n (T.l 242) (T.l 258)) (T.n (T.l 258) (T.l 242))))) (T.n (T.n (T.n (T.n (T.l 244) (T.l 250)) (T.n (T.l 272) (T.l 254))) (T.n (T.n (T.l 258) (T.l 263)) (T.n (T.l 232) (T.l 266)))) (T.n (T.n (T.n (T.l 298) (T.l 248)) (T.n (T.l 274) (T.l 269))) (T.n (T.n (T.l 240) (T.l 272)) (T.n (T.l 246) (T.l 248)))))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 286) (T.l 277)) (T.n (T.l 292) (T.l 271))) (T.n (T.n (T.l 214) (T.l 300)) (T.n (T.l 278) (T.l 236)))) (T.n (T.n (T.n (T.l 276) (T.l 264)) (T.n (T.l 278) (T.l 298))) (T.n (T.n (T.l 270) (T.l 235)) (T.n (T.l 240) (T.l 270))))) (T.n (T.n (T.n (T.n (T.l 292) (T.l 294)) (T.n (T.l 270) (T.l 244))) (T.n (T.n (T.l 286) (T.l 262)) (T.n (T.l 258) (T.l 327)))) (T.n (T.n (T.n (T.l 302) (T.l 237)) (T.n (T.l 266) (T.l 272))) (T.n (T.n (T.l 270) (T.l 272)) (T.n (T.l 272) (T.l 272)))))) (T.n (T.n (T.n (T.n (T.n (T.l 296) (T.l 338)) (T.n (T.l 296) (T.l 242))) (T.n (T.n (T.l 272) (T.l 275)) (T.n (T.l 288) (T.l 304)))) (T.n (T.n (T.n (T.l 286) (T.l 282)) (T.n (T.l 304) (T.l 316))) (T.n (T.n (T.l 258) (T.l 260)) (T.n (T.l 278) (T.l 279))))) (T.n (T.n (T.n (T.n (T.l 302) (T.l 309)) (T.n (T.l 280) (T.l 282))) (T.n (T.n (T.l 296) (T.l 266)) (T.n (T.l 272) (T.l 327)))) (T.n (T.n (T.n (T.l 302) (T.l 272)) (T.n (T.l 318) (T.l 267))) (T.n (T.n (T.l 250) (T.l 331)) (T.n (T.l 294) (T.l 282))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 306) (T.l 316)) (T.n (T.l 296) (T.l 282))) (T.n (T.n (T.l 308) (T.l 295)) (T.n (T.l 304) (T.l 317)))) (T.n (T.n (T.n (T.l 272) (T.l 314)) (T.n (T.l 304) (T.l 291))) (T.n (T.n (T.l 310) (T.l 291)) (T.n (T.l 292) (T.l 300))))) (T.n (T.n (T.n (T.n (T.l 288) (T.l 335)) (T.n (T.l 324) (T.l 286))) (T.n (T.n (T.l 302) (T.l 300)) (T.n (T.l 314) (T.l 307)))) (T.n (T.n (T.n (T.l 308) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))))) (T.n (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))) (T.n (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))))) (T.n (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))) (T.n (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0))) (T.n (T.n (T.l 0) (T.l 0)) (T.n (T.l 0) (T.l 0)))))))))))

private def atIdx (i : ℕ) : ℕ := getAux tbl i 512

private def stepOk (m : ℕ) : Bool :=
  let a := atIdx (m - 2)
  let b := atIdx (m - 4)
  decide (1 ≤ a) && decide (a < m) && decide (1 ≤ b) && decide (b < m) &&
    (atIdx m == atIdx (m - a) + atIdx (m - b))

private def allRec : ℕ → Bool
  | 0 => true
  | j + 1 => stepOk (j + 5) && allRec j

private def goalOk (k : ℕ) : Bool :=
  decide (atIdx (2 * k - 1) < 2 * k + 1) && decide (atIdx (2 * k - 3) < 2 * k + 1)

private def allGoal : ℕ → Bool
  | 0 => true
  | j + 1 => goalOk (j + 100) && allGoal j

private theorem allRec_true : allRec 596 = true := by decide +kernel
private theorem allGoal_true : allGoal 201 = true := by decide +kernel

private theorem allRec_mem : ∀ N j, j < N → allRec N = true → stepOk (j + 5) = true := by
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hj h
    simp only [allRec, Bool.and_eq_true] at h
    by_cases hje : j = N
    · subst hje; exact h.1
    · exact ih j (by omega) h.2

private theorem allGoal_mem : ∀ N j, j < N → allGoal N = true → goalOk (j + 100) = true := by
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hj h
    simp only [allGoal, Bool.and_eq_true] at h
    by_cases hje : j = N
    · subst hje; exact h.1
    · exact ih j (by omega) h.2

private theorem tbl_rec (m : ℕ) (hm5 : 5 ≤ m) (hm600 : m ≤ 600) :
    1 ≤ atIdx (m - 2) ∧ atIdx (m - 2) < m ∧
    1 ≤ atIdx (m - 4) ∧ atIdx (m - 4) < m ∧
    atIdx m = atIdx (m - atIdx (m - 2)) + atIdx (m - atIdx (m - 4)) := by
  have h := allRec_mem 596 (m - 5) (by omega) allRec_true
  have hm : m - 5 + 5 = m := by omega
  rw [hm] at h
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem tbl_goal (k : ℕ) (hk100 : 100 ≤ k) (hk300 : k ≤ 300) :
    atIdx (2 * k - 1) < 2 * k + 1 ∧ atIdx (2 * k - 3) < 2 * k + 1 := by
  have h := allGoal_mem 201 (k - 100) (by omega) allGoal_true
  have hk : k - 100 + 100 = k := by omega
  rw [hk] at h
  simp only [goalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem tbl_base (m : ℕ) (h1 : 1 ≤ m) (h4 : m ≤ 4) : atIdx m = m := by
  interval_cases m <;> decide +kernel

end OeisA240809R1H2R1H1

open OeisA240809R1H2R1H1 in
theorem OMA.solution : OMA.R_oeis_a240809_R1_H2_R1.H1 := by
  intro k hk300 f hk100 hbase hrec
  have hagree : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * k → f m = atIdx m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1 hmk
      by_cases hm4 : m ≤ 4
      · rw [hbase m hm1 hm4, tbl_base m hm1 hm4]
      · have hm5 : 5 ≤ m := by omega
        have hm600 : m ≤ 600 := by omega
        obtain ⟨ha1, ham, hb1, hbm, htr⟩ := tbl_rec m hm5 hm600
        have hfm2 : f (m - 2) = atIdx (m - 2) := ih (m - 2) (by omega) (by omega) (by omega)
        have hfm4 : f (m - 4) = atIdx (m - 4) := ih (m - 4) (by omega) (by omega) (by omega)
        have hstep := (hrec m hm5 hmk).2.2
        rw [hstep, hfm2, hfm4, htr]
        rw [ih (m - atIdx (m - 2)) (by omega) (by omega) (by omega)]
        rw [ih (m - atIdx (m - 4)) (by omega) (by omega) (by omega)]
  rw [hagree (2 * k - 1) (by omega) (by omega), hagree (2 * k - 3) (by omega) (by omega)]
  exact tbl_goal k hk100 hk300
