import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

def F : Nat := 64409718565200018055131800965981532721782172857809350501197690249179126493865567364359901759424828815083117320871816463020106140978012140712246136492458377710508516955614515870499288921594586346123434331807801705332376438583499830732112050850081772212333495548954853961346428711348679625478228038619242902556432022520662136294311646067063179388639341640855877438120216959063800708753411615928938573254395045513558070216362196754072951643473322511231019894142562784272396885841079611839890149814550124393030219468266150465905824958020882254658486538494965874536709143517528519003174725978536489272424644581896134757504721500575093072296641784946756103722099098549878756050564348909508420874945649507385034268451885894558968007171124318151472664761569931491279455269105452696480012333296289382307693598923787428695573078870389236090124215970404454573387433784503725315189772967190896433139348977260395959589548517793461330628196613401917126378390242846932575232029873412419008507206900285437183141797412171062436383968842790359683220591416841842222511658140716647635269032404235004721905438667198590366480639741664109115150081918513665560555730228075742587325491912535123188628316469961574303233729674610898181081786065982252420557478741130812235511867872174763858096698469910542710610323243679621626208347732531647008976594369084181296766479490152665517956005888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isPr (x : Nat) : Bool := Nat.blt 640 x && Nat.blt x 410881 && Nat.beq (Nat.gcd x F) 1

def plist : List Nat := [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131]

def okP (k p : Nat) : Bool :=
  isPr p && isPr ((2 * k + 1 + p) / 2) && Nat.beq (2 * ((2 * k + 1 + p) / 2)) (2 * k + 1 + p)

def okK (k : Nat) : Bool := plist.any (okP k)

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem F_eq : F = Nat.factorial 640 := by decide +kernel

theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < Nat.minFac x := hm.pos
  have hmle : Nat.minFac x ≤ 640 := by
    by_contra hc
    have hc' : 641 ≤ Nat.minFac x := by omega
    have : 641 ^ 2 ≤ Nat.minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
    omega
  have hdF : Nat.minFac x ∣ F := by
    rw [F_eq]
    exact Nat.dvd_factorial hmpos hmle
  have hdx : Nat.minFac x ∣ x := Nat.minFac_dvd x
  have hg : Nat.minFac x ∣ Nat.gcd x F := Nat.dvd_gcd hdx hdF
  rw [h3] at hg
  exact hm.one_lt.ne' (Nat.dvd_one.mp hg)

theorem okK_sound (k : Nat) (h : okK k = true) :
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p := by
  unfold okK at h
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
  simp only [okP, Bool.and_eq_true, Nat.beq_eq] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  exact ⟨(2 * k + 1 + p) / 2, p, isPr_sound _ hp2, isPr_sound _ hp1, hp3⟩

theorem allOk_sound (lo : Nat) : ∀ c : Nat, allOk lo c = true → ∀ i, i < c → okK (lo + i) = true := by
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
    intro h i hi
    have h' : (allOk lo c && okK (lo + c)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.1 i hi
    · rw [hi]; exact h'.2

theorem shard0 : allOk 120001 1000 = true := by decide +kernel

theorem shard1 : allOk 121001 1000 = true := by decide +kernel

theorem shard2 : allOk 122001 1000 = true := by decide +kernel

theorem shard3 : allOk 123001 1000 = true := by decide +kernel

theorem shard4 : allOk 124001 1000 = true := by decide +kernel

theorem shard5 : allOk 125001 1000 = true := by decide +kernel

theorem shard6 : allOk 126001 1000 = true := by decide +kernel

theorem shard7 : allOk 127001 1000 = true := by decide +kernel

theorem shard8 : allOk 128001 1000 = true := by decide +kernel

theorem shard9 : allOk 129001 1000 = true := by decide +kernel

theorem shard10 : allOk 130001 1000 = true := by decide +kernel

theorem shard11 : allOk 131001 1000 = true := by decide +kernel

theorem shard12 : allOk 132001 1000 = true := by decide +kernel

theorem shard13 : allOk 133001 1000 = true := by decide +kernel

theorem shard14 : allOk 134001 1000 = true := by decide +kernel

theorem shard15 : allOk 135001 1000 = true := by decide +kernel

theorem shard16 : allOk 136001 1000 = true := by decide +kernel

theorem shard17 : allOk 137001 1000 = true := by decide +kernel

theorem shard18 : allOk 138001 1000 = true := by decide +kernel

theorem shard19 : allOk 139001 1000 = true := by decide +kernel

theorem shard20 : allOk 140001 1000 = true := by decide +kernel

theorem shard21 : allOk 141001 1000 = true := by decide +kernel

theorem shard22 : allOk 142001 1000 = true := by decide +kernel

theorem shard23 : allOk 143001 1000 = true := by decide +kernel

theorem shard24 : allOk 144001 1000 = true := by decide +kernel

theorem shard25 : allOk 145001 1000 = true := by decide +kernel

theorem shard26 : allOk 146001 1000 = true := by decide +kernel

theorem shard27 : allOk 147001 1000 = true := by decide +kernel

theorem shard28 : allOk 148001 1000 = true := by decide +kernel

theorem shard29 : allOk 149001 1000 = true := by decide +kernel

theorem shard30 : allOk 150001 1000 = true := by decide +kernel

theorem shard31 : allOk 151001 1000 = true := by decide +kernel

theorem shard32 : allOk 152001 1000 = true := by decide +kernel

theorem shard33 : allOk 153001 1000 = true := by decide +kernel

theorem shard34 : allOk 154001 1000 = true := by decide +kernel

theorem shard35 : allOk 155001 1000 = true := by decide +kernel

theorem shard36 : allOk 156001 1000 = true := by decide +kernel

theorem shard37 : allOk 157001 1000 = true := by decide +kernel

theorem shard38 : allOk 158001 1000 = true := by decide +kernel

theorem shard39 : allOk 159001 1000 = true := by decide +kernel

theorem shard40 : allOk 160001 1000 = true := by decide +kernel

theorem shard41 : allOk 161001 1000 = true := by decide +kernel

theorem shard42 : allOk 162001 1000 = true := by decide +kernel

theorem shard43 : allOk 163001 1000 = true := by decide +kernel

theorem shard44 : allOk 164001 1000 = true := by decide +kernel

theorem shard45 : allOk 165001 1000 = true := by decide +kernel

theorem shard46 : allOk 166001 1000 = true := by decide +kernel

theorem shard47 : allOk 167001 1000 = true := by decide +kernel

theorem shard48 : allOk 168001 1000 = true := by decide +kernel

theorem shard49 : allOk 169001 1000 = true := by decide +kernel

theorem shard50 : allOk 170001 1000 = true := by decide +kernel

theorem shard51 : allOk 171001 1000 = true := by decide +kernel

theorem shard52 : allOk 172001 1000 = true := by decide +kernel

theorem shard53 : allOk 173001 1000 = true := by decide +kernel

theorem shard54 : allOk 174001 1000 = true := by decide +kernel

theorem shard55 : allOk 175001 1000 = true := by decide +kernel

theorem shard56 : allOk 176001 1000 = true := by decide +kernel

theorem shard57 : allOk 177001 1000 = true := by decide +kernel

theorem shard58 : allOk 178001 1000 = true := by decide +kernel

theorem shard59 : allOk 179001 1000 = true := by decide +kernel

theorem shard60 : allOk 180001 1000 = true := by decide +kernel

theorem shard61 : allOk 181001 1000 = true := by decide +kernel

theorem shard62 : allOk 182001 1000 = true := by decide +kernel

theorem shard63 : allOk 183001 1000 = true := by decide +kernel

theorem shard64 : allOk 184001 1000 = true := by decide +kernel

theorem shard65 : allOk 185001 1000 = true := by decide +kernel

theorem shard66 : allOk 186001 1000 = true := by decide +kernel

theorem shard67 : allOk 187001 1000 = true := by decide +kernel

theorem shard68 : allOk 188001 1000 = true := by decide +kernel

theorem shard69 : allOk 189001 1000 = true := by decide +kernel

theorem shard70 : allOk 190001 1000 = true := by decide +kernel

theorem shard71 : allOk 191001 1000 = true := by decide +kernel

theorem shard72 : allOk 192001 1000 = true := by decide +kernel

theorem shard73 : allOk 193001 1000 = true := by decide +kernel

theorem shard74 : allOk 194001 1000 = true := by decide +kernel

theorem shard75 : allOk 195001 1000 = true := by decide +kernel

theorem shard76 : allOk 196001 1000 = true := by decide +kernel

theorem shard77 : allOk 197001 1000 = true := by decide +kernel

theorem shard78 : allOk 198001 1000 = true := by decide +kernel

theorem shard79 : allOk 199001 1000 = true := by decide +kernel

theorem shard80 : allOk 200001 1000 = true := by decide +kernel

theorem shard81 : allOk 201001 1000 = true := by decide +kernel

theorem shard82 : allOk 202001 1000 = true := by decide +kernel

theorem shard83 : allOk 203001 1000 = true := by decide +kernel

theorem shard84 : allOk 204001 1000 = true := by decide +kernel

theorem shard85 : allOk 205001 1000 = true := by decide +kernel

theorem shard86 : allOk 206001 1000 = true := by decide +kernel

theorem shard87 : allOk 207001 1000 = true := by decide +kernel

theorem shard88 : allOk 208001 1000 = true := by decide +kernel

theorem shard89 : allOk 209001 1000 = true := by decide +kernel

theorem shard90 : allOk 210001 1000 = true := by decide +kernel

theorem shard91 : allOk 211001 1000 = true := by decide +kernel

theorem shard92 : allOk 212001 1000 = true := by decide +kernel

theorem shard93 : allOk 213001 1000 = true := by decide +kernel

theorem shard94 : allOk 214001 1000 = true := by decide +kernel

theorem shard95 : allOk 215001 1000 = true := by decide +kernel

theorem shard96 : allOk 216001 1000 = true := by decide +kernel

theorem shard97 : allOk 217001 1000 = true := by decide +kernel

theorem shard98 : allOk 218001 1000 = true := by decide +kernel

theorem shard99 : allOk 219001 1000 = true := by decide +kernel

theorem shard100 : allOk 220001 1000 = true := by decide +kernel

theorem shard101 : allOk 221001 1000 = true := by decide +kernel

theorem shard102 : allOk 222001 1000 = true := by decide +kernel

theorem shard103 : allOk 223001 1000 = true := by decide +kernel

theorem shard104 : allOk 224001 1000 = true := by decide +kernel

theorem shard105 : allOk 225001 1000 = true := by decide +kernel

theorem shard106 : allOk 226001 1000 = true := by decide +kernel

theorem shard107 : allOk 227001 1000 = true := by decide +kernel

theorem shard108 : allOk 228001 1000 = true := by decide +kernel

theorem shard109 : allOk 229001 1000 = true := by decide +kernel

theorem shard110 : allOk 230001 1000 = true := by decide +kernel

theorem shard111 : allOk 231001 1000 = true := by decide +kernel

theorem shard112 : allOk 232001 1000 = true := by decide +kernel

theorem shard113 : allOk 233001 1000 = true := by decide +kernel

theorem shard114 : allOk 234001 1000 = true := by decide +kernel

theorem shard115 : allOk 235001 1000 = true := by decide +kernel

theorem shard116 : allOk 236001 1000 = true := by decide +kernel

theorem shard117 : allOk 237001 1000 = true := by decide +kernel

theorem shard118 : allOk 238001 1000 = true := by decide +kernel

theorem shard119 : allOk 239001 1000 = true := by decide +kernel

theorem shard120 : allOk 240001 1000 = true := by decide +kernel

theorem shard121 : allOk 241001 1000 = true := by decide +kernel

theorem shard122 : allOk 242001 1000 = true := by decide +kernel

theorem shard123 : allOk 243001 1000 = true := by decide +kernel

theorem shard124 : allOk 244001 1000 = true := by decide +kernel

theorem shard125 : allOk 245001 1000 = true := by decide +kernel

theorem shard126 : allOk 246001 1000 = true := by decide +kernel

theorem shard127 : allOk 247001 1000 = true := by decide +kernel

theorem shard128 : allOk 248001 1000 = true := by decide +kernel

theorem shard129 : allOk 249001 1000 = true := by decide +kernel

theorem shard130 : allOk 250001 1000 = true := by decide +kernel

theorem shard131 : allOk 251001 1000 = true := by decide +kernel

theorem shard132 : allOk 252001 1000 = true := by decide +kernel

theorem shard133 : allOk 253001 1000 = true := by decide +kernel

theorem shard134 : allOk 254001 1000 = true := by decide +kernel

theorem shard135 : allOk 255001 1000 = true := by decide +kernel

theorem shard136 : allOk 256001 1000 = true := by decide +kernel

theorem shard137 : allOk 257001 1000 = true := by decide +kernel

theorem shard138 : allOk 258001 1000 = true := by decide +kernel

theorem shard139 : allOk 259001 1000 = true := by decide +kernel

theorem shard140 : allOk 260001 1000 = true := by decide +kernel

theorem shard141 : allOk 261001 1000 = true := by decide +kernel

theorem shard142 : allOk 262001 1000 = true := by decide +kernel

theorem shard143 : allOk 263001 1000 = true := by decide +kernel

theorem shard144 : allOk 264001 1000 = true := by decide +kernel

theorem shard145 : allOk 265001 1000 = true := by decide +kernel

theorem shard146 : allOk 266001 1000 = true := by decide +kernel

theorem shard147 : allOk 267001 1000 = true := by decide +kernel

theorem shard148 : allOk 268001 1000 = true := by decide +kernel

theorem shard149 : allOk 269001 1000 = true := by decide +kernel

theorem shard150 : allOk 270001 1000 = true := by decide +kernel

theorem shard151 : allOk 271001 1000 = true := by decide +kernel

theorem shard152 : allOk 272001 1000 = true := by decide +kernel

theorem shard153 : allOk 273001 1000 = true := by decide +kernel

theorem shard154 : allOk 274001 1000 = true := by decide +kernel

theorem shard155 : allOk 275001 1000 = true := by decide +kernel

theorem shard156 : allOk 276001 1000 = true := by decide +kernel

theorem shard157 : allOk 277001 1000 = true := by decide +kernel

theorem shard158 : allOk 278001 1000 = true := by decide +kernel

theorem shard159 : allOk 279001 1000 = true := by decide +kernel

theorem shard160 : allOk 280001 1000 = true := by decide +kernel

theorem shard161 : allOk 281001 1000 = true := by decide +kernel

theorem shard162 : allOk 282001 1000 = true := by decide +kernel

theorem shard163 : allOk 283001 1000 = true := by decide +kernel

theorem shard164 : allOk 284001 1000 = true := by decide +kernel

theorem shard165 : allOk 285001 1000 = true := by decide +kernel

theorem shard166 : allOk 286001 1000 = true := by decide +kernel

theorem shard167 : allOk 287001 1000 = true := by decide +kernel

theorem shard168 : allOk 288001 1000 = true := by decide +kernel

theorem shard169 : allOk 289001 1000 = true := by decide +kernel

theorem shard170 : allOk 290001 1000 = true := by decide +kernel

theorem shard171 : allOk 291001 1000 = true := by decide +kernel

theorem shard172 : allOk 292001 1000 = true := by decide +kernel

theorem shard173 : allOk 293001 1000 = true := by decide +kernel

theorem shard174 : allOk 294001 1000 = true := by decide +kernel

theorem shard175 : allOk 295001 1000 = true := by decide +kernel

theorem shard176 : allOk 296001 1000 = true := by decide +kernel

theorem shard177 : allOk 297001 1000 = true := by decide +kernel

theorem shard178 : allOk 298001 1000 = true := by decide +kernel

theorem shard179 : allOk 299001 1000 = true := by decide +kernel

theorem shard180 : allOk 300001 1000 = true := by decide +kernel

theorem shard181 : allOk 301001 1000 = true := by decide +kernel

theorem shard182 : allOk 302001 1000 = true := by decide +kernel

theorem shard183 : allOk 303001 1000 = true := by decide +kernel

theorem shard184 : allOk 304001 1000 = true := by decide +kernel

theorem shard185 : allOk 305001 1000 = true := by decide +kernel

theorem shard186 : allOk 306001 1000 = true := by decide +kernel

theorem shard187 : allOk 307001 1000 = true := by decide +kernel

theorem shard188 : allOk 308001 1000 = true := by decide +kernel

theorem shard189 : allOk 309001 1000 = true := by decide +kernel

theorem shard190 : allOk 310001 1000 = true := by decide +kernel

theorem shard191 : allOk 311001 1000 = true := by decide +kernel

theorem shard192 : allOk 312001 1000 = true := by decide +kernel

theorem shard193 : allOk 313001 1000 = true := by decide +kernel

theorem shard194 : allOk 314001 1000 = true := by decide +kernel

theorem shard195 : allOk 315001 1000 = true := by decide +kernel

theorem shard196 : allOk 316001 1000 = true := by decide +kernel

theorem shard197 : allOk 317001 1000 = true := by decide +kernel

theorem shard198 : allOk 318001 1000 = true := by decide +kernel

theorem shard199 : allOk 319001 1000 = true := by decide +kernel

theorem shard200 : allOk 320001 1000 = true := by decide +kernel

theorem shard201 : allOk 321001 1000 = true := by decide +kernel

theorem shard202 : allOk 322001 1000 = true := by decide +kernel

theorem shard203 : allOk 323001 1000 = true := by decide +kernel

theorem shard204 : allOk 324001 1000 = true := by decide +kernel

theorem shard205 : allOk 325001 1000 = true := by decide +kernel

theorem shard206 : allOk 326001 1000 = true := by decide +kernel

theorem shard207 : allOk 327001 1000 = true := by decide +kernel

theorem shard208 : allOk 328001 1000 = true := by decide +kernel

theorem shard209 : allOk 329001 1000 = true := by decide +kernel

theorem shard210 : allOk 330001 1000 = true := by decide +kernel

theorem shard211 : allOk 331001 1000 = true := by decide +kernel

theorem shard212 : allOk 332001 1000 = true := by decide +kernel

theorem shard213 : allOk 333001 1000 = true := by decide +kernel

theorem shard214 : allOk 334001 1000 = true := by decide +kernel

theorem shard215 : allOk 335001 1000 = true := by decide +kernel

theorem shard216 : allOk 336001 1000 = true := by decide +kernel

theorem shard217 : allOk 337001 1000 = true := by decide +kernel

theorem shard218 : allOk 338001 1000 = true := by decide +kernel

theorem shard219 : allOk 339001 1000 = true := by decide +kernel

theorem shard220 : allOk 340001 1000 = true := by decide +kernel

theorem shard221 : allOk 341001 1000 = true := by decide +kernel

theorem shard222 : allOk 342001 1000 = true := by decide +kernel

theorem shard223 : allOk 343001 1000 = true := by decide +kernel

theorem shard224 : allOk 344001 1000 = true := by decide +kernel

theorem shard225 : allOk 345001 1000 = true := by decide +kernel

theorem shard226 : allOk 346001 1000 = true := by decide +kernel

theorem shard227 : allOk 347001 1000 = true := by decide +kernel

theorem shard228 : allOk 348001 1000 = true := by decide +kernel

theorem shard229 : allOk 349001 1000 = true := by decide +kernel

theorem shard230 : allOk 350001 1000 = true := by decide +kernel

theorem shard231 : allOk 351001 1000 = true := by decide +kernel

theorem shard232 : allOk 352001 1000 = true := by decide +kernel

theorem shard233 : allOk 353001 1000 = true := by decide +kernel

theorem shard234 : allOk 354001 1000 = true := by decide +kernel

theorem shard235 : allOk 355001 1000 = true := by decide +kernel

theorem shard236 : allOk 356001 1000 = true := by decide +kernel

theorem shard237 : allOk 357001 1000 = true := by decide +kernel

theorem shard238 : allOk 358001 1000 = true := by decide +kernel

theorem shard239 : allOk 359001 1000 = true := by decide +kernel

theorem shard240 : allOk 360001 1000 = true := by decide +kernel

theorem shard241 : allOk 361001 1000 = true := by decide +kernel

theorem shard242 : allOk 362001 1000 = true := by decide +kernel

theorem shard243 : allOk 363001 1000 = true := by decide +kernel

theorem shard244 : allOk 364001 1000 = true := by decide +kernel

theorem shard245 : allOk 365001 1000 = true := by decide +kernel

theorem shard246 : allOk 366001 1000 = true := by decide +kernel

theorem shard247 : allOk 367001 1000 = true := by decide +kernel

theorem shard248 : allOk 368001 1000 = true := by decide +kernel

theorem shard249 : allOk 369001 1000 = true := by decide +kernel

theorem shard250 : allOk 370001 1000 = true := by decide +kernel

theorem shard251 : allOk 371001 1000 = true := by decide +kernel

theorem shard252 : allOk 372001 1000 = true := by decide +kernel

theorem shard253 : allOk 373001 1000 = true := by decide +kernel

theorem shard254 : allOk 374001 1000 = true := by decide +kernel

theorem shard255 : allOk 375001 1000 = true := by decide +kernel

theorem shard256 : allOk 376001 1000 = true := by decide +kernel

theorem shard257 : allOk 377001 1000 = true := by decide +kernel

theorem shard258 : allOk 378001 1000 = true := by decide +kernel

theorem shard259 : allOk 379001 1000 = true := by decide +kernel

theorem shard260 : allOk 380001 1000 = true := by decide +kernel

theorem shard261 : allOk 381001 1000 = true := by decide +kernel

theorem shard262 : allOk 382001 1000 = true := by decide +kernel

theorem shard263 : allOk 383001 1000 = true := by decide +kernel

theorem shard264 : allOk 384001 1000 = true := by decide +kernel

theorem shard265 : allOk 385001 1000 = true := by decide +kernel

theorem shard266 : allOk 386001 1000 = true := by decide +kernel

theorem shard267 : allOk 387001 1000 = true := by decide +kernel

theorem shard268 : allOk 388001 1000 = true := by decide +kernel

theorem shard269 : allOk 389001 1000 = true := by decide +kernel

theorem shard270 : allOk 390001 1000 = true := by decide +kernel

theorem shard271 : allOk 391001 1000 = true := by decide +kernel

theorem shard272 : allOk 392001 1000 = true := by decide +kernel

theorem shard273 : allOk 393001 1000 = true := by decide +kernel

theorem shard274 : allOk 394001 1000 = true := by decide +kernel

theorem shard275 : allOk 395001 1000 = true := by decide +kernel

theorem shard276 : allOk 396001 1000 = true := by decide +kernel

theorem shard277 : allOk 397001 1000 = true := by decide +kernel

theorem shard278 : allOk 398001 1000 = true := by decide +kernel

theorem shard279 : allOk 399001 1000 = true := by decide +kernel

theorem range_ok (k : Nat) (h1 : 120001 ≤ k) (h2 : k ≤ 400000) : okK k = true := by
  by_cases hc0 : k < 260001
  · by_cases hc1 : k < 190001
    · by_cases hc2 : k < 155001
      · by_cases hc3 : k < 137001
        · by_cases hc4 : k < 128001
          · by_cases hc5 : k < 124001
            · by_cases hc6 : k < 122001
              · by_cases hc7 : k < 121001
                · have := allOk_sound 120001 1000 shard0 (k - 120001) (by omega)
                  rwa [show 120001 + (k - 120001) = k by omega] at this
                · have := allOk_sound 121001 1000 shard1 (k - 121001) (by omega)
                  rwa [show 121001 + (k - 121001) = k by omega] at this
              · by_cases hc7 : k < 123001
                · have := allOk_sound 122001 1000 shard2 (k - 122001) (by omega)
                  rwa [show 122001 + (k - 122001) = k by omega] at this
                · have := allOk_sound 123001 1000 shard3 (k - 123001) (by omega)
                  rwa [show 123001 + (k - 123001) = k by omega] at this
            · by_cases hc6 : k < 126001
              · by_cases hc7 : k < 125001
                · have := allOk_sound 124001 1000 shard4 (k - 124001) (by omega)
                  rwa [show 124001 + (k - 124001) = k by omega] at this
                · have := allOk_sound 125001 1000 shard5 (k - 125001) (by omega)
                  rwa [show 125001 + (k - 125001) = k by omega] at this
              · by_cases hc7 : k < 127001
                · have := allOk_sound 126001 1000 shard6 (k - 126001) (by omega)
                  rwa [show 126001 + (k - 126001) = k by omega] at this
                · have := allOk_sound 127001 1000 shard7 (k - 127001) (by omega)
                  rwa [show 127001 + (k - 127001) = k by omega] at this
          · by_cases hc5 : k < 132001
            · by_cases hc6 : k < 130001
              · by_cases hc7 : k < 129001
                · have := allOk_sound 128001 1000 shard8 (k - 128001) (by omega)
                  rwa [show 128001 + (k - 128001) = k by omega] at this
                · have := allOk_sound 129001 1000 shard9 (k - 129001) (by omega)
                  rwa [show 129001 + (k - 129001) = k by omega] at this
              · by_cases hc7 : k < 131001
                · have := allOk_sound 130001 1000 shard10 (k - 130001) (by omega)
                  rwa [show 130001 + (k - 130001) = k by omega] at this
                · have := allOk_sound 131001 1000 shard11 (k - 131001) (by omega)
                  rwa [show 131001 + (k - 131001) = k by omega] at this
            · by_cases hc6 : k < 134001
              · by_cases hc7 : k < 133001
                · have := allOk_sound 132001 1000 shard12 (k - 132001) (by omega)
                  rwa [show 132001 + (k - 132001) = k by omega] at this
                · have := allOk_sound 133001 1000 shard13 (k - 133001) (by omega)
                  rwa [show 133001 + (k - 133001) = k by omega] at this
              · by_cases hc7 : k < 135001
                · have := allOk_sound 134001 1000 shard14 (k - 134001) (by omega)
                  rwa [show 134001 + (k - 134001) = k by omega] at this
                · by_cases hc8 : k < 136001
                  · have := allOk_sound 135001 1000 shard15 (k - 135001) (by omega)
                    rwa [show 135001 + (k - 135001) = k by omega] at this
                  · have := allOk_sound 136001 1000 shard16 (k - 136001) (by omega)
                    rwa [show 136001 + (k - 136001) = k by omega] at this
        · by_cases hc4 : k < 146001
          · by_cases hc5 : k < 141001
            · by_cases hc6 : k < 139001
              · by_cases hc7 : k < 138001
                · have := allOk_sound 137001 1000 shard17 (k - 137001) (by omega)
                  rwa [show 137001 + (k - 137001) = k by omega] at this
                · have := allOk_sound 138001 1000 shard18 (k - 138001) (by omega)
                  rwa [show 138001 + (k - 138001) = k by omega] at this
              · by_cases hc7 : k < 140001
                · have := allOk_sound 139001 1000 shard19 (k - 139001) (by omega)
                  rwa [show 139001 + (k - 139001) = k by omega] at this
                · have := allOk_sound 140001 1000 shard20 (k - 140001) (by omega)
                  rwa [show 140001 + (k - 140001) = k by omega] at this
            · by_cases hc6 : k < 143001
              · by_cases hc7 : k < 142001
                · have := allOk_sound 141001 1000 shard21 (k - 141001) (by omega)
                  rwa [show 141001 + (k - 141001) = k by omega] at this
                · have := allOk_sound 142001 1000 shard22 (k - 142001) (by omega)
                  rwa [show 142001 + (k - 142001) = k by omega] at this
              · by_cases hc7 : k < 144001
                · have := allOk_sound 143001 1000 shard23 (k - 143001) (by omega)
                  rwa [show 143001 + (k - 143001) = k by omega] at this
                · by_cases hc8 : k < 145001
                  · have := allOk_sound 144001 1000 shard24 (k - 144001) (by omega)
                    rwa [show 144001 + (k - 144001) = k by omega] at this
                  · have := allOk_sound 145001 1000 shard25 (k - 145001) (by omega)
                    rwa [show 145001 + (k - 145001) = k by omega] at this
          · by_cases hc5 : k < 150001
            · by_cases hc6 : k < 148001
              · by_cases hc7 : k < 147001
                · have := allOk_sound 146001 1000 shard26 (k - 146001) (by omega)
                  rwa [show 146001 + (k - 146001) = k by omega] at this
                · have := allOk_sound 147001 1000 shard27 (k - 147001) (by omega)
                  rwa [show 147001 + (k - 147001) = k by omega] at this
              · by_cases hc7 : k < 149001
                · have := allOk_sound 148001 1000 shard28 (k - 148001) (by omega)
                  rwa [show 148001 + (k - 148001) = k by omega] at this
                · have := allOk_sound 149001 1000 shard29 (k - 149001) (by omega)
                  rwa [show 149001 + (k - 149001) = k by omega] at this
            · by_cases hc6 : k < 152001
              · by_cases hc7 : k < 151001
                · have := allOk_sound 150001 1000 shard30 (k - 150001) (by omega)
                  rwa [show 150001 + (k - 150001) = k by omega] at this
                · have := allOk_sound 151001 1000 shard31 (k - 151001) (by omega)
                  rwa [show 151001 + (k - 151001) = k by omega] at this
              · by_cases hc7 : k < 153001
                · have := allOk_sound 152001 1000 shard32 (k - 152001) (by omega)
                  rwa [show 152001 + (k - 152001) = k by omega] at this
                · by_cases hc8 : k < 154001
                  · have := allOk_sound 153001 1000 shard33 (k - 153001) (by omega)
                    rwa [show 153001 + (k - 153001) = k by omega] at this
                  · have := allOk_sound 154001 1000 shard34 (k - 154001) (by omega)
                    rwa [show 154001 + (k - 154001) = k by omega] at this
      · by_cases hc3 : k < 172001
        · by_cases hc4 : k < 163001
          · by_cases hc5 : k < 159001
            · by_cases hc6 : k < 157001
              · by_cases hc7 : k < 156001
                · have := allOk_sound 155001 1000 shard35 (k - 155001) (by omega)
                  rwa [show 155001 + (k - 155001) = k by omega] at this
                · have := allOk_sound 156001 1000 shard36 (k - 156001) (by omega)
                  rwa [show 156001 + (k - 156001) = k by omega] at this
              · by_cases hc7 : k < 158001
                · have := allOk_sound 157001 1000 shard37 (k - 157001) (by omega)
                  rwa [show 157001 + (k - 157001) = k by omega] at this
                · have := allOk_sound 158001 1000 shard38 (k - 158001) (by omega)
                  rwa [show 158001 + (k - 158001) = k by omega] at this
            · by_cases hc6 : k < 161001
              · by_cases hc7 : k < 160001
                · have := allOk_sound 159001 1000 shard39 (k - 159001) (by omega)
                  rwa [show 159001 + (k - 159001) = k by omega] at this
                · have := allOk_sound 160001 1000 shard40 (k - 160001) (by omega)
                  rwa [show 160001 + (k - 160001) = k by omega] at this
              · by_cases hc7 : k < 162001
                · have := allOk_sound 161001 1000 shard41 (k - 161001) (by omega)
                  rwa [show 161001 + (k - 161001) = k by omega] at this
                · have := allOk_sound 162001 1000 shard42 (k - 162001) (by omega)
                  rwa [show 162001 + (k - 162001) = k by omega] at this
          · by_cases hc5 : k < 167001
            · by_cases hc6 : k < 165001
              · by_cases hc7 : k < 164001
                · have := allOk_sound 163001 1000 shard43 (k - 163001) (by omega)
                  rwa [show 163001 + (k - 163001) = k by omega] at this
                · have := allOk_sound 164001 1000 shard44 (k - 164001) (by omega)
                  rwa [show 164001 + (k - 164001) = k by omega] at this
              · by_cases hc7 : k < 166001
                · have := allOk_sound 165001 1000 shard45 (k - 165001) (by omega)
                  rwa [show 165001 + (k - 165001) = k by omega] at this
                · have := allOk_sound 166001 1000 shard46 (k - 166001) (by omega)
                  rwa [show 166001 + (k - 166001) = k by omega] at this
            · by_cases hc6 : k < 169001
              · by_cases hc7 : k < 168001
                · have := allOk_sound 167001 1000 shard47 (k - 167001) (by omega)
                  rwa [show 167001 + (k - 167001) = k by omega] at this
                · have := allOk_sound 168001 1000 shard48 (k - 168001) (by omega)
                  rwa [show 168001 + (k - 168001) = k by omega] at this
              · by_cases hc7 : k < 170001
                · have := allOk_sound 169001 1000 shard49 (k - 169001) (by omega)
                  rwa [show 169001 + (k - 169001) = k by omega] at this
                · by_cases hc8 : k < 171001
                  · have := allOk_sound 170001 1000 shard50 (k - 170001) (by omega)
                    rwa [show 170001 + (k - 170001) = k by omega] at this
                  · have := allOk_sound 171001 1000 shard51 (k - 171001) (by omega)
                    rwa [show 171001 + (k - 171001) = k by omega] at this
        · by_cases hc4 : k < 181001
          · by_cases hc5 : k < 176001
            · by_cases hc6 : k < 174001
              · by_cases hc7 : k < 173001
                · have := allOk_sound 172001 1000 shard52 (k - 172001) (by omega)
                  rwa [show 172001 + (k - 172001) = k by omega] at this
                · have := allOk_sound 173001 1000 shard53 (k - 173001) (by omega)
                  rwa [show 173001 + (k - 173001) = k by omega] at this
              · by_cases hc7 : k < 175001
                · have := allOk_sound 174001 1000 shard54 (k - 174001) (by omega)
                  rwa [show 174001 + (k - 174001) = k by omega] at this
                · have := allOk_sound 175001 1000 shard55 (k - 175001) (by omega)
                  rwa [show 175001 + (k - 175001) = k by omega] at this
            · by_cases hc6 : k < 178001
              · by_cases hc7 : k < 177001
                · have := allOk_sound 176001 1000 shard56 (k - 176001) (by omega)
                  rwa [show 176001 + (k - 176001) = k by omega] at this
                · have := allOk_sound 177001 1000 shard57 (k - 177001) (by omega)
                  rwa [show 177001 + (k - 177001) = k by omega] at this
              · by_cases hc7 : k < 179001
                · have := allOk_sound 178001 1000 shard58 (k - 178001) (by omega)
                  rwa [show 178001 + (k - 178001) = k by omega] at this
                · by_cases hc8 : k < 180001
                  · have := allOk_sound 179001 1000 shard59 (k - 179001) (by omega)
                    rwa [show 179001 + (k - 179001) = k by omega] at this
                  · have := allOk_sound 180001 1000 shard60 (k - 180001) (by omega)
                    rwa [show 180001 + (k - 180001) = k by omega] at this
          · by_cases hc5 : k < 185001
            · by_cases hc6 : k < 183001
              · by_cases hc7 : k < 182001
                · have := allOk_sound 181001 1000 shard61 (k - 181001) (by omega)
                  rwa [show 181001 + (k - 181001) = k by omega] at this
                · have := allOk_sound 182001 1000 shard62 (k - 182001) (by omega)
                  rwa [show 182001 + (k - 182001) = k by omega] at this
              · by_cases hc7 : k < 184001
                · have := allOk_sound 183001 1000 shard63 (k - 183001) (by omega)
                  rwa [show 183001 + (k - 183001) = k by omega] at this
                · have := allOk_sound 184001 1000 shard64 (k - 184001) (by omega)
                  rwa [show 184001 + (k - 184001) = k by omega] at this
            · by_cases hc6 : k < 187001
              · by_cases hc7 : k < 186001
                · have := allOk_sound 185001 1000 shard65 (k - 185001) (by omega)
                  rwa [show 185001 + (k - 185001) = k by omega] at this
                · have := allOk_sound 186001 1000 shard66 (k - 186001) (by omega)
                  rwa [show 186001 + (k - 186001) = k by omega] at this
              · by_cases hc7 : k < 188001
                · have := allOk_sound 187001 1000 shard67 (k - 187001) (by omega)
                  rwa [show 187001 + (k - 187001) = k by omega] at this
                · by_cases hc8 : k < 189001
                  · have := allOk_sound 188001 1000 shard68 (k - 188001) (by omega)
                    rwa [show 188001 + (k - 188001) = k by omega] at this
                  · have := allOk_sound 189001 1000 shard69 (k - 189001) (by omega)
                    rwa [show 189001 + (k - 189001) = k by omega] at this
    · by_cases hc2 : k < 225001
      · by_cases hc3 : k < 207001
        · by_cases hc4 : k < 198001
          · by_cases hc5 : k < 194001
            · by_cases hc6 : k < 192001
              · by_cases hc7 : k < 191001
                · have := allOk_sound 190001 1000 shard70 (k - 190001) (by omega)
                  rwa [show 190001 + (k - 190001) = k by omega] at this
                · have := allOk_sound 191001 1000 shard71 (k - 191001) (by omega)
                  rwa [show 191001 + (k - 191001) = k by omega] at this
              · by_cases hc7 : k < 193001
                · have := allOk_sound 192001 1000 shard72 (k - 192001) (by omega)
                  rwa [show 192001 + (k - 192001) = k by omega] at this
                · have := allOk_sound 193001 1000 shard73 (k - 193001) (by omega)
                  rwa [show 193001 + (k - 193001) = k by omega] at this
            · by_cases hc6 : k < 196001
              · by_cases hc7 : k < 195001
                · have := allOk_sound 194001 1000 shard74 (k - 194001) (by omega)
                  rwa [show 194001 + (k - 194001) = k by omega] at this
                · have := allOk_sound 195001 1000 shard75 (k - 195001) (by omega)
                  rwa [show 195001 + (k - 195001) = k by omega] at this
              · by_cases hc7 : k < 197001
                · have := allOk_sound 196001 1000 shard76 (k - 196001) (by omega)
                  rwa [show 196001 + (k - 196001) = k by omega] at this
                · have := allOk_sound 197001 1000 shard77 (k - 197001) (by omega)
                  rwa [show 197001 + (k - 197001) = k by omega] at this
          · by_cases hc5 : k < 202001
            · by_cases hc6 : k < 200001
              · by_cases hc7 : k < 199001
                · have := allOk_sound 198001 1000 shard78 (k - 198001) (by omega)
                  rwa [show 198001 + (k - 198001) = k by omega] at this
                · have := allOk_sound 199001 1000 shard79 (k - 199001) (by omega)
                  rwa [show 199001 + (k - 199001) = k by omega] at this
              · by_cases hc7 : k < 201001
                · have := allOk_sound 200001 1000 shard80 (k - 200001) (by omega)
                  rwa [show 200001 + (k - 200001) = k by omega] at this
                · have := allOk_sound 201001 1000 shard81 (k - 201001) (by omega)
                  rwa [show 201001 + (k - 201001) = k by omega] at this
            · by_cases hc6 : k < 204001
              · by_cases hc7 : k < 203001
                · have := allOk_sound 202001 1000 shard82 (k - 202001) (by omega)
                  rwa [show 202001 + (k - 202001) = k by omega] at this
                · have := allOk_sound 203001 1000 shard83 (k - 203001) (by omega)
                  rwa [show 203001 + (k - 203001) = k by omega] at this
              · by_cases hc7 : k < 205001
                · have := allOk_sound 204001 1000 shard84 (k - 204001) (by omega)
                  rwa [show 204001 + (k - 204001) = k by omega] at this
                · by_cases hc8 : k < 206001
                  · have := allOk_sound 205001 1000 shard85 (k - 205001) (by omega)
                    rwa [show 205001 + (k - 205001) = k by omega] at this
                  · have := allOk_sound 206001 1000 shard86 (k - 206001) (by omega)
                    rwa [show 206001 + (k - 206001) = k by omega] at this
        · by_cases hc4 : k < 216001
          · by_cases hc5 : k < 211001
            · by_cases hc6 : k < 209001
              · by_cases hc7 : k < 208001
                · have := allOk_sound 207001 1000 shard87 (k - 207001) (by omega)
                  rwa [show 207001 + (k - 207001) = k by omega] at this
                · have := allOk_sound 208001 1000 shard88 (k - 208001) (by omega)
                  rwa [show 208001 + (k - 208001) = k by omega] at this
              · by_cases hc7 : k < 210001
                · have := allOk_sound 209001 1000 shard89 (k - 209001) (by omega)
                  rwa [show 209001 + (k - 209001) = k by omega] at this
                · have := allOk_sound 210001 1000 shard90 (k - 210001) (by omega)
                  rwa [show 210001 + (k - 210001) = k by omega] at this
            · by_cases hc6 : k < 213001
              · by_cases hc7 : k < 212001
                · have := allOk_sound 211001 1000 shard91 (k - 211001) (by omega)
                  rwa [show 211001 + (k - 211001) = k by omega] at this
                · have := allOk_sound 212001 1000 shard92 (k - 212001) (by omega)
                  rwa [show 212001 + (k - 212001) = k by omega] at this
              · by_cases hc7 : k < 214001
                · have := allOk_sound 213001 1000 shard93 (k - 213001) (by omega)
                  rwa [show 213001 + (k - 213001) = k by omega] at this
                · by_cases hc8 : k < 215001
                  · have := allOk_sound 214001 1000 shard94 (k - 214001) (by omega)
                    rwa [show 214001 + (k - 214001) = k by omega] at this
                  · have := allOk_sound 215001 1000 shard95 (k - 215001) (by omega)
                    rwa [show 215001 + (k - 215001) = k by omega] at this
          · by_cases hc5 : k < 220001
            · by_cases hc6 : k < 218001
              · by_cases hc7 : k < 217001
                · have := allOk_sound 216001 1000 shard96 (k - 216001) (by omega)
                  rwa [show 216001 + (k - 216001) = k by omega] at this
                · have := allOk_sound 217001 1000 shard97 (k - 217001) (by omega)
                  rwa [show 217001 + (k - 217001) = k by omega] at this
              · by_cases hc7 : k < 219001
                · have := allOk_sound 218001 1000 shard98 (k - 218001) (by omega)
                  rwa [show 218001 + (k - 218001) = k by omega] at this
                · have := allOk_sound 219001 1000 shard99 (k - 219001) (by omega)
                  rwa [show 219001 + (k - 219001) = k by omega] at this
            · by_cases hc6 : k < 222001
              · by_cases hc7 : k < 221001
                · have := allOk_sound 220001 1000 shard100 (k - 220001) (by omega)
                  rwa [show 220001 + (k - 220001) = k by omega] at this
                · have := allOk_sound 221001 1000 shard101 (k - 221001) (by omega)
                  rwa [show 221001 + (k - 221001) = k by omega] at this
              · by_cases hc7 : k < 223001
                · have := allOk_sound 222001 1000 shard102 (k - 222001) (by omega)
                  rwa [show 222001 + (k - 222001) = k by omega] at this
                · by_cases hc8 : k < 224001
                  · have := allOk_sound 223001 1000 shard103 (k - 223001) (by omega)
                    rwa [show 223001 + (k - 223001) = k by omega] at this
                  · have := allOk_sound 224001 1000 shard104 (k - 224001) (by omega)
                    rwa [show 224001 + (k - 224001) = k by omega] at this
      · by_cases hc3 : k < 242001
        · by_cases hc4 : k < 233001
          · by_cases hc5 : k < 229001
            · by_cases hc6 : k < 227001
              · by_cases hc7 : k < 226001
                · have := allOk_sound 225001 1000 shard105 (k - 225001) (by omega)
                  rwa [show 225001 + (k - 225001) = k by omega] at this
                · have := allOk_sound 226001 1000 shard106 (k - 226001) (by omega)
                  rwa [show 226001 + (k - 226001) = k by omega] at this
              · by_cases hc7 : k < 228001
                · have := allOk_sound 227001 1000 shard107 (k - 227001) (by omega)
                  rwa [show 227001 + (k - 227001) = k by omega] at this
                · have := allOk_sound 228001 1000 shard108 (k - 228001) (by omega)
                  rwa [show 228001 + (k - 228001) = k by omega] at this
            · by_cases hc6 : k < 231001
              · by_cases hc7 : k < 230001
                · have := allOk_sound 229001 1000 shard109 (k - 229001) (by omega)
                  rwa [show 229001 + (k - 229001) = k by omega] at this
                · have := allOk_sound 230001 1000 shard110 (k - 230001) (by omega)
                  rwa [show 230001 + (k - 230001) = k by omega] at this
              · by_cases hc7 : k < 232001
                · have := allOk_sound 231001 1000 shard111 (k - 231001) (by omega)
                  rwa [show 231001 + (k - 231001) = k by omega] at this
                · have := allOk_sound 232001 1000 shard112 (k - 232001) (by omega)
                  rwa [show 232001 + (k - 232001) = k by omega] at this
          · by_cases hc5 : k < 237001
            · by_cases hc6 : k < 235001
              · by_cases hc7 : k < 234001
                · have := allOk_sound 233001 1000 shard113 (k - 233001) (by omega)
                  rwa [show 233001 + (k - 233001) = k by omega] at this
                · have := allOk_sound 234001 1000 shard114 (k - 234001) (by omega)
                  rwa [show 234001 + (k - 234001) = k by omega] at this
              · by_cases hc7 : k < 236001
                · have := allOk_sound 235001 1000 shard115 (k - 235001) (by omega)
                  rwa [show 235001 + (k - 235001) = k by omega] at this
                · have := allOk_sound 236001 1000 shard116 (k - 236001) (by omega)
                  rwa [show 236001 + (k - 236001) = k by omega] at this
            · by_cases hc6 : k < 239001
              · by_cases hc7 : k < 238001
                · have := allOk_sound 237001 1000 shard117 (k - 237001) (by omega)
                  rwa [show 237001 + (k - 237001) = k by omega] at this
                · have := allOk_sound 238001 1000 shard118 (k - 238001) (by omega)
                  rwa [show 238001 + (k - 238001) = k by omega] at this
              · by_cases hc7 : k < 240001
                · have := allOk_sound 239001 1000 shard119 (k - 239001) (by omega)
                  rwa [show 239001 + (k - 239001) = k by omega] at this
                · by_cases hc8 : k < 241001
                  · have := allOk_sound 240001 1000 shard120 (k - 240001) (by omega)
                    rwa [show 240001 + (k - 240001) = k by omega] at this
                  · have := allOk_sound 241001 1000 shard121 (k - 241001) (by omega)
                    rwa [show 241001 + (k - 241001) = k by omega] at this
        · by_cases hc4 : k < 251001
          · by_cases hc5 : k < 246001
            · by_cases hc6 : k < 244001
              · by_cases hc7 : k < 243001
                · have := allOk_sound 242001 1000 shard122 (k - 242001) (by omega)
                  rwa [show 242001 + (k - 242001) = k by omega] at this
                · have := allOk_sound 243001 1000 shard123 (k - 243001) (by omega)
                  rwa [show 243001 + (k - 243001) = k by omega] at this
              · by_cases hc7 : k < 245001
                · have := allOk_sound 244001 1000 shard124 (k - 244001) (by omega)
                  rwa [show 244001 + (k - 244001) = k by omega] at this
                · have := allOk_sound 245001 1000 shard125 (k - 245001) (by omega)
                  rwa [show 245001 + (k - 245001) = k by omega] at this
            · by_cases hc6 : k < 248001
              · by_cases hc7 : k < 247001
                · have := allOk_sound 246001 1000 shard126 (k - 246001) (by omega)
                  rwa [show 246001 + (k - 246001) = k by omega] at this
                · have := allOk_sound 247001 1000 shard127 (k - 247001) (by omega)
                  rwa [show 247001 + (k - 247001) = k by omega] at this
              · by_cases hc7 : k < 249001
                · have := allOk_sound 248001 1000 shard128 (k - 248001) (by omega)
                  rwa [show 248001 + (k - 248001) = k by omega] at this
                · by_cases hc8 : k < 250001
                  · have := allOk_sound 249001 1000 shard129 (k - 249001) (by omega)
                    rwa [show 249001 + (k - 249001) = k by omega] at this
                  · have := allOk_sound 250001 1000 shard130 (k - 250001) (by omega)
                    rwa [show 250001 + (k - 250001) = k by omega] at this
          · by_cases hc5 : k < 255001
            · by_cases hc6 : k < 253001
              · by_cases hc7 : k < 252001
                · have := allOk_sound 251001 1000 shard131 (k - 251001) (by omega)
                  rwa [show 251001 + (k - 251001) = k by omega] at this
                · have := allOk_sound 252001 1000 shard132 (k - 252001) (by omega)
                  rwa [show 252001 + (k - 252001) = k by omega] at this
              · by_cases hc7 : k < 254001
                · have := allOk_sound 253001 1000 shard133 (k - 253001) (by omega)
                  rwa [show 253001 + (k - 253001) = k by omega] at this
                · have := allOk_sound 254001 1000 shard134 (k - 254001) (by omega)
                  rwa [show 254001 + (k - 254001) = k by omega] at this
            · by_cases hc6 : k < 257001
              · by_cases hc7 : k < 256001
                · have := allOk_sound 255001 1000 shard135 (k - 255001) (by omega)
                  rwa [show 255001 + (k - 255001) = k by omega] at this
                · have := allOk_sound 256001 1000 shard136 (k - 256001) (by omega)
                  rwa [show 256001 + (k - 256001) = k by omega] at this
              · by_cases hc7 : k < 258001
                · have := allOk_sound 257001 1000 shard137 (k - 257001) (by omega)
                  rwa [show 257001 + (k - 257001) = k by omega] at this
                · by_cases hc8 : k < 259001
                  · have := allOk_sound 258001 1000 shard138 (k - 258001) (by omega)
                    rwa [show 258001 + (k - 258001) = k by omega] at this
                  · have := allOk_sound 259001 1000 shard139 (k - 259001) (by omega)
                    rwa [show 259001 + (k - 259001) = k by omega] at this
  · by_cases hc1 : k < 330001
    · by_cases hc2 : k < 295001
      · by_cases hc3 : k < 277001
        · by_cases hc4 : k < 268001
          · by_cases hc5 : k < 264001
            · by_cases hc6 : k < 262001
              · by_cases hc7 : k < 261001
                · have := allOk_sound 260001 1000 shard140 (k - 260001) (by omega)
                  rwa [show 260001 + (k - 260001) = k by omega] at this
                · have := allOk_sound 261001 1000 shard141 (k - 261001) (by omega)
                  rwa [show 261001 + (k - 261001) = k by omega] at this
              · by_cases hc7 : k < 263001
                · have := allOk_sound 262001 1000 shard142 (k - 262001) (by omega)
                  rwa [show 262001 + (k - 262001) = k by omega] at this
                · have := allOk_sound 263001 1000 shard143 (k - 263001) (by omega)
                  rwa [show 263001 + (k - 263001) = k by omega] at this
            · by_cases hc6 : k < 266001
              · by_cases hc7 : k < 265001
                · have := allOk_sound 264001 1000 shard144 (k - 264001) (by omega)
                  rwa [show 264001 + (k - 264001) = k by omega] at this
                · have := allOk_sound 265001 1000 shard145 (k - 265001) (by omega)
                  rwa [show 265001 + (k - 265001) = k by omega] at this
              · by_cases hc7 : k < 267001
                · have := allOk_sound 266001 1000 shard146 (k - 266001) (by omega)
                  rwa [show 266001 + (k - 266001) = k by omega] at this
                · have := allOk_sound 267001 1000 shard147 (k - 267001) (by omega)
                  rwa [show 267001 + (k - 267001) = k by omega] at this
          · by_cases hc5 : k < 272001
            · by_cases hc6 : k < 270001
              · by_cases hc7 : k < 269001
                · have := allOk_sound 268001 1000 shard148 (k - 268001) (by omega)
                  rwa [show 268001 + (k - 268001) = k by omega] at this
                · have := allOk_sound 269001 1000 shard149 (k - 269001) (by omega)
                  rwa [show 269001 + (k - 269001) = k by omega] at this
              · by_cases hc7 : k < 271001
                · have := allOk_sound 270001 1000 shard150 (k - 270001) (by omega)
                  rwa [show 270001 + (k - 270001) = k by omega] at this
                · have := allOk_sound 271001 1000 shard151 (k - 271001) (by omega)
                  rwa [show 271001 + (k - 271001) = k by omega] at this
            · by_cases hc6 : k < 274001
              · by_cases hc7 : k < 273001
                · have := allOk_sound 272001 1000 shard152 (k - 272001) (by omega)
                  rwa [show 272001 + (k - 272001) = k by omega] at this
                · have := allOk_sound 273001 1000 shard153 (k - 273001) (by omega)
                  rwa [show 273001 + (k - 273001) = k by omega] at this
              · by_cases hc7 : k < 275001
                · have := allOk_sound 274001 1000 shard154 (k - 274001) (by omega)
                  rwa [show 274001 + (k - 274001) = k by omega] at this
                · by_cases hc8 : k < 276001
                  · have := allOk_sound 275001 1000 shard155 (k - 275001) (by omega)
                    rwa [show 275001 + (k - 275001) = k by omega] at this
                  · have := allOk_sound 276001 1000 shard156 (k - 276001) (by omega)
                    rwa [show 276001 + (k - 276001) = k by omega] at this
        · by_cases hc4 : k < 286001
          · by_cases hc5 : k < 281001
            · by_cases hc6 : k < 279001
              · by_cases hc7 : k < 278001
                · have := allOk_sound 277001 1000 shard157 (k - 277001) (by omega)
                  rwa [show 277001 + (k - 277001) = k by omega] at this
                · have := allOk_sound 278001 1000 shard158 (k - 278001) (by omega)
                  rwa [show 278001 + (k - 278001) = k by omega] at this
              · by_cases hc7 : k < 280001
                · have := allOk_sound 279001 1000 shard159 (k - 279001) (by omega)
                  rwa [show 279001 + (k - 279001) = k by omega] at this
                · have := allOk_sound 280001 1000 shard160 (k - 280001) (by omega)
                  rwa [show 280001 + (k - 280001) = k by omega] at this
            · by_cases hc6 : k < 283001
              · by_cases hc7 : k < 282001
                · have := allOk_sound 281001 1000 shard161 (k - 281001) (by omega)
                  rwa [show 281001 + (k - 281001) = k by omega] at this
                · have := allOk_sound 282001 1000 shard162 (k - 282001) (by omega)
                  rwa [show 282001 + (k - 282001) = k by omega] at this
              · by_cases hc7 : k < 284001
                · have := allOk_sound 283001 1000 shard163 (k - 283001) (by omega)
                  rwa [show 283001 + (k - 283001) = k by omega] at this
                · by_cases hc8 : k < 285001
                  · have := allOk_sound 284001 1000 shard164 (k - 284001) (by omega)
                    rwa [show 284001 + (k - 284001) = k by omega] at this
                  · have := allOk_sound 285001 1000 shard165 (k - 285001) (by omega)
                    rwa [show 285001 + (k - 285001) = k by omega] at this
          · by_cases hc5 : k < 290001
            · by_cases hc6 : k < 288001
              · by_cases hc7 : k < 287001
                · have := allOk_sound 286001 1000 shard166 (k - 286001) (by omega)
                  rwa [show 286001 + (k - 286001) = k by omega] at this
                · have := allOk_sound 287001 1000 shard167 (k - 287001) (by omega)
                  rwa [show 287001 + (k - 287001) = k by omega] at this
              · by_cases hc7 : k < 289001
                · have := allOk_sound 288001 1000 shard168 (k - 288001) (by omega)
                  rwa [show 288001 + (k - 288001) = k by omega] at this
                · have := allOk_sound 289001 1000 shard169 (k - 289001) (by omega)
                  rwa [show 289001 + (k - 289001) = k by omega] at this
            · by_cases hc6 : k < 292001
              · by_cases hc7 : k < 291001
                · have := allOk_sound 290001 1000 shard170 (k - 290001) (by omega)
                  rwa [show 290001 + (k - 290001) = k by omega] at this
                · have := allOk_sound 291001 1000 shard171 (k - 291001) (by omega)
                  rwa [show 291001 + (k - 291001) = k by omega] at this
              · by_cases hc7 : k < 293001
                · have := allOk_sound 292001 1000 shard172 (k - 292001) (by omega)
                  rwa [show 292001 + (k - 292001) = k by omega] at this
                · by_cases hc8 : k < 294001
                  · have := allOk_sound 293001 1000 shard173 (k - 293001) (by omega)
                    rwa [show 293001 + (k - 293001) = k by omega] at this
                  · have := allOk_sound 294001 1000 shard174 (k - 294001) (by omega)
                    rwa [show 294001 + (k - 294001) = k by omega] at this
      · by_cases hc3 : k < 312001
        · by_cases hc4 : k < 303001
          · by_cases hc5 : k < 299001
            · by_cases hc6 : k < 297001
              · by_cases hc7 : k < 296001
                · have := allOk_sound 295001 1000 shard175 (k - 295001) (by omega)
                  rwa [show 295001 + (k - 295001) = k by omega] at this
                · have := allOk_sound 296001 1000 shard176 (k - 296001) (by omega)
                  rwa [show 296001 + (k - 296001) = k by omega] at this
              · by_cases hc7 : k < 298001
                · have := allOk_sound 297001 1000 shard177 (k - 297001) (by omega)
                  rwa [show 297001 + (k - 297001) = k by omega] at this
                · have := allOk_sound 298001 1000 shard178 (k - 298001) (by omega)
                  rwa [show 298001 + (k - 298001) = k by omega] at this
            · by_cases hc6 : k < 301001
              · by_cases hc7 : k < 300001
                · have := allOk_sound 299001 1000 shard179 (k - 299001) (by omega)
                  rwa [show 299001 + (k - 299001) = k by omega] at this
                · have := allOk_sound 300001 1000 shard180 (k - 300001) (by omega)
                  rwa [show 300001 + (k - 300001) = k by omega] at this
              · by_cases hc7 : k < 302001
                · have := allOk_sound 301001 1000 shard181 (k - 301001) (by omega)
                  rwa [show 301001 + (k - 301001) = k by omega] at this
                · have := allOk_sound 302001 1000 shard182 (k - 302001) (by omega)
                  rwa [show 302001 + (k - 302001) = k by omega] at this
          · by_cases hc5 : k < 307001
            · by_cases hc6 : k < 305001
              · by_cases hc7 : k < 304001
                · have := allOk_sound 303001 1000 shard183 (k - 303001) (by omega)
                  rwa [show 303001 + (k - 303001) = k by omega] at this
                · have := allOk_sound 304001 1000 shard184 (k - 304001) (by omega)
                  rwa [show 304001 + (k - 304001) = k by omega] at this
              · by_cases hc7 : k < 306001
                · have := allOk_sound 305001 1000 shard185 (k - 305001) (by omega)
                  rwa [show 305001 + (k - 305001) = k by omega] at this
                · have := allOk_sound 306001 1000 shard186 (k - 306001) (by omega)
                  rwa [show 306001 + (k - 306001) = k by omega] at this
            · by_cases hc6 : k < 309001
              · by_cases hc7 : k < 308001
                · have := allOk_sound 307001 1000 shard187 (k - 307001) (by omega)
                  rwa [show 307001 + (k - 307001) = k by omega] at this
                · have := allOk_sound 308001 1000 shard188 (k - 308001) (by omega)
                  rwa [show 308001 + (k - 308001) = k by omega] at this
              · by_cases hc7 : k < 310001
                · have := allOk_sound 309001 1000 shard189 (k - 309001) (by omega)
                  rwa [show 309001 + (k - 309001) = k by omega] at this
                · by_cases hc8 : k < 311001
                  · have := allOk_sound 310001 1000 shard190 (k - 310001) (by omega)
                    rwa [show 310001 + (k - 310001) = k by omega] at this
                  · have := allOk_sound 311001 1000 shard191 (k - 311001) (by omega)
                    rwa [show 311001 + (k - 311001) = k by omega] at this
        · by_cases hc4 : k < 321001
          · by_cases hc5 : k < 316001
            · by_cases hc6 : k < 314001
              · by_cases hc7 : k < 313001
                · have := allOk_sound 312001 1000 shard192 (k - 312001) (by omega)
                  rwa [show 312001 + (k - 312001) = k by omega] at this
                · have := allOk_sound 313001 1000 shard193 (k - 313001) (by omega)
                  rwa [show 313001 + (k - 313001) = k by omega] at this
              · by_cases hc7 : k < 315001
                · have := allOk_sound 314001 1000 shard194 (k - 314001) (by omega)
                  rwa [show 314001 + (k - 314001) = k by omega] at this
                · have := allOk_sound 315001 1000 shard195 (k - 315001) (by omega)
                  rwa [show 315001 + (k - 315001) = k by omega] at this
            · by_cases hc6 : k < 318001
              · by_cases hc7 : k < 317001
                · have := allOk_sound 316001 1000 shard196 (k - 316001) (by omega)
                  rwa [show 316001 + (k - 316001) = k by omega] at this
                · have := allOk_sound 317001 1000 shard197 (k - 317001) (by omega)
                  rwa [show 317001 + (k - 317001) = k by omega] at this
              · by_cases hc7 : k < 319001
                · have := allOk_sound 318001 1000 shard198 (k - 318001) (by omega)
                  rwa [show 318001 + (k - 318001) = k by omega] at this
                · by_cases hc8 : k < 320001
                  · have := allOk_sound 319001 1000 shard199 (k - 319001) (by omega)
                    rwa [show 319001 + (k - 319001) = k by omega] at this
                  · have := allOk_sound 320001 1000 shard200 (k - 320001) (by omega)
                    rwa [show 320001 + (k - 320001) = k by omega] at this
          · by_cases hc5 : k < 325001
            · by_cases hc6 : k < 323001
              · by_cases hc7 : k < 322001
                · have := allOk_sound 321001 1000 shard201 (k - 321001) (by omega)
                  rwa [show 321001 + (k - 321001) = k by omega] at this
                · have := allOk_sound 322001 1000 shard202 (k - 322001) (by omega)
                  rwa [show 322001 + (k - 322001) = k by omega] at this
              · by_cases hc7 : k < 324001
                · have := allOk_sound 323001 1000 shard203 (k - 323001) (by omega)
                  rwa [show 323001 + (k - 323001) = k by omega] at this
                · have := allOk_sound 324001 1000 shard204 (k - 324001) (by omega)
                  rwa [show 324001 + (k - 324001) = k by omega] at this
            · by_cases hc6 : k < 327001
              · by_cases hc7 : k < 326001
                · have := allOk_sound 325001 1000 shard205 (k - 325001) (by omega)
                  rwa [show 325001 + (k - 325001) = k by omega] at this
                · have := allOk_sound 326001 1000 shard206 (k - 326001) (by omega)
                  rwa [show 326001 + (k - 326001) = k by omega] at this
              · by_cases hc7 : k < 328001
                · have := allOk_sound 327001 1000 shard207 (k - 327001) (by omega)
                  rwa [show 327001 + (k - 327001) = k by omega] at this
                · by_cases hc8 : k < 329001
                  · have := allOk_sound 328001 1000 shard208 (k - 328001) (by omega)
                    rwa [show 328001 + (k - 328001) = k by omega] at this
                  · have := allOk_sound 329001 1000 shard209 (k - 329001) (by omega)
                    rwa [show 329001 + (k - 329001) = k by omega] at this
    · by_cases hc2 : k < 365001
      · by_cases hc3 : k < 347001
        · by_cases hc4 : k < 338001
          · by_cases hc5 : k < 334001
            · by_cases hc6 : k < 332001
              · by_cases hc7 : k < 331001
                · have := allOk_sound 330001 1000 shard210 (k - 330001) (by omega)
                  rwa [show 330001 + (k - 330001) = k by omega] at this
                · have := allOk_sound 331001 1000 shard211 (k - 331001) (by omega)
                  rwa [show 331001 + (k - 331001) = k by omega] at this
              · by_cases hc7 : k < 333001
                · have := allOk_sound 332001 1000 shard212 (k - 332001) (by omega)
                  rwa [show 332001 + (k - 332001) = k by omega] at this
                · have := allOk_sound 333001 1000 shard213 (k - 333001) (by omega)
                  rwa [show 333001 + (k - 333001) = k by omega] at this
            · by_cases hc6 : k < 336001
              · by_cases hc7 : k < 335001
                · have := allOk_sound 334001 1000 shard214 (k - 334001) (by omega)
                  rwa [show 334001 + (k - 334001) = k by omega] at this
                · have := allOk_sound 335001 1000 shard215 (k - 335001) (by omega)
                  rwa [show 335001 + (k - 335001) = k by omega] at this
              · by_cases hc7 : k < 337001
                · have := allOk_sound 336001 1000 shard216 (k - 336001) (by omega)
                  rwa [show 336001 + (k - 336001) = k by omega] at this
                · have := allOk_sound 337001 1000 shard217 (k - 337001) (by omega)
                  rwa [show 337001 + (k - 337001) = k by omega] at this
          · by_cases hc5 : k < 342001
            · by_cases hc6 : k < 340001
              · by_cases hc7 : k < 339001
                · have := allOk_sound 338001 1000 shard218 (k - 338001) (by omega)
                  rwa [show 338001 + (k - 338001) = k by omega] at this
                · have := allOk_sound 339001 1000 shard219 (k - 339001) (by omega)
                  rwa [show 339001 + (k - 339001) = k by omega] at this
              · by_cases hc7 : k < 341001
                · have := allOk_sound 340001 1000 shard220 (k - 340001) (by omega)
                  rwa [show 340001 + (k - 340001) = k by omega] at this
                · have := allOk_sound 341001 1000 shard221 (k - 341001) (by omega)
                  rwa [show 341001 + (k - 341001) = k by omega] at this
            · by_cases hc6 : k < 344001
              · by_cases hc7 : k < 343001
                · have := allOk_sound 342001 1000 shard222 (k - 342001) (by omega)
                  rwa [show 342001 + (k - 342001) = k by omega] at this
                · have := allOk_sound 343001 1000 shard223 (k - 343001) (by omega)
                  rwa [show 343001 + (k - 343001) = k by omega] at this
              · by_cases hc7 : k < 345001
                · have := allOk_sound 344001 1000 shard224 (k - 344001) (by omega)
                  rwa [show 344001 + (k - 344001) = k by omega] at this
                · by_cases hc8 : k < 346001
                  · have := allOk_sound 345001 1000 shard225 (k - 345001) (by omega)
                    rwa [show 345001 + (k - 345001) = k by omega] at this
                  · have := allOk_sound 346001 1000 shard226 (k - 346001) (by omega)
                    rwa [show 346001 + (k - 346001) = k by omega] at this
        · by_cases hc4 : k < 356001
          · by_cases hc5 : k < 351001
            · by_cases hc6 : k < 349001
              · by_cases hc7 : k < 348001
                · have := allOk_sound 347001 1000 shard227 (k - 347001) (by omega)
                  rwa [show 347001 + (k - 347001) = k by omega] at this
                · have := allOk_sound 348001 1000 shard228 (k - 348001) (by omega)
                  rwa [show 348001 + (k - 348001) = k by omega] at this
              · by_cases hc7 : k < 350001
                · have := allOk_sound 349001 1000 shard229 (k - 349001) (by omega)
                  rwa [show 349001 + (k - 349001) = k by omega] at this
                · have := allOk_sound 350001 1000 shard230 (k - 350001) (by omega)
                  rwa [show 350001 + (k - 350001) = k by omega] at this
            · by_cases hc6 : k < 353001
              · by_cases hc7 : k < 352001
                · have := allOk_sound 351001 1000 shard231 (k - 351001) (by omega)
                  rwa [show 351001 + (k - 351001) = k by omega] at this
                · have := allOk_sound 352001 1000 shard232 (k - 352001) (by omega)
                  rwa [show 352001 + (k - 352001) = k by omega] at this
              · by_cases hc7 : k < 354001
                · have := allOk_sound 353001 1000 shard233 (k - 353001) (by omega)
                  rwa [show 353001 + (k - 353001) = k by omega] at this
                · by_cases hc8 : k < 355001
                  · have := allOk_sound 354001 1000 shard234 (k - 354001) (by omega)
                    rwa [show 354001 + (k - 354001) = k by omega] at this
                  · have := allOk_sound 355001 1000 shard235 (k - 355001) (by omega)
                    rwa [show 355001 + (k - 355001) = k by omega] at this
          · by_cases hc5 : k < 360001
            · by_cases hc6 : k < 358001
              · by_cases hc7 : k < 357001
                · have := allOk_sound 356001 1000 shard236 (k - 356001) (by omega)
                  rwa [show 356001 + (k - 356001) = k by omega] at this
                · have := allOk_sound 357001 1000 shard237 (k - 357001) (by omega)
                  rwa [show 357001 + (k - 357001) = k by omega] at this
              · by_cases hc7 : k < 359001
                · have := allOk_sound 358001 1000 shard238 (k - 358001) (by omega)
                  rwa [show 358001 + (k - 358001) = k by omega] at this
                · have := allOk_sound 359001 1000 shard239 (k - 359001) (by omega)
                  rwa [show 359001 + (k - 359001) = k by omega] at this
            · by_cases hc6 : k < 362001
              · by_cases hc7 : k < 361001
                · have := allOk_sound 360001 1000 shard240 (k - 360001) (by omega)
                  rwa [show 360001 + (k - 360001) = k by omega] at this
                · have := allOk_sound 361001 1000 shard241 (k - 361001) (by omega)
                  rwa [show 361001 + (k - 361001) = k by omega] at this
              · by_cases hc7 : k < 363001
                · have := allOk_sound 362001 1000 shard242 (k - 362001) (by omega)
                  rwa [show 362001 + (k - 362001) = k by omega] at this
                · by_cases hc8 : k < 364001
                  · have := allOk_sound 363001 1000 shard243 (k - 363001) (by omega)
                    rwa [show 363001 + (k - 363001) = k by omega] at this
                  · have := allOk_sound 364001 1000 shard244 (k - 364001) (by omega)
                    rwa [show 364001 + (k - 364001) = k by omega] at this
      · by_cases hc3 : k < 382001
        · by_cases hc4 : k < 373001
          · by_cases hc5 : k < 369001
            · by_cases hc6 : k < 367001
              · by_cases hc7 : k < 366001
                · have := allOk_sound 365001 1000 shard245 (k - 365001) (by omega)
                  rwa [show 365001 + (k - 365001) = k by omega] at this
                · have := allOk_sound 366001 1000 shard246 (k - 366001) (by omega)
                  rwa [show 366001 + (k - 366001) = k by omega] at this
              · by_cases hc7 : k < 368001
                · have := allOk_sound 367001 1000 shard247 (k - 367001) (by omega)
                  rwa [show 367001 + (k - 367001) = k by omega] at this
                · have := allOk_sound 368001 1000 shard248 (k - 368001) (by omega)
                  rwa [show 368001 + (k - 368001) = k by omega] at this
            · by_cases hc6 : k < 371001
              · by_cases hc7 : k < 370001
                · have := allOk_sound 369001 1000 shard249 (k - 369001) (by omega)
                  rwa [show 369001 + (k - 369001) = k by omega] at this
                · have := allOk_sound 370001 1000 shard250 (k - 370001) (by omega)
                  rwa [show 370001 + (k - 370001) = k by omega] at this
              · by_cases hc7 : k < 372001
                · have := allOk_sound 371001 1000 shard251 (k - 371001) (by omega)
                  rwa [show 371001 + (k - 371001) = k by omega] at this
                · have := allOk_sound 372001 1000 shard252 (k - 372001) (by omega)
                  rwa [show 372001 + (k - 372001) = k by omega] at this
          · by_cases hc5 : k < 377001
            · by_cases hc6 : k < 375001
              · by_cases hc7 : k < 374001
                · have := allOk_sound 373001 1000 shard253 (k - 373001) (by omega)
                  rwa [show 373001 + (k - 373001) = k by omega] at this
                · have := allOk_sound 374001 1000 shard254 (k - 374001) (by omega)
                  rwa [show 374001 + (k - 374001) = k by omega] at this
              · by_cases hc7 : k < 376001
                · have := allOk_sound 375001 1000 shard255 (k - 375001) (by omega)
                  rwa [show 375001 + (k - 375001) = k by omega] at this
                · have := allOk_sound 376001 1000 shard256 (k - 376001) (by omega)
                  rwa [show 376001 + (k - 376001) = k by omega] at this
            · by_cases hc6 : k < 379001
              · by_cases hc7 : k < 378001
                · have := allOk_sound 377001 1000 shard257 (k - 377001) (by omega)
                  rwa [show 377001 + (k - 377001) = k by omega] at this
                · have := allOk_sound 378001 1000 shard258 (k - 378001) (by omega)
                  rwa [show 378001 + (k - 378001) = k by omega] at this
              · by_cases hc7 : k < 380001
                · have := allOk_sound 379001 1000 shard259 (k - 379001) (by omega)
                  rwa [show 379001 + (k - 379001) = k by omega] at this
                · by_cases hc8 : k < 381001
                  · have := allOk_sound 380001 1000 shard260 (k - 380001) (by omega)
                    rwa [show 380001 + (k - 380001) = k by omega] at this
                  · have := allOk_sound 381001 1000 shard261 (k - 381001) (by omega)
                    rwa [show 381001 + (k - 381001) = k by omega] at this
        · by_cases hc4 : k < 391001
          · by_cases hc5 : k < 386001
            · by_cases hc6 : k < 384001
              · by_cases hc7 : k < 383001
                · have := allOk_sound 382001 1000 shard262 (k - 382001) (by omega)
                  rwa [show 382001 + (k - 382001) = k by omega] at this
                · have := allOk_sound 383001 1000 shard263 (k - 383001) (by omega)
                  rwa [show 383001 + (k - 383001) = k by omega] at this
              · by_cases hc7 : k < 385001
                · have := allOk_sound 384001 1000 shard264 (k - 384001) (by omega)
                  rwa [show 384001 + (k - 384001) = k by omega] at this
                · have := allOk_sound 385001 1000 shard265 (k - 385001) (by omega)
                  rwa [show 385001 + (k - 385001) = k by omega] at this
            · by_cases hc6 : k < 388001
              · by_cases hc7 : k < 387001
                · have := allOk_sound 386001 1000 shard266 (k - 386001) (by omega)
                  rwa [show 386001 + (k - 386001) = k by omega] at this
                · have := allOk_sound 387001 1000 shard267 (k - 387001) (by omega)
                  rwa [show 387001 + (k - 387001) = k by omega] at this
              · by_cases hc7 : k < 389001
                · have := allOk_sound 388001 1000 shard268 (k - 388001) (by omega)
                  rwa [show 388001 + (k - 388001) = k by omega] at this
                · by_cases hc8 : k < 390001
                  · have := allOk_sound 389001 1000 shard269 (k - 389001) (by omega)
                    rwa [show 389001 + (k - 389001) = k by omega] at this
                  · have := allOk_sound 390001 1000 shard270 (k - 390001) (by omega)
                    rwa [show 390001 + (k - 390001) = k by omega] at this
          · by_cases hc5 : k < 395001
            · by_cases hc6 : k < 393001
              · by_cases hc7 : k < 392001
                · have := allOk_sound 391001 1000 shard271 (k - 391001) (by omega)
                  rwa [show 391001 + (k - 391001) = k by omega] at this
                · have := allOk_sound 392001 1000 shard272 (k - 392001) (by omega)
                  rwa [show 392001 + (k - 392001) = k by omega] at this
              · by_cases hc7 : k < 394001
                · have := allOk_sound 393001 1000 shard273 (k - 393001) (by omega)
                  rwa [show 393001 + (k - 393001) = k by omega] at this
                · have := allOk_sound 394001 1000 shard274 (k - 394001) (by omega)
                  rwa [show 394001 + (k - 394001) = k by omega] at this
            · by_cases hc6 : k < 397001
              · by_cases hc7 : k < 396001
                · have := allOk_sound 395001 1000 shard275 (k - 395001) (by omega)
                  rwa [show 395001 + (k - 395001) = k by omega] at this
                · have := allOk_sound 396001 1000 shard276 (k - 396001) (by omega)
                  rwa [show 396001 + (k - 396001) = k by omega] at this
              · by_cases hc7 : k < 398001
                · have := allOk_sound 397001 1000 shard277 (k - 397001) (by omega)
                  rwa [show 397001 + (k - 397001) = k by omega] at this
                · by_cases hc8 : k < 399001
                  · have := allOk_sound 398001 1000 shard278 (k - 398001) (by omega)
                    rwa [show 398001 + (k - 398001) = k by omega] at this
                  · have := allOk_sound 399001 1000 shard279 (k - 399001) (by omega)
                    rwa [show 399001 + (k - 399001) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.okK_sound k
    (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.range_ok k (by omega) hk2)
