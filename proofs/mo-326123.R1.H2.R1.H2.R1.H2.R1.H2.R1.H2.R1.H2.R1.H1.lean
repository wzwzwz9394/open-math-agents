import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [1600000, 2600000) with p % 8 = 3 satisfies p ^ 6 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Fast base-2 modular exponentiation with base case `e < 60`. -/
private def pow2Mod : ℕ → ℕ → ℕ → ℕ
  | 0, e, m => (2 ^ e) % m
  | fuel + 1, e, m =>
    if e < 60 then (2 ^ e) % m
    else
      let h := pow2Mod fuel (e / 2) m
      let sq := h * h % m
      if e % 2 == 1 then
        let d := sq + sq
        if d < m then d else d - m
      else sq

private theorem pow2Mod_eq :
    ∀ fuel e m : ℕ, 1 < m → pow2Mod fuel e m = (2 ^ e) % m
  | 0, _, _, _ => rfl
  | fuel + 1, e, m, hm => by
    unfold pow2Mod
    by_cases hlt : e < 60
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      have ih := pow2Mod_eq fuel (e / 2) m hm
      have hsq : (pow2Mod fuel (e / 2) m * pow2Mod fuel (e / 2) m) % m = (2 ^ (2 * (e / 2))) % m := by
        rw [ih, ← Nat.mul_mod, ← sq, ← pow_mul, mul_comm (e / 2) 2]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_iff_eq, ↓reduceIte]
        set s := (pow2Mod fuel (e / 2) m * pow2Mod fuel (e / 2) m) % m
        have hs_lt : s < m := Nat.mod_lt _ (by omega)
        have he : 2 * (e / 2) + 1 = e := by omega
        have h2e : (2 ^ e) % m = (s + s) % m := by
          rw [← he, pow_succ, mul_two, Nat.add_mod, ← hsq]
        rw [h2e]
        by_cases hd : s + s < m
        · simp only [hd, ↓reduceIte, Nat.mod_eq_of_lt hd]
        · simp only [hd, ↓reduceIte]
          have h1 : s + s = m * 1 + (s + s - m) := by omega
          conv_rhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · simp only [hodd, beq_iff_eq, ↓reduceIte]
        have he : 2 * (e / 2) = e := by omega
        rw [hsq, he]

/-- Check that `p = 8 * k + 3` is either divisible by an odd prime `≤ 199`, or fails
`2 ^ (4 * k + 1) ≡ -1 (mod p)`, or fails `2 ^ (4 * k + 1) ≡ -1 (mod p ^ 2)`. -/
private def checkOne (k : ℕ) : Bool :=
  let p := 8 * k + 3
  p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0 ||
    p % 17 == 0 || p % 19 == 0 || p % 23 == 0 || p % 29 == 0 || p % 31 == 0 ||
    p % 37 == 0 || p % 41 == 0 || p % 43 == 0 || p % 47 == 0 || p % 53 == 0 ||
    p % 59 == 0 || p % 61 == 0 || p % 67 == 0 || p % 71 == 0 || p % 73 == 0 ||
    p % 79 == 0 || p % 83 == 0 || p % 89 == 0 || p % 97 == 0 ||
    p % 101 == 0 || p % 103 == 0 || p % 107 == 0 || p % 109 == 0 || p % 113 == 0 ||
    p % 127 == 0 || p % 131 == 0 || p % 137 == 0 || p % 139 == 0 || p % 149 == 0 ||
    p % 151 == 0 || p % 157 == 0 || p % 163 == 0 || p % 167 == 0 || p % 173 == 0 ||
    p % 179 == 0 || p % 181 == 0 || p % 191 == 0 || p % 193 == 0 || p % 197 == 0 ||
    p % 199 == 0 ||
    pow2Mod 15 (4 * k + 1) p != p - 1 ||
    pow2Mod 15 (4 * k + 1) (p * p) != p * p - 1

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne (lo + len) && checkRange lo len

private theorem checkRange_sound (lo : ℕ) :
    ∀ len, checkRange lo len = true → ∀ k, lo ≤ k → k < lo + len → checkOne k = true
  | 0, _, _, h1, h2 => by omega
  | len + 1, h, k, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk : k = lo + len
    · exact hk ▸ h.1
    · exact checkRange_sound lo len h.2 k h1 (by omega)

private theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hp200 : 200 ≤ p)
    (hq2 : 2 ≤ q) (hq199 : q ≤ 199) : p % q ≠ 0 := by
  intro h0
  have hd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd q hd with rfl | rfl <;> omega

private theorem checkOne_sound {k p : ℕ} (hcheck : checkOne k = true) (hp : p.Prime)
    (hp200 : 200 ≤ p) (hpeq : p = 8 * k + 3) :
    pow2Mod 15 (4 * k + 1) p ≠ p - 1 ∨
      pow2Mod 15 (4 * k + 1) (p * p) ≠ p * p - 1 := by
  have hmod : ∀ q : ℕ, 2 ≤ q → q ≤ 199 → ((8 * k + 3) % q == 0) = false := by
    intro q hq2 hq199
    rw [← hpeq, beq_eq_false_iff_ne]
    exact not_mod_zero_of_prime hp hp200 hq2 hq199
  simp only [checkOne,
    hmod 3 (by norm_num) (by norm_num), hmod 5 (by norm_num) (by norm_num),
    hmod 7 (by norm_num) (by norm_num), hmod 11 (by norm_num) (by norm_num),
    hmod 13 (by norm_num) (by norm_num), hmod 17 (by norm_num) (by norm_num),
    hmod 19 (by norm_num) (by norm_num), hmod 23 (by norm_num) (by norm_num),
    hmod 29 (by norm_num) (by norm_num), hmod 31 (by norm_num) (by norm_num),
    hmod 37 (by norm_num) (by norm_num), hmod 41 (by norm_num) (by norm_num),
    hmod 43 (by norm_num) (by norm_num), hmod 47 (by norm_num) (by norm_num),
    hmod 53 (by norm_num) (by norm_num), hmod 59 (by norm_num) (by norm_num),
    hmod 61 (by norm_num) (by norm_num), hmod 67 (by norm_num) (by norm_num),
    hmod 71 (by norm_num) (by norm_num), hmod 73 (by norm_num) (by norm_num),
    hmod 79 (by norm_num) (by norm_num), hmod 83 (by norm_num) (by norm_num),
    hmod 89 (by norm_num) (by norm_num), hmod 97 (by norm_num) (by norm_num),
    hmod 101 (by norm_num) (by norm_num), hmod 103 (by norm_num) (by norm_num),
    hmod 107 (by norm_num) (by norm_num), hmod 109 (by norm_num) (by norm_num),
    hmod 113 (by norm_num) (by norm_num), hmod 127 (by norm_num) (by norm_num),
    hmod 131 (by norm_num) (by norm_num), hmod 137 (by norm_num) (by norm_num),
    hmod 139 (by norm_num) (by norm_num), hmod 149 (by norm_num) (by norm_num),
    hmod 151 (by norm_num) (by norm_num), hmod 157 (by norm_num) (by norm_num),
    hmod 163 (by norm_num) (by norm_num), hmod 167 (by norm_num) (by norm_num),
    hmod 173 (by norm_num) (by norm_num), hmod 179 (by norm_num) (by norm_num),
    hmod 181 (by norm_num) (by norm_num), hmod 191 (by norm_num) (by norm_num),
    hmod 193 (by norm_num) (by norm_num), hmod 197 (by norm_num) (by norm_num),
    hmod 199 (by norm_num) (by norm_num),
    Bool.false_or, Bool.or_eq_true, bne_iff_ne] at hcheck
  simpa [hpeq] using hcheck

private theorem chunk_000 : checkRange 200000 500 = true := by decide +kernel
private theorem chunk_001 : checkRange 200500 500 = true := by decide +kernel
private theorem chunk_002 : checkRange 201000 500 = true := by decide +kernel
private theorem chunk_003 : checkRange 201500 500 = true := by decide +kernel
private theorem chunk_004 : checkRange 202000 500 = true := by decide +kernel
private theorem chunk_005 : checkRange 202500 500 = true := by decide +kernel
private theorem chunk_006 : checkRange 203000 500 = true := by decide +kernel
private theorem chunk_007 : checkRange 203500 500 = true := by decide +kernel
private theorem chunk_008 : checkRange 204000 500 = true := by decide +kernel
private theorem chunk_009 : checkRange 204500 500 = true := by decide +kernel
private theorem chunk_010 : checkRange 205000 500 = true := by decide +kernel
private theorem chunk_011 : checkRange 205500 500 = true := by decide +kernel
private theorem chunk_012 : checkRange 206000 500 = true := by decide +kernel
private theorem chunk_013 : checkRange 206500 500 = true := by decide +kernel
private theorem chunk_014 : checkRange 207000 500 = true := by decide +kernel
private theorem chunk_015 : checkRange 207500 500 = true := by decide +kernel
private theorem chunk_016 : checkRange 208000 500 = true := by decide +kernel
private theorem chunk_017 : checkRange 208500 500 = true := by decide +kernel
private theorem chunk_018 : checkRange 209000 500 = true := by decide +kernel
private theorem chunk_019 : checkRange 209500 500 = true := by decide +kernel
private theorem chunk_020 : checkRange 210000 500 = true := by decide +kernel
private theorem chunk_021 : checkRange 210500 500 = true := by decide +kernel
private theorem chunk_022 : checkRange 211000 500 = true := by decide +kernel
private theorem chunk_023 : checkRange 211500 500 = true := by decide +kernel
private theorem chunk_024 : checkRange 212000 500 = true := by decide +kernel
private theorem chunk_025 : checkRange 212500 500 = true := by decide +kernel
private theorem chunk_026 : checkRange 213000 500 = true := by decide +kernel
private theorem chunk_027 : checkRange 213500 500 = true := by decide +kernel
private theorem chunk_028 : checkRange 214000 500 = true := by decide +kernel
private theorem chunk_029 : checkRange 214500 500 = true := by decide +kernel
private theorem chunk_030 : checkRange 215000 500 = true := by decide +kernel
private theorem chunk_031 : checkRange 215500 500 = true := by decide +kernel
private theorem chunk_032 : checkRange 216000 500 = true := by decide +kernel
private theorem chunk_033 : checkRange 216500 500 = true := by decide +kernel
private theorem chunk_034 : checkRange 217000 500 = true := by decide +kernel
private theorem chunk_035 : checkRange 217500 500 = true := by decide +kernel
private theorem chunk_036 : checkRange 218000 500 = true := by decide +kernel
private theorem chunk_037 : checkRange 218500 500 = true := by decide +kernel
private theorem chunk_038 : checkRange 219000 500 = true := by decide +kernel
private theorem chunk_039 : checkRange 219500 500 = true := by decide +kernel
private theorem chunk_040 : checkRange 220000 500 = true := by decide +kernel
private theorem chunk_041 : checkRange 220500 500 = true := by decide +kernel
private theorem chunk_042 : checkRange 221000 500 = true := by decide +kernel
private theorem chunk_043 : checkRange 221500 500 = true := by decide +kernel
private theorem chunk_044 : checkRange 222000 500 = true := by decide +kernel
private theorem chunk_045 : checkRange 222500 500 = true := by decide +kernel
private theorem chunk_046 : checkRange 223000 500 = true := by decide +kernel
private theorem chunk_047 : checkRange 223500 500 = true := by decide +kernel
private theorem chunk_048 : checkRange 224000 500 = true := by decide +kernel
private theorem chunk_049 : checkRange 224500 500 = true := by decide +kernel
private theorem chunk_050 : checkRange 225000 500 = true := by decide +kernel
private theorem chunk_051 : checkRange 225500 500 = true := by decide +kernel
private theorem chunk_052 : checkRange 226000 500 = true := by decide +kernel
private theorem chunk_053 : checkRange 226500 500 = true := by decide +kernel
private theorem chunk_054 : checkRange 227000 500 = true := by decide +kernel
private theorem chunk_055 : checkRange 227500 500 = true := by decide +kernel
private theorem chunk_056 : checkRange 228000 500 = true := by decide +kernel
private theorem chunk_057 : checkRange 228500 500 = true := by decide +kernel
private theorem chunk_058 : checkRange 229000 500 = true := by decide +kernel
private theorem chunk_059 : checkRange 229500 500 = true := by decide +kernel
private theorem chunk_060 : checkRange 230000 500 = true := by decide +kernel
private theorem chunk_061 : checkRange 230500 500 = true := by decide +kernel
private theorem chunk_062 : checkRange 231000 500 = true := by decide +kernel
private theorem chunk_063 : checkRange 231500 500 = true := by decide +kernel
private theorem chunk_064 : checkRange 232000 500 = true := by decide +kernel
private theorem chunk_065 : checkRange 232500 500 = true := by decide +kernel
private theorem chunk_066 : checkRange 233000 500 = true := by decide +kernel
private theorem chunk_067 : checkRange 233500 500 = true := by decide +kernel
private theorem chunk_068 : checkRange 234000 500 = true := by decide +kernel
private theorem chunk_069 : checkRange 234500 500 = true := by decide +kernel
private theorem chunk_070 : checkRange 235000 500 = true := by decide +kernel
private theorem chunk_071 : checkRange 235500 500 = true := by decide +kernel
private theorem chunk_072 : checkRange 236000 500 = true := by decide +kernel
private theorem chunk_073 : checkRange 236500 500 = true := by decide +kernel
private theorem chunk_074 : checkRange 237000 500 = true := by decide +kernel
private theorem chunk_075 : checkRange 237500 500 = true := by decide +kernel
private theorem chunk_076 : checkRange 238000 500 = true := by decide +kernel
private theorem chunk_077 : checkRange 238500 500 = true := by decide +kernel
private theorem chunk_078 : checkRange 239000 500 = true := by decide +kernel
private theorem chunk_079 : checkRange 239500 500 = true := by decide +kernel
private theorem chunk_080 : checkRange 240000 500 = true := by decide +kernel
private theorem chunk_081 : checkRange 240500 500 = true := by decide +kernel
private theorem chunk_082 : checkRange 241000 500 = true := by decide +kernel
private theorem chunk_083 : checkRange 241500 500 = true := by decide +kernel
private theorem chunk_084 : checkRange 242000 500 = true := by decide +kernel
private theorem chunk_085 : checkRange 242500 500 = true := by decide +kernel
private theorem chunk_086 : checkRange 243000 500 = true := by decide +kernel
private theorem chunk_087 : checkRange 243500 500 = true := by decide +kernel
private theorem chunk_088 : checkRange 244000 500 = true := by decide +kernel
private theorem chunk_089 : checkRange 244500 500 = true := by decide +kernel
private theorem chunk_090 : checkRange 245000 500 = true := by decide +kernel
private theorem chunk_091 : checkRange 245500 500 = true := by decide +kernel
private theorem chunk_092 : checkRange 246000 500 = true := by decide +kernel
private theorem chunk_093 : checkRange 246500 500 = true := by decide +kernel
private theorem chunk_094 : checkRange 247000 500 = true := by decide +kernel
private theorem chunk_095 : checkRange 247500 500 = true := by decide +kernel
private theorem chunk_096 : checkRange 248000 500 = true := by decide +kernel
private theorem chunk_097 : checkRange 248500 500 = true := by decide +kernel
private theorem chunk_098 : checkRange 249000 500 = true := by decide +kernel
private theorem chunk_099 : checkRange 249500 500 = true := by decide +kernel
private theorem chunk_100 : checkRange 250000 500 = true := by decide +kernel
private theorem chunk_101 : checkRange 250500 500 = true := by decide +kernel
private theorem chunk_102 : checkRange 251000 500 = true := by decide +kernel
private theorem chunk_103 : checkRange 251500 500 = true := by decide +kernel
private theorem chunk_104 : checkRange 252000 500 = true := by decide +kernel
private theorem chunk_105 : checkRange 252500 500 = true := by decide +kernel
private theorem chunk_106 : checkRange 253000 500 = true := by decide +kernel
private theorem chunk_107 : checkRange 253500 500 = true := by decide +kernel
private theorem chunk_108 : checkRange 254000 500 = true := by decide +kernel
private theorem chunk_109 : checkRange 254500 500 = true := by decide +kernel
private theorem chunk_110 : checkRange 255000 500 = true := by decide +kernel
private theorem chunk_111 : checkRange 255500 500 = true := by decide +kernel
private theorem chunk_112 : checkRange 256000 500 = true := by decide +kernel
private theorem chunk_113 : checkRange 256500 500 = true := by decide +kernel
private theorem chunk_114 : checkRange 257000 500 = true := by decide +kernel
private theorem chunk_115 : checkRange 257500 500 = true := by decide +kernel
private theorem chunk_116 : checkRange 258000 500 = true := by decide +kernel
private theorem chunk_117 : checkRange 258500 500 = true := by decide +kernel
private theorem chunk_118 : checkRange 259000 500 = true := by decide +kernel
private theorem chunk_119 : checkRange 259500 500 = true := by decide +kernel
private theorem chunk_120 : checkRange 260000 500 = true := by decide +kernel
private theorem chunk_121 : checkRange 260500 500 = true := by decide +kernel
private theorem chunk_122 : checkRange 261000 500 = true := by decide +kernel
private theorem chunk_123 : checkRange 261500 500 = true := by decide +kernel
private theorem chunk_124 : checkRange 262000 500 = true := by decide +kernel
private theorem chunk_125 : checkRange 262500 500 = true := by decide +kernel
private theorem chunk_126 : checkRange 263000 500 = true := by decide +kernel
private theorem chunk_127 : checkRange 263500 500 = true := by decide +kernel
private theorem chunk_128 : checkRange 264000 500 = true := by decide +kernel
private theorem chunk_129 : checkRange 264500 500 = true := by decide +kernel
private theorem chunk_130 : checkRange 265000 500 = true := by decide +kernel
private theorem chunk_131 : checkRange 265500 500 = true := by decide +kernel
private theorem chunk_132 : checkRange 266000 500 = true := by decide +kernel
private theorem chunk_133 : checkRange 266500 500 = true := by decide +kernel
private theorem chunk_134 : checkRange 267000 500 = true := by decide +kernel
private theorem chunk_135 : checkRange 267500 500 = true := by decide +kernel
private theorem chunk_136 : checkRange 268000 500 = true := by decide +kernel
private theorem chunk_137 : checkRange 268500 500 = true := by decide +kernel
private theorem chunk_138 : checkRange 269000 500 = true := by decide +kernel
private theorem chunk_139 : checkRange 269500 500 = true := by decide +kernel
private theorem chunk_140 : checkRange 270000 500 = true := by decide +kernel
private theorem chunk_141 : checkRange 270500 500 = true := by decide +kernel
private theorem chunk_142 : checkRange 271000 500 = true := by decide +kernel
private theorem chunk_143 : checkRange 271500 500 = true := by decide +kernel
private theorem chunk_144 : checkRange 272000 500 = true := by decide +kernel
private theorem chunk_145 : checkRange 272500 500 = true := by decide +kernel
private theorem chunk_146 : checkRange 273000 500 = true := by decide +kernel
private theorem chunk_147 : checkRange 273500 500 = true := by decide +kernel
private theorem chunk_148 : checkRange 274000 500 = true := by decide +kernel
private theorem chunk_149 : checkRange 274500 500 = true := by decide +kernel
private theorem chunk_150 : checkRange 275000 500 = true := by decide +kernel
private theorem chunk_151 : checkRange 275500 500 = true := by decide +kernel
private theorem chunk_152 : checkRange 276000 500 = true := by decide +kernel
private theorem chunk_153 : checkRange 276500 500 = true := by decide +kernel
private theorem chunk_154 : checkRange 277000 500 = true := by decide +kernel
private theorem chunk_155 : checkRange 277500 500 = true := by decide +kernel
private theorem chunk_156 : checkRange 278000 500 = true := by decide +kernel
private theorem chunk_157 : checkRange 278500 500 = true := by decide +kernel
private theorem chunk_158 : checkRange 279000 500 = true := by decide +kernel
private theorem chunk_159 : checkRange 279500 500 = true := by decide +kernel
private theorem chunk_160 : checkRange 280000 500 = true := by decide +kernel
private theorem chunk_161 : checkRange 280500 500 = true := by decide +kernel
private theorem chunk_162 : checkRange 281000 500 = true := by decide +kernel
private theorem chunk_163 : checkRange 281500 500 = true := by decide +kernel
private theorem chunk_164 : checkRange 282000 500 = true := by decide +kernel
private theorem chunk_165 : checkRange 282500 500 = true := by decide +kernel
private theorem chunk_166 : checkRange 283000 500 = true := by decide +kernel
private theorem chunk_167 : checkRange 283500 500 = true := by decide +kernel
private theorem chunk_168 : checkRange 284000 500 = true := by decide +kernel
private theorem chunk_169 : checkRange 284500 500 = true := by decide +kernel
private theorem chunk_170 : checkRange 285000 500 = true := by decide +kernel
private theorem chunk_171 : checkRange 285500 500 = true := by decide +kernel
private theorem chunk_172 : checkRange 286000 500 = true := by decide +kernel
private theorem chunk_173 : checkRange 286500 500 = true := by decide +kernel
private theorem chunk_174 : checkRange 287000 500 = true := by decide +kernel
private theorem chunk_175 : checkRange 287500 500 = true := by decide +kernel
private theorem chunk_176 : checkRange 288000 500 = true := by decide +kernel
private theorem chunk_177 : checkRange 288500 500 = true := by decide +kernel
private theorem chunk_178 : checkRange 289000 500 = true := by decide +kernel
private theorem chunk_179 : checkRange 289500 500 = true := by decide +kernel
private theorem chunk_180 : checkRange 290000 500 = true := by decide +kernel
private theorem chunk_181 : checkRange 290500 500 = true := by decide +kernel
private theorem chunk_182 : checkRange 291000 500 = true := by decide +kernel
private theorem chunk_183 : checkRange 291500 500 = true := by decide +kernel
private theorem chunk_184 : checkRange 292000 500 = true := by decide +kernel
private theorem chunk_185 : checkRange 292500 500 = true := by decide +kernel
private theorem chunk_186 : checkRange 293000 500 = true := by decide +kernel
private theorem chunk_187 : checkRange 293500 500 = true := by decide +kernel
private theorem chunk_188 : checkRange 294000 500 = true := by decide +kernel
private theorem chunk_189 : checkRange 294500 500 = true := by decide +kernel
private theorem chunk_190 : checkRange 295000 500 = true := by decide +kernel
private theorem chunk_191 : checkRange 295500 500 = true := by decide +kernel
private theorem chunk_192 : checkRange 296000 500 = true := by decide +kernel
private theorem chunk_193 : checkRange 296500 500 = true := by decide +kernel
private theorem chunk_194 : checkRange 297000 500 = true := by decide +kernel
private theorem chunk_195 : checkRange 297500 500 = true := by decide +kernel
private theorem chunk_196 : checkRange 298000 500 = true := by decide +kernel
private theorem chunk_197 : checkRange 298500 500 = true := by decide +kernel
private theorem chunk_198 : checkRange 299000 500 = true := by decide +kernel
private theorem chunk_199 : checkRange 299500 500 = true := by decide +kernel
private theorem chunk_200 : checkRange 300000 500 = true := by decide +kernel
private theorem chunk_201 : checkRange 300500 500 = true := by decide +kernel
private theorem chunk_202 : checkRange 301000 500 = true := by decide +kernel
private theorem chunk_203 : checkRange 301500 500 = true := by decide +kernel
private theorem chunk_204 : checkRange 302000 500 = true := by decide +kernel
private theorem chunk_205 : checkRange 302500 500 = true := by decide +kernel
private theorem chunk_206 : checkRange 303000 500 = true := by decide +kernel
private theorem chunk_207 : checkRange 303500 500 = true := by decide +kernel
private theorem chunk_208 : checkRange 304000 500 = true := by decide +kernel
private theorem chunk_209 : checkRange 304500 500 = true := by decide +kernel
private theorem chunk_210 : checkRange 305000 500 = true := by decide +kernel
private theorem chunk_211 : checkRange 305500 500 = true := by decide +kernel
private theorem chunk_212 : checkRange 306000 500 = true := by decide +kernel
private theorem chunk_213 : checkRange 306500 500 = true := by decide +kernel
private theorem chunk_214 : checkRange 307000 500 = true := by decide +kernel
private theorem chunk_215 : checkRange 307500 500 = true := by decide +kernel
private theorem chunk_216 : checkRange 308000 500 = true := by decide +kernel
private theorem chunk_217 : checkRange 308500 500 = true := by decide +kernel
private theorem chunk_218 : checkRange 309000 500 = true := by decide +kernel
private theorem chunk_219 : checkRange 309500 500 = true := by decide +kernel
private theorem chunk_220 : checkRange 310000 500 = true := by decide +kernel
private theorem chunk_221 : checkRange 310500 500 = true := by decide +kernel
private theorem chunk_222 : checkRange 311000 500 = true := by decide +kernel
private theorem chunk_223 : checkRange 311500 500 = true := by decide +kernel
private theorem chunk_224 : checkRange 312000 500 = true := by decide +kernel
private theorem chunk_225 : checkRange 312500 500 = true := by decide +kernel
private theorem chunk_226 : checkRange 313000 500 = true := by decide +kernel
private theorem chunk_227 : checkRange 313500 500 = true := by decide +kernel
private theorem chunk_228 : checkRange 314000 500 = true := by decide +kernel
private theorem chunk_229 : checkRange 314500 500 = true := by decide +kernel
private theorem chunk_230 : checkRange 315000 500 = true := by decide +kernel
private theorem chunk_231 : checkRange 315500 500 = true := by decide +kernel
private theorem chunk_232 : checkRange 316000 500 = true := by decide +kernel
private theorem chunk_233 : checkRange 316500 500 = true := by decide +kernel
private theorem chunk_234 : checkRange 317000 500 = true := by decide +kernel
private theorem chunk_235 : checkRange 317500 500 = true := by decide +kernel
private theorem chunk_236 : checkRange 318000 500 = true := by decide +kernel
private theorem chunk_237 : checkRange 318500 500 = true := by decide +kernel
private theorem chunk_238 : checkRange 319000 500 = true := by decide +kernel
private theorem chunk_239 : checkRange 319500 500 = true := by decide +kernel
private theorem chunk_240 : checkRange 320000 500 = true := by decide +kernel
private theorem chunk_241 : checkRange 320500 500 = true := by decide +kernel
private theorem chunk_242 : checkRange 321000 500 = true := by decide +kernel
private theorem chunk_243 : checkRange 321500 500 = true := by decide +kernel
private theorem chunk_244 : checkRange 322000 500 = true := by decide +kernel
private theorem chunk_245 : checkRange 322500 500 = true := by decide +kernel
private theorem chunk_246 : checkRange 323000 500 = true := by decide +kernel
private theorem chunk_247 : checkRange 323500 500 = true := by decide +kernel
private theorem chunk_248 : checkRange 324000 500 = true := by decide +kernel
private theorem chunk_249 : checkRange 324500 500 = true := by decide +kernel

private theorem group_00 (k : ℕ) (hlo : 200000 ≤ k) (hhi : k < 205000) : checkOne k = true := by
  if h : k < 200500 then exact checkRange_sound 200000 500 chunk_000 k hlo h
  else if h : k < 201000 then exact checkRange_sound 200500 500 chunk_001 k (by omega) h
  else if h : k < 201500 then exact checkRange_sound 201000 500 chunk_002 k (by omega) h
  else if h : k < 202000 then exact checkRange_sound 201500 500 chunk_003 k (by omega) h
  else if h : k < 202500 then exact checkRange_sound 202000 500 chunk_004 k (by omega) h
  else if h : k < 203000 then exact checkRange_sound 202500 500 chunk_005 k (by omega) h
  else if h : k < 203500 then exact checkRange_sound 203000 500 chunk_006 k (by omega) h
  else if h : k < 204000 then exact checkRange_sound 203500 500 chunk_007 k (by omega) h
  else if h : k < 204500 then exact checkRange_sound 204000 500 chunk_008 k (by omega) h
  else exact checkRange_sound 204500 500 chunk_009 k (by omega) hhi

private theorem group_01 (k : ℕ) (hlo : 205000 ≤ k) (hhi : k < 210000) : checkOne k = true := by
  if h : k < 205500 then exact checkRange_sound 205000 500 chunk_010 k hlo h
  else if h : k < 206000 then exact checkRange_sound 205500 500 chunk_011 k (by omega) h
  else if h : k < 206500 then exact checkRange_sound 206000 500 chunk_012 k (by omega) h
  else if h : k < 207000 then exact checkRange_sound 206500 500 chunk_013 k (by omega) h
  else if h : k < 207500 then exact checkRange_sound 207000 500 chunk_014 k (by omega) h
  else if h : k < 208000 then exact checkRange_sound 207500 500 chunk_015 k (by omega) h
  else if h : k < 208500 then exact checkRange_sound 208000 500 chunk_016 k (by omega) h
  else if h : k < 209000 then exact checkRange_sound 208500 500 chunk_017 k (by omega) h
  else if h : k < 209500 then exact checkRange_sound 209000 500 chunk_018 k (by omega) h
  else exact checkRange_sound 209500 500 chunk_019 k (by omega) hhi

private theorem group_02 (k : ℕ) (hlo : 210000 ≤ k) (hhi : k < 215000) : checkOne k = true := by
  if h : k < 210500 then exact checkRange_sound 210000 500 chunk_020 k hlo h
  else if h : k < 211000 then exact checkRange_sound 210500 500 chunk_021 k (by omega) h
  else if h : k < 211500 then exact checkRange_sound 211000 500 chunk_022 k (by omega) h
  else if h : k < 212000 then exact checkRange_sound 211500 500 chunk_023 k (by omega) h
  else if h : k < 212500 then exact checkRange_sound 212000 500 chunk_024 k (by omega) h
  else if h : k < 213000 then exact checkRange_sound 212500 500 chunk_025 k (by omega) h
  else if h : k < 213500 then exact checkRange_sound 213000 500 chunk_026 k (by omega) h
  else if h : k < 214000 then exact checkRange_sound 213500 500 chunk_027 k (by omega) h
  else if h : k < 214500 then exact checkRange_sound 214000 500 chunk_028 k (by omega) h
  else exact checkRange_sound 214500 500 chunk_029 k (by omega) hhi

private theorem group_03 (k : ℕ) (hlo : 215000 ≤ k) (hhi : k < 220000) : checkOne k = true := by
  if h : k < 215500 then exact checkRange_sound 215000 500 chunk_030 k hlo h
  else if h : k < 216000 then exact checkRange_sound 215500 500 chunk_031 k (by omega) h
  else if h : k < 216500 then exact checkRange_sound 216000 500 chunk_032 k (by omega) h
  else if h : k < 217000 then exact checkRange_sound 216500 500 chunk_033 k (by omega) h
  else if h : k < 217500 then exact checkRange_sound 217000 500 chunk_034 k (by omega) h
  else if h : k < 218000 then exact checkRange_sound 217500 500 chunk_035 k (by omega) h
  else if h : k < 218500 then exact checkRange_sound 218000 500 chunk_036 k (by omega) h
  else if h : k < 219000 then exact checkRange_sound 218500 500 chunk_037 k (by omega) h
  else if h : k < 219500 then exact checkRange_sound 219000 500 chunk_038 k (by omega) h
  else exact checkRange_sound 219500 500 chunk_039 k (by omega) hhi

private theorem group_04 (k : ℕ) (hlo : 220000 ≤ k) (hhi : k < 225000) : checkOne k = true := by
  if h : k < 220500 then exact checkRange_sound 220000 500 chunk_040 k hlo h
  else if h : k < 221000 then exact checkRange_sound 220500 500 chunk_041 k (by omega) h
  else if h : k < 221500 then exact checkRange_sound 221000 500 chunk_042 k (by omega) h
  else if h : k < 222000 then exact checkRange_sound 221500 500 chunk_043 k (by omega) h
  else if h : k < 222500 then exact checkRange_sound 222000 500 chunk_044 k (by omega) h
  else if h : k < 223000 then exact checkRange_sound 222500 500 chunk_045 k (by omega) h
  else if h : k < 223500 then exact checkRange_sound 223000 500 chunk_046 k (by omega) h
  else if h : k < 224000 then exact checkRange_sound 223500 500 chunk_047 k (by omega) h
  else if h : k < 224500 then exact checkRange_sound 224000 500 chunk_048 k (by omega) h
  else exact checkRange_sound 224500 500 chunk_049 k (by omega) hhi

private theorem group_05 (k : ℕ) (hlo : 225000 ≤ k) (hhi : k < 230000) : checkOne k = true := by
  if h : k < 225500 then exact checkRange_sound 225000 500 chunk_050 k hlo h
  else if h : k < 226000 then exact checkRange_sound 225500 500 chunk_051 k (by omega) h
  else if h : k < 226500 then exact checkRange_sound 226000 500 chunk_052 k (by omega) h
  else if h : k < 227000 then exact checkRange_sound 226500 500 chunk_053 k (by omega) h
  else if h : k < 227500 then exact checkRange_sound 227000 500 chunk_054 k (by omega) h
  else if h : k < 228000 then exact checkRange_sound 227500 500 chunk_055 k (by omega) h
  else if h : k < 228500 then exact checkRange_sound 228000 500 chunk_056 k (by omega) h
  else if h : k < 229000 then exact checkRange_sound 228500 500 chunk_057 k (by omega) h
  else if h : k < 229500 then exact checkRange_sound 229000 500 chunk_058 k (by omega) h
  else exact checkRange_sound 229500 500 chunk_059 k (by omega) hhi

private theorem group_06 (k : ℕ) (hlo : 230000 ≤ k) (hhi : k < 235000) : checkOne k = true := by
  if h : k < 230500 then exact checkRange_sound 230000 500 chunk_060 k hlo h
  else if h : k < 231000 then exact checkRange_sound 230500 500 chunk_061 k (by omega) h
  else if h : k < 231500 then exact checkRange_sound 231000 500 chunk_062 k (by omega) h
  else if h : k < 232000 then exact checkRange_sound 231500 500 chunk_063 k (by omega) h
  else if h : k < 232500 then exact checkRange_sound 232000 500 chunk_064 k (by omega) h
  else if h : k < 233000 then exact checkRange_sound 232500 500 chunk_065 k (by omega) h
  else if h : k < 233500 then exact checkRange_sound 233000 500 chunk_066 k (by omega) h
  else if h : k < 234000 then exact checkRange_sound 233500 500 chunk_067 k (by omega) h
  else if h : k < 234500 then exact checkRange_sound 234000 500 chunk_068 k (by omega) h
  else exact checkRange_sound 234500 500 chunk_069 k (by omega) hhi

private theorem group_07 (k : ℕ) (hlo : 235000 ≤ k) (hhi : k < 240000) : checkOne k = true := by
  if h : k < 235500 then exact checkRange_sound 235000 500 chunk_070 k hlo h
  else if h : k < 236000 then exact checkRange_sound 235500 500 chunk_071 k (by omega) h
  else if h : k < 236500 then exact checkRange_sound 236000 500 chunk_072 k (by omega) h
  else if h : k < 237000 then exact checkRange_sound 236500 500 chunk_073 k (by omega) h
  else if h : k < 237500 then exact checkRange_sound 237000 500 chunk_074 k (by omega) h
  else if h : k < 238000 then exact checkRange_sound 237500 500 chunk_075 k (by omega) h
  else if h : k < 238500 then exact checkRange_sound 238000 500 chunk_076 k (by omega) h
  else if h : k < 239000 then exact checkRange_sound 238500 500 chunk_077 k (by omega) h
  else if h : k < 239500 then exact checkRange_sound 239000 500 chunk_078 k (by omega) h
  else exact checkRange_sound 239500 500 chunk_079 k (by omega) hhi

private theorem group_08 (k : ℕ) (hlo : 240000 ≤ k) (hhi : k < 245000) : checkOne k = true := by
  if h : k < 240500 then exact checkRange_sound 240000 500 chunk_080 k hlo h
  else if h : k < 241000 then exact checkRange_sound 240500 500 chunk_081 k (by omega) h
  else if h : k < 241500 then exact checkRange_sound 241000 500 chunk_082 k (by omega) h
  else if h : k < 242000 then exact checkRange_sound 241500 500 chunk_083 k (by omega) h
  else if h : k < 242500 then exact checkRange_sound 242000 500 chunk_084 k (by omega) h
  else if h : k < 243000 then exact checkRange_sound 242500 500 chunk_085 k (by omega) h
  else if h : k < 243500 then exact checkRange_sound 243000 500 chunk_086 k (by omega) h
  else if h : k < 244000 then exact checkRange_sound 243500 500 chunk_087 k (by omega) h
  else if h : k < 244500 then exact checkRange_sound 244000 500 chunk_088 k (by omega) h
  else exact checkRange_sound 244500 500 chunk_089 k (by omega) hhi

private theorem group_09 (k : ℕ) (hlo : 245000 ≤ k) (hhi : k < 250000) : checkOne k = true := by
  if h : k < 245500 then exact checkRange_sound 245000 500 chunk_090 k hlo h
  else if h : k < 246000 then exact checkRange_sound 245500 500 chunk_091 k (by omega) h
  else if h : k < 246500 then exact checkRange_sound 246000 500 chunk_092 k (by omega) h
  else if h : k < 247000 then exact checkRange_sound 246500 500 chunk_093 k (by omega) h
  else if h : k < 247500 then exact checkRange_sound 247000 500 chunk_094 k (by omega) h
  else if h : k < 248000 then exact checkRange_sound 247500 500 chunk_095 k (by omega) h
  else if h : k < 248500 then exact checkRange_sound 248000 500 chunk_096 k (by omega) h
  else if h : k < 249000 then exact checkRange_sound 248500 500 chunk_097 k (by omega) h
  else if h : k < 249500 then exact checkRange_sound 249000 500 chunk_098 k (by omega) h
  else exact checkRange_sound 249500 500 chunk_099 k (by omega) hhi

private theorem group_10 (k : ℕ) (hlo : 250000 ≤ k) (hhi : k < 255000) : checkOne k = true := by
  if h : k < 250500 then exact checkRange_sound 250000 500 chunk_100 k hlo h
  else if h : k < 251000 then exact checkRange_sound 250500 500 chunk_101 k (by omega) h
  else if h : k < 251500 then exact checkRange_sound 251000 500 chunk_102 k (by omega) h
  else if h : k < 252000 then exact checkRange_sound 251500 500 chunk_103 k (by omega) h
  else if h : k < 252500 then exact checkRange_sound 252000 500 chunk_104 k (by omega) h
  else if h : k < 253000 then exact checkRange_sound 252500 500 chunk_105 k (by omega) h
  else if h : k < 253500 then exact checkRange_sound 253000 500 chunk_106 k (by omega) h
  else if h : k < 254000 then exact checkRange_sound 253500 500 chunk_107 k (by omega) h
  else if h : k < 254500 then exact checkRange_sound 254000 500 chunk_108 k (by omega) h
  else exact checkRange_sound 254500 500 chunk_109 k (by omega) hhi

private theorem group_11 (k : ℕ) (hlo : 255000 ≤ k) (hhi : k < 260000) : checkOne k = true := by
  if h : k < 255500 then exact checkRange_sound 255000 500 chunk_110 k hlo h
  else if h : k < 256000 then exact checkRange_sound 255500 500 chunk_111 k (by omega) h
  else if h : k < 256500 then exact checkRange_sound 256000 500 chunk_112 k (by omega) h
  else if h : k < 257000 then exact checkRange_sound 256500 500 chunk_113 k (by omega) h
  else if h : k < 257500 then exact checkRange_sound 257000 500 chunk_114 k (by omega) h
  else if h : k < 258000 then exact checkRange_sound 257500 500 chunk_115 k (by omega) h
  else if h : k < 258500 then exact checkRange_sound 258000 500 chunk_116 k (by omega) h
  else if h : k < 259000 then exact checkRange_sound 258500 500 chunk_117 k (by omega) h
  else if h : k < 259500 then exact checkRange_sound 259000 500 chunk_118 k (by omega) h
  else exact checkRange_sound 259500 500 chunk_119 k (by omega) hhi

private theorem group_12 (k : ℕ) (hlo : 260000 ≤ k) (hhi : k < 265000) : checkOne k = true := by
  if h : k < 260500 then exact checkRange_sound 260000 500 chunk_120 k hlo h
  else if h : k < 261000 then exact checkRange_sound 260500 500 chunk_121 k (by omega) h
  else if h : k < 261500 then exact checkRange_sound 261000 500 chunk_122 k (by omega) h
  else if h : k < 262000 then exact checkRange_sound 261500 500 chunk_123 k (by omega) h
  else if h : k < 262500 then exact checkRange_sound 262000 500 chunk_124 k (by omega) h
  else if h : k < 263000 then exact checkRange_sound 262500 500 chunk_125 k (by omega) h
  else if h : k < 263500 then exact checkRange_sound 263000 500 chunk_126 k (by omega) h
  else if h : k < 264000 then exact checkRange_sound 263500 500 chunk_127 k (by omega) h
  else if h : k < 264500 then exact checkRange_sound 264000 500 chunk_128 k (by omega) h
  else exact checkRange_sound 264500 500 chunk_129 k (by omega) hhi

private theorem group_13 (k : ℕ) (hlo : 265000 ≤ k) (hhi : k < 270000) : checkOne k = true := by
  if h : k < 265500 then exact checkRange_sound 265000 500 chunk_130 k hlo h
  else if h : k < 266000 then exact checkRange_sound 265500 500 chunk_131 k (by omega) h
  else if h : k < 266500 then exact checkRange_sound 266000 500 chunk_132 k (by omega) h
  else if h : k < 267000 then exact checkRange_sound 266500 500 chunk_133 k (by omega) h
  else if h : k < 267500 then exact checkRange_sound 267000 500 chunk_134 k (by omega) h
  else if h : k < 268000 then exact checkRange_sound 267500 500 chunk_135 k (by omega) h
  else if h : k < 268500 then exact checkRange_sound 268000 500 chunk_136 k (by omega) h
  else if h : k < 269000 then exact checkRange_sound 268500 500 chunk_137 k (by omega) h
  else if h : k < 269500 then exact checkRange_sound 269000 500 chunk_138 k (by omega) h
  else exact checkRange_sound 269500 500 chunk_139 k (by omega) hhi

private theorem group_14 (k : ℕ) (hlo : 270000 ≤ k) (hhi : k < 275000) : checkOne k = true := by
  if h : k < 270500 then exact checkRange_sound 270000 500 chunk_140 k hlo h
  else if h : k < 271000 then exact checkRange_sound 270500 500 chunk_141 k (by omega) h
  else if h : k < 271500 then exact checkRange_sound 271000 500 chunk_142 k (by omega) h
  else if h : k < 272000 then exact checkRange_sound 271500 500 chunk_143 k (by omega) h
  else if h : k < 272500 then exact checkRange_sound 272000 500 chunk_144 k (by omega) h
  else if h : k < 273000 then exact checkRange_sound 272500 500 chunk_145 k (by omega) h
  else if h : k < 273500 then exact checkRange_sound 273000 500 chunk_146 k (by omega) h
  else if h : k < 274000 then exact checkRange_sound 273500 500 chunk_147 k (by omega) h
  else if h : k < 274500 then exact checkRange_sound 274000 500 chunk_148 k (by omega) h
  else exact checkRange_sound 274500 500 chunk_149 k (by omega) hhi

private theorem group_15 (k : ℕ) (hlo : 275000 ≤ k) (hhi : k < 280000) : checkOne k = true := by
  if h : k < 275500 then exact checkRange_sound 275000 500 chunk_150 k hlo h
  else if h : k < 276000 then exact checkRange_sound 275500 500 chunk_151 k (by omega) h
  else if h : k < 276500 then exact checkRange_sound 276000 500 chunk_152 k (by omega) h
  else if h : k < 277000 then exact checkRange_sound 276500 500 chunk_153 k (by omega) h
  else if h : k < 277500 then exact checkRange_sound 277000 500 chunk_154 k (by omega) h
  else if h : k < 278000 then exact checkRange_sound 277500 500 chunk_155 k (by omega) h
  else if h : k < 278500 then exact checkRange_sound 278000 500 chunk_156 k (by omega) h
  else if h : k < 279000 then exact checkRange_sound 278500 500 chunk_157 k (by omega) h
  else if h : k < 279500 then exact checkRange_sound 279000 500 chunk_158 k (by omega) h
  else exact checkRange_sound 279500 500 chunk_159 k (by omega) hhi

private theorem group_16 (k : ℕ) (hlo : 280000 ≤ k) (hhi : k < 285000) : checkOne k = true := by
  if h : k < 280500 then exact checkRange_sound 280000 500 chunk_160 k hlo h
  else if h : k < 281000 then exact checkRange_sound 280500 500 chunk_161 k (by omega) h
  else if h : k < 281500 then exact checkRange_sound 281000 500 chunk_162 k (by omega) h
  else if h : k < 282000 then exact checkRange_sound 281500 500 chunk_163 k (by omega) h
  else if h : k < 282500 then exact checkRange_sound 282000 500 chunk_164 k (by omega) h
  else if h : k < 283000 then exact checkRange_sound 282500 500 chunk_165 k (by omega) h
  else if h : k < 283500 then exact checkRange_sound 283000 500 chunk_166 k (by omega) h
  else if h : k < 284000 then exact checkRange_sound 283500 500 chunk_167 k (by omega) h
  else if h : k < 284500 then exact checkRange_sound 284000 500 chunk_168 k (by omega) h
  else exact checkRange_sound 284500 500 chunk_169 k (by omega) hhi

private theorem group_17 (k : ℕ) (hlo : 285000 ≤ k) (hhi : k < 290000) : checkOne k = true := by
  if h : k < 285500 then exact checkRange_sound 285000 500 chunk_170 k hlo h
  else if h : k < 286000 then exact checkRange_sound 285500 500 chunk_171 k (by omega) h
  else if h : k < 286500 then exact checkRange_sound 286000 500 chunk_172 k (by omega) h
  else if h : k < 287000 then exact checkRange_sound 286500 500 chunk_173 k (by omega) h
  else if h : k < 287500 then exact checkRange_sound 287000 500 chunk_174 k (by omega) h
  else if h : k < 288000 then exact checkRange_sound 287500 500 chunk_175 k (by omega) h
  else if h : k < 288500 then exact checkRange_sound 288000 500 chunk_176 k (by omega) h
  else if h : k < 289000 then exact checkRange_sound 288500 500 chunk_177 k (by omega) h
  else if h : k < 289500 then exact checkRange_sound 289000 500 chunk_178 k (by omega) h
  else exact checkRange_sound 289500 500 chunk_179 k (by omega) hhi

private theorem group_18 (k : ℕ) (hlo : 290000 ≤ k) (hhi : k < 295000) : checkOne k = true := by
  if h : k < 290500 then exact checkRange_sound 290000 500 chunk_180 k hlo h
  else if h : k < 291000 then exact checkRange_sound 290500 500 chunk_181 k (by omega) h
  else if h : k < 291500 then exact checkRange_sound 291000 500 chunk_182 k (by omega) h
  else if h : k < 292000 then exact checkRange_sound 291500 500 chunk_183 k (by omega) h
  else if h : k < 292500 then exact checkRange_sound 292000 500 chunk_184 k (by omega) h
  else if h : k < 293000 then exact checkRange_sound 292500 500 chunk_185 k (by omega) h
  else if h : k < 293500 then exact checkRange_sound 293000 500 chunk_186 k (by omega) h
  else if h : k < 294000 then exact checkRange_sound 293500 500 chunk_187 k (by omega) h
  else if h : k < 294500 then exact checkRange_sound 294000 500 chunk_188 k (by omega) h
  else exact checkRange_sound 294500 500 chunk_189 k (by omega) hhi

private theorem group_19 (k : ℕ) (hlo : 295000 ≤ k) (hhi : k < 300000) : checkOne k = true := by
  if h : k < 295500 then exact checkRange_sound 295000 500 chunk_190 k hlo h
  else if h : k < 296000 then exact checkRange_sound 295500 500 chunk_191 k (by omega) h
  else if h : k < 296500 then exact checkRange_sound 296000 500 chunk_192 k (by omega) h
  else if h : k < 297000 then exact checkRange_sound 296500 500 chunk_193 k (by omega) h
  else if h : k < 297500 then exact checkRange_sound 297000 500 chunk_194 k (by omega) h
  else if h : k < 298000 then exact checkRange_sound 297500 500 chunk_195 k (by omega) h
  else if h : k < 298500 then exact checkRange_sound 298000 500 chunk_196 k (by omega) h
  else if h : k < 299000 then exact checkRange_sound 298500 500 chunk_197 k (by omega) h
  else if h : k < 299500 then exact checkRange_sound 299000 500 chunk_198 k (by omega) h
  else exact checkRange_sound 299500 500 chunk_199 k (by omega) hhi

private theorem group_20 (k : ℕ) (hlo : 300000 ≤ k) (hhi : k < 305000) : checkOne k = true := by
  if h : k < 300500 then exact checkRange_sound 300000 500 chunk_200 k hlo h
  else if h : k < 301000 then exact checkRange_sound 300500 500 chunk_201 k (by omega) h
  else if h : k < 301500 then exact checkRange_sound 301000 500 chunk_202 k (by omega) h
  else if h : k < 302000 then exact checkRange_sound 301500 500 chunk_203 k (by omega) h
  else if h : k < 302500 then exact checkRange_sound 302000 500 chunk_204 k (by omega) h
  else if h : k < 303000 then exact checkRange_sound 302500 500 chunk_205 k (by omega) h
  else if h : k < 303500 then exact checkRange_sound 303000 500 chunk_206 k (by omega) h
  else if h : k < 304000 then exact checkRange_sound 303500 500 chunk_207 k (by omega) h
  else if h : k < 304500 then exact checkRange_sound 304000 500 chunk_208 k (by omega) h
  else exact checkRange_sound 304500 500 chunk_209 k (by omega) hhi

private theorem group_21 (k : ℕ) (hlo : 305000 ≤ k) (hhi : k < 310000) : checkOne k = true := by
  if h : k < 305500 then exact checkRange_sound 305000 500 chunk_210 k hlo h
  else if h : k < 306000 then exact checkRange_sound 305500 500 chunk_211 k (by omega) h
  else if h : k < 306500 then exact checkRange_sound 306000 500 chunk_212 k (by omega) h
  else if h : k < 307000 then exact checkRange_sound 306500 500 chunk_213 k (by omega) h
  else if h : k < 307500 then exact checkRange_sound 307000 500 chunk_214 k (by omega) h
  else if h : k < 308000 then exact checkRange_sound 307500 500 chunk_215 k (by omega) h
  else if h : k < 308500 then exact checkRange_sound 308000 500 chunk_216 k (by omega) h
  else if h : k < 309000 then exact checkRange_sound 308500 500 chunk_217 k (by omega) h
  else if h : k < 309500 then exact checkRange_sound 309000 500 chunk_218 k (by omega) h
  else exact checkRange_sound 309500 500 chunk_219 k (by omega) hhi

private theorem group_22 (k : ℕ) (hlo : 310000 ≤ k) (hhi : k < 315000) : checkOne k = true := by
  if h : k < 310500 then exact checkRange_sound 310000 500 chunk_220 k hlo h
  else if h : k < 311000 then exact checkRange_sound 310500 500 chunk_221 k (by omega) h
  else if h : k < 311500 then exact checkRange_sound 311000 500 chunk_222 k (by omega) h
  else if h : k < 312000 then exact checkRange_sound 311500 500 chunk_223 k (by omega) h
  else if h : k < 312500 then exact checkRange_sound 312000 500 chunk_224 k (by omega) h
  else if h : k < 313000 then exact checkRange_sound 312500 500 chunk_225 k (by omega) h
  else if h : k < 313500 then exact checkRange_sound 313000 500 chunk_226 k (by omega) h
  else if h : k < 314000 then exact checkRange_sound 313500 500 chunk_227 k (by omega) h
  else if h : k < 314500 then exact checkRange_sound 314000 500 chunk_228 k (by omega) h
  else exact checkRange_sound 314500 500 chunk_229 k (by omega) hhi

private theorem group_23 (k : ℕ) (hlo : 315000 ≤ k) (hhi : k < 320000) : checkOne k = true := by
  if h : k < 315500 then exact checkRange_sound 315000 500 chunk_230 k hlo h
  else if h : k < 316000 then exact checkRange_sound 315500 500 chunk_231 k (by omega) h
  else if h : k < 316500 then exact checkRange_sound 316000 500 chunk_232 k (by omega) h
  else if h : k < 317000 then exact checkRange_sound 316500 500 chunk_233 k (by omega) h
  else if h : k < 317500 then exact checkRange_sound 317000 500 chunk_234 k (by omega) h
  else if h : k < 318000 then exact checkRange_sound 317500 500 chunk_235 k (by omega) h
  else if h : k < 318500 then exact checkRange_sound 318000 500 chunk_236 k (by omega) h
  else if h : k < 319000 then exact checkRange_sound 318500 500 chunk_237 k (by omega) h
  else if h : k < 319500 then exact checkRange_sound 319000 500 chunk_238 k (by omega) h
  else exact checkRange_sound 319500 500 chunk_239 k (by omega) hhi

private theorem group_24 (k : ℕ) (hlo : 320000 ≤ k) (hhi : k < 325000) : checkOne k = true := by
  if h : k < 320500 then exact checkRange_sound 320000 500 chunk_240 k hlo h
  else if h : k < 321000 then exact checkRange_sound 320500 500 chunk_241 k (by omega) h
  else if h : k < 321500 then exact checkRange_sound 321000 500 chunk_242 k (by omega) h
  else if h : k < 322000 then exact checkRange_sound 321500 500 chunk_243 k (by omega) h
  else if h : k < 322500 then exact checkRange_sound 322000 500 chunk_244 k (by omega) h
  else if h : k < 323000 then exact checkRange_sound 322500 500 chunk_245 k (by omega) h
  else if h : k < 323500 then exact checkRange_sound 323000 500 chunk_246 k (by omega) h
  else if h : k < 324000 then exact checkRange_sound 323500 500 chunk_247 k (by omega) h
  else if h : k < 324500 then exact checkRange_sound 324000 500 chunk_248 k (by omega) h
  else exact checkRange_sound 324500 500 chunk_249 k (by omega) hhi

private theorem checkOne_all (k : ℕ) (hlo : 200000 ≤ k) (hhi : k < 325000) : checkOne k = true := by
  if h : k < 205000 then exact group_00 k hlo h
  else if h : k < 210000 then exact group_01 k (by omega) h
  else if h : k < 215000 then exact group_02 k (by omega) h
  else if h : k < 220000 then exact group_03 k (by omega) h
  else if h : k < 225000 then exact group_04 k (by omega) h
  else if h : k < 230000 then exact group_05 k (by omega) h
  else if h : k < 235000 then exact group_06 k (by omega) h
  else if h : k < 240000 then exact group_07 k (by omega) h
  else if h : k < 245000 then exact group_08 k (by omega) h
  else if h : k < 250000 then exact group_09 k (by omega) h
  else if h : k < 255000 then exact group_10 k (by omega) h
  else if h : k < 260000 then exact group_11 k (by omega) h
  else if h : k < 265000 then exact group_12 k (by omega) h
  else if h : k < 270000 then exact group_13 k (by omega) h
  else if h : k < 275000 then exact group_14 k (by omega) h
  else if h : k < 280000 then exact group_15 k (by omega) h
  else if h : k < 285000 then exact group_16 k (by omega) h
  else if h : k < 290000 then exact group_17 k (by omega) h
  else if h : k < 295000 then exact group_18 k (by omega) h
  else if h : k < 300000 then exact group_19 k (by omega) h
  else if h : k < 305000 then exact group_20 k (by omega) h
  else if h : k < 310000 then exact group_21 k (by omega) h
  else if h : k < 315000 then exact group_22 k (by omega) h
  else if h : k < 320000 then exact group_23 k (by omega) h
  else exact group_24 k (by omega) hhi

private theorem not_dvd_succ_of_mod_ne {M x : ℕ} (hM : 2 ≤ M) (hne : x % M ≠ M - 1) :
    ¬ M ∣ x + 1 := by
  rintro ⟨c, hc⟩
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have heq : x = M * (c - 1) + (M - 1) := by
    have : M * c = M * (c - 1) + M := by
      calc M * c = M * ((c - 1) + 1) := by congr 1; omega
        _ = M * (c - 1) + M := by ring
    omega
  apply hne
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hlo hhi hmod hw
  set k := p / 8 with hkdef
  have hpeq : p = 8 * k + 3 := by omega
  have heq_exp : (p - 1) / 2 = 4 * k + 1 := by omega
  have hdisj := checkOne_sound (checkOne_all k (by omega) (by omega)) hp (by omega) hpeq
  rcases hdisj with hp_ne | hpp_ne
  · rw [pow2Mod_eq 15 (4 * k + 1) p (by omega), ← heq_exp] at hp_ne
    have hpdvd : p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (dvd_pow_self p (by norm_num : 6 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · have hpp_gt : 1 < p * p := by nlinarith
    rw [pow2Mod_eq 15 (4 * k + 1) (p * p) hpp_gt, ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 6 from ⟨p ^ 4, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
