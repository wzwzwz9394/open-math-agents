import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: starts below 2621440

For each of the 176 core residues `r` modulo `10240` and each `128 ≤ q < 256`, the ordinary
Collatz orbit of `10240 * q + r` is computed until it drops below its start or meets a multiple
of `5` (at most 200 steps). Both contradict the hypotheses. The exclusion modulo `20480` is not
needed.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

def core : List ℕ :=
  [27, 31, 159, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 719, 767, 799, 831, 871, 959,
   1087, 1151, 1179, 1231, 1247, 1279, 1327, 1351, 1407, 1439, 1627, 1727, 1819, 1919, 1951,
   1959, 2047, 2111, 2159, 2239, 2287, 2299, 2431, 2511, 2527, 2559, 2587, 2591, 2607, 2719,
   2791, 2799, 2879, 2907, 2919, 2927, 3071, 3231, 3239, 3279, 3391, 3431, 3519, 3559, 3567,
   3711, 3739, 3791, 3839, 3867, 3911, 3967, 4079, 4187, 4199, 4287, 4319, 4351, 4379, 4479,
   4507, 4711, 4719, 4859, 5087, 5119, 5147, 5151, 5167, 5279, 5351, 5359, 5439, 5567, 5599,
   5631, 5659, 5759, 5791, 5799, 5839, 5887, 5919, 5951, 5991, 6079, 6127, 6207, 6271, 6299,
   6351, 6367, 6399, 6427, 6447, 6471, 6527, 6559, 6759, 6847, 6939, 7039, 7071, 7079, 7167,
   7231, 7279, 7359, 7407, 7419, 7551, 7631, 7647, 7679, 7711, 7727, 7911, 7919, 7999, 8027,
   8039, 8047, 8127, 8159, 8191, 8319, 8351, 8359, 8399, 8447, 8511, 8551, 8639, 8679, 8687,
   8831, 8859, 8911, 8959, 8987, 9031, 9087, 9119, 9199, 9307, 9319, 9439, 9471, 9499, 9627,
   9727, 9831, 9839, 9967, 9979, 10207, 10239]

def run (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => decide (x < n) || decide (x % 5 = 0) ||
      run n f (if x % 2 = 0 then x / 2 else 3 * x + 1)

theorem run_sound (a : ℕ → ℕ)
    (hrec : ∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1) (n : ℕ) :
    ∀ f x j, a j = x → run n f x = true → ∃ i, a i < n ∨ a i % 5 = 0
  | 0, _, _, _, h => by simp [run] at h
  | f + 1, x, j, hj, h => by
    simp only [run, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact ⟨j, Or.inl (hj ▸ h)⟩
    · exact ⟨j, Or.inr (hj ▸ h)⟩
    · exact run_sound a hrec n f _ (j + 1) (by rw [hrec, hj]) h

set_option maxRecDepth 100000 in
private lemma tab128 : core.all (fun r => run (10240 * 128 + r) 200 (10240 * 128 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab129 : core.all (fun r => run (10240 * 129 + r) 200 (10240 * 129 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab130 : core.all (fun r => run (10240 * 130 + r) 200 (10240 * 130 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab131 : core.all (fun r => run (10240 * 131 + r) 200 (10240 * 131 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab132 : core.all (fun r => run (10240 * 132 + r) 200 (10240 * 132 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab133 : core.all (fun r => run (10240 * 133 + r) 200 (10240 * 133 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab134 : core.all (fun r => run (10240 * 134 + r) 200 (10240 * 134 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab135 : core.all (fun r => run (10240 * 135 + r) 200 (10240 * 135 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab136 : core.all (fun r => run (10240 * 136 + r) 200 (10240 * 136 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab137 : core.all (fun r => run (10240 * 137 + r) 200 (10240 * 137 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab138 : core.all (fun r => run (10240 * 138 + r) 200 (10240 * 138 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab139 : core.all (fun r => run (10240 * 139 + r) 200 (10240 * 139 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab140 : core.all (fun r => run (10240 * 140 + r) 200 (10240 * 140 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab141 : core.all (fun r => run (10240 * 141 + r) 200 (10240 * 141 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab142 : core.all (fun r => run (10240 * 142 + r) 200 (10240 * 142 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab143 : core.all (fun r => run (10240 * 143 + r) 200 (10240 * 143 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab144 : core.all (fun r => run (10240 * 144 + r) 200 (10240 * 144 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab145 : core.all (fun r => run (10240 * 145 + r) 200 (10240 * 145 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab146 : core.all (fun r => run (10240 * 146 + r) 200 (10240 * 146 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab147 : core.all (fun r => run (10240 * 147 + r) 200 (10240 * 147 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab148 : core.all (fun r => run (10240 * 148 + r) 200 (10240 * 148 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab149 : core.all (fun r => run (10240 * 149 + r) 200 (10240 * 149 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab150 : core.all (fun r => run (10240 * 150 + r) 200 (10240 * 150 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab151 : core.all (fun r => run (10240 * 151 + r) 200 (10240 * 151 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab152 : core.all (fun r => run (10240 * 152 + r) 200 (10240 * 152 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab153 : core.all (fun r => run (10240 * 153 + r) 200 (10240 * 153 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab154 : core.all (fun r => run (10240 * 154 + r) 200 (10240 * 154 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab155 : core.all (fun r => run (10240 * 155 + r) 200 (10240 * 155 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab156 : core.all (fun r => run (10240 * 156 + r) 200 (10240 * 156 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab157 : core.all (fun r => run (10240 * 157 + r) 200 (10240 * 157 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab158 : core.all (fun r => run (10240 * 158 + r) 200 (10240 * 158 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab159 : core.all (fun r => run (10240 * 159 + r) 200 (10240 * 159 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab160 : core.all (fun r => run (10240 * 160 + r) 200 (10240 * 160 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab161 : core.all (fun r => run (10240 * 161 + r) 200 (10240 * 161 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab162 : core.all (fun r => run (10240 * 162 + r) 200 (10240 * 162 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab163 : core.all (fun r => run (10240 * 163 + r) 200 (10240 * 163 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab164 : core.all (fun r => run (10240 * 164 + r) 200 (10240 * 164 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab165 : core.all (fun r => run (10240 * 165 + r) 200 (10240 * 165 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab166 : core.all (fun r => run (10240 * 166 + r) 200 (10240 * 166 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab167 : core.all (fun r => run (10240 * 167 + r) 200 (10240 * 167 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab168 : core.all (fun r => run (10240 * 168 + r) 200 (10240 * 168 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab169 : core.all (fun r => run (10240 * 169 + r) 200 (10240 * 169 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab170 : core.all (fun r => run (10240 * 170 + r) 200 (10240 * 170 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab171 : core.all (fun r => run (10240 * 171 + r) 200 (10240 * 171 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab172 : core.all (fun r => run (10240 * 172 + r) 200 (10240 * 172 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab173 : core.all (fun r => run (10240 * 173 + r) 200 (10240 * 173 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab174 : core.all (fun r => run (10240 * 174 + r) 200 (10240 * 174 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab175 : core.all (fun r => run (10240 * 175 + r) 200 (10240 * 175 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab176 : core.all (fun r => run (10240 * 176 + r) 200 (10240 * 176 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab177 : core.all (fun r => run (10240 * 177 + r) 200 (10240 * 177 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab178 : core.all (fun r => run (10240 * 178 + r) 200 (10240 * 178 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab179 : core.all (fun r => run (10240 * 179 + r) 200 (10240 * 179 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab180 : core.all (fun r => run (10240 * 180 + r) 200 (10240 * 180 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab181 : core.all (fun r => run (10240 * 181 + r) 200 (10240 * 181 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab182 : core.all (fun r => run (10240 * 182 + r) 200 (10240 * 182 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab183 : core.all (fun r => run (10240 * 183 + r) 200 (10240 * 183 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab184 : core.all (fun r => run (10240 * 184 + r) 200 (10240 * 184 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab185 : core.all (fun r => run (10240 * 185 + r) 200 (10240 * 185 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab186 : core.all (fun r => run (10240 * 186 + r) 200 (10240 * 186 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab187 : core.all (fun r => run (10240 * 187 + r) 200 (10240 * 187 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab188 : core.all (fun r => run (10240 * 188 + r) 200 (10240 * 188 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab189 : core.all (fun r => run (10240 * 189 + r) 200 (10240 * 189 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab190 : core.all (fun r => run (10240 * 190 + r) 200 (10240 * 190 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab191 : core.all (fun r => run (10240 * 191 + r) 200 (10240 * 191 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab192 : core.all (fun r => run (10240 * 192 + r) 200 (10240 * 192 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab193 : core.all (fun r => run (10240 * 193 + r) 200 (10240 * 193 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab194 : core.all (fun r => run (10240 * 194 + r) 200 (10240 * 194 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab195 : core.all (fun r => run (10240 * 195 + r) 200 (10240 * 195 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab196 : core.all (fun r => run (10240 * 196 + r) 200 (10240 * 196 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab197 : core.all (fun r => run (10240 * 197 + r) 200 (10240 * 197 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab198 : core.all (fun r => run (10240 * 198 + r) 200 (10240 * 198 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab199 : core.all (fun r => run (10240 * 199 + r) 200 (10240 * 199 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab200 : core.all (fun r => run (10240 * 200 + r) 200 (10240 * 200 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab201 : core.all (fun r => run (10240 * 201 + r) 200 (10240 * 201 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab202 : core.all (fun r => run (10240 * 202 + r) 200 (10240 * 202 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab203 : core.all (fun r => run (10240 * 203 + r) 200 (10240 * 203 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab204 : core.all (fun r => run (10240 * 204 + r) 200 (10240 * 204 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab205 : core.all (fun r => run (10240 * 205 + r) 200 (10240 * 205 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab206 : core.all (fun r => run (10240 * 206 + r) 200 (10240 * 206 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab207 : core.all (fun r => run (10240 * 207 + r) 200 (10240 * 207 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab208 : core.all (fun r => run (10240 * 208 + r) 200 (10240 * 208 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab209 : core.all (fun r => run (10240 * 209 + r) 200 (10240 * 209 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab210 : core.all (fun r => run (10240 * 210 + r) 200 (10240 * 210 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab211 : core.all (fun r => run (10240 * 211 + r) 200 (10240 * 211 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab212 : core.all (fun r => run (10240 * 212 + r) 200 (10240 * 212 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab213 : core.all (fun r => run (10240 * 213 + r) 200 (10240 * 213 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab214 : core.all (fun r => run (10240 * 214 + r) 200 (10240 * 214 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab215 : core.all (fun r => run (10240 * 215 + r) 200 (10240 * 215 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab216 : core.all (fun r => run (10240 * 216 + r) 200 (10240 * 216 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab217 : core.all (fun r => run (10240 * 217 + r) 200 (10240 * 217 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab218 : core.all (fun r => run (10240 * 218 + r) 200 (10240 * 218 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab219 : core.all (fun r => run (10240 * 219 + r) 200 (10240 * 219 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab220 : core.all (fun r => run (10240 * 220 + r) 200 (10240 * 220 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab221 : core.all (fun r => run (10240 * 221 + r) 200 (10240 * 221 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab222 : core.all (fun r => run (10240 * 222 + r) 200 (10240 * 222 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab223 : core.all (fun r => run (10240 * 223 + r) 200 (10240 * 223 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab224 : core.all (fun r => run (10240 * 224 + r) 200 (10240 * 224 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab225 : core.all (fun r => run (10240 * 225 + r) 200 (10240 * 225 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab226 : core.all (fun r => run (10240 * 226 + r) 200 (10240 * 226 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab227 : core.all (fun r => run (10240 * 227 + r) 200 (10240 * 227 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab228 : core.all (fun r => run (10240 * 228 + r) 200 (10240 * 228 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab229 : core.all (fun r => run (10240 * 229 + r) 200 (10240 * 229 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab230 : core.all (fun r => run (10240 * 230 + r) 200 (10240 * 230 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab231 : core.all (fun r => run (10240 * 231 + r) 200 (10240 * 231 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab232 : core.all (fun r => run (10240 * 232 + r) 200 (10240 * 232 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab233 : core.all (fun r => run (10240 * 233 + r) 200 (10240 * 233 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab234 : core.all (fun r => run (10240 * 234 + r) 200 (10240 * 234 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab235 : core.all (fun r => run (10240 * 235 + r) 200 (10240 * 235 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab236 : core.all (fun r => run (10240 * 236 + r) 200 (10240 * 236 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab237 : core.all (fun r => run (10240 * 237 + r) 200 (10240 * 237 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab238 : core.all (fun r => run (10240 * 238 + r) 200 (10240 * 238 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab239 : core.all (fun r => run (10240 * 239 + r) 200 (10240 * 239 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab240 : core.all (fun r => run (10240 * 240 + r) 200 (10240 * 240 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab241 : core.all (fun r => run (10240 * 241 + r) 200 (10240 * 241 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab242 : core.all (fun r => run (10240 * 242 + r) 200 (10240 * 242 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab243 : core.all (fun r => run (10240 * 243 + r) 200 (10240 * 243 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab244 : core.all (fun r => run (10240 * 244 + r) 200 (10240 * 244 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab245 : core.all (fun r => run (10240 * 245 + r) 200 (10240 * 245 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab246 : core.all (fun r => run (10240 * 246 + r) 200 (10240 * 246 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab247 : core.all (fun r => run (10240 * 247 + r) 200 (10240 * 247 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab248 : core.all (fun r => run (10240 * 248 + r) 200 (10240 * 248 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab249 : core.all (fun r => run (10240 * 249 + r) 200 (10240 * 249 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab250 : core.all (fun r => run (10240 * 250 + r) 200 (10240 * 250 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab251 : core.all (fun r => run (10240 * 251 + r) 200 (10240 * 251 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab252 : core.all (fun r => run (10240 * 252 + r) 200 (10240 * 252 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab253 : core.all (fun r => run (10240 * 253 + r) 200 (10240 * 253 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab254 : core.all (fun r => run (10240 * 254 + r) 200 (10240 * 254 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab255 : core.all (fun r => run (10240 * 255 + r) 200 (10240 * 255 + r)) = true := by
  decide +kernel

theorem key : ∀ q, 128 ≤ q → q < 256 → ∀ r ∈ core,
    run (10240 * q + r) 200 (10240 * q + r) = true := by
  intro q h1 h2
  interval_cases q
  · exact List.all_eq_true.mp tab128
  · exact List.all_eq_true.mp tab129
  · exact List.all_eq_true.mp tab130
  · exact List.all_eq_true.mp tab131
  · exact List.all_eq_true.mp tab132
  · exact List.all_eq_true.mp tab133
  · exact List.all_eq_true.mp tab134
  · exact List.all_eq_true.mp tab135
  · exact List.all_eq_true.mp tab136
  · exact List.all_eq_true.mp tab137
  · exact List.all_eq_true.mp tab138
  · exact List.all_eq_true.mp tab139
  · exact List.all_eq_true.mp tab140
  · exact List.all_eq_true.mp tab141
  · exact List.all_eq_true.mp tab142
  · exact List.all_eq_true.mp tab143
  · exact List.all_eq_true.mp tab144
  · exact List.all_eq_true.mp tab145
  · exact List.all_eq_true.mp tab146
  · exact List.all_eq_true.mp tab147
  · exact List.all_eq_true.mp tab148
  · exact List.all_eq_true.mp tab149
  · exact List.all_eq_true.mp tab150
  · exact List.all_eq_true.mp tab151
  · exact List.all_eq_true.mp tab152
  · exact List.all_eq_true.mp tab153
  · exact List.all_eq_true.mp tab154
  · exact List.all_eq_true.mp tab155
  · exact List.all_eq_true.mp tab156
  · exact List.all_eq_true.mp tab157
  · exact List.all_eq_true.mp tab158
  · exact List.all_eq_true.mp tab159
  · exact List.all_eq_true.mp tab160
  · exact List.all_eq_true.mp tab161
  · exact List.all_eq_true.mp tab162
  · exact List.all_eq_true.mp tab163
  · exact List.all_eq_true.mp tab164
  · exact List.all_eq_true.mp tab165
  · exact List.all_eq_true.mp tab166
  · exact List.all_eq_true.mp tab167
  · exact List.all_eq_true.mp tab168
  · exact List.all_eq_true.mp tab169
  · exact List.all_eq_true.mp tab170
  · exact List.all_eq_true.mp tab171
  · exact List.all_eq_true.mp tab172
  · exact List.all_eq_true.mp tab173
  · exact List.all_eq_true.mp tab174
  · exact List.all_eq_true.mp tab175
  · exact List.all_eq_true.mp tab176
  · exact List.all_eq_true.mp tab177
  · exact List.all_eq_true.mp tab178
  · exact List.all_eq_true.mp tab179
  · exact List.all_eq_true.mp tab180
  · exact List.all_eq_true.mp tab181
  · exact List.all_eq_true.mp tab182
  · exact List.all_eq_true.mp tab183
  · exact List.all_eq_true.mp tab184
  · exact List.all_eq_true.mp tab185
  · exact List.all_eq_true.mp tab186
  · exact List.all_eq_true.mp tab187
  · exact List.all_eq_true.mp tab188
  · exact List.all_eq_true.mp tab189
  · exact List.all_eq_true.mp tab190
  · exact List.all_eq_true.mp tab191
  · exact List.all_eq_true.mp tab192
  · exact List.all_eq_true.mp tab193
  · exact List.all_eq_true.mp tab194
  · exact List.all_eq_true.mp tab195
  · exact List.all_eq_true.mp tab196
  · exact List.all_eq_true.mp tab197
  · exact List.all_eq_true.mp tab198
  · exact List.all_eq_true.mp tab199
  · exact List.all_eq_true.mp tab200
  · exact List.all_eq_true.mp tab201
  · exact List.all_eq_true.mp tab202
  · exact List.all_eq_true.mp tab203
  · exact List.all_eq_true.mp tab204
  · exact List.all_eq_true.mp tab205
  · exact List.all_eq_true.mp tab206
  · exact List.all_eq_true.mp tab207
  · exact List.all_eq_true.mp tab208
  · exact List.all_eq_true.mp tab209
  · exact List.all_eq_true.mp tab210
  · exact List.all_eq_true.mp tab211
  · exact List.all_eq_true.mp tab212
  · exact List.all_eq_true.mp tab213
  · exact List.all_eq_true.mp tab214
  · exact List.all_eq_true.mp tab215
  · exact List.all_eq_true.mp tab216
  · exact List.all_eq_true.mp tab217
  · exact List.all_eq_true.mp tab218
  · exact List.all_eq_true.mp tab219
  · exact List.all_eq_true.mp tab220
  · exact List.all_eq_true.mp tab221
  · exact List.all_eq_true.mp tab222
  · exact List.all_eq_true.mp tab223
  · exact List.all_eq_true.mp tab224
  · exact List.all_eq_true.mp tab225
  · exact List.all_eq_true.mp tab226
  · exact List.all_eq_true.mp tab227
  · exact List.all_eq_true.mp tab228
  · exact List.all_eq_true.mp tab229
  · exact List.all_eq_true.mp tab230
  · exact List.all_eq_true.mp tab231
  · exact List.all_eq_true.mp tab232
  · exact List.all_eq_true.mp tab233
  · exact List.all_eq_true.mp tab234
  · exact List.all_eq_true.mp tab235
  · exact List.all_eq_true.mp tab236
  · exact List.all_eq_true.mp tab237
  · exact List.all_eq_true.mp tab238
  · exact List.all_eq_true.mp tab239
  · exact List.all_eq_true.mp tab240
  · exact List.all_eq_true.mp tab241
  · exact List.all_eq_true.mp tab242
  · exact List.all_eq_true.mp tab243
  · exact List.all_eq_true.mp tab244
  · exact List.all_eq_true.mp tab245
  · exact List.all_eq_true.mp tab246
  · exact List.all_eq_true.mp tab247
  · exact List.all_eq_true.mp tab248
  · exact List.all_eq_true.mp tab249
  · exact List.all_eq_true.mp tab250
  · exact List.all_eq_true.mp tab251
  · exact List.all_eq_true.mp tab252
  · exact List.all_eq_true.mp tab253
  · exact List.all_eq_true.mp tab254
  · exact List.all_eq_true.mp tab255

end OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a h0 hX hS _ hmin hrec h5
  have e := key (a 0 / 10240) (by omega) (by omega) (a 0 % 10240) hS
  rw [Nat.div_add_mod] at e
  obtain ⟨i, hi⟩ := run_sound a hrec (a 0) 200 (a 0) 0 rfl e
  rcases hi with hi | hi
  · exact absurd (hmin i) (by omega)
  · exact h5 i hi
