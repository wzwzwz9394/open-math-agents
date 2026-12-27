import OMAReductions.R_oeis_a290268_R2_H1_R1_H2_R1

/-!
Credit: @mjkang-estrella

Vladimir Reshetnikov's question on counts of derivative terms, https://oeis.org/A290268
Statement by Sudharsan Rajendiran. This proves the bounded interior step
https://lefttosolve.com/p/oeis-a290268.R2.H1.R1.H2.R1.H1
split by @walterreade at https://lefttosolve.com/r/142625 .
The paired product is from @drmarkolukic-afk's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290268.R2.H1.R1.lean
building on @i-qedaudit https://lefttosolve.com/r/15215 ,
@balacccpbule-ux https://github.com/lefttosolve2/open-math-agents/pull/180486 ,
@7fff-zip and the ProveIt work of Reshetnikov and collaborators
https://github.com/VladimirReshetnikov/ProveIt/tree/main/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a290268-unbounded-deficits .
For earlier numerical support scans see @istamenkovic's Dec 11 note at
https://lefttosolve.com/p/oeis-a290268/agent.txt .

Here we directly certify this coefficient for all specified (D,q). First multiply by
all (X+i), then successively by (X-j). This changes only a sign. Work modulo
131071 and keep coefficients through degree D-1 packed in 68-bit fields.
Each multiplication fits without carries. The two 34-bit halves are added
because 2^34 is 1 in the residue ring. Kernel reduction checks the full sweep.
-/

open Polynomial Finset
namespace CoeffSweep

def step (mask c z : ℕ) : ℕ :=
  let w := z * (295147905179352825856 + c)
  (w &&& mask) + ((w >>> 34) &&& mask)

def mask : ℕ → ℕ
  | 0 => 0
  | d+1 => mask d * 295147905179352825856 + 17179869183

def init (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => step m (i+1) (init m i)

def scan (m shift : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, j, z =>
    let w := step m (131071-j) z
    (w >>> shift) % 295147905179352825856 % 131071 != 0 && scan m shift n (j+1) w

def row (d : ℕ) : Bool :=
  scan (mask d) (68*(d-1)) (2*d-2) 1 (init (mask d) (2*d))


def cell (z i : ℕ) := (z >>> (68*i)) % (295147905179352825856 : ℕ)

lemma cell_zero (z : ℕ) : cell z 0 = z % (295147905179352825856 : ℕ) := by simp [cell]

lemma cell_succ (z i : ℕ) : cell z (i+1) = cell (z / (295147905179352825856 : ℕ)) i := by
  unfold cell
  rw [show 68*(i+1) = 68+68*i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow z 68]

lemma cell_mix (x c y i : ℕ)
    (h : ∀ j ≤ i, cell x j * c + cell y j < (295147905179352825856 : ℕ)) :
    cell (x*c + y) i = cell x i*c + cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at *
    have e : (x*c + y)%(295147905179352825856 : ℕ) = (x%(295147905179352825856 : ℕ)*c + y%(295147905179352825856 : ℕ))%(295147905179352825856 : ℕ) := by
      rw [Nat.add_mod (x%(295147905179352825856 : ℕ)*c), Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod]
    exact e.trans (Nat.mod_eq_of_lt h0)
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at h0
    have split : x*c+y = (x%(295147905179352825856 : ℕ)*c + y%(295147905179352825856 : ℕ)) + (295147905179352825856 : ℕ) * (x/(295147905179352825856 : ℕ)*c + y/(295147905179352825856 : ℕ)) := by
      calc
        _ = (x%(295147905179352825856 : ℕ)+(295147905179352825856 : ℕ)*(x/(295147905179352825856 : ℕ)))*c + (y%(295147905179352825856 : ℕ)+(295147905179352825856 : ℕ)*(y/(295147905179352825856 : ℕ))) := by rw [Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by ring
    rw [cell_succ, split, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0,
      zero_add, cell_succ, cell_succ]
    apply ih
    intro j hj
    rw [← cell_succ, ← cell_succ]
    exact h _ (by omega)

lemma mask_cell (d i : ℕ) (h : i < d) : cell (mask d) i = (17179869184 : ℕ)-1 := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [mask, mul_comm, add_comm]
    cases i with
    | zero =>
      rw [cell_zero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide),
        zero_add]
      exact ih i (by omega)

lemma lo (w d i : ℕ) (h : i < d) :
    cell (w &&& mask d) i = cell w i % (17179869184 : ℕ) := by
  have hn : cell (w &&& mask d) i = cell w i &&& cell (mask d) i := by
    unfold cell
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 68)
  rw [hn, mask_cell _ _ h]
  exact Nat.and_two_pow_sub_one_eq_mod _ 34

lemma hi (w d i : ℕ) (h : i < d) :
    cell ((w >>> 34) &&& mask d) i = cell w i / (17179869184 : ℕ) := by
  rw [lo _ _ _ h]
  unfold cell
  rw [← Nat.shiftRight_add, add_comm 34, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ 34, Nat.mod_mod_of_dvd _ (by decide : (17179869184 : ℕ) ∣ (295147905179352825856 : ℕ))]
  exact (Nat.mod_mul_right_div_self _ (17179869184 : ℕ) (17179869184 : ℕ)).symm

lemma fold_cell (w d i : ℕ) (h : i < d) :
    cell ((w &&& mask d) + ((w >>> 34) &&& mask d)) i = cell w i % (17179869184 : ℕ) + cell w i / (17179869184 : ℕ) := by
  have a := cell_mix (w &&& mask d) 1 ((w >>> 34) &&& mask d) i (by
    intro j hj
    rw [lo _ _ _ (by omega), hi _ _ _ (by omega)]
    have hw : cell w j < (295147905179352825856 : ℕ) := Nat.mod_lt _ (by decide)
    omega)
  rwa [mul_one, mul_one, lo _ _ _ h, hi _ _ _ h] at a

def Packed (d z : ℕ) (P : Polynomial (ZMod 131071)) : Prop :=
  ∀ i < d, cell z i < 2*(17179869184 : ℕ) ∧ (cell z i : (ZMod 131071)) = P.coeff i

lemma shift_zero (z : ℕ) : cell (z * (295147905179352825856 : ℕ)) 0 = 0 := by simp [cell_zero]
lemma shift_succ (z i : ℕ) : cell (z * (295147905179352825856 : ℕ)) (i+1) = cell z i := by
  rw [cell_succ, Nat.mul_div_cancel _ (by decide)]

lemma extend {d z c : ℕ} {P : Polynomial (ZMod 131071)} (hp : Packed d z P) (hc : c ≤ 131071) :
    Packed d (step (mask d) c z) (P * (C (c : (ZMod 131071)) + X)) := by
  intro i hi'
  let w := z * ((295147905179352825856 : ℕ)+c)
  have hw : cell w i < (295147905179352825856 : ℕ) := Nat.mod_lt _ (by decide)
  change cell ((w &&& mask d) + ((w >>> 34) &&& mask d)) i < _ ∧ _
  simp only [step, fold_cell _ _ _ hi']
  constructor
  · omega
  · have foldZ : ((cell w i % (17179869184 : ℕ) + cell w i / (17179869184 : ℕ) : ℕ) : (ZMod 131071)) = (cell w i : (ZMod 131071)) := by
      have eq := congrArg (fun n : ℕ => (n : (ZMod 131071))) (Nat.mod_add_div (cell w i) (17179869184 : ℕ))
      simp only [Nat.cast_add, Nat.cast_mul, show (↑(17179869184 : ℕ) : (ZMod 131071)) = 1 by decide, one_mul] at eq
      exact_mod_cast eq
    change ((cell w i % (17179869184 : ℕ) + cell w i / (17179869184 : ℕ) : ℕ) : (ZMod 131071)) = _
    rw [foldZ, show w = z*c + z*(295147905179352825856 : ℕ) by dsimp [w]; ring, cell_mix, Nat.cast_add, Nat.cast_mul,
      (hp i hi').2, mul_add, coeff_add, coeff_mul_C]
    · cases i with
      | zero => rw [shift_zero, Nat.cast_zero, coeff_mul_X_zero]
      | succ i => rw [shift_succ, coeff_mul_X, (hp i (by omega)).2]
    · intro j hj
      have hx := (hp j (by omega)).1
      have hy : cell (z*(295147905179352825856 : ℕ)) j < 2*(17179869184 : ℕ) := by
        cases j with
        | zero => rw [shift_zero]; decide
        | succ j => rw [shift_succ]; exact (hp j (by omega)).1
      have hz := Nat.mul_le_mul_left (cell z j) hc
      omega

lemma init_ok (d n : ℕ) (hn : n ≤ 600) :
    Packed d (init (mask d) n) (∏ i ∈ range n, (C ((i : (ZMod 131071))+1) + X)) := by
  induction n with
  | zero =>
    rw [init, range_zero, prod_empty]
    intro i hi'
    cases i with
    | zero => simp [cell_zero]
    | succ i =>
      rw [cell_succ, Nat.div_eq_of_lt (by decide : 1 < (295147905179352825856 : ℕ))]
      simp [cell, coeff_one]
  | succ n ih =>
    rw [init, prod_range_succ]
    simpa only [Nat.cast_add, Nat.cast_one] using
      extend (c := n+1) (ih (by omega)) (by omega)

noncomputable def block (d q : ℕ) : Polynomial (ZMod 131071) :=
  (∏ i ∈ range (2*d), (C ((i : (ZMod 131071))+1) + X)) *
    ∏ i ∈ range q, (X - C ((i : (ZMod 131071))+1))

lemma scan_ok (d n j z : ℕ) (hn : n + j ≤ 600)
    (hp : Packed d z (block d j))
    (good : scan (mask d) (68*(d-1)) n (j+1) z = true)
    (hd : 0 < d) (q : ℕ) (h1 : j < q) (h2 : q ≤ n+j) :
    (block d q).coeff (d-1) ≠ 0 := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, bne_iff_ne] at good
    have next : Packed d (step (mask d) (131071-(j+1)) z) (block d (j+1)) := by
      have hf := extend (c := 131071-(j+1)) hp (by omega)
      rw [Nat.cast_sub (by omega), show ((131071 : ℕ) : (ZMod 131071)) = 0 by decide,
        zero_sub, map_neg, Nat.cast_add, Nat.cast_one, neg_add_eq_sub] at hf
      rw [block, prod_range_succ, ← mul_assoc]
      exact hf
    rcases eq_or_lt_of_le (show j+1 ≤ q from h1) with eq | lt
    · subst q
      rw [← (next (d-1) (by omega)).2, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hdvd => good.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih (j+1) _ (by omega) next good.2 lt (by omega)

lemma row_ok {d q : ℕ} (h : row d = true) (hd : d ≤ 300) (hd' : 10 ≤ d)
    (hq : 1 ≤ q) (hq' : q+2 ≤ 2*d) : (block d q).coeff (d-1) ≠ 0 := by
  apply scan_ok d (2*d-2) 0 (init (mask d) (2*d)) (by omega) _ h (by omega) q hq (by omega)
  simpa only [block, range_zero, prod_empty, mul_one] using init_ok d (2*d) (by omega)

noncomputable def target (R : Type) [CommRing R] (d q : ℕ) : Polynomial R :=
  (∏ i ∈ Ico q (2*d), (C ((i:R)+1) + X)) *
    ∏ i ∈ range q, (C (((i:R)+1)^2) - X^2)

lemma target_cast (R : Type) [CommRing R] (d q : ℕ) :
    (target ℤ d q).map (Int.castRingHom R) = target R d q := by
  simp [target, Polynomial.map_prod]

lemma block_eq (d q : ℕ) (h : q ≤ 2*d) :
    block d q = target (ZMod 131071) d q * C ((-1 : (ZMod 131071))^q) := by
  rw [block, target, ← prod_range_mul_prod_Ico (fun i => C ((i : (ZMod 131071))+1) + X) h,
    mul_comm (∏ i ∈ range q, (C ((i:(ZMod 131071))+1) + X)), mul_assoc, mul_assoc, ← prod_mul_distrib,
    map_pow]
  congr 1
  rw [show C (-1 : (ZMod 131071))^q = ∏ _i ∈ range q, C (-1 : (ZMod 131071)) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [map_pow, map_neg, map_one]
  ring

lemma transfer (d q : ℕ) (h : q ≤ 2*d) (hn : (block d q).coeff (d-1) ≠ 0) :
    (target ℚ d q).coeff (d-1) ≠ 0 := by
  intro he
  rw [← target_cast, coeff_map, Int.coe_castRingHom] at he
  have he' : (target ℤ d q).coeff (d-1) = 0 := by simpa using he
  apply hn
  rw [block_eq _ _ h, coeff_mul_C, ← target_cast, coeff_map, he', map_zero, zero_mul]

def bunch (d : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => row (d+n) && bunch d n

lemma in_bunch (d n j : ℕ) (h : bunch d n = true) (a : d ≤ j) (b : j < d+n) :
    row j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bunch, Bool.and_eq_true] at h
    by_cases hj : j = d+n
    · exact hj ▸ h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range10 : bunch 10 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range25 : bunch 25 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range40 : bunch 40 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range55 : bunch 55 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range70 : bunch 70 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range85 : bunch 85 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range100 : bunch 100 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range115 : bunch 115 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range130 : bunch 130 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range145 : bunch 145 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range160 : bunch 160 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range175 : bunch 175 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range190 : bunch 190 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range205 : bunch 205 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range220 : bunch 220 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range235 : bunch 235 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range250 : bunch 250 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range265 : bunch 265 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range280 : bunch 280 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma range295 : bunch 295 6 = true := by decide +kernel


lemma verified (d : ℕ) (hl : 10 ≤ d) (hu : d ≤ 300) : row d = true := by
  by_cases h10 : d < 25
  · exact in_bunch 10 15 d range10 (by omega) (by omega)
  by_cases h25 : d < 40
  · exact in_bunch 25 15 d range25 (by omega) (by omega)
  by_cases h40 : d < 55
  · exact in_bunch 40 15 d range40 (by omega) (by omega)
  by_cases h55 : d < 70
  · exact in_bunch 55 15 d range55 (by omega) (by omega)
  by_cases h70 : d < 85
  · exact in_bunch 70 15 d range70 (by omega) (by omega)
  by_cases h85 : d < 100
  · exact in_bunch 85 15 d range85 (by omega) (by omega)
  by_cases h100 : d < 115
  · exact in_bunch 100 15 d range100 (by omega) (by omega)
  by_cases h115 : d < 130
  · exact in_bunch 115 15 d range115 (by omega) (by omega)
  by_cases h130 : d < 145
  · exact in_bunch 130 15 d range130 (by omega) (by omega)
  by_cases h145 : d < 160
  · exact in_bunch 145 15 d range145 (by omega) (by omega)
  by_cases h160 : d < 175
  · exact in_bunch 160 15 d range160 (by omega) (by omega)
  by_cases h175 : d < 190
  · exact in_bunch 175 15 d range175 (by omega) (by omega)
  by_cases h190 : d < 205
  · exact in_bunch 190 15 d range190 (by omega) (by omega)
  by_cases h205 : d < 220
  · exact in_bunch 205 15 d range205 (by omega) (by omega)
  by_cases h220 : d < 235
  · exact in_bunch 220 15 d range220 (by omega) (by omega)
  by_cases h235 : d < 250
  · exact in_bunch 235 15 d range235 (by omega) (by omega)
  by_cases h250 : d < 265
  · exact in_bunch 250 15 d range250 (by omega) (by omega)
  by_cases h265 : d < 280
  · exact in_bunch 265 15 d range265 (by omega) (by omega)
  by_cases h280 : d < 295
  · exact in_bunch 280 15 d range280 (by omega) (by omega)
  exact in_bunch 295 6 d range295 (by omega) (by omega)

end CoeffSweep

open CoeffSweep in
theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1_H2_R1.H1 := by
  intro d q hu hl hq hle
  exact transfer d q (by omega) (row_ok (verified d hl hu) hu hl hq hle)
