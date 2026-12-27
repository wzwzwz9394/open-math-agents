import OMAReductions.R_oeis_a217621_R3

/-!
# Proof of `oeis-a217621.R3.H1`

We certify that the four remaining Mersenne exponents `p ∈ {37951, 58543, 149731, 173671}`
fail the Lucas-Lehmer test (`¬ LucasLehmerTest p`).

To stay well within the default recursion depth without custom option overrides, we replace linear
iteration of the Lucas-Lehmer step `x ↦ (x * x + (q - 2)) % q` by binary-tree iteration
`iterBin` using `iterPow` (depth at most 18 for `p - 2 < 2 ^ 18`). After proving that
`runLL p = LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2)`, each of the four
nonzero residues is certified directly in the kernel via `decide +kernel`.
-/

namespace OMA.P_oeis_a217621_R3_H1

/-- Single Lucas-Lehmer modular squaring step modulo `q`. -/
private def mStep (q q2 x : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.mul x x) q2) q

/-- Binary-tree `2 ^ d`-fold iteration of `f` with recursion depth `d`. -/
private def iterPow (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => f x
  | d + 1, x => iterPow f d (iterPow f d x)

/-- Binary decomposition iterator computing `f^[n * 2 ^ d] x` in depth `≤ fuel + d`. -/
private def iterBin (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | fuel + 1, d, n, x =>
    let x' := if Nat.beq (Nat.mod n 2) 1 then iterPow f d x else x
    iterBin f fuel (d + 1) (Nat.div n 2) x'

/-- Binary-tree evaluation of the Lucas-Lehmer residue modulo `2 ^ p - 1`. -/
private def runLL (p : ℕ) : ℕ :=
  let q := Nat.sub (Nat.pow 2 p) 1
  iterBin (mStep q (Nat.sub q 2)) 18 0 (Nat.sub p 2) 4

private lemma iterPow_eq (f : ℕ → ℕ) (d x : ℕ) : iterPow f d x = f^[2 ^ d] x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [iterPow, ih, ← Function.iterate_add_apply, pow_succ, mul_two]

private lemma iterBin_eq (f : ℕ → ℕ) (fuel d n x : ℕ) (hn : n < 2 ^ fuel) :
    iterBin f fuel d n x = f^[n * 2 ^ d] x := by
  induction fuel generalizing d n x with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [iterBin]
  | succ fuel ih =>
    have hdiv : Nat.div n 2 < 2 ^ fuel := by
      change n / 2 < 2 ^ fuel
      rw [pow_succ'] at hn
      omega
    unfold iterBin
    dsimp only
    by_cases hodd : Nat.beq (Nat.mod n 2) 1 = true
    · rw [if_pos hodd, ih (d + 1) (Nat.div n 2) (iterPow f d x) hdiv,
        iterPow_eq, ← Function.iterate_add_apply]
      have hmod : n % 2 = 1 := Nat.beq_eq.mp hodd
      have hstep : Nat.div n 2 * 2 ^ (d + 1) + 2 ^ d = n * 2 ^ d := by
        change (n / 2) * 2 ^ (d + 1) + 2 ^ d = n * 2 ^ d
        rw [pow_succ']
        have hnm : 2 * (n / 2) + 1 = n := by omega
        calc
          n / 2 * (2 * 2 ^ d) + 2 ^ d = (2 * (n / 2) + 1) * 2 ^ d := by ring
          _ = n * 2 ^ d := by rw [hnm]
      rw [hstep]
    · rw [if_neg hodd, ih (d + 1) (Nat.div n 2) x hdiv]
      have hmod : n % 2 ≠ 1 := fun h => hodd (Nat.beq_eq.mpr h)
      have hstep : Nat.div n 2 * 2 ^ (d + 1) = n * 2 ^ d := by
        change (n / 2) * 2 ^ (d + 1) = n * 2 ^ d
        rw [pow_succ']
        have hnm : 2 * (n / 2) = n := by omega
        calc
          n / 2 * (2 * 2 ^ d) = (2 * (n / 2)) * 2 ^ d := by ring
          _ = n * 2 ^ d := by rw [hnm]
      rw [hstep]

private lemma mStep_iterate_eq_sModNat (q k : ℕ) (hq : 4 < q) :
    (mStep q (Nat.sub q 2))^[k] 4 = LucasLehmer.norm_num_ext.sModNat q k := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, LucasLehmer.norm_num_ext.sModNat]
    exact (Nat.mod_eq_of_lt hq).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, LucasLehmer.norm_num_ext.sModNat, mStep]
    change (LucasLehmer.norm_num_ext.sModNat q k * LucasLehmer.norm_num_ext.sModNat q k +
      (q - 2)) % q = (LucasLehmer.norm_num_ext.sModNat q k ^ 2 + (q - 2)) % q
    rw [sq]

private lemma not_lucasLehmerTest_of_runLL (p : ℕ) (hp : 3 ≤ p) (hlt : p - 2 < 2 ^ 18)
    (h : Nat.ble 1 (runLL p) = true) : ¬ LucasLehmerTest p := by
  have h4 : 4 < 2 ^ p - 1 := by
    have hpow : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    omega
  have hrun : runLL p = LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) := by
    unfold runLL
    dsimp only
    rw [iterBin_eq _ 18 0 (Nat.sub p 2) 4 hlt]
    simp only [pow_zero, mul_one]
    exact mStep_iterate_eq_sModNat (2 ^ p - 1) (p - 2) h4
  have hpos : 0 < LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) := by
    rw [hrun, Nat.ble_eq] at h
    omega
  rw [LucasLehmerTest, LucasLehmer.residue_eq_zero_iff_sMod_eq_zero p (by omega),
    ← LucasLehmer.norm_num_ext.sModNat_eq_sMod p (p - 2) (by omega)]
  exact Int.natCast_ne_zero.mpr (by omega)

private lemma ll_37951 : Nat.ble 1 (runLL 37951) = true := by decide +kernel
private lemma ll_58543 : Nat.ble 1 (runLL 58543) = true := by decide +kernel
private lemma ll_149731 : Nat.ble 1 (runLL 149731) = true := by decide +kernel
private lemma ll_173671 : Nat.ble 1 (runLL 173671) = true := by decide +kernel

end OMA.P_oeis_a217621_R3_H1

theorem OMA.solution : OMA.R_oeis_a217621_R3.H1 := by
  open OMA.P_oeis_a217621_R3_H1 in
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact not_lucasLehmerTest_of_runLL 37951 (by decide) (by decide) ll_37951
  · exact not_lucasLehmerTest_of_runLL 58543 (by decide) (by decide) ll_58543
  · exact not_lucasLehmerTest_of_runLL 149731 (by decide) (by decide) ll_149731
  · exact not_lucasLehmerTest_of_runLL 173671 (by decide) (by decide) ll_173671
