import OMAReductions.R_oeis_a240827_R1_H3_R1

/-!
Proof of `OMA.R_oeis_a240827_R1_H3_R1.H1`.

We pack the first 902 terms (`0 ≤ m ≤ 901`, all `< 1024`) of the order-3 recurrence
`a(m) = m` for `1 ≤ m ≤ 6` and `a(m) = a(m - a(m - 3)) + a(m - a(m - 6))` for `m ≥ 7` into a
single 10-bit-per-entry natural number `certPack`. A kernel check verifies the base values,
the recurrence step and index bounds `1 ≤ a(m - 3) < m` and `1 ≤ a(m - 6) < m` for all
`7 ≤ m ≤ 901`, and the target inequalities `a(3 * k - 1) < 3 * k + 2` and
`a(3 * k - 4) < 3 * k + 2` for all `100 ≤ k ≤ 300`. Strong induction identifies `f m` with
the packed table on `1 ≤ m ≤ 3 * k + 1`, completing the proof.
-/

namespace OMA.P_oeis_a240827_R1_H3_R1_H1

open OMA.S_oeis_a240827

private def certPack : ℕ :=
  0x745ce6d9cd75dd1771c574dcb799c4701b0725d76d9ce691d16f9cc721b273d98775d1721c1699ce655b96f1ce70dcb71dc16e59a7097772dae775b96b9c56cdd6661b56a1bc7059e691b36d9c565dcb685d0655836c5a5721826b1ad731986c1a86b198679a66f19e619bc6edab6618f63d956558763dac72dc56818460d93689ad62da66559f601b6661955a18b665956698d685876499e679ba68592605415f1806d9a86b5ad5f5755c55c5e1686c99566da5635bf5415d571bd63183599a26618858d6e6119860d6c5e56b605565dd816416257d7e5c5945b98f5ad6b54d5c6358c6355a619575a1685ed89595625f96e5993f5296f6319e5f9575595f5d5685a1535ad885b16e4f96f559465296861d6f50555559505456c5656251d56529485296a5b98656d594ed3e4fd3e5ad545893e57d4451149541795196848d5151d405c52c5992451d3d579564e1564e152489565a9404f923561444bd2b4e153501625215c511314814d51d444bd404a8f64c9365d1315413e4a91545d4b5414a4814a5592646cfc4990e4b14b5e1594cd0e4811048cd84bd4b6013046d203e50e481194f1205293048101415203e50f4815d49d1a4351d481144491a475214691e4891746914451104951a475024511044d144292e4451a3d90e449054510c4910542d054210c3e90e41518409064290542cfc420fd411054190f3e4ff3fd083f0f73f104424fc3ecf53fcfc3d8f63fcff3fcf23f0ea3ecf23e4f63dcf93b4f03a8f83bcf03b0f43c0f33a8e73a4f43d8f63b4e13bce03b4d23b4f03c0eb390ec3a4ed38cef39cdb36cdb358d1384e93c4e7394d433ce436cd5324c93c0e7370c3374e639cd4334d5348c22dcd13bcf0344cb360c72fcd8370e5354ca300bd310c336cc7370bd334c7300c730ccc318c0354d1310ab2d4c03a8c0310b7334ba2b8b42e0d8314c12b8b62d8ba2ecba330bc2c8ba2f4c1294ae2a0c6308cd2e8bd28c9c2a49e2d0ae2f8b42c8a527cad264b4250b42b8b12a4a22989f270a8304b424c91258ad288a22acaf2889e25090240902a09f284a2294b7270942107b23ca13008e26c90288922409d25c9020c8d2409420890258972408a2708a2587e2348e21c8d2149421c8a220842188622886204812088620484214841f87b2048320c7b1f87d1e07d1e87e1e07c1d47e1d4781e8781d46e1dc781cc751c87e1b86f1c47e1e06317c751e86d18c711e06919c661c86c1905d1a86418c6018c781b4601806d19060160611805c170601a4651685a158601205d150671805a18061168481244e150541505d1845a1304912c4b12c48158561804b1284814c4c1204513848158521203f0fc48110481144f1104510044108420f43f10841108411103c0e4380e43c0e43f0fc3e0f0330f0330ec310cc350cc3c0d0390c0350b0300a82f0c0350c0300b0310a8280942a09c2d0c03209c240802109024098240902b0902406c21080240842106c1e0701e06c1d0741e0701d0601805018058170601a064120400e04812048120481203c0e0340f03c0f0300b028090200702409024060140400c0200400

private def getA (m : ℕ) : ℕ :=
  (certPack >>> (10 * m)) &&& 1023

private def checkStep (m : ℕ) : Bool :=
  let x := getA (m - 3)
  let y := getA (m - 6)
  decide (1 ≤ x) && decide (x < m) && decide (1 ≤ y) && decide (y < m) &&
    decide (getA m = getA (m - x) + getA (m - y))

private def checkSteps : ℕ → ℕ → Bool
  | _, 0 => true
  | m, rem + 1 => checkStep m && checkSteps (m + 1) rem

private def checkGoals : ℕ → ℕ → Bool
  | _, 0 => true
  | k, rem + 1 =>
    decide (getA (3 * k - 1) < 3 * k + 2) &&
    decide (getA (3 * k - 4) < 3 * k + 2) &&
    checkGoals (k + 1) rem

private theorem checkBase_ok :
    getA 1 = 1 ∧ getA 2 = 2 ∧ getA 3 = 3 ∧ getA 4 = 4 ∧ getA 5 = 5 ∧ getA 6 = 6 := by
  decide +kernel

private theorem checkSteps_ok : checkSteps 7 895 = true := by decide +kernel

private theorem checkGoals_ok : checkGoals 100 201 = true := by decide +kernel

private theorem checkSteps_sound :
    ∀ (rem start : ℕ), checkSteps start rem = true →
      ∀ m, start ≤ m → m < start + rem → checkStep m = true
  | 0, start, _, m, h1, h2 => by omega
  | rem + 1, start, h, m, h1, h2 => by
    simp only [checkSteps, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkSteps_sound rem (start + 1) h.2 m (by omega) (by omega)

private theorem checkGoals_sound :
    ∀ (rem start : ℕ), checkGoals start rem = true →
      ∀ k, start ≤ k → k < start + rem →
        getA (3 * k - 1) < 3 * k + 2 ∧ getA (3 * k - 4) < 3 * k + 2
  | 0, start, _, k, h1, h2 => by omega
  | rem + 1, start, h, k, h1, h2 => by
    simp only [checkGoals, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkGoals_sound rem (start + 1) h.2 k (by omega) (by omega)

private theorem H1_proof : OMA.R_oeis_a240827_R1_H3_R1.H1 := by
  intro k hk300 f hk100 hbase hrec
  have hagree : ∀ m, 1 ≤ m → m ≤ 3 * k + 1 → f m = getA m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hm2
      by_cases hle6 : m ≤ 6
      · rw [hbase m hm1 hle6]
        interval_cases m
        · exact checkBase_ok.1.symm
        · exact checkBase_ok.2.1.symm
        · exact checkBase_ok.2.2.1.symm
        · exact checkBase_ok.2.2.2.1.symm
        · exact checkBase_ok.2.2.2.2.1.symm
        · exact checkBase_ok.2.2.2.2.2.symm
      · have hm7 : 7 ≤ m := by omega
        have hst := checkSteps_sound 895 7 checkSteps_ok m hm7 (by omega)
        simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hst
        obtain ⟨⟨⟨⟨hx1, hxm⟩, hy1⟩, hym⟩, hval⟩ := hst
        have hfm3 : f (m - 3) = getA (m - 3) := ih (m - 3) (by omega) (by omega) (by omega)
        have hfm6 : f (m - 6) = getA (m - 6) := ih (m - 6) (by omega) (by omega) (by omega)
        have hstep := (hrec m hm7 hm2).2.2
        rw [hstep, hfm3, hfm6]
        have h1 : f (m - getA (m - 3)) = getA (m - getA (m - 3)) :=
          ih (m - getA (m - 3)) (by omega) (by omega) (by omega)
        have h2 : f (m - getA (m - 6)) = getA (m - getA (m - 6)) :=
          ih (m - getA (m - 6)) (by omega) (by omega) (by omega)
        rw [h1, h2, ← hval]
  have hg := checkGoals_sound 201 100 checkGoals_ok k hk100 (by omega)
  rw [hagree (3 * k - 1) (by omega) (by omega), hagree (3 * k - 4) (by omega) (by omega)]
  exact hg

end OMA.P_oeis_a240827_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a240827_R1_H3_R1.H1 :=
  OMA.P_oeis_a240827_R1_H3_R1_H1.H1_proof
