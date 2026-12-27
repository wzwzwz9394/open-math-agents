import OMAReductions.R_oeis_a100949_R2_H1_R1

open OMA.S_oeis_a100949

-- Entry i supplies the prime part of 12001 + 2 * i.
private def primeParts : List ℕ :=
  [239, 29, 31, 101, 47, 37, 107, 41, 3, 5, 7, 61, 3, 5, 7,
   17, 11, 13, 23, 17, 19, 29, 23, 73, 311, 29, 31, 41, 43, 37,
   3, 5, 7, 53, 11, 13, 59, 17, 3, 5, 7, 61, 11, 13, 3,
   5, 7, 37, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 13,
   47, 17, 19, 41, 23, 37, 47, 29, 3, 5, 7, 37, 11, 13, 3,
   5, 7, 61, 11, 13, 3, 5, 7, 61, 11, 13, 67, 17, 19, 73,
   3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 97, 3, 5, 7,
   29, 11, 13, 59, 17, 19, 41, 23, 349, 3, 5, 7, 53, 11, 13,
   59, 17, 3, 5, 7, 73, 11, 13, 31, 17, 19, 37, 3, 5, 3,
   5, 7, 13, 11, 13, 19, 17, 19, 61, 3, 5, 7, 29, 11, 13]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private theorem checkParts : ∀ i : Fin 150,
    let n := 12001 + 2 * i.val
    let p := primeParts.getD i.val 0
    p.Prime ∧ IsSemiprime (n - p) ∧ p < n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a100949_R2_H1_R1.H1 := by
  intro n hlo hhi ho
  obtain ⟨k, hk⟩ := ho
  let i : Fin 150 := ⟨k - 6000, by omega⟩
  have hn : n = 12001 + 2 * i.val := by
    dsimp [i]
    omega
  rw [hn]
  exact OMA.R_oeis_a100949_R2.z (primeParts.getD i.val 0) (checkParts i)
