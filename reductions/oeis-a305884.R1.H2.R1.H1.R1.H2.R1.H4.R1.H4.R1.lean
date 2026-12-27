import OMAReductions.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Reduction oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1 of step oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4
-- Credit: @thread3d
--
-- The n = 25 root interval [259062, 501605] is split into four chunks of about 60000
-- roots: H1 (r <= 319000), H2 (319001..379000), H3 (379001..439000), and the first
-- conjunct of H4 (r >= 439001).  The second conjunct of H4 is the remaining range
-- 26 <= n < 33, to be split further.

namespace OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 25
  let m := D[25]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, r ≤ 319000 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H2 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 25
  let m := D[25]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 319001 ≤ r → r ≤ 379000 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H3 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 25
  let m := D[25]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 379001 ≤ r → r ≤ 439000 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H4 : Prop :=
  (let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 25
  let m := D[25]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 439001 ≤ r → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true)
  ∧
  (let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  ∀ n : ℕ, 26 ≤ n → n < 33 →
    let L := D.take n
    let m := D[n]?.getD 0
    let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
    ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
      ∃ q : ℕ, r*r < q*q ∧
        B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4
  dsimp only
  intro n hn hlt
  by_cases h25 : n = 25
  · subst n
    intro r hrlo hrm
    by_cases hr1 : r ≤ 319000
    · exact h1 r hr1 hrlo hrm
    by_cases hr2 : r ≤ 379000
    · exact h2 r (by omega) hr2 hrlo hrm
    by_cases hr3 : r ≤ 439000
    · exact h3 r (by omega) hr3 hrlo hrm
    · exact h4.1 r (by omega) hrlo hrm
  · exact h4.2 n (by omega) hlt

end OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
