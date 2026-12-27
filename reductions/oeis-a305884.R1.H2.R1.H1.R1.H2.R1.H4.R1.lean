import OMAReductions.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4.R1 of step oeis-a305884.R1.H2.R1.H1.R1.H2.R1.H4
-- Credit: @thread3d
--
-- H1 is the n = 23 case.  The n = 24 interval [151108, 259061] of roots r is split
-- at r = 205000 into H2 (r <= 205000) and H3 (205001 <= r).  H4 keeps n = 25, ..., 32.
-- The split keeps every one-table kernel certificate comfortably below the 30 minute check limit.

namespace OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 23
  let m := D[23]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H2 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 24
  let m := D[24]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, r ≤ 205000 → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H3 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 24
  let m := D[24]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, 205001 ≤ r → L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H4 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  ∀ n : ℕ, 25 ≤ n → n < 33 →
    let L := D.take n
    let m := D[n]?.getD 0
    let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
    ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
      ∃ q : ℕ, r*r < q*q ∧
        B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1.H4
  dsimp only
  intro n hn hlt
  by_cases h23 : n = 23
  · subst n
    exact h1
  by_cases h24 : n = 24
  · subst n
    intro r hrlo hrm
    by_cases hle : r ≤ 205000
    · exact h2 r hle hrlo hrm
    · exact h3 r (by omega) hrlo hrm
  · exact h4 n (by omega) hlt

end OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1_H4_R1
