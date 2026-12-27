import OMAReductions.R_oeis_a305884_R1_H2_R1_H1_R1

-- Reduction oeis-a305884.R1.H2.R1.H1.R1.H2.R1 of step oeis-a305884.R1.H2.R1.H1.R1.H2
-- Credit: @thread3d
--
-- H2 is a finite verification over the 13 archived prefixes n = 20, ..., 32.
-- We split off the first three prefixes, where the tables of minimal witness gaps are
-- smallest, as individual hypotheses H1, H2, H3.  H4 keeps the remaining range.
-- The full finite table for each of n = 20, 21, 22 is checked separately.

namespace OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 20
  let m := D[20]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H2 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 21
  let m := D[21]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H3 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  let L := D.take 22
  let m := D[22]?.getD 0
  let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
  ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
    ∃ q : ℕ, r*r < q*q ∧
      B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

def H4 : Prop :=
  let D : List ℕ := [1,1,1,4,16,25,25,324,841,1849,2601,14884,18769,103041,292681,774400,3400336,13307904,34892649,179399236,582643044,2008473856,4369606609,22833627664,67113119844,251608579236,1240247504896,3174109249609,12932143784641,56886394882249,137523514069764,617449741343296,2256943173231616]
  ∀ n : ℕ, 23 ≤ n → n < 33 →
    let L := D.take n
    let m := D[n]?.getD 0
    let B := (L.take 13).foldr (fun x b : ℕ => b ||| (b <<< x)) 1
    ∀ r : ℕ, L.getLastD 0 ≤ r*r → r*r < m →
      ∃ q : ℕ, r*r < q*q ∧
        B.testBit ((L.drop 13).foldr (fun x t => if x ≤ t then t-x else t) (q*q-r*r)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305884_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a305884_R1_H2_R1_H1_R1.H2
  dsimp only
  intro n hn hlt
  by_cases h20 : n = 20
  · subst n
    exact h1
  by_cases h21 : n = 21
  · subst n
    exact h2
  by_cases h22 : n = 22
  · subst n
    exact h3
  · exact h4 n (by omega) hlt

end OMA.R_oeis_a305884_R1_H2_R1_H1_R1_H2_R1
