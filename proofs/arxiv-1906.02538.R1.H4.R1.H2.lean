-- Credit: @longvvy
import OMAReductions.R_arxiv_1906_02538_R1_H4_R1

theorem OMA.solution : OMA.R_arxiv_1906_02538_R1_H4_R1.H2 := by
  intro p l a b c hp hmem _
  have hall : OMA.S_arxiv_1906_02538.table.all (fun t => decide (t.1 ≤ 300)) = true := by decide
  have hle : p ≤ 300 := of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  omega
