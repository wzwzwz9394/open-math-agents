import OMAReductions.R_oeis_a048820_R1

open Set OMA.S_oeis_a048820 in
theorem OMA.solution : OMA.R_oeis_a048820_R1.H1 := by
  rintro f ⟨hc, -, h1, hs, hd⟩
  have q (x z : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (e : x / (1 + x) = z) : f z = f x / 2 := e ▸ hd x hx
  have s (x z : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (e : 1 - x = z) : f z = 1 - f x := e ▸ hs x hx
  have a := q 1 (1 / 2) (by norm_num) (by norm_num)
  have b := q (1 / 2) (1 / 3) (by norm_num) (by norm_num)
  have c := s (1 / 3) (2 / 3) (by norm_num) (by norm_num)
  have d := q (2 / 3) (2 / 5) (by norm_num) (by norm_num)
  have e := q (2 / 5) (2 / 7) (by norm_num) (by norm_num)
  have g := s (2 / 7) (5 / 7) (by norm_num) (by norm_num)
  have i := q (5 / 7) (5 / 12) (by norm_num) (by norm_num)
  have j := q (1 / 3) (1 / 4) (by norm_num) (by norm_num)
  have k := s (1 / 4) (3 / 4) (by norm_num) (by norm_num)
  have l := q (3 / 4) (3 / 7) (by norm_num) (by norm_num)
  obtain ⟨x, hx, h⟩ := intermediate_value_Ioo (f := fun x => f x - x) (by norm_num : (5 / 12 : ℝ) ≤ 3 / 7)
    ((hc.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub continuousOn_id)
    (show (0 : ℝ) ∈ Ioo (f (5 / 12) - 5 / 12) (f (3 / 7) - 3 / 7) from ⟨by linarith, by linarith⟩)
  exact ⟨x, hx, by linarith⟩
