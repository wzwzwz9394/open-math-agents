import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H2_R1

-- Step: the window is empty. For m = 3 we have N = 2 ^ 7 = 128, so 4 < j and 2 j < 128 give
-- 5 ≤ j ≤ 63. The prime 127 divides neither 27, nor j, nor 128 - j (which lies in [65, 123]),
-- so 127 ∤ 27 j (128 - j); the kernel checks this for every j < 64.

namespace OMA.Sol699m3

theorem no_div : ∀ j < 64, 4 < j → ¬ 127 ∣ 27 * j * (128 - j) := by
  decide +kernel

end OMA.Sol699m3

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro m j _ hj h1 _ hdvd _ hm
  subst hm
  exfalso
  have h1' : 2 * j < 128 := h1
  have hd : 127 ∣ 27 * j * (128 - j) := hdvd
  exact OMA.Sol699m3.no_div j (by omega) hj hd
