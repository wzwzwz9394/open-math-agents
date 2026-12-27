-- Credit: @pRizz; @marcusbuffett; @jagong-cmu
-- Source: https://oeis.org/A002426

import OMAReductions.R_OeisA2426_conjecture_R1_H2_R4_H2_R1

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R4_H2_R1.H1 := by
  intro n hn hc hd hp he
  subst n
  simpa only [OeisA2426.a_4] using (show ¬ 19 ≡ 1 [MOD 4^2] by decide)
