import OMAStatements.S_arxiv_2304_10344
import Mathlib

-- Shortening: @abbiy-bemo
open OMA.S_arxiv_2304_10344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10344.main := by
  intro σ α hσ hα b h0 hm hr
  have hγ : 0 < σ ^ 2 / (2 * α) := by positivity
  have hd : ∀ p ∈ probabilities, 0 < p / (1 - p) := fun p hp => div_pos hp.1 (by linarith [hp.2])
  have hl : ∀ p ∈ probabilities, 0 < (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p := fun p hp =>
    div_pos (Real.rpow_pos_of_pos (hd p hp) _) (h0 p hp)
  refine ⟨fun p hp q hq hpq => Real.log_lt_log (hl p hp) (div_lt_div₀ (Real.rpow_lt_rpow (hd p hp).le
    (by rw [div_lt_div_iff₀ (by linarith [hp.2]) (by linarith [hq.2])]; nlinarith) hγ)
    (hm hp hq hpq.le) (Real.rpow_pos_of_pos (hd q hq) _).le (h0 q hq)), fun p hp => ?_⟩
  exact ((((continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hp.2.ne')).rpow_const
    (.inl (hd p hp).ne')).continuousWithinAt.div (hr p hp) (h0 p hp).ne').log (hl p hp).ne')
