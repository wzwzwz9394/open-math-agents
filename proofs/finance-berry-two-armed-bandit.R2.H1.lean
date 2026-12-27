import OMAReductions.R_finance_berry_two_armed_bandit_R2

-- Step finance-berry-two-armed-bandit.R2.H1: hypothesis H1 of reduction finance-berry-two-armed-bandit.R2
-- Credit: @shiahn112
-- The merged reduction already proves this hypothesis as `OMA.R_finance_berry_two_armed_bandit_R2.bounded_case`; this file closes the step with it.

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R2.H1 :=
  OMA.R_finance_berry_two_armed_bandit_R2.bounded_case
