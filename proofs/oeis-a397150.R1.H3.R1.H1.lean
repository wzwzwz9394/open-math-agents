import OMAReductions.R_oeis_a397150_R1_H3_R1

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a397150_R1_H3_R1.H1 := by
  intro F k c hk hF h0 hlo hhi
  -- Locate the row containing n by its first strictly larger right endpoint.
  have ex (n : ℕ) : ∃ r : ℕ, n < k (r + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hk.id_le _)⟩
  let row (n : ℕ) := Nat.find (ex n)
  have right (n : ℕ) : n < k (row n + 1) := Nat.find_spec (ex n)
  have left (n : ℕ) (hn : k 0 ≤ n) : k (row n) ≤ n := by
    cases e : row n with
    | zero => exact hn
    | succ r =>
      exact le_of_not_gt (Nat.find_min (ex n) (show r < row n by omega))
  have hr : Tendsto row atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [eventually_ge_atTop (k r)] with n hn
    exact Nat.le_of_lt_succ (hk.lt_iff_lt.mp (hn.trans_lt (right n)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlo.comp hr) (hhi.comp hr) ?_ ?_
  · filter_upwards [eventually_ge_atTop (k 0), eventually_ge_atTop 1] with n hn hp
    exact div_le_div₀ (h0 n) (hF (left n hn)) (by positivity)
      (Nat.cast_le.mpr (right n).le)
  · filter_upwards [eventually_ge_atTop (k 0), hr.eventually (eventually_ge_atTop 1)]
      with n hn hp
    have hkpos : 0 < k (row n) := hp.trans (hk.id_le _)
    exact div_le_div₀ (h0 _) (hF (right n).le) (by positivity)
      (Nat.cast_le.mpr (left n hn))
