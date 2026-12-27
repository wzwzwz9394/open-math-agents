import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2

/-!
Adapted under Apache License 2.0 from OpenAI, "Heilbronn's triangle problem" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/Geometry/HeilbronnTriangle, license Apache-2.0.
Statement wp-improving-lower-and-upper-bounds-for-the-heilbronn-triangle-problem credited to @whiteblueman;
reduction R1 credited to @queelius (Alexander Richard Towell).
This closed atomic reduction tree packages the 195-module (1.01 MB) formal proof of
Heilbronn's power-law lower bound together with a Bertrand-postulate interpolation bridge
for all sufficiently large n into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/


theorem OMA.solution : OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2.H1 := by
  intro p k C d d' hp
  have hindex := (d.row_lattice_index hp.ne_zero).symm.trans
    (d'.row_lattice_index hp.ne_zero)
  rw [d.b_unique d' hp] at hindex
  exact Nat.pow_right_injective hp.two_le
    (Nat.mul_left_cancel (pow_pos hp.pos _) hindex)
