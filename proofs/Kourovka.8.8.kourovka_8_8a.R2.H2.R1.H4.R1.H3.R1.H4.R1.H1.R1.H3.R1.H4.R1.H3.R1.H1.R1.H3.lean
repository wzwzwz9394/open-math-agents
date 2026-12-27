import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! The planar incidence estimate for the total number of residual sides. -/

-- Credit: @bigdegenenergy

open private Incidence.edges Incidence.regions Incidence.shortRegions Incidence.few_sections
  Incidence.vertex_bound Incidence.euler_bound Incidence.short_region_bound
  Incidence.region_degree Incidence.gap_bound Incidence.connector_bound Incidence.cut_bound
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1 (residual_polygon_sides)

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro n sides hn h
  have heuler := Incidence.euler_bound h
  have hshort := Incidence.short_region_bound h
  have hdegree := Incidence.region_degree h
  have hgaps := Incidence.gap_bound h
  have hconnectors := Incidence.connector_bound h
  refine residual_polygon_sides (edges := Incidence.edges h + Incidence.shortRegions h)
    (regions := Incidence.regions h)
    hn (Incidence.few_sections h) (Incidence.vertex_bound h) ?_ ?_ ?_ ?_ (Incidence.cut_bound h)
  all_goals omega

