import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1

private def Check (k q : ℕ) : Prop :=
  let p := (260^2-1)/(q*k^2)
  let e := 260^2-p*q*k^2
  let u := p*(260+k*q)
  let v := q*(260+k*p)
  let X := u/e
  let Y := v/e
  let s := 130*X
  let n := 260*k*X*Y-1
  let R := (s^2-n).sqrt
  q < p → u%e=0 → v%e=0 → X.Coprime Y → p ≤ k*Y →
    2 ≤ k*(X-Y) → R^2+n=s^2 → False

private instance (k q : ℕ) : Decidable (Check k q) := by
  unfold Check
  dsimp only
  infer_instance

private theorem use_check {k start len q : ℕ}
    (h : ∀ i : Fin len, Check k (start+i.val))
    (hlo : start ≤ q) (hhi : q < start+len) : Check k q := by
  let i : Fin len := ⟨q-start,by omega⟩
  have he : start+i.val=q := by dsimp [i]; omega
  exact he ▸ h i

private theorem check_1_4 : ∀ i : Fin 32, Check 1 (4+i.val) := by
  decide +kernel

private theorem check_1_36 : ∀ i : Fin 32, Check 1 (36+i.val) := by
  decide +kernel

private theorem check_1_68 : ∀ i : Fin 32, Check 1 (68+i.val) := by
  decide +kernel

private theorem check_1_100 : ∀ i : Fin 32, Check 1 (100+i.val) := by
  decide +kernel

private theorem check_1_132 : ∀ i : Fin 32, Check 1 (132+i.val) := by
  decide +kernel

private theorem check_1_164 : ∀ i : Fin 32, Check 1 (164+i.val) := by
  decide +kernel

private theorem check_1_196 : ∀ i : Fin 32, Check 1 (196+i.val) := by
  decide +kernel

private theorem check_1_228 : ∀ i : Fin 32, Check 1 (228+i.val) := by
  decide +kernel

private theorem check_3_4 : ∀ i : Fin 32, Check 3 (4+i.val) := by
  decide +kernel

private theorem check_3_36 : ∀ i : Fin 32, Check 3 (36+i.val) := by
  decide +kernel

private theorem check_3_68 : ∀ i : Fin 19, Check 3 (68+i.val) := by
  decide +kernel

private theorem check_5_4 : ∀ i : Fin 32, Check 5 (4+i.val) := by
  decide +kernel

private theorem check_5_36 : ∀ i : Fin 16, Check 5 (36+i.val) := by
  decide +kernel

private theorem check_7_4 : ∀ i : Fin 32, Check 7 (4+i.val) := by
  decide +kernel

private theorem check_7_36 : ∀ i : Fin 2, Check 7 (36+i.val) := by
  decide +kernel

private theorem check_9_4 : ∀ i : Fin 25, Check 9 (4+i.val) := by
  decide +kernel

private theorem check_11_4 : ∀ i : Fin 20, Check 11 (4+i.val) := by
  decide +kernel

private theorem check_13_4 : ∀ i : Fin 16, Check 13 (4+i.val) := by
  decide +kernel

private theorem check_15_4 : ∀ i : Fin 14, Check 15 (4+i.val) := by
  decide +kernel

private theorem check_17_4 : ∀ i : Fin 12, Check 17 (4+i.val) := by
  decide +kernel

private theorem check_19_4 : ∀ i : Fin 10, Check 19 (4+i.val) := by
  decide +kernel

private theorem check_21_4 : ∀ i : Fin 9, Check 21 (4+i.val) := by
  decide +kernel

private theorem check_23_4 : ∀ i : Fin 8, Check 23 (4+i.val) := by
  decide +kernel

private theorem check_25_4 : ∀ i : Fin 7, Check 25 (4+i.val) := by
  decide +kernel

private theorem check_27_4 : ∀ i : Fin 6, Check 27 (4+i.val) := by
  decide +kernel

private theorem check_29_4 : ∀ i : Fin 5, Check 29 (4+i.val) := by
  decide +kernel

private theorem check_31_4 : ∀ i : Fin 5, Check 31 (4+i.val) := by
  decide +kernel

private theorem check_33_4 : ∀ i : Fin 4, Check 33 (4+i.val) := by
  decide +kernel

private theorem check_35_4 : ∀ i : Fin 4, Check 35 (4+i.val) := by
  decide +kernel

private theorem check_37_4 : ∀ i : Fin 4, Check 37 (4+i.val) := by
  decide +kernel

private theorem check_39_4 : ∀ i : Fin 3, Check 39 (4+i.val) := by
  decide +kernel

private theorem check_41_4 : ∀ i : Fin 3, Check 41 (4+i.val) := by
  decide +kernel

private theorem check_43_4 : ∀ i : Fin 3, Check 43 (4+i.val) := by
  decide +kernel

private theorem check_45_4 : ∀ i : Fin 2, Check 45 (4+i.val) := by
  decide +kernel

private theorem check_47_4 : ∀ i : Fin 2, Check 47 (4+i.val) := by
  decide +kernel

private theorem check_49_4 : ∀ i : Fin 2, Check 49 (4+i.val) := by
  decide +kernel

private theorem check_51_4 : ∀ i : Fin 2, Check 51 (4+i.val) := by
  decide +kernel

private theorem check_53_4 : ∀ i : Fin 1, Check 53 (4+i.val) := by
  decide +kernel

private theorem check_55_4 : ∀ i : Fin 1, Check 55 (4+i.val) := by
  decide +kernel

private theorem check_57_4 : ∀ i : Fin 1, Check 57 (4+i.val) := by
  decide +kernel

private theorem check_59_4 : ∀ i : Fin 1, Check 59 (4+i.val) := by
  decide +kernel

private theorem check_61_4 : ∀ i : Fin 1, Check 61 (4+i.val) := by
  decide +kernel

private theorem check_63_4 : ∀ i : Fin 1, Check 63 (4+i.val) := by
  decide +kernel

private theorem grid (k q : ℕ) (hk : k%2=1) (hq : 4 ≤ q) (h : k*q < 260) :
    Check k q := by
  have hkpos : 1 ≤ k := by omega
  have hfour := Nat.mul_le_mul_left k hq
  rw [mul_comm k 4] at hfour
  have hkmax : k ≤ 64 := by omega
  interval_cases k <;> norm_num at hk
  · by_cases ht : q < 36
    · exact use_check check_1_4 (by omega) (by omega)
    · by_cases ht : q < 68
      · exact use_check check_1_36 (by omega) (by omega)
      · by_cases ht : q < 100
        · exact use_check check_1_68 (by omega) (by omega)
        · by_cases ht : q < 132
          · exact use_check check_1_100 (by omega) (by omega)
          · by_cases ht : q < 164
            · exact use_check check_1_132 (by omega) (by omega)
            · by_cases ht : q < 196
              · exact use_check check_1_164 (by omega) (by omega)
              · by_cases ht : q < 228
                · exact use_check check_1_196 (by omega) (by omega)
                · exact use_check check_1_228 (by omega) (by omega)
  · by_cases ht : q < 36
    · exact use_check check_3_4 (by omega) (by omega)
    · by_cases ht : q < 68
      · exact use_check check_3_36 (by omega) (by omega)
      · exact use_check check_3_68 (by omega) (by omega)
  · by_cases ht : q < 36
    · exact use_check check_5_4 (by omega) (by omega)
    · exact use_check check_5_36 (by omega) (by omega)
  · by_cases ht : q < 36
    · exact use_check check_7_4 (by omega) (by omega)
    · exact use_check check_7_36 (by omega) (by omega)
  · exact use_check check_9_4 (by omega) (by omega)
  · exact use_check check_11_4 (by omega) (by omega)
  · exact use_check check_13_4 (by omega) (by omega)
  · exact use_check check_15_4 (by omega) (by omega)
  · exact use_check check_17_4 (by omega) (by omega)
  · exact use_check check_19_4 (by omega) (by omega)
  · exact use_check check_21_4 (by omega) (by omega)
  · exact use_check check_23_4 (by omega) (by omega)
  · exact use_check check_25_4 (by omega) (by omega)
  · exact use_check check_27_4 (by omega) (by omega)
  · exact use_check check_29_4 (by omega) (by omega)
  · exact use_check check_31_4 (by omega) (by omega)
  · exact use_check check_33_4 (by omega) (by omega)
  · exact use_check check_35_4 (by omega) (by omega)
  · exact use_check check_37_4 (by omega) (by omega)
  · exact use_check check_39_4 (by omega) (by omega)
  · exact use_check check_41_4 (by omega) (by omega)
  · exact use_check check_43_4 (by omega) (by omega)
  · exact use_check check_45_4 (by omega) (by omega)
  · exact use_check check_47_4 (by omega) (by omega)
  · exact use_check check_49_4 (by omega) (by omega)
  · exact use_check check_51_4 (by omega) (by omega)
  · exact use_check check_53_4 (by omega) (by omega)
  · exact use_check check_55_4 (by omega) (by omega)
  · exact use_check check_57_4 (by omega) (by omega)
  · exact use_check check_59_4 (by omega) (by omega)
  · exact use_check check_61_4 (by omega) (by omega)
  · exact use_check check_63_4 (by omega) (by omega)

theorem finite_proof : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro k q hk hq hbound
  dsimp only
  intro hp _ hC
  obtain ⟨_,_,hu,hv,hcop,hpr,hgap,hR,_,_⟩ := hC
  exact grid k q hk hq hbound hp hu hv hcop hpr hgap hR

end OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1.finite_proof
