import OMAReductions.R_oeis_a162417_R1_H2_R1
import Mathlib

private lemma bracket_gap (n p q p₀ q₀ : ℕ)
    (hp₀ : p₀.Prime) (hq₀ : q₀.Prime) (hlt : p₀ < n ^ 2) (hge : n ^ 2 ≤ q₀)
    (hgap : q₀ - p₀ < 2 * n)
    (hp : IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p)
    (hq : IsLeast {r : ℕ | r.Prime ∧ p < r} q) :
    q - p < 2 * n := by
  have hp₀_le_p : p₀ ≤ p := hp.2 ⟨hp₀, hlt⟩
  have hp_lt_q₀ : p < q₀ := lt_of_lt_of_le hp.1.2 hge
  have hq_le_q₀ : q ≤ q₀ := hq.2 ⟨hq₀, hp_lt_q₀⟩
  omega

theorem OMA.solution : OMA.R_oeis_a162417_R1_H2_R1.H1 := by
  refine ⟨?_, bracket_gap⟩
  intro n p q hgt hle hp hq
  rcases (by omega : n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 ∨ n = 110 ∨ n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bracket_gap 101 p q 10193 10211 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 102 p q 10399 10427 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 103 p q 10607 10613 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 104 p q 10799 10831 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 105 p q 11003 11027 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 106 p q 11213 11239 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 107 p q 11447 11467 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 108 p q 11657 11677 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 109 p q 11867 11887 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 110 p q 12097 12101 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 111 p q 12301 12323 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 112 p q 12541 12547 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 113 p q 12763 12781 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 114 p q 12983 13001 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
  · exact bracket_gap 115 p q 13219 13229 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hp hq
