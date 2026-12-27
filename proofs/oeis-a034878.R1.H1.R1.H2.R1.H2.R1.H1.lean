import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1

-- Credit: @damred
set_option maxHeartbeats 1000000 in
-- The intervals [p,p+13] for the following primes cover [20,300].
private theorem recent (k : ℕ) (hl : 20 ≤ k) (hu : k ≤ 300) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ k ≤ p + 13 := by
  by_cases h19 : k ≤ 32
  · exact ⟨19, by decide +kernel, by omega, h19⟩
  by_cases h31 : k ≤ 44
  · exact ⟨31, by decide +kernel, by omega, h31⟩
  by_cases h43 : k ≤ 56
  · exact ⟨43, by decide +kernel, by omega, h43⟩
  by_cases h53 : k ≤ 66
  · exact ⟨53, by decide +kernel, by omega, h53⟩
  by_cases h67 : k ≤ 80
  · exact ⟨67, by decide +kernel, by omega, h67⟩
  by_cases h79 : k ≤ 92
  · exact ⟨79, by decide +kernel, by omega, h79⟩
  by_cases h89 : k ≤ 102
  · exact ⟨89, by decide +kernel, by omega, h89⟩
  by_cases h103 : k ≤ 116
  · exact ⟨103, by decide +kernel, by omega, h103⟩
  by_cases h113 : k ≤ 126
  · exact ⟨113, by decide +kernel, by omega, h113⟩
  by_cases h127 : k ≤ 140
  · exact ⟨127, by decide +kernel, by omega, h127⟩
  by_cases h139 : k ≤ 152
  · exact ⟨139, by decide +kernel, by omega, h139⟩
  by_cases h151 : k ≤ 164
  · exact ⟨151, by decide +kernel, by omega, h151⟩
  by_cases h163 : k ≤ 176
  · exact ⟨163, by decide +kernel, by omega, h163⟩
  by_cases h173 : k ≤ 186
  · exact ⟨173, by decide +kernel, by omega, h173⟩
  by_cases h181 : k ≤ 194
  · exact ⟨181, by decide +kernel, by omega, h181⟩
  by_cases h193 : k ≤ 206
  · exact ⟨193, by decide +kernel, by omega, h193⟩
  by_cases h199 : k ≤ 212
  · exact ⟨199, by decide +kernel, by omega, h199⟩
  by_cases h211 : k ≤ 224
  · exact ⟨211, by decide +kernel, by omega, h211⟩
  by_cases h223 : k ≤ 236
  · exact ⟨223, by decide +kernel, by omega, h223⟩
  by_cases h233 : k ≤ 246
  · exact ⟨233, by decide +kernel, by omega, h233⟩
  by_cases h241 : k ≤ 254
  · exact ⟨241, by decide +kernel, by omega, h241⟩
  by_cases h251 : k ≤ 264
  · exact ⟨251, by decide +kernel, by omega, h251⟩
  by_cases h263 : k ≤ 276
  · exact ⟨263, by decide +kernel, by omega, h263⟩
  by_cases h277 : k ≤ 290
  · exact ⟨277, by decide +kernel, by omega, h277⟩
  by_cases h283 : k ≤ 296
  · exact ⟨283, by decide +kernel, by omega, h283⟩
  exact ⟨293, by decide +kernel, by omega, by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem window : ∀ i : Fin 301, 20 ≤ i.val →
    ¬ Nat.factorial 20 ∣ i.val.descFactorial 13 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k d p m h300 hk _ _ _ gap _ hp hd _ hpm _ hprod
  have hpk := Nat.le_of_dvd (by omega : 0 < k-1) hd
  obtain ⟨q,hq,hqk,hkq⟩ := recent k (by omega) h300
  have hbad : ¬ Nat.factorial 20 ∣ k.descFactorial 13 :=
    window ⟨k, by omega⟩ (by change 20 ≤ k; omega)
  have h13 : d ≤ 13 := by
    apply Nat.le_of_not_gt
    intro h
    exact gap q (by omega) hqk hq
  obtain ⟨l,hl⟩ := hprod
  have hm : Nat.factorial 20 ∣ k.descFactorial d := by
    rw [hl]
    exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (by omega)) _
  rw [← Nat.descFactorial_mul_descFactorial h13] at hbad
  exact (hbad (dvd_mul_of_dvd_right hm _)).elim
