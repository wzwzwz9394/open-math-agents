import OMAReductions.R_oeis_a055180_R1_H2_R1

-- Credit: @thematthewdunlop-cpu

open OMA.S_oeis_a055180 Finset
namespace ReportWeight

-- Credit: @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44d8a2b9aea7b78f8bc35a7f6a6483af73168c89/reductions/oeis-a055180.R3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L27 (via LTS Wiki)
private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L29-L42 (via LTS Wiki)
private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.eraseDups.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.eraseDups.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_eraseDups]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]


/-- One old label counts towards the new support and costs no weight.
If a label is new, the first report at it costs one. -/
private lemma pay {m c d r : ℕ} (hm : 1 < m) (hd : 0 < d)
    (eq : d = c + (if 0 < c then 1 else 0) + r) :
    (1:ℝ) + (1/2 : ℝ)^(m-1) * (if c < m ∧ m < d then 1 else 0) ≤
      (if 0 < c then 1 else 0) + r * (1/2:ℝ)^c := by
  by_cases hc : 0 < c
  · rw [if_pos hc] at eq ⊢
    apply add_le_add_right
    split
    · rename_i h
      rw [mul_one]
      have h₁ : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show c ≤ m-1 by omega)).trans
        (le_mul_of_one_le_left (by positivity) h₁)
    · rw [mul_zero]
      positivity
  · rw [if_neg hc] at eq ⊢
    have he : c=0 := by omega
    subst c
    rw [pow_zero,mul_one,zero_add]
    split
    · rename_i h
      rw [mul_one]
      have h₁ : (2:ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
      linarith only [h₁,pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := m-1)]
    · rw [mul_zero, add_zero]
      exact_mod_cast (by omega : 1 ≤ r)

end ReportWeight

open ReportWeight

theorem OMA.solution : OMA.R_oeis_a055180_R1_H2_R1.H1 := by
  intro t m hm
  let S := (stage t).toFinset
  let V := (stage (t+1)).toFinset
  let c := (stage t).count
  let d := (stage (t+1)).count
  let r := fun y => (S.filter fun x => c x = y).card
  let w := fun y => (1/2:ℝ)^(c y)
  let jump := fun y => c y < m ∧ m < d y
  have hv (y : ℕ) : y ∈ V ↔ 0 < d y := by
    simp [V,d,List.count_pos_iff]
  have prev : (V.filter fun y => 0 < c y) = S := by
    ext y
    rw [mem_filter]
    have h : 0 < c y ↔ y ∈ S := by simp [c,S,List.count_pos_iff]
    rw [h]
    exact and_iff_right_of_imp (fun hy =>
      OMA.R_oeis_a055180_R1_H2_R1.support_mono (Nat.le_succ t) hy)
  have maps : ∀ x ∈ S, c x ∈ V := by
    intro x hx
    exact List.mem_toFinset.mpr (OMA.R_oeis_a055180_R1.count_occurs t x (c x)
      (List.count_pos_iff.mpr (List.mem_toFinset.mp hx)) rfl)
  have regroup : ∑ y ∈ V, (r y : ℝ) * w y = ∑ x ∈ S, w (c x) := by
    simpa only [sum_const,nsmul_eq_mul,r] using sum_fiberwise_of_maps_to' maps w
  have point (y : ℕ) (hy : y ∈ V) :
      (1:ℝ) + (1/2 : ℝ)^(m-1) * (if jump y then 1 else 0) ≤
        (if 0 < c y then 1 else 0) + (r y:ℝ)*w y := by
    apply pay hm ((hv y).mp hy)
    dsimp only [c,r,S,d]
    simp only [stage_count,report_count,List.count_pos_iff]
  have h := Finset.sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← mul_sum,sum_boole,sum_boole,prev,regroup] at h
  exact h
