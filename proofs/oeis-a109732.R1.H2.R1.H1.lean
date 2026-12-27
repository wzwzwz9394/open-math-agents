import OMAReductions.R_oeis_a109732_R1_H2_R1

private abbrev f (x : ℕ) := if Even x then x / 2 else 3 * x - 1

private theorem pos_step {x : ℕ} (hx : 0 < x) : 0 < f x := by
  by_cases he : Even x
  · simp only [f, if_pos he]
    obtain ⟨r, hr⟩ := he
    omega
  · simp only [f, if_neg he]
    omega

private theorem pos_iter {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < f^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact pos_step ih

private theorem not3_step {x : ℕ} (hx : ¬ 3 ∣ x) : ¬ 3 ∣ f x := by
  by_cases he : Even x
  · simp only [f, if_pos he]
    obtain ⟨r, hr⟩ := he
    omega
  · simp only [f, if_neg he]
    omega

private theorem not3_iter {x : ℕ} (hx : ¬ 3 ∣ x) (t : ℕ) : ¬ 3 ∣ f^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact not3_step ih

theorem OMA.solution : OMA.R_oeis_a109732_R1_H2_R1.H1 := by
  classical
  intro n k hn hk hcyc
  have hex : ∃ m : ℕ, ∃ t : ℕ, f^[t] n = m := ⟨n, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  have hm : 0 < m := by
    change 0 < Nat.find hex
    rw [← ht]
    exact pos_iter hn t
  have hmc : f^[k] m = m := by
    change f^[k] (Nat.find hex) = Nat.find hex
    rw [← ht, ← Function.iterate_add_apply, Nat.add_comm k t,
      Function.iterate_add_apply, hcyc]
  have hmin (j : ℕ) : m ≤ f^[j] m := by
    apply Nat.find_min' hex
    exact ⟨j + t, by rw [Function.iterate_add_apply, ht]⟩
  have hodd : ¬ Even m := by
    intro he
    have hh := hmin 1
    change m ≤ f m at hh
    simp only [f, if_pos he] at hh
    obtain ⟨r, hr⟩ := he
    omega
  have hmod : m % 4 = 1 := by
    have hm2 : m % 2 ≠ 0 := by
      intro hh
      exact hodd ⟨m / 2, by omega⟩
    by_contra hne
    have hm3 : m % 4 = 3 := by omega
    have he1 : Even (3 * m - 1) := ⟨(3 * m - 1) / 2, by omega⟩
    have he2 : Even ((3 * m - 1) / 2) := ⟨(3 * m - 1) / 4, by omega⟩
    have hlt : f^[3] m < m := by
      change f (f (f m)) < m
      have h1 : f m = 3 * m - 1 := by simp only [f, if_neg hodd]
      have h2 : f (3 * m - 1) = (3 * m - 1) / 2 := by simp only [f, if_pos he1]
      have h3 : f ((3 * m - 1) / 2) = ((3 * m - 1) / 2) / 2 := by
        simp only [f, if_pos he2]
      rw [h1, h2, h3]
      omega
    have := hmin 3
    omega
  have hnd : ¬ 3 ∣ m := by
    intro hd
    have hf : ¬ 3 ∣ f m := by
      simp only [f, if_neg hodd]
      omega
    have hc : f^[(k - 1)] (f m) = m := by
      rw [← Function.iterate_succ_apply]
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hmc
    have := not3_iter hf (k - 1)
    rw [hc] at this
    exact this hd
  exact ⟨m, t, hm, ht, hmc, hmin, hmod, hnd⟩

