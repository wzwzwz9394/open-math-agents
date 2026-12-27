import OMAReductions.R_oeis_a174162_R1

-- Step oeis-a174162.R1.H1: every term a(n) for n >= 1 is prime and the sequence is injective.

section

open OMA.S_oeis_a174162

private lemma one_le_list_prod (l : List ℕ) (hl : ∀ x ∈ l, x.Prime) : 1 ≤ l.prod := by
  induction l with
  | nil =>
    rw [List.prod_nil]
  | cons x xs ih =>
    rw [List.prod_cons]
    have hx : 0 < x := (hl x List.mem_cons_self).pos
    have hxs : 1 ≤ xs.prod := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hmul : 0 < x * xs.prod := Nat.mul_pos hx (by omega)
    omega

private lemma next_spec {l : List ℕ} (hne : l ≠ []) (hl : ∀ x ∈ l, x.Prime) :
    (next l).Prime ∧ next l ∉ l := by
  have hhead_mem : l.headD 0 ∈ l := by
    cases l with
    | nil => exact absurd rfl hne
    | cons x xs =>
      rw [List.headD_cons]
      exact List.mem_cons_self
  have hhead_prime : (l.headD 0).Prime := hl _ hhead_mem
  have hhead_ge2 : 2 ≤ l.headD 0 := hhead_prime.two_le
  have hprod_ge1 : 1 ≤ l.prod := one_le_list_prod l hl
  have hN_ne1 : 2 * l.prod * l.headD 0 + 1 ≠ 1 := by
    have h1 : 0 < 2 * l.prod := Nat.mul_pos (by omega) (by omega)
    have h2 : 0 < 2 * l.prod * l.headD 0 := Nat.mul_pos h1 (by omega)
    omega
  let p : ℕ := (2 * l.prod * l.headD 0 + 1).minFac
  have hp_prime : p.Prime := Nat.minFac_prime hN_ne1
  have hp_dvd : p ∣ 2 * l.prod * l.headD 0 + 1 := Nat.minFac_dvd _
  have hp_not_mem : p ∉ l := by
    intro hmem
    have hpk : p ∣ l.prod := List.dvd_prod hmem
    have hp2k : p ∣ 2 * l.prod := dvd_mul_of_dvd_right hpk 2
    have hp2kh : p ∣ 2 * l.prod * l.headD 0 := dvd_mul_of_dvd_left hp2k (l.headD 0)
    have hp1 : p ∣ 1 := (Nat.dvd_add_iff_right hp2kh).mpr hp_dvd
    exact hp_prime.not_dvd_one hp1
  have hSk : ({k : ℕ | 1 ≤ k ∧ ∃ q : ℕ, q.Prime ∧ q ∣ 2 * k * l.headD 0 + 1 ∧ q ∉ l}).Nonempty :=
    ⟨l.prod, hprod_ge1, p, hp_prime, hp_dvd, hp_not_mem⟩
  have hkmin : 1 ≤ kmin l ∧ ∃ q : ℕ, q.Prime ∧ q ∣ 2 * kmin l * l.headD 0 + 1 ∧ q ∉ l :=
    Nat.sInf_mem hSk
  obtain ⟨_, q, hq_prime, hq_dvd, hq_not_mem⟩ := hkmin
  have hSp : ({r : ℕ | r.Prime ∧ r ∣ 2 * kmin l * l.headD 0 + 1 ∧ r ∉ l}).Nonempty :=
    ⟨q, hq_prime, hq_dvd, hq_not_mem⟩
  have hnext : (next l).Prime ∧ next l ∣ 2 * kmin l * l.headD 0 + 1 ∧ next l ∉ l :=
    Nat.sInf_mem hSp
  exact ⟨hnext.1, hnext.2.2⟩

private lemma terms_props (m : ℕ) : terms m ≠ [] ∧ ∀ x ∈ terms m, x.Prime := by
  induction m with
  | zero =>
    simp only [terms]
    refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    rw [hx]
    exact Nat.prime_two
  | succ m ih =>
    have hnext := next_spec ih.1 ih.2
    simp only [terms]
    refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxm
    · exact hnext.1
    · exact ih.2 x hxm

private lemma headD_terms_mem (m : ℕ) : (terms m).headD 0 ∈ terms m := by
  cases h : terms m with
  | nil => exact absurd h (terms_props m).1
  | cons x xs =>
    rw [List.headD_cons]
    exact List.mem_cons_self

private lemma mem_terms_of_le {i : ℕ} {x : ℕ} (hx : x ∈ terms i) :
    ∀ {j : ℕ}, i ≤ j → x ∈ terms j := by
  intro j
  induction j with
  | zero =>
    intro hij
    have hi : i = 0 := by omega
    subst hi
    exact hx
  | succ j ih =>
    intro hij
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · simp only [terms]
      exact List.mem_cons_of_mem _ (ih (by omega))
    · exact hx

private lemma a_ne_of_lt {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) : a u ≠ a v := by
  have hmem : a u ∈ terms (v - 2) := mem_terms_of_le (headD_terms_mem (u - 1)) (by omega)
  have hav : a v = next (terms (v - 2)) := by
    have hsub : v - 1 = (v - 2) + 1 := by omega
    unfold a
    rw [hsub]
    simp only [terms, List.headD_cons]
  have hnot : next (terms (v - 2)) ∉ terms (v - 2) :=
    (next_spec (terms_props (v - 2)).1 (terms_props (v - 2)).2).2
  intro heq
  rw [heq, hav] at hmem
  exact hnot hmem

end

theorem OMA.solution : OMA.R_oeis_a174162_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n _
    exact (terms_props (n - 1)).2 _ (headD_terms_mem (n - 1))
  · intro n₁ hn₁ n₂ hn₂ heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact absurd heq (a_ne_of_lt hn₁ hlt)
    · rfl
    · exact absurd heq.symm (a_ne_of_lt hn₂ hgt)
