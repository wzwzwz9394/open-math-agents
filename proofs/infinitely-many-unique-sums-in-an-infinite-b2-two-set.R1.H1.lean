import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1

/-!
# Short relation on each singleton ray in a B₂[2] set

Proof of `infinitely-many-unique-sums-in-an-infinite-b2-two-set.R1.H1`.

Suppose `0 ∈ A`, `∀ n, r A n ≤ 2`, `0 < e`, `r A e = 1`, and no multiple `k * e`
with `1 ≤ k ≤ 9` lies in `C = AddSubmonoid.closure {q | 0 < q ∧ r A q = 1 ∧ q ≠ e}`.
Since every element of `A` lies in `AddSubmonoid.closure (insert e S)`, each `a ∈ A`
writes as `c + m * e` with `c ∈ C`. For `1 ≤ k ≤ 9`, any representation `a + b = k * e`
with `a, b ∈ A` must have `c₁ = c₂ = 0`, hence `e ∣ a`. Passing to `B = {i | i * e ∈ A}`
gives `r B j = r A (j * e)` for `1 ≤ j ≤ 9`, with `r B 1 = 1` and `r B j ∈ {0, 2}` for
`2 ≤ j ≤ 9`. This uniquely forces `1, 2, 3, 5, 7, 9 ∈ B` and `4, 6, 8 ∉ B`. Then
`{(e, 9e), (3e, 7e), (5e, 5e)}` are three distinct representations of `10 * e` in `A`,
contradicting `r A (10 * e) ≤ 2`.
-/

open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set
open scoped Classical

private lemma b2_lower_count (A : Set ℕ) (n : ℕ) :
    r A n = ((Finset.Icc 0 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  unfold r
  refine Set.ncard_congr (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨ha, hb, hle, hsum⟩
    change a ≤ b at hle
    change a + b = n at hsum
    change a ∈ (Finset.Icc 0 (n / 2)).filter (fun i => i ∈ A ∧ n - i ∈ A)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ha, by rwa [show n - a = b by omega]⟩
  · rintro ⟨a, b⟩ ⟨x, y⟩ ⟨_, _, _, ha⟩ ⟨_, _, _, hx⟩ h
    change a + b = n at ha
    change x + y = n at hx
    change a = x at h
    exact Prod.ext h (show b = y by omega)
  · intro a ha
    obtain ⟨hm, haA, hbA⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hm
    exact ⟨(a, n - a), ⟨haA, hbA, by omega, by omega⟩, rfl⟩

private lemma b2_rep (A : Set ℕ) (h0 : 0 ∈ A) (n : ℕ) :
    r A n = ((Finset.Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card +
      if n ∈ A then 1 else 0 := by
  have hh : Finset.Icc 0 (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [b2_lower_count, hh, Finset.filter_insert]
  simp only [h0, Nat.sub_zero, true_and]
  split <;> simp

private lemma b2_split_mem {A : Set ℕ} (h0 : 0 ∈ A) {n : ℕ} (hn : n ∈ A) (hr : r A n ≠ 1) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < n ∧ b < n ∧ a + b = n := by
  rw [b2_rep A h0, if_pos hn] at hr
  have hpos : 0 < ((Finset.Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨hm, haA, hbA⟩ := Finset.mem_filter.mp ha
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  exact ⟨a, n - a, haA, hbA, by omega, by omega, by omega⟩

private lemma b2_decom {A : Set ℕ} (h0 : 0 ∈ A) (e : ℕ) {n : ℕ} (hn : n ∈ A) :
    ∃ c ∈ AddSubmonoid.closure {q : ℕ | 0 < q ∧ r A q = 1 ∧ q ≠ e}, ∃ m : ℕ, n = c + m * e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, zero_mem _, 0, by simp [hz]⟩
    by_cases hr : r A n = 1
    · by_cases heq : n = e
      · exact ⟨0, zero_mem _, 1, by simp [heq]⟩
      · exact ⟨n, AddSubmonoid.subset_closure ⟨Nat.pos_of_ne_zero hz, hr, heq⟩, 0, by simp⟩
    · obtain ⟨a, b, ha, hb, la, lb, hsum⟩ := b2_split_mem h0 hn hr
      obtain ⟨c1, hc1, m1, h1⟩ := ih a la ha
      obtain ⟨c2, hc2, m2, h2⟩ := ih b lb hb
      refine ⟨c1 + c2, add_mem hc1 hc2, m1 + m2, ?_⟩
      rw [← hsum, h1, h2]
      ring

private lemma b2_scale_eq (A : Set ℕ) {e : ℕ} (he : 0 < e) (j : ℕ)
    (hdiv : ∀ a ∈ A, ∀ b ∈ A, a + b = j * e → e ∣ a) :
    r {i : ℕ | i * e ∈ A} j = r A (j * e) := by
  rw [b2_lower_count, b2_lower_count]
  refine Finset.card_bij (fun a _ => a * e) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hm, haA, hbA⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, haA, ?_⟩
    · have h2 : (2 * a) * e ≤ j * e := Nat.mul_le_mul_right e (by omega)
      have h2' : 2 * (a * e) ≤ j * e := by linarith
      omega
    · have hsub : j * e - a * e = (j - a) * e := (Nat.sub_mul j a e).symm
      rwa [hsub]
  · intro a1 _ a2 _ h
    exact Nat.eq_of_mul_eq_mul_right he h
  · intro a ha
    obtain ⟨hm, haA, hbA⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hm
    have hsum : a + (j * e - a) = j * e := by
      have : a ≤ j * e := le_trans hle (Nat.div_le_self _ _)
      omega
    obtain ⟨i, hi⟩ := hdiv a haA (j * e - a) hbA hsum
    have hi' : a = i * e := by rw [hi, mul_comm]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_, ?_⟩, hi'.symm⟩
    · have h2 : 2 * (i * e) ≤ j * e := by rw [← hi']; omega
      have h2' : (2 * i) * e ≤ j * e := by linarith
      have h2'' : 2 * i ≤ j := Nat.le_of_mul_le_mul_right h2' he
      omega
    · change i * e ∈ A
      rwa [← hi']
    · change (j - i) * e ∈ A
      have hsub : (j - i) * e = j * e - a := by rw [hi', ← Nat.sub_mul]
      rwa [hsub]

private lemma b2_mem_of_card_one {B : Set ℕ} (h0 : 0 ∈ B) {j : ℕ}
    (_hcap : r B j ≤ 2) (hne : r B j ≠ 1)
    (hc : ((Finset.Icc 1 (j / 2)).filter (fun a => a ∈ B ∧ j - a ∈ B)).card = 1) : j ∈ B := by
  have hr := b2_rep B h0 j
  rw [hc] at hr
  by_contra hnot
  rw [if_neg hnot] at hr
  omega

private lemma b2_not_mem_of_card_ge_two {B : Set ℕ} (h0 : 0 ∈ B) {j : ℕ}
    (hcap : r B j ≤ 2)
    (hc : 2 ≤ ((Finset.Icc 1 (j / 2)).filter (fun a => a ∈ B ∧ j - a ∈ B)).card) : j ∉ B := by
  have hr := b2_rep B h0 j
  intro hmem
  rw [if_pos hmem] at hr
  omega

theorem OMA.solution :
    OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.H1 := by
  intro A h0 hcap e he hre
  by_contra hno
  push Not at hno
  set C := AddSubmonoid.closure {q : ℕ | 0 < q ∧ r A q = 1 ∧ q ≠ e}
  have hdiv : ∀ k : ℕ, 1 ≤ k → k ≤ 9 → ∀ a ∈ A, ∀ b ∈ A, a + b = k * e → e ∣ a := by
    intro k hk1 hk9 a ha b hb hsum
    obtain ⟨c1, hc1, m1, h1⟩ := b2_decom h0 e ha
    obtain ⟨c2, hc2, m2, h2⟩ := b2_decom h0 e hb
    rw [h1, h2] at hsum
    by_cases hlt : m1 + m2 < k
    · exfalso
      have hm : (m1 + m2) * e + (k - (m1 + m2)) * e = k * e := by
        rw [← add_mul, Nat.add_sub_cancel' hlt.le]
      have hadd : (m1 + m2) * e = m1 * e + m2 * e := add_mul m1 m2 e
      have hce : (k - (m1 + m2)) * e = c1 + c2 := by omega
      exact hno (k - (m1 + m2)) (by omega) (by omega) (hce ▸ add_mem hc1 hc2)
    · have hge : k * e ≤ (m1 + m2) * e := Nat.mul_le_mul_right e (by omega)
      have hadd : (m1 + m2) * e = m1 * e + m2 * e := add_mul m1 m2 e
      have hc0 : c1 = 0 := by omega
      exact ⟨m1, by rw [h1, hc0, zero_add, mul_comm]⟩
  set B : Set ℕ := {i : ℕ | i * e ∈ A}
  have hB0 : 0 ∈ B := by
    change 0 * e ∈ A
    simpa using h0
  have hreq : ∀ j : ℕ, 1 ≤ j → j ≤ 9 → r B j = r A (j * e) := fun j hj1 hj9 =>
    b2_scale_eq A he j (hdiv j hj1 hj9)
  have hBcap : ∀ j : ℕ, 1 ≤ j → j ≤ 9 → r B j ≤ 2 := fun j hj1 hj9 => by
    rw [hreq j hj1 hj9]; exact hcap (j * e)
  have hBne : ∀ j : ℕ, 2 ≤ j → j ≤ 9 → r B j ≠ 1 := fun j hj2 hj9 hr => by
    rw [hreq j (by omega) hj9] at hr
    have hpos : 0 < j * e := Nat.mul_pos (by omega) he
    have hneq : j * e ≠ e := by nlinarith
    exact hno j (by omega) hj9 (AddSubmonoid.subset_closure ⟨hpos, hr, hneq⟩)
  have h1 : 1 ∈ B := by
    have hr := b2_rep B hB0 1
    have hrb : r B 1 = 1 := by rw [hreq 1 le_rfl (by omega), one_mul, hre]
    have hemp : (Finset.Icc 1 (1 / 2)).filter (fun a => a ∈ B ∧ 1 - a ∈ B) = ∅ := by
      simp
    rw [hrb, hemp, Finset.card_empty, zero_add] at hr
    by_contra hnot
    rw [if_neg hnot] at hr
    omega
  have h2 : 2 ∈ B := by
    refine b2_mem_of_card_one hB0 (hBcap 2 (by omega) (by omega)) (hBne 2 le_rfl (by omega)) ?_
    have hf : (Finset.Icc 1 (2 / 2)).filter (fun a => a ∈ B ∧ 2 - a ∈ B) = {1} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, h1, h1⟩
    rw [hf, Finset.card_singleton]
  have h3 : 3 ∈ B := by
    refine b2_mem_of_card_one hB0 (hBcap 3 (by omega) (by omega)) (hBne 3 (by omega) (by omega)) ?_
    have hf : (Finset.Icc 1 (3 / 2)).filter (fun a => a ∈ B ∧ 3 - a ∈ B) = {1} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, h1, h2⟩
    rw [hf, Finset.card_singleton]
  have h4 : 4 ∉ B := by
    refine b2_not_mem_of_card_ge_two hB0 (hBcap 4 (by omega) (by omega)) ?_
    have hsub : ({1, 2} : Finset ℕ) ⊆
        (Finset.Icc 1 (4 / 2)).filter (fun a => a ∈ B ∧ 4 - a ∈ B) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, h3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2, h2⟩
    calc 2 = ({1, 2} : Finset ℕ).card := by decide
      _ ≤ _ := Finset.card_le_card hsub
  have h5 : 5 ∈ B := by
    refine b2_mem_of_card_one hB0 (hBcap 5 (by omega) (by omega)) (hBne 5 (by omega) (by omega)) ?_
    have hf : (Finset.Icc 1 (5 / 2)).filter (fun a => a ∈ B ∧ 5 - a ∈ B) = {2} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hl, hu⟩, _, hb⟩
        have hcases : a = 1 ∨ a = 2 := by omega
        rcases hcases with rfl | rfl
        · exact (h4 hb).elim
        · rfl
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, h2, h3⟩
    rw [hf, Finset.card_singleton]
  have h6 : 6 ∉ B := by
    refine b2_not_mem_of_card_ge_two hB0 (hBcap 6 (by omega) (by omega)) ?_
    have hsub : ({1, 3} : Finset ℕ) ⊆
        (Finset.Icc 1 (6 / 2)).filter (fun a => a ∈ B ∧ 6 - a ∈ B) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, h5⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h3, h3⟩
    calc 2 = ({1, 3} : Finset ℕ).card := by decide
      _ ≤ _ := Finset.card_le_card hsub
  have h7 : 7 ∈ B := by
    refine b2_mem_of_card_one hB0 (hBcap 7 (by omega) (by omega)) (hBne 7 (by omega) (by omega)) ?_
    have hf : (Finset.Icc 1 (7 / 2)).filter (fun a => a ∈ B ∧ 7 - a ∈ B) = {2} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hl, hu⟩, _, hb⟩
        have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact (h6 hb).elim
        · rfl
        · exact (h4 hb).elim
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, h2, h5⟩
    rw [hf, Finset.card_singleton]
  have h8 : 8 ∉ B := by
    refine b2_not_mem_of_card_ge_two hB0 (hBcap 8 (by omega) (by omega)) ?_
    have hsub : ({1, 3} : Finset ℕ) ⊆
        (Finset.Icc 1 (8 / 2)).filter (fun a => a ∈ B ∧ 8 - a ∈ B) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, h7⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h3, h5⟩
    calc 2 = ({1, 3} : Finset ℕ).card := by decide
      _ ≤ _ := Finset.card_le_card hsub
  have h9 : 9 ∈ B := by
    refine b2_mem_of_card_one hB0 (hBcap 9 (by omega) (by omega)) (hBne 9 (by omega) (by omega)) ?_
    have hf : (Finset.Icc 1 (9 / 2)).filter (fun a => a ∈ B ∧ 9 - a ∈ B) = {2} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hl, hu⟩, ha, hb⟩
        have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact (h8 hb).elim
        · rfl
        · exact (h6 hb).elim
        · exact (h4 ha).elim
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, h2, h7⟩
    rw [hf, Finset.card_singleton]
  have h10 : 3 ≤ r A (10 * e) := by
    rw [b2_lower_count]
    have hsub : ({1 * e, 3 * e, 5 * e} : Finset ℕ) ⊆
        (Finset.Icc 0 (10 * e / 2)).filter (fun a => a ∈ A ∧ 10 * e - a ∈ A) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, h1, ?_⟩
        have h9A : 9 * e ∈ A := h9
        rwa [show 10 * e - 1 * e = 9 * e by omega]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, h3, ?_⟩
        have h7A : 7 * e ∈ A := h7
        rwa [show 10 * e - 3 * e = 7 * e by omega]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, h5, ?_⟩
        have h5A : 5 * e ∈ A := h5
        rwa [show 10 * e - 5 * e = 5 * e by omega]
    have hcard : ({1 * e, 3 * e, 5 * e} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; constructor <;> omega
    calc 3 = ({1 * e, 3 * e, 5 * e} : Finset ℕ).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have := hcap (10 * e)
  omega
