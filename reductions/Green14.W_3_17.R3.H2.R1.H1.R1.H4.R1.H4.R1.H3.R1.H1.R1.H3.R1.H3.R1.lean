import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Split cube into 4 disjoint sub-cube groups along top branches of refutation tree. -/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1

private lemma cons_ok {c : ℕ → Bool} {p : ℕ} {v : Bool} {L : List (ℕ × Bool)}
    (hp : c p = v) (hL : ∀ q ∈ L, c q.1 = q.2) :
    ∀ q ∈ (p, v) :: L, c q.1 = q.2 := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact hp
  · exact hL q hq'

/-- Part 1: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(122, true), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(143, true), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(145, true), (171, true), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(145, false), (171, true), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False
/-- Part 2: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(101, true), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(157, true), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(94, true), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(87, true), (94, false), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False
/-- Part 3: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(59, true), (178, true), (87, false), (94, false), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(59, false), (178, true), (87, false), (94, false), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False
/-- Part 4: an avoiding colouring cannot extend one of the listed prescribed colourings. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(185, true), (178, false), (87, false), (94, false), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)],
      [(185, false), (178, false), (87, false), (94, false), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  cases hp0 : c 122 with
  | true =>
    have hql0 := cons_ok hp0 hq
    exact h1 c ⟨_, List.mem_cons_self, hql0⟩ ha
  | false =>
    have hqr0 := cons_ok hp0 hq
    cases hp1 : c 143 with
    | true =>
      have hql1 := cons_ok hp1 hqr0
      exact h1 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self), hql1⟩ ha
    | false =>
      have hqr1 := cons_ok hp1 hqr0
      cases hp2 : c 171 with
      | true =>
        have hql2 := cons_ok hp2 hqr1
        cases hp3 : c 145 with
        | true =>
          have hql3 := cons_ok hp3 hql2
          exact h1 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)), hql3⟩ ha
        | false =>
          have hqr3 := cons_ok hp3 hql2
          exact h1 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), hqr3⟩ ha
      | false =>
        have hqr2 := cons_ok hp2 hqr1
        cases hp3 : c 101 with
        | true =>
          have hql3 := cons_ok hp3 hqr2
          exact h2 c ⟨_, List.mem_cons_self, hql3⟩ ha
        | false =>
          have hqr3 := cons_ok hp3 hqr2
          cases hp4 : c 157 with
          | true =>
            have hql4 := cons_ok hp4 hqr3
            exact h2 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self), hql4⟩ ha
          | false =>
            have hqr4 := cons_ok hp4 hqr3
            cases hp5 : c 94 with
            | true =>
              have hql5 := cons_ok hp5 hqr4
              exact h2 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)), hql5⟩ ha
            | false =>
              have hqr5 := cons_ok hp5 hqr4
              cases hp6 : c 87 with
              | true =>
                have hql6 := cons_ok hp6 hqr5
                exact h2 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), hql6⟩ ha
              | false =>
                have hqr6 := cons_ok hp6 hqr5
                cases hp7 : c 178 with
                | true =>
                  have hql7 := cons_ok hp7 hqr6
                  cases hp8 : c 59 with
                  | true =>
                    have hql8 := cons_ok hp8 hql7
                    exact h3 c ⟨_, List.mem_cons_self, hql8⟩ ha
                  | false =>
                    have hqr8 := cons_ok hp8 hql7
                    exact h3 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self), hqr8⟩ ha
                | false =>
                  have hqr7 := cons_ok hp7 hqr6
                  cases hp8 : c 185 with
                  | true =>
                    have hql8 := cons_ok hp8 hqr7
                    exact h4 c ⟨_, List.mem_cons_self, hql8⟩ ha
                  | false =>
                    have hqr8 := cons_ok hp8 hqr7
                    exact h4 c ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self), hqr8⟩ ha

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
