import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1

namespace OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1

/-- Finite diagonal Ramsey threshold with a sharp lower witness. -/
def H1 : Prop :=
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  ∀ k : ℕ, 2 ≤ k → ∃ q : ℕ, Avoid (⊤ : SimpleGraph (Fin k)) q ∧
    ∀ C : SimpleGraph (Fin (q + 1)),
      (∃ S : Finset (Fin (q + 1)), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C.Adj u v) ∨
      (∃ T : Finset (Fin (q + 1)), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ C.Adj u v)

/-- At a single scaled order, transfer clique avoidance to clique-free graphs
minimal in vertex count among subgraphs requiring at least k colours. -/
def H2 : Prop :=
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  let Hard {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    ∀ col : Fin n → Fin (k - 1), ∃ u v, G.Adj u v ∧ col u = col v
  ∃ M K : ℕ, 1 ≤ M ∧ ∀ k : ℕ, K ≤ k → ∀ q : ℕ,
    Avoid (⊤ : SimpleGraph (Fin k)) q →
    ∀ n : ℕ, n ≤ q / M → ∀ G : SimpleGraph (Fin n), Hard G k →
      (∀ d : ℕ, d < n → ∀ D : SimpleGraph (Fin d), Contains G D → ¬ Hard D k) →
      ¬ Contains G (⊤ : SimpleGraph (Fin k)) → Avoid G (q / M)

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_ii_R1.H2 := by
  classical
  let Contains {a b : ℕ} (G : SimpleGraph (Fin a)) (D : SimpleGraph (Fin b)) : Prop :=
    ∃ f : Fin b → Fin a, Function.Injective f ∧ ∀ u v, D.Adj u v → G.Adj (f u) (f v)
  let Avoid {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
    ∃ C : SimpleGraph (Fin r), ¬ Contains C G ∧ ¬ Contains Cᶜ G
  let Hard {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    ∀ col : Fin n → Fin (k - 1), ∃ u v, G.Adj u v ∧ col u = col v
  have transCopy {a b c : ℕ} {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
      {C : SimpleGraph (Fin c)} (h : Contains A B) (g : Contains B C) : Contains A C := by
    obtain ⟨f, hf, he⟩ := h
    obtain ⟨i, hi, ie⟩ := g
    exact ⟨f ∘ i, hf.comp hi, fun u v e => he _ _ (ie u v e)⟩

  have transfer {a b r s : ℕ} {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
      (h : Contains A B) (hs : r ≤ s) (g : Avoid B s) : Avoid A r := by
    obtain ⟨C, hc, hd⟩ := g
    let i := Fin.castLEEmb hs
    refine ⟨C.comap i, fun e => hc (transCopy (transCopy ?_ e) h),
      fun e => hd (transCopy (transCopy ?_ e) h)⟩
    · exact ⟨i, i.injective, fun _ _ e => e⟩
    · exact ⟨i, i.injective, fun _ _ e => ⟨i.injective.ne e.1, e.2⟩⟩

  rintro h₁ ⟨M, K, hM, h₂⟩
  refine ⟨M + M, max K 2, by omega, ?_⟩
  intro k hk
  obtain ⟨q, hq, force⟩ := h₁ k (by omega)
  refine ⟨q + 1, force, ?_⟩
  intro n G _ hG r hr
  rw [Nat.add_mul] at hr
  have hsmall : r ≤ q / M := (Nat.le_div_iff_mul_le (by omega : 0 < M)).2
    (by rw [Nat.mul_comm]; omega)
  have hav : Avoid G r := by
    let P := fun d : ℕ => ∃ D : SimpleGraph (Fin d), Contains G D ∧ Hard D k
    have ex : ∃ d, P d := ⟨n, G, ⟨id, Function.injective_id, fun _ _ e => e⟩, hG⟩
    obtain ⟨D, sub, hard⟩ := Nat.find_spec ex
    by_cases big : Nat.find ex ≤ q / M
    · by_cases cl : Contains D (⊤ : SimpleGraph (Fin k))
      · exact transfer (transCopy sub cl) (hsmall.trans (Nat.div_le_self q M)) hq
      refine transfer sub hsmall (h₂ k (by omega) q hq _ big D hard ?_ cl)
      intro d hd E he hE
      exact Nat.find_min ex hd ⟨E, transCopy sub he, hE⟩
    · have noCopy : ∀ C : SimpleGraph (Fin r), ¬ Contains C D := by
        rintro C ⟨f, hf, _⟩
        have le := Fintype.card_le_of_injective f hf
        rw [Fintype.card_fin, Fintype.card_fin] at le
        omega
      exact transfer sub le_rfl ⟨⊥, noCopy _, noCopy _⟩
  obtain ⟨C, hc, hd⟩ := hav
  refine ⟨C, ?_, ?_⟩
  · intro f hf
    by_contra! bad
    exact hc ⟨f, hf, bad⟩
  · intro f hf
    by_contra! bad
    exact hd ⟨f, hf, fun u v e => ⟨hf.ne e.ne, bad u v e⟩⟩

end OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R1
