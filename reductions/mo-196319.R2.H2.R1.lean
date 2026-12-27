import OMAReductions.R_mo_196319_R2

-- Source: https://mathoverflow.net/questions/196319
-- Credit: @qixingyiguan. Uses finite_sets_iff by @Antimony67.
namespace OMA.R_mo_196319_R2_H2_R1
open OMA.S_mo_196319
open scoped ENNReal

/-- The remaining cospherical configurations. -/
def H1 : Prop :=
  ∀ (S : Finset (Space 9)) (D : ℝ≥0∞), 0 < D → D ≠ ⊤ →
    (∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) →
    (∀ x ∈ S, ∃ f : Fin 10 → Space 9, Function.Injective f ∧
      ∀ i, f i ∈ S ∧ edist x (f i) = D) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, edist x z = D ∧ edist y z < D) →
    (∃ p : Space 9, ∃ r : ℝ, ∀ x ∈ S, dist x p = r) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ S, ∀ y ∈ S, c x = c y → edist x y < D

/-- The remaining configurations not lying on any sphere. -/
def H2 : Prop :=
  ∀ (S : Finset (Space 9)) (D : ℝ≥0∞), 0 < D → D ≠ ⊤ →
    (∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) →
    (∀ x ∈ S, ∃ f : Fin 10 → Space 9, Function.Injective f ∧
      ∀ i, f i ∈ S ∧ edist x (f i) = D) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, edist x z = D ∧ edist y z < D) →
    (¬ ∃ p : Space 9, ∃ r : ℝ, ∀ x ∈ S, dist x p = r) →
    ∃ c : Space 9 → Fin 10, ∀ x ∈ S, ∀ y ∈ S, c x = c y → edist x y < D

theorem paint (h₁ : H1) (h₂ : H2) (D : ℝ≥0∞) (hp : 0 < D) (hf : D ≠ ⊤)
    (S : Finset (Space 9)) (hb : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) :
    ∃ c : Space 9 → Fin 10, ∀ x ∈ S, ∀ y ∈ S, c x = c y → edist x y < D := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra bad
    have witnesses (x : Space 9) (hx : x ∈ S) :
        ∃ c : Space 9 → Fin 10,
        (∀ u ∈ S.erase x, ∀ v ∈ S.erase x, c u = c v → edist u v < D) ∧
        ∀ i, ∃ z ∈ S.erase x, c z = i ∧ edist x z = D := by
      obtain ⟨c,hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
        (fun u hu v hv => hb u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      refine ⟨c,hc,?_⟩
      intro i
      by_contra hn
      have near (v : Space 9) (hv : v ∈ S.erase x) (he : c v = i) : edist x v < D :=
        lt_of_le_of_ne (hb x hx v (Finset.mem_of_mem_erase hv))
          (fun e => hn ⟨v,hv,he,e⟩)
      apply bad
      refine ⟨fun u => if u = x then i else c u,?_⟩
      intro u hu v hv eq
      by_cases ux : u = x
      · subst u
        by_cases vx : v = x
        · subst v; simpa using hp
        · simp only [if_neg vx] at eq
          exact near v (Finset.mem_erase.mpr ⟨vx,hv⟩) eq.symm
      by_cases vx : v = x
      · subst v
        simp only [if_neg ux] at eq
        rw [edist_comm]
        exact near u (Finset.mem_erase.mpr ⟨ux,hu⟩) eq
      simp only [if_neg ux,if_neg vx] at eq
      exact hc u (Finset.mem_erase.mpr ⟨ux,hu⟩) v (Finset.mem_erase.mpr ⟨vx,hv⟩) eq
    have many : ∀ x ∈ S, ∃ f : Fin 10 → Space 9, Function.Injective f ∧
        ∀ i, f i ∈ S ∧ edist x (f i) = D := by
      intro x hx
      obtain ⟨c,_,h⟩ := witnesses x hx
      choose f hmem hcol hdist using h
      refine ⟨f,?_,fun i => ⟨Finset.mem_of_mem_erase (hmem i),hdist i⟩⟩
      intro i j e
      exact (hcol i).symm.trans ((congrArg c e).trans (hcol j))
    have sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∃ z ∈ S, edist x z = D ∧ edist y z < D := by
      intro x hx y hy hxy
      obtain ⟨c,hc,h⟩ := witnesses x hx
      obtain ⟨z,hz,hcol,hd⟩ := h (c y)
      exact ⟨z,Finset.mem_of_mem_erase hz,hd,
        hc y (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩) z hz hcol.symm⟩
    by_cases sph : ∃ p : Space 9, ∃ r : ℝ, ∀ x ∈ S, dist x p = r
    · exact bad (h₁ S D hp hf hb many sep sph)
    · exact bad (h₂ S D hp hf hb many sep sph)

theorem main : H1 → H2 → OMA.R_mo_196319_R2.H2 := by
  classical
  intro h₁ h₂
  apply OMA.R_mo_196319_R2.finite_sets_iff.mpr
  intro T ht hp
  obtain ⟨c,hc⟩ := paint h₁ h₂ (Metric.ediam T) hp ht.isBounded.ediam_ne_top ht.toFinset
    (fun _ hx _ hy => Metric.edist_le_ediam_of_mem (ht.mem_toFinset.mp hx) (ht.mem_toFinset.mp hy))
  let P := fun i : Fin 10 => {x ∈ T | c x = i}
  refine ⟨P,?_,?_⟩
  · ext x
    simp [P]
  intro i
  have fi : (P i).Finite := ht.subset (fun _ h => h.1)
  rcases (P i).eq_empty_or_nonempty with h|h
  · rw [h,Metric.ediam_empty]
    exact hp
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hmax⟩ := Set.exists_max_image (P i ×ˢ P i)
    (fun z => edist z.1 z.2) (fi.prod fi) (h.prod h)
  exact lt_of_le_of_lt (Metric.ediam_le (fun x hx y hy => hmax (x,y) ⟨hx,hy⟩))
    (hc u (ht.mem_toFinset.mpr hu.1) v (ht.mem_toFinset.mpr hv.1) (hu.2.trans hv.2.symm))

end OMA.R_mo_196319_R2_H2_R1
