import OMAStatements.S_mo_484529

-- Problem: Projective modules over locally finite categories
-- Upstream: formal-conjectures statements/mo-484529.lean:0 (declaration OMA.S_mo_484529.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

namespace OMA.P_mo_484529

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_484529

/-! Part 1: pure ring theory -/

section Alg

variable (K : Type*) [Field K] {E : Type*} [Ring E] [Algebra K E]

/-- The corner `g E g` as a `K`-subspace of `E`. -/
def corner (g : E) : Submodule K E := LinearMap.range (LinearMap.mulLeftRight K (g, g))

variable {K}

/-- A primitive idempotent. -/
def Prim (f : E) : Prop :=
  IsIdempotentElem f ∧ f ≠ 0 ∧
    ∀ h : E, IsIdempotentElem h → f * h = h → h * f = h → h = 0 ∨ h = f

theorem A_rel (p τ : E) (hp : IsIdempotentElem p) (hfin : Module.Finite K (corner K p))
    (hτ : p * τ * p = τ) :
    ∃ (u : E) (k : ℕ), Commute τ u ∧ τ ^ k = τ ^ (k + 1) * u := by
  classical
  have h1 : p * τ = τ := by
    calc p * τ = p * (p * τ * p) := by rw [hτ]
      _ = (p * p) * τ * p := by simp only [mul_assoc]
      _ = τ := by rw [hp.eq, hτ]
  have h2 : τ * p = τ := by
    calc τ * p = (p * τ * p) * p := by rw [hτ]
      _ = p * τ * (p * p) := by simp only [mul_assoc]
      _ = τ := by rw [hp.eq, hτ]
  have hmem : ∀ n : ℕ, τ ^ (n + 1) ∈ corner K p := by
    intro n
    refine ⟨τ ^ (n + 1), ?_⟩
    have hL : p * τ ^ (n + 1) = τ ^ (n + 1) := by rw [pow_succ', ← mul_assoc, h1]
    have hR : τ ^ (n + 1) * p = τ ^ (n + 1) := by rw [pow_succ, mul_assoc, h2]
    rw [LinearMap.mulLeftRight_apply, hL, hR]
  let v : ℕ → corner K p := fun n => ⟨τ ^ (n + 1), hmem n⟩
  have hni := Module.Finite.not_linearIndependent_of_infinite (R := K) v
  rw [not_linearIndependent_iff] at hni
  obtain ⟨s, c, hsum, i, hi, hci⟩ := hni
  let q : Polynomial K := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ (j + 1)
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg (fun f => Polynomial.coeff f (i + 1)) h
    simp [q, hi] at this
    exact hci this
  have hqτ : Polynomial.aeval τ q = 0 := by
    have := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v] at this
    simp only [q, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def]
    exact this
  obtain ⟨r, hqr, hndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq0 0
  simp only [map_zero, sub_zero] at hqr hndvd
  rw [Polynomial.X_dvd_iff] at hndvd
  set m := q.rootMultiplicity 0
  have hr := Polynomial.divX_mul_X_add r
  set s' := Polynomial.aeval τ r.divX with hs'
  have hcomm : Commute τ s' := by
    have := (Commute.all Polynomial.X r.divX).map (Polynomial.aeval τ)
    simpa using this
  have key : τ ^ (m + 1) * s' = -(r.coeff 0 • τ ^ m) := by
    have h0 : Polynomial.aeval τ q = τ ^ m * (s' * τ + algebraMap K E (r.coeff 0)) := by
      conv_lhs => rw [hqr, ← hr]
      simp [s']
    rw [hqτ] at h0
    rw [eq_neg_iff_add_eq_zero, h0, Algebra.smul_def, Algebra.commutes, mul_add, ← hcomm.eq,
      ← mul_assoc, ← pow_succ]
  refine ⟨-((r.coeff 0)⁻¹ • s'), m, (hcomm.smul_right _).neg_right, ?_⟩
  rw [mul_neg, mul_smul_comm, key, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hndvd,
    one_smul]

theorem A_core (p τ u : E) (j : ℕ) (h1 : p * τ = τ) (h2 : τ * p = τ) (hu : Commute τ u)
    (hrel : τ ^ (j + 1) = τ * τ ^ (j + 1) * u) :
    ∃ (ε σ : E) (k : ℕ), IsIdempotentElem ε ∧ p * ε = ε ∧ ε * p = ε ∧
      τ * σ = ε ∧ σ * τ = ε ∧ ε * σ = σ ∧ σ * ε = σ ∧ τ ^ k * (p - ε) = 0 := by
  have hn : ∀ n : ℕ, τ ^ (j + 1) = τ ^ n * τ ^ (j + 1) * u ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc τ ^ (j + 1) = τ ^ n * τ ^ (j + 1) * u ^ n := ih
        _ = τ ^ n * (τ * τ ^ (j + 1) * u) * u ^ n := by rw [← hrel]
        _ = τ ^ (n + 1) * τ ^ (j + 1) * u ^ (n + 1) := by
          rw [pow_succ τ n, pow_succ' u n]; simp only [mul_assoc]
  have haa := hn (j + 1)
  set a := τ ^ (j + 1) with ha
  set b := u ^ (j + 1) with hb
  have hab : Commute a b := hu.pow_pow _ _
  have hpa : p * a = a := by rw [ha, pow_succ', ← mul_assoc, h1]
  have hap : a * p = a := by rw [ha, pow_succ, mul_assoc, h2]
  have hτb : Commute τ b := hu.pow_right _
  have hτa : Commute τ a := (Commute.refl τ).pow_right _
  have hεε : a * b * (a * b) = a * b := by
    calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = a * (a * b) * b := by rw [hab.eq]
      _ = a * a * b * b := by simp only [mul_assoc]
      _ = a * b := by rw [← haa]
  have hτε : Commute τ (a * b) := hτa.mul_right hτb
  have hτσ : τ * (a * b * (τ ^ j * b)) = a * b := by
    calc τ * (a * b * (τ ^ j * b)) = a * b * (τ * τ ^ j * b) := by
          rw [← mul_assoc, hτε.eq]; simp only [mul_assoc]
      _ = a * b * (a * b) := by rw [ha, pow_succ']
      _ = a * b := hεε
  have hστ : a * b * (τ ^ j * b) * τ = a * b := by
    calc a * b * (τ ^ j * b) * τ = a * b * (τ ^ j * (b * τ)) := by simp only [mul_assoc]
      _ = a * b * (τ ^ j * τ * b) := by rw [← hτb.eq]; simp only [mul_assoc]
      _ = a * b * (a * b) := by rw [ha, pow_succ]
      _ = a * b := hεε
  refine ⟨a * b, a * b * (τ ^ j * b), j + 1, hεε, ?_, ?_, hτσ, hστ, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hpa]
  · rw [hab.eq, mul_assoc, hap]
  · rw [← mul_assoc, hεε]
  · calc a * b * (τ ^ j * b) * (a * b) = a * b * (τ ^ j * b) * (τ * (a * b * (τ ^ j * b))) := by
          rw [hτσ]
      _ = (a * b * (τ ^ j * b) * τ) * (a * b * (τ ^ j * b)) := by simp only [mul_assoc]
      _ = a * b * (τ ^ j * b) := by rw [hστ, ← mul_assoc, hεε]
  · rw [← ha, mul_sub, hap, ← mul_assoc, ← haa, sub_self]

theorem A_fit (p τ : E) (hp : IsIdempotentElem p) (hfin : Module.Finite K (corner K p))
    (hτ : p * τ * p = τ) :
    ∃ (ε σ : E) (k : ℕ), IsIdempotentElem ε ∧ p * ε = ε ∧ ε * p = ε ∧
      τ * σ = ε ∧ σ * τ = ε ∧ ε * σ = σ ∧ σ * ε = σ ∧ τ ^ k * (p - ε) = 0 := by
  have h1 : p * τ = τ := by
    calc p * τ = p * (p * τ * p) := by rw [hτ]
      _ = (p * p) * τ * p := by simp only [mul_assoc]
      _ = τ := by rw [hp.eq, hτ]
  have h2 : τ * p = τ := by
    calc τ * p = (p * τ * p) * p := by rw [hτ]
      _ = p * τ * (p * p) := by simp only [mul_assoc]
      _ = τ := by rw [hp.eq, hτ]
  obtain ⟨u, m, hu, hm⟩ := A_rel p τ hp hfin hτ
  refine A_core p τ u m h1 h2 hu ?_
  calc τ ^ (m + 1) = τ * τ ^ m := pow_succ' τ m
    _ = τ * (τ ^ (m + 1) * u) := by rw [← hm]
    _ = τ * τ ^ (m + 1) * u := (mul_assoc _ _ _).symm

theorem B_lemX {V : Type*} [AddCommGroup V] [Module E V] (π P : E) (hπ : IsIdempotentElem π)
    (hP : IsIdempotentElem P) (hfin : Module.Finite K (corner K P)) (m : V)
    (hπm : π • m = m) (hPm : P • m = m) :
    ∃ g : E, IsIdempotentElem g ∧ π * g = g ∧ g * π = g ∧ g • m = m ∧
      Module.Finite K (corner K g) := by
  have hPP : ∀ x : E, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP.eq]
  have hππ : ∀ x : E, π * (π * x) = π * x := fun x => by rw [← mul_assoc, hπ.eq]
  have hτ : P * (P * π * P) * P = P * π * P := by
    simp only [mul_assoc, hP.eq, hPP]
  obtain ⟨ε, σ, k, hε, hPε, hεP, hτσ, hστ, hεσ, hσε, hk⟩ := A_fit P (P * π * P) hP hfin hτ
  have hτε : (P * π * P) * ε = ε * (P * π * P) := by
    calc (P * π * P) * ε = (P * π * P) * (σ * (P * π * P)) := by rw [hστ]
      _ = ((P * π * P) * σ) * (P * π * P) := (mul_assoc _ _ _).symm
      _ = ε * (P * π * P) := by rw [hτσ]
  have hτm : (P * π * P) • m = m := by rw [mul_smul, mul_smul, hPm, hπm, hPm]
  have hτkm : ∀ n : ℕ, (P * π * P) ^ n • m = m := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hτm, ih]
  have hcomm : (P * π * P) ^ k * ε = ε * (P * π * P) ^ k :=
    ((show Commute (P * π * P) ε from hτε).pow_left k).eq
  have heq : (P * π * P) ^ k * P = (P * π * P) ^ k * ε := by
    rw [mul_sub] at hk
    exact sub_eq_zero.mp hk
  have hεm : ε • m = m := by
    calc ε • m = ε • (P * π * P) ^ k • m := by rw [hτkm]
      _ = ((P * π * P) ^ k * ε) • m := by rw [← mul_smul, hcomm]
      _ = ((P * π * P) ^ k * P) • m := by rw [heq]
      _ = m := by rw [mul_smul, hPm, hτkm]
  have hσm : σ • m = m := by
    calc σ • m = σ • (P * π * P) • m := by rw [hτm]
      _ = ε • m := by rw [← mul_smul, hστ]
      _ = m := hεm
  have hεπε : ε * π * ε = (P * π * P) * ε := by
    calc ε * π * ε = (ε * P) * π * (P * ε) := by rw [hεP, hPε]
      _ = ε * (P * π * P) * ε := by simp only [mul_assoc]
      _ = (P * π * P) * ε * ε := by rw [← hτε]
      _ = (P * π * P) * ε := by rw [mul_assoc, hε.eq]
  have hσπσ : σ * π * σ = σ := by
    calc σ * π * σ = (σ * ε) * π * (ε * σ) := by rw [hσε, hεσ]
      _ = σ * (ε * π * ε) * σ := by simp only [mul_assoc]
      _ = σ * ((P * π * P) * ε) * σ := by rw [hεπε]
      _ = (σ * (P * π * P)) * (ε * σ) := by simp only [mul_assoc]
      _ = σ := by rw [hστ, hεσ, hεσ]
  have hσπσ' : ∀ x : E, σ * (π * (σ * x)) = σ * x := fun x => by
    rw [← mul_assoc, ← mul_assoc, hσπσ]
  have hPσ : P * σ = σ := by rw [← hεσ, ← mul_assoc, hPε]
  have hσP : σ * P = σ := by rw [← hσε, mul_assoc, hεP]
  have hside : ∀ y : E, P * (σ * y * σ) * P = σ * y * σ := fun y => by
    rw [← mul_assoc, ← mul_assoc, hPσ, mul_assoc, hσP]
  refine ⟨π * σ * π, ?_, ?_, ?_, ?_, ?_⟩
  · show π * σ * π * (π * σ * π) = π * σ * π
    simp only [mul_assoc, hππ, hσπσ']
  · simp only [mul_assoc, hππ]
  · simp only [mul_assoc, hπ.eq]
  · rw [mul_smul, mul_smul, hπm, hσm, hπm]
  · have hle : corner K (π * σ * π) ≤ (corner K P).map (LinearMap.mulLeftRight K (π, π)) := by
      intro z hz
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
      refine Submodule.mem_map.mpr ⟨σ * (π * x * π) * σ, ?_, ?_⟩
      · refine LinearMap.mem_range.mpr ⟨σ * (π * x * π) * σ, ?_⟩
        rw [LinearMap.mulLeftRight_apply, hside]
      · simp only [LinearMap.mulLeftRight_apply, mul_assoc]
    exact Submodule.finiteDimensional_of_le hle


theorem C_mem_corner (g x : E) : g * x * g ∈ corner K g :=
  ⟨x, by rw [LinearMap.mulLeftRight_apply]⟩

theorem C_corner_le (a g : E) (hga : g * a = a) (hag : a * g = a) :
    corner K a ≤ corner K g := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mulLeftRight_apply]
  have h : a * x * a = g * (a * x * a) * g := by
    rw [show g * (a * x * a) = a * x * a by rw [← mul_assoc, ← mul_assoc, hga],
      mul_assoc (a * x) a g, hag]
  rw [h]
  exact C_mem_corner g _

theorem C_finrank_lt (a g : E) (ha : IsIdempotentElem a) (hg : IsIdempotentElem g)
    (hfin : Module.Finite K (corner K g)) (hga : g * a = a) (hag : a * g = a) (hne : a ≠ g) :
    Module.Finite K (corner K a) ∧
      Module.finrank K (corner K a) < Module.finrank K (corner K g) := by
  have hle := C_corner_le (K := K) a g hga hag
  have hlt : corner K a < corner K g := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hgm : g ∈ corner K a := by
      rw [heq]
      have := C_mem_corner (K := K) g g
      rwa [hg.eq, hg.eq] at this
    obtain ⟨x, hx⟩ := hgm
    rw [LinearMap.mulLeftRight_apply] at hx
    apply hne
    have h1 : a * g = g := by
      rw [← hx, ← mul_assoc, ← mul_assoc, ha.eq]
    rw [← h1, hag]
  have : FiniteDimensional K (corner K g) := hfin
  exact ⟨Submodule.finiteDimensional_of_le hle, Submodule.finrank_lt_finrank_of_lt hlt⟩

theorem C_pd_aux (n : ℕ) : ∀ g : E, IsIdempotentElem g → Module.Finite K (corner K g) →
    Module.finrank K (corner K g) < n →
    ∃ s : Finset E, (∀ f ∈ s, Prim f) ∧ (∀ f ∈ s, g * f = f ∧ f * g = f) ∧
      (∀ f ∈ s, ∀ f' ∈ s, f ≠ f' → f * f' = 0) ∧ ∑ f ∈ s, f = g := by
  classical
  induction n with
  | zero => intro g _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro g hg hfin hlt
    by_cases hg0 : g = 0
    · exact ⟨∅, by simp, by simp, by simp, by simp [hg0]⟩
    by_cases hP : Prim g
    · exact ⟨{g}, by simpa using hP, by simp [hg.eq], by simp, by simp⟩
    have hex : ∃ h : E, IsIdempotentElem h ∧ g * h = h ∧ h * g = h ∧ h ≠ 0 ∧ h ≠ g := by
      by_contra hcon
      push Not at hcon
      exact hP ⟨hg, hg0, fun h hh h1 h2 => by
        by_cases h0 : h = 0
        · exact Or.inl h0
        · exact Or.inr (hcon h hh h1 h2 h0)⟩
    obtain ⟨h, hh, hgh, hhg, hh0, hhne⟩ := hex
    obtain ⟨h', hh'def⟩ : ∃ h' : E, h' = g - h := ⟨_, rfl⟩
    have hgh' : g * h' = h' := by rw [hh'def, mul_sub, hg.eq, hgh]
    have hh'g : h' * g = h' := by rw [hh'def, sub_mul, hg.eq, hhg]
    have hhh' : h * h' = 0 := by rw [hh'def, mul_sub, hhg, hh.eq, sub_self]
    have hh'h : h' * h = 0 := by rw [hh'def, sub_mul, hgh, hh.eq, sub_self]
    have hh'i : IsIdempotentElem h' := by
      show h' * h' = h'
      calc h' * h' = h' * (g - h) := by rw [hh'def]
        _ = h' := by rw [mul_sub, hh'g, hh'h, sub_zero]
    have hh'ne : h' ≠ g := by
      intro e
      apply hh0
      rw [hh'def] at e
      exact sub_eq_self.mp e
    obtain ⟨hfin1, hlt1⟩ := C_finrank_lt h g hh hg hfin hgh hhg hhne
    obtain ⟨hfin2, hlt2⟩ := C_finrank_lt h' g hh'i hg hfin hgh' hh'g hh'ne
    obtain ⟨s1, P1, B1, O1, S1⟩ := ih h hh hfin1 (by omega)
    obtain ⟨s2, P2, B2, O2, S2⟩ := ih h' hh'i hfin2 (by omega)
    have hdisj : Disjoint s1 s2 := by
      refine Finset.disjoint_left.mpr fun f hf1 hf2 => ?_
      apply (P1 f hf1).2.1
      have e1 := (B1 f hf1).1
      have e2 := (B2 f hf2).1
      rw [← e1, ← e2, ← mul_assoc, hhh', zero_mul]
    refine ⟨s1 ∪ s2, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      exacts [P1 f hf, P2 f hf]
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨e1, e2⟩ := B1 f hf
        constructor
        · rw [← e1, ← mul_assoc, hgh]
        · rw [← e2, mul_assoc, hhg]
      · obtain ⟨e1, e2⟩ := B2 f hf
        constructor
        · rw [← e1, ← mul_assoc, hgh']
        · rw [← e2, mul_assoc, hh'g]
    · intro f hf f' hf' hne
      rcases Finset.mem_union.mp hf with hf | hf <;>
        rcases Finset.mem_union.mp hf' with hf' | hf'
      · exact O1 f hf f' hf' hne
      · rw [← (B1 f hf).2, ← (B2 f' hf').1, mul_assoc, ← mul_assoc h, hhh', zero_mul,
          mul_zero]
      · rw [← (B2 f hf).2, ← (B1 f' hf').1, mul_assoc, ← mul_assoc h', hh'h, zero_mul,
          mul_zero]
      · exact O2 f hf f' hf' hne
    · rw [Finset.sum_union hdisj, S1, S2, hh'def]
      abel

theorem C_pd (g : E) (hg : IsIdempotentElem g) (hfin : Module.Finite K (corner K g)) :
    ∃ s : Finset E, (∀ f ∈ s, Prim f) ∧ (∀ f ∈ s, g * f = f ∧ f * g = f) ∧
      (∀ f ∈ s, ∀ f' ∈ s, f ≠ f' → f * f' = 0) ∧ ∑ f ∈ s, f = g :=
  C_pd_aux _ g hg hfin (Nat.lt_succ_self _)

theorem D_idem_sub {w h : E} (hw : IsIdempotentElem w) (hh : IsIdempotentElem h)
    (h1 : w * h = h) (h2 : h * w = h) : IsIdempotentElem (w - h) := by
  rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hw.eq, hh.eq, h1, h2, sub_self, sub_zero]

theorem D_orth {w h g : E} (hw : IsIdempotentElem w) (hh : IsIdempotentElem h)
    (h1 : w * h = h) (h2 : h * w = h) (e2 : (w - h) * g = g) (e3 : g * (w - h) = g) :
    g * h = 0 ∧ h * g = 0 ∧ w * g = g ∧ g * w = g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc g * h = g * (w - h) * h := by rw [e3]
      _ = 0 := by rw [mul_assoc, sub_mul, h1, hh.eq, sub_self, mul_zero]
  · calc h * g = h * ((w - h) * g) := by rw [e2]
      _ = 0 := by rw [← mul_assoc, mul_sub, h2, hh.eq, sub_self, zero_mul]
  · calc w * g = w * ((w - h) * g) := by rw [e2]
      _ = (w - h) * g := by rw [← mul_assoc, mul_sub, hw.eq, h1]
      _ = g := e2
  · calc g * w = g * (w - h) * w := by rw [e3]
      _ = g * (w - h) := by rw [mul_assoc, sub_mul, hw.eq, h2]
      _ = g := e3

theorem D_cc {Y : Type*} (V : Y → Type*) [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (hsupp : ∀ y (m : V y), ∃ P : E, IsIdempotentElem P ∧ Module.Finite K (corner K P) ∧ P • m = m)
    (w : E) (hw : IsIdempotentElem w) (s : ℕ → Σ y, V y) (hs : ∀ n, w • (s n).2 = (s n).2)
    (hgen : ∀ y (m : V y), w • m = m →
      ∃ N : ℕ, ∀ h : E, (∀ n ≤ N, h • (s n).2 = (s n).2) → h • m = m) :
    ∃ G : Set E, (∀ f ∈ G, Prim f) ∧ (∀ f ∈ G, w * f = f ∧ f * w = f) ∧
      (∀ f ∈ G, ∀ f' ∈ G, f ≠ f' → f * f' = 0) ∧
      (∀ y (m : V y), w • m = m → ∃ F : Finset E, ↑F ⊆ G ∧ m = ∑ f ∈ F, f • m) := by
  classical
  have key : ∀ (h : E) (n : ℕ), IsIdempotentElem h → w * h = h → h * w = h →
      ∃ g : E, IsIdempotentElem g ∧ (w - h) * g = g ∧ g * (w - h) = g ∧
        g • ((w - h) • (s n).2) = (w - h) • (s n).2 ∧ Module.Finite K (corner K g) := by
    intro h n hh h1 h2
    have hπ := D_idem_sub hw hh h1 h2
    obtain ⟨P, hP, hfin, hPm⟩ := hsupp _ ((w - h) • (s n).2)
    have hπm : (w - h) • (w - h) • (s n).2 = (w - h) • (s n).2 := by
      rw [← mul_smul, hπ.eq]
    exact B_lemX (w - h) P hπ hP hfin _ hπm hPm
  choose! gf hgf using key
  obtain ⟨H, H0, Hs⟩ : ∃ H : ℕ → E, H 0 = 0 ∧ ∀ n, H (n + 1) = H n + gf (H n) n :=
    ⟨fun n => Nat.rec (motive := fun _ => E) 0 (fun k hk => hk + gf hk k) n, rfl, fun n => rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → E, ∀ n, gf (H n) n = g n := ⟨_, fun n => rfl⟩
  simp only [hgd] at Hs
  have gprop : ∀ n, IsIdempotentElem (H n) → w * H n = H n → H n * w = H n →
      IsIdempotentElem (g n) ∧ (w - H n) * g n = g n ∧ g n * (w - H n) = g n ∧
      g n • ((w - H n) • (s n).2) = (w - H n) • (s n).2 ∧ Module.Finite K (corner K (g n)) := by
    intro n a b c
    rw [← hgd]
    exact hgf (H n) n a b c
  have inv : ∀ n, IsIdempotentElem (H n) ∧ w * H n = H n ∧ H n * w = H n := by
    intro n
    induction n with
    | zero => rw [H0]; exact ⟨IsIdempotentElem.zero, mul_zero w, zero_mul w⟩
    | succ n ih =>
      obtain ⟨hi, h1, h2⟩ := ih
      obtain ⟨e1, e2, e3, -, -⟩ := gprop n hi h1 h2
      obtain ⟨gH, Hg, wg, gw⟩ := D_orth hw hi h1 h2 e2 e3
      rw [Hs]
      refine ⟨?_, ?_, ?_⟩
      · rw [IsIdempotentElem, add_mul, mul_add, mul_add, hi.eq, Hg, gH, e1.eq, add_zero,
          zero_add]
      · rw [mul_add, h1, wg]
      · rw [add_mul, h2, gw]
  have gP : ∀ n, IsIdempotentElem (g n) ∧ (w - H n) * g n = g n ∧ g n * (w - H n) = g n ∧
      g n • ((w - H n) • (s n).2) = (w - H n) • (s n).2 ∧ Module.Finite K (corner K (g n)) :=
    fun n => gprop n (inv n).1 (inv n).2.1 (inv n).2.2
  have gO : ∀ n, g n * H n = 0 ∧ H n * g n = 0 ∧ w * g n = g n ∧ g n * w = g n :=
    fun n => D_orth hw (inv n).1 (inv n).2.1 (inv n).2.2 (gP n).2.1 (gP n).2.2.1
  have mono : ∀ a b, a ≤ b → H b * H a = H a ∧ H a * H b = H a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact ⟨(inv a).1.eq, (inv a).1.eq⟩
    | succ b hab ih =>
      have x1 : g b * H a = 0 := by
        rw [← ih.1, ← mul_assoc, (gO b).1, zero_mul]
      have x2 : H a * g b = 0 := by
        rw [← ih.2, mul_assoc, (gO b).2.1, mul_zero]
      refine ⟨?_, ?_⟩
      · rw [Hs, add_mul, ih.1, x1, add_zero]
      · rw [Hs, mul_add, ih.2, x2, add_zero]
  have gLe : ∀ a b, a < b → H b * g a = g a ∧ g a * H b = g a := by
    intro a b hab
    have s1 : H (a + 1) * g a = g a := by
      rw [Hs, add_mul, (gO a).2.1, (gP a).1.eq, zero_add]
    have s2 : g a * H (a + 1) = g a := by
      rw [Hs, mul_add, (gO a).1, (gP a).1.eq, zero_add]
    have m := mono (a + 1) b hab
    refine ⟨?_, ?_⟩
    · rw [← s1, ← mul_assoc, m.1]
    · rw [← s2, mul_assoc, m.2]
  have gorth : ∀ a b, a ≠ b → g a * g b = 0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · rw [← (gLe a b h).2, mul_assoc, (gO b).2.1, mul_zero]
    · rw [← (gLe b a h).1, ← mul_assoc, (gO a).1, zero_mul]
  have fix : ∀ n, H (n + 1) • (s n).2 = (s n).2 := by
    intro n
    rw [Hs, add_smul, ← (gP n).2.2.1, mul_smul, (gP n).2.2.2.1, sub_smul, hs n]
    abel
  have fixAll : ∀ N n, n ≤ N → H (N + 1) • (s n).2 = (s n).2 := by
    intro N n hn
    calc H (N + 1) • (s n).2 = H (N + 1) • H (n + 1) • (s n).2 := by rw [fix n]
      _ = H (n + 1) • (s n).2 := by rw [← mul_smul, (mono (n + 1) (N + 1) (by omega)).1]
      _ = (s n).2 := fix n
  have hsum : ∀ n, ∑ k ∈ Finset.range n, g k = H n := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero, H0]
    | succ n ih => rw [Finset.sum_range_succ, ih, Hs]
  have hc := fun n => C_pd (g n) (gP n).1 (gP n).2.2.2.2
  choose t ht1 ht2 ht3 ht4 using hc
  have prod0 : ∀ a b, a ≠ b → ∀ f ∈ t a, ∀ f' ∈ t b, f * f' = 0 := by
    intro a b hab f hf f' hf'
    calc f * f' = (f * g a) * (g b * f') := by rw [(ht2 a f hf).2, (ht2 b f' hf').1]
      _ = f * (g a * g b) * f' := by simp only [mul_assoc]
      _ = 0 := by rw [gorth a b hab, mul_zero, zero_mul]
  refine ⟨{f | ∃ n, f ∈ t n}, ?_, ?_, ?_, ?_⟩
  · rintro f ⟨n, hf⟩
    exact ht1 n f hf
  · rintro f ⟨n, hf⟩
    have e := ht2 n f hf
    constructor
    · calc w * f = w * (g n * f) := by rw [e.1]
        _ = f := by rw [← mul_assoc, (gO n).2.2.1, e.1]
    · calc f * w = f * g n * w := by rw [e.2]
        _ = f := by rw [mul_assoc, (gO n).2.2.2, e.2]
  · rintro f ⟨a, hfa⟩ f' ⟨b, hfb⟩ hne
    by_cases hab : a = b
    · subst hab
      exact ht3 a f hfa f' hfb hne
    · exact prod0 a b hab f hfa f' hfb
  · intro y m hm
    obtain ⟨N, hN⟩ := hgen y m hm
    have hHm : H (N + 1) • m = m := hN _ (fun n hn => fixAll N n hn)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) t := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro f hfa hfb
      apply (ht1 a f hfa).2.1
      calc f = f * f := (ht1 a f hfa).1.eq.symm
        _ = 0 := prod0 a b hab f hfa f hfb
    refine ⟨(Finset.range (N + 1)).biUnion t, ?_, ?_⟩
    · intro f hf
      obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp hf
      exact ⟨n, hn⟩
    · rw [← Finset.sum_smul, Finset.sum_biUnion hdisj,
        Finset.sum_congr rfl (fun n _ => ht4 n), hsum, hHm]

/-- The abstract setting: `E = End N` for `N = ∐ R_{x_i}`, acting on the values `V y = N(y)`. -/
structure Setting (K : Type*) [Field K] (E : Type*) [Ring E] [Algebra K E] (I : Type*) {Y : Type*}
    (V : Y → Type*) [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)] where
  x : I → Y
  g : ∀ i, V (x i)
  p : Set I → E
  p_mul : ∀ B B', p B * p B' = p (B ∩ B')
  p_univ : p Set.univ = 1
  p_g_mem : ∀ (B : Set I) j, j ∈ B → p B • g j = g j
  p_g_nmem : ∀ (B : Set I) j, j ∉ B → p B • g j = 0
  supp : ∀ y (m : V y), ∃ S : Finset I, p ↑S • m = m
  cols : ∀ y (m : V y), ∃ S : Finset I, ∀ a b : E, (∀ j ∈ S, a • g j = b • g j) → a • m = b • m
  faithful : ∀ a b : E, (∀ y (m : V y), a • m = b • m) → a = b
  fin : ∀ S : Finset I, Module.Finite K (corner K (p ↑S))


theorem E_ext {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (a b : E) (h : ∀ j, a • S.g j = b • S.g j) : a = b :=
  S.faithful a b fun y m => by
    obtain ⟨T, hT⟩ := S.cols y m
    exact hT a b fun j _ => h j

theorem E_p_empty {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (S : Setting K E I V) : S.p ∅ = 0 :=
  E_ext S _ _ fun j => by rw [S.p_g_nmem ∅ j (by simp), zero_smul]

theorem E_p_sub {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) {B B' : Set I} (h : B ⊆ B') :
    S.p B' * S.p B = S.p B ∧ S.p B * S.p B' = S.p B := by
  constructor
  · rw [S.p_mul, Set.inter_eq_right.2 h]
  · rw [S.p_mul, Set.inter_eq_left.2 h]

theorem E_p_idem {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (S : Setting K E I V) (B : Set I) : IsIdempotentElem (S.p B) := by
  unfold IsIdempotentElem
  rw [S.p_mul, Set.inter_self]

theorem E_cl_alg {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) {B : Set I}
    (hB : ∀ j ∈ B, S.p B • (e • S.g j) = e • S.g j) : e * S.p B = S.p B * e * S.p B := by
  apply E_ext S
  intro j
  by_cases hj : j ∈ B
  · simp only [mul_smul, S.p_g_mem B j hj, hB j hj]
  · simp only [mul_smul, S.p_g_nmem B j hj, smul_zero]

theorem E_cl_union {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (S : Setting K E I V) (e : E) {U : Set I}
    (h : ∀ j ∈ U, ∃ B ⊆ U, (∀ k ∈ B, S.p B • (e • S.g k) = e • S.g k) ∧ j ∈ B) :
    ∀ j ∈ U, S.p U • (e • S.g j) = e • S.g j := by
  intro j hj
  obtain ⟨B, hBU, hB, hjB⟩ := h j hj
  rw [← hB j hjB, ← mul_smul (S.p U) (S.p B), (E_p_sub S hBU).1]

theorem E_c_idem {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) (he : IsIdempotentElem e) {B : Set I}
    (hB : ∀ j ∈ B, S.p B • (e • S.g j) = e • S.g j) : IsIdempotentElem (e * S.p B) := by
  unfold IsIdempotentElem
  have h := E_cl_alg S e hB
  calc e * S.p B * (e * S.p B) = e * (S.p B * e * S.p B) := by simp only [mul_assoc]
    _ = e * (e * S.p B) := by rw [← h]
    _ = e * S.p B := by rw [← mul_assoc, he.eq]

theorem E_c_mul {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) (he : IsIdempotentElem e) {B B' : Set I}
    (hB : ∀ j ∈ B, S.p B • (e • S.g j) = e • S.g j) (hBB' : B ⊆ B') :
    e * S.p B' * (e * S.p B) = e * S.p B := by
  have h := E_cl_alg S e hB
  calc e * S.p B' * (e * S.p B) = e * S.p B' * (S.p B * e * S.p B) := by rw [← h]
    _ = e * (S.p B' * S.p B) * e * S.p B := by simp only [mul_assoc]
    _ = e * S.p B * (e * S.p B) := by rw [(E_p_sub S hBB').1]; simp only [mul_assoc]
    _ = e * S.p B := (E_c_idem S e he hB).eq

theorem E_cl_exists {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (S : Setting K E I V) (e : E) (i : I) :
    ∃ C : Set I, i ∈ C ∧ C.Countable ∧ ∀ j ∈ C, S.p C • (e • S.g j) = e • S.g j := by
  classical
  choose σ hσ using fun j => S.supp _ (e • S.g j)
  let T : ℕ → Finset I := fun n => Nat.rec {i} (fun _ t => t ∪ t.biUnion σ) n
  have hT : ∀ n, T (n + 1) = T n ∪ (T n).biUnion σ := fun n => rfl
  have hT0 : T 0 = {i} := rfl
  let U : ℕ → Set I := fun n => {j | j ∈ T n}
  have hU : ∀ n j, j ∈ U n ↔ j ∈ T n := fun n j => Iff.rfl
  refine ⟨⋃ n, U n, Set.mem_iUnion.2 ⟨0, ?_⟩, ?_, ?_⟩
  · rw [hU, hT0]
    exact Finset.mem_singleton_self i
  · apply Set.countable_iUnion
    intro n
    exact (T n).finite_toSet.countable
  intro j hj
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hj
  have hsub : (σ j : Set I) ⊆ ⋃ n, U n := by
    intro k hk
    have hk' : k ∈ T (n + 1) := by
      rw [hT]
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, (hU n j).1 hn, Finset.mem_coe.1 hk⟩)
    exact Set.mem_iUnion.2 ⟨n + 1, (hU (n + 1) k).2 hk'⟩
  rw [← hσ j, ← mul_smul (S.p _) (S.p _), (E_p_sub S hsub).1]

def E_Indep {Y : Type*} (V : Y → Type*) [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (F : Set E) : Prop :=
  ∀ y (T : Finset E) (m : E → V y), ↑T ⊆ F → (∀ f ∈ T, f • m f = m f) →
    ∑ f ∈ T, m f = 0 → ∀ f ∈ T, m f = 0

def E_Cover {Y : Type*} (V : Y → Type*) [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (c : E) (F : Set E) : Prop :=
  ∀ y (m : V y), c • m = m → ∃ (T : Finset E) (n : E → V y), ↑T ⊆ F ∧
    (∀ f ∈ T, f • n f = n f) ∧ m = ∑ f ∈ T, n f

def E_Good {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) (B : Set I) (F : Set E) : Prop :=
  (∀ j ∈ B, S.p B • (e • S.g j) = e • S.g j) ∧ (∀ f ∈ F, Prim f) ∧
    (∀ f ∈ F, e * S.p B * f = f) ∧ E_Indep V F ∧ E_Cover V (e * S.p B) F

theorem E_chain_fin {α β : Type*} [PartialOrder α] {c : Set α} (hc : IsChain (· ≤ ·) c)
    {y : α} (hy : y ∈ c) (π : α → Set β) (hπ : Monotone π) (T : Finset β)
    (hT : ↑T ⊆ ⋃ z ∈ c, π z) : ∃ z ∈ c, ↑T ⊆ π z := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨y, hy, by simp⟩
  | insert a T _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hT
    obtain ⟨z1, hz1, h1⟩ := ih hT.2
    obtain ⟨z2, hz2, h2⟩ := Set.mem_iUnion₂.1 hT.1
    rw [Finset.coe_insert]
    rcases hc.total hz1 hz2 with h | h
    · exact ⟨z2, hz2, Set.insert_subset h2 (h1.trans (hπ h))⟩
    · exact ⟨z1, hz1, Set.insert_subset (hπ h h2) h1⟩

theorem E_fin_bound {I : Type*} (ν : ℕ → I) (S1 : Finset I) :
    ∃ N : ℕ, ∀ j ∈ S1, j ∈ Set.range ν → ∃ n ≤ N, ν n = j := by
  classical
  induction S1 using Finset.induction_on with
  | empty => exact ⟨0, fun j hj => by simp at hj⟩
  | insert a s _ ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : a ∈ Set.range ν
    · obtain ⟨n0, hn0⟩ := h
      refine ⟨max N n0, fun j hj hjr => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨n0, le_max_right _ _, hn0⟩
      · obtain ⟨n, hn, hnj⟩ := hN j hj hjr
        exact ⟨n, hn.trans (le_max_left _ _), hnj⟩
    · refine ⟨N, fun j hj hjr => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hjr h
      · exact hN j hj hjr

theorem E_w_facts {R : Type*} [Ring R] (a b : R) (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) (hba : b * a = a) :
    IsIdempotentElem (b - a * b) ∧ a * (b - a * b) = 0 ∧ (b - a * b) * a = 0 ∧
      b * (b - a * b) = b - a * b := by
  have h1 : b * (a * b) = a * b := by rw [← mul_assoc, hba]
  have h2 : a * b * b = a * b := by rw [mul_assoc, hb.eq]
  have h3 : a * b * (a * b) = a * b := by
    rw [mul_assoc, ← mul_assoc b, hba, ← mul_assoc, ha.eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsIdempotentElem
    rw [sub_mul, mul_sub, mul_sub, hb.eq, h1, h2, h3, sub_self, sub_zero]
  · rw [mul_sub, ← mul_assoc, ha.eq, sub_self]
  · rw [sub_mul, hba, mul_assoc, hba, ha.eq, sub_self]
  · rw [mul_sub, hb.eq, h1]

theorem E_indep_union {Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (a w : E) (hwa : w * a = 0) (F G : Set E)
    (hF : ∀ f ∈ F, a * f = f) (hG : ∀ f ∈ G, w * f = f)
    (hGo : ∀ f ∈ G, ∀ f' ∈ G, f ≠ f' → f * f' = 0) (hIF : E_Indep V F) :
    E_Indep V (F ∪ G) := by
  classical
  intro y T m hT hm hsum f hf
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun f => f ∈ F) m
  have hTG : ∀ f ∈ T, f ∉ F → f ∈ G := fun f hf hfF =>
    (hT (Finset.mem_coe.2 hf)).resolve_left hfF
  have hu : a • ∑ f ∈ T.filter (fun f => f ∈ F), m f =
      ∑ f ∈ T.filter (fun f => f ∈ F), m f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_filter] at hf
    rw [← hm f hf.1, ← mul_smul, hF f hf.2]
  have hv : w • ∑ f ∈ T.filter (fun f => f ∉ F), m f =
      ∑ f ∈ T.filter (fun f => f ∉ F), m f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_filter] at hf
    rw [← hm f hf.1, ← mul_smul, hG f (hTG f hf.1 hf.2)]
  have hwu : w • ∑ f ∈ T.filter (fun f => f ∈ F), m f = 0 := by
    rw [← hu, ← mul_smul, hwa, zero_smul]
  have hv0 : ∑ f ∈ T.filter (fun f => f ∉ F), m f = 0 := by
    have h := congrArg (fun x => w • x) (hsplit.trans hsum)
    simp only [smul_add, hwu, hv, zero_add, smul_zero] at h
    exact h
  have hu0 : ∑ f ∈ T.filter (fun f => f ∈ F), m f = 0 := by
    have h := hsplit.trans hsum
    rwa [hv0, add_zero] at h
  by_cases hfF : f ∈ F
  · exact hIF y (T.filter (fun f => f ∈ F)) m
      (fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)
      (fun x hx => hm x (Finset.mem_filter.1 hx).1) hu0 f (Finset.mem_filter.2 ⟨hf, hfF⟩)
  · have hfG := hTG f hf hfF
    have key : f • ∑ f ∈ T.filter (fun f => f ∉ F), m f = m f := by
      rw [Finset.smul_sum, Finset.sum_eq_single f]
      · exact hm f hf
      · intro f' hf' hne
        rw [Finset.mem_filter] at hf'
        rw [← hm f' hf'.1, ← mul_smul, hGo f hfG f' (hTG f' hf'.1 hf'.2) (Ne.symm hne),
          zero_smul]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨hf, hfF⟩) hnot
    rw [← key, hv0, smul_zero]

theorem E_cover_union {Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (a b w : E) (ha : IsIdempotentElem a) (hw : IsIdempotentElem w)
    (hb : b = a * b + w) (F G : Set E) (hcovF : E_Cover V a F)
    (hcovG : ∀ y (m : V y), w • m = m → ∃ T : Finset E, ↑T ⊆ G ∧ m = ∑ f ∈ T, f • m)
    (hGi : ∀ f ∈ G, IsIdempotentElem f) (hdisj : ∀ f ∈ F, f ∉ G) :
    E_Cover V b (F ∪ G) := by
  classical
  intro y m hm
  have hm' : m = a • m + w • m := by
    calc m = b • m := hm.symm
      _ = (a * b + w) • m := congrArg (fun x => x • m) hb
      _ = a • m + w • m := by rw [add_smul, mul_smul, hm]
  obtain ⟨T1, n1, hT1, hn1, hs1⟩ := hcovF y (a • m) (by rw [← mul_smul, ha.eq])
  obtain ⟨T2, hT2, hs2⟩ := hcovG y (w • m) (by rw [← mul_smul, hw.eq])
  have hd : Disjoint T1 T2 := Finset.disjoint_left.2 fun f h1 h2 =>
    hdisj f (hT1 (Finset.mem_coe.2 h1)) (hT2 (Finset.mem_coe.2 h2))
  refine ⟨T1 ∪ T2, fun f => if f ∈ T1 then n1 f else f • (w • m), ?_, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset_union hT1 hT2
  · intro f hf
    by_cases h1 : f ∈ T1
    · simp only [if_pos h1]
      exact hn1 f h1
    · have h2 : f ∈ T2 := (Finset.mem_union.1 hf).resolve_left h1
      simp only [if_neg h1]
      rw [← mul_smul, (hGi f (hT2 (Finset.mem_coe.2 h2))).eq]
  · have e1 : ∑ f ∈ T1, (if f ∈ T1 then n1 f else f • (w • m)) = ∑ f ∈ T1, n1 f :=
      Finset.sum_congr rfl fun f hf => if_pos hf
    have e2 : ∑ f ∈ T2, (if f ∈ T1 then n1 f else f • (w • m)) = ∑ f ∈ T2, f • (w • m) :=
      Finset.sum_congr rfl fun f hf => if_neg (Finset.disjoint_right.1 hd hf)
    rw [Finset.sum_union hd, e1, e2, ← hs1, ← hs2]
    exact hm'

theorem E_start {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) : E_Good S e ∅ ∅ := by
  refine ⟨fun j hj => by simp at hj, fun f hf => by simp at hf, fun f hf => by simp at hf,
    ?_, ?_⟩
  · intro y T m hT _ _ f hf
    exact absurd (hT (Finset.mem_coe.2 hf)) (by simp)
  · intro y m hm
    rw [E_p_empty S, mul_zero, zero_smul] at hm
    exact ⟨∅, fun _ => 0, by simp, by simp, by rw [Finset.sum_empty, ← hm]⟩

theorem E_chain_ub {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)]
    [∀ y, Module E (V y)] (S : Setting K E I V) (e : E) (he : IsIdempotentElem e)
    (c : Set (Set I × Set E)) (hcs : ∀ z ∈ c, E_Good S e z.1 z.2) (hc : IsChain (· ≤ ·) c)
    {y0 : Set I × Set E} (hy0 : y0 ∈ c) : E_Good S e (⋃ z ∈ c, z.1) (⋃ z ∈ c, z.2) := by
  classical
  have hcl : ∀ j ∈ ⋃ z ∈ c, z.1, S.p (⋃ z ∈ c, z.1) • (e • S.g j) = e • S.g j := by
    apply E_cl_union S e
    intro j hj
    obtain ⟨z, hz, hjz⟩ := Set.mem_iUnion₂.1 hj
    exact ⟨z.1, fun k hk => Set.mem_iUnion₂.2 ⟨z, hz, hk⟩, (hcs z hz).1, hjz⟩
  refine ⟨hcl, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨z, hz, hfz⟩ := Set.mem_iUnion₂.1 hf
    exact (hcs z hz).2.1 f hfz
  · intro f hf
    obtain ⟨z, hz, hfz⟩ := Set.mem_iUnion₂.1 hf
    have h1 := (hcs z hz).2.2.1 f hfz
    have hsub : z.1 ⊆ ⋃ z ∈ c, z.1 := fun k hk => Set.mem_iUnion₂.2 ⟨z, hz, hk⟩
    have h2 := E_c_mul S e he (hcs z hz).1 hsub
    calc e * S.p (⋃ z ∈ c, z.1) * f = e * S.p (⋃ z ∈ c, z.1) * (e * S.p z.1 * f) := by
          rw [h1]
      _ = e * S.p z.1 * f := by rw [← mul_assoc, h2]
      _ = f := h1
  · intro y T m hT hm hsum
    obtain ⟨z, hz, hTz⟩ := E_chain_fin hc hy0 Prod.snd (fun _ _ h => h.2) T hT
    exact (hcs z hz).2.2.2.1 y T m hTz hm hsum
  · intro y m hm
    obtain ⟨S0, hS0⟩ := S.supp y m
    obtain ⟨z, hz, hz1⟩ := E_chain_fin hc hy0 Prod.fst (fun _ _ h => h.1)
      (S0.filter (fun j => j ∈ ⋃ z ∈ c, z.1))
      (fun j hj => (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2)
    have hsub : z.1 ⊆ ⋃ z ∈ c, z.1 := fun k hk => Set.mem_iUnion₂.2 ⟨z, hz, hk⟩
    have hinter : (⋃ z ∈ c, z.1) ∩ ↑S0 = z.1 ∩ ↑S0 := by
      ext j
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hz1 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 h2, h1⟩)), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hsub h1, h2⟩
    have key : S.p (⋃ z ∈ c, z.1) • m = S.p z.1 • m := by
      rw [← hS0, ← mul_smul, ← mul_smul, S.p_mul, S.p_mul, hinter]
    obtain ⟨T, n, hT, hn, hmT⟩ :=
      (hcs z hz).2.2.2.2 y m (by rw [mul_smul, ← key, ← mul_smul, hm])
    exact ⟨T, n, hT.trans fun f hf => Set.mem_iUnion₂.2 ⟨z, hz, hf⟩, hn, hmT⟩

theorem E_step {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) (he : IsIdempotentElem e) (B : Set I) (F : Set E)
    (hz : E_Good S e B F) (i : I) :
    ∃ (B' : Set I) (F' : Set E), E_Good S e B' F' ∧ B ⊆ B' ∧ F ⊆ F' ∧ i ∈ B' := by
  classical
  obtain ⟨hcl, hprim, hfix, hind, hcov⟩ := hz
  obtain ⟨C, hiC, hCc, hCcl⟩ := E_cl_exists S e i
  have hB'cl : ∀ j ∈ B ∪ C, S.p (B ∪ C) • (e • S.g j) = e • S.g j :=
    E_cl_union S e fun j hj => hj.elim (fun h => ⟨B, Set.subset_union_left, hcl, h⟩)
      (fun h => ⟨C, Set.subset_union_right, hCcl, h⟩)
  have ha : IsIdempotentElem (e * S.p B) := E_c_idem S e he hcl
  have hb : IsIdempotentElem (e * S.p (B ∪ C)) := E_c_idem S e he hB'cl
  have hba : e * S.p (B ∪ C) * (e * S.p B) = e * S.p B :=
    E_c_mul S e he hcl Set.subset_union_left
  obtain ⟨hw, haw, hwa, hbw⟩ := E_w_facts (e * S.p B) (e * S.p (B ∪ C)) ha hb hba
  set w := e * S.p (B ∪ C) - e * S.p B * (e * S.p (B ∪ C)) with hw_def
  have hcol : ∀ j, j ∉ C → w • S.g j = 0 := by
    intro j hjC
    have hw' : w • S.g j = (e * S.p (B ∪ C)) • S.g j -
        (e * S.p B) • ((e * S.p (B ∪ C)) • S.g j) := by
      rw [hw_def, sub_smul, mul_smul (e * S.p B)]
    by_cases hjB : j ∈ B
    · have h1 : (e * S.p (B ∪ C)) • S.g j = e • S.g j := by
        rw [mul_smul, S.p_g_mem _ j (Or.inl hjB)]
      have h2 : (e * S.p B) • (e • S.g j) = e • S.g j := by
        rw [mul_smul, hcl j hjB, ← mul_smul, he.eq]
      rw [hw', h1, h2, sub_self]
    · have h1 : (e * S.p (B ∪ C)) • S.g j = 0 := by
        rw [mul_smul, S.p_g_nmem _ j (fun h => h.elim hjB hjC), smul_zero]
      rw [hw', h1, smul_zero, sub_self]
  obtain ⟨ν, hν⟩ := hCc.exists_eq_range ⟨i, hiC⟩
  have hsupp : ∀ y (m : V y), ∃ P : E, IsIdempotentElem P ∧ Module.Finite K (corner K P) ∧
      P • m = m := fun y m => by
    obtain ⟨S0, h0⟩ := S.supp y m
    exact ⟨S.p ↑S0, E_p_idem S _, S.fin S0, h0⟩
  have hs : ∀ n, w • (w • S.g (ν n)) = w • S.g (ν n) := fun n => by
    rw [← mul_smul, hw.eq]
  have hgen : ∀ y (m : V y), w • m = m → ∃ N : ℕ, ∀ h : E,
      (∀ n ≤ N, h • (w • S.g (ν n)) = w • S.g (ν n)) → h • m = m := by
    intro y m hwm
    obtain ⟨S1, hS1⟩ := S.cols y m
    obtain ⟨N, hN⟩ := E_fin_bound ν S1
    refine ⟨N, fun h hh => ?_⟩
    have key : (h * w) • m = w • m := hS1 (h * w) w fun j hj => by
      by_cases hjC : j ∈ C
      · rw [hν] at hjC
        obtain ⟨n, hnN, rfl⟩ := hN j hj hjC
        rw [mul_smul]
        exact hh n hnN
      · rw [mul_smul, hcol j hjC, smul_zero]
    rw [← hwm, ← mul_smul, key]
  obtain ⟨G, hGp, hGw, hGo, hGc⟩ :=
    D_cc V hsupp w hw (fun n => (⟨S.x (ν n), w • S.g (ν n)⟩ : Σ y, V y)) hs hgen
  have hdisj : ∀ f ∈ F, f ∉ G := by
    intro f hfF hfG
    apply (hprim f hfF).2.1
    calc f = e * S.p B * f := (hfix f hfF).symm
      _ = e * S.p B * (w * f) := by rw [(hGw f hfG).1]
      _ = (e * S.p B * w) * f := (mul_assoc _ _ _).symm
      _ = 0 := by rw [haw, zero_mul]
  refine ⟨B ∪ C, F ∪ G, ⟨hB'cl, ?_, ?_, ?_, ?_⟩, Set.subset_union_left,
    Set.subset_union_left, Or.inr hiC⟩
  · intro f hf
    rcases hf with hf | hf
    · exact hprim f hf
    · exact hGp f hf
  · intro f hf
    rcases hf with hf | hf
    · calc e * S.p (B ∪ C) * f = e * S.p (B ∪ C) * (e * S.p B * f) := by rw [hfix f hf]
        _ = e * S.p B * f := by rw [← mul_assoc, hba]
        _ = f := hfix f hf
    · calc e * S.p (B ∪ C) * f = e * S.p (B ∪ C) * (w * f) := by rw [(hGw f hf).1]
        _ = w * f := by rw [← mul_assoc, hbw]
        _ = f := (hGw f hf).1
  · exact E_indep_union (e * S.p B) w hwa F G hfix (fun f hf => (hGw f hf).1) hGo hind
  · exact E_cover_union (e * S.p B) (e * S.p (B ∪ C)) w ha hw (by rw [hw_def]; abel) F G hcov
      hGc (fun f hf => (hGp f hf).1) hdisj

theorem E_core {I Y : Type*} {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)]
    (S : Setting K E I V) (e : E) (he : IsIdempotentElem e) :
    ∃ F : Set E, (∀ f ∈ F, Prim f) ∧ (∀ f ∈ F, e * f = f) ∧
      (∀ y (T : Finset E) (m : E → V y), ↑T ⊆ F → (∀ f ∈ T, f • m f = m f) →
        ∑ f ∈ T, m f = 0 → ∀ f ∈ T, m f = 0) ∧
      (∀ y (m : V y), e • m = m → ∃ (T : Finset E) (n : E → V y), ↑T ⊆ F ∧
        (∀ f ∈ T, f • n f = n f) ∧ m = ∑ f ∈ T, n f) := by
  classical
  obtain ⟨M, -, hMax⟩ := zorn_le_nonempty₀ {z : Set I × Set E | E_Good S e z.1 z.2}
    (fun c hcs hc y hy => ⟨(⋃ z ∈ c, z.1, ⋃ z ∈ c, z.2),
      E_chain_ub S e he c (fun z hz => hcs hz) hc hy,
      fun z hz => Prod.le_def.2 ⟨fun j hj => Set.mem_iUnion₂.2 ⟨z, hz, hj⟩,
        fun f hf => Set.mem_iUnion₂.2 ⟨z, hz, hf⟩⟩⟩)
    (∅, ∅) (E_start S e)
  have hM : E_Good S e M.1 M.2 := hMax.prop
  have huniv : M.1 = Set.univ := by
    refine Set.eq_univ_of_forall fun i => ?_
    by_contra hi
    obtain ⟨B', F', hgood, hB, hF, hiB⟩ := E_step S e he M.1 M.2 hM i
    have hle := hMax.2 (show (B', F') ∈ {z : Set I × Set E | E_Good S e z.1 z.2} from hgood)
      (Prod.le_def.2 ⟨hB, hF⟩)
    exact hi ((Prod.le_def.1 hle).1 hiB)
  obtain ⟨-, h2, h3, h4, h5⟩ := hM
  rw [huniv, S.p_univ, mul_one] at h3 h5
  exact ⟨M.2, h2, h3, h4, h5⟩


end Alg

/-! Part 2: category glue -/

section Cat

universe u v w

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]

/-- `End F` acts on every value `F(y)`. -/
noncomputable instance endModule (F : C ⥤ ModuleCat.{v} K) (y : C) : Module (End F) (F.obj y) :=
  Module.compHom (F.obj y) ((ModuleCat.endRingEquiv (F.obj y)).toRingHom.comp
    { toFun := fun a : End F => a.app y
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem endModule_smul_def (F : C ⥤ ModuleCat.{v} K) (y : C) (a : End F) (m : F.obj y) :
    a • m = (a.app y).hom m := rfl


variable [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)]


omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_yoneda {X : C} {F : C ⥤ ModuleCat.{v} K} (φ : representableLeft K C X ⟶ F) {y : C}
    (f : X ⟶ y) : (φ.app y).hom f = (F.map f).hom ((φ.app X).hom (𝟙 X)) := by
  have h := congrArg (fun t => t.hom (𝟙 X)) (φ.naturality f)
  have h2 : ((representableLeft K C X).map f).hom (𝟙 X) = f := Category.id_comp f
  simp only [ModuleCat.hom_comp] at h
  exact (congrArg (φ.app y).hom h2).symm.trans h

omit [Preadditive C] [Linear K C] [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_gen {I : Type v} (R : I → C ⥤ ModuleCat.{v} K) (y : C) (m : (∐ R).obj y) :
    ∃ (S : Finset I) (r : ∀ i, (R i).obj y), m = ∑ i ∈ S, ((Sigma.ι R i).app y).hom (r i) := by
  classical
  let G := (evaluation C (ModuleCat.{v} K)).obj y
  let Z : I → ModuleCat.{v} K := fun i => (R i).obj y
  let φ : ModuleCat.of K (DirectSum I fun i => Z i) ⟶ (∐ R).obj y :=
    (ModuleCat.coprodIsoDirectSum Z).inv ≫ sigmaComparison G R
  have hφ : ∀ i (z : Z i), φ.hom (DirectSum.lof K I (fun i => Z i) i z) =
      ((Sigma.ι R i).app y).hom z := by
    intro i z
    have h1 := congrArg (fun t => t.hom z) (ModuleCat.lof_coprodIsoDirectSum_inv Z i)
    have h2 := congrArg (fun t => t.hom z) (ι_comp_sigmaComparison G R i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h1 h2
    simp only [φ, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [h1]
    exact h2
  have : IsIso φ := inferInstance
  set m' := (inv φ).hom m with hm'
  refine ⟨m'.support, fun i => m' i, ?_⟩
  have hm : m = φ.hom m' := by
    rw [hm', ← LinearMap.comp_apply, ← ModuleCat.hom_comp, IsIso.inv_hom_id]
    rfl
  rw [hm]
  conv_lhs => rw [← DirectSum.sum_support_of m']
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← DirectSum.lof_eq_of K]
  exact hφ i (m' i)

omit [Preadditive C] [Linear K C] [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_faithful' {F : C ⥤ ModuleCat.{v} K} (a b : End F)
    (h : ∀ y (m : F.obj y), a • m = b • m) : a = b := by
  apply NatTrans.ext
  funext y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact h y m

variable (K) in
noncomputable def F_g {I : Type v} (x : I → C) (i : I) :
    (∐ fun i => representableLeft K C (x i)).obj (x i) :=
  ((Sigma.ι (fun i => representableLeft K C (x i)) i).app (x i)).hom (𝟙 (x i))

variable (K) in
open Classical in
noncomputable def F_p {I : Type v} (x : I → C) (B : Set I) :
    End (∐ fun i => representableLeft K C (x i)) :=
  Sigma.desc fun i => if i ∈ B then Sigma.ι (fun i => representableLeft K C (x i)) i else 0

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
open Classical in
theorem F_ι_p {I : Type v} (x : I → C) (B : Set I) (j : I) :
    Sigma.ι (fun i => representableLeft K C (x i)) j ≫ F_p K x B =
      if j ∈ B then Sigma.ι (fun i => representableLeft K C (x i)) j else 0 := by
  simp [F_p]

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_smul_ι {I : Type v} (x : I → C) (a : End (∐ fun i => representableLeft K C (x i)))
    (j : I) {y : C} (f : x j ⟶ y) :
    a • ((Sigma.ι (fun i => representableLeft K C (x i)) j).app y).hom f =
      ((∐ fun i => representableLeft K C (x i)).map f).hom (a • F_g K x j) :=
  F_yoneda (Sigma.ι (fun i => representableLeft K C (x i)) j ≫ a) f

open Classical in
omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_p_smul_ι {I : Type v} (x : I → C) (B : Set I) (j : I) {y : C} (f : x j ⟶ y) :
    F_p K x B • ((Sigma.ι (fun i => representableLeft K C (x i)) j).app y).hom f =
      if j ∈ B then ((Sigma.ι (fun i => representableLeft K C (x i)) j).app y).hom f else 0 := by
  change ((Sigma.ι (fun i => representableLeft K C (x i)) j ≫ F_p K x B).app y).hom f = _
  rw [F_ι_p]
  split_ifs <;> rfl

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_cols {I : Type v} (x : I → C) (y : C)
    (m : (∐ fun i => representableLeft K C (x i)).obj y) :
    ∃ S : Finset I, ∀ a b : End (∐ fun i => representableLeft K C (x i)),
      (∀ j ∈ S, a • F_g K x j = b • F_g K x j) → a • m = b • m := by
  obtain ⟨S, r, rfl⟩ := F_gen _ y m
  refine ⟨S, fun a b h => ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (F_smul_ι x a j (r j)).trans ((congrArg _ (h j hj)).trans (F_smul_ι x b j (r j)).symm)

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_p_mul {I : Type v} (x : I → C) (B B' : Set I) :
    F_p K x B * F_p K x B' = F_p K x (B ∩ B') := by
  apply Sigma.hom_ext
  intro j
  change Sigma.ι _ j ≫ (F_p K x B' ≫ F_p K x B) = _
  rw [← Category.assoc, F_ι_p, F_ι_p]
  by_cases hB : j ∈ B <;> by_cases hB' : j ∈ B' <;> simp [hB, hB', F_ι_p]

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_p_univ {I : Type v} (x : I → C) : F_p K x Set.univ = 1 := by
  apply Sigma.hom_ext
  intro j
  rw [F_ι_p, if_pos (Set.mem_univ j)]
  exact (Category.comp_id _).symm

open Classical in
omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_p_g {I : Type v} (x : I → C) (B : Set I) (j : I) :
    F_p K x B • F_g K x j = if j ∈ B then F_g K x j else 0 :=
  F_p_smul_ι x B j (𝟙 (x j))

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_supp {I : Type v} (x : I → C) (y : C)
    (m : (∐ fun i => representableLeft K C (x i)).obj y) :
    ∃ S : Finset I, F_p K x ↑S • m = m := by
  obtain ⟨S, r, rfl⟩ := F_gen _ y m
  refine ⟨S, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (F_p_smul_ι x (↑S) j (r j)).trans (if_pos (Finset.mem_coe.2 hj))

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_P_mem {I : Type v} (x : I → C) (S : Finset I) (y : C)
    (n : (∐ fun i => representableLeft K C (x i)).obj y) :
    F_p K x ↑S • n ∈ ⨆ j : S,
      LinearMap.range ((Sigma.ι (fun i => representableLeft K C (x i)) j).app y).hom := by
  obtain ⟨T, r, rfl⟩ := F_gen _ y n
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have e := F_p_smul_ι (K := K) x (↑S) j (r j)
  split_ifs at e with h
  · rw [e]
    exact Submodule.mem_iSup_of_mem (⟨j, Finset.mem_coe.1 h⟩ : S) (LinearMap.mem_range_self _ _)
  · rw [e]
    exact Submodule.zero_mem _

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_corner_mul {I : Type v} (x : I → C) (S : Finset I)
    (z : End (∐ fun i => representableLeft K C (x i)))
    (hz : z ∈ corner K (F_p K x (↑S : Set I))) : z * F_p K x ↑S = z := by
  obtain ⟨w, rfl⟩ := hz
  rw [LinearMap.mulLeftRight_apply, mul_assoc, F_p_mul, Set.inter_self]

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_corner_zero {I : Type v} (x : I → C) (S : Finset I)
    (z : End (∐ fun i => representableLeft K C (x i)))
    (hz : z ∈ corner K (F_p K x (↑S : Set I))) (j : I) (hj : j ∉ S) : z • F_g K x j = 0 := by
  have e := F_p_g (K := K) x (↑S) j
  rw [if_neg (fun h => hj (Finset.mem_coe.1 h))] at e
  rw [← F_corner_mul x S z hz, mul_smul, e, smul_zero]

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_corner_mem {I : Type v} (x : I → C) (S : Finset I)
    (z : End (∐ fun i => representableLeft K C (x i)))
    (hz : z ∈ corner K (F_p K x (↑S : Set I))) (i : I) : z • F_g K x i ∈ ⨆ j : S,
      LinearMap.range ((Sigma.ι (fun i => representableLeft K C (x i)) j).app (x i)).hom := by
  obtain ⟨w, rfl⟩ := hz
  rw [LinearMap.mulLeftRight_apply, mul_assoc, mul_smul]
  exact F_P_mem x S (x i) _

omit [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)] in
theorem F_fin (hfd : LocallyFiniteDimensional K C) {I : Type v} (x : I → C) (S : Finset I) :
    Module.Finite K (corner K (F_p K x (↑S : Set I))) := by
  classical
  let N := ∐ fun i => representableLeft K C (x i)
  let P := F_p K x (↑S : Set I)
  let W : ∀ y : C, Submodule K (N.obj y) := fun y => ⨆ j : S,
      LinearMap.range ((Sigma.ι (fun i => representableLeft K C (x i)) j).app y).hom
  have hfinW : ∀ y, Module.Finite K (W y) := by
    intro y
    have : ∀ j : S, Module.Finite K ((representableLeft K C (x j)).obj y) := fun j => hfd _ _
    infer_instance
  let Φ : ∀ i : S, End N →ₗ[K] N.obj (x i) := fun i =>
    { toFun := fun z => z • F_g K x i
      map_add' := fun a b => add_smul a b _
      map_smul' := fun c z => rfl }
  let Ψ : corner K P →ₗ[K] ∀ i : S, W (x i) :=
    LinearMap.pi fun i => LinearMap.codRestrict (W (x i)) (Φ i ∘ₗ (corner K P).subtype)
      (fun z => F_corner_mem x S z.1 z.2 i)
  have hinj : Function.Injective Ψ := by
    intro z z' hzz'
    apply Subtype.ext
    apply F_faithful'
    intro y m
    obtain ⟨T, hT⟩ := F_cols x y m
    apply hT
    intro j _
    by_cases hj : j ∈ S
    · exact congrArg (fun t => ((t ⟨j, hj⟩ : W (x j)) : N.obj (x j))) hzz'
    · rw [F_corner_zero x S z.1 z.2 j hj, F_corner_zero x S z'.1 z'.2 j hj]
  have : ∀ i : S, Module.Finite K (W (x i)) := fun i => hfinW _
  exact FiniteDimensional.of_injective Ψ hinj

theorem F_glue (hfd : LocallyFiniteDimensional K C) (I : Type v) (x : I → C) :
    Nonempty (Setting K (End (∐ fun i => representableLeft K C (x i))) I
      (fun y : C => ((∐ fun i => representableLeft K C (x i)).obj y : Type v))) := by
  exact ⟨{
    x := x
    g := F_g K x
    p := F_p K x
    p_mul := F_p_mul x
    p_univ := F_p_univ x
    p_g_mem := fun B j hj => (F_p_g x B j).trans (if_pos hj)
    p_g_nmem := fun B j hj => (F_p_g x B j).trans (if_neg hj)
    supp := F_supp x
    cols := F_cols x
    faithful := fun a b h => F_faithful' a b h
    fin := F_fin hfd x }⟩


theorem G_evalIso {J : Type v} [DecidableEq J] (Q : J → C ⥤ ModuleCat.{v} K) (y : C) :
    ∃ e : (∐ Q).obj y ≅ ModuleCat.of K (DirectSum J (fun j => (Q j).obj y)),
      ∀ j, (Sigma.ι Q j).app y ≫ e.hom =
        ModuleCat.ofHom (DirectSum.lof K J (fun j => (Q j).obj y) j) := by
  let G := (evaluation C (ModuleCat.{v} K)).obj y
  refine ⟨PreservesCoproduct.iso G Q ≪≫ ModuleCat.coprodIsoDirectSum (fun j => (Q j).obj y), ?_⟩
  intro j
  have h1 : G.map (Sigma.ι Q j) ≫ (PreservesCoproduct.iso G Q).hom =
      Sigma.ι (fun j => G.obj (Q j)) j := by
    rw [← cancel_mono (PreservesCoproduct.iso G Q).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  rw [Iso.trans_hom, ← Category.assoc]
  erw [h1]
  exact ModuleCat.ι_coprodIsoDirectSum_hom _ j

theorem G1_indec {N Q : C ⥤ ModuleCat.{v} K} (f : End N) (i : Q ⟶ N) (r : N ⟶ Q)
    (hir : i ≫ r = 𝟙 Q) (hri : r ≫ i = f) (hf : Prim f) : Indecomposable Q := by
  obtain ⟨-, hf0, hprim⟩ := hf
  refine ⟨?_, ?_⟩
  · intro hQ
    apply hf0
    rw [← hri]
    rw [hQ.eq_of_tgt r 0, Limits.zero_comp]
  · intro Y Z φ
    set u : Q ⟶ Q := φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv with hu
    have hu2 : u ≫ u = u := by simp [hu]
    let h : End N := r ≫ u ≫ i
    have hh : IsIdempotentElem h := by
      show (r ≫ u ≫ i) ≫ (r ≫ u ≫ i) = r ≫ u ≫ i
      simp only [Category.assoc]
      rw [reassoc_of% hir, reassoc_of% hu2]
    have h1 : f * h = h := by
      show (r ≫ u ≫ i) ≫ f = r ≫ u ≫ i
      rw [← hri]; simp only [Category.assoc]; rw [reassoc_of% hir]
    have h2 : h * f = h := by
      show f ≫ (r ≫ u ≫ i) = r ≫ u ≫ i
      rw [← hri]; simp only [Category.assoc]; rw [reassoc_of% hir]
    have hu' : u = i ≫ h ≫ r := by
      show u = i ≫ (r ≫ u ≫ i) ≫ r
      simp only [Category.assoc]; rw [reassoc_of% hir, hir]; simp
    rcases hprim h hh h1 h2 with h0 | hfh
    · left
      rw [IsZero.iff_id_eq_zero]
      have : (biprod.inl ≫ φ.inv) ≫ u ≫ (φ.hom ≫ biprod.fst) = 𝟙 Y := by simp [hu]
      rw [← this, hu', h0]
      simp
    · right
      rw [IsZero.iff_id_eq_zero]
      have hu1 : u = 𝟙 Q := by
        rw [hu', hfh, ← hri]; simp only [Category.assoc]; rw [reassoc_of% hir, hir]
      have : (biprod.inr ≫ φ.inv) ≫ u ≫ (φ.hom ≫ biprod.snd) = 𝟙 Z := by simp [hu1]
      rw [← this, hu]
      simp

theorem G2_iso {N P : C ⥤ ModuleCat.{v} K} (J : Type v) (Q : J → C ⥤ ModuleCat.{v} K)
    (i : ∀ j, Q j ⟶ N) (r : ∀ j, N ⟶ Q j) (hir : ∀ j, i j ≫ r j = 𝟙 _)
    (iP : P ⟶ N) (rP : N ⟶ P) (hP : iP ≫ rP = 𝟙 P) (hIm : ∀ j, i j ≫ rP ≫ iP = i j)
    (indep : ∀ y (T : Finset J) (q : ∀ j, (Q j).obj y),
      ∑ j ∈ T, ((i j).app y).hom (q j) = 0 → ∀ j ∈ T, q j = 0)
    (cover : ∀ y (m : N.obj y), ((rP ≫ iP).app y).hom m = m →
      ∃ (T : Finset J) (q : ∀ j, (Q j).obj y), m = ∑ j ∈ T, ((i j).app y).hom (q j)) :
    Nonempty (P ≅ ∐ Q) := by
  classical
  let α : ∐ Q ⟶ P := Sigma.desc (fun j => i j ≫ rP)
  suffices IsIso α from ⟨(asIso α).symm⟩
  have : ∀ y, IsIso (α.app y) := by
    intro y
    obtain ⟨e, he⟩ := G_evalIso Q y
    let β := e.inv ≫ α.app y
    have hβ : ∀ j (q : (Q j).obj y),
        β.hom (DirectSum.lof K J (fun j => (Q j).obj y) j q) = (rP.app y).hom (((i j).app y).hom q) := by
      intro j q
      have h2 : ModuleCat.ofHom (DirectSum.lof K J (fun j => (Q j).obj y) j) ≫ e.inv =
          (Sigma.ι Q j).app y := by
        rw [← he j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h3 : ModuleCat.ofHom (DirectSum.lof K J (fun j => (Q j).obj y) j) ≫ β =
          (i j).app y ≫ rP.app y := by
        simp only [β]
        rw [← Category.assoc, h2, ← NatTrans.comp_app, Sigma.ι_desc, NatTrans.comp_app]
      exact congrArg (fun g => g.hom q) h3
    have hβsum : ∀ x : DirectSum J (fun j => (Q j).obj y), β.hom x =
        ∑ j ∈ x.support, (rP.app y).hom (((i j).app y).hom (x j)) := by
      intro x
      conv_lhs => rw [← DirectSum.sum_support_of x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hβ j (x j)
    have hbij : Function.Bijective β.hom := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        rw [hβsum] at hx
        have h4 : ∑ j ∈ x.support, ((i j).app y).hom (x j) = 0 := by
          have := congrArg (iP.app y).hom hx
          rw [map_sum, map_zero] at this
          rw [← this]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := congrArg (fun g => (g.app y).hom (x j)) (hIm j)
          simpa using this.symm
        ext j
        by_cases hj : j ∈ x.support
        · simpa using indep y x.support (fun j => x j) h4 j hj
        · simpa using hj
      · intro p0
        have hm : ((rP ≫ iP).app y).hom ((iP.app y).hom p0) = (iP.app y).hom p0 := by
          have := congrArg (fun g => (g.app y).hom p0) hP
          simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
            NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply] at this ⊢
          rw [this]
        obtain ⟨T, q, hq⟩ := cover y _ hm
        refine ⟨∑ j ∈ T, DirectSum.lof K J (fun j => (Q j).obj y) j (q j), ?_⟩
        rw [map_sum]
        simp only [hβ]
        rw [← map_sum, ← hq]
        have := congrArg (fun g => (g.app y).hom p0) hP
        simpa using this
    have hβiso : IsIso β := (ConcreteCategory.isIso_iff_bijective β).mpr hbij
    have hα : α.app y = e.hom ≫ β := by simp [β]
    rw [hα]
    infer_instance
  exact NatIso.isIso_of_isIso_app α


end Cat

section Main

universe u v w

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
variable [HasCoproducts.{v} (C ⥤ ModuleCat.{v} K)]

theorem M_main (hfd : LocallyFiniteDimensional K C) (M P : C ⥤ ModuleCat.{v} K)
    (hM : IsCoproductOfRepresentables K C M) (hPM : IsDirectSummand K C P M) :
    HasIndecomposableDecomposition K C P := by
  obtain ⟨I, x, ⟨ψ⟩⟩ := hM
  obtain ⟨Q0, ⟨φ⟩⟩ := hPM
  obtain ⟨S⟩ := F_glue hfd I x
  set N := ∐ fun i => representableLeft K C (x i) with hN
  let iP : P ⟶ N := biprod.inl ≫ φ.inv ≫ ψ.hom
  let rP : N ⟶ P := ψ.inv ≫ φ.hom ≫ biprod.fst
  have hP : iP ≫ rP = 𝟙 P := by simp [iP, rP]
  let e : End N := rP ≫ iP
  have he : IsIdempotentElem e := by
    show (rP ≫ iP) ≫ (rP ≫ iP) = rP ≫ iP
    rw [Category.assoc, ← Category.assoc iP, hP, Category.id_comp]
  obtain ⟨F, hPrim, heF, hInd, hCov⟩ := E_core S e he
  have split : ∀ f : F, ∃ (Qf : C ⥤ ModuleCat.{v} K) (i : Qf ⟶ N) (r : N ⟶ Qf),
      i ≫ r = 𝟙 Qf ∧ r ≫ i = f.1 := fun f =>
    IsIdempotentComplete.idempotents_split N f.1 (hPrim f.1 f.2).1
  choose Qf ii rr hir hri using split
  have hii : ∀ f : F, ii f ≫ (f.1 : N ⟶ N) = ii f := fun f => by
    rw [← hri f, ← Category.assoc, hir f, Category.id_comp]
  -- smallness of F
  have hne : ∀ f : F, ∃ j : I, f.1 • S.g j ≠ 0 := by
    intro f
    by_contra hcon
    push_neg at hcon
    apply (hPrim f.1 f.2).2.1
    apply S.faithful
    intro y m
    obtain ⟨T, hT⟩ := S.cols y m
    rw [zero_smul]
    have := hT f.1 0 (fun j _ => by rw [hcon j, zero_smul])
    rw [this, zero_smul]
  choose jf hjf using hne
  have hinj : Function.Injective
      (fun f : F => (⟨jf f, f.1 • S.g (jf f)⟩ : Σ j : I, (N.obj (S.x j) : Type v))) := by
    classical
    intro f f' h
    by_contra hne
    have hff : f.1 ≠ f'.1 := fun h' => hne (Subtype.ext h')
    have h0 := hjf f
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    generalize jf f = a at h1 h2 h0
    generalize jf f' = b at h1 h2
    subst h1
    have h3 := eq_of_heq h2
    apply h0
    have hsub : (↑({f.1, f'.1} : Finset (End N)) : Set (End N)) ⊆ F := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact f.2
      · exact f'.2
    have hidf : f.1 * f.1 = f.1 := (hPrim f.1 f.2).1
    have hidf' : f'.1 * f'.1 = f'.1 := (hPrim f'.1 f'.2).1
    have key := hInd (S.x a) {f.1, f'.1}
      (fun z => if z = f.1 then f.1 • S.g a else -(f.1 • S.g a)) hsub ?_ ?_ f.1
      (Finset.mem_insert_self _ _)
    · simpa using key
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [if_true]
        rw [smul_smul, hidf]
      · simp only [if_neg (Ne.symm hff)]
        rw [smul_neg, h3, smul_smul, hidf']
    · rw [Finset.sum_pair hff]
      simp [if_neg (Ne.symm hff)]
  have : Small.{v} F := small_of_injective hinj
  let eqv : F ≃ Shrink.{v} F := equivShrink F
  refine ⟨Shrink.{v} F, fun j => Qf (eqv.symm j), ?_, fun j =>
    G1_indec _ (ii (eqv.symm j)) (rr (eqv.symm j)) (hir _) (hri _) (hPrim _ (eqv.symm j).2)⟩
  refine G2_iso (Shrink.{v} F) (fun j => Qf (eqv.symm j)) (fun j => ii (eqv.symm j))
    (fun j => rr (eqv.symm j)) (fun j => hir _) iP rP hP ?_ ?_ ?_
  · intro j
    show ii (eqv.symm j) ≫ e = ii (eqv.symm j)
    have h1 : (eqv.symm j).1 ≫ e = (eqv.symm j).1 := heF _ (eqv.symm j).2
    rw [← hii, Category.assoc, h1]
  · intro y T q hsum j hj
    classical
    let fj : Shrink.{v} F → End N := fun j => (eqv.symm j).1
    have fj_inj : Function.Injective fj := fun a b h =>
      eqv.symm.injective (Subtype.ext h)
    let m : End N → (N.obj y : Type v) := fun z =>
      ∑ j' ∈ T, if fj j' = z then ((ii (eqv.symm j')).app y).hom (q j') else 0
    have hm : ∀ j ∈ T, m (fj j) = ((ii (eqv.symm j)).app y).hom (q j) := by
      intro j hj
      simp only [m]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg]
        exact fun h => hb (fj_inj h)
      · intro h; exact absurd hj h
    have key := hInd y (T.image fj) m ?_ ?_ ?_ (fj j) (Finset.mem_image_of_mem _ hj)
    · rw [hm j hj] at key
      have h2 := congr_arg ((rr (eqv.symm j)).app y).hom key
      rw [map_zero] at h2
      rw [← h2]
      have h3 := congr_arg (fun t => (t.app y).hom (q j)) (hir (eqv.symm j))
      simpa using h3.symm
    · intro z hz
      obtain ⟨j0, _, rfl⟩ := Finset.mem_image.mp hz
      exact (eqv.symm j0).2
    · intro z _
      simp only [m, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      split_ifs with h
      · rw [← h, endModule_smul_def]
        have h3 := congr_arg (fun t => (t.app y).hom (q j')) (hii (eqv.symm j'))
        simpa using h3
      · exact smul_zero _
    · rw [Finset.sum_image (fun a _ b _ h => fj_inj h)]
      rw [Finset.sum_congr rfl hm]
      exact hsum
  · intro y m hm
    classical
    obtain ⟨T, n, hT, hfix, hmT⟩ := hCov y m hm
    refine ⟨(T.subtype (· ∈ F)).map eqv.toEmbedding,
      fun j => ((rr (eqv.symm j)).app y).hom (n (eqv.symm j).1), ?_⟩
    rw [Finset.sum_map]
    have h1 : ∀ z ∈ T.subtype (· ∈ F),
        ((ii (eqv.symm (eqv.toEmbedding z))).app y).hom
          (((rr (eqv.symm (eqv.toEmbedding z))).app y).hom (n (eqv.symm (eqv.toEmbedding z)).1))
          = n z.1 := by
      intro z hz
      have hzT : z.1 ∈ T := (Finset.mem_subtype.mp hz)
      have hgen : ∀ w : F, ((ii w).app y).hom (((rr w).app y).hom (n w.1)) =
          (w.1 : End N) • n w.1 := by
        intro w
        rw [endModule_smul_def]
        have h3 := congr_arg (fun t => (t.app y).hom (n w.1)) (hri w)
        simpa using h3
      rw [hgen]
      have hz' : eqv.symm (eqv.toEmbedding z) = z := by simp
      rw [hz']
      exact hfix z.1 hzT
    rw [Finset.sum_congr rfl h1, Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
    · exact hmT
    · intro z hz; exact hT hz

end Main

end OMA.P_mo_484529

theorem OMA.solution : type_of% @OMA.S_mo_484529.main := by
  intro K _ C _ _ _ _ hfd M P _ hM hPM
  exact OMA.P_mo_484529.M_main hfd M P hM hPM
