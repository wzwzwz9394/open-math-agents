import OMAStatements.S_mo_431208
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431208

section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {x d : Module.End k V}

lemma comm (h : Supported x d) (v : V) : x (d v) = d (x v) - v :=
  eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 (by simpa using LinearMap.congr_fun h.1 v)).symm

lemma x_dpow (h : Supported x d) (u : V) (hu : x u = 0) (n : ℕ) :
    x ((d ^ (n + 1)) u) = -(((n : k) + 1) • (d ^ n) u) := by
  induction n with
  | zero => simp [comm h, hu]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, comm h, ih, map_neg, map_smul, ← Module.End.mul_apply,
      ← pow_succ']
    push_cast
    module

/-- the comparison map -/
noncomputable def E (x d : Module.End k V) : (ℕ →₀ LinearMap.ker x) →ₗ[k] V :=
  Finsupp.lsum k (fun n => (d ^ n) ∘ₗ (LinearMap.ker x).subtype)

lemma E_single (n : ℕ) (u : LinearMap.ker x) : E x d (Finsupp.single n u) = (d ^ n) u.1 := by
  simp [E]

/-- antiderivative -/
noncomputable def S (K : Type) [AddCommGroup K] [Module k K] : (ℕ →₀ K) →ₗ[k] (ℕ →₀ K) :=
  Finsupp.lsum k (fun n => ((n : k) + 1)⁻¹ • Finsupp.lsingle (n + 1))

/-- shift -/
noncomputable def T (K : Type) [AddCommGroup K] [Module k K] : Module.End k (ℕ →₀ K) :=
  Finsupp.lsum k (fun n => (n : k) • Finsupp.lsingle (n - 1))

lemma E_S [CharZero k] (h : Supported x d) (f : ℕ →₀ LinearMap.ker x) :
    x (E x d (S (k := k) _ f)) = -E x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_comm]
  | single n u => simp [S, E_single, x_dpow h, Nat.cast_add_one_ne_zero]

lemma S_T [CharZero k] (K : Type) [AddCommGroup K] [Module k K] :
    S (k := k) K ∘ₗ T K + Finsupp.lsingle 0 ∘ₗ Finsupp.lapply 0 = LinearMap.id :=
  Finsupp.lhom_ext fun n u => by cases n <;> simp [S, T, Nat.cast_add_one_ne_zero]

lemma E_inj [CharZero k] (h : Supported x d) : Function.Injective (E x d) := by
  rw [injective_iff_map_eq_zero]
  intro f
  obtain ⟨N, hN⟩ : ∃ N, (T (k := k) _ ^ N) f = 0 := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by simp [Module.End.pow_map_zero_of_le le_self_add ha,
        Module.End.pow_map_zero_of_le le_add_self hb]⟩
    | single n u =>
      refine ⟨n + 1, ?_⟩
      induction n generalizing u with
      | zero => simp [T]
      | succ n ih =>
        rw [pow_succ, Module.End.mul_apply]
        simp_all [T]
  intro hf
  induction N generalizing f with
  | zero => simpa using hN
  | succ N ih =>
    have h2 := LinearMap.congr_fun (S_T (k := k) _) f
    simp at h2
    have h1 := congrArg (x ∘ E x d) h2
    simp [E_S h, E_single, hf] at h1
    rw [ih _ (by simpa [pow_succ] using hN) h1, map_zero, zero_add] at h2
    rw [← h2] at hf ⊢
    simpa [E_single] using hf

lemma E_surj [CharZero k] (h : Supported x d) : Function.Surjective (E x d) := by
  intro v
  obtain ⟨n, hn⟩ := h.2 v
  induction n generalizing v with
  | zero => exact ⟨0, by simpa using hn.symm⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (x v) (by simpa [pow_succ] using hn)
    have hk : v + E x d (S (k := k) _ g) ∈ LinearMap.ker x := by simp [E_S h, hg]
    exact ⟨Finsupp.single 0 ⟨_, hk⟩ - S (k := k) _ g, by simp [E_single]⟩

lemma x_surj [CharZero k] (h : Supported x d) : Function.Surjective x := by
  intro v
  obtain ⟨g, rfl⟩ := E_surj h v
  exact ⟨-E x d (S (k := k) _ g), by simp [E_S h]⟩

end

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_431208.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _ V _ _ x d h
    exact ⟨x_surj h, LinearEquiv.ofBijective (E x d) ⟨E_inj h, E_surj h⟩, E_single⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ xU dU xV _ _ _ hU hV _ f g fx fd gx _ gf
    constructor
    · intro H v hv hg
      obtain ⟨u, rfl⟩ := H v hg
      have hx : ∀ w ∈ LinearMap.ker f, xU w ∈ LinearMap.ker f := fun w (h : f w = 0) => by
        simp [fx, h]
      have hd : ∀ w ∈ LinearMap.ker f, dU w ∈ LinearMap.ker f := fun w (h : f w = 0) => by
        simp [fd, h]
      obtain ⟨⟨w, hw : f w = 0⟩, hw'⟩ := x_surj (x := xU.restrict hx) (d := dU.restrict hd)
        ⟨LinearMap.ext fun w => Subtype.ext (by simpa using LinearMap.congr_fun hU.1 w),
          fun w => (hU.2 w).imp fun n hn => Subtype.ext (by rw [Module.End.pow_restrict n hx]; exact hn)⟩
        ⟨xU u, by simp [fx, hv]⟩
      exact ⟨u - w, by rw [map_sub, sub_eq_zero]; exact (congrArg Subtype.val hw').symm,
        by simp [hw]⟩
    · intro H v hg
      obtain ⟨n, hn⟩ := hV.2 v
      induction n generalizing v with
      | zero => exact ⟨0, by simpa using hn.symm⟩
      | succ n ih =>
        obtain ⟨u', hu'⟩ := ih (xV v) (by simp [gx, hg]) (by simpa [pow_succ] using hn)
        obtain ⟨u, rfl⟩ := x_surj hU u'
        obtain ⟨w, -, hw⟩ := H (v - f u) (by simp [← fx, hu']) (by simp [hg, gf])
        exact ⟨w + u, by simp [hw]⟩
  · intro R M _ _ _ s hs hM
    obtain ⟨m, hm, hk⟩ : ∃ m : M, m ≠ 0 ∧ ∀ r ∈ s, r • m = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hM
      | insert a s _ ih =>
        obtain ⟨m, hm, hk⟩ := ih fun r hr => hs r (by simp [hr])
        obtain ⟨n, hn⟩ := hs a (by simp) m
        induction n generalizing m with
        | zero => simp_all
        | succ n ih =>
          by_cases h : a • m = 0
          · exact ⟨m, hm, by simp_all⟩
          · exact ih _ h (fun r hr => by rw [smul_comm, hk r hr, smul_zero])
              (by rwa [smul_smul, ← pow_succ])
    exact ⟨m, hm, fun r hr =>
      (Ideal.span_le (I := LinearMap.ker (LinearMap.toSpanSingleton R M m))).2 hk hr⟩
