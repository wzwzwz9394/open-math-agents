import OMAReductions.R_mo_385398_R1

-- Credit: @thematthewdunlop-cpu

/-!
# Equal masses for the cyclic Fourier expansion of the path determinant

Fan Ge, MathOverflow 385398, even-dimensional nonvanishing.
Source: https://mathoverflow.net/questions/385398

Add one coordinate to close the path into a cycle. Label the edges of
the complete graph by frequencies, then square the symmetrized product
of their Fourier differences. Before applying the path operator, every
nonzero residue of the sum of the labels has the same total weight.
The zero residue has no weight. The path operator adds a factor per label.
Its real projection has a sign specified by the sum of the labels.

This leaves an estimate comparing two sums of normalized nonnegative
terms. The two signs genuinely occur. As explained in LTS note #2877533,
even the net contribution from one residue can disagree in sign with
that from another residue when n = 12.

The permanent certificate used in the first step is due to @Ho2ru
(LTS notes #2657230 and #2657244), with a weighted extension of the
pairing in #2657869. The staircase coefficient observation is due to
Max Alekseyev and Fedor Petrov. The parent reduction is by @KoaOkano.
-/

namespace OMA.R_mo_385398_R1_H1_R1

open Finset
open OMA.S_mo_385398 (D)

/-- Testing the alternating determinant by its Fourier expansion over edge labelings. -/
def H1 : Prop := ∀ (n : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ (n+1) → D n = 0 →
  let E := Σ i : Fin n, {j : Fin n // i < j}
  let K := fun f : E → Fin (n+1) =>
    ∑ σ : Equiv.Perm E, ∏ e : E,
      ((ζ ^ (σ e).2.val.val) ^ (f e).val - (ζ ^ (σ e).1.val) ^ (f e).val)
  (∑ f : E → Fin (n+1), ‖K f‖^2 * (∏ e, (1 - ζ ^ (f e).val)).re) = 0

/-- Forbidden labelings and equality of the squared masses across nonzero residues. -/
def H2 : Prop := ∀ (n : ℕ) (ζ : ℂ), Even n → 0 < n → IsPrimitiveRoot ζ (n+1) →
  let E := Σ i : Fin n, {j : Fin n // i < j}
  let K := fun f : E → Fin (n+1) =>
    ∑ σ : Equiv.Perm E, ∏ e : E,
      ((ζ ^ (σ e).2.val.val) ^ (f e).val - (ζ ^ (σ e).1.val) ^ (f e).val)
  let w := fun f : E → Fin (n+1) => ∑ e, (f e).val
  let r := fun f : E → Fin (n+1) =>
    (⟨w f % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1))
  let A := fun a : Fin (n+1) => ∑ f : E → Fin (n+1), if r f = a then ‖K f‖^2 else 0
  (∀ f : E → Fin (n+1), (n+1) ∣ w f ∨ (∃ e, (f e).val = 0) → K f = 0) ∧
  (∀ a b : Fin (n+1), a ≠ 0 → b ≠ 0 → A a = A b)

/-- Exact real projection. The class determines the cosine, the quotient determines the sign change. -/
def H3 : Prop := ∀ m : ℕ, Odd m → ∀ (ι : Type) [Fintype ι] (f : ι → Fin m),
  (∀ i, 0 < (f i).val) → (¬ m ∣ ∑ i, (f i).val) →
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / m)
  let w := ∑ i, (f i).val
  let c := Real.cos (Real.pi * ↑(w % m) / m - ↑(Fintype.card ι) * (Real.pi/2))
  c ≠ 0 ∧ (∏ i, (1 - ζ ^ (f i).val)).re =
    c * (-1 : ℝ)^(w / m) * ∏ i, ‖1 - ζ ^ (f i).val‖

/-- Remaining estimate. In each residue class use its normalized squared mass.
Compare the two nonnegative sums partitioned by the sign of the projection. -/
def H4 : Prop := ∀ n : ℕ, Even n → 6 ≤ n →
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n+1 : ℕ))
  let E := Σ i : Fin n, {j : Fin n // i < j}
  let K := fun f : E → Fin (n+1) =>
    ∑ σ : Equiv.Perm E, ∏ e : E,
      ((ζ ^ (σ e).2.val.val) ^ (f e).val - (ζ ^ (σ e).1.val) ^ (f e).val)
  let w := fun f : E → Fin (n+1) => ∑ e, (f e).val
  let r := fun f : E → Fin (n+1) =>
    (⟨w f % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1))
  let A := fun a : Fin (n+1) => ∑ f : E → Fin (n+1), if r f = a then ‖K f‖^2 else 0
  let c := fun a : Fin (n+1) =>
    Real.cos (Real.pi * a.val / ↑(n+1 : ℕ) - ↑(Fintype.card E) * (Real.pi/2))
  let q := fun f : E → Fin (n+1) => c (r f) * (-1 : ℝ) ^ (w f / (n+1))
  let b := fun f : E → Fin (n+1) =>
    ‖K f‖^2 * (|c (r f)| * ∏ e, ‖1 - ζ ^ (f e).val‖) / A (r f)
  (∑ f : E → Fin (n+1), if 0 < q f then b f else 0) ≠
  (∑ f : E → Fin (n+1), if q f < 0 then b f else 0)

/-- Pointwise separation into positive and negative parts after normalizing.
The uniformity assumption can be confined to labelings of nonzero weight. -/
lemma separate {F : Type} [Fintype F] (m b c y a : F → ℝ) (u : F → ℕ) (t : ℝ)
    (h : ∀ f, m f ≠ 0 → a f = t ∧ c f ≠ 0 ∧ y f = c f * (-1 : ℝ)^(u f) * b f)
    (hz : (∑ f, m f * y f) = 0) :
    (∑ f, if 0 < c f * (-1 : ℝ)^(u f) then m f * (|c f| * b f) / a f else 0) =
    (∑ f, if c f * (-1 : ℝ)^(u f) < 0 then m f * (|c f| * b f) / a f else 0) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have eqz : (∑ f, m f * y f / t) = 0 := by rw [← sum_div, hz, zero_div]
  refine Eq.trans ?_ eqz
  refine sum_congr rfl fun f _ => ?_
  by_cases hm : m f = 0
  · simp [hm]
  obtain ⟨ha,hc,hy⟩ := h f hm
  let q := c f * (-1 : ℝ)^(u f)
  have ne : q ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (by norm_num))
  have absq : |q| = |c f| := by simp [q, abs_mul]
  rw [ha, hy, ← absq]
  rcases lt_or_gt_of_ne ne with hq | hq
  · rw [if_neg (not_lt.mpr hq.le), if_pos hq, abs_of_neg hq]
    unfold q
    ring
  · rw [if_pos hq, if_neg (not_lt.mpr hq.le), abs_of_pos hq, sub_zero]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_385398_R1.H1 := by
  intro hs hw hc he k hk
  apply (OMA.R_mo_385398_R1.nonzero_iff _).mp
  intro hz
  let n := 2*k
  have hn : Even n := ⟨k, by unfold n; omega⟩
  have hn6 : 6 ≤ n := by unfold n; omega
  have ho : Odd (n+1) := ⟨k,rfl⟩
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n+1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (n+1) :=
    Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)
  let E := Σ i : Fin n, {j : Fin n // i < j}
  let K := fun f : E → Fin (n+1) =>
    ∑ σ : Equiv.Perm E, ∏ e : E,
      ((ζ ^ (σ e).2.val.val) ^ (f e).val - (ζ ^ (σ e).1.val) ^ (f e).val)
  let w := fun f : E → Fin (n+1) => ∑ e, (f e).val
  let r := fun f : E → Fin (n+1) =>
    (⟨w f % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n+1))
  let A := fun a : Fin (n+1) => ∑ f : E → Fin (n+1), if r f = a then ‖K f‖^2 else 0
  let c := fun a : Fin (n+1) =>
    Real.cos (Real.pi * a.val / ↑(n+1 : ℕ) - ↑(Fintype.card E) * (Real.pi/2))
  let j : Fin (n+1) := ⟨1,by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]
  obtain ⟨kill,uniform⟩ := hw n ζ hn (by omega) hζ
  apply he n hn hn6
  refine separate (F := E → Fin (n+1)) (fun f => ‖K f‖^2)
    (fun f => ∏ e, ‖1 - ζ ^ (f e).val‖) (fun f => c (r f))
    (fun f => (∏ e, (1 - ζ ^ (f e).val)).re) (fun f => A (r f))
    (fun f => w f / (n+1)) (A j) ?_ (hs n ζ hζ hz)
  intro f hf
  have nz : K f ≠ 0 := fun eq => hf (by simp [eq])
  have hd : ¬ (n+1) ∣ w f := fun h => nz (kill f (Or.inl h))
  have hp (e : E) : 0 < (f e).val := Nat.pos_of_ne_zero fun h => nz (kill f (Or.inr ⟨e,h⟩))
  have hr : r f ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h))
  exact ⟨uniform (r f) j hr hj, hc (n+1) ho E f hp hd⟩

end OMA.R_mo_385398_R1_H1_R1
