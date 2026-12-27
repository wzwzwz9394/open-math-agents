import OMAStatements.S_oeis_a401735

-- Reduction oeis-a401735.R3 of A401735
-- Credit: @billylubanski
-- Source: https://oeis.org/A401735 (Alper Ferudun)
-- The Lean statement is due to @max-otc. See @masmt555's R1 for the
-- periodic strip approach and @bjquinn's R2 for threshold sets.

/-!
# A count of common steps in two projections

Keep just the off-diagonal positions of a single color k in [0,n]^2.
Project these positions separately to columns U and signed gaps ±G,
adjoining zero to the gaps. A k-witness preserves each projection of
a higher-colored point, using two different earlier corners.

If x > y, each color c in [k,T(x,y)) forces a distinct positive step d.
It is both a difference of columns and the step of a progression of
signed gaps with center x-y. Thus the number of such steps bounds the
excess over k, uniformly for all x,y in the prefix. This part does not
assume the conjecture. In particular the two projections never have
to be realized by the same cells.

H1 is a bounded check through the first diagonal 10. H2 asks for an
upper bound on the common steps when the previous diagonal record is
at least 10. The two projections in H2 are computed from exact color k.
The count is a sufficient condition, potentially stronger than the
original question. The simplest test takes k equal to the record.
-/

namespace OMA.R_oeis_a401735_R3
open OMA.S_oeis_a401735 Finset
open scoped Classical
variable {T : ℕ → ℕ → ℕ}

-- Lower-color witnesses as in @DevinWatson #117273 and @masmt555 #128309,
-- also used in the earlier work on diagonal records.
theorem mex_witness (hT : IsT T) {x y c : ℕ} (hc : c < T x y) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c := by
  by_contra h
  apply hc.not_ge
  rw [hT x y]
  exact Nat.sInf_le h

theorem mex_free (hT : IsT T) (x y : ℕ) :
    ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x - d) y = T x y ∧ T x (y - d) = T x y ∧ T (x - d) (y - d) = T x y := by
  change T x y ∈ {c : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
    T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c}
  rw [hT x y]
  refine Nat.sInf_mem ?_
  refine ⟨(Finset.range (x + 1)).sup (fun k => T k y) + 1, ?_⟩
  rintro ⟨d, _, _, he, _, _⟩
  have hle : T (x - d) y ≤ (Finset.range (x + 1)).sup (fun k => T k y) :=
    Finset.le_sup (f := fun k => T k y) (Finset.mem_range.mpr (by omega))
  omega

theorem T_symm (hT : IsT T) (x y : ℕ) : T x y = T y x := by
  suffices hs : ∀ n a b : ℕ, a + b = n → T a b = T b a from hs _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (a b : ℕ) (hab : a + b = n) : T a b ≤ T b a := by
      by_contra! hlt
      obtain ⟨d, hd, hd', h₁, h₂, h₃⟩ := mex_witness hT hlt
      apply mex_free hT b a
      refine ⟨d, hd, by rwa [min_comm], ?_, ?_, ?_⟩
      · exact (ih ((b - d) + a) (by omega) _ _ rfl).trans h₂
      · exact (ih (b + (a - d)) (by omega) _ _ rfl).trans h₁
      · exact (ih ((b - d) + (a - d)) (by omega) _ _ rfl).trans h₃
    exact fun a b hab => Nat.le_antisymm (aux a b hab) (aux b a (by omega))

/-- A cell above threshold k leaves two exact-k traces. They need not
coincide. One retains its column and the other its positive gap. -/
theorem traces (hT : IsT T) {n k a b : ℕ} (ha : a ≤ n) (hb : b < a)
    (ht : k ≤ T a b) :
    (∃ z < a, T a z = k) ∧
    (∃ u ≤ n, ∃ v < u, u - v = a - b ∧ T u v = k) := by
  rcases ht.eq_or_lt with e|lt
  · exact ⟨⟨b, hb, e.symm⟩, a, ha, b, hb, rfl, e.symm⟩
  obtain ⟨d, hd, h, _, hv, hw⟩ := mex_witness hT lt
  exact ⟨⟨b-d, by omega, hv⟩, a-d, by omega, b-d, by omega, by omega, hw⟩

/-- Each color between k and the color of a strict off-diagonal cell
requires a different common step of the two projected sets. The bound
works at every threshold k, with no hypothesis on diagonal records. -/
theorem projection_bound (hT : IsT T) {x y n : ℕ} (hy : y < x)
    (hx : x ≤ n) (k : ℕ) :
  let U := fun a : ℕ => ∃ b < a, T a b = k
  let G := fun r : ℕ => r = 0 ∨ ∃ a ≤ n, ∃ b < a, a - b = r ∧ T a b = k
  let S := (Icc 1 n).filter fun d =>
    (∃ v ≤ n, d ≤ v ∧ U v ∧ U (v - d)) ∧
    (∃ g : ℕ, 0 < g ∧ G g ∧ G (g+d) ∧ G (g-d + (d-g)))
  T x y ≤ k + S.card := by
  intro U G S
  have sub : Ico k (T x y) ⊆ S.image (fun d => T (x-d) (y-d)) := by
    intro c hc
    obtain ⟨lo, hi⟩ := mem_Ico.mp hc
    obtain ⟨d, hd, hd', hA, hB, hC⟩ := mex_witness hT hi
    have g₁ : x-y = x-d-(y-d) := by omega
    have g₂ : x-y+d = x-(y-d) := by omega
    have tB := traces hT hx (show y-d < x by omega) (le_trans lo hB.ge)
    have tC := traces hT (show x-d ≤ n by omega) (show y-d < x-d by omega)
      (le_trans lo hC.ge)
    have hG : G (x-y-d + (d-(x-y))) := by
      rcases lt_trichotomy (x-d) y with e|e|e
      · have q := (traces hT (show y ≤ n by omega) e
          (le_trans lo ((T_symm hT y (x-d)).trans hA).ge)).2
        rw [show x-y-d + (d-(x-y)) = y-(x-d) by omega]
        exact Or.inr q
      · exact Or.inl (by omega)
      · have q := (traces hT (show x-d ≤ n by omega) e (le_trans lo hA.ge)).2
        rw [show x-y-d + (d-(x-y)) = x-d-y by omega]
        exact Or.inr q
    refine mem_image.mpr ⟨d, ?_, hC⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, by omega⟩, ?_, ?_⟩
    · exact ⟨x, hx, by omega, tB.1, tC.1⟩
    · refine ⟨x-y, by omega, ?_, ?_, hG⟩
      · rw [g₁]
        exact Or.inr tC.2
      · rw [g₂]
        exact Or.inr tB.2
  have cnt := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at cnt
  omega

/-- The first 11 colors. A finite check suffices, since the value at
(239,239) puts all larger columns in the regime of H2. -/
def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsT T → 10 ≤ T 239 239 ∧
    ∀ x y : ℕ, x ≤ 239 → y < x → T x y ≤ (range x).sup (fun i => T i i)

/-- A one-dimensional counting test. U records the columns of color k
strictly below the diagonal, G the absolute gaps there with zero adjoined.
S intersects positive differences of U with steps of three-term
progressions centered above zero in the signed gap set. In particular
one can try k = M and prove these step sets disjoint. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsT T → ∀ n : ℕ,
    let M := (range n).sup (fun i => T i i)
    10 ≤ M → ∃ k : ℕ,
      let U := fun a : ℕ => ∃ b < a, T a b = k
      let G := fun r : ℕ => r = 0 ∨ ∃ a ≤ n, ∃ b < a, a - b = r ∧ T a b = k
      let S := (Icc 1 n).filter fun d =>
        (∃ v ≤ n, d ≤ v ∧ U v ∧ U (v - d)) ∧
        (∃ g : ℕ, 0 < g ∧ G g ∧ G (g+d) ∧ G (g-d + (d-g)))
      k + S.card ≤ M

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401735.main := by
  intro h₁ h₂ A hA x y h
  obtain ⟨base, front⟩ := h₁ A hA
  rcases le_or_gt x 239 with hx|hx
  · exact front x y hx h
  have lo := base.trans (Finset.le_sup (f := fun i => A i i) (Finset.mem_range.mpr hx))
  obtain ⟨k, test⟩ := h₂ A hA x lo
  exact (projection_bound hA h (le_refl x) k).trans test

end OMA.R_oeis_a401735_R3
