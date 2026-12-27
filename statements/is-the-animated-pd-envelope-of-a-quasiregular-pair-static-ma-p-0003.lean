import Mathlib

namespace OMA.S_is_the_animated_pd_envelope_of_a_quasiregular_pair_static_ma_p_0003

open CategoryTheory Opposite
open scoped Simplicial

/-- 经典 PD 包络的泛性质。目标可以是任意带除幂理想的交换环。 -/
def IsPDEnvelope {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (f : R →+* S) : Prop :=
  I.map f ≤ J ∧ ∃ γ : DividedPowers J,
    ∀ (T : Type) [CommRing T] (K : Ideal T) (δ : DividedPowers K)
      (u : R →+* T), I.map u ≤ K →
      ∃! v : S →+* T, DividedPowers.IsDPMorphism γ δ v ∧ v.comp f = u

/-- 归一化 Moore 复形中，边界是其余面全为零的单形的第零面。 -/
def IsMooreBoundary (X : SimplicialObject CommRingCat.{0}) (n : ℕ) (x : X _⦋n⦌) : Prop :=
  ∃ z : X _⦋n + 1⦌, (X.δ (0 : Fin (n + 2))).hom z = x ∧
    ∀ i : Fin (n + 1), (X.δ i.succ).hom z = 0

/-- 每个正次 Moore 圈都是边界，即所有正次同伦群均为零。 -/
def IsStatic (X : SimplicialObject CommRingCat.{0}) : Prop :=
  ∀ (n : ℕ) (x : X _⦋n + 1⦌), (∀ i : Fin (n + 2), (X.δ i).hom x = 0) →
    IsMooreBoundary X (n + 1) x

/-- 零次同伦环为零次项模去第零面下的归一化边界。 -/
abbrev PiZero (X : SimplicialObject CommRingCat.{0}) :=
  (X _⦋0⦌) ⧸ (RingHom.ker (X.δ (1 : Fin 2)).hom).map (X.δ (0 : Fin 2)).hom

/-- 对环对的单纯分解 X ↠ Z 逐次取 PD 包络 Y ↠ W。
商端保持不变，包络端的每个正次同伦类都被某个正整数消去。
若原环 π₀X 是 ℚ 代数，则包络两端均静态。 -/
theorem main :
    ∀ (X Z Y W : SimplicialObject CommRingCat.{0})
      (q : X ⟶ Z) (r : Y ⟶ W) (f : X ⟶ Y) (g : Z ⟶ W),
      q ≫ g = f ≫ r →
      (∀ n : ℕ, Function.Surjective (q.app (op ⦋n⦌)).hom) →
      (∀ n : ℕ, Function.Surjective (r.app (op ⦋n⦌)).hom) →
      (∀ n : ℕ, IsPDEnvelope (RingHom.ker (q.app (op ⦋n⦌)).hom)
        (RingHom.ker (r.app (op ⦋n⦌)).hom) (f.app (op ⦋n⦌)).hom) →
      IsStatic X → IsStatic Z →
      (∀ n : ℕ, Function.Bijective (g.app (op ⦋n⦌)).hom) ∧ IsStatic W ∧
      (∀ (n : ℕ) (y : Y _⦋n + 1⦌), (∀ i : Fin (n + 2), (Y.δ i).hom y = 0) →
        ∃ m : ℕ, 0 < m ∧ IsMooreBoundary Y (n + 1) ((m : Y _⦋n + 1⦌) * y)) ∧
      (Nonempty (Algebra ℚ (PiZero X)) → IsStatic Y) := by sorry

end OMA.S_is_the_animated_pd_envelope_of_a_quasiregular_pair_static_ma_p_0003
