import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1

/-
Credit: @GusEllerm
This file contains a port of parts of the Lean proof of the polynomial diameter bound for alternating groups by
Matija Bucić, https://github.com/mbucic4/polynomial-diameter-palomar (commit 9834e442632fb44b1041533d8567e115e70bf31a,
folder BabaiDiameter/), licensed under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0. Changes: ported to
Lean 4.33.1, merged into one file, only the needed declarations kept, comments removed.
The bridge to the statement of this step at the end of the file is new.
-/
section
namespace BabaiDiameter
section
namespace DeletionStep
open Finset
variable {α : Type*} [DecidableEq α]
def distinctSum (A : Finset α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x, f x * f y
theorem distinctSum_eq (A : Finset α) (f : α → ℝ) :
    distinctSum A f = (∑ x ∈ A, f x)^2 - ∑ x ∈ A, f x ^ 2 := by
  unfold distinctSum
  rw [sq, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum, ← sum_erase_add _ f hx]
  ring
theorem distinctSum_le (A : Finset α) (f : α → ℝ) :
    (A.card : ℝ) * distinctSum A f ≤ ((A.card : ℝ) - 1) * (∑ x ∈ A, f x)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [distinctSum_eq]
  linarith only [cs]
theorem incidence (U : Finset α) (k : ℕ) (f : Finset α → α → ℝ) :
    (∑ S ∈ U.powersetCard (k+1), ∑ x ∈ S, f S x) =
      ∑ R ∈ U.powersetCard k, ∑ x ∈ U \ R, f (insert x R) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h
    rcases mem_sigma.mp h with ⟨hS, hx⟩
    rcases mem_powersetCard.mp hS with ⟨hs, hc⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset x S).trans hs, ?_⟩,
      mem_sdiff.mpr ⟨hs hx, notMem_erase _ _⟩⟩
    change (S.erase x).card = k
    rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]
  · rintro ⟨R, x⟩ h
    rcases mem_sigma.mp h with ⟨hR, hx⟩
    rcases mem_powersetCard.mp hR with ⟨hs, hc⟩
    rcases mem_sdiff.mp hx with ⟨hu, hn⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu hs, ?_⟩, mem_insert_self _ _⟩
    change (insert x R).card = k+1
    rw [card_insert_of_notMem hn, hc]
  · rintro ⟨S,x⟩ h
    have hx : x ∈ S := (mem_sigma.mp h).2
    simp only [insert_erase hx]
  · rintro ⟨R,x⟩ h
    have hx : x ∉ R := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp only [erase_insert hx]
  · rintro ⟨S,x⟩ h
    have hx : x ∈ S := (mem_sigma.mp h).2
    simp only [insert_erase hx]
def del (f : Finset α → ℝ) (S : Finset α) := ∑ x ∈ S, f (S.erase x)
def extSum (U : Finset α) (f : Finset α → ℝ) (R : Finset α) :=
  ∑ x ∈ U \ R, f (insert x R)
private lemma del_insert (f : Finset α → ℝ) {B : Finset α} {x : α} (hx : x ∉ B) :
    del f (insert x B) = f B + ∑ y ∈ B, f (insert x (B.erase y)) := by
  unfold del
  rw [sum_insert hx, erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [erase_insert_of_ne (show x ≠ y from fun h => hx (h.symm ▸ hy))]
theorem deletion_identity (U : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard (k+2), (del f S)^2) =
      ((U.card - (k+1) : ℕ) : ℝ) * (∑ B ∈ U.powersetCard (k+1), f B ^ 2) +
        ∑ R ∈ U.powersetCard k, distinctSum (U \ R) (fun x => f (insert x R)) := by
  let g := fun (B : Finset α) (y : α) => ∑ x ∈ U \ B, f B * f (insert x (B.erase y))
  calc
    _ = ∑ S ∈ U.powersetCard (k+2), ∑ x ∈ S, f (S.erase x) * del f S := by
      apply sum_congr rfl
      intro S _
      rw [← sum_mul, sq]
      rfl
    _ = ∑ B ∈ U.powersetCard (k+1), ∑ x ∈ U \ B,
          f ((insert x B).erase x) * del f (insert x B) :=
        incidence U (k+1) (fun S x => f (S.erase x) * del f S)
    _ = ∑ B ∈ U.powersetCard (k+1),
          (((U.card - (k+1) : ℕ) : ℝ) * (f B)^2 + ∑ y ∈ B, g B y) := by
      apply sum_congr rfl
      intro B hB
      have hc : (U \ B).card = U.card - (k+1) := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hB).1, (mem_powersetCard.mp hB).2]
      have hdiag : ((U.card - (k+1) : ℕ) : ℝ) * (f B)^2 =
          ∑ _x ∈ U \ B, f B ^ 2 := by rw [sum_const, hc, nsmul_eq_mul]
      unfold g
      rw [hdiag, sum_comm (s := B), ← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have hn := (mem_sdiff.mp hx).2
      rw [erase_insert hn, del_insert f hn, mul_add, mul_sum, sq]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, incidence U k g]
      congr 1
      apply sum_congr rfl
      intro R _
      unfold distinctSum
      apply sum_congr rfl
      intro y hy
      unfold g
      rw [erase_insert (mem_sdiff.mp hy).2, sdiff_insert]
theorem deletion_bound (U : Finset α) (k : ℕ) (hk : k+2 ≤ U.card)
    (f : Finset α → ℝ) :
    ((U.card - k : ℕ) : ℝ) * (∑ S ∈ U.powersetCard (k+2), (del f S)^2) ≤
      ((U.card - k : ℕ) : ℝ) * (((U.card - (k+1) : ℕ) : ℝ) *
        ∑ B ∈ U.powersetCard (k+1), f B ^ 2) +
      ((U.card - (k+1) : ℕ) : ℝ) * (∑ R ∈ U.powersetCard k, (extSum U f R)^2) := by
  rw [deletion_identity, mul_add]
  apply add_le_add_right
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro R hR
  have hc : (U \ R).card = U.card - k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]
  have hq : ((U.card - k : ℕ) : ℝ) - 1 = ((U.card - (k+1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ U.card), Nat.cast_sub (by omega : k+1 ≤ U.card),
      Nat.cast_add, Nat.cast_one]
    ring
  have h := distinctSum_le (U \ R) (fun x => f (insert x R))
  rw [hc, hq] at h
  exact h
theorem count_edges (U : Finset α) (k : ℕ) :
    ((U.powersetCard (k+1)).card : ℝ) * ((k+1 : ℕ) : ℝ) =
      ((U.powersetCard k).card : ℝ) * ((U.card - k : ℕ) : ℝ) := by
  have h := incidence U k (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  calc
    _ = ∑ S ∈ U.powersetCard (k+1), (S.card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S hS => congrArg Nat.cast (mem_powersetCard.mp hS).2.symm
    _ = ∑ R ∈ U.powersetCard k, ((U \ R).card : ℝ) := h
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro R hR
      rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]
private lemma normalize {a b c j r q m x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j) (hm : 0 < m)
    (hab : a * j = b * q) (hbc : b * r = c * m)
    (h : m * x ≤ m * (q * y) + q * z) :
    x / j^2 / a ≤ 1 / j * (y / b) + r / j * (z / m^2 / c) := by
  have hx : m * a * j^2 * (x / j^2 / a) = m * x := by
    calc
      _ = m * (x / j^2 / a * a * j^2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hj.ne')]
  have hy : m * a * j^2 * (1 / j * (y / b)) = m * (q * y) := by
    calc
      _ = m * (a*j) * (1 / j * j) * (y / b) := by ring
      _ = m * (b*q) * 1 * (y / b) := by rw [hab, div_mul_cancel₀ _ hj.ne']
      _ = m * (q * (y / b * b)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  have hz : m * a * j^2 * (r / j * (z / m^2 / c)) = q * z := by
    calc
      _ = m * (a*j) * (r / j * j) * (z / m^2 / c) := by ring
      _ = m * (b*q) * r * (z / m^2 / c) := by rw [hab, div_mul_cancel₀ _ hj.ne']
      _ = q * (b*r) * m * (z / m^2 / c) := by ring
      _ = q * (c*m) * m * (z / m^2 / c) := by rw [hbc]
      _ = q * (z / m^2 / c * c * m^2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
  apply (mul_le_mul_iff_right₀ (show 0 < m * a * j^2 by positivity)).mp
  rw [mul_add, hx, hy, hz]
  exact h
noncomputable def energy (U : Finset α) (t : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard t, f S ^ 2) / (U.powersetCard t).card
noncomputable def up (t : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ := del f S / t
noncomputable def down (U : Finset α) (t : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  extSum U f S / (U.card - t : ℕ)
private lemma div_sum_sq {β : Type*} (S : Finset β) (f : β → ℝ) (r : ℝ) :
    (∑ x ∈ S, (f x / r)^2) = (∑ x ∈ S, f x^2) / r^2 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv, sum_mul]
theorem deletion_recurrence (U : Finset α) (k : ℕ) (hk : k+2 ≤ U.card)
    (f : Finset α → ℝ) :
    energy U (k+2) (up (k+2) f) ≤
      1 / ((k+2 : ℕ) : ℝ) * energy U (k+1) f +
      ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * energy U k (down U k f) := by
  have hp (t : ℕ) (ht : t ≤ U.card) : 0 < ((U.powersetCard t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr ht))
  unfold energy up down
  rw [div_sum_sq, div_sum_sq]
  exact normalize (hp _ hk) (hp (k+1) (by omega)) (hp k (by omega))
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    (count_edges U (k+1)) (count_edges U k) (deletion_bound U k hk f)
end DeletionStep
end
section
namespace ExtendTuples
theorem extend {α ι : Type*} [Fintype α] [Fintype ι] (x y : ι ↪ α) :
    ∃ p : Equiv.Perm α, ∀ i, p (x i) = y i :=
  Equiv.Perm.exists_extending_pair x y x.injective y.injective
end ExtendTuples
end
section
namespace LowDegree
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem eigen_sum_sq {ι : Type*} [Fintype ι] {T : E →ₗ[ℝ] E}
    (hs : T.IsSymmetric) (r : ι → ℝ) (hr : Function.Injective r)
    (v : ι → E) (hv : ∀ i, T (v i) = r i • v i) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i, ← real_inner_self_eq_norm_sq]
  · intro j _ hj
    have eq := hs (v i) (v j)
    rw [hv, hv, real_inner_smul_left, real_inner_smul_right] at eq
    exact (mul_eq_mul_right_iff.mp eq).resolve_left (fun e => hj (hr e.symm))
  · simp
theorem bound_of_eigen [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {S : F →ₗ[ℝ] F}
    (ht : T.IsSymmetric) (hs : S.IsSymmetric)
    (A : E →ₗ[ℝ] F) (hA : ∀ x, S (A x) = A (T x))
    {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ (r : ℝ) (x : E), T x = r • x → ‖A x‖ ≤ b * ‖x‖)
    (x : E) : ‖A x‖ ≤ b * ‖x‖ := by
  classical
  let v : Eigenvalues T → E := fun i => (ht.diagonalization x i).val
  have hsum : x = ∑ i, v i := by
    exact (ht.diagonalization.symm_apply_apply x).symm.trans
      (ht.diagonalization_symm_apply (ht.diagonalization x))
  have hv (i : Eigenvalues T) : T (v i) = i.val • v i :=
    mem_eigenspace_iff.mp (ht.diagonalization x i).property
  have hw (i : Eigenvalues T) : S (A (v i)) = i.val • A (v i) := by
    rw [hA, hv, map_smul]
  have hinj : Function.Injective (fun i : Eigenvalues T => i.val) := Subtype.val_injective
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [hsum, map_sum, mul_pow, eigen_sum_sq ht _ hinj v hv,
    eigen_sum_sq hs _ hinj (fun i => A (v i)) hw, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (he _ _ (hv i))
theorem kernel_of_large_eigen {T : E →ₗ[ℝ] E} {U : H →ₗ[ℝ] H}
    (L : E →ₗ[ℝ] H) (hL : ∀ x, U (L x) = L (T x))
    {ξ : ℝ} (hU : ∀ z, ‖U z‖ ≤ ξ * ‖z‖)
    {r : ℝ} {x : E} (he : T x = r • x) (hr : ξ < |r|) : L x = 0 := by
  by_contra hx
  have h := hU (L x)
  rw [hL, he, map_smul, norm_smul, Real.norm_eq_abs] at h
  exact (mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hx)).not_ge h
theorem layer_bound [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {S : F →ₗ[ℝ] F} {U : H →ₗ[ℝ] H}
    (ht : T.IsSymmetric) (hs : S.IsSymmetric)
    (D : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] H)
    (hD : ∀ x, S (D x) = D (T x)) (hL : ∀ x, U (L x) = L (T x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hU : ∀ z, ‖U z‖ ≤ ξ * ‖z‖)
    (hS : ∀ y, ‖S y‖ ≤ ‖y‖)
    (havg : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖D x‖ ≤ β * ‖x‖)
    (x : E) : ‖S (D x)‖ ≤ max ξ β * ‖x‖ := by
  have heq (u : E) : S ((S.comp D) u) = (S.comp D) (T u) :=
    congrArg S (hD u)
  refine bound_of_eigen ht hs (S.comp D) heq (hξ.trans (le_max_left _ _)) ?_ x
  intro r u hu
  change ‖S (D u)‖ ≤ _
  rcases le_or_gt |r| ξ with hr | hr
  · rw [hD, hu, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hr.trans (le_max_left _ _)) (havg u) (norm_nonneg _)
      (hξ.trans (le_max_left _ _))
  · have hz := kernel_of_large_eigen L hL hU hu hr
    exact (hS _).trans ((hhigh _ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
variable {G X Y : Type*}
abbrev Rows (X : Type*) := EuclideanSpace ℝ X
def walk [Fintype G] [Fintype X] (w : G → ℝ) (a : G → Equiv.Perm X) :
    Rows X →ₗ[ℝ] Rows X where
  toFun f := WithLp.toLp 2 (fun x => ∑ g, w g * f (a g x))
  map_add' f h := by
    ext x
    change (∑ g, w g * (f (a g x) + h (a g x))) =
      (∑ g, w g * f (a g x)) + ∑ g, w g * h (a g x)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => mul_add _ _ _
  map_smul' r f := by
    ext x
    change (∑ g, w g * (r * f (a g x))) = r * ∑ g, w g * f (a g x)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem walk_apply [Fintype G] [Fintype X] (w : G → ℝ) (a : G → Equiv.Perm X)
    (f : Rows X) (x : X) :
    walk w a f x = ∑ g, w g * f (a g x) := rfl
theorem walk_symmetric [Fintype G] [Fintype X]
    (w : G → ℝ) (a : G → Equiv.Perm X) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g)
    (ha : ∀ g x, a (inv g) (a g x) = x) : (walk w a).IsSymmetric := by
  intro f h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset X))]
  apply Fintype.sum_equiv inv
  intro g
  apply Fintype.sum_equiv (a g)
  intro x
  rw [hw, ha]
  ring
def pull [Fintype X] [Fintype Y] (p : X → Y) : Rows Y →ₗ[ℝ] Rows X where
  toFun f := WithLp.toLp 2 (fun i => f (p i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem lift_contraction [Fintype G] [Fintype X] [Fintype Y]
    (w : G → ℝ) (a : G → Equiv.Perm X) (b : G → Equiv.Perm Y)
    (hs : (walk w b).IsSymmetric)
    (hcover : ∀ y, ∃ p : X → Y, (∀ g x, p (a g x) = b g (p x)) ∧ ∃ z, p z = y)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows Y) : ‖walk w b f‖ ≤ ξ * ‖f‖ := by
  refine bound_of_eigen hs hs (walk w b) (fun _ => rfl) hξ ?_ f
  intro r v hv
  rcases le_or_gt |r| ξ with hr | hr
  · rw [hv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hz : v = 0 := by
    ext y
    obtain ⟨p, hp, z, rfl⟩ := hcover y
    have heq (u : Rows Y) : walk w a (pull p u) = pull p (walk w b u) := by
      ext x
      change (∑ g, w g * u (p (a g x))) = ∑ g, w g * u (b g (p x))
      simp only [hp]
    have h := kernel_of_large_eigen (pull p) heq hsmall hv hr
    exact congrArg (fun u : Rows X => u z) h
  simp [hz]
variable {V : Type*} {t s D : ℕ}
abbrev Tuple (V : Type*) (s : ℕ) := Fin s ↪ V
abbrev Layer (V : Type*) (t : ℕ) := {P : Finset V // P.card = t}
abbrev Entry (V : Type*) (t s : ℕ) := Layer V t × Tuple V s × Tuple V s
def onTuple (s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Tuple V s) :=
  (Equiv.refl (Fin s)).embeddingCongr g
def onLayer (t : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Layer V t) :=
  g.finsetCongr.subtypeEquiv (by intro P; simp [Equiv.finsetCongr_apply])
def onEntry (t s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Entry V t s) :=
  (onLayer t g).prodCongr ((onTuple s g).prodCongr (onTuple s g))
theorem entry_cancel (g k : Equiv.Perm V) (h : ∀ x, k (g x) = x) (y : Entry V t s) :
    onEntry t s k (onEntry t s g y) = y := by
  obtain ⟨P,x,z⟩ := y
  have ht (v : Tuple V s) : onTuple s k (onTuple s g v) = v :=
    Function.Embedding.ext fun i => h (v i)
  have hp : onLayer t k (onLayer t g P) = P := by
    apply Subtype.ext
    change (P.val.map g.toEmbedding).map k.toEmbedding = P.val
    ext x
    simp only [mem_map]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, he⟩
      have hx : k (g a) = x := he
      rw [h] at hx
      exact hx ▸ ha
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, h x⟩
  change (onLayer t k (onLayer t g P), onTuple s k (onTuple s g x),
    onTuple s k (onTuple s g z)) = _
  rw [hp, ht, ht]
def place (p : Entry (Fin D) t s) (z : Tuple V D) : Entry V t s :=
  (⟨p.1.val.map z, by rw [card_map, p.1.property]⟩, p.2.1.trans z, p.2.2.trans z)
theorem place_relabel (p : Entry (Fin D) t s) (g : Equiv.Perm V) (z : Tuple V D) :
    place p (onTuple D g z) = onEntry t s g (place p z) := by
  apply Prod.ext
  · apply Subtype.ext
    change p.1.val.map (onTuple D g z) = (p.1.val.map z).map g.toEmbedding
    rw [map_map]
    rfl
  · apply Prod.ext <;> exact Function.Embedding.ext fun _ => rfl
theorem exists_place [Fintype V] (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (y : Entry V t s) :
    ∃ (p : Entry (Fin D) t s) (z : Tuple V D), place p z = y := by
  classical
  obtain ⟨P,x,y⟩ := y
  let A := P.val ∪ univ.map x ∪ univ.map y
  have ha : A.card ≤ D := by
    have hx : (univ.map x).card = s := by simp
    have hy : (univ.map y).card = s := by simp
    have h₁ := card_union_le P.val (univ.map x)
    have h₂ := card_union_le (P.val ∪ univ.map x) (univ.map y)
    have hp := P.property
    unfold A
    omega
  obtain ⟨B, hB, hcard⟩ := exists_superset_card_eq ha hn
  let e : ↥B ≃ Fin D := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hcard)
  let z : Tuple V D := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (u : ↥B) : z (e u) = u.val := by
    change (e.symm (e u)).val = u.val
    rw [e.symm_apply_apply]
  let J := univ.filter (fun i => z i ∈ P.val)
  have hJ : J.map z = P.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    · intro h
      have hu : a ∈ B := hB (mem_union_left _ (mem_union_left _ h))
      have he : z (e ⟨a, hu⟩) = a := hz _
      exact mem_map.mpr ⟨e ⟨a, hu⟩, mem_filter.mpr ⟨mem_univ _, he.symm ▸ h⟩, he⟩
  have lift (v : Tuple V s) (hv : ∀ i, v i ∈ B) :
      ∃ u : Tuple (Fin D) s, u.trans z = v := by
    let u : Tuple (Fin D) s :=
      ⟨fun i => e ⟨v i, hv i⟩, by
        intro i j hij
        exact v.injective (congrArg Subtype.val (e.injective hij))⟩
    exact ⟨u, Function.Embedding.ext fun i => hz ⟨v i, hv i⟩⟩
  obtain ⟨u, hu⟩ := lift x (fun i => hB <| mem_union_left _ <|
    mem_union_right _ <| mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨v, hv⟩ := lift y (fun i => hB <| mem_union_right _ <|
    mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hj : J.card = t := by rw [← card_map z, hJ, P.property]
  refine ⟨(⟨J,hj⟩,u,v),z, ?_⟩
  exact Prod.ext (Subtype.ext hJ) (Prod.ext hu hv)
theorem field_contraction [Fintype V] [Fintype G]
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : G → ℝ) (a : G → Equiv.Perm V) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g)
    (ha : ∀ g x, a (inv g) (a g x) = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w (fun g => onTuple D (a g)) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V t s)) :
    ‖walk w (fun g => onEntry t s (a g)) f‖ ≤ ξ * ‖f‖ := by
  apply lift_contraction w (fun g => onTuple D (a g)) (fun g => onEntry t s (a g))
    (walk_symmetric _ _ inv hw (fun g y => entry_cancel _ _ (ha g) y)) _ hξ hsmall f
  intro y
  obtain ⟨p,z,h⟩ := exists_place hd hn y
  exact ⟨place p, fun g v => place_relabel p (a g) v, z, h⟩
theorem supersets_intertwine [Fintype V] [DecidableEq V] [Fintype G] {m i : ℕ}
    (w : G → ℝ) (a : G → Equiv.Perm V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s)) (r : ℝ)
    (hB : ∀ f e, B f e = r * ∑ P : Layer V m,
      if e.1.val ⊆ P.val then f (P, e.2) else 0)
    (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (B x) =
      B (walk w (fun g => onEntry m s (a g)) x) := by
  ext e
  rw [walk_apply, hB]
  have hfix (g : G) :
      B x (onEntry i s (a g) e) = r * ∑ P : Layer V m,
        if e.1.val ⊆ P.val then x (onEntry m s (a g) (P,e.2)) else 0 := by
    rw [hB]
    apply congrArg (r * ·)
    symm
    apply Fintype.sum_equiv (onLayer m (a g))
    intro P
    have hcond : (onEntry i s (a g) e).1.val ⊆ (onLayer m (a g) P).val ↔
        e.1.val ⊆ P.val := map_subset_map (f := (a g).toEmbedding)
    by_cases hc : e.1.val ⊆ P.val
    · rw [if_pos hc, if_pos (hcond.mpr hc)]
      rfl
    · rw [if_neg hc, if_neg (mt hcond.mp hc)]
  calc
    _ = r * ∑ g, ∑ P : Layer V m, w g *
        (if e.1.val ⊆ P.val then x (onEntry m s (a g) (P,e.2)) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [hfix, ← mul_sum, mul_left_comm]
    _ = _ := by
      rw [sum_comm]
      apply congrArg (r * ·)
      apply sum_congr rfl
      intro P _
      by_cases hc : e.1.val ⊆ P.val <;> simp [hc, walk_apply]
theorem field_layer_bound [Fintype V] [Fintype G] {m i : ℕ}
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : G → ℝ) (a : G → Equiv.Perm V) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g) (ha : ∀ g x, a (inv g) (a g x) = x)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk w (fun g => onEntry i s (a g)) (B x) =
      B (walk w (fun g => onEntry m s (a g)) x))
    (hL : ∀ x, walk w (fun g => onEntry t s (a g)) (L x) =
      L (walk w (fun g => onEntry m s (a g)) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w (fun g => onTuple D (a g)) u‖ ≤ ξ * ‖u‖)
    (hS : ∀ y, ‖walk w (fun g => onEntry i s (a g)) y‖ ≤ ‖y‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk w (fun g => onEntry i s (a g)) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hsym (j : ℕ) : (walk w (fun g => onEntry j s (a g))).IsSymmetric :=
    walk_symmetric _ _ inv hw (fun g y => entry_cancel _ _ (ha g) y)
  exact layer_bound (hsym m) (hsym i) B L hB hL hξ
    (field_contraction hd hn w a inv hw ha hξ hsmall) hS havg hhigh f
end
end LowDegree
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset
namespace BoundaryDecay
variable {α : Type*} [DecidableEq α]
variable [Fintype α]
def fixed (w : Equiv.Perm α) := univ.filter (fun z => w z = z)
end BoundaryDecay
end
section
namespace HighDegree
open Finset DeletionStep
variable {α : Type*} [DecidableEq α]
noncomputable def pairing (U : Finset α) (m : ℕ) (f g : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard m, f S * g S) / (U.powersetCard m).card
def contains (A S : Finset α) : ℝ := if A ⊆ S then 1 else 0
def High (U : Finset α) (m d : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ A ⊆ U, A.card < d → pairing U m f (contains A) = 0
omit [DecidableEq α] in
theorem energy_nonneg (U : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    0 ≤ energy U m f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
omit [DecidableEq α] in
theorem pairing_self (U : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    pairing U m f f = energy U m f := by simp only [pairing, energy, sq]
omit [DecidableEq α] in
theorem pairing_sq_le (U : Finset α) (m : ℕ) (f g : Finset α → ℝ) :
    (pairing U m f g)^2 ≤ energy U m f * energy U m g := by
  unfold pairing energy
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
omit [DecidableEq α] in
private lemma layer_pos (U : Finset α) {m : ℕ} (hm : m ≤ U.card) :
    0 < ((U.powersetCard m).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hm))
theorem adjoint (U : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    pairing U k (down U k f) g = pairing U (k+1) f (up (k+1) g) := by
  have h : (∑ R ∈ U.powersetCard k, extSum U f R * g R) =
      ∑ S ∈ U.powersetCard (k+1), f S * del g S := by
    unfold extSum del
    simp only [sum_mul, mul_sum]
    rw [incidence U k (fun S x => f S * g (S.erase x))]
    apply sum_congr rfl
    intro R _
    apply sum_congr rfl
    intro x hx
    rw [erase_insert (mem_sdiff.mp hx).2]
  have hd : ((U.card - k : ℕ) : ℝ) * (U.powersetCard k).card =
      ((k+1 : ℕ) : ℝ) * (U.powersetCard (k+1)).card := by
    rw [mul_comm, ← count_edges, mul_comm]
  unfold pairing down up
  simp only [div_mul_eq_mul_div, ← mul_div_assoc]
  have sumDiv (S : Finset (Finset α)) (v : Finset α → ℝ) (r : ℝ) :
      (∑ x ∈ S, v x / r) = (∑ x ∈ S, v x) / r := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sumDiv, sumDiv, div_div, div_div, h, hd]
theorem del_contains (A S : Finset α) :
    del (contains A) S = ((S.card - A.card : ℕ) : ℝ) * contains A S := by
  by_cases hs : A ⊆ S
  · have hf : S.filter (fun x => A ⊆ S.erase x) = S \ A := by
      ext x
      rw [mem_filter, mem_sdiff]
      constructor
      · exact fun h => ⟨h.1, fun hx => notMem_erase _ _ (h.2 hx)⟩
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun y hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy), hs hy⟩⟩
    unfold del contains
    rw [if_pos hs, mul_one, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one,
      card_sdiff_of_subset hs]
  · have hn (x : α) : ¬ A ⊆ S.erase x := fun h => hs (h.trans (erase_subset _ _))
    simp [del, contains, hn, hs]
theorem pairing_down_contains (U : Finset α) (k : ℕ) (f : Finset α → ℝ) (A : Finset α) :
    pairing U k (down U k f) (contains A) =
      (((k+1 - A.card : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)) *
      pairing U (k+1) f (contains A) := by
  rw [adjoint]
  unfold pairing
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  unfold up
  rw [del_contains, (mem_powersetCard.mp hS).2]
  ring
theorem High.down_step {U : Finset α} {k d : ℕ} {f : Finset α → ℝ}
    (h : High U (k+1) d f) : High U k d (down U k f) := by
  intro A ha hc
  rw [pairing_down_contains, h A ha hc, mul_zero]
theorem pairing_point {U A : Finset α} {k : ℕ} (ha : A ∈ U.powersetCard k)
    (f : Finset α → ℝ) :
    pairing U k f (contains A) = f A / (U.powersetCard k).card := by
  unfold pairing
  rw [sum_eq_single_of_mem A ha]
  · simp [contains]
  · intro B hb hn
    have hn' : ¬ A ⊆ B := by
      intro h
      have hc : B.card ≤ A.card := by
        rw [(mem_powersetCard.mp hb).2, (mem_powersetCard.mp ha).2]
      exact hn (eq_of_subset_of_card_le h hc).symm
    simp [contains, hn']
theorem High.energy_zero {U : Finset α} {k d : ℕ} {f : Finset α → ℝ}
    (h : High U k d f) (hk : k < d) : energy U k f = 0 := by
  unfold energy
  have hv : ∀ A ∈ U.powersetCard k, f A ^ 2 = 0 := by
    intro A ha
    have hp := h A (mem_powersetCard.mp ha).1 (by rw [(mem_powersetCard.mp ha).2]; exact hk)
    have hn : 0 < ((U.powersetCard k).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨A, ha⟩)
    rw [pairing_point ha] at hp
    have hz := (div_eq_zero_iff.mp hp).resolve_right hn.ne'
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
  rw [sum_eq_zero hv, zero_div]
noncomputable def factor (d j : ℕ) : ℝ := max (1 - (d : ℝ) / j) 0
theorem factor_nonneg (d j : ℕ) : 0 ≤ factor d j := le_max_right _ _
private lemma factor_eq {d j : ℕ} (hj : 0 < j) (hd : d ≤ j) :
    factor d j = 1 - (d : ℝ) / j :=
  max_eq_left (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hd)))
private lemma coeff {d k : ℕ} (hd : d ≤ k+1) :
    1 / ((k+2 : ℕ) : ℝ) + ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * factor d (k+1)
      = factor d (k+2) := by
  have h₁ : 0 < ((k+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((k+2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [factor_eq (by omega) hd, factor_eq (by omega) (by omega), div_mul_eq_mul_div,
    ← add_div, mul_sub, mul_one, mul_div_cancel₀ _ h₁.ne']
  have he : 1 + (((k+1 : ℕ) : ℝ) - d) = ((k+2 : ℕ) : ℝ) - d := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [he, sub_div, div_self h₂.ne']
private lemma pullback {U : Finset α} {k : ℕ} {f : Finset α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : energy U (k+1) (up (k+1) (down U k f)) ≤ c * energy U k (down U k f)) :
    energy U k (down U k f) ≤ c * energy U (k+1) f := by
  let g := down U k f
  have hs := pairing_sq_le U (k+1) f (up (k+1) g)
  rw [← adjoint] at hs
  change (pairing U k g g)^2 ≤ _ at hs
  rw [pairing_self] at hs
  rcases (energy_nonneg U k g).eq_or_lt with hz | hp
  · change energy U k g ≤ _
    rw [← hz]
    exact mul_nonneg hc (energy_nonneg _ _ _)
  · apply (mul_le_mul_iff_left₀ hp).mp
    calc
      energy U k g * energy U k g = (energy U k g)^2 := (sq _).symm
      _ ≤ energy U (k+1) f * energy U (k+1) (up (k+1) g) := hs
      _ ≤ energy U (k+1) f * (c * energy U k g) :=
        mul_le_mul_of_nonneg_left hu (energy_nonneg _ _ _)
      _ = _ := by ring
private lemma pairing_down_one (U : Finset α) {k : ℕ} (hk : k+1 ≤ U.card)
    (g : Finset α → ℝ) :
    pairing U k (down U k (fun _ => 1)) g = pairing U k (fun _ => 1) g := by
  unfold pairing
  congr 1
  apply sum_congr rfl
  intro S hs
  have hm : 0 < ((U.card - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold down extSum
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (mem_powersetCard.mp hs).1,
    (mem_powersetCard.mp hs).2, div_self hm.ne']
private lemma energy_up_one (U : Finset α) (hu : 1 ≤ U.card) (g : Finset α → ℝ) :
    energy U 1 (up 1 g) = energy U 0 g := by
  let gs := fun S => g S ^ 2
  calc
    _ = pairing U 1 (fun _ => 1) (up 1 gs) := by
      unfold energy pairing
      congr 1
      apply sum_congr rfl
      intro S hs
      obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      simp [up, del, gs]
    _ = pairing U 0 (down U 0 (fun _ => 1)) gs := (adjoint U 0 _ _).symm
    _ = pairing U 0 (fun _ => 1) gs := pairing_down_one U hu _
    _ = _ := by simp only [pairing, energy, gs, one_mul]
theorem High.step {U : Finset α} {d : ℕ} (k : ℕ)
    (hk : k+1 ≤ U.card) {f : Finset α → ℝ} (h : High U (k+1) d f) :
    energy U k (down U k f) ≤ factor d (k+1) * energy U (k+1) f := by
  induction k generalizing f with
  | zero =>
      by_cases hd : d = 0
      · subst d
        apply pullback (factor_nonneg _ _)
        rw [show factor 0 (0+1) = 1 by simp [factor], one_mul]
        exact (energy_up_one U hk _).le
      · rw [h.down_step.energy_zero (by omega)]
        exact mul_nonneg (factor_nonneg _ _) (energy_nonneg _ _ _)
  | succ k ih =>
      by_cases hs : k+1 < d
      · rw [h.down_step.energy_zero hs]
        exact mul_nonneg (factor_nonneg _ _) (energy_nonneg _ _ _)
      have hlo : d ≤ k+1 := by omega
      let g := down U (k+1) f
      have hi := ih (by omega) h.down_step
      apply pullback (factor_nonneg _ _)
      calc
        energy U (k+2) (up (k+2) g)
          ≤ 1 / ((k+2 : ℕ) : ℝ) * energy U (k+1) g +
            ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * energy U k (down U k g) :=
          deletion_recurrence U k hk g
        _ ≤ 1 / ((k+2 : ℕ) : ℝ) * energy U (k+1) g +
            ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) *
              (factor d (k+1) * energy U (k+1) g) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _
        _ = _ := by rw [← mul_assoc, ← add_mul, coeff hlo]
noncomputable def average (U : Finset α) (m : ℕ) (f : Finset α → ℝ)
    (A : Finset α) : ℝ :=
  let T := (U.powersetCard m).filter (fun S => A ⊆ S)
  (∑ S ∈ T, f S) / T.card
private lemma average_ratio (U : Finset α) {m : ℕ} (hm : m ≤ U.card)
    (f : Finset α → ℝ) (A : Finset α) :
    average U m f A = pairing U m f (contains A) / pairing U m (fun _ => 1) (contains A) := by
  unfold pairing
  rw [div_div_div_cancel_right₀ (layer_pos U hm).ne']
  simp only [contains, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl
theorem average_next (U : Finset α) {k : ℕ} (hk : k+1 ≤ U.card)
    (f : Finset α → ℝ) {A : Finset α} (ha : A.card ≤ k) :
    average U (k+1) f A = average U k (down U k f) A := by
  have hc : 0 < (((k+1 - A.card : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [average_ratio U hk, average_ratio U (by omega : k ≤ U.card),
    ← pairing_down_one U hk (contains A), pairing_down_contains, pairing_down_contains,
    mul_div_mul_left _ _ hc.ne']
theorem average_point {U A : Finset α} {i : ℕ} (ha : A ∈ U.powersetCard i)
    (f : Finset α → ℝ) : average U i f A = f A := by
  have hi : i ≤ U.card := powersetCard_nonempty.mp ⟨A, ha⟩
  rw [average_ratio U hi, pairing_point ha, pairing_point ha,
    div_div_div_cancel_right₀ (layer_pos U hi).ne', div_one]
omit [DecidableEq α] in
private lemma energy_eq {U : Finset α} {i : ℕ} {f g : Finset α → ℝ}
    (h : ∀ S ∈ U.powersetCard i, f S = g S) : energy U i f = energy U i g := by
  unfold energy
  congr 1
  exact sum_congr rfl fun S hs => congrArg (fun x : ℝ => x^2) (h S hs)
private lemma high_iff_layer_aux (U : Finset α) (r k : ℕ) (hk : r+k ≤ U.card)
    (f : Finset α → ℝ) :
    High U (r+k) (r+1) f ↔
      ∀ A ∈ U.powersetCard r, average U (r+k) f A = 0 := by
  constructor
  · intro h A ha
    rw [average_ratio U hk, h A (mem_powersetCard.mp ha).1 (by
      rw [(mem_powersetCard.mp ha).2]
      omega), zero_div]
  · intro hz
    induction k generalizing f with
    | zero =>
        intro B _ _
        unfold pairing
        have hv : ∀ A ∈ U.powersetCard r, f A * contains B A = 0 := by
          intro A ha
          have hA := hz A ha
          rw [Nat.add_zero, average_point ha] at hA
          rw [hA, zero_mul]
        rw [Nat.add_zero, sum_eq_zero hv, zero_div]
    | succ k ih =>
        have hr : High U (r+k) (r+1) (down U (r+k) f) := by
          apply ih (by omega)
          intro A ha
          have ha' : A.card ≤ r+k := by rw [(mem_powersetCard.mp ha).2]; omega
          rw [← average_next U (by omega : r+k+1 ≤ U.card) f ha']
          exact hz A ha
        intro B hb hB
        have hv := hr B hb hB
        rw [pairing_down_contains] at hv
        have hc : 0 < (((r+k+1 - B.card : ℕ) : ℝ) / ((r+k+1 : ℕ) : ℝ)) :=
          div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
        exact (mul_eq_zero.mp hv).resolve_left hc.ne'
theorem high_iff_average_zero {U : Finset α} {r m : ℕ} (hr : r ≤ m) (hm : m ≤ U.card)
    (f : Finset α → ℝ) :
    High U m (r+1) f ↔ ∀ A ∈ U.powersetCard r, average U m f A = 0 := by
  have h := high_iff_layer_aux U r (m-r) (by omega) f
  rw [Nat.add_sub_of_le hr] at h
  exact h
private lemma factor_mono (d : ℕ) {j m : ℕ} (hj : 0 < j) (hle : j ≤ m) :
    factor d j ≤ factor d m := by
  apply max_le_max _ le_rfl
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (Nat.cast_pos.mpr hj)
      (Nat.cast_le.mpr hle)) 1
theorem High.product_aux {U : Finset α} {d : ℕ} (i k : ℕ)
    (hm : i+k ≤ U.card) {f : Finset α → ℝ} (h : High U (i+k) d f) :
    energy U i (average U (i+k) f) ≤
      (∏ r ∈ range k, factor d (i+r+1)) * energy U (i+k) f := by
  induction k generalizing f with
  | zero =>
      simp only [range_zero, prod_empty, one_mul, Nat.add_zero]
      exact le_of_eq (energy_eq fun _ hS => average_point hS f)
  | succ k ih =>
      have hprev := ih (by omega) h.down_step
      have hstep := h.step (i+k) hm
      have hE : energy U i (average U (i+k+1) f) =
          energy U i (average U (i+k) (down U (i+k) f)) := by
        apply energy_eq
        intro S hs
        exact average_next U hm f (by rw [(mem_powersetCard.mp hs).2]; exact Nat.le_add_right i k)
      rw [prod_range_succ, mul_assoc]
      apply le_trans (le_of_eq hE)
      apply le_trans hprev
      exact mul_le_mul_of_nonneg_left hstep (prod_nonneg fun _ _ => factor_nonneg _ _)
theorem High.product {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) {f : Finset α → ℝ} (h : High U m d f) :
    energy U i (average U m f) ≤
      (∏ r ∈ range (m-i), factor d (i+r+1)) * energy U m f := by
  have he := Nat.add_sub_of_le hi
  have h' : High U (i+(m-i)) d f := by rw [he]; exact h
  have hv := h'.product_aux i (m-i) (by omega)
  rw [he] at hv
  exact hv
private lemma product_le_power (d i k m : ℕ) (hk : i+k ≤ m) :
    (∏ r ∈ range k, factor d (i+r+1)) ≤ factor d m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (factor_mono d (by omega) hk)
        (factor_nonneg _ _) (pow_nonneg (factor_nonneg _ _) _)
theorem High.contraction {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) {f : Finset α → ℝ} (h : High U m d f) :
    energy U i (average U m f) ≤
      max (1 - (d : ℝ) / m) 0 ^ (m-i) * energy U m f := by
  apply le_trans (h.product hi hm)
  exact mul_le_mul_of_nonneg_right (product_le_power d i (m-i) m (by omega))
    (energy_nonneg _ _ _)
theorem contraction {U : Finset α} {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (f : Finset α → ℝ) :
    energy U i (average U m f) ≤ energy U m f := by
  have h : High U m 0 f := fun _ _ hc => (Nat.not_lt_zero _ hc).elim
  simpa using h.contraction hi hm
theorem vector_contraction {ι : Type*} (I : Finset ι) {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (F : ι → Finset α → ℝ)
    (h : ∀ a ∈ I, High U m d (F a)) :
    (∑ a ∈ I, energy U i (average U m (F a))) ≤
      max (1 - (d : ℝ) / m) 0 ^ (m-i) * ∑ a ∈ I, energy U m (F a) := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => (h a ha).contraction hi hm
end HighDegree
end
section
open Finset
namespace PrefixMixing
variable {B : Type*} [Fintype B]
def frobSq (M : B → B → ℝ) := ∑ i, ∑ j, M i j ^ 2
variable {A G C : Type*} [Fintype G] [Fintype C]
end PrefixMixing
end
section
open Finset
namespace PrefixMixing
variable {α I J A G : Type*}
def postperm (I : Type*) (w : Equiv.Perm α) : Equiv.Perm (I → α) where
  toFun z i := w (z i)
  invFun z i := w.symm (z i)
  left_inv z := funext fun i => w.symm_apply_apply (z i)
  right_inv z := funext fun i => w.apply_symm_apply (z i)
def valid (x : J → α) (z : I → α) : Prop :=
  Function.Injective z ∧ ∀ i j, z i ≠ x j
variable [DecidableEq I] [Fintype α]
variable [Fintype G]
end PrefixMixing
end
section
namespace LowDegree
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {V X G : Type*}
def uniformWeight (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹
def centeredWeight [Fintype G] (w : G → ℝ) (g : G) : ℝ :=
  w g - uniformWeight G g
theorem uniformWeight_sum [Fintype G] [Nonempty G] :
    (∑ g : G, uniformWeight G g) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]
variable [Fintype G] [Fintype X]
theorem walk_sum (w : G → ℝ) (a : G → Equiv.Perm X) (f : Rows X) :
    walk w a f = ∑ g, w g • pull (a g) f := by
  ext x
  let ev : Rows X →ₗ[ℝ] ℝ :=
    { toFun := fun u => u x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change (∑ g, w g * f (a g x)) = ev (∑ g, w g • pull (a g) f)
  rw [map_sum]
  rfl
theorem pull_isometry (p : Equiv.Perm X) (f : Rows X) : ‖pull p f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp p (fun x => ‖f x‖ ^ 2)
theorem probability_contraction (w : G → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) : ‖walk w a f‖ ≤ ‖f‖ := by
  rw [walk_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ g, w g * ‖f‖ := by
      apply sum_congr rfl
      intro g _
      rw [norm_smul, pull_isometry, Real.norm_of_nonneg (hw g)]
    _ ≤ ‖f‖ := by rw [← sum_mul, hone, one_mul]
theorem walk_preserves_sum (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) :
    (∑ x, walk w a f x) = ∑ x, f x := by
  simp only [walk_apply]
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, hone, one_mul]
variable [Group G]
theorem uniform_invariant (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (f : Rows X) (k : G) (x : X) :
    walk (uniformWeight G) a f (a k x) = walk (uniformWeight G) a f x := by
  rw [walk_apply, walk_apply]
  apply Fintype.sum_equiv (Equiv.mulRight k)
  intro g
  change uniformWeight G g * f (a g (a k x)) = uniformWeight G (g*k) * f (a (g*k) x)
  rw [ha]
  rfl
theorem uniform_absorb (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (f : Rows X) : walk w a (walk (uniformWeight G) a f) = walk (uniformWeight G) a f := by
  ext x
  rw [walk_apply]
  simp only [uniform_invariant a ha, ← sum_mul, hone, one_mul]
theorem uniform_residual (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖f - walk (uniformWeight G) a f‖ ≤ ‖f‖ := by
  have hs : (walk (uniformWeight G) a).IsSymmetric := by
    apply walk_symmetric _ _ (Equiv.inv G) (fun _ => rfl)
    intro g x
    change a g⁻¹ (a g x) = x
    rw [← ha, inv_mul_cancel, ha1]
  have he := hs f (walk (uniformWeight G) a f)
  rw [uniform_absorb _ uniformWeight_sum a ha, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, ← he]
  linarith only [sq_nonneg ‖walk (uniformWeight G) a f‖]
theorem centered_eq (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (f : Rows X) :
    walk (centeredWeight w) a f = walk w a (f - walk (uniformWeight G) a f) := by
  rw [map_sub, uniform_absorb _ hone a ha]
  ext x
  change (∑ g, (w g - uniformWeight G g) * f (a g x)) =
    (∑ g, w g * f (a g x)) - ∑ g, uniformWeight G g * f (a g x)
  simp only [sub_mul, sum_sub_distrib]
theorem centered_contraction (w : G → ℝ) (hw : ∀ g, 0 ≤ w g)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ‖f‖ := by
  rw [centered_eq _ hone a ha]
  exact (probability_contraction w hw hone a _).trans (uniform_residual a ha ha1 f)
theorem centered_of_mean_zero (w : G → ℝ)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows X, (∑ x, u x) = 0 → ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ξ * ‖f‖ := by
  rw [centered_eq _ hone a ha]
  have h0 : (∑ x, (f - walk (uniformWeight G) a f) x) = 0 := by
    change (∑ x, (f x - walk (uniformWeight G) a f x)) = 0
    rw [sum_sub_distrib, walk_preserves_sum _ uniformWeight_sum, sub_self]
  exact (hmix _ h0).trans (mul_le_mul_of_nonneg_left (uniform_residual a ha ha1 f) hξ)
theorem onTuple_mul (D : ℕ) (g h : Equiv.Perm V) (z : Tuple V D) :
    onTuple D (g*h) z = onTuple D g (onTuple D h z) :=
  Function.Embedding.ext fun _ => rfl
theorem onTuple_one (D : ℕ) (z : Tuple V D) :
    onTuple D (1 : Equiv.Perm V) z = z :=
  Function.Embedding.ext fun _ => rfl
theorem onEntry_mul (i s : ℕ) (g h : Equiv.Perm V) (z : Entry V i s) :
    onEntry i s (g*h) z = onEntry i s g (onEntry i s h z) := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (g*h).toEmbedding =
      (z.1.val.map h.toEmbedding).map g.toEmbedding
    rw [map_map]
    rfl
  · exact Prod.ext (onTuple_mul s g h _) (onTuple_mul s g h _)
theorem onEntry_one (i s : ℕ) (z : Entry V i s) :
    onEntry i s (1 : Equiv.Perm V) z = z := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (1 : Equiv.Perm V).toEmbedding = z.1.val
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      exact (show y = x from h) ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  · exact Prod.ext (onTuple_one s _) (onTuple_one s _)
variable [Fintype V] [DecidableEq V]
theorem centered_field_contraction (i s : ℕ)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (f : Rows (Entry V i s)) :
    ‖walk (centeredWeight w) (onEntry i s) f‖ ≤ ‖f‖ :=
  centered_contraction w hw hone _ (onEntry_mul i s) (onEntry_one i s) f
theorem centered_tuple_contraction (D : ℕ)
    (w : Equiv.Perm V → ℝ) (hone : ∑ g, w g = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖) (f : Rows (Tuple V D)) :
    ‖walk (centeredWeight w) (onTuple D) f‖ ≤ ξ * ‖f‖ :=
  centered_of_mean_zero w hone _ (onTuple_mul D) (onTuple_one D) hξ hmix f
theorem probability_layer_bound {t s D i m : ℕ}
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk (centeredWeight w) (onEntry i s) (B x) =
      B (walk (centeredWeight w) (onEntry m s) x))
    (hL : ∀ x, walk (centeredWeight w) (onEntry t s) (L x) =
      L (walk (centeredWeight w) (onEntry m s) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hw' (g : Equiv.Perm V) : centeredWeight w g⁻¹ = centeredWeight w g := by
    simp only [centeredWeight, uniformWeight, hinv]
  exact field_layer_bound hd hn (centeredWeight w) id (Equiv.inv _) hw'
    (fun g x => g.symm_apply_apply x) B L hB hL hξ
    (centered_tuple_contraction D w hone hξ hmix)
    (centered_field_contraction i s w hw hone) havg hhigh f
end
end LowDegree
end
section
namespace LayerNorm
open LowDegree Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i m s t : ℕ}
def count (V : Type*) [Fintype V] (m : ℕ) : ℝ :=
  ((univ : Finset V).powersetCard m).card
def scale (V : Type*) [Fintype V] (m i : ℕ) : ℝ :=
  Real.sqrt (count V m / count V i)
def beta (m i t : ℕ) : ℝ :=
  Real.sqrt (max (1 - ((t+1 : ℕ) : ℝ) / m) 0 ^ (m-i))
def field (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s) (S : Finset V) : ℝ :=
  if h : S.card = m then x (⟨S,h⟩,p) else 0
omit [Fintype V] [DecidableEq V] in
@[simp] theorem field_apply (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s)
    (S : Layer V m) : field x p S.val = x (S,p) := by
  unfold field
  rw [dif_pos S.property]
omit [DecidableEq V] in
theorem count_nonneg (V : Type*) [Fintype V] (m : ℕ) : 0 ≤ count V m := Nat.cast_nonneg _
omit [DecidableEq V] in
theorem count_pos (hm : m ≤ Fintype.card V) : 0 < count V m := by
  unfold count
  apply Nat.cast_pos.mpr
  rw [card_pos, powersetCard_nonempty, card_univ]
  exact hm
omit [DecidableEq V] in
theorem scale_sq (V : Type*) [Fintype V] (m i : ℕ) :
    (scale V m i)^2 = count V m / count V i :=
  Real.sq_sqrt (div_nonneg (count_nonneg _ _) (count_nonneg _ _))
theorem beta_sq (m i t : ℕ) :
    (beta m i t)^2 = max (1 - ((t+1 : ℕ) : ℝ) / m) 0 ^ (m-i) :=
  Real.sq_sqrt (pow_nonneg (le_max_right _ _) _)
theorem beta_nonneg (m i t : ℕ) : 0 ≤ beta m i t := Real.sqrt_nonneg _
theorem beta_min (m i t : ℕ) : beta m i (min m t) = beta m i t := by
  by_cases hm : m = 0
  · subst m
    simp [beta]
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz (r : ℕ) (hr : m ≤ r) : max (1 - ((r+1 : ℕ) : ℝ) / m) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr (by omega))))
  rcases le_total t m with ht | ht
  · rw [min_eq_right ht]
  · unfold beta
    rw [min_eq_left ht, hz m le_rfl, hz t ht]
omit [DecidableEq V] in
private lemma layer_sum (j : ℕ) (g : Layer V j → ℝ) (f : Finset V → ℝ)
    (h : ∀ S, g S = f S.val) :
    (∑ S, g S) = ∑ S ∈ (univ : Finset V).powersetCard j, f S := by
  refine sum_bij' (fun S _ => S.val) (fun S hS => ⟨S,(mem_powersetCard.mp hS).2⟩)
    (fun S _ => mem_powersetCard.mpr ⟨subset_univ _,S.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun S _ => h S)
omit [DecidableEq V] in
private lemma count_mul_energy (j : ℕ) (f : Finset V → ℝ) :
    count V j * DeletionStep.energy univ j f =
      ∑ S ∈ (univ : Finset V).powersetCard j, f S ^ 2 := by
  unfold count DeletionStep.energy
  by_cases hc : ((univ : Finset V).powersetCard j).card = 0
  · rw [card_eq_zero.mp hc]
    simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)
omit [DecidableEq V] in
theorem norm_formula (y : Rows (Entry V i s)) (a : ℝ)
    (F : Tuple V s × Tuple V s → Finset V → ℝ)
    (h : ∀ e : Entry V i s, y e = a * F e.2 e.1.val) :
    ‖y‖ ^ 2 = count V i * (a^2 * ∑ p, DeletionStep.energy univ i (F p)) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type, sum_comm]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_assoc, mul_comm _ (a^2), mul_assoc, count_mul_energy, mul_sum]
  apply layer_sum
  intro S
  rw [Real.inner_apply, h]
  ring
omit [DecidableEq V] in
theorem norm_sq (x : Rows (Entry V m s)) :
    ‖x‖ ^ 2 = count V m * ∑ p, DeletionStep.energy univ m (field x p) := by
  have h := norm_formula x 1 (field x) (by
    rintro ⟨S,p⟩
    rw [one_mul]
    exact (field_apply x p S).symm)
  simpa only [one_pow, one_mul] using h
theorem average_norm_sq (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) :
    ‖B x‖ ^ 2 = count V m *
      ∑ p, DeletionStep.energy univ i (HighDegree.average univ m (field x p)) := by
  rw [norm_formula (B x) (scale V m i)
    (fun p => HighDegree.average univ m (field x p)) (hb x)]
  rw [scale_sq, ← mul_assoc, mul_div_cancel₀ _ (count_pos (hi.trans hm)).ne']
theorem havg (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) : ‖B x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [average_norm_sq hi hm B hb x, norm_sq x]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact sum_le_sum fun p _ => HighDegree.contraction hi (by rw [card_univ]; exact hm) (field x p)
theorem high_of_kernel (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) (p : Tuple V s × Tuple V s) :
    HighDegree.High univ m (t+1) (field x p) := by
  apply (HighDegree.high_iff_average_zero ht (by rw [card_univ]; exact hm) (field x p)).mpr
  intro S hS
  let e : Entry V t s := (⟨S,(mem_powersetCard.mp hS).2⟩,p)
  change HighDegree.average univ m (field x e.2) e.1.val = 0
  rw [← hl x e, hz]
  rfl
theorem hhigh (hi : i ≤ m) (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) : ‖B x‖ ≤ beta m i t * ‖x‖ := by
  have hβ := beta_nonneg m i t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (norm_nonneg _))).mp
  rw [average_norm_sq hi hm B hb x, mul_pow, beta_sq, norm_sq x, mul_left_comm _ (count V m)]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact HighDegree.vector_contraction univ hi (by rw [card_univ]; exact hm)
    (field x) (fun p _ => high_of_kernel hm ht L hl x hz p)
end
end LayerNorm
end
section
open Finset BoundaryDecay
namespace PatternDecay
abbrev Layer (α : Type*) [Fintype α] (s : ℕ) :=
  ↥((univ : Finset α).powersetCard s)
variable {α κ Ω O : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype O]
omit [DecidableEq α] in
lemma layer_card {s : ℕ} (A : Layer α s) : A.val.card = s :=
  (mem_powersetCard.mp A.property).2
omit [DecidableEq α] [DecidableEq κ] in
noncomputable def enumerate (A : Layer α (Fintype.card κ)) : κ ≃ ↥A.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, layer_card])
noncomputable def orderedTuple (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    κ ↪ α where
  toFun i := (enumerate p.1 (p.2 i)).val
  inj' _ _ h := p.2.injective ((enumerate p.1).injective (Subtype.ext h))
def entries (a : κ ↪ α) : Finset α := univ.image a
omit [DecidableEq κ] in
lemma entries_ordered (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    entries (orderedTuple p) = p.1.val := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (enumerate p.1 (p.2 i)).property
  · intro ha
    let b : ↥p.1.val := ⟨a,ha⟩
    refine mem_image.mpr ⟨p.2.symm ((enumerate p.1).symm b), mem_univ _, ?_⟩
    change (enumerate p.1 (p.2 (p.2.symm ((enumerate p.1).symm b)))).val = a
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
omit [DecidableEq κ] in
lemma ordered_bijective :
    Function.Bijective (orderedTuple (κ := κ) (α := α)) := by
  constructor
  · rintro ⟨A,σ⟩ ⟨B,τ⟩ he
    have he' := congrArg entries he
    rw [entries_ordered, entries_ordered] at he'
    have hAB : A = B := Subtype.ext he'
    subst B
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply (enumerate A).injective
      exact Subtype.ext (congrArg (fun a : κ ↪ α => a i) he)
    rw [hστ]
  · intro a
    let A : Layer α (Fintype.card κ) := ⟨entries a, mem_powersetCard.mpr
      ⟨subset_univ _, (card_image_of_injective _ a.injective).trans card_univ⟩⟩
    let r : κ → ↥A.val := fun i => ⟨a i, mem_image_of_mem a (mem_univ i)⟩
    let t := (enumerate A).symm ∘ r
    have ht : Function.Injective t := by
      intro i j he
      exact a.injective (congrArg Subtype.val ((enumerate A).symm.injective he))
    let σ : Equiv.Perm κ := Equiv.ofBijective t ht.bijective_of_finite
    refine ⟨(A,σ), ?_⟩
    apply Function.Embedding.ext
    intro i
    change (enumerate A ((enumerate A).symm (r i))).val = a i
    rw [Equiv.apply_symm_apply]
noncomputable def tupleEquiv :
    (κ ↪ α) ≃ Layer α (Fintype.card κ) × Equiv.Perm κ :=
  (Equiv.ofBijective orderedTuple ordered_bijective).symm
omit [DecidableEq κ] in
lemma tupleEquiv_entries (a : κ ↪ α) :
    entries a = (tupleEquiv a).1.val := by
  have h : orderedTuple (tupleEquiv a) = a := tupleEquiv.symm_apply_apply a
  exact (congrArg entries h).symm.trans (entries_ordered _)
end PatternDecay
end
section
open Finset PatternDecay BoundaryDecay
namespace Conjugation
def Balanced {A B : Type*} (p : A → B) : Prop :=
  ∀ b c, ∃ e : Equiv.Perm A, ∀ a, p a = b ↔ p (e a) = c
theorem sum_balanced {A B : Type*} [Fintype A] [Fintype B] {p : A → B}
    (hp : Balanced p) (f : B → ℝ) :
    (∑ a, f (p a)) = (Fintype.card A : ℝ) * ((∑ b, f b) / (Fintype.card B : ℝ)) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h =>
    let b₀ := p (Classical.arbitrary A)
    let c := Fintype.card {a // p a = b₀}
    have card (b : B) : Fintype.card {a // p a = b} = c := by
      obtain ⟨e, he⟩ := hp b b₀
      exact Fintype.card_congr (e.subtypeEquiv he)
    have eq (g : B → ℝ) : (∑ a, g (p a)) = (c : ℝ) * ∑ b, g b := by
      rw [← Fintype.sum_fiberwise' p g, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [sum_const, card_univ, nsmul_eq_mul, card b]
    have count := eq (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at count
    have hb : 0 < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from ⟨b₀⟩)
    rw [eq, count, mul_assoc, ← mul_div_assoc, mul_comm (Fintype.card B : ℝ),
        mul_div_cancel_right₀ _ hb.ne']
variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
def imageTuple (x : κ ↪ α) (h : Equiv.Perm α) : κ ↪ α := x.trans h.toEmbedding
omit [DecidableEq α] [DecidableEq κ] in
theorem image_balanced (x : κ ↪ α) : Balanced (imageTuple x) := by
  intro X Y
  obtain ⟨p,hp⟩ := ExtendTuples.extend X Y
  let e : Equiv.Perm (Equiv.Perm α) :=
    { toFun := fun h => h.trans p
      invFun := fun h => h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  constructor
  · intro he
    apply Function.Embedding.ext
    intro i
    change p (imageTuple x h i) = Y i
    rw [he, hp]
  · intro he
    apply Function.Embedding.ext
    intro i
    apply p.injective
    rw [hp]
    exact congrArg (fun z : κ ↪ α => z i) he
end Conjugation
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset LowDegree
namespace SupersetMap
variable {V : Type*} [Fintype V] [DecidableEq V] {m i : ℕ}
theorem count_supersets (hi : i ≤ m) (A : Layer V i) :
    (((univ : Finset V).powersetCard m).filter (fun S => A.val ⊆ S)).card =
      (Fintype.card V - i).choose (m-i) := by
  have hc : ((univ : Finset V) \ A.val).card = Fintype.card V - i := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, A.property]
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun S _ => S \ A.val) (fun R _ => R ∪ A.val) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h, ha⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset ha, (mem_powersetCard.mp h).2, A.property]
  · intro R hR
    obtain ⟨hr, hcard⟩ := mem_powersetCard.mp hR
    have hd : Disjoint R A.val :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hr hx)).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hcard, A.property, Nat.sub_add_cancel hi]
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.mp hS).2
  · intro R hR
    have hr := (mem_powersetCard.mp hR).1
    ext x
    rw [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hr hx)).2⟩⟩
end SupersetMap
end
section
open Finset
namespace PrefixMixing
variable {A G C I J α : Type*} [Fintype A]
lemma exceptional {c p δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (E : A → ℝ)
    (h0 : ∀ x, 0 ≤ E x) (hE : c * ∑ x, E x ≤ p * δ^2) :
    c * (∑ x, if δ^2 < E x then (1 : ℝ) else 0) ≤ p := by
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  rw [mul_assoc, sum_mul]
  apply le_trans _ hE
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro x _
  split
  · rw [one_mul]; exact le_of_lt ‹_›
  · rw [zero_mul]; exact h0 x
variable [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] [Fintype G] [Fintype C]
end PrefixMixing
end
section
namespace Complement
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}
def outside (x : Fin i ↪ V) : Finset V := (univ.image x)ᶜ
theorem card (x : Fin i ↪ V) : Fintype.card ↥(outside x) = Fintype.card V - i := by
  rw [Fintype.card_coe, outside, card_compl, card_image_of_injective _ x.injective,
    card_univ, Fintype.card_fin]
theorem mem_outside {x : Fin i ↪ V} {a : V} :
    a ∈ outside x ↔ ∀ j, a ≠ x j := by
  simp [outside, eq_comm]
variable {x : Fin i ↪ V} {f : (Fin s → V) → ℝ}
end
end Complement
end
section
open Finset LowDegree LayerNorm
namespace SupersetMap
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}
def avg (V : Type*) [Fintype V] [DecidableEq V] (m i s : ℕ) (b : ℝ) :
    Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s) where
  toFun f := WithLp.toLp 2 (fun e =>
    (b / (Fintype.card V - i).choose (m-i)) *
      ∑ P : Layer V m, if e.1.val ⊆ P.val then f (P,e.2) else 0)
  map_add' x y := by
    ext e
    simp only [PiLp.add_apply, ← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro P _
    split <;> simp
  map_smul' r x := by
    ext e
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm r]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro P _
    split <;> simp
theorem commutes {G : Type*} [Fintype G] (w : G → ℝ) (a : G → Equiv.Perm V)
    (b : ℝ) (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (avg V m i s b x) =
      avg V m i s b (walk w (fun g => onEntry m s (a g)) x) :=
  supersets_intertwine w a _ (b / (Fintype.card V - i).choose (m-i)) (fun _ _ => rfl) x
theorem avg_apply (hi : i ≤ m) (b : ℝ) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s b x e = b * HighDegree.average univ m (field x e.2) e.1.val := by
  change (b / (Fintype.card V - i).choose (m-i)) *
    (∑ P : Layer V m, if e.1.val ⊆ P.val then x (P,e.2) else 0) = _
  unfold HighDegree.average
  dsimp only
  rw [count_supersets hi e.1, sum_filter, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 2
  symm
  apply sum_bij (fun S hS => (⟨S,(mem_powersetCard.mp hS).2⟩ : Layer V m))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · exact fun P _ => ⟨P.val,mem_powersetCard.mpr ⟨subset_univ _, P.property⟩,rfl⟩
  · intro S hS
    rw [field, dif_pos (mem_powersetCard.mp hS).2]
theorem unscaled (hi : i ≤ m) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s 1 x e = HighDegree.average univ m (field x e.2) e.1.val := by
  rw [avg_apply hi, one_mul]
theorem avg_smul (hi : i ≤ m) (b : ℝ) (f : Rows (Entry V m s)) :
    avg V m i s b f = b • avg V m i s 1 f := by
  ext e
  rw [avg_apply hi, PiLp.smul_apply, unscaled hi]
  rfl
theorem scaled_bound {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (avg V m i s (scale V m i) f)‖ ≤
        max ξ (beta m i (D-2*s)) * ‖f‖ := by
  let t := min m (D-2*s)
  have ht : t ≤ m := min_le_left _ _
  have hd : t + 2*s ≤ D := by unfold t; omega
  let B := avg V m i s (scale V m i)
  let L := avg V m t s 1
  have h1 := havg hi hm B (avg_apply hi _)
  have h2 := hhigh hi hm ht B L (avg_apply hi _) (unscaled ht)
  rw [← beta_min m i (D-2*s)]
  exact probability_layer_bound hd hn w hw hone hinv B L
    (commutes (centeredWeight w) id _) (commutes (centeredWeight w) id _)
    hξ hmix h1 h2 f
def meanSq {j : ℕ} (f : Rows (Entry V j s)) : ℝ := ‖f‖^2 / count V j
theorem lemma_six {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    meanSq (walk (centeredWeight w) (onEntry i s) (avg V m i s 1 f)) ≤
        (max ξ (beta m i (D-2*s)))^2 * meanSq f := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (scaled_bound hi hm hs hn w hw hone hinv hξ hmix f) 2
  rw [avg_smul hi, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    scale_sq, mul_pow, div_mul_eq_mul_div, mul_div_assoc] at h
  unfold meanSq
  rw [← mul_div_assoc, le_div_iff₀ (count_pos hm), mul_comm _ (count V m)]
  exact h
end
end SupersetMap
end
section
open Finset LowDegree LayerNorm SupersetMap PrefixMixing
namespace MatrixTransfer
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
def layerEquiv (V : Type*) [Fintype V] (i : ℕ) :
    PatternDecay.Layer V (Fintype.card (Fin i)) ≃ Layer V i where
  toFun S := ⟨S.val, (PatternDecay.layer_card S).trans (Fintype.card_fin i)⟩
  invFun S := ⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,
    S.property.trans (Fintype.card_fin i).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
def ord (V : Type*) [Fintype V] [DecidableEq V] (i : ℕ) :
    Tuple V i ≃ Layer V i × Equiv.Perm (Fin i) :=
  PatternDecay.tupleEquiv.trans ((layerEquiv V i).prodCongr (Equiv.refl _))
def index (x : Tuple V i) : Layer V i := (ord V i x).1
theorem index_val (x : Tuple V i) : (index x).val = univ.image x :=
  (PatternDecay.tupleEquiv_entries x).symm
omit [DecidableEq V] in
lemma card_layer : (Fintype.card (Layer V i) : ℝ) = count V i := by
  rw [← Fintype.card_congr (layerEquiv V i)]
  simp [PatternDecay.Layer,count]
lemma mean_index (c : ℝ) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (f : Layer V i → ℝ) :
    c * ∑ x : Tuple V i, f (index x) = (∑ S, f S) / count V i := by
  have hc : (Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr (ord V i),
      Fintype.card_prod, Nat.cast_mul, card_layer] at hc1
    exact Eq.trans (by ring) hc1
  have hn : count V i ≠ 0 := by intro he; rw [he, mul_zero] at hc; exact zero_ne_one hc
  unfold index
  rw [Equiv.sum_comp (ord V i) (fun p => f p.1), Fintype.sum_prod_type_right]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  apply (eq_div_iff hn).mpr
  calc
    _ = ((Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i) * ∑ S, f S := by ring
    _ = _ := by rw [hc,one_mul]
def block (E : Rows (Entry V i s)) (S : Layer V i) (z t : Fin s → V) : ℝ :=
  if hz : Function.Injective z then
    if ht : Function.Injective t then E (S,⟨z,hz⟩,⟨t,ht⟩) else 0
  else 0
lemma inj_sum (f : (Fin s → V) → ℝ) (g : Tuple V s → ℝ)
    (hi : ∀ z : Tuple V s, f z = g z)
    (hz : ∀ z, ¬ Function.Injective z → f z = 0) :
    (∑ z, f z) = ∑ z, g z := by
  let u := fun z : Tuple V s => (z : Fin s → V)
  have he : (∑ z ∈ univ.image u, f z) = ∑ z, g z := by
    rw [sum_image]
    · exact sum_congr rfl fun z _ => hi z
    · exact fun _ _ _ _ h => Function.Embedding.ext (congrFun h)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hn
  exact hz z (fun h => hn (mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩))
lemma block_norm (E : Rows (Entry V i s)) :
    (∑ S, frobSq (block E S)) = ‖E‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro S _
  rw [Fintype.sum_prod_type]
  unfold frobSq
  apply inj_sum
  · intro z
    apply inj_sum
    · intro t
      simp [block,z.injective,t.injective,pow_two]
    · intro t ht
      simp [block,ht]
  · intro z hz
    simp [block,hz]
theorem mean_block (E : Rows (Entry V i s)) (c : ℝ)
    (hc1 : (∑ _x : Tuple V i, c) = 1) :
    c * ∑ x : Tuple V i, frobSq (block E (index x)) = meanSq E := by
  rw [mean_index c hc1 (fun S => frobSq (block E S)), block_norm]
  rfl
def relabel (i : ℕ) (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) :=
  walk σ (onEntry i s) (avg V m i s 1 M)
theorem centered_entry (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) (e : Entry V i s) :
    relabel i (centeredWeight σ) M e =
      relabel i σ M e - relabel i (uniformWeight _) M e := by
  simp only [relabel,walk_apply,centeredWeight,sub_mul,sum_sub_distrib]
def prefixRow (x : Tuple V i) : Fin i → V := x
variable {G C : Type*} [Fintype G] [Fintype C]
end
end MatrixTransfer
end
section
namespace ClassField
open LowDegree Finset
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {m s : ℕ}
theorem class_mass (v : A → ℝ) :
    (∑ b, ∑ c, v b * v c / (∑ k, v k)) = ∑ k, v k := by
  simp only [← sum_div, ← mul_sum, ← sum_mul]
  by_cases h : (∑ k, v k) = 0
  · simp [h]
  · exact mul_div_cancel_right₀ _ h
theorem diagonal_mass (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) =
      ((univ.filter (fun l => (∑ k, v l k) ≠ 0)).card : ℝ) / Fintype.card A := by
  classical
  let c := (1 : ℝ) / (Fintype.card A : ℝ)
  let M (l : L) := ∑ k, v l k
  have hmul (l : L) (b : A) : v l b * v l b = c * v l b := by
    rcases hv l b with h | h
    · simp only [h, mul_zero]
    · rw [h]
  have hdiag (l : L) :
      (∑ b, v l b * v l b / (∑ k, v l k)) = if M l ≠ 0 then c else 0 := by
    simp only [hmul, ← sum_div, ← mul_sum]
    change c * M l / M l = _
    by_cases h : M l = 0
    · simp [h]
    · rw [if_pos h, mul_div_cancel_right₀ _ h]
  simp only [hdiag, ← sum_filter, sum_const, nsmul_eq_mul, c, M, ← mul_div_assoc, mul_one]
end ClassField
end
section
namespace ClassWalk
open LowDegree Finset PrefixMixing
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {i m s : ℕ}
noncomputable def coeff (i m : ℕ) (σ : Equiv.Perm V → ℝ) (x : Tuple V i)
    (h : Equiv.Perm V) (Q : Layer V m) :=
  if (onLayer i h (MatrixTransfer.index x)).val ⊆ Q.val then
    σ h / (Fintype.card V - i).choose (m-i)
  else 0
theorem coeff_nonneg (σ : Equiv.Perm V → ℝ) (hσ : ∀ h, 0 ≤ σ h)
    (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) : 0 ≤ coeff i m σ x h Q := by
  unfold coeff
  split
  · exact div_nonneg (hσ h) (Nat.cast_nonneg _)
  · exact le_rfl
theorem coeff_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ)
    (x : Tuple V i) (h : Equiv.Perm V) : (∑ Q, coeff i m σ x h Q) = σ h := by
  let P := onLayer i h (MatrixTransfer.index x)
  have hc : ((univ : Finset (Layer V m)).filter (fun Q => P.val ⊆ Q.val)).card =
      (Fintype.card V - i).choose (m-i) := by
    rw [← SupersetMap.count_supersets hi P]
    refine card_bij' (fun Q _ => Q.val)
      (fun S hs => ⟨S,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩) ?_ ?_ ?_ ?_
    · intro Q hQ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, Q.property⟩,
        (mem_filter.mp hQ).2⟩
    · intro S hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hp : 0 < (((Fintype.card V - i).choose (m-i)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold coeff
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ hp.ne']
end ClassWalk
end
section
open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer
namespace BallMixing
noncomputable section
variable {V A L Ω : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] [Fintype Ω] {i m s D : ℕ}
def weights (label : Layer V m → A → L) [DecidableEq L] (ν : A → ℝ)
    (Q : Layer V m) (l : L) (b : A) : ℝ := if label Q b = l then ν b else 0
end
end BallMixing
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace InvariantEntries
open Finset LowDegree MatrixTransfer _root_.BabaiDiameter.Complement
variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}
def lift (x : Tuple V i) (z : Fin s ↪ ↥(outside x)) : Tuple V s :=
  ⟨fun k => (z k).val, fun _ _ h => z.injective (Subtype.ext h)⟩
end InvariantEntries
end
section
namespace WordBall
open Finset BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {W : ℕ}
def spells (S : Finset (Equiv.Perm V)) (W : ℕ) (g : Equiv.Perm V) : Prop :=
  ∃ l : List (Equiv.Perm V), (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g
def ball (S : Finset (Equiv.Perm V)) (W : ℕ) : Finset (Equiv.Perm V) := by
  classical
  exact univ.filter (spells S W)
variable {S : Finset (Equiv.Perm V)} {a b : Equiv.Perm V}
@[simp] theorem mem_ball : a ∈ ball S W ↔ spells S W a := by
  classical
  simp [ball]
theorem one_mem (S : Finset (Equiv.Perm V)) (W : ℕ) : 1 ∈ ball S W :=
  mem_ball.mpr ⟨[],by simp⟩
instance (S : Finset (Equiv.Perm V)) (W : ℕ) : Nonempty ↥(ball S W) := ⟨⟨1,one_mem S W⟩⟩
theorem mul_mem {R : ℕ} (ha : a ∈ ball S W) (hb : b ∈ ball S R) :
    a*b ∈ ball S (W+R) := by
  obtain ⟨u,hu,hU,rfl⟩ := mem_ball.mp ha
  obtain ⟨v,hv,hV,rfl⟩ := mem_ball.mp hb
  refine mem_ball.mpr ⟨u ++ v, ?_, ?_, List.prod_append⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hu c) (hv c)
  · rw [List.length_append]
    exact Nat.add_le_add hU hV
theorem inv_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) : a⁻¹ ∈ ball S W := by
  obtain ⟨u,hu,hU,rfl⟩ := mem_ball.mp ha
  refine mem_ball.mpr ⟨(u.reverse.map fun g => g⁻¹), ?_, by simpa, ?_⟩
  · intro c hc
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    exact hs g (hu g (List.mem_reverse.mp hg))
  · clear hu hU ha
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [List.reverse_cons,List.map_append,List.prod_append,ih]
      simp
theorem quotient_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hb : b ∈ ball S W) :
    b⁻¹*a ∈ ball S (2*W) := by
  rw [two_mul]
  exact mul_mem (inv_mem hs hb) ha
def NoSmall (S : Finset (Equiv.Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ ball S (2*W), g ≠ 1 →
    51 * Fintype.card V < 100 * (univ.filter (fun v => g v ≠ v)).card
theorem fixed_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (fixed (b.val⁻¹*a.val)).card < 49 * Fintype.card V := by
  have hd : b.val⁻¹ * a.val ≠ 1 := by
    intro he
    exact hne (Subtype.ext (inv_mul_eq_one.mp he).symm)
  have hp := h _ (quotient_mem hs a.property b.property) hd
  have he := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => (b.val⁻¹ * a.val) v = v)
  rw [card_univ] at he
  change 51 * Fintype.card V <
    100 * (univ.filter (fun v => ¬ (b.val⁻¹ * a.val) v = v)).card at hp
  unfold fixed
  omega
end
end WordBall
end
section
namespace RestrictedQuotient
open Finset LowDegree _root_.BabaiDiameter.Complement BoundaryDecay
variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}
def agreements (a b : Equiv.Perm V) := univ.filter (fun v => a v = b v)
theorem mem_agreements {a b : Equiv.Perm V} {v : V} :
    v ∈ agreements a b ↔ a v = b v := by simp [agreements]
end RestrictedQuotient
end
section
open Finset LowDegree BoundaryDecay RestrictedQuotient
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m : ℕ}
def enumerate (Q : Layer V m) : Fin m ≃ ↥Q.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,Q.property])
def label (Q : Layer V m) (a : ↥(ball S W)) : Tuple V m where
  toFun k := a.val (enumerate Q k).val
  inj' _ _ h := (enumerate Q).injective (Subtype.ext (a.val.injective h))
theorem label_iff (Q : Layer V m) (a b : ↥(ball S W)) :
    label Q a = label Q b ↔ ∀ v ∈ Q.val, a.val v = b.val v := by
  constructor
  · intro he v hv
    obtain ⟨k,hk⟩ := (enumerate Q).surjective ⟨v,hv⟩
    have hh : a.val (enumerate Q k).val = b.val (enumerate Q k).val :=
      congrArg (fun z : Tuple V m => z k) he
    rwa [hk] at hh
  · intro h
    exact Function.Embedding.ext fun k => h _ (enumerate Q k).property
theorem label_card (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (Tuple V m) = (Fintype.card V).descFactorial m := by
  unfold Tuple
  rw [Fintype.card_embedding_eq,Fintype.card_fin]
theorem agreements_eq (a b : Equiv.Perm V) :
    agreements a b = fixed (b⁻¹*a) := by
  ext v
  rw [mem_agreements, fixed, mem_filter, and_iff_right (mem_univ _)]
  change a v = b v ↔ b.symm (a v) = v
  exact (b.symm_apply_eq).symm
theorem agreements_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (agreements a.val b.val).card < 49 * Fintype.card V := by
  rw [agreements_eq]
  exact fixed_lt hs h a b hne
end
end WordBall
end
section
namespace BallBounds
theorem identity_bound (n m B : ℕ) (hn : 1 < n) (hB : 0 < B) :
    (n.descFactorial m : ℝ) / B ≤
      (n : ℝ) ^ ((m : ℝ) - Real.log (B : ℝ) / Real.log (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by positivity
  have hlog := (Real.log_pos hn').ne'
  have he : (n : ℝ) ^ (Real.log (B : ℝ) / Real.log (n : ℝ)) = B := by
    rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ hlog, Real.exp_log (by positivity)]
  rw [Real.rpow_sub hp, Real.rpow_natCast, he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow n m
open LayerNorm
end BallBounds
end
section
open Finset LowDegree BoundaryDecay _root_.BabaiDiameter.Complement MatrixTransfer
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m i s : ℕ}
def images (S : Finset (Equiv.Perm V)) (W m : ℕ) :
    Layer V m → ↥(ball S W) → Tuple V m := label
def element (S : Finset (Equiv.Perm V)) (W : ℕ) : ↥(ball S W) → Equiv.Perm V :=
  Subtype.val
theorem agree (S : Finset (Equiv.Perm V)) (W m : ℕ) (Q : Layer V m)
    (b c : ↥(ball S W)) (he : images S W m Q b = images S W m Q c) :
    ∀ v ∈ Q.val, element S W b v = element S W c v := (label_iff Q b c).mp he
def identityCap (S : Finset (Equiv.Perm V)) (W m : ℕ) : ℝ :=
  ((Fintype.card V).descFactorial m : ℝ) / (ball S W).card
def exponent (S : Finset (Equiv.Perm V)) (W : ℕ) : ℝ :=
  Real.log (ball S W).card / Real.log (Fintype.card V)
end
end WordBall
end
section
namespace RestrictionCount
open Finset LowDegree WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m s : ℕ} (S : Finset (Equiv.Perm V)) (W : ℕ) (Q : Layer V m)
def labels : Finset (Tuple V m) := univ.image (images S W m Q)
def fiber (l : Tuple V m) : Finset ↥(ball S W) :=
  univ.filter (fun b => images S W m Q b = l)
abbrev weight (Q : Layer V m) :=
  BallMixing.weights (images S W m) (uniformWeight ↥(ball S W)) Q
theorem unit_ne : (1 : ℝ) / (ball S W).card ≠ 0 :=
  div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1,one_mem S W⟩).ne')
theorem weight_eq (l : Tuple V m) (b : ↥(ball S W)) :
    weight S W Q l b =
      if images S W m Q b = l then (1 : ℝ) / (ball S W).card else 0 := by
  simp only [weight, BallMixing.weights, uniformWeight, Fintype.card_coe, one_div]
theorem fiber_mass (l : Tuple V m) :
    (∑ b, weight S W Q l b) = (fiber S W Q l).card * ((1 : ℝ) / (ball S W).card) := by
  simp only [weight_eq, ← sum_filter, sum_const, nsmul_eq_mul, fiber]
theorem support :
    (univ.filter fun l => (∑ b, weight S W Q l b) ≠ 0) = labels S W Q := by
  ext l
  simp only [mem_filter, mem_univ, true_and, fiber_mass, mul_ne_zero_iff,
    and_iff_left (unit_ne S W), Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty, fiber, labels]
def diag : ℝ := ∑ l, ∑ b, weight S W Q l b * weight S W Q l b / (∑ k, weight S W Q l k)
theorem diagonal : diag S W Q = ((labels S W Q).card : ℝ) / (ball S W).card := by
  have hv (l : Tuple V m) (b : ↥(ball S W)) :
      weight S W Q l b = 0 ∨ weight S W Q l b = 1 / (Fintype.card ↥(ball S W) : ℝ) := by
    rw [weight_eq, Fintype.card_coe]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [diag, ClassField.diagonal_mass (weight S W Q) hv, support, Fintype.card_coe]
theorem diagonal_le : diag S W Q ≤ identityCap S W m := by
  rw [diagonal, identityCap, ← label_card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)
theorem power_bound (hn : 1 < Fintype.card V) :
    diag S W Q ≤ (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W) :=
  (diagonal_le S W Q).trans
    (BallBounds.identity_bound _ _ _ hn (card_pos.mpr ⟨1,one_mem S W⟩))
end
end RestrictionCount
end
section
namespace Accuracy
open Finset LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
def Accurate (D : ℕ) (σ : Equiv.Perm V → ℝ) : Prop :=
  ∀ z : Tuple V D, (∑ t : Tuple V D,
    |(∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
      (Fintype.card (Tuple V D) : ℝ)⁻¹|) / 2 ≤ Real.exp (-10 * D)
noncomputable def entry (σ : Equiv.Perm V → ℝ) (z t : Tuple V D) : ℝ :=
  (∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
    (Fintype.card (Tuple V D) : ℝ)⁻¹
lemma entry_symm (σ : Equiv.Perm V → ℝ) (hinv : ∀ g, σ g⁻¹ = σ g)
    (z t : Tuple V D) : entry σ z t = entry σ t z := by
  unfold entry
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple D g z = t then σ g else 0) =
    (if onTuple D g⁻¹ t = z then σ g⁻¹ else 0)
  have he : onTuple D g z = t ↔ onTuple D g⁻¹ t = z := by
    constructor
    · intro e
      rw [← e, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro e
      rw [← e, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he, hinv]
lemma centered_action (σ : Equiv.Perm V → ℝ) (u : Rows (Tuple V D))
    (hu : (∑ t, u t) = 0) (z : Tuple V D) :
    walk σ (onTuple D) u z = ∑ t, entry σ z t * u t := by
  rw [walk_apply]
  unfold entry
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hu, mul_zero, sub_zero]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [ite_mul]
lemma row_sq {X : Type*} [Fintype X] (a v : X → ℝ)
    {r : ℝ} (hr : (∑ t, |a t|) ≤ r) :
    (∑ t, a t * v t)^2 ≤ r * ∑ t, |a t| * (v t)^2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun t => Real.sqrt |a t|) (fun t => Real.sqrt |a t| * |v t|)
  have he (t : X) : Real.sqrt |a t| * (Real.sqrt |a t| * |v t|) = |a t * v t| := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _), abs_mul]
  simp only [he, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at hcs
  calc
    _ = |∑ t, a t * v t|^2 := (sq_abs _).symm
    _ ≤ (∑ t, |a t * v t|)^2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
    _ ≤ (∑ t, |a t|) * ∑ t, |a t| * (v t)^2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hr
      (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
lemma norm_sq {X : Type*} [Fintype X] (u : Rows X) :
    ‖u‖ ^ 2 = ∑ t, (u t)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, sq]
theorem spectral (σ : Equiv.Perm V → ℝ) (hinv : ∀ g, σ g⁻¹ = σ g)
    (h : Accurate D σ) (u : Rows (Tuple V D)) (hu : (∑ x, u x) = 0) :
    ‖walk σ (onTuple D) u‖ ≤ (2 * Real.exp (-10 * D)) * ‖u‖ := by
  let r := 2 * Real.exp (-10 * D)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hrow (z : Tuple V D) : (∑ t, |entry σ z t|) ≤ r := by
    unfold entry r
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (h z)
  have hcol (t : Tuple V D) : (∑ z, |entry σ z t|) ≤ r := by
    simp_rw [fun z => entry_symm σ hinv z t]
    exact hrow t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [norm_sq, mul_pow, norm_sq]
  calc
    _ ≤ ∑ z, r * ∑ t, |entry σ z t| * (u t)^2 := by
      apply sum_le_sum
      intro z _
      rw [centered_action σ u hu]
      exact row_sq (entry σ z) (fun t => u t) (hrow z)
    _ = r * ∑ t, (∑ z, |entry σ z t|) * (u t)^2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ r * ∑ t, r * (u t)^2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hcol t) (sq_nonneg _)) hr
    _ = _ := by rw [← mul_sum, ← mul_assoc, ← sq]
end Accuracy
end
section
namespace WordBall
open Finset LowDegree RestrictedQuotient
variable {V : Type*} [Fintype V] [DecidableEq V] {m F : ℕ} {S : Finset (Equiv.Perm V)} {W : ℕ}
def single (z : V) : Tuple V 1 :=
  ⟨fun _ => z, fun _ _ _ => Subsingleton.elim _ _⟩
end WordBall
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset LowDegree MatrixTransfer PrefixMixing
namespace WordBall
noncomputable section
def eta : ℝ := 1/10^12
def alpha : ℝ := eta/10^5
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W i s D : ℕ}
end
end WordBall
end
section
namespace Law
open Finset LowDegree
noncomputable section
structure Prob (V : Type*) [Fintype V] [DecidableEq V] where
  w : Equiv.Perm V → ℝ
  nonneg : ∀ g, 0 ≤ w g
  total : ∑ g, w g = 1
namespace Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {p q : Prob V} {S : Finset (Equiv.Perm V)} {R T i k : ℕ} {e : ℝ}
def E (p : Prob V) (f : Equiv.Perm V → ℝ) : ℝ := ∑ g, p.w g * f g
def unif (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w := uniformWeight _
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := uniformWeight_sum
def Supported (p : Prob V) (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g, p.w g ≠ 0 → g ∈ WordBall.ball S R
def Err (p : Prob V) (k : ℕ) (e : ℝ) : Prop :=
  ∀ x : Tuple V k, ∀ f : Tuple V k → ℝ, (∀ y, |f y| ≤ 1) →
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e
theorem ext (h : ∀ g, p.w g = q.w g) : p = q := by
  cases p
  cases q
  congr
  exact funext h
theorem E_const (p : Prob V) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]
theorem E_sub (p : Prob V) (f g : Equiv.Perm V → ℝ) :
    p.E (fun h => f h - g h) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]
theorem E_mul (p : Prob V) (c : ℝ) (f : Equiv.Perm V → ℝ) :
    p.E (fun h => c * f h) = c * p.E f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun h _ => mul_left_comm _ _ _
theorem abs_E_le (p : Prob V) (f : Equiv.Perm V → ℝ) {a : ℝ}
    (hf : ∀ g, |f g| ≤ a) : |p.E f| ≤ a := by
  unfold E
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (p.E_const a).le
  refine sum_le_sum fun g _ => ?_
  rw [abs_mul, abs_of_nonneg (p.nonneg g)]
  exact mul_le_mul_of_nonneg_left (hf g) (p.nonneg g)
def thenP (p q : Prob V) : Prob V where
  w k := ∑ h, q.w h * p.w (h⁻¹ * k)
  nonneg _ := sum_nonneg fun h _ => mul_nonneg (q.nonneg h) (p.nonneg _)
  total := by
    rw [sum_comm]
    have hsum (h : Equiv.Perm V) : ∑ k, p.w (h⁻¹ * k) = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.total
    simp only [← mul_sum, hsum, mul_one, q.total]
theorem E_thenP (p q : Prob V) (f : Equiv.Perm V → ℝ) :
    (p.thenP q).E f = p.E (fun g => q.E (fun h => f (h*g))) := by
  simp only [E, thenP, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun g h =>
    p.w g * (q.w h * f (h * g)))]
  refine sum_congr rfl fun h _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  change p.w g * (q.w h * f (h*g)) = q.w h * p.w (h⁻¹ * (h*g)) * f (h*g)
  rw [inv_mul_cancel_left]
  ac_rfl
theorem unif_thenP (p : Prob V) : (unif V).thenP p = unif V := by
  apply ext
  intro g
  simp only [thenP, unif, uniformWeight, ← sum_mul, p.total, one_mul]
theorem Supported.thenP (hp : p.Supported S R) (hq : q.Supported S T) :
    (p.thenP q).Supported S (R+T) := by
  intro k hk
  by_contra h
  apply hk
  refine sum_eq_zero fun b _ => ?_
  by_cases hb : q.w b = 0
  · rw [hb, zero_mul]
  by_cases ha : p.w (b⁻¹ * k) = 0
  · rw [ha, mul_zero]
  have hm := WordBall.mul_mem (hq b hb) (hp _ ha)
  rw [mul_inv_cancel_left, Nat.add_comm] at hm
  exact (h hm).elim
theorem Err.thenP (hp : p.Err k e) (q : Prob V) : (p.thenP q).Err k e := by
  intro x f hf
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hp x (fun y => q.E (fun h => f (onTuple k h y)))
    (fun _ => q.abs_E_le _ (fun _ => hf _))
theorem Err.mono (hp : p.Err k e) (hk : i ≤ k) (hn : k ≤ Fintype.card V) :
    p.Err i e := by
  intro x f hf
  let inc : Fin i ↪ Fin k :=
    ⟨fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin k => t.val) h)⟩
  obtain ⟨y⟩ : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨b,hb⟩ := ExtendTuples.extend (inc.trans y) x
  let z := onTuple k b y
  have he (g : Equiv.Perm V) : inc.trans (onTuple k g z) = onTuple i g x :=
    Function.Embedding.ext fun a => congrArg g (hb a)
  have h := hp z (fun t => f (inc.trans t)) (fun _ => hf _)
  simpa only [he] using h
end Prob
end
end Law
end
section
namespace Law.Prob
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p q : Prob V} {S : Finset (Equiv.Perm V)} {R k : ℕ} {e d : ℝ}
def imageMass (p : Prob V) (x y : Tuple V k) : ℝ :=
  ∑ g, if onTuple k g x = y then p.w g else 0
theorem E_image (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) = ∑ y, p.imageMass x y * f y := by
  simp only [imageMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, E]
theorem E_unif (x : Tuple V k) (f : Tuple V k → ℝ) :
    (unif V).E (fun g => f (onTuple k g x)) =
      ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y := by
  have hu := Conjugation.sum_balanced (Conjugation.image_balanced x) f
  have hG : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [E, unif, uniformWeight, ← mul_sum]
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
    (∑ g, f (Conjugation.imageTuple x g)) = _
  rw [hu, inv_mul_cancel_left₀ hG, div_eq_inv_mul]
theorem E_diff (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) =
    ∑ y, (p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹) * f y := by
  rw [E_image, E_unif, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => (sub_mul _ _ _).symm
theorem err_iff (p : Prob V) (k : ℕ) (e : ℝ) :
    p.Err k e ↔ ∀ x : Tuple V k,
      (∑ y : Tuple V k, |(∑ g : Equiv.Perm V, if onTuple k g x = y then p.w g else 0) -
        (Fintype.card (Tuple V k) : ℝ)⁻¹|) ≤ e := by
  constructor
  · intro hp x
    let r (y : Tuple V k) := p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹
    let f (y : Tuple V k) : ℝ := if 0 ≤ r y then 1 else -1
    have hf (y : Tuple V k) : |f y| ≤ 1 := by unfold f; split <;> simp
    have hr (y : Tuple V k) : r y * f y = |r y| := by
      unfold f
      split
      · rename_i hy
        rw [abs_of_nonneg hy, mul_one]
      · rename_i hy
        rw [abs_of_neg (lt_of_not_ge hy), mul_neg_one]
    have h := hp x f hf
    rw [E_diff] at h
    change |∑ y, r y * f y| ≤ e at h
    simp only [hr] at h
    exact (le_abs_self _).trans h
  · intro hp x f hf
    rw [E_diff]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp x))
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf y)
theorem Err.scaled (hp : p.Err k e) (hd : 0 ≤ d) (x : Tuple V k)
    (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ d) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e*d := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    have hz (y) : f y = 0 := abs_eq_zero.mp (le_antisymm (hf y) (abs_nonneg _))
    simp only [hz, E_const, sub_self, abs_zero, mul_zero, le_rfl]
  · have hf' (y) : |f y / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hf y
    have h := hp x (fun y => f y / d) hf'
    simp only [E, ← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos hd] at h
    exact (div_le_iff₀ hd).mp h
theorem Err.mul (hp : p.Err k e) (hq : q.Err k d) (hd : 0 ≤ d) :
    (p.thenP q).Err k (e*d) := by
  intro x f hf
  let c := ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y
  let F (y : Tuple V k) := q.E (fun h => f (onTuple k h y))
  have hF (y) : |F y - c| ≤ d := by
    have h := hq y f hf
    rw [E_unif] at h
    exact h
  have h := hp.scaled hd x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right] at h
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact h
def reverse (p : Prob V) : Prob V where
  w g := p.w g⁻¹
  nonneg _ := p.nonneg _
  total := (Equiv.sum_comp (Equiv.inv _) p.w).trans p.total
theorem Supported.reverse (hp : p.Supported S R) (hs : ∀ g ∈ S, g⁻¹ ∈ S) :
    p.reverse.Supported S R := by
  intro g hg
  simpa only [inv_inv] using WordBall.inv_mem hs (hp g⁻¹ hg)
theorem thenP_reverse (p : Prob V) (g : Equiv.Perm V) :
    (p.thenP p.reverse).w g⁻¹ = (p.thenP p.reverse).w g := by
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change p.w h⁻¹ * p.w (h⁻¹ * g⁻¹) =
    p.w (g * h)⁻¹ * p.w ((g * h)⁻¹ * g)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_comm]
theorem copies (hp : p.Err k e) (he : 0 ≤ e) (hb : p.Supported S R) (l : ℕ) :
    ∃ q : Prob V, q.Err k (e^(l+1)) ∧ q.Supported S ((l+1)*R) := by
  induction l with
  | zero =>
    rw [zero_add, pow_one, one_mul]
    exact ⟨p,hp,hb⟩
  | succ l ih =>
    obtain ⟨q,hq,hbq⟩ := ih
    rw [pow_succ, Nat.succ_mul]
    exact ⟨q.thenP p,hq.mul hp he,hbq.thenP hb⟩
theorem amplify (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Err k e) (he : 0 ≤ e)
    (hb : p.Supported S R) (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Err k (e^l) ∧ q.Supported S (2*l*R) ∧ ∀ g, q.w g⁻¹ = q.w g := by
  have h := copies hp he hb (l-1)
  rw [Nat.sub_add_cancel hl] at h
  obtain ⟨q,hq,hbq⟩ := h
  rw [two_mul, add_mul]
  exact ⟨q.thenP q.reverse, hq.thenP _, hbq.thenP (hbq.reverse hs), thenP_reverse q⟩
end
end Law.Prob
end
section
open Law LowDegree Finset
namespace WordBall
theorem ball_mono {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {R T : ℕ} (h : R ≤ T) : ball S R ⊆ ball S T := by
  intro g hg
  obtain ⟨l,hs,hr,he⟩ := mem_ball.mp hg
  exact mem_ball.mpr ⟨l,hs,hr.trans h,he⟩
end WordBall
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer
namespace StepBridge
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W i s : ℕ} {σ p : Prob V}
def ident (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w g := if g = 1 then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp
end
end StepBridge
end
section
open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace TupleSplit
noncomputable section
variable {V : Type*} {i r k : ℕ}
def left (x : Tuple V (i+r)) : Tuple V i where
  toFun j := x (finSumFinEquiv (.inl j))
  inj' _ _ h := Sum.inl.inj (finSumFinEquiv.injective (x.injective h))
def right (x : Tuple V (i+r)) : Fin r → V :=
  fun j => x (finSumFinEquiv (.inr j))
def join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) : Tuple V (i+r) :=
  let a : Fin i ⊕ Fin r ↪ V := ⟨Sum.elim x z, by
    rintro (b|b) (c|c) he
    · exact congrArg Sum.inl (x.injective he)
    · exact (h.2 c b (Eq.symm he)).elim
    · exact (h.2 b c he).elim
    · exact congrArg Sum.inr (h.1 he)⟩
  finSumFinEquiv.symm.toEmbedding.trans a
theorem left_join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) :
    left (join x z h) = x := by
  apply Function.Embedding.ext
  intro j
  simp [left,join]
  rfl
theorem right_join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) :
    right (join x z h) = z := by
  funext j
  simp [right,join]
  rfl
theorem left_act (x : Tuple V (i+r)) (g : Equiv.Perm V) :
    left (onTuple (i+r) g x) = onTuple i g (left x) := rfl
theorem right_act (x : Tuple V (i+r)) (g : Equiv.Perm V) :
    right (onTuple (i+r) g x) = postperm (Fin r) g (right x) := rfl
end
end TupleSplit
end
section
open Finset LowDegree Law Law.Prob
namespace Law.Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {p : Prob V} {e : ℝ}
theorem accurate_iff (p : Prob V) (k : ℕ) :
    Accuracy.Accurate k p.w ↔ p.Err k (2 * Real.exp (-10 * k)) := by
  rw [err_iff]
  constructor
  · intro h x
    linarith only [h x]
  · intro h x
    linarith only [h x]
theorem Err.event (hp : p.Err k e) (x : Tuple V k) (A : Finset (Tuple V k)) :
    |(∑ g, if onTuple k g x ∈ A then p.w g else 0) -
      (A.card : ℝ) / Fintype.card (Tuple V k)| ≤ e / 2 := by
  let f := fun y : Tuple V k => if y ∈ A then (1 : ℝ) else 0
  have h := hp x (fun y => 2 * f y - 1) (by intro y; unfold f; split <;> norm_num)
  have hA : (unif V).E (fun g => f (onTuple k g x)) =
      (A.card : ℝ) / Fintype.card (Tuple V k) := by
    rw [E_unif]
    simp only [f,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have hB : p.E (fun g => f (onTuple k g x)) =
      ∑ g, if onTuple k g x ∈ A then p.w g else 0 := by
    simp only [E,f,mul_ite,mul_one,mul_zero]
  rw [E_sub,E_sub,E_const,E_const,sub_sub_sub_cancel_right,E_mul,E_mul,hA,hB,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]
end Law.Prob
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
open LayerNorm
namespace Ten
noncomputable section
def threshold (L : ℝ) := Real.exp (-1000 * L^2)
end
end Ten
end
section
namespace Ten
open Finset LowDegree Law
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
theorem image_nonneg (p : Prob V) (x y : Tuple V k) : 0 ≤ p.imageMass x y := by
  refine sum_nonneg fun g _ => ?_
  split
  · exact p.nonneg _
  · exact le_rfl
theorem image_indicator (p : Prob V) (x y : Tuple V k) :
    p.imageMass x y = p.E (fun g => if onTuple k g x = y then (1 : ℝ) else 0) := by
  simp only [Prob.imageMass, Prob.E, mul_ite, mul_one, mul_zero]
theorem reverse_image (p : Prob V) (x y : Tuple V k) :
    p.reverse.imageMass x y = p.imageMass y x := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple k g x = y then p.w g⁻¹ else 0) =
    (if onTuple k g⁻¹ y = x then p.w g⁻¹ else 0)
  have he : onTuple k g x = y ↔ onTuple k g⁻¹ y = x := by
    constructor
    · intro h
      rw [← h, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro h
      rw [← h, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he]
end Ten
end
section
open Finset LowDegree WordBall Law Law.Prob _root_.BabaiDiameter.Complement
namespace Eleven
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {j s U : ℕ} {p : Prob V}
lemma suffix_card (x : Tuple V j) (s : ℕ) :
    Fintype.card (Tuple ↥(outside x) s) = (Fintype.card V-j).descFactorial s := by
  rw [label_card,Complement.card]
lemma full_card (V : Type*) [Fintype V] (j s : ℕ) :
    Fintype.card (Tuple V (j+s)) =
      Fintype.card (Tuple V j) * (Fintype.card V-j).descFactorial s := by
  rw [label_card,label_card,Nat.mul_comm]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n:=Fintype.card V) (Nat.le_add_right j s)).symm
def imagesOf (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S U).image (fun g => onTuple j g x)
end
end Eleven
end
section
namespace Eleven
open LowDegree Finset Law Law.Prob _root_.BabaiDiameter.Complement InvariantEntries TupleSplit
variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}
def complete (x : Tuple V j) (z : Tuple ↥(outside x) s) : Tuple V (j+s) :=
  TupleSplit.join x (lift x z)
    ⟨(lift x z).injective,fun a => mem_outside.mp (z a).property⟩
lemma left_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    left (complete x z) = x := left_join _ _ _
lemma right_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    right (complete x z) = (lift x z : Fin s → V) := right_join _ _ _
lemma lift_injective (x : Tuple V j) :
    Function.Injective (lift (s := s) x) := by
  intro z t h
  apply Function.Embedding.ext
  intro a
  exact Subtype.ext (congrArg (fun u : Tuple V s => u a) h)
omit [Fintype V] [DecidableEq V] in
lemma split_ext {u v : Tuple V (j+s)}
    (hl : left u = left v) (hr : right u = right v) : u = v := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl b => exact congrArg (fun x : Tuple V j => x b) hl
  | inr b => exact congrFun hr b
theorem move_outside (x y : Tuple V j) (h : Equiv.Perm V)
    (hh : onTuple j h x = y) (v : Tuple ↥(outside x) s) :
    ∃ t : Tuple ↥(outside y) s, lift y t = onTuple s h (lift x v) := by
  subst y
  have ho (a : Fin s) : h (v a).val ∈ outside (onTuple j h x) := by
    apply mem_outside.mpr
    intro b he
    exact mem_outside.mp (v a).property b (h.injective he)
  refine ⟨⟨fun a => ⟨h (v a).val,ho a⟩,?_⟩,rfl⟩
  intro a b he
  exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))
lemma move_complete (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) (g : Equiv.Perm V) :
    onTuple (j+s) g (complete x z) = complete y v ↔
      onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v := by
  constructor
  · intro he
    have hl := congrArg (left (i := j) (r := s)) he
    have hr := congrArg (right (i := j) (r := s)) he
    rw [left_act,left_complete,left_complete] at hl
    rw [right_act,right_complete,right_complete] at hr
    exact ⟨hl,Function.Embedding.ext (congrFun hr)⟩
  · rintro ⟨hl,hr⟩
    apply split_ext
    · rw [left_act,left_complete,left_complete,hl]
    · rw [right_act,right_complete,right_complete]
      exact congrArg (fun t : Tuple V s => (t : Fin s → V)) hr
theorem mass_complete (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) :
    p.imageMass (complete x z) (complete y v) =
      ∑ g, if onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v then p.w g else 0 := by
  simp only [imageMass, move_complete]
theorem marginal (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s) :
    (∑ v : Tuple ↥(outside y) s, p.imageMass (complete x z) (complete y v)) =
      p.imageMass x y := by
  simp only [mass_complete]
  rw [sum_comm,imageMass]
  apply sum_congr rfl
  intro g _
  by_cases hg : onTuple j g x = y
  · obtain ⟨t,ht⟩ := move_outside x y g hg z
    rw [if_pos hg, sum_eq_single t]
    · exact if_pos ⟨hg,ht.symm⟩
    · intro v _ hvt
      exact if_neg (fun h => hvt (lift_injective y (h.2.symm.trans ht.symm)))
    · simp
  · simp [hg]
end Eleven
end
section
open Finset LowDegree Law Law.Prob WordBall _root_.BabaiDiameter.Complement
namespace Eleven
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ} {ε : ℝ}
abbrev Rest (x : Tuple V j) (s : ℕ) := Tuple ↥(outside x) s
def count (V : Type*) [Fintype V] (j : ℕ) : ℝ := Fintype.card (Tuple V j)
def width (V : Type*) [Fintype V] (j s : ℕ) : ℝ := (Fintype.card V-j).descFactorial s
omit [DecidableEq V] in
lemma width_pos (hs : j+s ≤ Fintype.card V) : 0 < width V j s := by
  unfold width
  rw [Nat.cast_pos,Nat.descFactorial_pos]
  omega
lemma full_size (V : Type*) [Fintype V] (j s : ℕ) :
    (Fintype.card (Tuple V (j+s)) : ℝ) = count V j * width V j s := by
  rw [full_card,Nat.cast_mul]
  rfl
lemma rest_size (x : Tuple V j) (s : ℕ) :
    (Fintype.card (Rest x s) : ℝ) = width V j s := by
  rw [suffix_card]
  rfl
lemma rest_exists (x : Tuple V j) (hs : j+s ≤ Fintype.card V) :
    Nonempty (Rest x s) := by
  apply Fintype.card_pos_iff.mp
  rw [suffix_card,Nat.descFactorial_pos]
  omega
lemma mass_error (p : Prob V) (x y : Tuple V j) (z : Rest x s)
    {γ : ℝ} (hb : 0 < width V j s)
    (hentry : ∀ v : Rest y s, |count V j * width V j s *
      p.imageMass (complete x z) (complete y v) - 1| ≤ γ) :
    |count V j * p.imageMass x y - 1| ≤ γ := by
  have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _ => hentry v)
  rw [sum_sub_distrib,← mul_sum,marginal,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,rest_size,mul_one,mul_comm (count V j),mul_assoc,← mul_sub_one,abs_mul,
    abs_of_pos hb] at ha
  exact (mul_le_mul_iff_right₀ hb).mp ha
end
end Eleven
end
section
namespace Eleven
open Finset LowDegree Law Law.Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {i k : ℕ}
theorem relative_mono {p : Prob V} {δ : ℝ} (hi : i ≤ k) (hk : k ≤ Fintype.card V)
    (h : ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ δ) :
    ∀ x y : Tuple V i, |(Fintype.card (Tuple V i):ℝ)*p.imageMass x y - 1| ≤ δ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  intro x y
  obtain ⟨z⟩ := rest_exists x hk
  apply mass_error p x y z (width_pos hk)
  intro v
  rw [← full_size]
  exact h (complete x z) (complete y v)
end Eleven
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset
namespace Twelve
noncomputable section
variable {X : Type*} [Fintype X]
def cls (E : Setoid X) (x : X) : Finset X := by
  classical
  exact univ.filter (fun y => E.r x y)
lemma mem_cls (E : Setoid X) (x y : X) : y ∈ cls E x ↔ E.r x y := by
  simp [cls]
def orbits (L : List (Equiv.Perm X)) : Setoid X where
  r x y := ∀ P : X → Prop, (∀ g ∈ L, ∀ z, P z ↔ P (g z)) → (P x ↔ P y)
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun h P hP => (h P hP).symm,
    fun h k P hP => (h P hP).trans (k P hP)⟩
omit [Fintype X] in
lemma gen_rel {L : List (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ L) (x : X) :
    (orbits L).r x (g x) := fun _ hP => hP _ hg x
end
end Twelve
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Fifteen
open Finset Law Law.Prob LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def draw (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : ℝ :=
  ∏ i, p.w (g i)
lemma draw_nn (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : 0 ≤ draw p g :=
  prod_nonneg fun _ _ => p.nonneg _
lemma draw_total (p : Prob V) (q : ℕ) : ∑ g : Fin q → Equiv.Perm V, draw p g = 1 := by
  unfold draw
  rw [← Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => p.w)]
  simp only [p.total,prod_const_one]
end
end Fifteen
end
section
namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {L : ℝ} {a b W R c : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
lemma log_ball_mono (S : Finset (Equiv.Perm V)) (hr : W ≤ R) :
    Real.log (ball S W).card ≤ Real.log (ball S R).card :=
  Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩))
    (Nat.cast_le.mpr (card_le_card (ball_mono hr)))
lemma exp_mono (S : Finset (Equiv.Perm V)) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hr : W ≤ R) : exponent S W ≤ exponent S R :=
  div_le_div_of_nonneg_right (log_ball_mono S hr) (by linarith only [hL])
end
end Sixteen
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Sixteen
open WordBall Real
lemma base_pos {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n:ℝ) := by
  by_contra! h
  linarith only [hL,log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]
theorem threshold (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    4*(⌈Real.log n^4⌉₊:ℝ) ≤ 5*Real.log n^4 ∧
    5*Real.log n^4 ≤ (n:ℝ)^((1:ℝ)/10000) ∧
    19*Real.log (Real.log n) ≤ (9/10:ℝ)*Real.log n := by
  have hn := base_pos hL
  let L := log n
  change 100000000 ≤ L at hL
  have hL0 : 0 < L := by linarith only [hL]
  refine ⟨?_,?_,?_⟩
  · change 4*(⌈L^4⌉₊:ℝ) ≤ 5*L^4
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ L^4 by positivity),
      pow_le_pow_left₀ (by norm_num) hL 4]
  · rw [rpow_def_of_pos hn]
    change 5*L^4 ≤ exp (L*(1/10000))
    have hs : 5*(120000:ℝ)^12 ≤ L^8 :=
      (by norm_num : 5*(120000:ℝ)^12 ≤ (100000000:ℝ)^8).trans
        (pow_le_pow_left₀ (by norm_num) hL 8)
    calc
      _ = (5*(120000:ℝ)^12)*L^4 / (120000:ℝ)^12 := by ring
      _ ≤ L^8*L^4 / (120000:ℝ)^12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
          (by norm_num)
      _ = (L/120000)^12 := by ring
      _ ≤ exp (L/120000)^12 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith only [add_one_le_exp (L/120000)]) 12
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  · change 19*log L ≤ 9/10*L
    have hh := log_le_sub_one_of_pos (show 0 < L/100 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hh
    linarith only [hL,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
end Sixteen
end
section
open Finset WordBall Law Law.Prob
namespace Sixteen
def Ready {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W D : ℕ) : Prop :=
  ∃ σ : Prob V, σ.Supported S W ∧ (∀ g, σ.w g⁻¹ = σ.w g) ∧ Accuracy.Accurate D σ.w
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W D R J : ℕ}
theorem Ready.mono (h : Ready S W D) (hW : W ≤ R) (hJ : J ≤ D)
    (hd : D ≤ Fintype.card V) : Ready S R J := by
  obtain ⟨σ,hσ,hinv,hmix⟩ := h
  refine ⟨σ,fun g hg => ball_mono hW (hσ g hg),hinv,(accurate_iff σ J).mpr ?_⟩
  have he := ((accurate_iff σ D).mp hmix).mono hJ hd
  intro x f hf
  refine (he x f hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Real.exp_le_exp]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hJ]
end Sixteen
end
section
namespace Sixteen
open WordBall Finset
theorem exp_upper {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W : ℕ) (hn : 9 ≤ Fintype.card V) :
    exponent S W ≤ (Fintype.card V : ℝ) := by
  have hn' : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hcard : (ball S W).card ≤ Fintype.card V ^ Fintype.card V := by
    refine (card_le_univ _).trans ?_
    have he := Fintype.card_le_of_injective (fun g : Equiv.Perm V => (g : V → V))
      (fun _ _ h => Equiv.ext (congrFun h))
    rwa [Fintype.card_fun] at he
  have hreal : ((ball S W).card : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    exact_mod_cast hcard
  have hpos : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S W⟩)
  rw [exponent, div_le_iff₀ (Real.log_pos hn')]
  simpa only [Real.log_pow] using Real.log_le_log hpos hreal
end Sixteen
end
section
namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def Nine (S : Finset (Equiv.Perm V)) : Prop :=
  ∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)),
    ∀ i, g (p i) = q i
def Child (S : Finset (Equiv.Perm V)) (U : ℕ) (H lo : ℝ) : Prop :=
  ∃ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)),
    9 ≤ Y.card ∧ Y.card < Fintype.card V ∧ lo ≤ Real.log Y.card ∧
    Real.log Y.card ≤ (999/1000 : ℝ)*Real.log (Fintype.card V) ∧
    (∀ g ∈ P, g⁻¹ ∈ P) ∧ Nine P ∧ H * Real.log Y.card ≤ exponent P 1 ∧
    ∀ R : ℕ, (∀ g ∈ alternatingGroup ↥Y, g ∈ ball P R) →
      Y.card.factorial ≤ 2*(ball S (2*U*R)).card
end
end Sixteen
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Sixteen
open WordBall Real
theorem start_degree (n : ℕ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) :
    let L := Real.log n
    let D := ⌈(100/alpha)*L⌉₊
    6 ≤ D ∧ D ≤ n ∧ (D:ℝ) ≤ L^3 ∧ (D:ℝ) ≤ 10^21*L := by
  intro L D
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  have hn : 0 < (n:ℝ) := by
    have hl : 0 < log n := by change 0 < L; linarith only [hL]
    by_contra! hh
    exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
  have hL0 : 0 < L := by linarith only [hL]
  have hbig : (10:ℝ)^21 ≤ L := calc
    _ ≤ (1000:ℝ)^10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL0).mp hll
  have ha : (100/alpha:ℝ) = 10^19 := by norm_num [alpha,eta]
  have hl : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
  have hu : (D:ℝ) < (100/alpha)*L+1 := Nat.ceil_lt_add_one (by rw [ha]; positivity)
  rw [ha] at hl hu
  have hD : (D:ℝ) ≤ 10^21*L := by linarith only [hu,hL]
  have hD3 : (D:ℝ) ≤ L^3 := calc
    _ ≤ 10^21*L := hD
    _ ≤ L*L := mul_le_mul_of_nonneg_right hbig hL0.le
    _ = L^2 := (sq _).symm
    _ ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  refine ⟨?_,?_,hD3,hD⟩
  · exact_mod_cast (show (6:ℝ) ≤ D by linarith only [hl,hL])
  · have hlog := log_le_sub_one_of_pos (show 0 < L/4 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hlog
    apply (Nat.cast_le (α := ℝ)).mp
    refine hD3.trans ((log_le_log_iff (by positivity) hn).mp ?_)
    rw [log_pow,Nat.cast_ofNat]
    change 3*log L ≤ L
    linarith only [hlog,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
end Sixteen
end
end BabaiDiameter
end
section
namespace BabaiDiameter
namespace Sixteen
open WordBall LowDegree Law Law.Prob Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W k : ℕ}
theorem half_test (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y)
    (x : Tuple V k) (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) / 2| ≤
      1/2 := by
  let M : ℝ := Fintype.card (Tuple V k)
  let c := 1 / (2*M)
  have hM : 0 < M := by
    unfold M
    rw [label_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hc : (∑ _y : Tuple V k, c) = 1/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change M * (1 / (2*M)) = 1/2
    field_simp
  have htot : ∑ y, p.imageMass x y = 1 := by
    have h := p.E_image x (fun _ => 1)
    simp only [E_const, mul_one] at h
    exact h.symm
  have hu : (unif V).E (fun g => f (onTuple k g x)) / 2 = ∑ y, c * f y := by
    rw [E_unif, sum_div]
    refine sum_congr rfl fun y _ => ?_
    change M⁻¹ * f y / 2 = (1 / (2*M)) * f y
    ring
  rw [E_image, hu, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, (p.imageMass x y - c) := by
      refine sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ p.imageMass x y - c := sub_nonneg.mpr (hp x y)
      rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf y)
    _ = _ := by rw [sum_sub_distrib, htot, hc]; norm_num
theorem two_steps (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k, 1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y) :
    (p.thenP p).Err k (1/2) := by
  have he : p.Err k 1 := by
    intro x f hf
    have hr := abs_le.mp (half_test p hn hp x f hf)
    have hu := abs_le.mp ((unif V).abs_E_le (fun g => f (onTuple k g x)) (fun _ => hf _))
    exact abs_le.mpr ⟨by linarith only [hr.1,hu.2], by linarith only [hr.2,hu.1]⟩
  intro x f hf
  let c := (∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y) / 2
  let F (y : Tuple V k) := p.E (fun g => f (onTuple k g y))
  have hF (y) : |F y - c| ≤ 1/2 := by
    have h := half_test p hn hp y f hf
    rw [E_unif] at h
    exact h
  have hh := he.scaled (by norm_num : (0 : ℝ) ≤ 1/2) x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right, one_mul] at hh
  rw [← unif_thenP p, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hh
end Sixteen
end BabaiDiameter
namespace BabaiDiameter
namespace Sixteen
open WordBall LowDegree Law Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {k : ℕ}
theorem short_path (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V k) (g : Equiv.Perm V)
    (hg : g ∈ Subgroup.closure (S : Set (Equiv.Perm V))) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = onTuple k g x := by
  let N := Fintype.card (Tuple V k)
  let C (r : ℕ) := (ball S r).image fun b => onTuple k b x
  have hx (r : ℕ) : x ∈ C r := mem_image.mpr ⟨1,one_mem S r,onTuple_one k x⟩
  have hfix : ∃ r < N, C (r+1) ⊆ C r := by
    by_contra! h
    have hcard (r : ℕ) (hr : r ≤ N) : r < (C r).card := by
      induction r with
      | zero => exact card_pos.mpr ⟨x,hx 0⟩
      | succ r ih =>
        have hlt : (C r).card < (C (r+1)).card :=
          card_lt_card ⟨image_mono _ (ball_mono (Nat.le_succ _)),h r hr⟩
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) hlt
    exact (hcard N le_rfl).not_ge (card_le_univ _)
  obtain ⟨r,hr,hstable⟩ := hfix
  have hstep (a : Equiv.Perm V) (ha : a ∈ S) (z : Tuple V k) (hz : z ∈ C r) :
      onTuple k a z ∈ C r := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have ha' : a ∈ ball S 1 := mem_ball.mpr ⟨[a],by simp [ha]⟩
    apply hstable
    refine mem_image.mpr ⟨a*b,?_,onTuple_mul _ _ _ _⟩
    rw [Nat.add_comm]
    exact WordBall.mul_mem ha' hb
  have hreach : ∀ z, z ∈ C r ↔ onTuple k g z ∈ C r := by
    refine Subgroup.closure_induction
      (p := fun a _ => ∀ z, z ∈ C r ↔ onTuple k a z ∈ C r) ?_ ?_ ?_ ?_ hg
    · intro a ha z
      refine ⟨hstep a ha z,fun hz => ?_⟩
      simpa only [← onTuple_mul, inv_mul_cancel, onTuple_one] using hstep a⁻¹ (hs a ha) _ hz
    · intro z
      rw [onTuple_one]
    · intro a b _ _ h₁ h₂ z
      rw [onTuple_mul]
      exact (h₂ z).trans (h₁ _)
    · intro a _ h₁ z
      simpa only [← onTuple_mul,mul_inv_cancel,onTuple_one] using (h₁ (onTuple k a⁻¹ z)).symm
  obtain ⟨b,hb,he⟩ := mem_image.mp ((hreach x).mp (hx r))
  exact ⟨b,ball_mono hr.le hb,he⟩
theorem nine_reach (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) (h : Nine S)
    (hk : k ≤ 9) (x y : Tuple V k) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = y := by
  obtain ⟨z⟩ : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  let i : Fin k ↪ Fin 9 := Fin.castLEEmb hk
  obtain ⟨a,ha⟩ := ExtendTuples.extend (i.trans z) x
  obtain ⟨b,hb⟩ := ExtendTuples.extend (i.trans z) y
  obtain ⟨g,hg,he⟩ := h (onTuple 9 a z) (onTuple 9 b z)
  obtain ⟨c,hc,he'⟩ := short_path hs x g hg
  refine ⟨c,hc,he'.trans (Function.Embedding.ext fun j => ?_)⟩
  change g (x j) = y j
  rw [← ha j,← hb j]
  exact he (i j)
theorem pair_law (R : ℕ) [Nonempty (Tuple V k)]
    (ht : ∀ x y : Tuple V k, ∃ b ∈ ball S R, onTuple k b x = y) :
    ∃ q : Prob V, q.Supported S R ∧ ∀ x y : Tuple V k,
      1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y := by
  choose f hmem hact using ht
  let B := (univ : Finset (Tuple V k × Tuple V k)).image fun z => f z.1 z.2
  have hf (x y : Tuple V k) : f x y ∈ B := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  have hc : 0 < B.card := by
    obtain ⟨x⟩ : Nonempty (Tuple V k) := inferInstance
    exact card_pos.mpr ⟨_,hf x x⟩
  have hu : B.card ≤ Fintype.card (Tuple V k)^2 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,pow_two]
  let q : Prob V :=
    { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
      nonneg := fun g => by split <;> positivity
      total := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)] }
  refine ⟨q,?_,?_⟩
  · intro g hg
    have hg' : g ∈ B := by by_contra h; simp [q,h] at hg
    obtain ⟨z,_,rfl⟩ := mem_image.mp hg'
    exact hmem _ _
  · intro x y
    unfold Prob.imageMass
    refine le_trans ?_ (single_le_sum (f := fun g => if onTuple k g x = y then q.w g else 0)
      (fun g _ => ite_nonneg (q.nonneg g) le_rfl) (mem_univ (f x y)))
    rw [if_pos (hact x y)]
    change _ ≤ if f x y ∈ B then (B.card : ℝ)⁻¹ else 0
    rw [if_pos (hf x y),← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
lemma row_sum (p : Prob V) (x : Tuple V k) :
    ∑ y, p.imageMass x y = 1 := by
  simpa only [Prob.E_const,mul_one] using (p.E_image x (fun _ => 1)).symm
lemma row_product (p q : Prob V) (x y : Tuple V k) :
    (p.thenP q.reverse).imageMass x y = ∑ z, p.imageMass x z * q.imageMass y z := by
  have h (z : Tuple V k) :
      q.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = q.imageMass y z :=
    (Ten.image_indicator q.reverse z y).symm.trans (Ten.reverse_image q z y)
  rw [Ten.image_indicator,Prob.E_thenP]
  simp only [onTuple_mul,h]
  exact p.E_image x (q.imageMass y)
theorem increase {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → ℝ) (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1)
    (j : ℕ) (hj : j ≤ Fintype.card X)
    (hp' : ∀ z, (j : ℝ)/(2*(Fintype.card X : ℝ)^2) ≤ p z)
    (hq' : ∀ z, 1/(Fintype.card X : ℝ)^2 ≤ q z) :
    ((j : ℝ)+1)/(2*(Fintype.card X : ℝ)^2) ≤ ∑ z, p z * q z := by
  let N := (Fintype.card X : ℝ)
  let a := (j : ℝ)/(2*N^2)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hhalf : 1/2 ≤ 1 - N*a := by
    unfold a
    field_simp
    linarith only [hle]
  calc
    _ = (1/2)*(1/N^2) + a := by unfold a N; ring
    _ ≤ (1 - N*a)*(1/N^2) + a :=
      add_le_add (mul_le_mul_of_nonneg_right hhalf (by positivity)) le_rfl
    _ = ∑ z, ((p z - a)*(1/N^2) + a*q z) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,hp,hq,
        sum_const,card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hq' z) (sub_nonneg.mpr (hp' z))
      exact (add_le_add h (le_refl (a*q z))).trans_eq (by unfold a N; ring)
theorem repeat_law [Nonempty (Tuple V k)] (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {R : ℕ} (q : Prob V) (hsupp : q.Supported S R)
    (hq : ∀ x y : Tuple V k, 1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y)
    (j : ℕ) (hj : j ≤ Fintype.card (Tuple V k)) :
    ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ x y : Tuple V k,
      (j : ℝ) / (2 * (Fintype.card (Tuple V k) : ℝ)^2) ≤ p.imageMass x y := by
  induction j with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have h : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [h]
      exact one_mem _ _
    · intro x y
      rw [Nat.cast_zero,zero_div]
      exact Ten.image_nonneg _ x y
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨p,hp,hp'⟩ := ih hj'
    rw [Nat.succ_mul]
    refine ⟨p.thenP q.reverse,hp.thenP (hsupp.reverse hs),fun x y => ?_⟩
    rw [row_product,Nat.cast_succ]
    exact increase _ _ (row_sum p x) (row_sum q y) j hj' (hp' x) (hq y)
end Sixteen
end BabaiDiameter
namespace BabaiDiameter
section
namespace Three
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]
def comm (a b : Perm V) := a*b*a⁻¹*b⁻¹
def near (a : Perm V) (x : V) : Finset V := {a x, a⁻¹ x}
def iso (a b : Perm V) : Finset V :=
  (a.support ∩ b.support).filter fun x =>
    Disjoint (near a x) b.support ∧ Disjoint (near b x) a.support
def hits (a : Perm V) (N : Finset V) := a.support.filter fun x => x ∈ N ∧ a x ∈ N
end Three
end
section
namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x : V}
lemma ainv (a : Perm V) (x : V) : a (a⁻¹ x) = x := a.apply_symm_apply x
lemma inva (a : Perm V) (x : V) : a⁻¹ (a x) = x := a.symm_apply_apply x
variable [Fintype V] [DecidableEq V]
lemma inv_fix (h : x ∉ a.support) : a⁻¹ x = x := by
  apply a.injective
  rw [ainv,Perm.notMem_support.mp h]
lemma inv_mem (h : x ∈ a.support) : a⁻¹ x ∈ a.support := by
  rw [← Perm.apply_mem_support (f:=a),ainv]
  exact h
theorem support_cover (a b : Perm V) :
    let I := a.support ∩ b.support
    (comm a b).support ⊆ I ∪ I.image a ∪ I.image b := by
  intro I x hx
  have hm := Perm.mem_support.mp hx
  change a (b (a⁻¹ (b⁻¹ x))) ≠ x at hm
  by_cases ha : x ∈ a.support
  · by_cases hb : x ∈ b.support
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hb⟩))))
    · have h' : a⁻¹ x ∈ b.support := by
        by_contra hn
        exact hm (by rw [inv_fix hb,Perm.notMem_support.mp hn,ainv])
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨_,mem_inter.mpr ⟨inv_mem ha,h'⟩,ainv _ _⟩))))
  · have h' : b⁻¹ x ∈ a.support := by
      by_contra hn
      exact hm (by rw [inv_fix hn,ainv,Perm.notMem_support.mp ha])
    have hb : x ∈ b.support := by
      by_contra hn
      rw [inv_fix hn] at h'
      exact ha h'
    exact mem_union.mpr (.inr
      (mem_image.mpr ⟨_,mem_inter.mpr ⟨h',inv_mem hb⟩,ainv _ _⟩))
lemma hits_le (a b : Perm V) :
    let I := a.support ∩ b.support
    (hits a b.support).card ≤ (I ∩ I.image a).card := by
  intro I
  rw [← card_image_of_injective (hits a b.support) a.injective]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb,hb'⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨Perm.apply_mem_support.mpr ha,hb'⟩,
    mem_image.mpr ⟨x,mem_inter.mpr ⟨ha,hb⟩,rfl⟩⟩
lemma cover_bound (a b : Perm V) :
    let I := a.support ∩ b.support
    (comm a b).support.card + (hits a b.support).card + (hits b a.support).card ≤
      3*I.card := by
  intro I
  have ha := hits_le a b
  have hb := hits_le b a
  dsimp only at ha hb
  rw [inter_comm b.support a.support] at hb
  have h₁ := card_union_add_card_inter I (I.image a)
  have h₂ := card_union_add_card_inter (I ∪ I.image a) (I.image b)
  rw [card_image_of_injective I a.injective] at h₁
  rw [card_image_of_injective I b.injective] at h₂
  have hb' : (hits b a.support).card ≤ ((I ∪ I.image a) ∩ I.image b).card :=
    hb.trans (card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _)))
  have hs := card_le_card (support_cover a b)
  change (hits a b.support).card ≤ (I ∩ I.image a).card at ha
  change (comm a b).support.card ≤ (I ∪ I.image a ∪ I.image b).card at hs
  omega
lemma iso_conditions (h : x ∈ iso a b) :
    x ∈ a.support ∧ x ∈ b.support ∧ a x ∉ b.support ∧ a⁻¹ x ∉ b.support ∧
      b x ∉ a.support ∧ b⁻¹ x ∉ a.support := by
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  exact ⟨ha,hb,disjoint_left.mp h₁ (by simp [near]),disjoint_left.mp h₁ (by simp [near]),
    disjoint_left.mp h₂ (by simp [near]),disjoint_left.mp h₂ (by simp [near])⟩
theorem isolated_cycle (h : x ∈ iso a b) :
    comm a b x = a x ∧ comm a b (a x) = b x ∧ comm a b (b x) = x := by
  obtain ⟨_,_,ha,ha',hb,hb'⟩ := iso_conditions h
  simp only [comm,Perm.mul_apply]
  refine ⟨?_,?_,?_⟩
  · rw [inv_fix hb',ainv]
  · rw [inv_fix ha,inva,Perm.notMem_support.mp hb]
  · rw [inva,Perm.notMem_support.mp ha',ainv]
def triples (a b : Perm V) :=
  iso a b ∪ (iso a b).image a ∪ (iso a b).image b
lemma triples_card (a b : Perm V) : (triples a b).card = 3*(iso a b).card := by
  have h₁ : Disjoint (iso a b) ((iso a b).image a) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact (iso_conditions hx).2.2.1 (iso_conditions hy).2.1
  have h₂ : Disjoint (iso a b ∪ (iso a b).image a) ((iso a b).image b) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    apply (iso_conditions hx).2.2.2.2.1
    rcases mem_union.mp hy with h | h
    · exact (iso_conditions h).1
    · obtain ⟨z,hz,he⟩ := mem_image.mp h
      rw [← he]
      exact Perm.apply_mem_support.mpr (iso_conditions hz).1
  rw [triples,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    card_image_of_injective _ a.injective,card_image_of_injective _ b.injective]
  omega
lemma triples_move (a b : Perm V) : triples a b ⊆ (comm a b).support := by
  intro y hy
  rw [Perm.mem_support]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · rw [(isolated_cycle h).1]
      exact Perm.mem_support.mp (iso_conditions h).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [(isolated_cycle hx).2.1]
      intro he
      apply (iso_conditions hx).2.2.1
      rw [← he]
      exact Perm.apply_mem_support.mpr (iso_conditions hx).2.1
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [(isolated_cycle hx).2.2]
    exact (Perm.mem_support.mp (iso_conditions hx).2.1).symm
lemma triples_fixed (a b : Perm V) :
    Disjoint ((comm a b)^3).support (triples a b) := by
  refine disjoint_right.mpr fun y hy => Perm.notMem_support.mpr ?_
  rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle h
      rw [h₁,h₂,h₃]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle hx
      rw [h₂,h₃,h₁]
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle hx
    rw [h₃,h₁,h₂]
theorem cube_bound (a b : Perm V) :
    ((comm a b)^3).support.card + (hits a b.support).card + (hits b a.support).card +
      3*(iso a b).card ≤ 3*(a.support ∩ b.support).card := by
  have h := card_le_card (union_subset (Perm.support_pow_le (comm a b) 3) (triples_move a b))
  rw [card_union_of_disjoint (triples_fixed a b),triples_card] at h
  have hb := cover_bound a b
  dsimp only at hb
  omega
theorem single_cycle (a b : Perm V) (h : (a.support ∩ b.support).card = 1) :
    (comm a b).IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have hi : x ∈ a.support ∩ b.support := by rw [hx]; simp
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  have only (y : V) (hya : y ∈ a.support) (hyb : y ∈ b.support) : y = x :=
    mem_singleton.mp (hx ▸ (show y ∈ a.support ∩ b.support from mem_inter.mpr ⟨hya,hyb⟩))
  have hix : x ∈ iso a b := by
    refine mem_filter.mpr ⟨hi,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_support.mp ha (only _ (Perm.apply_mem_support.mpr ha) h')
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ a⁻¹.support := by rwa [Perm.support_inv]
        exact Perm.mem_support.mp h₀ (only _ (inv_mem ha) h')
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_support.mp hb (only _ h' (Perm.apply_mem_support.mpr hb))
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ b⁻¹.support := by rwa [Perm.support_inv]
        exact Perm.mem_support.mp h₀ (only _ h' (inv_mem hb))
  apply card_support_eq_three_iff.mp
  have ht := card_le_card (triples_move a b)
  rw [triples_card] at ht
  have hp := card_pos.mpr (show (iso a b).Nonempty from ⟨x,hix⟩)
  have hc := cover_bound a b
  dsimp only at hc
  omega
end Three
end
section
namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x y : V}
lemma flip_cube (hne : x ≠ y) (h : a x = y) (h' : a y = x) : a^3 ≠ 1 := by
  intro he
  have hh := congrArg (fun c : Perm V => c x) he
  change (a^3) x = x at hh
  rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,h,h',h] at hh
  exact hne hh.symm
lemma inv_image {p : Perm V} {u v : V} (hp : p u = v) : p⁻¹ v = u := by
  rw [← hp]
  exact p.symm_apply_apply u
lemma conj_image {p : Perm V} {u v : V} (hx : p u = x)
    (ha : a u = v) (hy : p v = y) : (p*a*p⁻¹) x = y := by
  change p (a (p⁻¹ x)) = y
  rw [inv_image hx,ha,hy]
lemma comm_image {p q r : V}
    (hb : b p = x) (ha : a q = p) (hb' : b q = r) (ha' : a r = y) :
    comm a b x = y := by
  change a (b (a⁻¹ (b⁻¹ x))) = y
  rw [inv_image hb,inv_image ha,hb',ha']
variable [DecidableEq V]
lemma four_le (u v s t : V) : ({u,v,s,t} : Finset V).card ≤ 4 := by
  have h₁ := card_insert_le u ({v,s,t} : Finset V)
  have h₂ := card_insert_le v ({s,t} : Finset V)
  have h₃ := card_insert_le s ({t} : Finset V)
  rw [card_singleton] at h₃
  omega
lemma pin_long {p u : V} (hap : a p = x) (hax : a x = y)
    (hau : a u = u) (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y)
    (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  refine ⟨{p,x,y,u},swap p u,four_le _ _ _ _,?_⟩
  intro h hh
  have hp : h p = u := (hh p (by simp)).trans (swap_apply_left _ _)
  have hu : h u = p := (hh u (by simp)).trans (swap_apply_right _ _)
  have hx : h x = x := (hh x (by simp)).trans (swap_apply_of_ne_of_ne hxp hxu)
  have hy : h y = y := (hh y (by simp)).trans (swap_apply_of_ne_of_ne hyp hyu)
  have hbu := conj_image hp hap hx
  have hbx := conj_image hx hax hy
  have hbp := conj_image hu hau hu
  exact flip_cube hxy (comm_image hbu hau hbu hax) (comm_image hbx hap hbp hap)
lemma pin_pairs {u v p q : V} (hau : a u = x) (hax : a x = u)
    (hay : a y = v) (hap : a p = p) (haq : a q = q)
    (hux : u ≠ x) (huy : u ≠ y) (huv : u ≠ v) (hxy : x ≠ y)
    (hxv : x ≠ v) (hyv : y ≠ v) (hpu : p ≠ u) (hpx : p ≠ x) (hpy : p ≠ y)
    (hqu : q ≠ u) (hqx : q ≠ x) (hqy : q ≠ y) (hqp : q ≠ p) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  let g : Perm V := swap q v * swap p u * swap u x * swap x y
  refine ⟨{u,x,p,q},g,four_le _ _ _ _,?_⟩
  intro h hh
  have hu : h u = x := by
    rw [hh u (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hux huy,swap_apply_left,
      swap_apply_of_ne_of_ne hpx.symm hux.symm,swap_apply_of_ne_of_ne hqx.symm hxv]
  have hx : h x = y := by
    rw [hh x (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne huy.symm hxy.symm,
      swap_apply_of_ne_of_ne hpy.symm huy.symm,swap_apply_of_ne_of_ne hqy.symm hyv]
  have hp : h p = u := by
    rw [hh p (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hpx hpy,swap_apply_of_ne_of_ne hpu hpx,
      swap_apply_left,swap_apply_of_ne_of_ne hqu.symm huv]
  have hq : h q = v := by
    rw [hh q (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hqx hqy,swap_apply_of_ne_of_ne hqu hqx,
      swap_apply_of_ne_of_ne hqp hqu,swap_apply_left]
  have hbu := conj_image hp hap hp
  have hbv := conj_image hq haq hq
  have hbx := conj_image hu hau hx
  have hby := conj_image hx hax hu
  exact flip_cube huv (comm_image hbu hax hbx hay) (comm_image hbv hay hby hax)
lemma outside_ne [Fintype V] {u x : V} (hu : u ∉ a.support)
    (hx : x ∈ a.support) : u ≠ x := by
  intro he
  exact hu (he.symm ▸ hx)
theorem pin_nontrivial [Fintype V] (a : Perm V) (hm : 4 < a.support.card)
    (hn : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ x ∈ A, h x = g x) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  have hc : 1 < (univ \ a.support).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hc
  have hp' := (mem_sdiff.mp hp).2
  have hq' := (mem_sdiff.mp hq).2
  have hap := Perm.notMem_support.mp hp'
  have haq := Perm.notMem_support.mp hq'
  by_cases hinv : ∀ z, a (a z) = z
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < a.support.card by omega)
    have hx := Perm.apply_mem_support.mpr hu
    have hex : 0 < (a.support \ {u,a u}).card := by
      rw [card_sdiff]
      have ht : (({u,a u} : Finset V) ∩ a.support).card ≤ ({u,a u} : Finset V).card :=
        card_le_card inter_subset_left
      have hz := card_insert_le u ({a u} : Finset V)
      rw [card_singleton] at hz
      omega
    obtain ⟨y,hy⟩ := card_pos.mp hex
    obtain ⟨hy',hd⟩ := mem_sdiff.mp hy
    have huy : u ≠ y := fun h => hd (by simp [h])
    have hxy : a u ≠ y := fun h => hd (by simp [h])
    have huv : u ≠ a y := by
      intro h
      exact hxy ((congrArg a h).trans (hinv y))
    exact pin_pairs (a:=a) (x:=a u) (v:=a y) rfl (hinv u) rfl hap haq
      (Perm.mem_support.mp hu).symm huy huv hxy
      (fun h => huy (a.injective h)) (Perm.mem_support.mp hy').symm
      (outside_ne hp' hu) (outside_ne hp' hx) (outside_ne hp' hy')
      (outside_ne hq' hu) (outside_ne hq' hx) (outside_ne hq' hy') hpq.symm
  · push Not at hinv
    obtain ⟨z,hz⟩ := hinv
    have hxz : a z ≠ z := fun e => hz (by rw [e,e])
    have hxy : a z ≠ a (a z) := fun e => hxz (a.injective e).symm
    have hx := Perm.mem_support.mpr hxy.symm
    exact pin_long (a:=a) (p:=z) (y:=a (a z)) rfl rfl hap hxz hz hxy (outside_ne hp' hx).symm
      (outside_ne hp' (Perm.apply_mem_support.mpr hx)).symm
end Three
end
section
namespace Three
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem mem_conj (a h : Perm V) (x : V) :
    x ∈ (h*a*h⁻¹).support ↔ h⁻¹ x ∈ a.support := by
  rw [Perm.mem_support,Perm.mem_support,Perm.mul_apply,Perm.mul_apply]
  have he : h (a (h⁻¹ x)) = x ↔ a (h⁻¹ x) = h⁻¹ x := by
    constructor
    · intro e
      exact h.injective (e.trans (h.apply_symm_apply x).symm)
    · intro e
      rw [e]
      exact h.apply_symm_apply x
  exact not_congr he
theorem hits_conj (a h : Perm V) :
    (hits (h*a*h⁻¹) a.support).card =
      (a.support.filter (fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)).card := by
  let U := a.support.filter (fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)
  have he : hits (h*a*h⁻¹) a.support = U.image h := by
    ext x
    obtain ⟨z,rfl⟩ := h.surjective x
    rw [h.injective.mem_finset_image]
    have hh : h⁻¹ (h z) = z := h.symm_apply_apply z
    unfold hits U
    rw [mem_filter,mem_filter,mem_conj,Perm.mul_apply,Perm.mul_apply,hh]
  rw [he,card_image_of_injective _ h.injective]
theorem iso_of (a h : Perm V) (x z : V)
    (hx : x ∈ a.support) (hz : z ∈ a.support) (he : h⁻¹ x = z)
    (h₁ : ∀ y ∈ near a x, h⁻¹ y ∉ a.support)
    (h₂ : ∀ y ∈ near a z, h y ∉ a.support) : x ∈ iso a (h*a*h⁻¹) := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hx,(mem_conj a h x).mpr (he.symm ▸ hz)⟩,
    disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro y hy hy'
    exact h₁ y hy ((mem_conj a h y).mp hy')
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · rw [Perm.mul_apply,Perm.mul_apply,he]
      exact h₂ (a z) (by simp [near])
    · obtain rfl := mem_singleton.mp hy'
      rw [mul_inv_rev,mul_inv_rev,inv_inv,Perm.mul_apply,Perm.mul_apply,he]
      exact h₂ (a⁻¹ z) (by simp [near])
theorem word_cost {S : Finset (Perm V)} {W R : ℕ} {a h : Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hh : h ∈ ball S R) :
    comm a (h*a*h⁻¹) ∈ ball S (12*(W+R)) ∧ (comm a (h*a*h⁻¹))^3 ∈ ball S (12*(W+R)) := by
  have hb := WordBall.mul_mem (WordBall.mul_mem hh ha) (WordBall.inv_mem hs hh)
  have hc : comm a (h*a*h⁻¹) ∈ ball S (4*(W+R)) := by
    have hw := WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem ha hb)
      (WordBall.inv_mem hs ha)) (WordBall.inv_mem hs hb)
    exact ball_mono (by omega : W+(R+W+R)+W+(R+W+R) ≤ 4*(W+R)) hw
  refine ⟨ball_mono (by omega : 4*(W+R) ≤ 12*(W+R)) hc,?_⟩
  rw [pow_succ,pow_two]
  exact ball_mono (by omega : 4*(W+R)+4*(W+R)+4*(W+R) ≤ 12*(W+R))
    (WordBall.mul_mem (WordBall.mul_mem hc hc) hc)
end Three
end
section
namespace Three
open Finset Equiv Law WordBall LowDegree
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def Good (p : Prob V) : Prop :=
  ∀ k ≤ 9, ∀ x y : Tuple V k, (99999/100000:ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
    p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001/100000:ℝ)
def turn (d : Bool) (h : Perm V) : Perm V := if d then h⁻¹ else h
def cell (d : Bool) (A : Finset V) (g : Perm V) :=
  univ.filter fun h : Perm V => ∀ x ∈ A, turn d h x = g x
@[simp] theorem mem_cell {d : Bool} {A : Finset V} {g h : Perm V} :
    h ∈ cell d A g ↔ ∀ x ∈ A, turn d h x = g x := by simp [cell]
def mass (p : Prob V) (U : Finset (Perm V)) := ∑ h ∈ U, p.w h
def prob (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :=
  ∑ h ∈ U, if Q h then p.w h else 0
variable {p : Prob V} {U : Finset (Perm V)} {Q : Perm V → Prop} {A : Finset V} {g : Perm V} {d : Bool}
theorem mass_nn (p : Prob V) (U : Finset (Perm V)) : 0 ≤ mass p U :=
  sum_nonneg fun h _ => p.nonneg h
theorem prob_nn (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) : 0 ≤ prob p U Q := by
  refine sum_nonneg fun h _ => ?_
  split
  · exact p.nonneg h
  · exact le_rfl
theorem prob_le (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :
    prob p U Q ≤ mass p U := by
  refine sum_le_sum fun h _ => ?_
  split
  · exact le_rfl
  · exact p.nonneg h
theorem prob_all (p : Prob V) (h : ∀ t ∈ U, Q t) : prob p U Q = mass p U := by
  exact sum_congr rfl fun t ht => by simp only [h t ht,↓reduceIte]
theorem cell_flip (A : Finset V) (g : Perm V) :
    cell false A g = cell true (A.image g) g⁻¹ := by
  ext h
  simp only [mem_cell,turn,Bool.false_eq_true,↓reduceIte,mem_image]
  constructor
  · rintro hh _ ⟨x,hx,rfl⟩
    have hg : g⁻¹ (g x) = x := g.symm_apply_apply x
    rw [hg,← hh x hx]
    exact h.symm_apply_apply x
  · intro hh x hx
    have he := hh (g x) ⟨x,hx,rfl⟩
    rw [show g⁻¹ (g x) = x from g.symm_apply_apply x] at he
    exact (congrArg h he).symm.trans (h.apply_symm_apply _)
theorem cell_bounds (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    (99999/100000:ℝ) ≤ mass p (cell d A g) * (Fintype.card V).descFactorial A.card ∧
    mass p (cell d A g) * (Fintype.card V).descFactorial A.card ≤ (100001/100000:ℝ) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let x : Tuple V A.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let y := onTuple A.card g x
  have eqn (h : Perm V) : (∀ t ∈ A, turn d h t = g t) ↔
      onTuple A.card (turn d h) x = y := by
    constructor
    · intro hh
      exact Function.Embedding.ext fun i => hh _ (e i).property
    · intro hh t ht
      obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
      have he : turn d h (e i).val = g (e i).val := congrArg (fun z : Tuple V A.card => z i) hh
      rwa [hi] at he
  rw [← label_card]
  unfold mass cell
  rw [sum_filter]
  cases d
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn false h t = g t then p.w h else 0) =
        p.imageMass x y := by
      unfold Prob.imageMass
      simp only [eqn]
      rfl
    rw [he]
    exact hp _ hk x y
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn true h t = g t then p.w h else 0) =
        p.imageMass y x := by
      refine sum_congr rfl fun h _ => ?_
      have ht : onTuple A.card h⁻¹ x = y ↔ onTuple A.card h y = x := by
        constructor
        · intro hy
          rw [← hy,← onTuple_mul,mul_inv_cancel,onTuple_one]
        · intro hy
          rw [← hy,← onTuple_mul,inv_mul_cancel,onTuple_one]
      simp only [eqn]
      simp only [turn,↓reduceIte,ht]
    rw [he]
    exact hp _ hk y x
end
end Three
end
section
namespace Three
open WordBall Finset Law Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def avg (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ) : ℝ :=
  ∑ h ∈ U, p.w h * (f h:ℝ)
theorem avg_card (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) :
    avg p U (fun h => (F h).card) = ∑ x ∈ M, prob p U (fun h => x ∈ F h) := by
  unfold avg prob
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  symm
  refine Eq.trans (b := ∑ x ∈ M, if x ∈ F h then p.w h else 0) ?_ ?_
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F h <;> simp [hx]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hf : M.filter (fun x => x ∈ F h) = F h := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub h hx))
  rw [hf,mul_comm]
theorem avg_low (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      r * mass p U ≤ prob p U (fun h => x ∈ F h)) :
    ((M.card:ℝ)-k)*r*mass p U ≤ avg p U (fun h => (F h).card) := by
  obtain ⟨E,hk,hE⟩ := hex
  have hcount : (M.card:ℝ)-k ≤ (M \ E).card := by
    apply sub_le_iff_le_add.mpr
    have he : (M ∩ E).card ≤ k := (card_le_card inter_subset_right).trans hk
    exact_mod_cast (show M.card ≤ (M \ E).card + k by
      have := card_sdiff_add_card_inter M E
      omega)
  rw [avg_card p U F univ (fun _ => subset_univ _)]
  calc
    _ ≤ ((M \ E).card:ℝ)*r*mass p U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hr) (mass_nn p U)
    _ = ∑ _x ∈ M \ E, r * mass p U := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ x ∈ M \ E, prob p U (fun h => x ∈ F h) :=
      sum_le_sum fun x hx => hE x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prob_nn _ _ _)
theorem avg_high (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      prob p U (fun h => x ∈ F h) ≤ r * mass p U) :
    avg p U (fun h => (F h).card) ≤ ((k:ℝ)+M.card*r)*mass p U := by
  obtain ⟨E,hk,hE⟩ := hex
  have hk' : ((M.filter fun x => x ∈ E).card:ℝ) ≤ k := by
    exact Nat.cast_le.mpr ((card_le_card (show M.filter (fun x => x ∈ E) ⊆ E from
      fun _ hx => (mem_filter.mp hx).2)).trans hk)
  rw [avg_card p U F M hsub]
  calc
    _ ≤ ∑ x ∈ M, ((if x ∈ E then mass p U else 0) + r * mass p U) := by
      refine sum_le_sum fun x hx => ?_
      split
      · exact (prob_le _ _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (mass_nn p U)))
      · rename_i he
        rw [zero_add]
        exact hE x hx he
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hk' (mass_nn p U)) le_rfl
theorem avg_witness (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ)
    (r : ℝ) (hu : 0 < mass p U) (ha : avg p U f ≤ r * mass p U) :
    ∃ h ∈ U, p.w h ≠ 0 ∧ (f h:ℝ) ≤ r := by
  have hw : ∃ h ∈ U, 0 < p.w h := by
    by_contra! h
    exact hu.not_ge (sum_nonpos h)
  obtain ⟨a,ha',hpos⟩ := hw
  by_contra! h
  apply ha.not_gt
  unfold avg mass
  rw [mul_comm,sum_mul]
  refine sum_lt_sum (fun b hb => ?_) ⟨a,ha',?_⟩
  · by_cases hz : p.w b = 0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (h b hb hz).le (p.nonneg b)
  · exact mul_lt_mul_of_pos_left (h a ha' hpos.ne') hpos
end
end Three
end
end BabaiDiameter
namespace BabaiDiameter
namespace Three
open WordBall LowDegree Law Finset Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
lemma card_bound (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu
lemma radius_bound (n N : ℕ) (hn : 100000000 ≤ n) (hN : N ≤ n^9) :
    2*(n*10)*(N*N + N*N) ≤ n^60 := by
  calc
    _ = 40*n*N*N := by ring
    _ ≤ n*n*n^9*n^9 := by
      have h : 40 ≤ n := by omega
      gcongr
    _ = n^20 := by ring
    _ ≤ n^60 := Nat.pow_le_pow_right (by omega) (by decide)
lemma error_bound (n K : ℕ) (hn : 100000000 ≤ n) (hK : K ≤ n^9) :
    ((1/2:ℝ)^(n*10)/2) * K ≤ 1/100000 := by
  have hnat : 100000*K ≤ 2^(n*10) := by
    calc
      _ ≤ n*n^9 := Nat.mul_le_mul (by omega) hK
      _ = n^10 := by ring
      _ ≤ (2^n)^10 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _
      _ = _ := (pow_mul 2 n 10).symm
  have hcast : 100000*(K:ℝ) ≤ 2^(n*10) := by exact_mod_cast hnat
  rw [one_div_pow]
  field_simp
  linarith only [hcast,Nat.cast_nonneg (α:=ℝ) K]
theorem mix_nine (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 100000000 ≤ Fintype.card V) :
    ∃ p : Prob V, p.Supported S ((Fintype.card V)^60) ∧
      ∀ k ≤ 9, ∀ x y : Tuple V k,
        (99999/100000:ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
        p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001/100000:ℝ) := by
  let n := Fintype.card V
  have h9n : 9 ≤ Fintype.card V := by omega
  let N := Fintype.card (Tuple V 9)
  let : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨q,hq,hq'⟩ := pair_law N (nine_reach hs h9n h9 le_rfl)
  obtain ⟨p,hp,hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hm (x y : Tuple V 9) : 1 / (2 * (N:ℝ)) ≤ p.imageMass x y := by
    refine le_of_eq_of_le ?_ (hp' x y)
    have hn' : 0 < (Fintype.card (Tuple V 9) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold N
    field_simp
  obtain ⟨u,hu,hsupp,_⟩ := Prob.amplify hs (two_steps p h9n hm)
    (by norm_num) (hp.thenP hp) (n*10) (by unfold n; omega)
  refine ⟨u,fun g hg => ball_mono (radius_bound n N hn (card_bound V 9)) (hsupp g hg),
    fun k hk x y => ?_⟩
  let K := Fintype.card (Tuple V k)
  have hk' : K ≤ n^9 :=
    (card_bound V k).trans (Nat.pow_le_pow_right (by omega) hk)
  have hkpos : 0 < (K:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have herr := (hu.mono hk h9n).event x {y}
  simp only [mem_singleton,card_singleton,Nat.cast_one] at herr
  change |u.imageMass x y - 1/(K:ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_right herr hkpos.le).trans (error_bound n K hn hk')
  have hab (r : ℝ) : |r| * (K:ℝ) = |r*K| := by rw [abs_mul,abs_of_pos hkpos]
  rw [hab,sub_mul] at hb
  have hK : (1/(K:ℝ))*K = 1 := by field_simp
  rw [hK] at hb
  have hh := abs_le.mp hb
  change (99999/100000:ℝ) ≤ u.imageMass x y * (K:ℝ) ∧
      u.imageMass x y * (K:ℝ) ≤ (100001/100000:ℝ)
  constructor <;> linarith only [hh.1,hh.2]
end Three
end BabaiDiameter
namespace BabaiDiameter
section
namespace Three
open Finset Equiv Law
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V} {g : Perm V} {x y : V} {d : Bool}
theorem cell_pos (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    0 < mass p (cell d A g) := by
  by_contra! h
  have hu := mul_nonpos_of_nonpos_of_nonneg h
    (Nat.cast_nonneg (α:=ℝ) ((Fintype.card V).descFactorial A.card))
  linarith only [hu,(cell_bounds hp hk d g).1]
theorem next_bounds (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g t : Perm V) :
    (999/1000:ℝ)/Fintype.card V * mass p (cell d A g) ≤ mass p (cell d (insert x A) t) ∧
    mass p (cell d (insert x A) t) ≤ (101/100:ℝ)/Fintype.card V * mass p (cell d A g) := by
  let n := Fintype.card V
  let B := mass p (cell d A g)
  let C := mass p (cell d (insert x A) t)
  let r : ℝ := n.descFactorial A.card
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by unfold n; omega))
  have hN : 100000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith only [hN]
  have hak : (A.card:ℝ) ≤ 9 := by exact_mod_cast hk.le
  have hle : A.card ≤ Fintype.card V := by omega
  obtain ⟨h₁,h₂⟩ := cell_bounds hp hk.le d g
  have h := cell_bounds hp (A:=insert x A) (by rw [card_insert_of_notMem hx]; omega) d t
  rw [card_insert_of_notMem hx,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hle] at h
  change (99999/100000:ℝ) ≤ B*r at h₁
  change B*r ≤ (100001/100000:ℝ) at h₂
  change (99999/100000:ℝ) ≤ C*((n-A.card)*r) ∧ C*((n-A.card)*r) ≤ (100001/100000:ℝ) at h
  have hp' : 0 ≤ C*r := mul_nonneg (mass_nn _ _) hr.le
  have hl := mul_nonneg hp' (Nat.cast_nonneg (α:=ℝ) A.card)
  have hu := mul_le_mul_of_nonneg_left (show (A.card:ℝ) ≤ (n:ℝ)/1000 by linarith only [hak,hN]) hp'
  change (999/1000:ℝ)/n * B ≤ C ∧ C ≤ (101/100:ℝ)/n * B
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hl,h.1,h₂]
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hu,h.2,h₁]
theorem subcell (hx : x ∉ A) (hy : y ∉ A.image g) (d : Bool) :
    ∃ t : Perm V, t x = y ∧ (∀ z ∈ A, t z = g z) ∧
      (cell d A g).filter (fun h => turn d h x = y) = cell d (insert x A) t := by
  let t := swap (g x) y * g
  have ht : t x = y := by simp [t]
  have he (z : V) (hz : z ∈ A) : t z = g z := by
    have hn : g z ≠ y := fun h => hy (mem_image.mpr ⟨z,hz,h⟩)
    exact swap_apply_of_ne_of_ne (g.injective.ne (by rintro rfl; contradiction)) hn
  refine ⟨t,ht,he,?_⟩
  ext h
  simp only [mem_filter,mem_cell,forall_mem_insert]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.trans ht.symm,fun z hz => (h₁ z hz).trans (he z hz).symm⟩,
    fun ⟨h₁,h₂⟩ => ⟨fun z hz => (h₂ z hz).trans (he z hz),h₁.trans ht⟩⟩
lemma partition (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop)
    (F : Finset V) (d : Bool) (x : V) :
    (∑ y ∈ F, prob p (U.filter (fun h => turn d h x = y)) Q) =
      prob p U (fun h => turn d h x ∈ F ∧ Q h) := by
  unfold prob
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases he : turn d h x ∈ F <;> simp [he]
theorem upper_event (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    (hq : ∀ h ∈ cell d A g, Q h → turn d h x ∈ F) :
    prob p (cell d A g) Q ≤
      ((F.card:ℝ)*((101/100:ℝ)/Fintype.card V))*mass p (cell d A g) := by
  have he : prob p (cell d A g) Q =
      prob p (cell d A g) (fun h => turn d h x ∈ F ∧ Q h) := by
    refine sum_congr rfl fun h hh => ?_
    by_cases hq' : Q h
    · simp [hq',hq h hh hq']
    · simp [hq']
  rw [he,← partition,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => (prob_le _ _ _).trans ?_
  by_cases hy : y ∈ A.image g
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hz' : (cell d A g).filter (fun h => turn d h x = g z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      obtain ⟨hm,he'⟩ := mem_filter.mp hh
      have hxz := (turn d h).injective (he'.trans ((mem_cell.mp hm) z hz).symm)
      exact hx (hxz.symm ▸ hz)
    rw [hz']
    simpa only [mass,sum_empty] using mul_nonneg
      (show (0:ℝ) ≤ (101/100:ℝ)/Fintype.card V by positivity) (mass_nn p (cell d A g))
  · obtain ⟨t,_,_,ht⟩ := subcell hx hy d
    rw [ht]
    exact (next_bounds hp hn hk hx d g t).2
theorem expose (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    {q r : ℝ} (hq : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r)
    (step : ∀ y ∈ F, y ∉ A.image g → ∀ t : Perm V, t x = y → (∀ z ∈ A, t z = g z) →
      r * mass p (cell d (insert x A) t) ≤ prob p (cell d (insert x A) t) Q) :
    q*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  let B := F \ A.image g
  let l := (999/1000:ℝ)/Fintype.card V
  have he : prob p (cell d A g) (fun h => turn d h x ∈ B ∧ Q h) ≤ prob p (cell d A g) Q := by
    refine sum_le_sum fun h _ => ?_
    by_cases hq' : Q h
    · by_cases ht : turn d h x ∈ B <;> simp [ht,hq',p.nonneg h]
    · simp [hq']
  refine le_trans ?_ he
  rw [← partition]
  let m := mass p (cell d A g)
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hr)
    (mass_nn p (cell d A g))
  refine hle.trans ?_
  rw [show B.card*l*r*m = B.card*(r*(l*m)) by ring,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  obtain ⟨t,ht,ht',he'⟩ := subcell hx hy₂ d
  rw [he']
  exact (mul_le_mul_of_nonneg_left (next_bounds hp hn hk hx d g t).1 hr).trans
    (step y hy₁ hy₂ t ht ht')
end
end Three
end
section
namespace Three
open Finset Equiv Law
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {q r : ℝ}
omit [Fintype V] in
lemma left_after (F A : Finset V) (g : Perm V) :
    F.card ≤ (F \ A.image g).card + A.card := by
  have h := card_sdiff_add_card_inter F (A.image g)
  have hu := card_le_card (show F ∩ A.image g ⊆ A.image g from inter_subset_right)
  rw [card_image_of_injective _ g.injective] at hu
  omega
theorem expose_many (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq : q ≤ ((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card+D.card ≤ 9) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q^D.card*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  induction D using Finset.induction_on generalizing A g with
  | empty =>
    simpa using step g (fun _ _ => rfl) (by simp)
  | @insert x D hx ih =>
    have hx' : x ∉ A := fun he => disjoint_left.mp hd (mem_insert_self _ _) he
    rw [card_insert_of_notMem hx] at hk ⊢
    rw [pow_succ',mul_assoc q]
    have hav := left_after F A g
    have hq' : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V) := by
      refine hq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hu : (F.card:ℝ) ≤ (F \ A.image g).card+9 := by
        exact_mod_cast (show F.card ≤ (F \ A.image g).card+9 by omega)
      linarith only [hu]
    apply expose hp hn (by omega) hx' d g F Q hq' (by positivity)
    intro y hy _ t ht he
    have hd' : Disjoint D (insert x A) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      rcases mem_insert.mp hz' with rfl | hh
      · contradiction
      · exact disjoint_left.mp hd (mem_insert_of_mem hz) hh
    apply ih (insert x A) t (by rw [card_insert_of_notMem hx']; omega) hd'
    intro u hu hv
    rw [show insert x A ∪ D = A ∪ insert x D by ext; simp]
    apply step u (fun z hz => (hu z (mem_insert_of_mem hz)).trans (he z hz))
    intro z hz
    rcases mem_insert.mp hz with rfl | hh
    · rwa [hu _ (mem_insert_self _ _),ht]
    · exact hv z hh
theorem expose_two (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : q ≤ ((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card ≤ 7) (hD : D.card ≤ 2) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q^2*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  refine le_trans ?_ (expose_many hp hn d Q F hq₀ hq hr A D g (by omega) hd step)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁ hD) hr) (mass_nn _ _)
end
end Three
end
section
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V} {q : ℝ}
omit [Fintype V] in
lemma pair_size (x y : V) : ({x,y} : Finset V).card ≤ 2 :=
  (card_insert_le x {y}).trans (by simp)
theorem avg_inter (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) :
    avg p (cell true A g) (fun h => (a.support ∩ (h*a*h⁻¹).support).card) ≤
      (4 + (a.support.card:ℝ)*((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V))) *
      mass p (cell true A g) := by
  have he := avg_high p (cell true A g) (fun h => a.support ∩ (h*a*h⁻¹).support)
    a.support (fun _ => inter_subset_left) 4
    ((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V)) (by positivity)
  push_cast at he
  apply he
  refine ⟨A,hk,?_⟩
  intro x _ hx
  exact upper_event hp hn (by omega) hx true g a.support _
    (fun h _ he' => (mem_conj a h x).mp (mem_inter.mp he').2)
theorem avg_pair (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (d : Bool) (g a : Perm V) (F : Perm V → Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
    (hF : ∀ h x, x ∈ a.support → turn d h x ∈ a.support →
      turn d h (a x) ∈ a.support → x ∈ F h) :
    ((a.support.card:ℝ)-8)*q^2*mass p (cell d A g) ≤
      avg p (cell d A g) (fun h => (F h).card) := by
  have he := avg_low p (cell d A g) F a.support 8 (q^2) (by positivity)
  push_cast at he
  apply he
  refine ⟨A ∪ A.image ⇑(a⁻¹),(card_union_le _ _).trans ?_,?_⟩
  · rw [card_image_of_injective _ (a⁻¹).injective]
    omega
  intro x hx he'
  have hd : Disjoint ({x,a x} : Finset V) A := by
    refine disjoint_left.mpr fun z hz hz' => he' ?_
    rcases mem_insert.mp hz with rfl | heq
    · exact mem_union_left _ hz'
    · rw [mem_singleton.mp heq] at hz'
      exact mem_union_right _ (mem_image.mpr ⟨_,hz',a.symm_apply_apply x⟩)
  have hq' : q ≤ ((a.support.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V) :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [← mul_one (q^2)]
  refine expose_two hp hn d _ _ hq₀ hq₁ hq' zero_le_one A _ g
    (by omega) (pair_size _ _) hd ?_
  intro t _ ht
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' (z : V) (hz : z ∈ ({x,a x} : Finset V)) : turn d h z ∈ a.support := by
    rw [mem_cell.mp hh z (mem_union_right _ hz)]
    exact ht z hz
  exact hF h x hx (hh' _ (by simp)) (hh' _ (by simp))
theorem avg_hits (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V)) :
    let U := cell false A g
    let B := ((a.support.card:ℝ)-8)*q^2*mass p U
    B ≤ avg p U (fun h => (hits a (h*a*h⁻¹).support).card) ∧
    B ≤ avg p U (fun h => (hits (h*a*h⁻¹) a.support).card) := by
  dsimp only
  constructor
  · rw [cell_flip]
    have hh : (A.image g).card ≤ 4 := card_image_le.trans hk
    exact avg_pair hp hn hh true g⁻¹ a (fun h => hits a (h*a*h⁻¹).support) hq₀ hq₁ hq
      (fun h x hx h₁ h₂ => mem_filter.mpr ⟨hx,(mem_conj a h x).mpr h₁,
        (mem_conj a h (a x)).mpr h₂⟩)
  · simp only [hits_conj]
    exact avg_pair hp hn hk false g a
      (fun h => a.support.filter fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)
      hq₀ hq₁ hq (fun _ _ hx h₁ h₂ => mem_filter.mpr ⟨hx,h₁,h₂⟩)
end
end Three
end
section
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A B : Finset V} {a t : Perm V} {x z : V} {q f : ℝ}
def fringe (a : Perm V) (A : Finset V) := A ∪ A.image a ∪ A.image ⇑(a⁻¹)
omit [Fintype V] in
theorem fringe_size (a : Perm V) (ha : A.card ≤ 4) : (fringe a A).card ≤ 12 := by
  unfold fringe
  refine (card_union_le _ _).trans ?_
  have hh := card_union_le A (A.image a)
  rw [card_image_of_injective _ a.injective] at hh
  rw [card_image_of_injective _ (a⁻¹).injective]
  omega
omit [Fintype V] in
theorem away (h : x ∉ fringe a A) : x ∉ A ∧ Disjoint (near a x) A := by
  refine ⟨fun hx => h (mem_union_left _ (mem_union_left _ hx)),?_⟩
  refine disjoint_left.mpr fun y hy hy' => h ?_
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_union_right _ (mem_image.mpr ⟨_,hy',a.symm_apply_apply x⟩)
  · rw [mem_singleton.mp hy] at hy'
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hy',a.apply_symm_apply x⟩))
lemma neighbours (hx : x ∈ a.support) :
    x ∉ near a x ∧ near a x ⊆ a.support := by
  have h := Perm.mem_support.mp hx
  constructor
  · intro hx'
    rcases mem_insert.mp hx' with he | he
    · exact h he.symm
    · exact h ((congrArg a (mem_singleton.mp he)).trans (a.apply_symm_apply _))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Perm.apply_mem_support.mpr hx
    · rw [mem_singleton.mp hz,← Perm.apply_mem_support (f:=a),
        show a (a⁻¹ x) = x from a.apply_symm_apply x]
      exact hx
lemma cell_back (B : Finset V) (t : Perm V) :
    cell true B t = cell false (B.image t) t⁻¹ := by
  rw [cell_flip,inv_inv]
  have hh : (B.image t).image ⇑(t⁻¹) = B := by
    rw [image_image]
    rw [show (⇑(t⁻¹) ∘ ⇑t) = id from funext t.symm_apply_apply,image_id]
  rw [hh]
lemma last_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.support) (hz : z ∈ a.support)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hk : B.card ≤ 7) (hxb : x ∈ B) (ht : t x = z)
    (hb : near a x ⊆ B) (hfix : ∀ y ∈ near a x, t y ∉ a.support)
    (hd : Disjoint (near a z) (B.image t)) :
    f^2*mass p (cell true B t) ≤
      prob p (cell true B t) (fun h => x ∈ iso a (h*a*h⁻¹)) := by
  rw [cell_back,← mul_one (f^2)]
  refine expose_two hp hn false _ _ hf₀ hf₁ hf zero_le_one _ (near a z) _
    (card_image_le.trans hk) (pair_size _ _) hd ?_
  intro u hu he
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' : h ∈ cell true B t := by
    rw [cell_back]
    refine mem_cell.mpr fun y hy => ?_
    exact (mem_cell.mp hh y (mem_union_left _ hy)).trans (hu y hy)
  refine iso_of a h x z hx hz ((mem_cell.mp hh' x hxb).trans ht) ?_ ?_
  · intro y hy
    change turn true h y ∉ a.support
    rw [mem_cell.mp hh' y (hb hy)]
    exact hfix y hy
  · intro y hy
    change turn false h y ∉ a.support
    rw [mem_cell.mp hh y (mem_union_right _ hy)]
    exact (mem_sdiff.mp (he y hy)).2
lemma middle_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.support) (hz : z ∈ a.support)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hk : A.card ≤ 4) (ht : t x = z)
    (hd : Disjoint (near a x) A) (hd' : Disjoint (near a z) (A.image t)) :
    f^2*f^2*mass p (cell true (insert x A) t) ≤
      prob p (cell true (insert x A) t) (fun h => x ∈ iso a (h*a*h⁻¹)) := by
  have ha : (insert x A).card ≤ 5 := (card_insert_le x A).trans (by omega)
  have he : Disjoint (near a x) (insert x A) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    rcases mem_insert.mp hy' with rfl | h
    · exact (neighbours hx).1 hy
    · exact disjoint_left.mp hd hy h
  refine expose_two hp hn true _ _ hf₀ hf₁ hf (sq_nonneg f) _ (near a x) _
    (by omega) (pair_size _ _) he ?_
  intro u hu hfix
  have hu' : u x = z := (hu x (mem_insert_self _ _)).trans ht
  have hcard : (insert x A ∪ near a x).card ≤ 7 :=
    (card_union_le _ _).trans (Nat.add_le_add ha (pair_size _ _))
  refine last_exposure hp hn hx hz hf₀ hf₁ hf hcard (mem_union_left _ (mem_insert_self _ _))
    hu' (fun _ hy => mem_union_right _ hy)
    (fun y hy => (mem_sdiff.mp (hfix y hy)).2) ?_
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy'
  rcases mem_union.mp hw with hw | hw
  · rcases mem_insert.mp hw with rfl | hw
    · exact (neighbours hz).1 (hu' ▸ hy)
    · exact disjoint_left.mp hd' hy (mem_image.mpr ⟨w,hw,(hu w (mem_insert_of_mem hw)).symm⟩)
  · exact (mem_sdiff.mp (hfix w hw)).2 ((neighbours hz).2 hy)
end
end Three
end
section
namespace Three
open Finset Equiv Law
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V} {q f : ℝ}
theorem avg_isolated (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ ((Fintype.card V:ℝ)-a.support.card-10)*((999/1000:ℝ)/Fintype.card V)) :
    ((a.support.card:ℝ)-12)*(q*(f^2*f^2))*mass p (cell true A g) ≤
      avg p (cell true A g) (fun h => (iso a (h*a*h⁻¹)).card) := by
  have hf' : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he := avg_low p (cell true A g) (fun h => iso a (h*a*h⁻¹))
    a.support 12 (q*(f^2*f^2)) (by positivity)
  push_cast at he
  apply he
  refine ⟨fringe a A,fringe_size a hk,?_⟩
  intro x hx hex
  obtain ⟨hxa,hd⟩ := away hex
  let E := fringe a (A.image g)
  let F := a.support \ E
  have hE : E.card ≤ 12 := fringe_size a (card_image_le.trans hk)
  have h1 : a.support.card ≤ F.card + E.card := by
    have h := card_sdiff_add_card_inter a.support E
    have hu := card_le_card (show a.support ∩ E ⊆ E from inter_subset_right)
    unfold F
    omega
  have h2 := left_after F A g
  have hav : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V) := by
    have hc : (a.support.card:ℝ) ≤ (F \ A.image g).card+20 := by
      exact_mod_cast (show a.support.card ≤ (F \ A.image g).card+20 by omega)
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
  refine expose hp hn (by omega) hxa true g F _ hav (by positivity) ?_
  intro z hz _ t ht he'
  obtain ⟨hz',hzE⟩ := mem_sdiff.mp hz
  refine middle_exposure hp hn hx hz' hf₀ hf₁ hf' hk ht hd ?_
  rw [show A.image t = A.image g from image_congr he']
  exact (away hzE).2
end Three
end
section
namespace Three
theorem rates (n m : ℕ) (hn : 10^16 ≤ n) (hm : 1000000 < m) (hc : 100*m ≤ 51*n) :
    let δ := (m:ℝ)/n
    let q := (99/100:ℝ)*δ
    let f : ℝ := 48/100
    (0 ≤ q ∧ q ≤ 1) ∧
    q ≤ ((m:ℝ)-20)*((999/1000:ℝ)/n) ∧
    f ≤ ((n:ℝ)-m-10)*((999/1000:ℝ)/n) ∧
    3*(4+(m:ℝ)*((m:ℝ)*((101/100:ℝ)/n))) - 2*((m:ℝ)-8)*q^2 -
      3*((m:ℝ)-12)*(q*(f^2*f^2)) ≤ (98/100:ℝ)*m := by
  intro δ q f
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  have hm' : (1000000:ℝ) < m := by exact_mod_cast hm
  have hc' : 100*(m:ℝ) ≤ 51*n := by exact_mod_cast hc
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  have hd : δ ≤ 51/100 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hc']
  have hq : 0 ≤ q := by unfold q δ; positivity
  have hq' : q ≤ 1 := by unfold q; linarith only [hd]
  refine ⟨⟨hq,hq'⟩,?_,?_,?_⟩
  · unfold q δ
    rw [← mul_div_assoc,← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hp).mpr (by linarith only [hm'])
  · unfold f
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [hn',hc']
  · have gain : 3*(101/100)*δ - 2*q^2 - 3*q*(f^2*f^2) ≤ 97/100 := by
      have ht := sq_nonneg (q-1/2)
      unfold q at ht ⊢
      unfold f
      linarith only [hd,ht]
    have loss : 12 + 16*q^2 + 36*q*(f^2*f^2) ≤ 64 := by
      have hq2 := mul_le_mul_of_nonneg_left hq' hq
      unfold f
      linarith only [hq',hq2]
    have he : (m:ℝ)*((101/100:ℝ)/n) = (101/100)*δ := by unfold δ; ring
    rw [he]
    calc
      _ = (m:ℝ)*(3*(101/100)*δ - 2*q^2 - 3*q*(f^2*f^2)) +
          (12 + 16*q^2 + 36*q*(f^2*f^2)) := by ring
      _ ≤ (m:ℝ)*(97/100) + 64 := add_le_add
        (mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)) loss
      _ ≤ _ := by linarith only [hm']
theorem tiny (n m : ℕ) (hn : 10^16 ≤ n) (hm : m ≤ 1000000) :
    (m:ℝ)*((m:ℝ)*((101/100:ℝ)/n)) < 1 := by
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ 1000000 := by exact_mod_cast hm
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  linarith only [hn',pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 2]
end Three
end
section
namespace Three
open Finset Equiv Law
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V}
theorem avg_cube_bound (p : Prob V) (U : Finset (Perm V)) (a : Perm V) :
    avg p U (fun h => ((comm a (h*a*h⁻¹))^3).support.card) +
      avg p U (fun h => (hits a (h*a*h⁻¹).support).card) +
      avg p U (fun h => (hits (h*a*h⁻¹) a.support).card) +
      3 * avg p U (fun h => (iso a (h*a*h⁻¹)).card) ≤
      3 * avg p U (fun h => (a.support ∩ (h*a*h⁻¹).support).card) := by
  unfold avg
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have he := Nat.cast_le (α:=ℝ) |>.mpr (cube_bound a (h*a*h⁻¹))
  push_cast at he
  linarith only [mul_le_mul_of_nonneg_left he (p.nonneg h)]
theorem mean_cube (hp : Good p) (hn : 10^16 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    avg p (cell false A g) (fun h => ((comm a (h*a*h⁻¹))^3).support.card) ≤
      (98/100:ℝ)*a.support.card * mass p (cell false A g) := by
  have hn' : 100000000 ≤ Fintype.card V := by omega
  obtain ⟨⟨hq₀,hq₁⟩,hq,hf,hnum⟩ := rates _ _ hn hm hc
  have hk' : (A.image g).card ≤ 4 := card_image_le.trans hk
  have hI := avg_inter hp hn' hk' g⁻¹ a
  obtain ⟨h₁,h₂⟩ := avg_hits hp hn' hk g a hq₀ hq₁ hq
  have h₃ := avg_isolated hp hn' hk' g⁻¹ a hq₀ hq
    (by norm_num : (0:ℝ) ≤ 48/100) (by norm_num) hf
  rw [← cell_flip] at hI h₃
  have hnum' := mul_le_mul_of_nonneg_right hnum (mass_nn p (cell false A g))
  linarith only [avg_cube_bound p (cell false A g) a,hI,h₁,h₂,h₃,hnum']
end Three
end
section
namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
lemma avoid_rest (p : Prob V) (hp : Good p) (hn : 10^16 ≤ Fintype.card V)
    (M : Finset V) (hm : M.card ≤ 1000000) (x : V) :
    ∃ h : Perm V, p.w h ≠ 0 ∧ h x = x ∧ ∀ y ∈ M, h y ∈ M → y = x := by
  let U := cell false {x} (1 : Perm V)
  let F (h : Perm V) := M.filter fun y => y ≠ x ∧ h y ∈ M
  let r := (M.card:ℝ)*((101/100:ℝ)/Fintype.card V)
  have hu : 0 < mass p U := cell_pos hp (by simp : ({x} : Finset V).card ≤ 9) false 1
  have hb : avg p U (fun h => (F h).card) ≤ ((M.card:ℝ)*r)*mass p U := by
    have he (y : V) (_ : y ∈ M) (_ : y ∉ (∅ : Finset V)) :
        prob p U (fun h => y ∈ F h) ≤ r * mass p U := by
      by_cases hy : y = x
      · have hz : prob p U (fun h => y ∈ F h) = 0 := by simp [prob,F,hy]
        rw [hz]
        exact mul_nonneg (by unfold r; positivity) hu.le
      apply upper_event hp (by omega) (by simp : ({x} : Finset V).card < 9)
        (by simpa using hy : y ∉ ({x} : Finset V)) false 1 M
      exact fun _ _ hh => (mem_filter.mp hh).2.2
    simpa only [Nat.cast_zero,zero_add] using avg_high p U F M
      (fun h => filter_subset _ M) 0 r (by unfold r; positivity) ⟨∅,le_rfl,he⟩
  obtain ⟨h,hh,hp',hc⟩ := avg_witness p U _ _ hu hb
  have hz : (F h).card = 0 := by
    have ht : (F h).card < 1 := by exact_mod_cast hc.trans_lt (tiny _ _ hn hm)
    omega
  refine ⟨h,hp',mem_cell.mp hh x (mem_singleton_self _),?_⟩
  intro y hy hy'
  by_contra hne
  exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hne,hy'⟩⟩ : 0 < (F h).card).ne' hz
theorem last_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 10^16 ≤ Fintype.card V)
    (W : ℕ) (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1) (hm : a.support.card ≤ 1000000) :
    ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b.IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one hne))
  obtain ⟨p,hsupp,hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨h,hw,hx',havoid⟩ := avoid_rest p hp hn a.support hm x
  refine ⟨_,(word_cost hs ha (hsupp h hw)).1,single_cycle _ _ (card_eq_one.mpr ⟨x,?_⟩)⟩
  ext z
  rw [mem_singleton,mem_inter,mem_conj]
  constructor
  · intro hz
    have he := havoid (h⁻¹ z) hz.2 (by simpa using hz.1)
    calc
      z = h (h⁻¹ z) := (h.apply_symm_apply z).symm
      _ = x := by rw [he,hx']
  · intro hz
    subst z
    have he : h⁻¹ x = x := by simpa only [hx'] using (show h⁻¹ (h x) = x from h.symm_apply_apply x)
    exact ⟨hx,by rwa [he]⟩
end Three
end
section
namespace Three
open WordBall Sixteen Finset Equiv Equiv.Perm LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}
lemma transfer_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle)
    (g : Perm V) (hg : g.IsThreeCycle) :
    g ∈ ball S (W + 2*(Fintype.card V)^3) := by
  have hc : IsConj a g := isConj_iff_cycleType_eq.mpr (h3.cycleType.trans hg.cycleType.symm)
  obtain ⟨π,rfl⟩ := isConj_iff.mp hc
  let e := (Fintype.equivFinOfCardEq (α:= ↥a.support)
    (by rw [Fintype.card_coe,h3.card_support] : Fintype.card ↥a.support = 3)).symm
  let x : Tuple V 3 := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b,hb,hbx⟩ := nine_reach hs hn h9 (by decide : 3 ≤ 9) x (onTuple 3 π x)
  have hdis : a.Disjoint (π⁻¹*b) := by
    apply disjoint_iff_disjoint_support.mpr
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    have he : b (x i) = π (x i) := DFunLike.congr_fun hbx i
    have hx : x i = y := congrArg Subtype.val hi
    rw [hx] at he
    exact (mem_support.mp h) (by simp [he])
  have ht : b*a*b⁻¹ = π*a*π⁻¹ := by
    have he := congrArg (fun f : Perm V => π*f*b⁻¹) hdis.commute.eq
    simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      using he.symm
  have hcard : Fintype.card (Tuple V 3) ≤ Fintype.card V ^ 3 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 3 => (x : Fin 3 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun,Fintype.card_fin] at hu
  rw [← ht]
  exact ball_mono (by omega) (WordBall.mul_mem (WordBall.mul_mem hb ha) (WordBall.inv_mem hs hb))
lemma pair_swaps (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ ball S (W+W) := by
  have hsame {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) :
      swap x y * swap x z ∈ ball S W := by
    by_cases hyz : y = z
    · subst z
      simpa using WordBall.one_mem S W
    exact hc _ (isThreeCycle_swap_mul_swap_same hxy hxz hyz)
  by_cases hac : a = c
  · subst c
    exact ball_mono (by omega) (hsame hab hcd)
  have heq : swap a b * swap c d = swap a b * swap a c * (swap c a * swap c d) := by
    simp [swap_comm c a, mul_assoc]
  rw [heq]
  exact WordBall.mul_mem (hsame hab hac) (hsame (Ne.symm hac) hcd)
lemma even_ball (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    (g : Perm V) (he : g ∈ alternatingGroup V) : g ∈ ball S (g.support.card * W) := by
  by_cases ho : g = 1
  · subst g
    exact WordBall.one_mem _ _
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_support_of_ne_one ho))
  have hnx : x ≠ g x := (mem_support.mp hx).symm
  let b := swap x (g x) * g
  have hb : b.support.card < g.support.card := card_support_swap_mul hnx.symm
  have hob : b ≠ 1 := by
    intro h
    have hs := congrArg sign h
    rw [show b = swap x (g x) * g from rfl, map_mul, sign_swap hnx,
      mem_alternatingGroup.mp he, map_one, mul_one] at hs
    exact (by decide : (-1 : ℤˣ) ≠ 1) hs
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_support_of_ne_one hob))
  have hny : y ≠ b y := (mem_support.mp hy).symm
  let c := swap y (b y) * b
  have hcs : c.support.card < b.support.card := card_support_swap_mul hny.symm
  have hce : c ∈ alternatingGroup V := by
    change swap y (b y) * (swap x (g x) * g) ∈ alternatingGroup V
    rw [← mul_assoc]
    exact (alternatingGroup V).mul_mem (mul_mem_alternatingGroup_of_isSwap
      ⟨_,_,hny,rfl⟩ ⟨_,_,hnx,rfl⟩) he
  have hrec := even_ball hc c hce
  have hp := WordBall.mul_mem (pair_swaps hc hnx hny) hrec
  rw [show swap x (g x) * swap y (b y) * c = g by
    dsimp only [c,b]; simp [mul_assoc]] at hp
  apply ball_mono _ hp
  have hl : 2+c.support.card ≤ g.support.card := by omega
  simpa only [Nat.add_mul,two_mul] using Nat.mul_le_mul_right W hl
termination_by g.support.card
decreasing_by exact hcs.trans hb
theorem cover_from_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S ((Fintype.card V)^2 * (W + 2*(Fintype.card V)^3)) := by
  intro g hg
  have hgc := even_ball (transfer_cycle hs h9 hn a ha h3) g hg
  refine ball_mono (Nat.mul_le_mul_right _ ((card_le_univ g.support).trans ?_)) hgc
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (by omega)
end Three
end
section
namespace Three
open WordBall Sixteen Equiv Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
lemma shrink_cost (W A m k : ℕ) (hk : 100*k ≤ 98*m) :
    12*(12*(W+A)+A)*k^256 ≤ 12*(W+A)*m^256 := by
  have hu : 13*k^256 ≤ m^256 := by
    have h := Nat.pow_le_pow_left hk 256
    rw [mul_pow,mul_pow] at h
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (100:ℕ)^256)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left 13 h).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 13*98^256 ≤ 100^256)
  calc
    _ ≤ 12*(13*(W+A))*k^256 := Nat.mul_le_mul_right _ (by omega)
    _ = 12*(W+A)*(13*k^256) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu
lemma final_cost (n W m : ℕ) (hn : 10^16 ≤ n) (hw : 1 ≤ W) (hm : m ≤ n) :
    n^2 * (12*(W+n^60)*m^256 + 2*n^3) ≤ W*n^400 := by
  have hn1 : 1 ≤ n := by omega
  have h0 : W+n^60 ≤ 2*(W*n^60) := by
    have h1 := Nat.le_mul_of_pos_right W (one_le_pow₀ hn1 : 1 ≤ n^60)
    have h2 := Nat.le_mul_of_pos_left (n^60) hw
    omega
  have h1 : n^3 ≤ W*n^60*n^256 := by
    have he := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 3 ≤ 60)
    exact he.trans ((Nat.le_mul_of_pos_left _ hw).trans
      (Nat.le_mul_of_pos_right _ (one_le_pow₀ hn1)))
  have h2 : 26 ≤ n^82 := by
    exact (show 26 ≤ n by omega).trans (by
      simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 1 ≤ 82))
  calc
    _ ≤ n^2 * (12*(2*(W*n^60))*n^256 + 2*(W*n^60*n^256)) := by gcongr
    _ = (W*n^318)*26 := by ring
    _ ≤ (W*n^318)*n^82 := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [mul_assoc,← pow_add]
theorem iterate_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V)
    (step : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W →
      1000000 < a.support.card → 100*a.support.card ≤ 51*Fintype.card V →
      ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b ≠ 1 ∧
        100*b.support.card ≤ 98*a.support.card)
    (last : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W → a ≠ 1 → a.support.card ≤ 1000000 →
      ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b.IsThreeCycle)
    (W : ℕ) (hw : 1 ≤ W) (a : Perm V) (ha : a ∈ ball S W)
    (hne : a ≠ 1) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^400) := by
  let n := Fintype.card V
  have reduce (m : ℕ) (R : ℕ) (b : Perm V) (hb : b ∈ ball S R)
      (he : b ≠ 1) (hl : b.support.card = m) (hu : 100*m ≤ 51*n) :
      ∃ t ∈ ball S (12*(R+n^60)*m^256), t.IsThreeCycle := by
    induction m using Nat.strong_induction_on generalizing R b
    rename_i m ih
    by_cases hsmall : m ≤ 1000000
    · obtain ⟨t,ht,ht3⟩ := last R b hb he (hl.le.trans hsmall)
      have hm : 1 ≤ m := by
        have h := Perm.one_lt_card_support_of_ne_one he
        omega
      exact ⟨t,ball_mono (Nat.le_mul_of_pos_right _ (one_le_pow₀ hm)) ht,ht3⟩
    · obtain ⟨u,hU,hu',hsu⟩ := step R b hb (by omega) (by rw [hl]; exact hu)
      rw [hl] at hsu
      obtain ⟨t,ht,ht3⟩ := ih u.support.card (by omega) _ u hU hu' rfl (by omega)
      exact ⟨t,ball_mono (shrink_cost R (n^60) m _ hsu) ht,ht3⟩
  obtain ⟨t,ht,ht3⟩ := reduce _ W a ha hne rfl hc
  intro g hg
  have hcov := cover_from_cycle hs h9 (by omega) t ht ht3 g hg
  exact ball_mono (final_cost (Fintype.card V) W _ hn hw (card_le_univ a.support)) hcov
end Three
end
section
namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
theorem shrinking_conjugator (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 10^16 ≤ Fintype.card V) (a : Perm V)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ h ∈ ball S ((Fintype.card V)^60),
      (comm a (h*a*h⁻¹))^3 ≠ 1 ∧
      100*((comm a (h*a*h⁻¹))^3).support.card ≤ 98*a.support.card := by
  obtain ⟨p,hpS,hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨A,g,hA,hkeep⟩ := pin_nontrivial a (by omega) hc
  have hu := cell_pos (p:=p) hp (A:=A) (by omega) false g
  obtain ⟨h,hh,hp',hsize⟩ := avg_witness p _ _ _ hu (mean_cube hp hn hA g a hm hc)
  refine ⟨h,hpS h hp',hkeep h (mem_cell.mp hh),?_⟩
  exact_mod_cast (show 100*(((comm a (h*a*h⁻¹))^3).support.card:ℝ) ≤
    98*(a.support.card:ℝ) by linarith only [hsize])
theorem reduce_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V) (W : ℕ) (a : Perm V) (ha : a ∈ ball S W)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b ≠ 1 ∧
      100*b.support.card ≤ 98*a.support.card := by
  obtain ⟨h,hh,hne,hsize⟩ := shrinking_conjugator hs h9 hn a hm hc
  exact ⟨_,(word_cost hs ha hh).2,hne,hsize⟩
end Three
namespace WordBall
open Sixteen Three Finset Equiv
universe u
theorem proposition_three {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V) (W : ℕ) (hw : 1 ≤ W)
    (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1)
    (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^400) :=
  iterate_support hs h9 hn (reduce_support hs h9 hn) (last_cycle hs h9 hn)
    W hw a ha hne hc
end WordBall
end
section
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}
def bit {X : Type*} [DecidableEq X] (E : Finset X) (x : X) : ℝ :=
  if x ∈ E then 1 else 0
def changeSum (E : Finset (Tuple V k)) (g : Equiv.Perm V) : ℝ :=
  ∑ x, |bit E x - bit E (onTuple k g x)|
def boundary (p : Prob V) (E : Finset (Tuple V k)) : ℝ := p.E (changeSum E)
def Close (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ ε
def Strong (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Close p j ((Fintype.card V:ℝ)^(-100:ℝ))
def Separated (p : Prob V) : Prop :=
  ∀ a b : Equiv.Perm V, p.w a ≠ 0 → p.w b ≠ 0 → a ≠ b →
    5 * (univ.filter (fun x => a x = b x)).card < 3 * Fintype.card V
def ballLaw (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card:ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    have he : ((ball S W).card:ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩)).ne'
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ he]
end
end Five
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Five
open WordBall Law LowDegree Sixteen Finset
lemma tuple_bound (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W k : ℕ}
end Five
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Gap
open Finset Module
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : OrthonormalBasis J ℝ E) (S : Finset J) (V : E ≃ₗᵢ[ℝ] E) {θ : J → ℝ} {a h : ℝ}
def defect (U : Submodule ℝ E) (V : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection
end
end Gap
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace RotationWord
noncomputable section
abbrev Rot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃ₗᵢ[ℝ] E
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def op (X : Rot E) : E →L[ℝ] E := X.toLinearIsometry.toContinuousLinearMap
def gap (X Y : Rot E) : ℝ := ‖op X - op Y‖
@[simp] lemma gap_self (X : Rot E) : gap X X = 0 := by simp [gap]
end
end RotationWord
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace RotationWord
noncomputable section
variable {n D : ℕ}
def error (D : ℕ) : ℝ := 1/(D:ℝ)^200
end
end RotationWord
end
section
namespace RotationWord
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure Action (J E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  letter : J → Rot E
  step : J → E
  rev : J → J
  undo : ∀ a, letter (rev a) = (letter a)⁻¹
def repeatWord (w : List J) : ℕ → List J
  | 0 => []
  | m+1 => repeatWord w m ++ w
def cutoff (n : ℕ) : ℝ := 1/(n:ℝ)^2
namespace Action
variable (A : Action J E) {u v w : List J} {m H n : ℕ} {δ : ℝ}
def rot (w : List J) : Rot E := (w.map A.letter).prod
def shift : List J → E
  | [] => 0
  | a :: w => A.step a + A.letter a (shift w)
def PowerBound (H n : ℕ) (δ : ℝ) : Prop :=
  ∀ w : List J, w.length ≤ H → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
    gap (A.rot w ^ m) 1 ≤ δ ∧ ‖A.shift (repeatWord w m)‖ ≤ δ
end Action
end
end RotationWord
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Seventeen
open Finset Equiv WordBall LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X] {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ}
def Routes (A : Finset (Perm X)) (k W : ℕ) : Prop :=
  ∀ x y : Tuple X k, ∃ g ∈ ball A W, onTuple k g x = y
end Seventeen
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Diameter
open Real WordBall Equiv Seventeen
variable {n M R W : ℕ} {A B : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
def Covers (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ alternatingGroup V, g ∈ ball S W
lemma Covers.mono (h : Covers S W) (hR : W ≤ R) : Covers S R :=
  fun g hg => ball_mono hR (h g hg)
end Diameter
end
section
namespace Seventeen
open Real WordBall Sixteen LowDegree Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {k W : ℕ}
theorem Routes.card_lower (h : Routes S k W) (hk : k ≤ Fintype.card V) :
    (Fintype.card V-k)^k ≤ (ball S W).card := by
  have hp : 0 < Fintype.card (Tuple V k) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hk
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  have hf : Function.Surjective (fun g : ↥(ball S W) => onTuple k g.val x) := by
    intro y
    obtain ⟨g,hg,he⟩ := h x y
    exact ⟨⟨g,hg⟩,he⟩
  have hcard := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_coe,label_card] at hcard
  exact (Nat.pow_le_pow_left (by omega : Fintype.card V-k ≤ Fintype.card V+1-k) k).trans
    ((Nat.pow_sub_le_descFactorial _ _).trans hcard)
end Seventeen
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon
open Real Diameter WordBall Equiv Sixteen Seventeen
variable {V : Type} [Fintype V] [DecidableEq V]
def Small (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ g ∈ ball S W, g ≠ 1 ∧ 100*g.support.card ≤ 51*Fintype.card V
end Hexagon
end
section
namespace Hexagon.Last
open Equiv WordBall LowDegree RestrictedQuotient Finset Real
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R : ℕ}
theorem cap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 2 ≤ Fintype.card V)
    (h : ¬ Small S (12*R)) :
    exponent S R ≤ (((49*Fintype.card V+99)/100:ℕ):ℝ) := by
  let m := (49*Fintype.card V+99)/100
  have hm : m ≤ Fintype.card V := by unfold m; omega
  have hns : NoSmall S R := by
    intro g hg hne
    by_contra! he
    apply h
    refine ⟨g,ball_mono (by omega : 2*R ≤ 12*R) hg,hne,?_⟩
    rwa [show g.support = univ.filter (fun x => g x ≠ x) by ext; simp]
  obtain ⟨P⟩ : Nonempty (Tuple V m) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hm)
  have hi : Function.Injective (fun a : ↥(ball S R) => onTuple m a.val P) := by
    intro a b hab
    by_contra hne
    have hb := agreements_lt hs hns a b hne
    have hr : univ.image P ⊆ agreements a.val b.val := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_agreements.mpr (congrArg (fun t : Tuple V m => t i) hab)
    have hu := card_le_card hr
    rw [card_image_of_injective _ P.injective,card_univ,Fintype.card_fin] at hu
    unfold m at hu
    omega
  have hu := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,label_card] at hu
  have hb : ((ball S R).card:ℝ) ≤ (Fintype.card V:ℝ)^m := by
    exact_mod_cast hu.trans (Nat.descFactorial_le_pow _ _)
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S R⟩)
  have hn' : (1:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  apply (div_le_iff₀ (log_pos hn')).mpr
  simpa only [log_pow] using log_le_log hp hb
end Hexagon.Last
end
section
namespace Hexagon.Last
open Real
variable {c L δ T U : ℝ}
theorem loglog_gain (hc : 0 < c) (hL : 1 ≤ L) (ht : 0 < log T)
    (hp : 0 < T) (hu : log T ≤ L) (hg : T * (1 + c * (log T / L)) ≤ U) :
    log (log T) + c / (2+c) / L ≤ log (log U) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  let r := c / (2+c)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity : 0 < 2+c)).mpr (by linarith)
  let z := c * (log T / L)
  have hz : 0 < z := by unfold z; positivity
  have hzc : z ≤ c := mul_le_of_le_one_right hc.le ((div_le_one hl).mpr hu)
  have hx : 2*r*(log T/L) ≤ log (1+z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz.le)
    calc
      _ = 2*z/(c+2) := by unfold z r; rw [add_comm c]; ring
      _ ≤ 2*z/(z+2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_left hzc _)
  have h₁ : log T * (1 + 2*r/L) ≤ log U := by
    have h := log_le_log (show 0 < T * (1+z) by positivity) hg
    rw [log_mul hp.ne' (by positivity)] at h
    calc
      _ = log T + 2*r*(log T/L) := by ring
      _ ≤ _ := (add_le_add_right hx _).trans h
  have h₂ : r/L ≤ log (1 + 2*r/L) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity : 0 ≤ 2*r/L))
    have hm : 2*r/L ≤ 2 := (div_le_iff₀ hl).mpr (by linarith only [hr',hL])
    calc
      _ = 2*(2*r/L)/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hm])
  have h := log_le_log (by positivity) h₁
  rw [log_mul ht.ne' (by positivity)] at h
  exact (add_le_add_right h₂ _).trans h
theorem stop (hc : 0 < c) (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : ℕ → ℝ) (Done : ℕ → Prop)
    (h₀ : exp (δ*L) ≤ T 0) (hu : ∀ j, T j ≤ exp L)
    (step : ∀ j, exp (δ*L) ≤ T j → ¬ Done j →
      T j * (1 + c * (log (T j) / L)) ≤ T (j+1)) :
    ∃ j : ℕ, (j:ℝ) ≤ ((2+c)/c)*L*log (1/δ) ∧ Done j := by
  let B := ((2+c)/c)*L*log (1/δ)
  let r := c/(2+c)/L
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 ≤ B := by
    have h := log_nonneg ((one_le_div hd).mpr hd')
    unfold B
    positivity
  have hid : log (δ*L) + B*r = log L := by
    unfold B r
    rw [log_mul hd.ne' hl.ne',one_div,log_inv]
    field_simp
    ring
  by_contra! h
  have bound (j : ℕ) (hj : j ≤ ⌊B⌋₊+1) :
      exp (δ*L) ≤ T j ∧ log (δ*L) + (j:ℝ)*r ≤ log (log (T j)) := by
    induction j with
    | zero =>
      refine ⟨h₀,?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact log_le_log (by positivity) ((le_log_iff_exp_le ((exp_pos _).trans_le h₀)).mpr h₀)
    | succ j ih =>
      obtain ⟨ht,hx⟩ := ih (by omega)
      have hp := (exp_pos _).trans_le ht
      have ht' : 0 < log (T j) :=
        (show 0 < δ*L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
      have hj' : (j:ℝ) ≤ B :=
        (Nat.cast_le.mpr (by omega : j ≤ ⌊B⌋₊)).trans (Nat.floor_le hb)
      have hg := step j ht (h j hj')
      refine ⟨ht.trans ((le_mul_of_one_le_right hp.le (by
        exact le_add_of_nonneg_right (by positivity))).trans hg),?_⟩
      have hu' := (log_le_iff_le_exp hp).mpr (hu j)
      have hgain : log (log (T j)) + r ≤ log (log (T (j+1))) :=
        loglog_gain hc hL ht' hp hu' hg
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add_left hx _).trans hgain
  obtain ⟨ht,hx⟩ := bound (⌊B⌋₊+1) le_rfl
  have hp := (exp_pos _).trans_le ht
  have ht' := (show 0 < δ*L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
  have hupper := hx.trans (log_le_log ht' ((log_le_iff_le_exp hp).mpr (hu _)))
  have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one B) hr
  rw [Nat.cast_add,Nat.cast_one] at hupper
  exact (add_lt_add_right hlt (log (δ*L))).not_ge (hupper.trans_eq hid.symm)
end Hexagon.Last
end
section
namespace Hexagon.Last
open Equiv Finset LowDegree WordBall Eleven
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {k R : ℕ}
def stab (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :=
  (ball S (16*R)).filter (fun g => onTuple k g P = P)
theorem product_bound (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :
    (imagesOf S (3*R) P).card * (stab S R P).card ≤ (ball S (19*R)).card := by
  let Y := imagesOf S (3*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3*R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S R P) → ↥(ball S (19*R)) :=
    fun p => ⟨g p.1 * p.2.val,ball_mono (by omega : 3*R+16*R ≤ 19*R)
      (WordBall.mul_mem (hg p.1) (mem_filter.mp p.2.property).1)⟩
  have hf (p : ↥Y × ↥(stab S R P)) : onTuple k (f p).val P = p.1.val := by
    change onTuple k (g p.1 * p.2.val) P = _
    rw [onTuple_mul,(mem_filter.mp p.2.property).2,he]
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hxy : x = y := Subtype.ext ((hf (x,a)).symm.trans
      ((congrArg (fun t => onTuple k t.val P) h).trans (hf (y,b))))
    subst y
    have hh : g x * a.val = g x * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hh))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi
theorem representatives (hs : ∀ g ∈ S, g⁻¹ ∈ S) (R : ℕ) (P : Tuple V k) :
    ∃ (Q : ↥(imagesOf S (3*R) P) → ↥((univ : Finset V).powersetCard k))
      (v : ↥(imagesOf S (3*R) P) → Perm V),
      (∀ a, v a ∈ ball S (6*R)) ∧
      (∀ a b, Q a = Q b → v a = v b → a = b) ∧
      ∀ a h, h ∈ ball S (4*R) → (∀ i, h (P i) = P i) → v a*h*(v a)⁻¹ ∈ stab S R P := by
  let Y := imagesOf S (3*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3*R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let Q : ↥Y → ↥((univ : Finset V).powersetCard k) := fun y =>
    ⟨univ.image y.val,mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_image_of_injective _ y.val.injective,card_univ,Fintype.card_fin]⟩⟩
  let base (A : Set.range Q) : ↥Y := Classical.choose A.property
  let B (y : ↥Y) := base ⟨Q y,Set.mem_range_self y⟩
  have hB (y : ↥Y) : Q (B y) = Q y :=
    Classical.choose_spec (show Q y ∈ Set.range Q from Set.mem_range_self y)
  let v (y : ↥Y) := (g (B y))⁻¹ * g y
  have hv (y : ↥Y) : v y ∈ ball S (6*R) :=
    ball_mono (by omega : 2*(3*R) ≤ 6*R) (quotient_mem hs (hg y) (hg (B y)))
  refine ⟨Q,v,hv,?_,?_⟩
  · intro a b hab h
    have hh : B a = B b := congrArg base (Subtype.ext hab)
    unfold v at h
    rw [hh] at h
    exact Subtype.ext ((he a).symm.trans ((congrArg (fun t => onTuple k t P)
      (mul_left_cancel h)).trans (he b)))
  · intro a h hh hfix
    refine mem_filter.mpr ⟨ball_mono (by omega : 6*R+4*R+6*R ≤ 16*R)
      (WordBall.mul_mem (WordBall.mul_mem (hv a) hh) (WordBall.inv_mem hs (hv a))),?_⟩
    refine Function.Embedding.ext fun i => ?_
    have hset : univ.image (B a).val = univ.image a.val := congrArg Subtype.val (hB a)
    have hmem : (B a).val i ∈ univ.image a.val := hset ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hmem
    rw [← he a,← he (B a)] at hj
    have hi : v a (P j) = P i := by
      change (g (B a)).symm (g a (P j)) = P i
      exact (g (B a)).symm_apply_eq.mpr hj
    change v a (h ((v a).symm (P i))) = P i
    rw [← hi,(v a).symm_apply_apply,hfix]
end
end Hexagon.Last
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Middle
open Equiv Real WordBall Sixteen BoundaryDecay
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {f : Perm V} {W D : ℕ} {H : ℝ}
noncomputable def target (n : ℕ) := exp (log n/log (log n))
end Hexagon.Middle
end
section
namespace Hexagon.Last
open Equiv WordBall Finset LowDegree Twelve
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R b q k : ℕ}
def OrbitCover (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) (q b : ℕ) : Prop :=
  ∃ H : List (Perm V), H.length = q ∧
    (∀ h ∈ H, h ∈ ball S (4*R) ∧ ∀ i, h (P i) = P i) ∧
    ∃ (r : Fin b → V) (Y : Finset V), 49*Fintype.card V ≤ 100*Y.card ∧
      ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y
theorem determined (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12*R))
    {H : List (Perm V)} {r : Fin b → V} {Y : Finset V}
    (hy : 49*Fintype.card V ≤ 100*Y.card)
    (hcover : ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y)
    {a d : Perm V} (ha : a ∈ ball S (6*R)) (hd : d ∈ ball S (6*R))
    (hr : ∀ i, a (r i) = d (r i))
    (he : ∀ h ∈ H, a*h*a⁻¹ = d*h*d⁻¹) : a = d := by
  let v := d⁻¹*a
  have hv : v ∈ ball S (12*R) :=
    ball_mono (by omega : 2*(6*R) ≤ 12*R) (quotient_mem hs ha hd)
  have hc (h : Perm V) (hh : h ∈ H) : v*h = h*v := by
    have hh' := congrArg (fun g : Perm V => d⁻¹*g*a) (he h hh)
    simpa only [v,mul_assoc,inv_mul_cancel,inv_mul_cancel_left,
      mul_one] using hh'
  let P (z : V) := v z = z
  have hstep (h : Perm V) (hh : h ∈ H) (z : V) : P z ↔ P (h z) := by
    have hcomm : v (h z) = h (v z) := congrArg (fun g : Perm V => g z) (hc h hh)
    unfold P
    rw [hcomm,h.injective.eq_iff]
  have hfix (y : V) (h : y ∈ Y) : v y = y := by
    obtain ⟨i,hi⟩ := hcover y h
    apply (hi P hstep).mp
    change d.symm (a (r i)) = r i
    rw [hr,d.symm_apply_apply]
  by_contra hne
  apply hn
  refine ⟨v,hv,fun h => hne (inv_mul_eq_one.mp h).symm,?_⟩
  have hu : v.support ⊆ univ \ Y := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (Perm.mem_support.mp hz) (hfix z h)⟩
  have hb := card_le_card hu
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hb
  omega
end Hexagon.Last
end
section
namespace Hexagon.Last
open Real
noncomputable def cost (c : ℝ) : ℝ := 822 + 18*((2+c)/c)
variable {c δ : ℝ} {j n : ℕ}
theorem radius (W : ℕ) (hL : 1 ≤ log n)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hj : (j:ℝ) ≤ ((2+c)/c)*log n*log (1/δ)) :
    12*(19^j*W)*n^400 ≤ ⌊(W:ℝ)*exp (cost c*log n*log (1/δ))⌋₊ := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hL
    norm_num at hL
  have hl : 0 < log n := zero_lt_one.trans_le hL
  have hδ : 1/2 ≤ log (1/δ) := by
    rw [one_div δ,log_inv]
    linarith only [hd',log_le_sub_one_of_pos hd]
  have h₁ : (12:ℝ)*19^j*(n:ℝ)^400 ≤ exp (cost c*log n*log (1/δ)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 19))
      (Nat.cast_nonneg j)
    have h₃ := mul_le_mul_of_nonneg_left hδ hl.le
    have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)
    unfold cost
    linarith only [h₄,h₂,h₃,hL,hj]
  apply Nat.le_floor
  push_cast
  exact (show (12:ℝ)*(19^j*W)*(n:ℝ)^400 = W*(12*19^j*(n:ℝ)^400) by ring).trans_le
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
end Hexagon.Last
end
section
namespace Hexagon.Last
open Real
variable {L T x : ℝ} {k : ℕ}
theorem threshold (hL : 100000000 ≤ L) (hT : exp (L/log L) ≤ T) :
    6 ≤ log T ∧ L^4 ≤ T := by
  have hl : 0 < L := by linarith only [hL]
  have ht := (exp_pos _).trans_le hT
  have ha : 2 ≤ log L := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^4)
      (by linarith only [hL] : (2:ℝ)^4 ≤ L)
    rw [log_pow] at h
    push_cast at h
    linarith only [h,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := log_le_sub_one_of_pos (show 0 < √(√L) by positivity)
  rw [log_sqrt (sqrt_nonneg L),log_sqrt hl.le] at h₁
  have h₂ : (log L)^2 ≤ 16*√L := by
    have hb := pow_le_pow_left₀ (by linarith only [ha] : 0 ≤ log L)
      (by linarith only [h₁] : log L ≤ 4*√(√L)) 2
    rw [mul_pow,sq_sqrt (sqrt_nonneg L)] at hb
    linarith only [hb]
  have h₃ : 64 ≤ √L := by
    nlinarith only [hL,sqrt_nonneg L,sq_sqrt hl.le]
  have h₄ : 4*log L ≤ L/log L := by
    apply (le_div_iff₀ (by linarith only [ha])).mpr
    nlinarith only [h₂,h₃,sq_sqrt hl.le]
  have hu := h₄.trans ((le_log_iff_exp_le ht).mpr hT)
  refine ⟨by linarith only [ha,hu],(log_le_log_iff (by positivity) ht).mp ?_⟩
  rw [log_pow]
  norm_num
  exact hu
theorem prefix_bounds (hL : 100000000 ≤ L) (hT : exp (L/log L) ≤ T)
    (hu : T ≤ exp L) (hx : x*L = log T)
    (hk : k = ⌊(1-x/100000000)*T⌋₊) :
    6 ≤ log T ∧ T/2 ≤ k ∧ (k:ℝ) ≤ T ∧ L^2 ≤ x*k/6 ∧
      T*(1+x/400000) ≤ (1-x/100000000)*k + x*k/300000 := by
  obtain ⟨hlog,hpow⟩ := threshold hL hT
  have ht := (exp_pos _).trans_le hT
  have hl : 0 < L := by linarith only [hL]
  have hx' : 0 < x := pos_of_mul_pos_left (by linarith only [hx,hlog] : 0 < x*L) hl.le
  have hx₁ : x ≤ 1 := (mul_le_mul_iff_left₀ hl).mp
    (by linarith only [hx,(log_le_iff_le_exp ht).mpr hu])
  have hsize : 12*L^2 ≤ x*T := by
    calc
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)
      _ ≤ (x*L)*L^3 := by
        have he := mul_le_mul_of_nonneg_right
          (by linarith only [hlog,hx] : 1 ≤ x*L) (by positivity : 0 ≤ L^3)
        linarith only [he]
      _ = x*L^4 := by ring
      _ ≤ x*T := mul_le_mul_of_nonneg_left hpow hx'.le
  have hbig : 100000000 ≤ x*T := by nlinarith only [hsize,hL]
  have hfloor : (1-x/100000000)*T < (k:ℝ)+1 := hk ▸ Nat.lt_floor_add_one _
  have hi : (k:ℝ) ≤ (1-x/100000000)*T := by
    rw [hk]
    exact Nat.floor_le (mul_nonneg (by linarith only [hx₁]) ht.le)
  have hj : (k:ℝ) ≤ T := by linarith only [hi,hbig]
  have hlow : T/2 ≤ k := by
    linarith only [hfloor,hbig,mul_le_of_le_one_left ht.le hx₁]
  refine ⟨hlog,hlow,hj,?_,?_⟩
  · linarith only [hsize,mul_le_mul_of_nonneg_left hlow hx'.le]
  · have hdiff := mul_le_of_le_one_left (sub_nonneg.mpr hj) hx₁
    linarith only [hfloor,hbig,hdiff]
end Hexagon.Last
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Last
open Real WordBall Equiv
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {δ c : ℝ}
def GainExp (S : Finset (Perm V)) (W : ℕ) (δ c : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R →
    Small S (12*R) ∨
      exponent S R * (1 + c * (log (exponent S R) / log n)) ≤ exponent S (19*R)
theorem find_small (hn : 9 ≤ Fintype.card V) (hc : 0 < c) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hT : (Fintype.card V:ℝ)^δ ≤ exponent S W)
    (hg : GainExp S W δ c) :
    ∃ j : ℕ, (j:ℝ) ≤ ((2+c)/c)*log (Fintype.card V)*log (1/δ) ∧
      Small S (12*(19^j*W)) := by
  let n := Fintype.card V
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  have hL : 1 ≤ log n := (le_log_iff_exp_le hp).mpr
    (by linarith only [hn',exp_one_lt_three])
  have he : exp (δ*log n) = (n:ℝ)^δ := by rw [rpow_def_of_pos hp,mul_comm]
  refine stop hc hL hd hd' (fun j => exponent S (19^j*W))
    (fun j => Small S (12*(19^j*W))) ?_ ?_ ?_
  · rwa [pow_zero,one_mul,he]
  · intro j
    rw [exp_log hp]
    exact Sixteen.exp_upper S _ hn
  · intro j ht hs
    rw [he] at ht
    have hw : W ≤ 19^j*W := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc]
    exact (hg _ hw ht).resolve_left hs
end Hexagon.Last
end
section
namespace Hexagon.Last
open Real
theorem factorial_lower (k : ℕ) :
    (k:ℝ)*log k - k ≤ log k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have h := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [log_div (by positivity) hk'.ne'] at h
    have hu := mul_le_mul_of_nonneg_right h hk'.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hk'.ne'] at hu
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) hf.ne']
    linarith only [hu,ih]
theorem choose_upper {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    log (n.choose k) ≤ (k:ℝ)*log n - k*(log k - 1) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp : 0 < (n.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h := log_le_log hp (Nat.choose_le_pow_div k n)
  rw [log_div (by positivity) hf.ne',log_pow] at h
  linarith only [h,factorial_lower k]
theorem setwise_gain {k n : ℕ} {T x M : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (hT : 0 < T) (ht : 6 ≤ log T) (hx : x*log n = log T)
    (hk' : T/2 ≤ k)
    (hM : (1-x/100000000)*k*log n ≤ log M) :
    x*k*log n/2 ≤ log M - log (n.choose k) := by
  have h := log_le_log (by positivity) hk'
  rw [log_div hT.ne' (by norm_num)] at h
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃ : x*log n*(1/2 + 1/100000000) ≤ log k - 1 := by
    linarith only [hx,h,h₂,ht]
  linarith only [hM,choose_upper hn hk,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg k)]
end Hexagon.Last
end
section
namespace Hexagon.Last
open Real
variable {n k : ℕ} {T x M B b : ℝ}
theorem centralizer_gain (hn : 0 < n) (hL : 100000000 ≤ log n)
    (hT : exp (log n/log (log n)) ≤ T) (hu : T ≤ n)
    (hx : x*log n = log T) (hk : k = ⌊(1-x/100000000)*T⌋₊)
    (hb : b ≤ (log n)^2)
    (hm : (n:ℝ)^((1-x/100000000)*k) ≤ M)
    (hg : M*(M/(n.choose k:ℝ)/(n:ℝ)^b)^((1:ℝ)/100000) ≤ B) :
    T*(1+x/400000) ≤ log B/log n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 < log n := by linarith only [hL]
  have ht := (exp_pos _).trans_le hT
  obtain ⟨hlog,hk',hku,hb',hgain⟩ :=
    prefix_bounds hL hT (by rwa [exp_log hp]) hx hk
  have hkn : k ≤ n := Nat.cast_le.mp (hku.trans hu)
  have hch : 0 < (n.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hm' := (rpow_pos_of_pos hp _).trans_le hm
  have hm₀ := log_le_log (rpow_pos_of_pos hp _) hm
  rw [log_rpow hp] at hm₀
  have hgap := setwise_gain hn hkn ht hlog hx hk' hm₀
  have hu' := log_le_log (by positivity) hg
  rw [log_mul hm'.ne' (by positivity),log_rpow (by positivity),
    log_div (by positivity) (by positivity),log_div hm'.ne' hch.ne',log_rpow hp] at hu'
  apply hgain.trans
  apply (le_div_iff₀ hl).mpr
  have hcost := mul_le_mul_of_nonneg_right (hb.trans hb') hl.le
  linarith only [hgap,hm₀,hu',hcost]
end Hexagon.Last
end
section
namespace Hexagon.Last
open Equiv WordBall Finset LowDegree Eleven Real
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R b q k : ℕ} {P : Tuple V k}
theorem image_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12*R))
    (hc : OrbitCover S R P q b) :
    (imagesOf S (3*R) P).card ≤
      (Fintype.card V).choose k * (Fintype.card V ^ b * (stab S R P).card ^ q) := by
  obtain ⟨H,rfl,hh,r,Y,hy,hcover⟩ := hc
  obtain ⟨Q,v,hv,hi,hconj⟩ := representatives hs R P
  let code : ↥(imagesOf S (3*R) P) →
      ↥((univ : Finset V).powersetCard k) × (Fin b → V) × (Fin H.length → ↥(stab S R P)) :=
    fun a => (Q a,fun i => v a (r i),fun j =>
      ⟨v a*(H.get j)*(v a)⁻¹,
        hconj a _ (hh _ (H.get_mem j)).1 (hh _ (H.get_mem j)).2⟩)
  have hinj : Function.Injective code := by
    intro a d h
    refine hi _ _ (congrArg Prod.fst h) (determined hs hn hy hcover (hv a) (hv d) ?_ ?_)
    · intro i
      exact congrArg (fun t => t.2.1 i) h
    · intro g hg
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
      exact congrArg (fun t => (t.2.2 i).val) h
  have hu := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    card_powersetCard,card_univ] using hu
theorem lemma_eleven (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12*R))
    (hv : 0 < Fintype.card V) (hq : 0 < q) (hc : OrbitCover S R P q b) :
    let M := (imagesOf S (3*R) P).card
    let n := Fintype.card V
    (M:ℝ)*(M/(n.choose k:ℝ)/(n:ℝ)^(b:ℝ))^((1:ℝ)/q) ≤ (ball S (19*R)).card := by
  intro M n
  let C := (stab S R P).card
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective P P.injective
  have hp : 0 < (n.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hv
  have h₁ : (M:ℝ) ≤ (n.choose k:ℝ) * ((n:ℝ)^b * (C:ℝ)^q) := by
    exact_mod_cast image_count hs hn hc
  have h₂ : (M:ℝ)*C ≤ (ball S (19*R)).card := by
    exact_mod_cast product_bound S R P
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)) h₂
  rw [one_div,rpow_natCast,rpow_inv_le_iff_of_pos (by positivity) (by positivity)
    (Nat.cast_pos.mpr hq),rpow_natCast]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ hp,mul_comm _ (n.choose k:ℝ),mul_comm _ ((n:ℝ)^b)]
  exact h₁
end Hexagon.Last
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Last
open Real WordBall Equiv Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {δ c : ℝ}
theorem of_gain_exp (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Sixteen.Nine S)
    (hn : 10^16 ≤ Fintype.card V) (hw : 1 ≤ W) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hT : (Fintype.card V:ℝ)^δ ≤ exponent S W) (hg : GainExp S W δ c) :
    Covers S ⌊(W:ℝ)*exp (cost c*log (Fintype.card V)*log (1/δ))⌋₊ := by
  have hn' : (9:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (by omega : 9 ≤ Fintype.card V)
  have hL : 1 ≤ log (Fintype.card V) :=
    (le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [hn',exp_one_lt_three])
  obtain ⟨j,hj,a,ha,hne,hsize⟩ :=
    find_small (by omega) hc hd (by linarith only [hd']) hT hg
  exact Covers.mono
    (proposition_three hs h9 hn (12*(19^j*W)) (show 0 < 12*(19^j*W) by positivity) a ha hne hsize)
    (radius W hL hd hd' hj)
end Hexagon.Last
end
section
namespace Hexagon.Last
open Real WordBall Equiv Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}
def Counts (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R → ¬ Small S (12*R) →
    let T := exponent S R
    let η := (log T/log n)/100000000
    let k := ⌊(1-η)*T⌋₊
    ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c₀*η) →
      ∃ (M : ℕ) (b : ℝ), b ≤ (log n)^2 ∧ (n:ℝ)^((1-η)*k) ≤ M ∧
        (M:ℝ)*(M/(n.choose k:ℝ)/(n:ℝ)^b)^((1:ℝ)/100000) ≤ (ball S (19*R)).card
noncomputable def coefficient (c₀ : ℝ) : ℝ := min (c₀/100000000) (1/400000)
theorem coefficient_pos (hc : 0 < c₀) : 0 < coefficient c₀ := by
  unfold coefficient
  positivity
end Hexagon.Last
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Last
open Equiv Real WordBall LowDegree Eleven Twelve Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}
def ShortOrbits (S : Finset (Perm V)) (R : ℕ) {k : ℕ} (P : Tuple V k) : Prop :=
  let n := Fintype.card V
  ∃ b : ℕ, (b:ℝ) ≤ (log n)^2 ∧
    ∃ H : List (Perm V), H.length = 100000 ∧
      (∀ h ∈ H, h ∈ ball S (4*R) ∧ ∀ i, h (P i) = P i) ∧
      ∃ (r : Fin b → V) (Y : Finset V), 99*(n-k) ≤ 100*Y.card ∧
        ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y
def PrefixInput (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R → ¬ Small S (12*R) →
    let T := exponent S R
    let η := (log T/log n)/100000000
    let k := ⌊(1-η)*T⌋₊
    ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c₀*η) →
      ∃ P : Tuple V k, (n:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card ∧ ShortOrbits S R P
end Hexagon.Last
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Factor
open Finset LowDegree
noncomputable section
variable {V : Type} [Fintype V] {a b θ : ℝ}
abbrev Pairs (V : Type) := Rows (V × V)
def vec (u : V → V → ℝ) : Pairs V :=
  WithLp.toLp 2 (fun s : V × V => u s.1 s.2)
end
end Hexagon.Factor
end
section
namespace Hexagon
open RotationWord Module
def Geometry : Prop :=
  ∀ {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (_hp : 100 ≤ P) (_hn : 2 ≤ n) (_hnp : n ≤ P)
    (_hr : finrank ℝ E ≤ P) (_hj : ∀ a, ‖A.step a‖ ≤ (P:ℝ))
    (_hP : A.PowerBound ((P^4)^10) n (error (P^4)))
    (_hR : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
      gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
      gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ 1/(P:ℝ)^1700)
    (w : List J) (_hw : w.length ≤ 2*P) (_hlo : cutoff n ≤ gap (A.rot w) 1)
    (_hhi : gap (A.rot w) 1 ≤ 1/10) {m : ℕ} (_hm : 1 ≤ m) (_hm' : m ≤ n^2)
    (_hpw : gap (A.rot w ^ m) 1 ≤ 1/(P:ℝ)^1700),
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16
end Hexagon
end
section
namespace Hexagon.Induct
open Real WordBall Equiv Sixteen Diameter
noncomputable section
structure Frame {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)
  logs : 100000 ≤ log (log (Fintype.card V))
def base (n : ℕ) := ⌈(100/alpha)*log n⌉₊
def mark (n : ℕ) := ⌈log n^4⌉₊
def First (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → H*log n ≤ exponent S W → Sixteen.Ready S W (base n) →
      ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + B*log n ∧
        (Small S R ∨ 4*(mark n:ℝ) ≤ exponent S R ∨ Child S R H (19*log (log n)))
def Prefix (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → Last.PrefixInput S W (1/log (log n)) c
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R W : ℕ} {A B C H : ℝ}
theorem Frame.nine_le (h : Frame S) : 9 ≤ Fintype.card V :=
  le_trans (by decide) h.degree
theorem Frame.pos (h : Frame S) : 0 < log (Fintype.card V) := by
  linarith only [h.large]
end
end Hexagon.Induct
end
section
namespace Hexagon.Anchor
open Equiv Real LowDegree Law WordBall Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}
def width (n : ℕ) := ⌈10*log n⌉₊
def error (n : ℕ) := exp (-1000*(log n)^2)
def fixes (P : Tuple V i) (g : Perm V) : Prop := ∀ j, g (P j) = P j
def localOn (U : Finset V) (f : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ x ∈ U, g x = h x) → f g = f h
structure Witness (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) where
  κ : Prob V
  ρ : Prob V
  d : ℕ
  many : 51*Fintype.card V < 100*d
  supported : κ.Supported S (4*R)
  fixed : ∀ g, κ.w g ≠ 0 → fixes P g ∧ g.support.card = d
  model : ∀ g, ρ.w g ≠ 0 → fixes P g ∧ g.support.card = d
  symm : ∀ t, fixes P t → ∀ g, ρ.w (t*g*t⁻¹) = ρ.w g
  approx : ∀ U : Finset V, U.card ≤ width (Fintype.card V) →
    ∀ f : Perm V → ℝ, localOn U f → (∀ g, |f g| ≤ 1) →
      |κ.E f - ρ.E f| ≤ error (Fintype.card V)
def law (S : Finset (Perm V)) (R i : ℕ) : Prop :=
  ∃ G : Finset (Tuple V i),
    ((Finset.univ \ G).card:ℝ) ≤ error (Fintype.card V)*Fintype.card (Tuple V i) ∧
      ∀ P ∈ G, Nonempty (Witness S R P)
def LemmaSeven : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → Middle.target n ≤ exponent S R →
      Sixteen.Ready S R (mark n) → ¬ Small S (12*R) →
      ∀ i : ℕ, (i:ℝ) ≤ (1-(log (exponent S R)/log n)/100000000/4)*exponent S R →
      law S R i
end
end Hexagon.Anchor
end
section
namespace Hexagon.Induct
open Equiv Finset Real WordBall BoundaryDecay Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}
theorem mark_bounds (h : Frame S) :
    let n := Fintype.card V
    let L := log n
    L ≤ (base n:ℝ) ∧ base n ≤ mark n ∧ mark n ≤ n ∧
      (mark n:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) ∧
      (mark n:ℝ) ≤ Middle.target n ∧ log (mark n) ≤ 10*log L := by
  intro n L
  have hl : 100000000 ≤ L := h.large
  have hl' : 1 ≤ L := by linarith only [hl]
  have ha : 100000 ≤ log L := h.logs
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : (base n:ℝ) ≤ L^3 := (Sixteen.start_degree n hl ha).2.2.1
  have hm : L^4 ≤ (mark n:ℝ) := Nat.le_ceil _
  have hs : (mark n:ℝ) ≤ L^5 := by
    have hu : 4*(mark n:ℝ) ≤ 5*L^4 := (Sixteen.threshold n hl).1
    rw [pow_succ L 4]
    linarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ L^4 by positivity),hm,
      show 0 ≤ L^4 by positivity]
  have hL : L ≤ (base n:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold L
    norm_num [alpha,eta]
    linarith only [h.pos]
  have hM : base n ≤ mark n := Nat.cast_le.mp
    (hb.trans ((pow_le_pow_right₀ hl' (by decide : 3 ≤ 4)).trans hm))
  have hp := (zero_lt_one.trans_le hl').trans_le (hL.trans (Nat.cast_le.mpr hM))
  have hc : (mark n:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) := by
    have hbound := (Sixteen.threshold n hl).1.trans (Sixteen.threshold n hl).2.1
    exact (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans
      (hbound.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have ht := log_le_log hp hs
  rw [log_pow,Nat.cast_ofNat] at ht
  refine ⟨hL,hM,Nat.cast_le.mp (hc.trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _))),hc,?_,by linarith only [ht,ha]⟩
  change (mark n:ℝ) ≤ exp (L/log L)
  rw [← log_le_iff_le_exp hp,le_div_iff₀ (by linarith only [ha] : 0 < log L)]
  have hh : 5*(log L)^2 ≤ L := by
    have hu := log_le_sub_one_of_pos (by positivity : 0 < √L/10)
    rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)] at hu
    have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
    have hh : 3*log L ≤ √L := by linarith only [hu,h10,ha]
    have hn := pow_le_pow_left₀ (by linarith only [ha]) hh 2
    rw [sq_sqrt (by positivity)] at hn
    linarith only [hn,sq_nonneg (log L)]
  linarith only [hh,mul_le_mul_of_nonneg_right ht (by linarith only [ha] : 0 ≤ log L)]
end Hexagon.Induct
end
section
namespace Hexagon.Anchor
open Equiv LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {s d : ℕ} {δ : ℝ}
theorem conjugate_size (h g : Perm V) : (h*g*h⁻¹).support.card = g.support.card := by
  have he : (h*g*h⁻¹).support = g.support.map h.toEmbedding := by
    ext x
    rw [Perm.mem_support,mem_map]
    constructor
    · intro hx
      refine ⟨h⁻¹ x,Perm.mem_support.mpr ?_,h.apply_symm_apply x⟩
      intro h'
      apply hx
      rw [Perm.mul_apply,Perm.mul_apply,h']
      exact h.apply_symm_apply x
    · rintro ⟨y,hy,rfl⟩
      change h (g (h⁻¹ (h y))) ≠ h y
      simpa using (Perm.mem_support.mp hy)
  rw [he,card_map]
def cut (p : Prob V) (d : ℕ) (g : Perm V) := if g.support.card = d then p.w g else 0
def weight (p : Prob V) (d : ℕ) := ∑ g, cut p d g
theorem cut_nn (p : Prob V) (d : ℕ) (g : Perm V) : 0 ≤ cut p d g := by
  unfold cut
  split
  · exact p.nonneg g
  exact le_rfl
theorem choose_weight (p : Prob V) (hn : 1 < Fintype.card V) (hp : p.w 1 ≤ 1/2) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card V ∧ 1/2 ≤ Fintype.card V * weight p d := by
  let n := Fintype.card V
  have ht : ∑ d ∈ range (n+1), weight p d = 1 := by
    unfold weight
    rw [sum_comm]
    refine Eq.trans ?_ p.total
    refine sum_congr rfl fun g _ => ?_
    have hg : g.support.card ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    simp [cut,hg]
  have hz : weight p 0 = p.w 1 := by simp [weight,cut]
  let D := (range (n+1)).erase 0
  have h0 : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  have hc : D.card = n := by unfold D; rw [card_erase_of_mem h0,card_range]; omega
  obtain ⟨d,hd,hm⟩ := D.exists_max_image (weight p)
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_range.mpr (by unfold n; omega)⟩⟩
  have ha : (∑ k ∈ D, weight p k) + weight p 0 = 1 :=
    (sum_erase_add _ _ h0).trans ht
  have hb := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,hc] at hb
  obtain ⟨hd',h⟩ := mem_erase.mp hd
  exact ⟨d,Nat.pos_of_ne_zero hd',Nat.le_of_lt_succ (mem_range.mp h),
    by change 1/2 ≤ (n:ℝ)*weight p d; linarith only [ha,hb,hz,hp]⟩
def conditioned (p : Prob V) (d : ℕ) (h : 0 < weight p d) : Prob V where
  w g := cut p d g / weight p d
  nonneg g := div_nonneg (cut_nn p d g) h.le
  total := by rw [← sum_div]; exact div_self h.ne'
theorem conditioned_mem {p : Prob V} {h : 0 < weight p d} {g : Perm V}
    (hg : (conditioned p d h).w g ≠ 0) : p.w g ≠ 0 ∧ g.support.card = d := by
  by_cases he : g.support.card = d
  · exact ⟨fun hz => hg (by simp [conditioned,cut,he,hz]),he⟩
  exact False.elim (hg (by simp [conditioned,cut,he]))
def entry (p : Prob V) (d : ℕ) (z t : Tuple V s) :=
  ∑ g, if onTuple s g z = t then cut p d g else 0
theorem entry_le (p : Prob V) (d : ℕ) (z t : Tuple V s) : |entry p d z t| ≤ 1 := by
  have h : 0 ≤ entry p d z t :=
    sum_nonneg fun g _ => by split; exact cut_nn p d g; exact le_rfl
  rw [abs_of_nonneg h]
  refine le_trans ?_ p.total.le
  refine sum_le_sum fun g _ => ?_
  unfold cut
  split_ifs <;> first | exact le_rfl | exact p.nonneg _
theorem test_lift (hs : s ≤ Fintype.card V) (U : Finset V) (hu : U.card ≤ s)
    (f : Perm V → ℝ) (hf : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
    ∃ (z : Tuple V s) (a : Tuple V s → ℝ), (∀ t, |a t| ≤ 1) ∧
      ∀ g : Perm V, f g = a (onTuple s g z) := by
  classical
  obtain ⟨B,hB,hc⟩ := exists_superset_card_eq hu hs
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)).symm
  let z : Tuple V s := e.toEmbedding.trans (Function.Embedding.subtype _)
  let a (t : Tuple V s) := if h : ∃ g, onTuple s g z = t then f h.choose else 0
  refine ⟨z,a,fun t => ?_,fun g => ?_⟩
  · unfold a
    split
    · exact hb _
    simp
  have hex : ∃ g', onTuple s g' z = onTuple s g z := ⟨g,rfl⟩
  unfold a
  rw [dif_pos hex]
  apply hf
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hB hx⟩
  have hh : g (e j).val = hex.choose (e j).val := DFunLike.congr_fun hex.choose_spec.symm j
  rwa [hj] at hh
theorem test_compare {p q : Prob V} (hs : s ≤ Fintype.card V) (hδ : 0 ≤ δ)
    (he : ∀ z t : Tuple V s, |entry p d z t - entry q d z t| ≤ δ)
    (U : Finset V) (hu : U.card ≤ s) (f : Perm V → ℝ) (hf : localOn U f)
    (hb : ∀ g, |f g| ≤ 1) :
    |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ (Fintype.card V:ℝ)^s*δ := by
  obtain ⟨z,a,ha,h⟩ := test_lift hs U hu f hf hb
  have hsum (u : Prob V) : (∑ g, cut u d g * f g) = ∑ t, entry u d z t * a t := by
    simp only [entry,sum_mul]
    rw [sum_comm (s := (univ : Finset (Tuple V s)))]
    exact sum_congr rfl fun g _ => by simp [h g,ite_mul]
  rw [hsum,hsum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tuple V s, δ := by
      refine sum_le_sum fun t _ => ?_
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha t)).trans (he z t)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,label_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) hδ
theorem condition_compare {p q : Prob V} {a b : ℝ}
    (hp : 0 < weight p d) (hq : 0 < weight q d)
    (h₁ : |weight p d-weight q d| ≤ a) (h₂ : 2*a ≤ b*weight p d)
    (f : Perm V → ℝ) (hb : ∀ g, |f g| ≤ 1)
    (h₃ : |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ a) :
    |(conditioned p d hp).E f - (conditioned q d hq).E f| ≤ b := by
  have he (u : Prob V) (h : 0 < weight u d) :
      weight u d*(conditioned u d h).E f = ∑ g, cut u d g * f g := by
    rw [Prob.E,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    change _ * (cut u d g / weight u d * f g) = _
    rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
  rw [← he p hp,← he q hq] at h₃
  have h₄ := mul_le_of_le_one_right (abs_nonneg (weight p d-weight q d))
    ((conditioned q d hq).abs_E_le f hb)
  rw [← abs_mul] at h₄
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← show ∀ x, |weight p d*x| = weight p d*|x| from
    fun x => by rw [abs_mul,abs_of_pos hp]]
  apply abs_le.mpr
  constructor <;> linarith only [h₂,(abs_le.mp (h₄.trans h₁)).1,(abs_le.mp (h₄.trans h₁)).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]
end
end Hexagon.Anchor
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace HexPrefix
open Real Finset
noncomputable section
def excess (n t : ℝ) := max 0 (log (n*t))
def phi (n t : ℝ) := t * excess n t
def loss {X : Type*} [Fintype X] (n : ℝ) (p : X → ℝ) := ∑ x, phi n (p x)
variable {n p r t u : ℝ}
lemma excess_nonneg (n t : ℝ) : 0 ≤ excess n t := le_max_left _ _
lemma excess_le (hn : 1 < n) (ht : 0 ≤ t) (hu : t ≤ 1) : excess n t ≤ log n := by
  apply max_le (log_pos hn).le
  rcases ht.eq_or_lt with he|he
  · rw [← he,mul_zero,log_zero]; exact (log_pos hn).le
  exact log_le_log (by have := zero_lt_one.trans hn; positivity)
    (mul_le_of_le_one_right (zero_lt_one.trans hn).le hu)
theorem excess_mul (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    excess n (p*r) ≤ excess n p * excess n r / log n := by
  have hL := log_pos hn
  have h₀ := zero_lt_one.trans hn
  have hnn := div_nonneg (mul_nonneg (excess_nonneg n p) (excess_nonneg n r)) hL.le
  apply max_le hnn
  rcases (mul_nonneg hp hr).eq_or_lt with he|he
  · rwa [← he,mul_zero,log_zero]
  have ha := pos_of_mul_pos_left he hr
  have hb := pos_of_mul_pos_right he hp
  have h₁ : log (n*r) ≤ excess n r := le_max_right _ _
  have h₂ : log (n*p) ≤ excess n p := le_max_right _ _
  have h₃ := mul_nonneg (sub_nonneg.mpr (excess_le hn hp hp'))
    (sub_nonneg.mpr (excess_le hn hr hr'))
  rw [log_mul h₀.ne' he.ne',log_mul ha.ne' hb.ne',le_div_iff₀ hL]
  rw [log_mul h₀.ne' hb.ne'] at h₁
  rw [log_mul h₀.ne' ha.ne'] at h₂
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hL.le,mul_le_mul_of_nonneg_left h₂ hL.le]
lemma excess_sum (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    excess n (t+u) ≤ excess n t + n*u := by
  let a := max 1 (n*t)
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ := zero_lt_one.trans_le ha
  have he : log a ≤ excess n t := by
    rcases le_total 1 (n*t) with h|h
    · rw [show a = n*t from max_eq_right h]; exact le_max_right _ _
    · rw [show a = 1 from max_eq_left h,log_one]; exact excess_nonneg _ _
  have hnu := mul_nonneg hn.le hu
  apply max_le (add_nonneg (excess_nonneg _ _) hnu)
  rcases (add_nonneg ht hu).eq_or_lt with h|h
  · rw [← h,mul_zero,log_zero]; exact add_nonneg (excess_nonneg _ _) hnu
  have h₁ : n*(t+u) ≤ a + n*u := by
    rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl
  refine (log_le_log (mul_pos hn h) h₁).trans ?_
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (a+n*u)/a)
  rw [log_div (by positivity) ha₀.ne',add_div,div_self ha₀.ne'] at h₂
  linarith only [h₂,he,div_le_self hnu ha]
lemma charge (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 0 ≤ u) :
    p*r*excess n (p*r+u) ≤ phi n p * phi n r / log n + n*(p*r)*u := by
  have h := (excess_sum (zero_lt_one.trans hn) (mul_nonneg hp hr) hu).trans
    (add_le_add (excess_mul hn hp hp' hr hr') le_rfl)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hp hr)).trans_eq (by unfold phi; ring)
lemma score_le (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    t * log (n*u) ≤ phi n t + u := by
  rcases ht.eq_or_lt with he|he
  · simpa [phi,← he] using hu
  rcases hu.eq_or_lt with hf|hf
  · rw [← hf,mul_zero,log_zero,mul_zero,add_zero]
    exact mul_nonneg ht (excess_nonneg _ _)
  have h := log_le_sub_one_of_pos (by positivity : 0 < u/t)
  rw [log_div hf.ne' he.ne'] at h
  have ha : log (n*t) ≤ excess n t := le_max_right _ _
  rw [log_mul hn.ne' he.ne'] at ha
  rw [log_mul hn.ne' hf.ne',phi]
  have hb := mul_le_mul_of_nonneg_left h ht
  rw [mul_sub t (u/t),mul_div_cancel₀ _ he.ne'] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left ha ht,ht]
end
end HexPrefix
end
section
namespace Hexagon.Start
open Real
noncomputable section
def scale (L : ℝ) (k : ℕ) : ℝ := 1+L/k
def price (C L : ℝ) (k : ℕ) : ℝ := C*(scale L k)^40
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
def Expands (p : Prob V) (k : ℕ) : Prop :=
  ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
    1/4 * E.card ≤ boundary p E
end
end Hexagon.Start
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall MatrixTransfer
open LayerNorm SupersetMap PrefixMixing
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i s D : ℕ}
omit [DecidableEq V] in
theorem rows_bound (hm : m ≤ Fintype.card V)
    (M : Rows (Entry V m s)) (hb : ∀ e, |M e| ≤ 1) :
    meanSq M ≤ ((Fintype.card V:ℝ)^s)^2 := by
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm),← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]
  calc
    _ ≤ ∑ _e : Entry V m s, (1:ℝ) := by
      refine sum_le_sum fun e _ => ?_
      simpa only [Real.inner_apply] using
        (show M e * M e ≤ 1 by nlinarith only [sq_abs (M e),hb e,abs_nonneg (M e)])
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_prod,
        Nat.cast_mul,Nat.cast_mul,card_layer,mul_comm (count V m),← pow_two]
      have hh : (Fintype.card (Tuple V s):ℝ) ≤ (Fintype.card V:ℝ)^s := by
        rw [label_card]
        exact_mod_cast Nat.descFactorial_le_pow _ _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
        (count_nonneg V m)
theorem frob_entry (E : Rows (Entry V i s)) (x : Tuple V i) (z t : Tuple V s) :
    E (index x,z,t)^2 ≤ frobSq (block E (index x)) := by
  have h : block E (index x) z t = E (index x,z,t) := by
    simp [block,z.injective,t.injective]
  rw [← h]
  unfold frobSq
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mem_univ (z : Fin s → V)))
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (t : Fin s → V))
theorem concentration (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hd : D ≤ Fintype.card V) (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w)
    (A : ℕ → Rows (Entry V m s)) (hA : ∀ d e, |A d e| ≤ 1)
    (p δ : ℝ) (hδ : 0 < δ)
    (hnum : (Fintype.card V+1:ℝ) *
        ((max (2*exp (-10*D)) (beta m i (D-2*s)))^2 * ((Fintype.card V:ℝ)^s)^2) ≤ p*δ^2) :
    ∃ G : Finset (Tuple V i), ((univ \ G).card:ℝ) ≤ p*Fintype.card (Tuple V i) ∧
      ∀ x ∈ G, ∀ d ≤ Fintype.card V, ∀ z t : Tuple V s,
        |relabel i σ.w (A d) (index x,z,t) -
          relabel i (uniformWeight _) (A d) (index x,z,t)| ≤ δ := by
  let n := Fintype.card V
  let K := (max (2*exp (-10*D)) (beta m i (D-2*s)))^2 * ((Fintype.card V:ℝ)^s)^2
  let c := (Fintype.card (Tuple V i):ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    unfold c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let E (d : ℕ) := relabel i (centeredWeight σ.w) (A d)
  let Z (x : Tuple V i) := ∑ d ∈ range (n+1), frobSq (block (E d) (index x))
  have hz (x : Tuple V i) (d : ℕ) : 0 ≤ frobSq (block (E d) (index x)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hZ (x : Tuple V i) : 0 ≤ Z x := sum_nonneg fun d _ => hz x d
  have hsum : c * ∑ x, Z x ≤ p*δ^2 := by
    unfold Z
    rw [sum_comm,mul_sum]
    refine le_trans ?_ hnum
    calc
      _ ≤ ∑ _d ∈ range (n+1), K := by
        refine sum_le_sum fun d _ => ?_
        rw [mean_block (E d) c hc1]
        exact (lemma_six hi hm hs hd σ.w σ.nonneg σ.total hinv (by positivity : 0 ≤ 2*exp (-10*D))
          (Accuracy.spectral σ.w hinv hmix) (A d)).trans
            (mul_le_mul_of_nonneg_left (rows_bound hm _ (hA d)) (sq_nonneg _))
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  let G := univ.filter fun x => Z x ≤ δ^2
  refine ⟨G,?_,?_⟩
  · have he := exceptional hc hδ Z hZ hsum
    have heq : univ \ G = univ.filter (fun x => δ^2 < Z x) := by ext; simp [G]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← heq] at he
    unfold c at he
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
    exact he
  intro x hx d hd' z t
  rw [← centered_entry]
  have h := (frob_entry (E d) x z t).trans ((single_le_sum
    (fun j _ => hz x j) (mem_range.mpr (Nat.lt_succ_of_le hd'))).trans (mem_filter.mp hx).2)
  change |E d (index x,z,t)| ≤ δ
  nlinarith only [h,sq_abs (E d (index x,z,t)),hδ,abs_nonneg (E d (index x,z,t))]
end
end Hexagon.Anchor
end
section
namespace Hexagon.Route
open Finset Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def score (b : ℝ) (p : V → ℝ) : ℝ :=
  (∑ y, p y)^2 + b*(∑ y, (p y)^2) - 2*(∑ y, p y) + 1
omit [DecidableEq V] in
theorem score_nn (b : ℝ) (hb : 0 < b) (p : V → ℝ) : 0 ≤ score b p := by
  unfold score
  linarith only [sq_nonneg ((∑ y, p y)-1),
    mul_nonneg hb.le (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))]
omit [DecidableEq V] in
theorem large_support (b : ℝ) (_hb : 0 < b) (p : V → ℝ) (T : Finset V)
    (h : score b p < 1/2) (hp : ∀ y, p y ≠ 0 → y ∈ T) : b ≤ 4*(T.card:ℝ) := by
  by_contra! hh
  have hs : (∑ y, p y)^2 ≤ T.card * ∑ y, (p y)^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) p
    have ht : ∑ y ∈ T, p y = ∑ y, p y :=
      sum_subset (subset_univ _) fun y _ hn => Classical.byContradiction fun he => hn (hp y he)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have ht := mul_le_mul_of_nonneg_right hh.le
    (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))
  unfold score at h
  linarith only [h,hs,ht,sq_nonneg ((∑ y,p y)-1/2),sq_nonneg (∑ y,p y)]
theorem representatives (X Y : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4*(X.card:ℝ) ≤ D*b) (h : ∀ x ∈ Y, b ≤ 4*((X ∩ cls E x).card:ℝ)) :
    ∃ k : ℕ, (k:ℝ) ≤ D ∧ ∃ r : Fin k → V, ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  classical
  let T (x : V) := X ∩ cls E x
  let U := Y.image T
  have hd : (U : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb' hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb'
    have hx := (mem_cls _ _ _).mp (mem_inter.mp hz).2
    have hy := (mem_cls _ _ _).mp (mem_inter.mp hz').2
    have he := E.trans hx (E.symm hy)
    apply hne
    have heq : cls E x = cls E y := by
      ext a
      rw [mem_cls,mem_cls]
      exact ⟨E.trans (E.symm he),E.trans he⟩
    unfold T
    rw [heq]
  have hu : (U.biUnion id).card ≤ X.card := by
    apply card_le_card
    intro z hz
    obtain ⟨A,hA,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    exact (mem_inter.mp hz).1
  rw [card_biUnion hd] at hu
  have hcost : (U.card:ℝ) ≤ D := by
    apply (mul_le_mul_iff_left₀ hb).mp
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
    rw [Nat.cast_sum] at hu'
    simp only [id_eq] at hu'
    have he : ∑ _A ∈ U, b ≤ ∑ A ∈ U, 4*(A.card:ℝ) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact h x hx
    rw [sum_const,nsmul_eq_mul,← mul_sum] at he
    linarith only [he,hu',hsize]
  have hex (A : ↥U) : ∃ y, T y = A.val := by
    obtain ⟨y,_,hy⟩ := mem_image.mp A.property
    exact ⟨y,hy⟩
  choose g hg using hex
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  refine ⟨U.card,hcost,g ∘ e,fun y hy => ?_⟩
  let A : ↥U := ⟨T y,mem_image_of_mem T hy⟩
  obtain ⟨j,hj⟩ := e.surjective A
  have hh : T (g A) = T y := hg A
  have hy' : b ≤ 4*((T y).card:ℝ) := h y hy
  have ht : 0 < (T y).card := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hy',hb])
  obtain ⟨z,hz⟩ := card_pos.mp ht
  have hz' : z ∈ T (g A) := hh.symm ▸ hz
  refine ⟨j,?_⟩
  rw [Function.comp_apply,hj]
  exact E.trans ((mem_cls _ _ _).mp (mem_inter.mp hz').2)
    (E.symm ((mem_cls _ _ _).mp (mem_inter.mp hz).2))
theorem extract (X : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4*(X.card:ℝ) ≤ D*b) (p : V → V → ℝ)
    (hp : ∀ x ∈ X, ∀ y, p x y ≠ 0 → y ∈ X ∧ E.r x y)
    (hs : ∑ x ∈ X, score b (p x) ≤ (X.card:ℝ)/200) :
    ∃ k : ℕ, (k:ℝ) ≤ D ∧ ∃ (r : Fin k → V) (Y : Finset V),
      99*X.card ≤ 100*Y.card ∧ ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  let Y := X.filter fun x => score b (p x) < 1/2
  have h (x) (hx : x ∈ Y) : b ≤ 4*((X ∩ cls E x).card:ℝ) := by
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact large_support b hb _ _ hl fun y hy =>
      mem_inter.mpr ⟨(hp x hx y hy).1,(mem_cls _ _ _).mpr (hp x hx y hy).2⟩
  obtain ⟨k,hk,r,hr⟩ := representatives X Y E b D hb hsize h
  refine ⟨k,hk,r,Y,?_,hr⟩
  have hY : Y ⊆ X := filter_subset _ _
  have hy (x) (hx : x ∈ X \ Y) : 1/2 ≤ score b (p x) :=
    le_of_not_gt fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
  have hc := ((sum_le_sum hy).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun x _ _ => score_nn b hb (p x)))).trans hs
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hY,Nat.cast_sub (card_le_card hY)] at hc
  exact_mod_cast (show 99*(X.card:ℝ) ≤ 100*(Y.card:ℝ) by linarith only [hc])
end
end Hexagon.Route
end
section
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
structure Trace (V : Type) [Fintype V] [DecidableEq V] where
  seen : Finset V
  test : Perm V → ℝ
  nn : ∀ g, 0 ≤ test g
  le : ∀ g, test g ≤ 1
  loc : localOn seen test
  inv : ∀ t : Perm V, (∀ x ∈ seen, t x = x) → ∀ g, test (t*g*t⁻¹) = test g
namespace Trace
def nil (V : Type) [Fintype V] [DecidableEq V] : Trace V where
  seen := ∅
  test _ := 1
  nn _ := zero_le_one
  le _ := le_rfl
  loc _ _ _ := rfl
  inv _ _ _ := rfl
def both (A B : Trace V) : Trace V where
  seen := A.seen ∪ B.seen
  test g := A.test g * B.test g
  nn g := mul_nonneg (A.nn g) (B.nn g)
  le g := (mul_le_of_le_one_right (A.nn g) (B.le g)).trans (A.le g)
  loc g h he := by
    dsimp only
    rw [A.loc g h (fun x hx => he x (mem_union_left _ hx)),
      B.loc g h (fun x hx => he x (mem_union_right _ hx))]
  inv t ht g := by
    rw [A.inv t (fun x hx => ht x (mem_union_left _ hx)),
      B.inv t (fun x hx => ht x (mem_union_right _ hx))]
def push (A : Trace V) (x y : V) : Trace V where
  seen := insert x (insert y A.seen)
  test g := if g x = y then A.test g else 0
  nn g := by split; exact A.nn g; exact le_rfl
  le g := by split; exact A.le g; exact zero_le_one
  loc g h he := by
    dsimp only
    rw [he _ (mem_insert_self _ _),A.loc g h
      (fun z hz => he z (mem_insert_of_mem (mem_insert_of_mem hz)))]
  inv t ht g := by
    have hx : t⁻¹ x = x := by
      have h := ht _ (mem_insert_self _ _)
      exact (show t⁻¹ x = t⁻¹ (t x) by rw [h]).trans (t.symm_apply_apply x)
    have hy := ht _ (mem_insert_of_mem (mem_insert_self y _))
    have he : (t*g*t⁻¹) x = y ↔ g x = y := by
      rw [Perm.mul_apply,Perm.mul_apply,hx]
      exact (show t (g x) = y ↔ t (g x) = t y by rw [hy]).trans t.injective.eq_iff
    rw [A.inv t (fun z hz => ht z (mem_insert_of_mem (mem_insert_of_mem hz)))]
    exact if_congr he rfl rfl
def val (A : Trace V) (p : Prob V) := p.E A.test
theorem pos (A : Trace V) (p : Prob V) : 0 ≤ A.val p :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (A.nn g)
theorem bound (A : Trace V) (p : Prob V) : A.val p ≤ 1 :=
  le_trans (sum_le_sum (fun g _ => mul_le_of_le_one_right (p.nonneg g) (A.le g))) p.total.le
theorem close (A : Trace V) (w : Witness S R P) (hs : A.seen.card ≤ width (Fintype.card V)) :
    |A.val w.κ - A.val w.ρ| ≤ error (Fintype.card V) :=
  w.approx A.seen hs A.test A.loc (fun g => by rw [abs_of_nonneg (A.nn g)]; exact A.le _)
theorem sum_out (A : Trace V) (p : Prob V) (x : V) :
    ∑ y, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by simp [push]
theorem sum_in (A : Trace V) (p : Prob V) (y : V) :
    ∑ x, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  change (∑ x, p.w g * (if g x = y then A.test g else 0)) = _
  rw [Equiv.sum_comp g (fun x => p.w g * (if x = y then A.test g else 0))]
  simp
theorem transport (A : Trace V) (w : Witness S R P) (t : Perm V)
    (ht : fixes P t) (ha : ∀ v ∈ A.seen, t v = v) (x y : V) :
    (A.push (t x) (t y)).val w.ρ = (A.push x y).val w.ρ := by
  unfold val Prob.E
  rw [← (MulAut.conj t).toEquiv.sum_comp
    (fun g => w.ρ.w g * (A.push (t x) (t y)).test g)]
  refine sum_congr rfl fun g _ => ?_
  change w.ρ.w (t*g*t⁻¹) * (if (t*g*t⁻¹) (t x) = t y then A.test (t*g*t⁻¹) else 0) =
    w.ρ.w g * (if g x = y then A.test g else 0)
  rw [w.symm t ht g,A.inv t ha g]
  simp
theorem outside_sum (A : Trace V) (p : Prob V) (hp : ∀ g, p.w g ≠ 0 → fixes P g)
    {x : V} (hx : x ∈ outside P) : ∑ y ∈ outside P, (A.push x y).val p = A.val p := by
  refine (sum_subset (subset_univ _) ?_).trans (A.sum_out p x)
  intro y _ hy
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : p.w g = 0
  · simp [hg]
  have he : g x ≠ y := by
    rintro rfl
    apply hy
    rw [mem_outside] at hx ⊢
    intro j
    rw [← hp g hg j]
    exact fun h => hx j (g.injective h)
  simp [push,he]
theorem swap_fixed {x y : V} (hx : x ∈ outside P) (hy : y ∈ outside P) :
    fixes P (swap x y) := by
  intro j
  exact swap_apply_of_ne_of_ne (fun h => mem_outside.mp hx j h.symm)
    (fun h => mem_outside.mp hy j h.symm)
theorem diag_eq (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hy : y ∈ outside P) (hx' : x ∉ A.seen) (hy' : y ∉ A.seen) :
    (A.push y y).val w.ρ = (A.push x x).val w.ρ := by
  have h := A.transport w _ (swap_fixed hx hy)
    (fun z hz => swap_apply_of_ne_of_ne (fun he => hx' (he ▸ hz)) (fun he => hy' (he ▸ hz))) x x
  simpa only [swap_apply_left] using h
theorem edge (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hne : x ≠ y) :
    ((outside P).card-(A.seen.card:ℝ)-1)*(A.push x y).val w.ρ ≤ A.val w.ρ := by
  let T := outside P \ insert y A.seen
  have hcard : (outside P).card ≤ T.card + (A.seen.card+1) := by
    have hc := card_le_card (show outside P ⊆ T ∪ insert y A.seen by
      intro v hv
      by_cases h : v ∈ insert y A.seen
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
    exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
  have he (z) (hz : z ∈ T) : (A.push z y).val w.ρ = (A.push x y).val w.ρ := by
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hne' : y ≠ z := fun he => hz' (he ▸ mem_insert_self _ _)
    have h := A.transport w _ (swap_fixed hx hz)
      (fun u hu => swap_apply_of_ne_of_ne (fun hu' => hx' (hu' ▸ hu))
        (fun hu' => hz' (mem_insert_of_mem (hu' ▸ hu)))) x y
    rwa [swap_apply_left,swap_apply_of_ne_of_ne hne.symm hne'] at h
  have hh := sum_congr rfl he
  rw [sum_const,nsmul_eq_mul] at hh
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => (A.push _ y).pos w.ρ)).trans_eq (A.sum_in w.ρ y))
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ ((A.push x y).pos w.ρ)
  have hc : ((outside P).card:ℝ) ≤ (T.card:ℝ)+(A.seen.card+1) := by exact_mod_cast hcard
  linarith only [hc]
end Trace
end
end Hexagon.Route
end
section
namespace Hexagon.Induct
open Equiv Real WordBall Diameter LowDegree Eleven Twelve Last
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}
theorem counts_of_input (h : Frame S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
    (hp : PrefixInput S W δ c₀) : Counts S W δ c₀ := by
  intro R hw ht hs T η k hf
  let n := Fintype.card V
  obtain ⟨P,hm,b,hb,H,hlen,hh,r,Y,hy,hcov⟩ := hp R hw ht hs hf
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n/log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hn',exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have hu : T ≤ exp (log n) := by
    rw [exp_log hn']
    exact Sixteen.exp_upper S R (by omega)
  have hkt : (k:ℝ) ≤ T :=
    (prefix_bounds hL hT hu (div_mul_cancel₀ _ hl.ne') rfl).2.2.1
  have hk : k ≤ (49*n+99)/100 := Nat.cast_le.mp
    (hkt.trans (cap h.symm (by omega) hs))
  have hc : OrbitCover S R P 100000 b := by
    refine ⟨H,hlen,hh,r,Y,?_,hcov⟩
    change 99*(n-k) ≤ 100*Y.card at hy
    change 49*n ≤ 100*Y.card
    omega
  refine ⟨_,b,hb,hm,?_⟩
  simpa only [Nat.cast_ofNat] using lemma_eleven h.symm hs (by omega) (by decide) hc
theorem gain_from_counts (h : Frame S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
    (hcnt : Counts S W δ c₀) : GainExp S W δ (coefficient c₀) := by
  intro R hw ht
  by_cases hs : Small S (12*R)
  · exact Or.inl hs
  right
  let n := Fintype.card V
  let T := exponent S R
  let x := log T/log n
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n/log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hp,exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have htp := (exp_pos _).trans_le hT
  have hlog := (threshold hL hT).1
  have hx : 0 < x := div_pos (by linarith only [hlog]) hl
  have hco (r : ℝ) (hr : coefficient c₀ ≤ r) :
      T*(1+coefficient c₀*x) ≤ T*(1+r*x) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hr hx.le) _) htp.le
  by_cases hf : ((ball S R).card:ℝ)^(1+c₀*(x/100000000)) ≤ (ball S (9*R)).card
  · refine (hco _ (min_le_left _ _)).trans ?_
    apply le_trans _ (Sixteen.exp_mono S h.large (show 9*R ≤ 19*R by omega))
    have hb : (0:ℝ) < (ball S R).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_mem S R⟩)
    have hg := log_le_log (rpow_pos_of_pos hb _) hf
    rw [log_rpow hb] at hg
    rw [show c₀/100000000*x = c₀*(x/100000000) by ring]
    conv_lhs => rw [mul_comm,show T = exponent S R from rfl,exponent,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hg hl.le
  · obtain ⟨M,b,hb,hm,hg⟩ := hcnt R hw ht hs (lt_of_not_ge hf)
    refine (hco _ (min_le_right _ _)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact centralizer_gain (by omega : 0 < n) hL hT (Sixteen.exp_upper S R hn)
      (show x*log n = log T from div_mul_cancel₀ _ hl.ne') rfl hb hm hg
end Hexagon.Induct
end
section
namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {S : Finset (Perm V)} {R : ℕ}
def prob {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : Prob V where
  w g := ∑ i, if f i = g then w i else 0
  nonneg _ := sum_nonneg fun i _ => by split; exact hn i; exact le_rfl
  total := by
    rw [sum_comm]
    simpa using ht
theorem prob_mem {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (g : Perm V) (hg : (prob w f hn ht).w g ≠ 0) :
    ∃ i, w i ≠ 0 ∧ f i = g := by
  by_contra! h
  apply hg
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · simp [h i hi]
abbrev Draw (S : Finset (Perm V)) (R m : ℕ) := Tuple V m × ↥(ball S R) × ↥(ball S R)
def qmass (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) : ℝ :=
  let u := RestrictionCount.weight S R Q
  u x.1 x.2.1 * u x.1 x.2.2 / (∑ k, u x.1 k)
def quotient (x : Draw S R m) : Perm V := x.2.2.val⁻¹*x.2.1.val
theorem qmass_nn (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) :
    0 ≤ qmass S R Q x := by
  have h (b) : 0 ≤ RestrictionCount.weight S R Q x.1 b := by
    rw [RestrictionCount.weight_eq]
    split <;> positivity
  exact div_nonneg (mul_nonneg (h _) (h _)) (sum_nonneg fun _ _ => h _)
theorem qmass_total (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    ∑ x, qmass S R Q x = 1 := by
  simp only [Fintype.sum_prod_type,qmass,ClassField.class_mass]
  rw [sum_comm]
  simp only [RestrictionCount.weight,BallMixing.weights,sum_ite_eq,mem_univ,↓reduceIte,uniformWeight_sum]
def kernel (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) : Prob V :=
  prob (qmass S R Q) quotient (qmass_nn S R Q) (qmass_total S R Q)
theorem kernel_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (Q : Layer V m) (g : Perm V)
    (hg : (kernel S R Q).w g ≠ 0) :
    g ∈ ball S (2*R) ∧ ∀ v ∈ Q.val, g v = v := by
  obtain ⟨⟨l,b,c⟩,hp,rfl⟩ := prob_mem _ _ (qmass_nn S R Q) (qmass_total S R Q) g hg
  have hb : images S R m Q b = l := by
    by_contra h
    simp [qmass,RestrictionCount.weight,BallMixing.weights,h] at hp
  have hc : images S R m Q c = l := by
    by_contra h
    simp [qmass,RestrictionCount.weight,BallMixing.weights,h] at hp
  refine ⟨quotient_mem hs b.property c.property,fun v hv => ?_⟩
  have he : b.val v = c.val v := agree S R m Q b c (hb.trans hc.symm) v hv
  change c.val⁻¹ (b.val v) = v
  rw [he]
  exact c.val.symm_apply_apply v
theorem kernel_one (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    (kernel S R Q).w 1 = RestrictionCount.diag S R Q := by
  change (∑ x : Draw S R m, if quotient x = 1 then qmass S R Q x else 0) = _
  simp only [Fintype.sum_prod_type,quotient,inv_mul_eq_one,Subtype.val_inj,
    sum_ite_eq',mem_univ,↓reduceIte]
  rfl
open MatrixTransfer
variable {i : ℕ}
def moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) : Prob V where
  w g := ∑ h : Perm V, ∑ Q : Layer V m, ClassWalk.coeff i m σ.w P h Q * (μ Q).w (h*g*h⁻¹)
  nonneg g := sum_nonneg fun h _ => sum_nonneg fun Q _ =>
    mul_nonneg (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q) ((μ Q).nonneg _)
  total := by
    rw [sum_comm]
    refine Eq.trans ?_ σ.total
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w P h]
    refine sum_congr rfl fun Q _ => ?_
    rw [← mul_sum]
    have ht : (∑ g, (μ Q).w (h*g*h⁻¹)) = 1 :=
      ((MulAut.conj h).toEquiv.sum_comp (μ Q).w).trans (μ Q).total
    rw [ht,mul_one]
theorem moved_E (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (f : Perm V → ℝ) :
    (moved hi hm μ σ P).E f = ∑ h : Perm V, ∑ Q : Layer V m,
      ClassWalk.coeff i m σ.w P h Q * (μ Q).E (fun g => f (h⁻¹*g*h)) := by
  unfold Prob.E moved
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← (MulAut.conj h).toEquiv.sum_comp (fun g => (μ Q).w g * f (h⁻¹*g*h)),mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change _ = _ * ((μ Q).w (h*g*h⁻¹) * f (h⁻¹*(h*g*h⁻¹)*h))
  simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
theorem moved_symm (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (P : Tuple V i) (t : Perm V) (ht : fixes P t) (g : Perm V) :
    (moved hi hm μ (Prob.unif V) P).w (t*g*t⁻¹) =
      (moved hi hm μ (Prob.unif V) P).w g := by
  let c := ClassWalk.coeff i m (Prob.unif V).w P
  have ht' (h : Perm V) : onLayer i (h*t) (index P) = onLayer i h (index P) := by
    apply Subtype.ext
    change (index P).val.map (h*t).toEmbedding = (index P).val.map h.toEmbedding
    rw [index_val]
    ext v
    simp only [mem_map,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,he⟩
      exact ⟨P j,⟨j,rfl⟩,show h (P j) = v by rw [← ht j]; exact he⟩
    · rintro ⟨_,⟨j,rfl⟩,he⟩
      exact ⟨P j,⟨j,rfl⟩,show h (t (P j)) = v by rw [ht j]; exact he⟩
  change _ = ∑ h, ∑ Q, c h Q * (μ Q).w (h*g*h⁻¹)
  rw [← Equiv.sum_comp (Equiv.mulRight t) (fun h => ∑ Q, c h Q * (μ Q).w (h*g*h⁻¹))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun Q _ => ?_
  change c h Q * (μ Q).w (h*(t*g*t⁻¹)*h⁻¹) = c (h*t) Q * (μ Q).w (h*t*g*(h*t)⁻¹)
  simp only [c,ClassWalk.coeff,ht',mul_inv_rev,mul_assoc,Prob.unif,uniformWeight]
theorem moved_mem (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (σ : Prob V) (P : Tuple V i)
    (g : Perm V) (hg : (moved hi hm (kernel S R) σ P).w g ≠ 0) :
    fixes P g ∧ (σ.Supported S R → g ∈ ball S (4*R)) := by
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨Q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨hc,hg'⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨ha,hfix⟩ := kernel_mem hs Q _ hg'
  have hσ : σ.w h ≠ 0 := by
    intro he
    simp [ClassWalk.coeff,he] at hc
  have hsub : (onLayer i h (index P)).val ⊆ Q.val := by
    by_contra he
    simp [ClassWalk.coeff,he] at hc
  constructor
  · intro j
    have hj : P j ∈ (index P).val := by rw [index_val]; exact mem_image_of_mem P (mem_univ j)
    have hx : h (P j) ∈ Q.val := hsub (mem_map.mpr ⟨P j,hj,rfl⟩)
    have he := hfix _ hx
    simpa using he
  · intro hp
    have hmem := hp h hσ
    have hx := WordBall.mul_mem (inv_mem hs hmem) (WordBall.mul_mem ha hmem)
    rw [show 4*R = R+(2*R+R) by omega]
    simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using hx
theorem moved_one (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (P : Tuple V i) (hn : 1 < Fintype.card V) :
    (moved hi hm (kernel S R) σ P).w 1 ≤ (Fintype.card V:ℝ)^((m:ℝ)-exponent S R) := by
  let b := (Fintype.card V:ℝ)^((m:ℝ)-exponent S R)
  refine le_trans ?_ (σ.E_const b).le
  refine sum_le_sum fun h _ => ?_
  rw [← ClassWalk.coeff_sum hi hm σ.w P h,sum_mul]
  refine sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
    (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q)
  rw [mul_one,mul_inv_cancel,kernel_one]
  exact RestrictionCount.power_bound S R Q hn
end
end Hexagon.Anchor
end
section
namespace Hexagon.Anchor
open Real Induct LayerNorm
noncomputable section
variable {L T : ℝ} {i m s D n : ℕ}
theorem long_log (hl : 0 < L) (ha : 100000 ≤ log L) : 10^16 ≤ L := calc
  _ ≤ (1000:ℝ)^6 := by norm_num
  _ ≤ exp 10000 ^ 6 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
  _ ≤ _ := by
    rw [← exp_nat_mul,← le_log_iff_exp_le hl,Nat.cast_ofNat]
    linarith only [ha]
theorem gap (hL : 10^16 ≤ L) (hT : L^3 ≤ T) (ht : 6 ≤ log T)
    (hm : m = ⌊T-1⌋₊) (hi : (i:ℝ) ≤ (1-(log T/L)/100000000/4)*T) :
    i ≤ m ∧ 0 < (m:ℝ) ∧ (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hb : 10^11*L ≤ T := by
    have hh : 10^11 ≤ L^2 := by nlinarith only [hL]
    linarith only [mul_le_mul_of_nonneg_right hh hl.le,hT]
  have hp : 0 < T := by linarith only [hb,hl]
  have h₁ : (m:ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hb,hL])
  have h₂ : T-1 < (m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have h₃ := mul_le_mul_of_nonneg_right hi hl.le
  have h₄ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').le hp.le
  have h₅ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').ge hp.le
  have he : (m:ℝ) ≤ 10^9*L*((m:ℝ)-i) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le hl.le,h₃,h₄,h₅,
      mul_le_mul_of_nonneg_right ht hp.le,hb,hl]
  have hm' : 0 < (m:ℝ) := by linarith only [h₂,hb,hL]
  have hi' : i ≤ m := Nat.cast_le.mp (sub_nonneg.mp
    (pos_of_mul_pos_right (hm'.trans_le he) (by positivity)).le)
  exact ⟨hi',hm',by rwa [Nat.cast_sub hi']⟩
theorem decay (hL : 10^16 ≤ L) (hs : (s:ℝ) ≤ 11*L) (hD : L^4 ≤ D)
    (hm : 0 < (m:ℝ)) (hi : (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ)) :
    2*s ≤ D ∧ (max (2*exp (-10*D)) (beta m i (D-2*s)))^2 ≤ exp (-10000*L^2) := by
  have hl : 0 < L := by linarith only [hL]
  have h1 : L^2 ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L) (by decide)
  have h2 : 10^16*L^3 ≤ D := by
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L^3),hD]
  have h3 : L ≤ L^2 := by nlinarith only [hL]
  have hd : 2*s ≤ D := by
    exact_mod_cast (show 2*(s:ℝ) ≤ D by linarith only [hs,h2,h1,h3,hl])
  refine ⟨hd,?_⟩
  rcases max_choice (2*exp (-10*D)) (beta m i (D-2*s)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10*D))^2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
        linarith only [h2,h1,h3,hL]
  rw [he,beta_sq]
  let a := ((D-2*s+1:ℕ):ℝ)
  have ha : 10000*10^9*L^3 ≤ a := by
    unfold a
    rw [Nat.cast_add,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [h2,h1,h3,hs,hl]
  have hstep : max (1-a/m) 0 ≤ exp (-(a/m)) :=
    max_le (by linarith only [add_one_le_exp (-(a/m))]) (exp_pos _).le
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg L),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (m-i))]
theorem costs (hn : 0 < (n:ℝ)) (hL : 10^16 ≤ log n) (hs : (s:ℝ) ≤ 11*log n)
    {a : ℝ} (hnn : 0 ≤ a) (ha : a ≤ exp (-10000*(log n)^2)) :
    ((n:ℝ)+1)*(a*((n:ℝ)^s)^2) ≤ error n*(error n^2)^2 ∧
    4*n*((n:ℝ)^s*error n^2) ≤ error n ∧ error n < 1 := by
  let L := log n
  change 10^16 ≤ L at hL
  change (s:ℝ) ≤ 11*L at hs
  change a ≤ exp (-10000*L^2) at ha
  have hl : 0 < L := by linarith only [hL]
  have h₂ : L ≤ L^2 := by nlinarith only [hL]
  have hb : (n:ℝ) = exp L := (exp_log hn).symm
  have hc : (n:ℝ)^s ≤ exp (11*L^2) := by
    rw [hb,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs hl.le]
  have h4 : 4*(n:ℝ) ≤ exp (2*L) := by
    rw [two_mul,exp_add,hb]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp L,hL]) (exp_pos _).le
  have hplus : (n:ℝ)+1 ≤ exp (2*L) := by linarith only [h4,hb,add_one_le_exp L,hL]
  change ((n:ℝ)+1)*(a*((n:ℝ)^s)^2) ≤ exp (-1000*L^2)*(exp (-1000*L^2)^2)^2 ∧
    4*n*((n:ℝ)^s*exp (-1000*L^2)^2) ≤ exp (-1000*L^2) ∧ exp (-1000*L^2) < 1
  refine ⟨?_,?_,exp_lt_one_iff.mpr (by nlinarith only [hl])⟩
  · have hh := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) (exp_pos _).le
    refine le_trans (mul_le_mul hplus hh (by positivity) (exp_pos _).le) ?_
    simp only [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₂,hl]
  · refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (exp_pos _).le).trans ?_
    simp only [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₂,hl]
end
end Hexagon.Anchor
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Anchor
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s i : ℕ} {S : Finset (Perm V)} {R : ℕ}
def matrix (μ : Layer V m → Prob V) (s d : ℕ) : Rows (Entry V m s) :=
  WithLp.toLp 2 (fun e => entry (μ e.1) d e.2.1 e.2.2)
theorem as_E (p : Prob V) (d : ℕ) (z t : Tuple V s) :
    entry p d z t = p.E
      (fun g => if onTuple s g z = t then if g.support.card = d then 1 else 0 else 0) := by
  unfold entry Prob.E
  refine sum_congr rfl fun g _ => ?_
  simp only [cut,mul_ite,mul_one,mul_zero]
theorem entry_moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (d : ℕ) (z t : Tuple V s) :
    entry (moved hi hm μ σ P) d z t = relabel i σ.w (matrix μ s d) (index P,z,t) := by
  rw [as_E,moved_E,relabel,walk_apply]
  refine sum_congr rfl fun h _ => ?_
  change _ = σ.w h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then
        entry (μ Q) d (onTuple s h z) (onTuple s h t) else 0)
  rw [← mul_assoc,mul_one_div,mul_sum]
  refine sum_congr rfl fun Q _ => ?_
  unfold ClassWalk.coeff
  split
  · rw [as_E]
    congr 1
    apply congrArg (μ Q).E
    funext g
    have hsize : (h⁻¹*g*h).support.card = g.support.card := by
      simpa only [inv_inv] using conjugate_size h⁻¹ g
    have he : onTuple s (h⁻¹*g*h) z = t ↔ onTuple s g (onTuple s h z) = onTuple s h t := by
      rw [← (onTuple s h).injective.eq_iff,← onTuple_mul,← mul_assoc,← mul_assoc,
        mul_inv_cancel,one_mul,onTuple_mul]
    rw [hsize,if_congr he rfl rfl]
  rw [zero_mul,mul_zero]
theorem pair (P : Tuple V i) (p q : Prob V) (hp : p.w 1 ≤ 1/2)
    (hn : 1 < Fintype.card V) (hs : width (Fintype.card V) ≤ Fintype.card V)
    (hp' : ∀ g, p.w g ≠ 0 → fixes P g ∧ g ∈ ball S (4*R))
    (hq' : ∀ g, q.w g ≠ 0 → fixes P g)
    (hsym : ∀ t, fixes P t → ∀ g, q.w (t*g*t⁻¹) = q.w g)
    (hns : ¬ Small S (12*R))
    (hnum : let n := Fintype.card V
            4*n*((n:ℝ)^width n*error n^2) ≤ error n ∧ error n < 1)
    (he : ∀ d ≤ Fintype.card V, ∀ z t : Tuple V (width (Fintype.card V)),
      |entry p d z t - entry q d z t| ≤ error (Fintype.card V)^2) :
    Nonempty (Witness S R P) := by
  let n := Fintype.card V
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  let a := (n:ℝ)^width n*error n^2
  obtain ⟨d,hd,hdn,hweight⟩ := choose_weight p hn hp
  have hpos : 0 < weight p d := pos_of_mul_pos_right
    (show 0 < (n:ℝ)*weight p d by linarith only [hweight]) hn0.le
  have hc : |weight p d - weight q d| ≤ a := by
    simpa only [mul_one,weight] using test_compare hs (sq_nonneg _) (he d hdn) ∅
      (by simp) (fun _ => 1) (fun _ _ _ => rfl) (by simp)
  obtain ⟨h₁,h₂⟩ := hnum
  change 4*(n:ℝ)*a ≤ error n at h₁
  have hq : 0 < weight q d := by
    apply pos_of_mul_pos_right _ hn0.le
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hn0.le
    change 1/2 ≤ (n:ℝ)*weight p d at hweight
    linarith only [h,h₁,h₂,hweight]
  have hf : 2*a ≤ error n * weight p d := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    have h := mul_le_mul_of_nonneg_left hweight (show 0 ≤ error n from (exp_pos _).le)
    linarith only [h,h₁]
  have hm : 51*n < 100*d := by
    obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    by_cases he : g.support.card = d
    · have hb : p.w g ≠ 0 := by simpa [cut,he] using hg
      have hne : g ≠ 1 := by
        intro h
        rw [h] at he
        exact hd.ne ((Perm.card_support_eq_zero.mpr (rfl : (1:Perm V) = 1)).symm.trans he)
      by_contra! hle
      exact hns ⟨g,ball_mono (by omega : 4*R ≤ 12*R) (hp' g hb).2,hne,by rw [he]; exact hle⟩
    simp [cut,he] at hg
  refine ⟨⟨conditioned p d hpos,conditioned q d hq,d,hm,?_,?_,?_,?_,?_⟩⟩
  · exact fun g hg => (hp' g (conditioned_mem hg).1).2
  · exact fun g hg => ⟨(hp' g (conditioned_mem hg).1).1,(conditioned_mem hg).2⟩
  · exact fun g hg => ⟨hq' g (conditioned_mem hg).1,(conditioned_mem hg).2⟩
  · intro t ht g
    simp only [conditioned,cut,conjugate_size,hsym t ht g]
  · intro U hu f hf' hb
    exact condition_compare hpos hq hc hf f hb
      (test_compare hs (sq_nonneg _) (he d hdn) U hu f hf' hb)
end
end Hexagon.Anchor
end
section
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
abbrev Shade := Fin 50000
abbrev Colour := Bool × Shade
abbrev Board (V : Type) := Colour → Perm V
variable {V : Type} [Fintype V] [DecidableEq V]
structure Path (V : Type) [Fintype V] [DecidableEq V] where
  used : Finset V
  x : V
  phase : Bool
  seen : Colour → Trace V
namespace Path
def start (x : V) : Path V := ⟨{x},x,false,fun _ => Trace.nil V⟩
def next (B : Path V) (j : Shade) (y : V) : Path V :=
  let c := (B.phase,j)
  ⟨insert y B.used,y,!B.phase,
    fun k => if k = c then (B.seen c).push B.x y else B.seen k⟩
structure Ok (B : Path V) (X : Finset V) (L : ℝ) : Prop where
  mem : B.x ∈ B.used
  sub : B.used ⊆ X
  len : (B.used.card:ℝ) ≤ L
  small : ∀ c, (B.seen c).seen ⊆ B.used
  fresh : ∀ j, B.x ∉ (B.seen (B.phase,j)).seen
  uniq : ∀ a x, ∃ j₀ : Shade, ∀ j, x ∈ (B.seen (a,j)).seen → j = j₀
variable {X : Finset V} {L : ℝ} {B : Path V}
theorem initial {x : V} (hx : x ∈ X) {l : ℝ} (hl : 1 ≤ l) : (start x).Ok X l := by
  refine ⟨by simp [start],by simpa [start] using hx,by simpa [start] using hl,?_,?_,?_⟩
  · simp [start,Trace.nil]
  · simp [start,Trace.nil]
  · intro _ _
    exact ⟨0,by simp [start,Trace.nil]⟩
theorem Ok.next (h : B.Ok X L) (j : Shade) {y : V} (hy : y ∈ X \ B.used) :
    (B.next j y).Ok X (L+1) := by
  obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
  let c := (B.phase,j)
  refine ⟨mem_insert_self _ _,insert_subset hy h.sub,?_,?_,?_,?_⟩
  · change ((insert y B.used).card:ℝ) ≤ _
    rw [card_insert_of_notMem hny,Nat.cast_add,Nat.cast_one]
    exact add_le_add h.len le_rfl
  · intro k z hz
    by_cases hk : k = c
    · subst k
      change z ∈ (if c = c then (B.seen c).push B.x y else B.seen c).seen at hz
      rw [if_pos rfl] at hz
      obtain rfl|hz := mem_insert.mp hz
      · exact mem_insert_of_mem h.mem
      obtain rfl|hz := mem_insert.mp hz
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (h.small c hz)
    · change k ≠ (B.phase,j) at hk
      exact mem_insert_of_mem (h.small k (by simpa only [Path.next,if_neg hk] using hz))
  · intro k
    have he : (!B.phase,k) ≠ c := by simp [c]
    change (!B.phase,k) ≠ (B.phase,j) at he
    simpa only [Path.next,if_neg he] using
      (show y ∉ (B.seen (!B.phase,k)).seen from fun hh => hny (h.small _ hh))
  intro a z
  obtain ⟨t,ht⟩ := h.uniq a z
  by_cases he : z = B.x ∨ z = y
  · by_cases ha : a = B.phase
    · subst a
      refine ⟨j,fun k hk => ?_⟩
      by_contra hne
      have hc : (B.phase,k) ≠ c := by simp [c,hne]
      change (B.phase,k) ≠ (B.phase,j) at hc
      have hz : z ∈ (B.seen (B.phase,k)).seen := by simpa only [Path.next,if_neg hc] using hk
      rcases he with rfl|rfl
      · exact h.fresh k hz
      · exact hny (h.small _ hz)
    · refine ⟨t,fun k hk => ht k ?_⟩
      have hc : (a,k) ≠ c := by simp [c,ha]
      change (a,k) ≠ (B.phase,j) at hc
      simpa only [Path.next,if_neg hc] using hk
  · refine ⟨t,fun k hk => ht k ?_⟩
    simp only [Path.next] at hk
    split at hk
    · rename_i hc
      rw [hc]
      simpa [Trace.push,(not_or.mp he).1,(not_or.mp he).2] using hk
    · exact hk
def cell (A B : Path V) (c : Colour) := (A.seen c).both (B.seen c)
def dens (p : Prob V) (A B : Path V) (b : Board V) :=
  ∏ c, p.w (b c) * (A.cell B c).test (b c)
def mass (p : Prob V) (A B : Path V) := ∑ b, dens p A B b
theorem dens_nn (p : Prob V) (A B : Path V) (b : Board V) :
    0 ≤ dens p A B b :=
  prod_nonneg fun c _ => mul_nonneg (p.nonneg _) ((A.cell B c).nn _)
theorem mass_nn (p : Prob V) (A B : Path V) : 0 ≤ mass p A B :=
  sum_nonneg fun b _ => dens_nn p A B b
theorem mass_eq (p : Prob V) (A B : Path V) :
    mass p A B = ∏ c, (A.cell B c).val p :=
  (Fintype.prod_sum (κ := fun _ : Colour => Perm V)
    (fun c g => p.w g * (A.cell B c).test g)).symm
theorem mass_start (p : Prob V) (x : V) : mass p (start x) (start x) = 1 := by
  rw [mass_eq]
  simp [cell,start,Trace.val,Trace.nil,Trace.both,Prob.E_const]
theorem dens_next (p : Prob V) (A B : Path V) (j : Shade) (y : V) (b : Board V) :
    dens p A (B.next j y) b = if b (B.phase,j) B.x = y then dens p A B b else 0 := by
  let c := (B.phase,j)
  split
  · rename_i he
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k = c
    · subst k
      simp [cell,next,Trace.both,Trace.push,c,he]
    change k ≠ (B.phase,j) at hk
    simp only [cell,next,if_neg hk,Trace.both]
  · rename_i he
    apply prod_eq_zero (mem_univ c)
    simp [cell,next,c,Trace.both,Trace.push,he]
theorem dens_swap (p : Prob V) (A B : Path V) (b : Board V) :
    dens p A B b = dens p B A b := by
  refine prod_congr rfl fun k _ => ?_
  change _ * ((A.seen k).test _ * (B.seen k).test _) =
    _ * ((B.seen k).test _ * (A.seen k).test _)
  rw [mul_comm ((A.seen k).test _)]
theorem mass_next (p : Prob V) (A B : Path V) (j : Shade) :
    let c := (B.phase,j)
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ mass p A B = a*(A.cell B c).val p ∧
      ∀ y, mass p A (B.next j y) = a*((A.cell B c).push B.x y).val p := by
  intro c
  let a := ∏ k ∈ univ.erase c, (A.cell B k).val p
  refine ⟨a,prod_nonneg (fun k _ => (A.cell B k).pos _),?_,?_,?_⟩
  · exact prod_le_one (fun k _ => (A.cell B k).pos _) (fun k _ => (A.cell B k).bound _)
  · rw [mass_eq]
    exact (prod_erase_mul _ _ (mem_univ c)).symm
  intro y
  rw [mass_eq,← prod_erase_mul _ _ (mem_univ c)]
  refine congrArg₂ (fun a b : ℝ => a*b) ?_ ?_
  · refine prod_congr rfl fun k hk => ?_
    have h : k ≠ c := (mem_erase.mp hk).1
    change k ≠ (B.phase,j) at h
    simp only [cell,next,if_neg h]
  · unfold Trace.val Prob.E
    refine sum_congr rfl fun g _ => ?_
    simp [cell,next,c,Trace.push,Trace.both,mul_ite]
end Path
end
end Hexagon.Route
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def travel (X : Finset V) (a : ℝ) (b : Board V) (f : V → ℝ) : ℕ → Path V → ℝ
  | 0, B => f B.x
  | r+1, B => a * ∑ j : Shade, ∑ y ∈ X \ B.used,
      if b (B.phase,j) B.x = y then travel X a b f r (B.next j y) else 0
def run (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V)
    (r : ℕ) (f : Board V → V → ℝ) :=
  ∑ b, dens p A B b * travel X a b (f b) r B
def total (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V) :=
  travel X a b (fun _ => 1) r B
def row (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V) (v : V) :=
  travel X a b (fun z => if z = v then 1 else 0) r B
theorem run_succ (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V)
    (r : ℕ) (f : Board V → V → ℝ) :
    run p X a A B (r+1) f = a * ∑ j : Shade, ∑ y ∈ X \ B.used,
      run p X a A (B.next j y) r f := by
  unfold run
  simp only [travel,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  rw [dens_next]
  split <;> ring
theorem run_zero (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V) (f : V → ℝ) :
    run p X a A B 0 (fun _ => f) = mass p A B * f B.x := by
  simp only [run,travel,mass,sum_mul]
theorem travel_apply (X : Finset V) (a : ℝ) (b : Board V) (B : Path V)
    (r : ℕ) (f : V → ℝ) :
    travel X a b f r B = ∑ z, row X a b r B z * f z := by
  induction r generalizing B with
  | zero => simp [row,travel]
  | succ r ih =>
    simp only [row,travel,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : b (B.phase,j) B.x = y
    · simp only [he,↓reduceIte,← mul_sum]
      exact congrArg (a * ·) (ih _)
    · simp [he]
theorem row_sum (X : Finset V) (a : ℝ) (b : Board V) (B : Path V) (r : ℕ) :
    ∑ z, row X a b r B z = total X a b r B := by
  simpa only [total,mul_one] using
    (travel_apply X a b B r (fun _ => 1)).symm
theorem both (p : Prob V) (X : Finset V) (a l : ℝ) (A B : Path V) (r : ℕ) :
    run p X a A B 0 (fun b y => travel X a b (fun z => 1+if z=y then l else 0) r A) =
      run p X a B A r (fun _ z => 1+if z=B.x then l else 0) := by
  unfold run
  refine sum_congr rfl fun b _ => ?_
  simp only [travel,dens_swap p A B]
theorem paired (p : Prob V) (X : Finset V) (a l : ℝ) (B : Path V) (r : ℕ) :
    run p X a B B r (fun b y => travel X a b (fun z => 1+if z=y then l else 0) r B) =
      ∑ b, dens p B B b *
        ((total X a b r B)^2 + l * ∑ z, (row X a b r B z)^2) := by
  unfold run
  refine sum_congr rfl fun b _ => congrArg (fun z => dens p B B b*z) ?_
  let t := total X a b r B
  let f := row X a b r B
  have he (y) : travel X a b (fun z => 1+if z=y then l else 0) r B = t + f y*l := by
    rw [travel_apply]
    simp only [mul_add,mul_one,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
      mem_univ,↓reduceIte,row_sum]
    rfl
  rw [travel_apply]
  simp only [he,mul_add,sum_add_distrib,← sum_mul,row_sum]
  change t*t + (∑ z, f z * (f z*l)) = t^2 + l * ∑ z, (f z)^2
  rw [pow_two,mul_sum]
  exact congrArg (t*t + ·) (sum_congr rfl fun z _ => by ring)
end
end Hexagon.Route.Path
end
section
namespace Hexagon.Route
open Real Anchor
noncomputable section
structure Costs (n : ℕ) (N : ℝ) where
  L : ℝ
  r : ℕ
  u : ℝ
  bonus : ℝ
  toll : ℕ → ℝ
  log_eq : L = log n
  large : 10^16 ≤ L
  len : (r:ℝ)+1 ≤ 2*L
  size : 100*L ≤ N
  u_pos : 0 < u
  u_small : u ≤ 1/10^6
  charge : (r:ℝ)*u ≤ 1/10^6
  scaled : u*N = 100*L
  fine : ∀ j, 20*N*error n + 2*N*toll j ≤ u*toll (j+1)
  toll_nn : ∀ j, 0 ≤ toll j
  small : toll (2*r) ≤ 1/10^6
  start : 0 < bonus
  payment : u*bonus ≤ 1/10^6
  decay : bonus*(1/10)^r ≤ 1/10^6
  count : 4*N ≤ (log n)^2*bonus
variable {n : ℕ} {N : ℝ}
theorem costs (hn : 0 < (n:ℝ)) (hbig : 10^16 ≤ log n)
    (hN : (n:ℝ) ≤ 2*N) (hu : N ≤ n) : Nonempty (Costs n N) := by
  let L := log n
  change 10^16 ≤ L at hbig
  have hl : 0 < L := by linarith only [hbig]
  have hp : 0 < N := by linarith only [hn,hN]
  have hn' : 100 ≤ (n:ℝ) := by
    have h : L ≤ (n:ℝ)-1 := log_le_sub_one_of_pos hn
    linarith only [h,hbig]
  have hh : 10^14*L^2 ≤ N := by
    have hx : (L/4)^4 ≤ (n:ℝ) := calc
      _ ≤ exp (L/4)^4 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (L/4)]) _
      _ = _ := by rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(L/4) = log n by unfold L; push_cast; ring,exp_log hn]
    linarith only [hx,hN,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hbig 2) (sq_nonneg L),sq_nonneg L]
  have hsq : L ≤ L^2 := by nlinarith only [hbig]
  let r := ⌈L⌉₊
  let u := 100*L/N
  let v := N/(10^8*L)
  let t (j : ℕ) := ((n:ℝ)^3)^j * error n
  have hr : L ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ)+1 ≤ 2*L := by
    have h : (r:ℝ) < L+1 := Nat.ceil_lt_add_one hl.le
    linarith only [h,hbig]
  have he : u*N = 100*L := div_mul_cancel₀ _ hp.ne'
  have h0 : 0 < u := by unfold u; positivity
  have h1 : u ≤ 1/10^6 := (mul_le_mul_iff_left₀ hp).mp (by linarith only [hh,he,hsq,hl])
  have ht (j : ℕ) : error n ≤ t j := le_mul_of_one_le_left (exp_pos _).le
    (one_le_pow₀ (one_le_pow₀ (by linarith only [hn'] : 1 ≤ (n:ℝ))))
  have ht0 (j : ℕ) : 0 ≤ t j := (exp_pos _).le.trans (ht j)
  refine ⟨⟨L,r,u,v,t,rfl,hbig,hr',by linarith only [hh,hsq,hl],h0,h1,?_,he,?_,ht0,?_,
    by unfold v; positivity,?_,?_,?_⟩⟩
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_assoc,he]
    linarith only [hh,mul_le_mul_of_nonneg_right hr' hl.le,hl,sq_nonneg L]
  · intro j
    have hnu : 1 ≤ u*n := by linarith only [he,mul_le_mul_of_nonneg_left hu h0.le,hbig]
    have h2 : 22*N ≤ u*(n:ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_right hnu (by positivity : 0 ≤ (n:ℝ)^2),
        mul_le_mul_of_nonneg_right hn' hn.le,hu,hn]
    rw [show t (j+1) = (n:ℝ)^3*t j by unfold t; rw [pow_succ]; ring]
    linarith only [mul_le_mul_of_nonneg_right h2 (ht0 j),mul_le_mul_of_nonneg_left (ht j) hp.le]
  · have hx : t (2*r) = exp (L*3*(2*r)-1000*L^2) := by
      unfold t error
      rw [exp_sub,show L*3*(2*r) = ((↑(2*r:ℕ):ℝ))*((↑(3:ℕ):ℝ)*log n) by unfold L; push_cast; ring,
        exp_nat_mul,exp_nat_mul,exp_log hn,neg_mul,exp_neg,div_eq_mul_inv]
    rw [hx]
    let z := L*3*(2*r)-1000*L^2
    have hz : z ≤ -10^6 := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_right hr' hl.le,hsq,hbig]
    rw [show L*3*(2*r)-1000*L^2 = -(-z) by unfold z; ring,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hz,add_one_le_exp (-z)])
  · unfold v
    rw [← mul_div_assoc,he,div_le_iff₀ (by positivity)]
    linarith only [hl]
  · have hx : (1/10:ℝ)^r ≤ 1/(n:ℝ) := by
      calc
        _ ≤ exp (-1)^r := pow_le_pow_left₀ (by norm_num) (by
          rw [exp_neg,← one_div]
          exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_three])) _
        _ ≤ exp (-L) := by rw [← exp_nat_mul,exp_le_exp]; linarith only [hr]
        _ = _ := by rw [exp_neg,exp_log hn,one_div]
    have hv : v ≤ (n:ℝ)/10^6 :=
      (div_le_div_of_nonneg_left hp.le (by norm_num)
        (by linarith only [hbig] : (10:ℝ)^6 ≤ 10^8*L)).trans
        (div_le_div_of_nonneg_right hu (by norm_num))
    exact (mul_le_mul hv hx (by positivity) (by positivity)).trans_eq (by field_simp)
  · change 4*N ≤ L^2*(N/(10^8*L))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbig (mul_pos hp hl).le,mul_pos hp hl]
namespace Costs
variable (c : Costs n N)
def a (j : ℕ) : ℝ := 1 + 3*j*c.u + 3/10^6*(1 - (1/10)^j)
def b (j : ℕ) : ℝ := 1/10000 + c.bonus*(1/10)^j
def up (j : ℕ) : ℝ := 1 + 2*j*c.u
def down (j : ℕ) : ℝ := 1 - j*c.u
theorem power (j : ℕ) : 0 ≤ (1/10:ℝ)^j ∧ (1/10:ℝ)^j ≤ 1 :=
  ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
theorem pos (j : ℕ) : 1 ≤ c.a j ∧ 0 ≤ c.b j ∧ 0 ≤ c.up j := by
  have hu := c.u_pos
  have hv := c.start
  unfold a b up
  exact ⟨by linarith only [(power j).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hu.le],
    by positivity,by positivity⟩
theorem limits (j : ℕ) (hj : j ≤ c.r) :
    c.a j ≤ 1+1/100000 ∧ c.up j ≤ 1+1/100000 ∧ 1-1/100000 ≤ c.down j := by
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) c.u_pos.le).trans c.charge
  unfold a up down
  constructor
  · linarith only [h,(power j).1]
  constructor <;> linarith only [h]
theorem recurrence (j : ℕ) (hj : j ≤ c.r) :
    c.a j*(1+c.u) + c.b j*c.u ≤ c.a (j+1) ∧
    (c.a j+c.b j)*(2/50000) ≤ c.b (j+1) ∧
    (1+c.u)*c.up j ≤ c.up (j+1) ∧
    c.down (j+1) ≤ (1-c.u)*c.down j := by
  have hu := c.u_pos
  obtain ⟨ha,hb,_⟩ := c.limits j hj
  have hv := c.start
  have ht := (power j).1
  refine ⟨?_,?_,?_,?_⟩
  · have hx := mul_le_mul_of_nonneg_right ha hu.le
    have hy := mul_le_mul_of_nonneg_right c.payment ht
    have hz : c.a (j+1) = c.a j + 3*c.u + 27/10^7*(1/10)^j := by
      unfold a
      rw [Nat.cast_succ,pow_succ]
      ring
    rw [hz]
    unfold b
    linarith only [hx,hy,ht,hu]
  · unfold b
    rw [pow_succ]
    linarith only [ha,mul_nonneg hv.le ht]
  · have he : c.up (j+1) = c.up j + 2*c.u := by unfold up; rw [Nat.cast_succ]; ring
    linarith only [he,mul_le_mul_of_nonneg_left hb hu.le,hu]
  · unfold down
    rw [Nat.cast_succ]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg c.u)]
theorem combined : (c.a c.r + c.b c.r)*c.up c.r*(1+c.toll (2*c.r)) ≤ 1+1/1000 ∧
    1-1/1000 ≤ c.down c.r*(1-c.toll (2*c.r)) := by
  obtain ⟨ha,hb,hc⟩ := c.limits c.r le_rfl
  have hx : c.a c.r+c.b c.r ≤ 1+1/1000/2 := by unfold b; linarith only [ha,c.decay]
  have hy : 1+c.toll (2*c.r) ≤ 1+1/10^6 := by linarith only [c.small]
  have hz : 1-1/10^6 ≤ 1-c.toll (2*c.r) := by linarith only [c.small]
  have hp := (c.pos c.r).2.2
  have ht := c.toll_nn (2*c.r)
  constructor
  · exact (mul_le_mul (mul_le_mul hx hb hp (by norm_num)) hy (by positivity) (by norm_num)).trans
      (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hc hz (by norm_num) (by linarith only [hc]))
end Costs
end
end Hexagon.Route
end
section
namespace Hexagon.Anchor
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Induct Sixteen
noncomputable section
theorem seven : LemmaSeven := by
  intro V _ _ S n h R _ ht hr hns i hi
  let L := log n
  let T := exponent S R
  let D := mark n
  let s := width n
  let m := ⌊T-1⌋₊
  have hn : 1 < n := lt_of_lt_of_le (by decide) h.nine_le
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hbig := long_log hl h.logs
  have hs : (s:ℝ) ≤ 11*L :=
    (Nat.ceil_lt_add_one (show 0 ≤ 10*L by positivity)).le.trans (by linarith only [hL])
  obtain ⟨hlog,hpow⟩ := Last.threshold hL ht
  have h3 : L^3 ≤ T := (pow_le_pow_right₀
      (by linarith only [hL] : 1 ≤ L) (by decide : 3 ≤ 4)).trans hpow
  obtain ⟨him,hmp,hgap⟩ := gap hbig h3 hlog (rfl : m = ⌊T-1⌋₊) hi
  have hmt : (m:ℝ) ≤ T-1 := Nat.floor_le (by
    linarith only [h3,pow_le_pow_left₀ (by norm_num) hL 3])
  have hmn : m ≤ n := Nat.cast_le.mp
    ((hmt.trans (sub_le_self _ zero_le_one)).trans (exp_upper S R h.nine_le))
  have hdn : D ≤ n := (mark_bounds h).2.2.1
  obtain ⟨hsd,hdec⟩ := decay hbig hs (show L^4 ≤ (D:ℝ) from Nat.le_ceil _) hmp hgap
  obtain ⟨hcost,hcost'⟩ := costs hp hbig hs (by positivity) hdec
  obtain ⟨σ,hσ,hinv,hmix⟩ := hr
  let μ := (kernel S R : Layer V m → Prob V)
  let A := matrix μ s
  have ha (d : ℕ) (e : Entry V m s) : |A d e| ≤ 1 := entry_le (μ e.1) d e.2.1 e.2.2
  obtain ⟨G,hG,he⟩ := concentration him hmn hsd hdn σ hinv hmix A ha (error n)
    (error n^2) (pow_pos (exp_pos _) _) hcost
  refine ⟨G,hG,fun P hP => ?_⟩
  let p := moved him hmn μ σ P
  let q := moved him hmn μ (Prob.unif V) P
  have hp1 : p.w 1 ≤ 1/2 := by
    refine (moved_one (S:=S) (R:=R) him hmn σ P hn).trans ?_
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 ≤ (n:ℝ) := by linarith only [hn']
    have hx := rpow_le_rpow_of_exponent_le h₁ (show (m:ℝ)-T ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hx
    exact hx.trans (one_div_le_one_div_of_le (by norm_num) hn')
  refine pair P p q hp1 hn (by change s ≤ n; omega) ?_ ?_
    (moved_symm him hmn μ P) hns hcost' ?_
  · intro g hg
    have hx := moved_mem (R:=R) him hmn h.symm σ P g hg
    exact ⟨hx.1,hx.2 hσ⟩
  · exact fun g hg => (moved_mem (R:=R) him hmn h.symm (Prob.unif V) P g hg).1
  · intro d hd z t
    unfold p q
    rw [entry_moved,entry_moved]
    exact he P hP d hd z t
end
end Hexagon.Anchor
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
lemma telescope (F : ℕ → ℝ) (k : ℕ) :
    (∑ j : Fin k, (F (j.val+1) - F j.val)) = F k - F 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
def agree (X : Tuple V k) (i : ℕ) (g h : Perm V) : Prop :=
  ∀ j : Fin k, j.val < i → g (X j) = h (X j)
instance (X : Tuple V k) (i : ℕ) (g h : Perm V) : Decidable (agree X i g h) := by
  unfold agree
  infer_instance
def fiber (X : Tuple V k) (i : ℕ) (g : Perm V) :=
  univ.filter (agree X i g)
def mass (p : Prob V) (X : Tuple V k) (i : ℕ) (g : Perm V) :=
  ∑ h ∈ fiber X i g, p.w h
def guess (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V) (y : V) :=
  (∑ h ∈ fiber X j.val g, if h (X j) = y then p.w h else 0) / mass p X j.val g
def score (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V) :=
  log ((Fintype.card V:ℝ) * guess p X j g (g (X j)))
variable (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V)
lemma mass_nn (i : ℕ) : 0 ≤ mass p X i g := sum_nonneg fun h _ => p.nonneg h
lemma mass_pos (hg : 0 < p.w g) (i : ℕ) : 0 < mass p X i g := by
  refine hg.trans_le (single_le_sum (fun h _ => p.nonneg h) ?_)
  exact mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩
lemma guess_nn (y : V) : 0 ≤ guess p X j g y := by
  apply div_nonneg _ (mass_nn _ _ _ _)
  exact sum_nonneg fun h _ => by split; exact p.nonneg h; exact le_rfl
lemma guess_total : (∑ y, guess p X j g y) ≤ 1 := by
  unfold guess
  rw [← sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  exact div_self_le_one _
lemma guess_agree {h : Perm V} (hh : agree X j.val g h) :
    guess p X j g = guess p X j h := by
  have he : fiber X j.val g = fiber X j.val h := by
    ext a
    simp only [fiber,mem_filter,mem_univ,true_and]
    exact ⟨fun u i hi => (hh i hi).symm.trans (u i hi),
      fun u i hi => (hh i hi).trans (u i hi)⟩
  funext y
  unfold guess mass
  rw [he]
theorem guess_self :
    guess p X j g (g (X j)) = mass p X (j.val+1) g / mass p X j.val g := by
  have he : (fiber X j.val g).filter (fun h => h (X j) = g (X j)) = fiber X (j.val+1) g := by
    ext a
    simp only [fiber,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h,hj⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|ht
      · exact h i ht
      · rw [Fin.ext ht]; exact hj.symm
    · exact fun h => ⟨fun i hi => h i (by omega),(h j (by omega)).symm⟩
  rw [guess,← sum_filter,he]
  rfl
theorem sum_score (hn : 0 < (Fintype.card V:ℝ)) (hg : 0 < p.w g) :
    (∑ j : Fin k, score p X j g) =
      (k:ℝ)*log (Fintype.card V) + log (mass p X k g) := by
  have h0 : mass p X 0 g = 1 := by
    have ha : fiber X 0 g = univ := by ext h; simp [fiber,agree]
    rw [mass,ha,p.total]
  have he (i : Fin k) : score p X i g = log (Fintype.card V) +
      (log (mass p X (i.val+1) g) - log (mass p X i.val g)) := by
    have hp := mass_pos p X g hg
    rw [score,guess_self,log_mul hn.ne' (div_pos (hp _) (hp _)).ne',
      log_div (hp _).ne' (hp _).ne']
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    telescope (fun i => log (mass p X i g))]
  rw [h0,log_one,sub_zero]
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree Eleven WordBall BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k R : ℕ} {S : Finset (Perm V)} {p : Prob V}
theorem mass_full (p : Prob V) (X : Tuple V k) (g : Perm V) :
    mass p X k g = p.imageMass X (onTuple k g X) := by
  rw [mass,fiber,sum_filter,Prob.imageMass]
  refine sum_congr rfl fun h _ => ?_
  have he : agree X k g h ↔ onTuple k h X = onTuple k g X :=
    ⟨fun a => Function.Embedding.ext fun i => (a i i.isLt).symm,
      fun a i _ => (congrArg (fun f : Tuple V k => f i) a).symm⟩
  simp only [he]
lemma reciprocal_bound (hs : p.Supported S R) (X : Tuple V k) :
    (∑ g, p.w g / mass p X k g) ≤ ((imagesOf S R X).card:ℝ) := by
  have he := p.E_image X (fun y => 1 / p.imageMass X y)
  unfold Prob.E at he
  simp only [← mul_div_assoc,mul_one] at he
  simp_rw [mass_full]
  rw [he]
  let M := imagesOf S R X
  have hu (y : Tuple V k) : p.imageMass X y / p.imageMass X y ≤
      if y ∈ M then (1:ℝ) else 0 := by
    by_cases hy : p.imageMass X y = 0
    · rw [hy,zero_div]
      split <;> norm_num
    have hm : y ∈ M := by
      by_contra hw
      apply hy
      refine sum_eq_zero fun g _ => ?_
      split
      · rename_i h
        by_contra hg
        exact hw (mem_image.mpr ⟨g,hs g hg,h⟩)
      · rfl
    simp [hm, hy]
  refine (sum_le_sum (s := univ) fun y _ => hu y).trans_eq ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
lemma image_pos (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) :
    0 < ((imagesOf S R X).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_image.mpr ⟨1,WordBall.one_mem S R,rfl⟩⟩)
lemma scalar_score (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    w - w/b/a ≤ w * (log a + log b) := by
  have h := one_sub_inv_le_log_of_pos (mul_pos ha hb)
  rw [log_mul ha.ne' hb.ne'] at h
  exact le_trans (by simp only [div_eq_mul_inv,mul_inv_rev]; exact le_of_eq (by ring) :
    w - w/b/a ≤ w * (1-(a*b)⁻¹)) (mul_le_mul_of_nonneg_left h hw)
theorem image_entropy (hs : p.Supported S R) (X : Tuple V k) :
    0 ≤ ∑ g, p.w g * (log (imagesOf S R X).card + log (mass p X k g)) := by
  let a := ((imagesOf S R X).card:ℝ)
  have ha : 0 < a := image_pos _ _ _
  have hh (g : Perm V) : p.w g - p.w g / mass p X k g / a ≤
      p.w g * (log a + log (mass p X k g)) := by
    rcases (p.nonneg g).eq_or_lt with h|h
    · simp [← h]
    exact scalar_score _ _ _ ha (mass_pos p X g h k) h.le
  refine le_trans ?_ (sum_le_sum (s := univ) fun g _ => hh g)
  rw [sum_sub_distrib,p.total,← sum_div]
  exact sub_nonneg.mpr ((div_le_one ha).mpr (reciprocal_bound hs X))
def deficit (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) :=
  (k:ℝ)*log (Fintype.card V) - log (imagesOf S R X).card
theorem deficit_nn (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) : 0 ≤ deficit S R X := by
  have h : (imagesOf S R X).card ≤ (Fintype.card V)^k := by
    apply (card_le_univ _).trans
    rw [label_card]
    exact Nat.descFactorial_le_pow _ _
  have h' := log_le_log (image_pos S R X) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow] at h'
  exact sub_nonneg.mpr h'
theorem deficit_score (hn : 0 < (Fintype.card V:ℝ)) (hs : p.Supported S R)
    (X : Tuple V k) :
    deficit S R X ≤ ∑ j : Fin k, p.E (score p X j) := by
  let a := log (imagesOf S R X).card
  have ht (g : Perm V) : (∑ j : Fin k, p.w g * score p X j g) =
      p.w g * deficit S R X + p.w g * (a+log (mass p X k g)) := by
    rcases (p.nonneg g).eq_or_lt with h|h
    · simp [← h]
    rw [← mul_sum,sum_score p X g hn h]
    unfold a deficit
    ring
  unfold Prob.E
  rw [sum_comm]
  simp_rw [ht]
  rw [sum_add_distrib,← sum_mul,p.total,one_mul]
  exact le_add_of_nonneg_right (image_entropy hs X)
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset Equiv Law
noncomputable section
variable {I M J : Type} [Fintype I] [Fintype M] {w : I → ℝ} {budget : ℝ} {cost : I → M → ℝ}
theorem decode_count (carrier : Finset J) (code : I → M → J)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ∀ i, 0 < w i → ∀ m, code i m ∈ carrier)
    (hb : 0 < budget) (hn : ∀ i m, 0 ≤ cost i m)
    (ha : ∀ m, ∑ i, w i * cost i m ≤ budget/2)
    (hd : ∀ i m r, m ≠ r → code i m = code i r → 2*budget < cost i m + cost i r) :
    Fintype.card M ≤ 2 * carrier.card := by
  have h (i : I) : w i * ((Fintype.card M:ℝ)*budget) ≤
      w i * ((carrier.card:ℝ)*budget) + ∑ m, w i * cost i m := by
    rcases (hw i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hi.le
    let G := univ.filter (fun m => cost i m ≤ budget)
    have hc : G.card ≤ carrier.card := by
      refine card_le_card_of_injOn (code i) (fun m _ => hm i hi m) ?_
      intro m h₁ r h₂ he
      by_contra hne
      exact (hd i m r hne he).not_ge (by
        rw [two_mul]
        exact add_le_add (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
    have hk (m : M) : budget ≤ (if cost i m ≤ budget then budget else 0) + cost i m := by
      split
      · exact le_add_of_nonneg_right (hn i m)
      · rename_i he
        rw [zero_add]
        exact le_of_not_ge he
    have hu := sum_le_sum (s := univ) fun m _ => hk m
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hu
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb.le) le_rfl)
  have hj := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← sum_mul,← sum_mul,ht,one_mul,one_mul,sum_comm] at hj
  have hz := sum_le_sum (s := univ) fun m _ => ha m
  rw [sum_const,card_univ,nsmul_eq_mul] at hz
  have hf : (Fintype.card M:ℝ)*budget ≤ (2*carrier.card:ℝ)*budget := by
    linarith only [hj,hz]
  exact_mod_cast le_of_mul_le_mul_right hf hb
variable {V : Type} [Fintype V] [DecidableEq V] {b : ℕ} {p : Prob V}
theorem exp_draw (f : Fin b → Perm V → ℝ) (c t : ℝ)
    (h : ∀ i, p.E (fun g => exp (f i g)) ≤ exp t) :
    (∑ H, Fifteen.draw p H * exp (c + ∑ i, f i (H i))) ≤ exp (c+b*t) := by
  have he (H : Fin b → Perm V) : Fifteen.draw p H * exp (c+∑ i, f i (H i)) =
      exp c * ∏ i, (p.w (H i) * exp (f i (H i))) := by
    rw [exp_add,Real.exp_sum,prod_mul_distrib,Fifteen.draw]
    ring
  simp_rw [he]
  rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : Fin b => Perm V)
    (fun i g => p.w g * exp (f i g)),exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (prod_le_prod (s := univ) (fun i _ => sum_nonneg fun g _ =>
    mul_nonneg (p.nonneg g) (exp_pos _).le) (fun i _ => h i)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
lemma true_score {S : Perm V → ℝ} {a : ℝ}
    (hn : ∀ g, 0 ≤ S g) (hu : ∀ g, S g ≤ 1) (ha : a/3 ≤ p.E S) :
    p.E (fun g => exp (-S g)) ≤ exp (-a/10) := by
  have hs (g : Perm V) : exp (-S g) ≤ 1 - (1/2)*S g := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (S g))
      (by linarith only [hu g] : 0 ≤ 1-(1/2)*S g)
    nlinarith only [hn g,hu g,h]
  have he : p.E (fun g => exp (-S g)) ≤ p.E (fun g => 1 - (1/2)*S g) :=
    sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hs g) (p.nonneg g)
  rw [Prob.E_sub,Prob.E_const,Prob.E_mul] at he
  have hz : 0 ≤ p.E S := sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (hn g)
  linarith only [ha,he,hz,Real.add_one_le_exp (-a/10)]
lemma true_total {S : Fin b → Perm V → ℝ} {a : ℝ}
    (hs : 1000 ≤ b*a)
    (h : ∀ i, p.E (fun g => exp (-S i g)) ≤ exp (-a/10)) :
    (∑ H, Fifteen.draw p H * exp (5 - ∑ i, S i (H i))) ≤ 1/50 := by
  have he := exp_draw (fun i g => -S i g) 5 _ h
  simp only [sum_neg_distrib,← sub_eq_add_neg] at he
  refine he.trans ?_
  have ht : (50:ℝ) ≤ exp (-(5+b*(-a/10))) := by
    linarith only [hs,Real.add_one_le_exp (-(5+b*(-a/10)))]
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 50) ht)
lemma false_total {S : Fin b → Perm V → ℝ} {L n : ℝ}
    (hn : 0 < n) (hl : L = log n) (hL : 100 ≤ L) (hb : 100*(b:ℝ) ≤ L)
    (h : ∀ i, p.E (fun g => exp (L*S i g)) ≤ exp 100) :
    (∑ H, Fifteen.draw p H * exp (L*((∑ i, S i (H i))-5))) ≤ (1/50)/n := by
  have he := exp_draw (fun i g => L*S i g) (-(L*5)) _ h
  simp only [← mul_sum] at he
  have hh (H : Fin b → Perm V) : L*((∑ i, S i (H i))-5) =
      -(L*5)+L*∑ i, S i (H i) := by ring
  simp_rw [hh]
  refine he.trans ((le_div_iff₀ hn).mpr ?_)
  rw [show n = exp L by rw [hl,exp_log hn],← exp_add]
  have ht : (50:ℝ) ≤ exp (-(-(L*5)+b*100+L)) := by
    linarith only [hL,hb,Real.add_one_le_exp (-(-(L*5)+b*100+L))]
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 50) ht)
end
end HexPrefix
namespace HexPrefix
open Real Finset Equiv Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {C : Finset (Perm V)} {X : Finset V} {p : Prob V} {b : ℕ} {α : ℝ} {u : V → V → ℝ}
def stat (u : V → V → ℝ) (r x : V) (g : Perm V) :=
  if g x = x then (0:ℝ) else u r (g x)
def sample (u : V → V → ℝ) (a x : V) (c g : Perm V) :=
  stat u (c⁻¹ (g a)) x g
structure Tests (X : Finset V) (p : Prob V) (C : Finset (Perm V)) (u : V → V → ℝ) (α : ℝ) : Prop where
  outside : ∀ c ∈ C, ∀ y ∈ X, c y ∈ X
  true_bound : ∀ a ∈ X, ∀ c ∈ C, p.E (fun g => exp (-sample u a a c g)) ≤ exp (-α/10)
  false_bound : ∀ a ∈ X, ∀ x ∈ X, x ≠ a → ∀ c ∈ C,
    p.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ exp 100
abbrev Msg (C : Finset (Perm V)) (b : ℕ) := ↥C × (Fin b → ↥C)
def enc (H : Fin b → Perm V) (m : Msg C b) (i : Fin b) : Perm V :=
  (m.2 i).val⁻¹ * (H i * m.1.val)
def test (u : V → V → ℝ) (H z : Fin b → Perm V) (y x : V) :=
  ∑ i, stat u (z i y) x (H i)
def debit (X : Finset V) (s : V → ℝ) (a : V) :=
  exp (5-s a) + ∑ x ∈ X.erase a, exp (log (Fintype.card V)*(s x-5))
def chargeTable (X : Finset V) (u : V → V → ℝ) (H : Fin b → Perm V) (m : Msg C b) :=
  ∑ y ∈ X, debit X (test u H (enc H m) y) (m.1.val y)
lemma debit_nn (s : V → ℝ) (a : V) :
    0 ≤ debit X s a :=
  add_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)
lemma debit_pair (hL : 0 ≤ log (Fintype.card V)) (s : V → ℝ) (a d : V) (hd : d ∈ X)
    (hne : d ≠ a) : 1 ≤ debit X s a + debit X s d := by
  rcases le_total (s d) 5 with h|h
  · refine le_add_of_nonneg_of_le (debit_nn _ _) ?_
    exact (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => (exp_pos _).le))
  have H := Real.one_le_exp_iff.mpr (mul_nonneg hL (sub_nonneg.mpr h))
  refine le_add_of_le_of_nonneg ?_ (debit_nn _ _)
  exact H.trans ((single_le_sum (fun x _ => (exp_pos (log (Fintype.card V)*(s x-5))).le)
    (mem_erase.mpr ⟨hne,hd⟩)).trans (le_add_of_nonneg_left (exp_pos _).le))
lemma debit_mean (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100*(b:ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b*α)
    (m : Msg C b) (y : V) (hy : y ∈ X) :
    (∑ H, Fifteen.draw p H * debit X (test u H (enc H m) y) (m.1.val y)) ≤ 1/25 := by
  let a := m.1.val y
  let S (x : V) (i : Fin b) (g : Perm V) := sample u a x (m.2 i).val g
  have hx := h.outside _ m.1.property y hy
  have h₁ := true_total (p := p) (S := S a) ha fun i =>
    h.true_bound a hx _ (m.2 i).property
  have h₂ (x : V) (hxe : x ∈ X.erase a) := false_total (p := p) (S := S x) hn rfl hL hb
    (fun i => h.false_bound a hx x (mem_erase.mp hxe).2 (mem_erase.mp hxe).1 _ (m.2 i).property)
  unfold debit
  simp only [mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (s := univ) (t := X.erase (m.1.val y))]
  refine (add_le_add h₁ (sum_le_sum h₂)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (X.erase a))
  have hu := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/50)/(Fintype.card V:ℝ))
  rw [mul_div_cancel₀ _ hn.ne'] at hu
  linarith only [hu]
lemma total_mean (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100*(b:ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b*α) (m : Msg C b) :
    (∑ H, Fifteen.draw p H * chargeTable X u H m) ≤ (Fintype.card V:ℝ)/5/2 := by
  simp only [chargeTable,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun y hy => debit_mean h hn hL hb ha m y hy).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hn, Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X)]
omit [Fintype V] [DecidableEq V] in
lemma enc_equal (H : Fin b → Perm V) (m r : Msg C b)
    (he : enc H m = enc H r) (h : m.1.val = r.1.val) : m = r := by
  apply Prod.ext (Subtype.ext h)
  funext i
  apply Subtype.ext
  have hi := congrFun he i
  unfold enc at hi
  rw [h] at hi
  exact inv_injective (mul_right_cancel hi)
def apart (X : Finset V) (C : Finset (Perm V)) : Prop :=
  ∀ a ∈ C, ∀ c ∈ C, a ≠ c →
    2*((Fintype.card V:ℝ)/5) < ((X.filter (fun y => c y ≠ a y)).card:ℝ)
lemma total_gap (h : Tests X p C u α) (hL : 0 ≤ log (Fintype.card V))
    (hsep : apart X C) (H : Fin b → Perm V) (m r : Msg C b)
    (hne : m ≠ r) (he : enc H m = enc H r) :
    2*((Fintype.card V:ℝ)/5) < chargeTable X u H m + chargeTable X u H r := by
  refine (hsep _ m.1.property _ r.1.property (fun e => hne (enc_equal H m r he e))).trans_le ?_
  let A := X.filter (fun y => r.1.val y ≠ m.1.val y)
  rw [chargeTable,chargeTable,he,← sum_add_distrib]
  change (A.card:ℝ) ≤ _
  rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A ⊆ X from filter_subset _ X)
    (fun _ _ _ => add_nonneg (debit_nn _ _) (debit_nn _ _)))
  refine sum_le_sum fun y hy => ?_
  exact debit_pair hL _ _ _ (h.outside _ r.1.property y (mem_filter.mp hy).1)
    (mem_filter.mp hy).2
theorem code_bound (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100*(b:ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b*α)
    (hsep : apart X C) (B : Finset (Perm V))
    (hm : ∀ c ∈ C, ∀ d ∈ C, ∀ g : Perm V, p.w g ≠ 0 → c⁻¹ * (g * d) ∈ B) :
    C.card^(b+1) ≤ 2*B.card^b := by
  let Y := univ.image (fun z : Fin b → ↥B => fun i => (z i).val)
  have hc : Y.card ≤ B.card^b := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have hm' (H : Fin b → Perm V) (hH : 0 < Fifteen.draw p H) (m : Msg C b) :
      enc H m ∈ Y := by
    have he (i : Fin b) : p.w (H i) ≠ 0 := by
      intro e
      exact hH.ne' (prod_eq_zero (mem_univ i) e)
    exact mem_image.mpr ⟨fun i => ⟨enc H m i,hm _ (m.2 i).property _ m.1.property _ (he i)⟩,
      mem_univ _,rfl⟩
  have ht := decode_count Y (enc (C:=C) (b:=b)) (Fifteen.draw_nn p)
    (Fifteen.draw_total p b) hm' (by positivity : 0 < (Fintype.card V:ℝ)/5)
    (fun H m => sum_nonneg fun y _ => debit_nn (X:=X) (test u H (enc H m) y) (m.1.val y))
    (total_mean h hn hL hb ha) (total_gap h (by linarith only [hL]) hsep)
  change Fintype.card (↥C × (Fin b → ↥C)) ≤ 2*Y.card at ht
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    mul_comm C.card,← pow_succ] at ht
  exact ht.trans (Nat.mul_le_mul_left _ hc)
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset
noncomputable section
variable {X Y I : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Fintype I] {n : ℝ} {p : X → ℝ} {R : X → Y → ℝ}
def mix (p : X → ℝ) (R : X → Y → ℝ) (y : Y) := ∑ x, p x * R x y
def collision (n : ℝ) (f g : Y → ℝ) := n * ∑ y, f y * g y
lemma column_charge (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (hr : ∀ x y, 0 ≤ R x y) (hr' : ∀ x y, R x y ≤ 1) (x : X) :
    (∑ y, p x * R x y * excess n (mix p R y)) ≤
      phi n (p x) * loss n (R x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (R x) (R z) := by
  let f := fun y => ∑ z ∈ univ.erase x, p z * R z y
  have h (y : Y) : mix p R y = p x * R x y + f y :=
    (add_sum_erase _ (fun z => p z * R z y) (mem_univ x)).symm
  have hf (y : Y) : 0 ≤ f y := sum_nonneg fun z _ => mul_nonneg (hp z) (hr z y)
  calc
    _ ≤ ∑ y, (phi n (p x) * phi n (R x y) / log n + n*(p x*R x y)*f y) := by
      refine sum_le_sum fun y _ => ?_
      rw [h]
      exact charge hn (hp x) (hp' x) (hr x y) (hr' x y) (hf y)
    _ = _ := by
      rw [sum_add_distrib,← sum_div,← mul_sum,loss]
      congr 1
      unfold f collision
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
theorem product_loss (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (hr : ∀ x y, 0 ≤ R x y) (hr' : ∀ x y, R x y ≤ 1) :
    loss n (mix p R) ≤ ∑ x, (phi n (p x) * loss n (R x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (R x) (R z)) := by
  have h (y : Y) : phi n (mix p R y) = ∑ x, p x * R x y * excess n (mix p R y) := by
    rw [← sum_mul]; rfl
  rw [loss]
  simp_rw [h]
  rw [sum_comm]
  exact sum_le_sum fun x _ => column_charge hn hp hp' hr hr' x
variable {w : I → ℝ} {B : I → X → Y → ℝ} {a C : ℝ}
lemma column_mean (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hc : 0 ≤ C) (x : X)
    (ha : 0 < p x → (∑ i, w i * loss n (B i x)) ≤ a * log n)
    (hb : ∀ z, x ≠ z → 0 < p x → 0 < p z →
      (∑ i, w i * collision n (B i x) (B i z)) ≤ C) :
    (∑ i, w i * (phi n (p x) * loss n (B i x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (B i x) (B i z))) ≤
      phi n (p x) * a + p x * C := by
  rcases (hp x).eq_or_lt with hx|hx
  · simp [← hx,phi]
  have hL := log_pos hn
  simp only [mul_add,sum_add_distrib,mul_sum]
  refine add_le_add ?_ ?_
  · have h : (∑ i, w i * (phi n (p x) * loss n (B i x) / log n)) =
        phi n (p x) * (∑ i, w i * loss n (B i x)) / log n := by
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [h,div_le_iff₀ hL,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha hx) (mul_nonneg hx.le (excess_nonneg _ _))
  · rw [sum_comm]
    calc
      _ ≤ ∑ z ∈ univ.erase x, p x * p z * C := by
        refine sum_le_sum fun z hz => ?_
        rcases (hp z).eq_or_lt with h|h
        · simp [← h]
        simp_rw [mul_left_comm (w _) (p x*p z)]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hb z (mem_erase.mp hz).1.symm hx h)
          (mul_nonneg hx.le h.le)
      _ ≤ ∑ z, p x*p z*C := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun z _ _ => mul_nonneg (mul_nonneg hx.le (hp z)) hc)
      _ = _ := by rw [← sum_mul,← mul_sum,ht,mul_one]
theorem mean_product (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hB : ∀ i x y, 0 ≤ B i x y) (hB' : ∀ i x y, B i x y ≤ 1)
    (hc : 0 ≤ C)
    (ha : ∀ x, 0 < p x → (∑ i, w i * loss n (B i x)) ≤ a * log n)
    (hb : ∀ x z, x ≠ z → 0 < p x → 0 < p z →
      (∑ i, w i * collision n (B i x) (B i z)) ≤ C) :
    (∑ i, w i * loss n (mix p (B i))) ≤ loss n p * a + C := by
  have hu (x : X) : p x ≤ 1 := (single_le_sum (fun z _ => hp z) (mem_univ x)).trans_eq ht
  refine le_trans (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (product_loss hn hp hu (hB i) (hB' i)) (hw i))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun x _ => column_mean hn hp ht hc x (ha x) (hb x))).trans_eq
    (by rw [sum_add_distrib,← sum_mul,← sum_mul,ht,one_mul]; rfl)
end
end HexPrefix
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
lemma maps_out {g : Perm V} (h : fixes P g) {x : V} (hx : x ∈ outside P) :
    g x ∈ outside P := by
  refine mem_outside.mpr fun j he => mem_outside.mp hx j ?_
  exact g.injective (he.trans (h j).symm)
def point (p : Prob V) (x y : V) := p.E (fun g => if g x = y then 1 else 0)
def joint (p : Prob V) (a x t v : V) :=
  p.E (fun g => if g a = t ∧ g x = v then 1 else 0)
def moved (p : Prob V) (a : V) := p.E (fun g => if g a ≠ a then 1 else 0)
variable (p : Prob V)
lemma point_nn (x y : V) : 0 ≤ point p x y := by
  refine sum_nonneg fun g _ => mul_nonneg (p.nonneg g) ?_
  change (0:ℝ) ≤ if g x = y then 1 else 0
  split <;> norm_num
lemma joint_nn (a x t v : V) : 0 ≤ joint p a x t v := by
  refine sum_nonneg fun g _ => mul_nonneg (p.nonneg g) ?_
  change (0:ℝ) ≤ if g a = t ∧ g x = v then 1 else 0
  split <;> norm_num
lemma point_sum (x : V) (f : V → ℝ) :
    (∑ t, point p x t * f t) = p.E (fun g => f (g x)) := by
  simp only [point,Prob.E,sum_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
lemma point_one (x : V) : ∑ t, point p x t = 1 := by
  simpa only [mul_one,Prob.E_const] using point_sum p x (fun _ => 1)
lemma joint_sum (a x t : V) (U : Finset V) (f : V → ℝ) :
    (∑ v ∈ U, joint p a x t v * f v) =
    p.E (fun g => if g a = t then (if g x ∈ U then f (g x) else 0) else 0) := by
  simp only [joint,Prob.E,sum_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : g a = t
  · simp [h]
  · simp [h]
lemma joint_mass (a x t : V) (U : Finset V) :
    ∑ v ∈ U, joint p a x t v ≤ point p a t := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun v _ _ => joint_nn p a x t v)).trans_eq ?_
  simpa only [point,mem_univ,↓reduceIte,mul_one] using joint_sum p a x t univ (fun _ => 1)
variable (W : Witness S R P)
lemma conjugate_point (b : Perm V) (hb : fixes P b) (f : Perm V → ℝ) :
    W.ρ.E f = W.ρ.E (fun g => f (b*g*b⁻¹)) := by
  unfold Prob.E
  let e := (Equiv.mulLeft b).trans (Equiv.mulRight b⁻¹)
  refine (Equiv.sum_comp e (fun g => W.ρ.w g * f g)).symm.trans ?_
  exact sum_congr rfl fun g _ => congrArg (· * f (e g)) (W.symm b hb g)
lemma fix_swap {a b : V} (ha : a ∈ outside P) (hb : b ∈ outside P) :
    fixes P (swap a b) :=
  fun j => swap_apply_of_ne_of_ne (mem_outside.mp ha j).symm (mem_outside.mp hb j).symm
omit [Fintype V] [DecidableEq V] in
lemma swap_event {b : Perm V} {a x y z : V} (ha : b a = x) (hy : b y = z) (g : Perm V) :
    (b*g*b⁻¹) x = z ↔ g a = y := by
  rw [← ha,← hy,Perm.mul_apply,show b⁻¹ (b a) = a from b.symm_apply_apply a,Perm.mul_apply]
  exact b.injective.eq_iff
lemma moved_same {a b : V} (ha : a ∈ outside P) (hb : b ∈ outside P) :
    moved W.ρ a = moved W.ρ b := by
  rw [moved,moved,conjugate_point W (swap a b) (fix_swap ha hb)]
  have he : swap a b b = a := swap_apply_right _ _
  simp only [ne_eq,swap_event he he]
lemma point_same {a v r : V} (hv : v ∈ (outside P).erase a) (hr : r ∈ (outside P).erase a) :
    point W.ρ a v = point W.ρ a r := by
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  obtain ⟨hr',hr⟩ := mem_erase.mp hr
  rw [point,point,conjugate_point W (swap v r) (fix_swap hv hr)]
  have he : swap v r r = v := swap_apply_right _ _
  have ha : swap v r a = a := swap_apply_of_ne_of_ne hv'.symm hr'.symm
  simp only [swap_event ha he]
def away (X : Finset V) (a x t : V) := ((X.erase a).erase x).erase t
lemma joint_same {a x t v r : V} (hv : v ∈ away (outside P) a x t)
    (hr : r ∈ away (outside P) a x t) :
    joint W.ρ a x t v = joint W.ρ a x t r := by
  simp only [away,mem_erase] at hv hr
  rw [joint,joint,conjugate_point W (swap v r) (fix_swap hv.2.2.2 hr.2.2.2)]
  have he : swap v r r = v := swap_apply_right _ _
  have ha : swap v r a = a := swap_apply_of_ne_of_ne hv.2.2.1.symm hr.2.2.1.symm
  have hx : swap v r x = x := swap_apply_of_ne_of_ne hv.2.1.symm hr.2.1.symm
  have ht : swap v r t = t := swap_apply_of_ne_of_ne hv.1.symm hr.1.symm
  simp only [swap_event ha ht,swap_event hx he]
lemma rho_congr (f h : Perm V → ℝ) (he : ∀ g, fixes P g → g.support.card = W.d → f g = h g) :
    W.ρ.E f = W.ρ.E h := by
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : W.ρ.w g = 0
  · simp only [hg,zero_mul]
  rw [he g (W.model g hg).1 (W.model g hg).2]
theorem movement {a : V} (ha : a ∈ outside P) :
    ((outside P).card:ℝ) * moved W.ρ a = W.d := by
  calc
    _ = ∑ b ∈ outside P, moved W.ρ b := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun b hb => moved_same W ha hb
    _ = W.ρ.E (fun g => ∑ b ∈ outside P, if g b ≠ b then (1:ℝ) else 0) := by
      simp only [moved,Prob.E,mul_sum]
      rw [sum_comm]
    _ = W.ρ.E (fun _ => W.d) := by
      refine rho_congr W _ _ fun g hg hd => ?_
      have hs : (outside P).filter (fun b => g b ≠ b) = g.support := by
        ext b
        rw [mem_filter,Perm.mem_support]
        refine ⟨And.right,fun h => ⟨mem_outside.mpr ?_,h⟩⟩
        rintro j rfl
        exact h (hg j)
      rw [← sum_filter,hs,sum_const,hd,nsmul_eq_mul,mul_one]
    _ = _ := Prob.E_const _ _
lemma moved_sum {a : V} (ha : a ∈ outside P) :
    (∑ v ∈ (outside P).erase a, point W.ρ a v) = moved W.ρ a := by
  refine Eq.trans (b := W.ρ.E (fun g =>
    if g a ∈ (outside P).erase a then 1 else 0)) ?_ ?_
  · simp only [point,Prob.E,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => by rw [sum_ite_eq]
  · exact rho_congr W _ _ fun g hg _ => by simp only [mem_erase,maps_out hg ha,and_true]
lemma moved_rate {a v : V} (ha : a ∈ outside P) (hv : v ∈ (outside P).erase a) :
    (((outside P).erase a).card:ℝ) * point W.ρ a v = moved W.ρ a := by
  rw [← moved_sum W ha,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hr => point_same W hv hr
lemma point_upper {a v : V} (hv : v ∈ (outside P).erase a) :
    (((outside P).erase a).card:ℝ) * point W.ρ a v ≤ 1 := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_congr rfl (fun _ hr => point_same W hv hr)).le.trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => point_nn _ _ _)).trans_eq (point_one _ _)
lemma joint_upper {a x t v : V} (hv : v ∈ away (outside P) a x t) :
    ((away (outside P) a x t).card:ℝ) * joint W.ρ a x t v ≤ point W.ρ a t := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl (fun _ hr => joint_same W hv hr)).le.trans (joint_mass _ _ _ _ _)
lemma model_true {a : V} (ha : a ∈ outside P) (f : V → ℝ) :
    W.ρ.E (fun g => if g a = a then 0 else f (g a)) =
      ∑ v ∈ (outside P).erase a, point W.ρ a v * f v := by
  calc
    _ = W.ρ.E (fun g => if g a ∈ (outside P).erase a then f (g a) else 0) := by
      refine rho_congr W _ _ fun g hg _ => ?_
      simp only [mem_erase,maps_out hg ha,and_true,ite_not]
    _ = _ := by
      rw [← point_sum W.ρ a (fun v => if v ∈ (outside P).erase a then f v else 0)]
      simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
lemma model_false {a x : V} (f : V → V → ℝ) :
    W.ρ.E (fun g => if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0) =
      ∑ t, ∑ v ∈ away (outside P) a x t, joint W.ρ a x t v * f t v := by
  simp_rw [joint_sum]
  unfold Prob.E
  rw [sum_comm (s := univ) (t := univ) (f := fun t g =>
    W.ρ.w g * (if g a = t then (if g x ∈ away (outside P) a x t then f t (g x) else 0) else 0))]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
lemma model_upper {a x : V} {f : V → V → ℝ} (hn : 0 < (Fintype.card V:ℝ))
    (hX : Fintype.card V + 12 ≤ 3*(outside P).card)
    (hf : ∀ t v, 0 ≤ f t v)
    (hs : ∀ t, ∑ v ∈ outside P, f t v ≤ 2*Fintype.card V) :
    W.ρ.E (fun g => if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0) ≤ 6 := by
  rw [model_false]
  have hh (t : V) : (∑ v ∈ away (outside P) a x t, joint W.ρ a x t v * f t v) ≤
      point W.ρ a t * 6 := by
    let U := away (outside P) a x t
    have hu : Fintype.card V ≤ 3*U.card := by
      have he (Y : Finset V) (z : V) : Y.card ≤ (Y.erase z).card + 1 := by
        by_cases h : z ∈ Y
        · rw [card_erase_of_mem h]; omega
        rw [erase_eq_of_notMem h]; omega
      have h₁ := he (outside P) a
      have h₂ := he ((outside P).erase a) x
      have h₃ := he (((outside P).erase a).erase x) t
      unfold U away
      omega
    have hp := point_nn W.ρ a t
    have he (v : V) (hv : v ∈ U) :
        (Fintype.card V:ℝ) * (joint W.ρ a x t v * f t v) ≤ (3 * point W.ρ a t) * f t v := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hf t v)
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (Fintype.card V:ℝ) ≤ 3*U.card)
        (joint_nn _ _ _ _ _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (joint_upper W hv) (by norm_num)
    have hb : (∑ v ∈ U, f t v) ≤ 2*Fintype.card V :=
      (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans
        ((erase_subset _ _).trans (erase_subset _ _))) (fun _ _ _ => hf _ _)).trans (hs t)
    have hg := sum_le_sum he
    rw [← mul_sum,← mul_sum] at hg
    apply le_of_mul_le_mul_left _ hn
    exact hg.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  exact (sum_le_sum (s := univ) (fun t _ => hh t)).trans_eq
    (by rw [← sum_mul,point_one,one_mul])
end
end HexPrefix
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S C : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {α : ℝ} {u : V → V → ℝ}
structure Weights (P : Tuple V i) (C : Finset (Perm V)) (u : V → V → ℝ) (α : ℝ) : Prop where
  nn : ∀ r y, 0 ≤ u r y
  le : ∀ r y, u r y ≤ 1
  exp : ∀ r, ∑ y ∈ outside P, Real.exp (log (Fintype.card V)*u r y) ≤ 2*Fintype.card V
  mean : ∀ c ∈ C, α*(outside P).card ≤ ∑ v ∈ outside P, u (c⁻¹ v) v
variable (W : Witness S R P) (w : Weights P C u α) (hn : 0 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V)) (hX : Fintype.card V + 12 ≤ 3*(outside P).card) (hα : 20 ≤ α*(outside P).card)
omit [DecidableEq V] in
include hn hL in
lemma small_error : (Fintype.card V:ℝ) * error (Fintype.card V) ≤ 1 := by
  rw [error,← exp_log hn,log_exp,← exp_add,exp_le_one_iff]
  nlinarith only [hL]
omit [DecidableEq V] in
include hL in
lemma width_two : 2 ≤ width (Fintype.card V) := by
  exact_mod_cast (show (2:ℝ) ≤ (width (Fintype.card V):ℝ) from
    le_trans (by linarith only [hL]) (Nat.le_ceil _))
include w in
lemma sample_range (a x : V) (c g : Perm V) :
    0 ≤ sample u a x c g ∧ sample u a x c g ≤ 1 := by
  unfold sample stat
  split
  · norm_num
  exact ⟨w.nn _ _,w.le _ _⟩
include w in
lemma true_lower {a : V} (ha : a ∈ outside P) {c : Perm V} (hc : c ∈ C) :
    α*(outside P).card - 1 ≤ 2*(outside P).card * W.ρ.E (sample u a a c) := by
  let f (v : V) := u (c⁻¹ v) v
  let X := outside P
  have hXn : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,ha⟩)
  have hmv : 1/2 ≤ moved W.ρ a := by
    apply le_of_mul_le_mul_left _ hXn
    rw [movement W ha]
    have hm : 51*(Fintype.card V:ℝ) < 100*W.d := by exact_mod_cast W.many
    linarith only [hm,Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X),hXn]
  have hs : α*X.card - 1 ≤ ∑ v ∈ X.erase a, f v := by
    have he := add_sum_erase X f ha
    have hu : f a ≤ 1 := w.le _ _
    have hv : α*X.card ≤ ∑ v ∈ X, f v := w.mean c hc
    linarith only [he,hu,hv]
  change α*X.card - 1 ≤ 2*X.card * W.ρ.E (fun g => if g a = a then 0 else f (g a))
  rw [model_true W ha]
  have hb (v : V) (hv : v ∈ X.erase a) :
      f v ≤ 2*X.card*(point W.ρ a v * f v) := by
    have hu := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (erase_subset a X))) (point_nn W.ρ a v)
    have he := moved_rate W ha hv
    have h : 1 ≤ 2*X.card*point W.ρ a v := by
      unfold X at *
      linarith only [hmv,hu,he]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (w.nn _ _) h
  rw [mul_sum]
  exact hs.trans (sum_le_sum hb)
include w hn hL hα in
lemma true_expect {a : V} (ha : a ∈ outside P) {c : Perm V} (hc : c ∈ C) :
    W.κ.E (fun g => exp (-sample u a a c g)) ≤ exp (-α/10) := by
  have h := W.approx {a} (by rw [card_singleton]; exact le_trans (by decide) (width_two hL))
    (sample u a a c) (fun g h e => by unfold sample stat; rw [e a (mem_singleton_self _)])
    (fun g => by
      obtain ⟨hn,hu⟩ := sample_range w a a c g
      rw [abs_of_nonneg hn]
      exact hu)
  have ht := true_lower W w ha hc
  have hu := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h)
    (Nat.cast_nonneg (α:=ℝ) (outside P).card)
  have he := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (outside P)))
    (show 0 ≤ error (Fintype.card V) from (exp_pos _).le)).trans (small_error hn hL)
  apply true_score (fun g => (sample_range w a a c g).1) (fun g => (sample_range w a a c g).2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ⟨a,ha⟩))
  linarith only [hu,he,ht,hα]
include w hn hL hX in
lemma false_model {a x : V} (ha : a ∈ outside P) (hx : x ∈ outside P) (hne : x ≠ a)
    (c : Perm V) :
    W.ρ.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ 10 := by
  let n := (Fintype.card V:ℝ)
  let f (t v : V) := exp (log n * u (c⁻¹ t) v)
  let F (g : Perm V) := exp (log n * sample u a x c g)
  let H (g : Perm V) := if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0
  have hH (g : Perm V) : 0 ≤ H g := by unfold H; split; exact (exp_pos _).le; exact le_rfl
  have hF (g : Perm V) : F g ≤ n := by
    refine (exp_le_exp.mpr (mul_le_of_le_one_right
      (by unfold n; linarith only [hL] : 0 ≤ log n) (sample_range w a x c g).2)).trans_eq ?_
    exact exp_log hn
  have he (g : Perm V) (hg : fixes P g) :
      F g ≤ 1 + n*(if g x = a then 1 else 0) + H g := by
    by_cases ht : g x = a
    · simp only [ht,↓reduceIte,mul_one]
      linarith only [hF g,hH g]
    simp only [ht,↓reduceIte,mul_zero,add_zero]
    by_cases hv : g x = x
    · have : F g = 1 := by simp [F,sample,stat,hv]
      rw [this]
      exact le_add_of_nonneg_right (hH g)
    have hu : g x ∈ away (outside P) a x (g a) :=
      mem_erase.mpr ⟨g.injective.ne hne,
        mem_erase.mpr ⟨hv,mem_erase.mpr ⟨ht,maps_out hg hx⟩⟩⟩
    have : H g = F g := by simp [H,hu,F,sample,stat,hv,f]
    rw [this]
    exact le_add_of_nonneg_left zero_le_one
  have hr := model_upper W (a:=a) (x:=x) (f:=f) hn hX
    (fun _ _ => (exp_pos _).le) (fun t => w.exp (c⁻¹ t))
  have hp := point_upper W (a:=x) (v:=a) (mem_erase.mpr ⟨hne.symm,ha⟩)
  have hs : n ≤ 3*(((outside P).erase x).card:ℝ) := by
    unfold n
    exact_mod_cast (show Fintype.card V ≤ 3*((outside P).erase x).card by
      rw [card_erase_of_mem hx]; omega)
  have hg := mul_le_mul_of_nonneg_right hs (point_nn W.ρ x a)
  change W.ρ.E F ≤ 10
  calc
    _ ≤ W.ρ.E (fun g => 1 + n*(if g x = a then 1 else 0) + H g) := by
      refine sum_le_sum fun g _ => ?_
      by_cases hb : W.ρ.w g = 0
      · simp [hb]
      exact mul_le_mul_of_nonneg_left (he g (W.model g hb).1) (W.ρ.nonneg g)
    _ = 1 + n*point W.ρ x a + W.ρ.E H := by
      rw [point,← Prob.E_mul]
      simp only [Prob.E,mul_add,sum_add_distrib,mul_one,W.ρ.total]
    _ ≤ 10 := by
      change W.ρ.E H ≤ 6 at hr
      linarith only [hr,hp,hg]
include w hn hL hX in
lemma false_expect {a x : V} (ha : a ∈ outside P) (hx : x ∈ outside P) (hne : x ≠ a)
    (c : Perm V) :
    W.κ.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ exp 100 := by
  let n := (Fintype.card V:ℝ)
  let F (g : Perm V) := exp (log n * sample u a x c g)
  have he (g : Perm V) : F g ≤ n :=
    (exp_le_exp.mpr (mul_le_of_le_one_right
      (by unfold n; linarith only [hL] : 0 ≤ log n) (sample_range w a x c g).2)).trans_eq
      (exp_log hn)
  have hj : ({a,x} : Finset V).card ≤ width (Fintype.card V) := by
    apply le_trans _ (width_two hL)
    rw [card_insert_of_notMem (by simp [hne.symm]),card_singleton]
  have hh := W.approx {a,x} hj (fun g => n⁻¹*F g) (by
    intro g h e
    simp only [F,sample,stat,e a (by simp),e x (by simp)]) (by
      intro g
      have hpos : 0 < n := hn
      have hfg : 0 ≤ F g := (exp_pos _).le
      rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ hpos,mul_one]
      exact he g)
  rw [Prob.E_mul,Prob.E_mul,← mul_sub] at hh
  have hu := (inv_mul_le_iff₀ hn).mp (le_of_abs_le hh)
  change W.κ.E F ≤ exp 100
  have hl : W.ρ.E F ≤ 10 := false_model W w hn hL hX ha hx hne c
  linarith only [hl,hu,small_error hn hL, Real.add_one_le_exp 100]
open WordBall Hexagon BoundaryDecay
def fixball (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :=
  (ball S R).filter (fun g => onTuple i g P = P)
lemma mem_fixball {c : Perm V} :
    c ∈ fixball S R P ↔ c ∈ ball S R ∧ fixes P c := by
  rw [fixball,mem_filter]
  exact and_congr_right fun _ => ⟨fun h j => congrArg (fun X : Tuple V i => X j) h,
    fun h => Function.Embedding.ext h⟩
lemma apart_word (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hc : C ⊆ fixball S (2*R) P) : apart (outside P) C := by
  intro a ha c hcc hac
  obtain ⟨ha,haf⟩ := mem_fixball.mp (hc ha)
  obtain ⟨hcc,hcf⟩ := mem_fixball.mp (hc hcc)
  have hq : a⁻¹ * c ∈ ball S (12*R) :=
    ball_mono (by omega : 2*(2*R) ≤ 12*R) (quotient_mem hs hcc ha)
  have hn : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
  have hd : 51 * Fintype.card V < 100 * (a⁻¹ * c).support.card :=
    lt_of_not_ge fun h => hsmall ⟨_,hq,hn,h⟩
  have he : (a⁻¹ * c).support = (outside P).filter (fun y => c y ≠ a y) := by
    ext y
    have ht : (a⁻¹ * c) y = y ↔ c y = a y := a.symm_apply_eq
    rw [Perm.mem_support,mem_filter,ne_eq,ht]
    refine ⟨fun h => ⟨mem_outside.mpr ?_,h⟩,And.right⟩
    rintro j rfl
    exact h ((hcf j).trans (haf j).symm)
  rw [← he]
  have h : 51 * (Fintype.card V:ℝ) < 100 * (a⁻¹ * c).support.card := by exact_mod_cast hd
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
include W w hn hL hX hα in
theorem lemma_eight (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hc : C ⊆ fixball S (2*R) P) {b : ℕ} (hb : 100*(b:ℝ) ≤ log (Fintype.card V))
    (ha : 1000 ≤ b*α) :
    C.card^(b+1) ≤ 2*(fixball S (8*R) P).card^b := by
  have ht : Tests (outside P) W.κ C u α :=
    ⟨fun c h _ => maps_out (mem_fixball.mp (hc h)).2,
      fun _ h _ h' => true_expect W w hn hL hα h h',
      fun _ h _ h' hne c _ => false_expect W w hn hL hX h h' hne c⟩
  refine code_bound ht hn (by linarith only [hL]) hb ha (apart_word hs hsmall hc) _ ?_
  intro c h d hd g hg
  obtain ⟨h,hcf⟩ := mem_fixball.mp (hc h)
  obtain ⟨hd,hdf⟩ := mem_fixball.mp (hc hd)
  refine mem_fixball.mpr ⟨ball_mono (by omega : 2*R+(4*R+2*R) ≤ 8*R)
    (WordBall.mul_mem (WordBall.inv_mem hs h) (WordBall.mul_mem (W.supported g hg) hd)),?_⟩
  intro j
  change c.symm (g (d (P j))) = P j
  rw [hdf,(W.fixed g hg).1,c.symm_apply_eq]
  exact (hcf j).symm
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (p : Prob V) (q : Finset V) (g : Perm V)
def same (q : Finset V) (a b : Perm V) := ∀ x ∈ q, a x = b x
instance (q : Finset V) (a b : Perm V) : Decidable (same q a b) := by
  unfold same
  infer_instance
def part := ∑ b, if same q g b then p.w b else 0
lemma part_pos (hg : 0 < p.w g) : 0 < part p q g := by
  have H (b : Perm V) (_ : b ∈ (univ : Finset (Perm V))) :
      (0:ℝ) ≤ if same q g b then p.w b else 0 := by split; exact p.nonneg b; exact le_rfl
  have he : same q g g := fun _ _ => rfl
  exact lt_of_lt_of_le (by simpa only [he,↓reduceIte] using hg)
    (single_le_sum H (mem_univ g))
def fresh : Prob V where
  w b := if 0 < part p q g then
      (if same q g b then p.w b else 0) / part p q g
    else if b = g then 1 else 0
  nonneg b := by
    split
    · rename_i hp
      apply div_nonneg _ hp.le
      split; exact p.nonneg b; exact le_rfl
    · split <;> norm_num
  total := by
    by_cases h : 0 < part p q g
    · simp only [h,↓reduceIte,← sum_div]
      exact div_self h.ne'
    · simp [h]
lemma fresh_same (b : Perm V) (hb : (fresh p q g).w b ≠ 0) : same q g b := by
  by_contra h
  have hn : b ≠ g := fun e => h (by subst b; exact fun _ _ => rfl)
  simp [fresh,h,hn] at hb
theorem fresh_balance (b : Perm V) :
    p.w g * (fresh p q g).w b = p.w b * (fresh p q b).w g := by
  have hr : same q b g ↔ same q g b :=
    ⟨fun a x hx => (a x hx).symm,fun a x hx => (a x hx).symm⟩
  by_cases h : same q g b
  · have he : part p q g = part p q b := by
      have hi (u : Perm V) : same q g u ↔ same q b u :=
        ⟨fun a x hx => (h x hx).symm.trans (a x hx),fun a x hx => (h x hx).trans (a x hx)⟩
      simp only [part,hi]
    by_cases ht : 0 < part p q b
    · simp only [fresh,he,ht,h,hr,↓reduceIte]
      ring
    have hg := (p.nonneg g).eq_or_lt.resolve_right (fun e => ht (he ▸ part_pos p q g e))
    have hb := (p.nonneg b).eq_or_lt.resolve_right (fun e => ht (part_pos p q b e))
    simp [← hg,← hb]
  have h₁ : (fresh p q g).w b = 0 := by
    by_contra e; exact h (fresh_same p q g b e)
  have h₂ : (fresh p q b).w g = 0 := by
    by_contra e; exact h (hr.mp (fresh_same p q b g e))
  rw [h₁,h₂,mul_zero,mul_zero]
theorem resample (f : Perm V → ℝ) :
    p.E f = p.E (fun a => (fresh p q a).E f) := by
  unfold Prob.E
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm (f := fun a b => p.w a * (fresh p q a).w b * f b)]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ a, p.w b * (fresh p q b).w a * f b := by
      rw [← sum_mul,← mul_sum,Prob.total,mul_one]
    _ = _ := sum_congr rfl fun a _ => by rw [fresh_balance p q b a]
def row (x y : V) := ∑ b, if b x = y then (fresh p q g).w b else 0
lemma row_nn (x y : V) : 0 ≤ row p q g x y :=
  sum_nonneg fun b _ => by split; exact (fresh p q g).nonneg b; exact le_rfl
lemma row_one (x : V) : ∑ y, row p q g x y = 1 := by
  unfold row
  rw [sum_comm]
  simpa only [sum_ite_eq,mem_univ,↓reduceIte] using (fresh p q g).total
lemma row_le (x y : V) : row p q g x y ≤ 1 :=
  (single_le_sum (fun z _ => row_nn p q g x z) (mem_univ y)).trans_eq (row_one p q g x)
theorem row_sum (x : V) (f : V → ℝ) :
    (∑ y, row p q g x y * f y) = (fresh p q g).E (fun b => f (b x)) := by
  simp only [row,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  rfl
theorem row_outside {x y : V} (hx : x ∉ q) (hy : 0 < row p q g x y) :
    y ∉ q.image g := by
  rintro he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  have h : row p q g x (g u) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    split
    · rename_i hb
      by_contra hne
      exact hx ((b.injective (hb.trans (fresh_same p q g b hne u hu))) ▸ hu)
    · rfl
  exact hy.ne' h
end
end HexPrefix
end
section
namespace HexPrefix
open Finset Equiv Law LowDegree
noncomputable section
structure Extend (V : Type) [Fintype V] [DecidableEq V] where
  d : Finset V → Finset V → ℝ
  nn : ∀ y q, 0 ≤ d y q
  one : ∀ y, ∑ q, d y q = 1
  sub : ∀ y q, d y q ≠ 0 → y ⊆ q
abbrev Trial (V : Type) := Perm V × Finset V × Perm V
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (μ σ : Prob V) (D : Extend V)
lemma swap_E (f : Perm V → Perm V → ℝ) :
    μ.E (fun a => σ.E (f a)) = σ.E (fun b => μ.E (fun a => f a b)) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma congr_E (f g : Perm V → ℝ) (he : ∀ u, μ.w u ≠ 0 → f u = g u) :
    μ.E f = μ.E g := by
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : μ.w u = 0
  · simp only [hu,zero_mul]
  rw [he u hu]
def pre (X : Tuple V k) (j : Fin k) :=
  (univ.filter fun i : Fin k => i.val < j.val).image X
omit [Fintype V] in
lemma pre_mem (X : Tuple V k) (j i : Fin k) (h : i.val < j.val) : X i ∈ pre X j :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
omit [Fintype V] in
lemma pre_next (X : Tuple V k) (j : Fin k) : X j ∉ pre X j := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  obtain rfl := X.injective he
  exact lt_irrefl _ (mem_filter.mp hi).2
def draw (Y : Finset V) (t : Trial V) :=
  σ.w t.1 * (D.d (Y.image t.1) t.2.1 * μ.w t.2.2)
def trans (t : Trial V) (x y : V) := row μ t.2.1 t.2.2 (t.1 x) y
def output (b : Perm V) (t : Trial V) := t.2.2 * (t.1 * b)
lemma draw_sum (Y : Finset V) (f : Trial V → ℝ) :
    (∑ t, draw μ σ D Y t * f t) =
      σ.E (fun h => ∑ q, D.d (Y.image h) q * μ.E (fun a => f (h,q,a))) := by
  simp only [draw,Prob.E,Fintype.sum_prod_type,mul_sum,mul_assoc]
lemma draw_one (Y : Finset V) : ∑ t, draw μ σ D Y t = 1 := by
  simpa only [mul_one,Prob.E_const,D.one] using draw_sum μ σ D Y (fun _ => 1)
lemma mix_E (q s : Finset V) (a h b : Perm V) (x : V) (f : V → ℝ) :
    (∑ y, mix (row μ s b x) (trans μ (h,q,a)) y * f y) =
      (fresh μ s b).E (fun v => (fresh μ q a).E (fun u => f (u (h (v x))))) := by
  simp only [mix,trans,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,row_sum]
variable (X : Tuple V k) (j : Fin k) (F : Perm V → V → ℝ) (hf : ∀ a b, agree X j.val a b → F a = F b)
def term (X : Tuple V k) (j : Fin k) (F : Perm V → V → ℝ)
    (b : Perm V) (t : Trial V) :=
  ∑ y, mix (row μ (pre X j) b (X j)) (trans μ t) y * F (output b t) y
include hf in
lemma fixed_draw (b h : Perm V) (q : Finset V)
    (hq : ((pre X j).image b).image h ⊆ q) :
    μ.E (fun a => term μ X j F b (h,q,a)) =
    (fresh μ (pre X j) b).E
      (fun v => μ.E (fun u => F (u*(h*v)) ((u*(h*v)) (X j)))) := by
  let M := fresh μ (pre X j) b
  let A (v u : Perm V) := F (u*(h*v)) ((u*(h*v)) (X j))
  have he (a : Perm V) : term μ X j F b (h,q,a) =
      M.E (fun v => (fresh μ q a).E (A v)) := by
    unfold term
    rw [mix_E]
    apply congr_E
    intro v hv
    apply congr_E
    intro u hu
    have hg : agree X j.val (output b (h,q,a)) (u*(h*v)) := by
      intro i hi
      have hs := pre_mem X j i hi
      change a (h (b (X i))) = u (h (v (X i)))
      rw [← fresh_same μ (pre X j) b v hv (X i) hs]
      exact fresh_same μ q a u hu _ (hq (mem_image_of_mem h (mem_image_of_mem b hs)))
    rw [hf _ _ hg]
    rfl
  simp_rw [he]
  rw [swap_E μ M]
  exact congr_E M _ _ fun v _ => (resample μ q (A v)).symm
include hf in
theorem factor (b : Perm V) :
    (∑ t, draw μ σ D ((pre X j).image b) t * term μ X j F b t) =
    (fresh μ (pre X j) b).E
      (fun v => σ.E (fun h => μ.E (fun u => F (u*(h*v)) ((u*(h*v)) (X j))))) := by
  rw [draw_sum,swap_E (fresh μ (pre X j) b) σ]
  apply congr_E
  intro h _
  let Y := ((pre X j).image b).image h
  let r := (fresh μ (pre X j) b).E
    (fun v => μ.E (fun u => F (u*(h*v)) ((u*(h*v)) (X j))))
  refine Eq.trans (b := ∑ q, D.d Y q * r) (sum_congr rfl fun q _ => ?_) ?_
  · by_cases e : D.d Y q = 0
    · change D.d Y q * _ = _
      rw [e,zero_mul,zero_mul]
    exact congrArg (D.d Y q * ·) (fixed_draw μ X j F hf b h q (D.sub Y q e))
  · rw [← sum_mul,D.one,one_mul]
include hf in
theorem split_product :
    ((μ.thenP σ).thenP μ).E (fun u => F u (u (X j))) =
      μ.E (fun b => ∑ t, draw μ σ D ((pre X j).image b) t * term μ X j F b t) := by
  rw [Prob.E_thenP,Prob.E_thenP,resample μ (pre X j)]
  exact congr_E μ _ _ fun b _ => (factor μ σ D X j F hf b).symm
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset
noncomputable section
variable {η T L : ℝ} {k : ℕ}
def rate (η T : ℝ) (i : ℕ) := η*T / (100*(T-i))
lemma gap_length (hp : 0 < η) (ht : 0 < T) (hk : (k:ℝ) ≤ (1-η)*T) :
    0 < η*T ∧ η*T ≤ T-k :=
  ⟨mul_pos hp ht,by linarith only [hk]⟩
lemma rate_nn (hp : 0 < η) (ht : 0 < T) (hk : (k:ℝ) ≤ (1-η)*T) (i : Fin k) :
    0 ≤ rate η T i.val := by
  have hg := gap_length hp ht hk
  have hi : (i.val:ℝ) < k := by exact_mod_cast i.isLt
  have hh : 0 < T-i.val := by linarith only [hg.1,hg.2,hi]
  unfold rate
  positivity
lemma reciprocal (x : ℝ) (hx : 1 < x) :
    1/x^2 ≤ 1/(x-1) - 1/x := by
  have hp : 0 < x := zero_lt_one.trans hx
  have hm : 0 < x-1 := by linarith only [hx]
  field_simp
  linarith only [hx]
theorem sum_rate (hp : 0 < η) (ht : 0 < T) (hk : (k:ℝ) ≤ (1-η)*T) :
    (∑ i : Fin k, rate η T i.val ^ 2) ≤ η*T/10000 := by
  let F (i : ℕ) := 1/(T-i)
  have hg := gap_length hp ht hk
  have hs (i : Fin k) :
      rate η T i.val ^ 2 ≤ ((η*T)^2/10000) * (F (i.val+1) - F i.val) := by
    have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast (show i.val+1 ≤ k from i.isLt)
    have hh : 1 < T-i.val := by linarith only [hg.1,hg.2,hi]
    unfold F
    rw [Nat.cast_succ,← sub_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal _ hh) (by positivity))
    unfold rate
    have hx := zero_lt_one.trans hh
    exact le_of_eq (by field_simp; norm_num)
  refine (sum_le_sum (s := univ) fun i _ => hs i).trans ?_
  rw [← mul_sum,telescope F]
  have h0 : 0 ≤ F 0 := by simp [F,ht.le]
  have hh : F k - F 0 ≤ 1/(η*T) :=
    (sub_le_self _ h0).trans (one_div_le_one_div_of_le hg.1 hg.2)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (η*T)^2/10000)).trans_eq
    (by field_simp)
theorem sum_cost (hp : 0 < η) (ht : 0 < T) (hl : 0 < L) (hL : 100 ≤ η*L)
    (hk : (k:ℝ) ≤ (1-η)*T) (hk' : T/2 ≤ k) :
    (∑ i : Fin k, (6 + L * rate η T i.val ^ 2)) ≤ η*k*L/3 := by
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (sum_rate hp ht hk) hl.le,
    mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk' (mul_pos hp hl).le,Nat.cast_nonneg (α:=ℝ) k]
theorem log_threshold (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) : 10000000000 ≤ log T := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < log L := by linarith only [ha]
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < L/(10:ℝ)^12)
  rw [log_div hl.ne' (by norm_num),log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht)
  apply (le_div_iff₀ hp).mpr
  linarith only [ha,h₁,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
theorem parameters (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (hu : T ≤ exp L) (he : η = (log T/L)/100000000)
    (hk : k = ⌊(1-η)*T⌋₊) :
    0 < T ∧ 0 < η ∧ 100 ≤ η*L ∧ T/2 ≤ k ∧ (k:ℝ) ≤ (1-η)*T := by
  have hl : 0 < L := by linarith only [hL]
  have hp := (exp_pos _).trans_le ht
  have hlog := log_threshold hL ha ht
  have hlog' := (log_le_iff_le_exp hp).mpr hu
  have hη : 0 < η := by
    rw [he]
    have h : 0 < log T := by linarith only [hlog]
    positivity
  have hx : log T/L * L = log T := div_mul_cancel₀ _ hl.ne'
  have hx' := (div_le_one hl).mpr hlog'
  have hb := Hexagon.Last.prefix_bounds hL ht hu hx (hk.trans (by rw [he]))
  refine ⟨hp,hη,?_,hb.2.1,?_⟩
  · rw [he]; linarith only [hx,hlog]
  rw [hk]
  exact Nat.floor_le (mul_nonneg (by linarith only [he,hx']) hp.le)
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] {k : ℕ}
abbrev size (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  (Fintype.card (Tuple V k):ℝ)
omit [DecidableEq V] in
lemma loss_le {n : ℝ} {p : V → ℝ} (hn : 1 < n) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) : loss n p ≤ log n := by
  have hu (x : V) : p x ≤ 1 := (single_le_sum (fun z _ => hp z) (mem_univ x)).trans_eq ht
  refine (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (excess_le hn (hp x) (hu x)) (hp x)).trans_eq ?_
  rw [← sum_mul,ht,one_mul]
structure View (ν : Prob V) (j : Fin k) (a : ℝ)
    (I J : Type) [Fintype I] [Fintype J] where
  X : I → Tuple V k
  w : I → ℝ
  p : I → V → ℝ
  h : I → J → ℝ
  B : I → J → V → V → ℝ
  g : I → J → Perm V
  e : I → ℝ
  wn : ∀ i, 0 ≤ w i
  wt : ∑ i, w i = size V k
  pn : ∀ i x, 0 ≤ p i x
  pt : ∀ i, ∑ x, p i x = 1
  hn : ∀ i t, 0 ≤ h i t
  ht : ∀ i, ∑ t, h i t = 1
  bn : ∀ i t x y, 0 ≤ B i t x y
  bu : ∀ i t x y, B i t x y ≤ 1
  en : ∀ i, 0 ≤ e i
  et : ∑ i, w i * (e i * (log (Fintype.card V) + 1)) ≤ size V k
  input : ∑ i, w i * loss (Fintype.card V) (p i) ≤ size V k * (a*log (Fintype.card V))
  rows : ∀ i x, 0 < p i x →
    ∑ t, h i t * loss (Fintype.card V) (B i t x) ≤ (a + e i) * log (Fintype.card V)
  pair : ∀ i x z, x ≠ z → 0 < p i x → 0 < p i z →
    ∑ t, h i t * collision (Fintype.card V) (B i t x) (B i t z) ≤ 4 + e i
  split : ∀ f : Tuple V k → Perm V → V → ℝ,
    (∀ X u v, agree X j.val u v → f X u = f X v) →
    (∑ Y, ν.E (fun u => f Y u (u (Y j)))) =
      ∑ i, w i * ∑ t, h i t * ∑ y, mix (p i) (B i t) y * f (X i) (g i t) y
variable {ν : Prob V} {j : Fin k} {a : ℝ} (v : View ν j a I J) (hn : 1 < (Fintype.card V:ℝ))
include hn in
lemma predict (X : Tuple V k) (g : Perm V) {p : V → ℝ} (hp : ∀ y, 0 ≤ p y) :
    (∑ y, p y * log ((Fintype.card V:ℝ) * guess ν X j g y)) ≤
      loss (Fintype.card V) p + 1 := by
  refine (sum_le_sum (s := univ) fun y _ => score_le (zero_lt_one.trans hn)
    (hp y) (guess_nn ν X j g y)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (guess_total ν X j g)
include hn in
lemma conditional (i : I) :
    (∑ t, v.h i t * ∑ y, mix (v.p i) (v.B i t) y *
      log ((Fintype.card V:ℝ) * guess ν (v.X i) j (v.g i t) y)) ≤
    loss (Fintype.card V) (v.p i) * a + 5 + v.e i * (log (Fintype.card V)+1) := by
  have h (t : J) (y : V) : 0 ≤ mix (v.p i) (v.B i t) y :=
    sum_nonneg fun x _ => mul_nonneg (v.pn i x) (v.bn i t x y)
  refine (sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left
    (predict (ν:=ν) (j:=j) hn (v.X i) (v.g i t) (h t)) (v.hn i t)).trans ?_
  simp only [mul_add,mul_one,sum_add_distrib,v.ht]
  have hp := mean_product hn (v.pn i) (v.pt i) (v.hn i) (v.bn i) (v.bu i)
    (add_nonneg (by norm_num) (v.en i)) (v.rows i) (v.pair i)
  linarith only [hp,mul_le_mul_of_nonneg_right (loss_le hn (v.pn i) (v.pt i)) (v.en i)]
include hn v in
theorem view_score (ha : 0 ≤ a) :
    (∑ X, ν.E (score ν X j)) ≤ size V k * (6 + log (Fintype.card V)*a^2) := by
  let f (X : Tuple V k) (g : Perm V) (y : V) :=
    log ((Fintype.card V:ℝ) * guess ν X j g y)
  have hf (X : Tuple V k) (u b : Perm V) (h : agree X j.val u b) :
      f X u = f X b := by unfold f; rw [guess_agree ν X j u h]
  unfold score
  rw [v.split f hf]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (conditional v hn i) (v.wn i)).trans ?_
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,v.wt]
  have he := v.et
  simp only [← mul_assoc,← sum_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_right v.input ha]
end
end HexPrefix
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
structure Cut (σ ξ ν : Prob V) (E : Finset (Tuple V (k+1))) (ε : ℝ) : Prop where
  pos : 0 < E.card
  half : 2 * E.card ≤ Fintype.card (Tuple V (k+1))
  expands : Expands σ k
  close : Strong ξ 6
  separate : Separated ν
  drift : boundary σ E ≤ ε * E.card
  low : boundary ξ E ≤ ε * E.card
  high : boundary ν E ≤ ε * E.card
def Separation (A C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {j : ℕ},
    let n := Fintype.card X
    let L := log n
    10^16 ≤ n → 100000000 ≤ L → 100000 ≤ log L → 6 ≤ j → j < base n →
    ∀ (σ ξ ν : Prob X) (E : Finset (Tuple X (j+1))),
      Cut σ ξ ν E (1/price C L j) → ∃ g, exp (-A*L^2) ≤ ν.w g
end
end Hexagon.Start
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
def N (P : Tuple V i) : ℝ := (outside P).card
def scale (w : Witness S R P) := N P / w.d
theorem speed (w : Witness S R P) :
    0 < (w.d:ℝ) ∧ (w.d:ℝ) ≤ N P ∧ N P ≤ 2*(w.d:ℝ) ∧ 1 ≤ scale w ∧ scale w ≤ 2 := by
  have hm := w.many
  have hn : (outside P).card ≤ Fintype.card V := card_le_univ _
  have hd : 0 < (w.d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : N P ≤ 2*(w.d:ℝ) := by
    unfold N
    exact_mod_cast (show (outside P).card ≤ 2*w.d by omega)
  have hl : (w.d:ℝ) ≤ N P := by
    obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero (w.ρ.total.trans_ne one_ne_zero)
    obtain ⟨hfix,hsize⟩ := w.model g hg
    rw [← hsize]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    exact mem_outside.mpr (fun j he => Perm.mem_support.mp hx (by rw [he,hfix j]))
  exact ⟨hd,hl,hu,(one_le_div hd).mpr hl,(div_le_iff₀ hd).mpr hu⟩
namespace Trace
theorem diag_sum (A : Trace V) (w : Witness S R P) :
    ∑ z ∈ outside P, (A.push z z).val w.ρ = (N P - w.d)*A.val w.ρ := by
  unfold val Prob.E
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : w.ρ.w g = 0
  · simp [hg]
  obtain ⟨hfix,hsize⟩ := w.model g hg
  have hsub : g.support ⊆ outside P := by
    intro x hx
    apply mem_outside.mpr
    intro j he
    subst x
    exact Perm.mem_support.mp hx (hfix j)
  have hx : ((outside P).filter fun z => g z = z) = outside P \ g.support := by
    ext z
    simp
  have hle := card_le_card hsub
  simp only [push,mul_ite,mul_zero,← sum_filter,hx,sum_const,nsmul_eq_mul,
    card_sdiff_of_subset hsub,N]
  rw [Nat.cast_sub hle,hsize]
theorem diag_cost (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) :
    |N P*(A.push x x).val w.ρ - (N P - w.d)*A.val w.ρ| ≤
      A.seen.card*A.val w.ρ := by
  let f y := (A.push y y).val w.ρ
  have hle (y : V) : f y ≤ A.val w.ρ :=
    (single_le_sum (fun z _ => (A.push y z).pos w.ρ) (mem_univ y)).trans_eq (A.sum_out w.ρ y)
  have h (y) (hy : y ∈ outside P) :
      |f x - f y| ≤ if y ∈ A.seen then A.val w.ρ else 0 := by
    split
    · have hx0 : 0 ≤ f x := (A.push x x).pos _
      have hy0 : 0 ≤ f y := (A.push y y).pos _
      exact abs_le.mpr ⟨by linarith only [hx0,hle y],by linarith only [hy0,hle x]⟩
    · rename_i hne
      rw [show f y = f x from A.diag_eq w hx hy hx' hne,sub_self,abs_zero]
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at hb
  rw [← A.diag_sum w]
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ hv => (mem_filter.mp hv).2))) (A.pos _))
theorem push_close (A : Trace V) (w : Witness S R P) (hA : A.seen.card+2 ≤ width (Fintype.card V))
    (x y : V) :
    |(A.push x y).val w.κ - (A.push x y).val w.ρ| ≤ error (Fintype.card V) := by
  apply close
  exact (card_insert_le x _).trans ((Nat.succ_le_succ (card_insert_le y _)).trans hA)
def off (A : Trace V) (w : Witness S R P) (x : V) (U : Finset V) :=
  ∑ y ∈ U, (A.push x y).val w.κ
theorem small_set (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hA : A.seen.card+2 ≤ width (Fintype.card V))
    (hn : 2*((A.seen.card:ℝ)+1) ≤ N P) (U : Finset V) (hu : x ∉ U) :
    A.off w x U ≤ U.card * (2*A.val w.κ/N P + 2*error (Fintype.card V)) := by
  have hn' : 0 < N P := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) A.seen.card]
  have hh := (abs_le.mp (A.close w (by omega))).1
  refine le_trans ?_ (show (∑ _y ∈ U, (2*A.val w.κ/N P + 2*error (Fintype.card V))) =
      U.card * (2*A.val w.κ/N P + 2*error (Fintype.card V)) by rw [sum_const,nsmul_eq_mul]).le
  refine sum_le_sum fun y hy => ?_
  have hz := A.edge w hx hx' (fun he => hu (he.symm ▸ hy))
  have hpos := (A.push x y).pos w.ρ
  change (N P-(A.seen.card:ℝ)-1)*(A.push x y).val w.ρ ≤ A.val w.ρ at hz
  have hb : (A.push x y).val w.ρ ≤ 2*A.val w.κ/N P + error (Fintype.card V) := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hn']
    have he := mul_le_mul_of_nonneg_right hn (show 0 ≤ error (Fintype.card V) from (Real.exp_pos _).le)
    linarith only [hz,mul_le_mul_of_nonneg_right hn hpos,hh,he,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.seen.card)
        (show 0 ≤ error (Fintype.card V) from (Real.exp_pos _).le)]
  linarith only [hb,(abs_le.mp (A.push_close w hA x y)).2]
theorem move (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hA : A.seen.card+2 ≤ width (Fintype.card V))
    (hn : 2*((A.seen.card:ℝ)+1) ≤ N P) :
    |N P * (A.val w.κ - (A.push x x).val w.κ) - w.d*A.val w.κ| ≤
      A.seen.card*A.val w.κ + 3*N P*error (Fintype.card V) := by
  obtain ⟨hd,hlo,_⟩ := speed w
  obtain ⟨h₁,h₂⟩ := abs_le.mp (A.close w (by omega))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (A.push_close w hA x x)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (A.diag_cost w hx hx')
  have he : 0 ≤ error (Fintype.card V) := (Real.exp_pos _).le
  have hx1 : 0 ≤ N P - w.d := sub_nonneg.mpr hlo
  have hx2 : 0 ≤ N P := hd.le.trans hlo
  apply abs_le.mpr
  constructor <;> linarith only [h₅,h₆,mul_le_mul_of_nonneg_left h₁ hx1,
    mul_le_mul_of_nonneg_left h₂ hx1,mul_le_mul_of_nonneg_left h₃ hx2,
    mul_le_mul_of_nonneg_left h₄ hx2,mul_le_mul_of_nonneg_left h₁
      (Nat.cast_nonneg (α:=ℝ) A.seen.card), mul_le_mul_of_nonneg_right hn he,mul_nonneg hd.le he,he]
theorem pass (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen)
    (U : Finset V) (hu : x ∈ U) (hsub : U ⊆ outside P)
    {L u : ℝ} (hL : 10^16 ≤ L) (he : L = Real.log (Fintype.card V))
    (hn : 100*L ≤ N P) (hscale : u*N P = 100*L)
    (ha : (A.seen.card:ℝ) ≤ 4*L) (hU : (U.card:ℝ) ≤ 2*L) :
    let e := error (Fintype.card V)
    let Z := A.val w.κ
    |scale w*A.off w x (outside P \ U) - Z| ≤ u*Z + 20*N P*e ∧
    ∀ Y : Finset V, x ∉ Y → (Y.card:ℝ) ≤ 2*L → scale w*A.off w x Y ≤ u*Z + 20*N P*e := by
  intro e Z
  have hnn : 0 < N P := by linarith only [hL,hn]
  have hl : 0 < L := by linarith only [hL]
  have he' : 0 ≤ e := (Real.exp_pos _).le
  have hz : 0 ≤ Z := A.pos _
  have hne : 0 ≤ N P*e := mul_nonneg hnn.le he'
  obtain ⟨hd,_,_,hs,hs'⟩ := speed w
  have hw : A.seen.card+2 ≤ width (Fintype.card V) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Nat.cast_add,Nat.cast_ofNat,← he]
    linarith only [ha,hL]
  have hn' : 2*((A.seen.card:ℝ)+1) ≤ N P := by linarith only [hn,ha,hL]
  have hp : 0 ≤ scale w := zero_le_one.trans hs
  have hu' : 0 ≤ u := (pos_of_mul_pos_left (show 0 < u*N P by linarith only [hscale,hl]) hnn.le).le
  have hb (Y : Finset V) (hy : x ∉ Y) (hy' : (Y.card:ℝ) ≤ 2*L) :
      scale w*A.off w x Y ≤ u*Z/2 + 10*N P*e := by
    have h0 := A.small_set w hx hx' hw hn' Y hy
    have h : scale w*A.off w x Y ≤ 2*(2*L*(2*Z/N P + 2*e)) :=
      mul_le_mul hs' (h0.trans (mul_le_mul_of_nonneg_right hy' (by positivity)))
        (sum_nonneg fun _ _ => (A.push x _).pos _) (by norm_num)
    have h1 : 2*L*(2*Z/N P) ≤ u*Z/4 := by
      rw [← mul_div_assoc,div_le_iff₀ hnn]
      linarith only [congrArg (fun z => z*Z) hscale,mul_nonneg hl.le hz]
    linarith only [h,h1,mul_le_mul_of_nonneg_right hn he',hne]
  refine ⟨?_,fun Y hy hy' => (hb Y hy hy').trans
    (by linarith only [hne,mul_nonneg hu' hz])⟩
  have hm := A.move w hx hx' hw hn'
  have hscl : scale w = N P / w.d := rfl
  let b := (A.push x x).val w.κ
  have h₁ : |scale w*(Z-b)-Z| ≤ u*Z/2+10*N P*e := by
    apply (mul_le_mul_iff_left₀ hnn).mp
    have hh : (scale w*(Z-b)-Z)*N P = scale w*(N P*(Z-b)-w.d*Z) := by
      rw [hscl]; field_simp
    rw [← show ∀ t, |t * N P| = |t| * N P from fun t => by rw [abs_mul,abs_of_pos hnn],
      hh,abs_mul,abs_of_nonneg hp]
    have hh' := (mul_le_mul hs' hm (abs_nonneg _) (by norm_num))
    change scale w * |N P*(Z-b)-w.d*Z| ≤ 2*((A.seen.card:ℝ)*Z+3*N P*e) at hh'
    refine hh'.trans ?_
    have ha' := congrArg (fun t => t*Z) hscale
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hL,hn] : 1 ≤ N P) hne
    linarith only [ha',h2,mul_le_mul_of_nonneg_right ha hz,mul_nonneg hl.le hz,hne]
  have h₂ := hb (U.erase x) (notMem_erase _ _) ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hU)
  have hsum : A.off w x (outside P \ U) + (A.off w x (U.erase x)+b) = Z := by
    unfold off
    rw [sum_erase_add _ _ hu,sum_sdiff hsub]
    exact A.outside_sum w.κ (fun g hg => (w.fixed g hg).1) hx
  have h₃ := congrArg (scale w * ·) hsum
  have h₄ : 0 ≤ A.off w x (U.erase x) := sum_nonneg fun y _ => (A.push x y).pos _
  apply abs_le.mpr
  constructor <;> linarith only [h₃,h₂,(abs_le.mp h₁).1,(abs_le.mp h₁).2,mul_nonneg hp h₄,
    mul_nonneg hu' hz,hne]
end Trace
end
end Hexagon.Route
end
section
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
def letters (b : Board V) := (univ : Finset Colour).toList.map b
theorem palette_length {α : Type} {n : ℕ} (b : Bool × Fin n → α) :
    ((univ : Finset (Bool × Fin n)).toList.map b).length = 2*n := by
  rw [List.length_map,length_toList,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]
omit [Fintype V] [DecidableEq V] in
theorem length (b : Board V) : (letters b).length = 100000 := palette_length b
omit [Fintype V] [DecidableEq V] in
theorem mem_letters (b : Board V) (k : Colour) : b k ∈ letters b :=
  List.mem_map.mpr ⟨k,mem_toList.mpr (mem_univ _),rfl⟩
def wt (p : Prob V) (b : Board V) := ∏ k, p.w (b k)
theorem wt_start (p : Prob V) (x : V) (b : Board V) :
    dens p (start x) (start x) b = wt p b := by
  simp [dens,start,cell,Trace.both,Trace.nil,wt]
theorem weight_one (p : Prob V) : ∑ b, wt p b = 1 := by
  have he := Fintype.prod_sum (κ:=fun _ : Colour => Perm V) (fun _ => p.w)
  simpa only [wt,p.total,prod_const_one] using he.symm
theorem wt_nn (p : Prob V) (b : Board V) : 0 ≤ wt p b :=
  prod_nonneg (fun _ _ => p.nonneg _)
theorem permitted (w : Witness S R P) (b : Board V) (hb : 0 < wt w.κ b) :
    ∀ g ∈ letters b, g ∈ WordBall.ball S (4*R) ∧ ∀ j, g (P j) = P j := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  have h : w.κ.w (b k) ≠ 0 :=
    fun he => hb.ne' (prod_eq_zero (mem_univ k) he)
  exact ⟨w.supported _ h,(w.fixed _ h).1⟩
theorem reached (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V)
    (hx : B.x ∈ X) (y : V) (hy : row X a b r B y ≠ 0) :
    y ∈ X ∧ (orbits (letters b)).r B.x y := by
  induction r generalizing B with
  | zero =>
    have he : B.x = y := by
      by_contra h
      simp [row,travel,h] at hy
    rw [← he]
    exact ⟨hx,(orbits (letters b)).refl B.x⟩
  | succ r ih =>
    rw [row,travel] at hy
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hy).2
    obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero hj
    split at hz'
    · rename_i he
      obtain ⟨h₁,h₂⟩ := ih (B.next j z) (mem_sdiff.mp hz).1 hz'
      have h := gen_rel (mem_letters b (B.phase,j)) B.x
      rw [he] at h
      exact ⟨h₁,(orbits (letters b)).trans h h₂⟩
    exact False.elim (hz' rfl)
theorem pick {ι : Type} [Fintype ι] (p F : ι → ℝ) (M : ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hu : ∑ i, p i * F i ≤ M) :
    ∃ i, 0 < p i ∧ F i ≤ M := by
  by_contra! hf
  have hp : ∑ b, p b * M < ∑ b, p b * F b := by
    obtain ⟨b,hb',hb⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
    have he := (hn b).lt_of_ne hb.symm
    refine sum_lt_sum ?_ ⟨b,hb',mul_lt_mul_of_pos_left (hf b he) he⟩
    intro z _
    rcases (hn z).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hf z hz).le hz.le
  rw [← sum_mul,ht,one_mul] at hp
  exact hp.not_ge hu
theorem choose (w : Witness S R P) (a B : ℝ) (r : ℕ) (hb : 0 < B)
    (hsize : 4*((outside P).card:ℝ) ≤ Real.log (Fintype.card V)^2*B)
    (h : ∀ x ∈ outside P,
      ∑ b : Board V, wt w.κ b * score B (row (outside P) a b r (start x)) ≤ 1/200) :
    Last.ShortOrbits S R P := by
  let p (b : Board V) x := row (outside P) a b r (start x)
  let F (b : Board V) := ∑ x ∈ outside P, score B (p b x)
  let M := ((outside P).card:ℝ)/200
  have hu : ∑ b, wt w.κ b * F b ≤ M := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    unfold M
    ring
  obtain ⟨b,hb',hf⟩ := pick (wt w.κ) F M (wt_nn w.κ) (weight_one w.κ) hu
  obtain ⟨k,hk,t,Y,hy,hh⟩ := extract (outside P) (orbits (letters b)) B _ hb hsize (p b)
    (fun x hx => reached (outside P) a b r (start x) hx) hf
  rw [← Fintype.card_coe,Complement.card] at hy
  exact ⟨k,hk,letters b,length b,permitted w b hb',t,Y,hy,hh⟩
end
end Hexagon.Route.Path
end
section
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
def factor (w : Witness S R P) : ℝ := scale w / 50000
theorem factor_nn (w : Witness S R P) : 0 ≤ factor w :=
  div_nonneg (zero_le_one.trans (speed w).2.2.2.1) (by norm_num)
def active (c : Costs (Fintype.card V) (N P)) (B : Path V) :=
  B.Ok (outside P) (2*c.L)
def penalty (x : V) (U : Finset V) : ℝ := if x ∈ U then 2/50000 else 0
theorem cell_bound (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B) (j : Shade)
    (Y : Finset V) (hy : B.x ∉ Y) (hy' : (Y.card:ℝ) ≤ 2*c.L) :
    let Z := mass w.κ A B
    let E := 20*N P*error (Fintype.card V)
    let F := fun y => mass w.κ A (B.next j y)
    let tot := scale w * ∑ y ∈ outside P \ B.used, F y
    let hit := scale w * ∑ y ∈ Y, F y
    tot ≤ 2*Z ∧ hit ≤ 2*Z ∧ (B.x ∉ (A.seen (B.phase,j)).seen →
      |tot-Z| ≤ c.u*Z + E ∧ hit ≤ c.u*Z + E) := by
  intro Z E F tot hit
  let T := A.cell B (B.phase,j)
  obtain ⟨a,ha0,ha1,hz,hnext⟩ := mass_next w.κ A B j
  have he (D : Finset V) : scale w * ∑ y ∈ D, F y = a*(scale w*T.off w B.x D) := by
    have hh (y) : F y = a*((T.push B.x y).val w.κ) := hnext y
    simp only [hh,Trace.off,← mul_sum,mul_left_comm (scale w) a]
  have ht (D : Finset V) : scale w * ∑ y ∈ D, F y ≤ 2*Z := by
    have hle : T.off w B.x D ≤ T.val w.κ :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => (T.push _ _).pos _)).trans_eq
        (T.sum_out _ _)
    rw [he,show Z = a*T.val w.κ from hz,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (speed w).2.2.2.2 hle
      (sum_nonneg (fun _ _ => (T.push _ _).pos _)) (by norm_num)) ha0
  refine ⟨ht _,ht _,fun hfresh => ?_⟩
  have hcard : (T.seen.card:ℝ) ≤ 4*c.L := by
    have h := (card_union_le (A.seen (B.phase,j)).seen (B.seen (B.phase,j)).seen).trans
      (Nat.add_le_add (card_le_card (ha.small _)) (card_le_card (hb.small _)))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add]
    linarith only [ha.len,hb.len]
  have hx : B.x ∉ T.seen := fun hh => (mem_union.mp hh).elim hfresh (hb.fresh j)
  obtain ⟨h₁,h₂⟩ := T.pass w (hb.sub hb.mem) hx B.used hb.mem hb.sub
    c.large c.log_eq c.size c.scaled hcard hb.len
  have he0 : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num)
    ((speed w).1.le.trans (speed w).2.1)) (Real.exp_pos _).le
  have h₃ := mul_le_of_le_one_left he0 ha1
  unfold tot hit
  rw [he,he,show Z = a*T.val w.κ from hz,← mul_sub,abs_mul,abs_of_nonneg ha0]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ ha0).trans ?_
    change a*(c.u*T.val w.κ+E) ≤ _
    linarith only [h₃]
  · refine (mul_le_mul_of_nonneg_left (h₂ Y hy hy') ha0).trans ?_
    change a*(c.u*T.val w.κ+E) ≤ _
    linarith only [h₃]
theorem with_toll (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (D : Finset V) (hd : D ⊆ outside P) (r : ℕ) :
    let E := 20*N P*error (Fintype.card V)
    let t := c.toll
    let a := scale w
    E + a*t r * D.card ≤ c.u*t (r+1) := by
  intro E t a
  have hn : (D.card:ℝ) ≤ N P := Nat.cast_le.mpr (card_le_card hd)
  have hle : a*t r*D.card ≤ 2*(t r)*N P :=
    mul_le_mul (mul_le_mul_of_nonneg_right (speed w).2.2.2.2 (c.toll_nn r))
      hn (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (c.toll_nn _))
  have h := c.fine r
  change E + 2*N P*t r ≤ c.u*t (r+1) at h
  linarith only [h,hle]
theorem aggregate (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B)
    (U : Finset V) (hu : ∀ k, (A.seen k).seen ⊆ U)
    (r : ℕ) (Y : Finset V) (hy : Y ⊆ outside P) (hy' : B.x ∉ Y)
    (b : ℝ) (hc : (b = 0 ∧ (Y.card:ℝ) ≤ 2*c.L) ∨
      (b = 1 ∧ Y = outside P \ B.used)) :
    let Z := mass w.κ A B
    let t := c.toll
    let F := fun j y => mass w.κ A (B.next j y)
    factor w * (∑ j : Shade, ∑ y ∈ Y, (F j y + t r)) ≤
      (b+c.u+penalty B.x U)*(Z+t (r+1)) := by
  intro Z t F
  let E := 20*N P*error (Fintype.card V)
  let M := Z+t (r+1)
  have hz : 0 ≤ Z := mass_nn _ _ _
  have ht : 0 ≤ t (r+1) := c.toll_nn _
  have hm : 0 ≤ M := add_nonneg hz ht
  have h0 : 0 ≤ b := by rcases hc with h|h <;> linarith only [h.1]
  have he0 : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num)
    ((speed w).1.le.trans (speed w).2.1)) (Real.exp_pos _).le
  let pay j := scale w * (∑ y ∈ Y, (F j y + t r))
  have he := with_toll w c Y hy r
  change E + scale w*t r*Y.card ≤ c.u*t (r+1) at he
  obtain ⟨k,hk⟩ := ha.uniq B.phase B.x
  let d (j : Shade) : ℝ := if j=k then if B.x ∈ U then 2*M else 0 else 0
  have hpay (j : Shade) : pay j ≤ (b+c.u)*M + d j := by
    have h₁ : pay j = scale w*(∑ y ∈ Y, F j y) + scale w*t r*Y.card := by
      unfold pay
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    have hr : scale w*(∑ y ∈ Y, F j y) ≤ (b+c.u)*Z + E + d j := by
      have hh : (b+c.u)*Z ≥ 0 := mul_nonneg (add_nonneg h0 c.u_pos.le) hz
      have hnn : 0 ≤ d j := by unfold d; split_ifs <;> linarith only [hm]
      have hh' : scale w*(∑ y ∈ Y, F j y) ≤ 2*Z ∧
          (B.x ∉ (A.seen (B.phase,j)).seen →
            scale w*(∑ y ∈ Y, F j y) ≤ (b+c.u)*Z + E) := by
        rcases hc with ⟨rfl,hcost⟩ | ⟨rfl,rfl⟩
        · obtain ⟨_,h₂,h₃⟩ := cell_bound w c A B ha hb j Y hy' hcost
          exact ⟨h₂,fun hf => by rw [zero_add]; exact (h₃ hf).2⟩
        obtain ⟨h₁,_,h₃⟩ := cell_bound w c A B ha hb j ∅ (by simp)
          (by simp; linarith only [c.large])
        refine ⟨h₁,fun hf => ?_⟩
        have h := (abs_le.mp (h₃ hf).1).2
        change scale w*(∑ y ∈ outside P \ B.used, F j y)-Z ≤ c.u*Z+E at h
        linarith only [h]
      by_cases hf : B.x ∈ (A.seen (B.phase,j)).seen
      · have hd : d j = 2*M := by simp [d,hk _ hf,hu _ hf]
        unfold M at hd
        linarith only [hd,ht,hh,hh'.1,he0]
      exact (hh'.2 hf).trans (le_add_of_nonneg_right hnn)
    unfold M
    linarith only [h₁,hr,he,mul_nonneg h0 ht]
  have hsum := sum_le_sum (s:=univ) (fun j _ => hpay j)
  unfold pay d at hsum
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',if_pos (mem_univ k)] at hsum
  rw [Nat.cast_ofNat] at hsum
  unfold factor
  change _ ≤ (b+c.u+penalty B.x U)*M
  unfold penalty
  split <;> rename_i hc' <;> simp only [hc',↓reduceIte] at hsum <;> linarith only [hsum]
theorem lesser (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) (B : Path V) (hb : active c B) (r : ℕ) :
    let Z := mass w.κ (start x) B
    let t := c.toll
    (1-c.u)*(Z-t (r+1)) ≤ factor w * ∑ j : Shade, ∑ y ∈ outside P \ B.used,
      (mass w.κ (start x) (B.next j y) - t r) := by
  intro Z t
  let Y := outside P \ B.used
  let F j y := mass w.κ (start x) (B.next j y)
  let E := 20*N P*error (Fintype.card V)
  have ha : active c (start x) := initial hx (by linarith only [c.large])
  have he := with_toll w c Y sdiff_subset r
  change E + scale w*t r * Y.card ≤ c.u*t (r+1) at he
  have hlo (j : Shade) :
      (1-c.u)*(Z-t (r+1)) ≤ scale w * ∑ y ∈ Y, (F j y-t r) := by
    have h := (cell_bound w c (start x) B ha hb j ∅ (by simp)
      (by rw [card_empty,Nat.cast_zero]; linarith only [c.large])).2.2 (by simp [start,Trace.nil])
    have h₁ := (abs_le.mp h.1).1
    change -(c.u*Z+E) ≤ scale w*(∑ y ∈ Y, F j y)-Z at h₁
    have h₂ : 2*c.u*t (r+1) ≤ t (r+1) := by
      linarith only [mul_le_mul_of_nonneg_right c.u_small (c.toll_nn (r+1)),c.toll_nn (r+1)]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [h₁,h₂,he]
  have hsum := sum_le_sum (s:=univ) (fun j _ => hlo j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum] at hsum
  unfold factor
  change _ ≤ scale w / 50000 * ∑ j, ∑ y ∈ Y, (F j y-t r)
  linarith only [hsum]
theorem branches (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B)
    (r : ℕ) (hr : r ≤ c.r) :
    let Z := mass w.κ A B
    let t := c.toll
    factor w * (∑ j, ∑ y ∈ outside P \ B.used,
      (c.a r + (if y ∈ A.used then c.b r else 0))*(mass w.κ A (B.next j y) + t r)) ≤
      (c.a (r+1) + (if B.x ∈ A.used then c.b (r+1) else 0)) * (Z+t (r+1)) := by
  intro Z t
  let U := outside P \ B.used
  let Y := U.filter (fun y => y ∈ A.used)
  let M := Z+t (r+1)
  let F j y := mass w.κ A (B.next j y) + t r
  let d := penalty B.x A.used
  have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
  have hU : U ⊆ outside P := sdiff_subset
  have hx : B.x ∉ U := fun h => (mem_sdiff.mp h).2 hb.mem
  have h₁ : factor w * (∑ j, ∑ y ∈ U, F j y) ≤ (1+c.u+d)*M :=
    aggregate w c A B ha hb _ ha.small r U hU hx 1 (Or.inr ⟨rfl,rfl⟩)
  have hy : Y ⊆ U := filter_subset _ _
  have hy' : Y ⊆ A.used := fun _ h => (mem_filter.mp h).2
  have h₂ : factor w * (∑ j, ∑ y ∈ Y, F j y) ≤ (0+c.u+d)*M :=
    aggregate w c A B ha hb _ ha.small r Y (hy.trans hU) (fun h => hx (hy h)) 0
      (Or.inl ⟨rfl,(Nat.cast_le.mpr (card_le_card hy')).trans ha.len⟩)
  have hsum :
      (∑ j, ∑ y ∈ U, (c.a r + (if y ∈ A.used then c.b r else 0)) * F j y) =
      c.a r*(∑ j, ∑ y ∈ U, F j y) + c.b r*(∑ j, ∑ y ∈ Y, F j y) := by
    unfold Y
    simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,← mul_sum]
  rw [hsum]
  obtain ⟨hp,hq,_⟩ := c.pos r
  have hle : c.a r*(1+c.u+d) + c.b r*(0+c.u+d) ≤
      c.a (r+1) + (if B.x ∈ A.used then c.b (r+1) else 0) := by
    obtain ⟨h₃,h₄,_⟩ := c.recurrence r hr
    unfold d penalty
    split <;> linarith only [h₃,h₄]
  change _ ≤ _ * M
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp),
    mul_le_mul_of_nonneg_left h₂ hq]) (mul_le_mul_of_nonneg_right hle hm)
end
end Hexagon.Route.Path
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree Eleven WordBall Hexagon Hexagon.Induct Diameter
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k R W : ℕ} {η T c : ℝ} {S : Finset (Perm V)} {ν : Prob V}
def Product (ν : Prob V) (k : ℕ) (η T : ℝ) : Prop :=
  ∀ j : Fin k, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
    Nonempty (View ν j (rate η T j.val) I J)
def Many (S : Finset (Perm V)) (R k : ℕ) : Prop :=
  ∃ G : Finset (Tuple V k), size V k ≤ 2*G.card ∧ ∀ X ∈ G, Last.ShortOrbits S R X
theorem total_deficit (hn : 1 < (Fintype.card V:ℝ)) (hp : 0 < η) (ht : 0 < T)
    (hL : 100 ≤ η*log (Fintype.card V)) (hk : (k:ℝ) ≤ (1-η)*T) (hk' : T/2 ≤ k)
    (hs : ν.Supported S R) (hv : Product ν k η T) :
    ∑ X : Tuple V k, deficit S R X ≤ size V k * (η*k*log (Fintype.card V)/3) := by
  refine (sum_le_sum (s := univ) fun X _ => deficit_score (zero_lt_one.trans hn) hs X).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_cost hp ht (log_pos hn) hL hk hk')
    (show 0 ≤ size V k from Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨I,J,iI,iJ,⟨v⟩⟩ := hv j
  exact view_score v hn (rate_nn hp ht hk j)
theorem select_prefix (hn : 1 < (Fintype.card V:ℝ)) (hp : 0 < η) (ht : 0 < T)
    (hL : 100 ≤ η*log (Fintype.card V)) (hk : (k:ℝ) ≤ (1-η)*T) (hk' : T/2 ≤ k)
    (hkn : k ≤ Fintype.card V)
    (hs : ν.Supported S (3*R)) (hv : Product ν k η T) (ho : Many S R k) :
    ∃ P : Tuple V k, (Fintype.card V:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card ∧
      Last.ShortOrbits S R P := by
  obtain ⟨G,hg,hgo⟩ := ho
  have h : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hkn)
  have hn' := zero_lt_one.trans hn
  have hsize : 0 < size V k := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)
  let d := η*k*log (Fintype.card V)
  have hd : 0 < d := mul_pos (mul_pos hp (by linarith only [hk',ht])) (log_pos hn)
  by_contra! hfail
  have hb (X : Tuple V k) (hx : X ∈ G) : d ≤ deficit S (3*R) X := by
    have he : ((imagesOf S (3*R) X).card:ℝ) < (Fintype.card V:ℝ)^((1-η)*k) :=
      lt_of_not_ge fun hw => hfail X hw (hgo X hx)
    rw [rpow_def_of_pos hn'] at he
    have hm := (log_lt_iff_lt_exp (image_pos _ _ _)).mpr he
    unfold d deficit
    linarith only [hm]
  have hj := (sum_le_sum hb).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ G)
    (fun X _ _ => deficit_nn S (3*R) X)).trans (total_deficit hn hp ht hL hk hk' hs hv))
  rw [sum_const,nsmul_eq_mul] at hj
  change (G.card:ℝ)*d ≤ size V k * (d/3) at hj
  linarith only [hj,mul_le_mul_of_nonneg_right hg hd.le,mul_pos hsize hd]
def Evidence (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → ∀ R, W ≤ R →
        (n:ℝ)^(1/log (log n)) ≤ exponent S R → ¬ Small S (12*R) →
        let T := exponent S R
        let η := (log T/log n)/100000000
        let k := ⌊(1-η)*T⌋₊
        ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c*η) →
        (∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T) ∧ Many S R k
theorem prefix_of_evidence (h : Evidence c) : Induct.Prefix c := by
  intro V _ _ S n H W hw htarget hr R hWR hT hs T η k hv
  obtain ⟨⟨ν,hν,hp⟩,ho⟩ := h S H W hw htarget hr R hWR hT hs hv
  have hdeg : 9 ≤ n := H.nine_le
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have hT' : exp (log n/log (log n)) ≤ T := by
    rw [rpow_def_of_pos hne,mul_one_div] at hT
    exact hT
  have hu : T ≤ exp (log n) := by
    rw [exp_log hne]
    exact Sixteen.exp_upper S R (by omega)
  obtain ⟨ht,he,hh,hk',hk⟩ := parameters H.large H.logs hT' hu
    (show η = _ from rfl) (show k = _ from rfl)
  have hkn : k ≤ n := by
    rw [exp_log hne] at hu
    exact Nat.cast_le.mp ((hk.trans (mul_le_of_le_one_left ht.le (by linarith only [he]))).trans hu)
  exact select_prefix hn he ht hh hk hk' hkn hν hp ho
end
end HexPrefix
end
section
namespace HexPrefix
open Real Hexagon
noncomputable section
def growth : ℝ := 1/1000000000000
def price (η T : ℝ) (i : ℕ) := rate η T i / 100
def rounds (α : ℝ) := ⌈1000/α⌉₊
variable {L T η α A B C D M : ℝ} {i b : ℕ}
theorem large_scale (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (he : η = (log T/L)/100000000) :
    1000000000000 ≤ η*L := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < log L := by linarith only [ha]
  have he₁ := log_le_sub_one_of_pos (by positivity : 0 < L/(10:ℝ)^22)
  rw [log_div hl.ne' (by norm_num),log_pow] at he₁
  norm_num only [Nat.cast_ofNat] at he₁
  have h : 100000000000000000000 ≤ log T := by
    refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht)
    apply (le_div_iff₀ hp).mpr
    linarith only [ha,he₁,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  rw [he]
  linarith only [h,div_mul_cancel₀ (log T) hl.ne']
theorem trials_scale (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (he : η = (log T/L)/100000000)
    (hi : (i:ℝ) ≤ (1-η/4)*T)
    (hp : α = price η T i) (hb : b = rounds α) :
    0 < α ∧ α ≤ 1 ∧ 1000000 ≤ α*L ∧
    100*b ≤ L ∧ 1000 ≤ b*α ∧
    4*(b:ℝ)+8 ≤ T-i ∧ 4*b*growth*η*T ≤ T-i := by
  have hl : 0 < L := by linarith only [hL]
  have ht₀ := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η*L) hl.le
  have hgap : η*T ≤ 4*(T-i) := by linarith only [hi]
  have hpos : 0 < T-i := by linarith only [hgap,mul_pos hηp ht₀]
  have hα : 0 < α := by rw [hp,price,rate]; positivity
  have hαeq : 10000*α*(T-i) = η*T := by rw [hp,price,rate]; field_simp; norm_num
  have hlower : η ≤ 10000*α := by
    apply le_of_mul_le_mul_right _ ht₀
    linarith only [hαeq,mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) i)]
  have hu : α ≤ 1 := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hαeq,hgap,hpos]
  have hbig : 1000000 ≤ α*L := by
    linarith only [mul_le_mul_of_nonneg_right hlower hl.le,hη]
  have h₁ : 1000 ≤ b*α := (div_le_iff₀ hα).mp (by rw [hb]; exact Nat.le_ceil _)
  have h₂ : b*α ≤ 1001 := by
    have he' : (b:ℝ) < 1000/α+1 := by rw [hb]; exact Nat.ceil_lt_add_one (by positivity)
    have hu' := mul_lt_mul_of_pos_right he' hα
    rw [add_mul,div_mul_cancel₀ _ hα.ne'] at hu'
    linarith only [hu,hu']
  have h₃ : 100*(b:ℝ) ≤ L := by
    apply le_of_mul_le_mul_right _ hα
    linarith only [h₂,hbig]
  have h₄ : L*L ≤ T :=
    (by rw [← sq]; exact (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 2 ≤ 4)).trans (Last.threshold hL ht).2)
  refine ⟨hα,hu,hbig,h₃,h₁,?_,?_⟩
  · linarith only [hL,hgap,h₃,mul_le_mul_of_nonneg_right hη hl.le,
      mul_le_mul_of_nonneg_left h₄ hηp.le]
  · unfold growth
    linarith only [mul_le_mul_of_nonneg_right h₂ hpos.le,hpos,
      congrArg (fun z : ℝ => b*z) hαeq]
theorem contradiction (hL : 100000000 ≤ L)
    (ha : 0 < α) (hal : 1000000 ≤ α*L)
    (ht : 4*(b:ℝ)+8 ≤ T-i) (hg : 4*b*growth*η*T ≤ T-i)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hT : log B = T*L) (hI : log M ≤ i*L)
    (hsmall : D < B^(1+growth*η))
    (hclass : α*B ≤ M*C) (hcode : C^(b+1) ≤ 2*A^b) (hcount : M*A ≤ D) :
    False := by
  have hl : 0 < L := by linarith only [hL]
  have h₁ : -L ≤ log α := by
    have hi : 1/α ≤ L := (div_le_iff₀ ha).mpr (by linarith only [hal])
    have hk := log_le_sub_one_of_pos (by positivity : 0 < 1/α)
    rw [one_div,log_inv] at hk
    rw [one_div] at hi
    linarith only [hi,hk]
  have h₂ := log_le_log (mul_pos ha hB) hclass
  rw [log_mul ha.ne' hB.ne',log_mul hM.ne' hC.ne',hT] at h₂
  have h₃ := log_le_log (pow_pos hC (b+1)) hcode
  rw [log_pow,log_mul (by norm_num) (pow_pos hA b).ne',log_pow,Nat.cast_succ] at h₃
  have h₄ := log_le_log (mul_pos hM hA) hcount
  rw [log_mul hM.ne' hA.ne'] at h₄
  rw [rpow_def_of_pos hB,hT] at hsmall
  have h₅ := (log_lt_iff_lt_exp hD).mpr hsmall
  have hb : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left (h₄.trans h₅.le) hb
  have hc := mul_le_mul_of_nonneg_left (le_trans (add_le_add h₁ le_rfl) h₂)
    (add_nonneg hb zero_le_one)
  linarith only [h₃,hI,hh,hc,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right ht hl.le,mul_le_mul_of_nonneg_right hg hl.le,
    mul_nonneg hb hl.le]
end
end HexPrefix
end
end BabaiDiameter
end
section
namespace BabaiDiameter
namespace Br
open Finset Real Equiv WordBall Law LowDegree Hexagon.Induct Sixteen
open scoped Pointwise
theorem ball_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W : ℕ) :
    ball S W = (insert 1 S) ^ W := by
  ext g
  rw [mem_ball]
  constructor
  · rintro ⟨l, hl, hW, rfl⟩
    refine Finset.pow_subset_pow_right (Finset.mem_insert_self 1 S) hW ?_
    clear hW
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Finset.mul_mem_mul (Finset.mem_insert_of_mem (hl a (by simp)))
        (ih fun b hb => hl b (by simp [hb]))
  · intro h
    induction W generalizing g with
    | zero => exact ⟨[], by simp, by simp, by simpa [eq_comm] using h⟩
    | succ W ih =>
      rw [pow_succ', Finset.mem_mul] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      obtain ⟨l, h1, h2, rfl⟩ := ih b hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨l, h1, by omega, by simp⟩
      · exact ⟨a :: l, by simpa [ha] using h1, by simpa using h2, by simp⟩
theorem tuple_iff {V : Type*} [Fintype V] {D : ℕ} (g : Perm V) (x y : Fin D ↪ V) :
    onTuple D g x = y ↔ ∀ i, g (x i) = y i :=
  ⟨fun h i => by rw [← h]; rfl, fun h => by ext i; exact h i⟩
theorem sum_iff {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (w : Perm V → ℝ)
    (x y : Fin D ↪ V) : (∑ g, if onTuple D g x = y then w g else 0) =
      ∑ g, if ∀ i, g (x i) = y i then w g else 0 :=
  Finset.sum_congr rfl fun g _ => by simp only [tuple_iff]
theorem accurate_iff {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (w : Perm V → ℝ) :
    Accuracy.Accurate D w ↔ ∀ x : Fin D ↪ V, ∑ y : Fin D ↪ V,
      |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin D ↪ V)| ≤
        2 * exp (-10 * D) := by
  unfold Accuracy.Accurate
  refine forall_congr' fun x => ?_
  simp only [sum_iff, one_div]
  rw [div_le_iff₀ two_pos, mul_comm (exp _)]
theorem ready_iff {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W D : ℕ) :
    Sixteen.Ready S W D ↔ ∃ w : Perm V → ℝ,
      (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ W)) ∧ ∑ g, w g = 1 ∧
      ∀ x : Fin D ↪ V, ∑ y : Fin D ↪ V,
        |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin D ↪ V)| ≤
          2 * exp (-10 * D) := by
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    exact ⟨p.w, fun g => ⟨p.nonneg g, h2 g, fun h => ball_eq S W ▸ h1 g h⟩, p.total,
      (accurate_iff _).mp h3⟩
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨⟨w, fun g => (h1 g).1, h2⟩, fun g h => ball_eq S W ▸ (h1 g).2.2 h,
      fun g => (h1 g).2.1, (accurate_iff _).mpr h3⟩
theorem small_iff {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W : ℕ) :
    Hexagon.Small S W ↔
      ∃ g ∈ (insert 1 S) ^ W, g ≠ 1 ∧ 100 * #g.support ≤ 51 * Fintype.card V := by
  rw [← ball_eq]; rfl
theorem exponent_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {a : ℝ}
    (h : 0 < log (Fintype.card V)) :
    a ≤ exponent S W ↔ a * log (Fintype.card V) ≤ log #((insert 1 S) ^ W) := by
  rw [← ball_eq, exponent, le_div_iff₀ h]
theorem covers_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} :
    Diameter.Covers S W ↔ ∀ g ∈ alternatingGroup V, g ∈ (insert 1 S) ^ W := by
  rw [← ball_eq]; rfl
theorem exp_log_nat {n : ℕ} (hn : 1 ≤ n) (C : ℕ) : exp (C * log n) = (n : ℝ) ^ C := by
  rw [← log_pow, exp_log (by positivity)]
end Br
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {A B : Path V} {c : Costs (Fintype.card V) (N P)} {j : ℕ}
def Room (c : Costs (Fintype.card V) (N P)) (B : Path V) (j : ℕ) :=
  B.Ok (outside P) (2*c.L-j)
theorem room_start {x : V} (hx : x ∈ outside P) (c : Costs (Fintype.card V) (N P)) :
    Room c (start x) c.r := initial hx (by linarith only [c.len])
theorem Room.active (h : Room c B j) : Path.active c B :=
  ⟨h.mem,h.sub,h.len.trans (sub_le_self _ (Nat.cast_nonneg _)),h.small,h.fresh,h.uniq⟩
theorem Room.step (h : Room c B (j+1)) (k : Shade) {y : V}
    (hy : y ∈ outside P \ B.used) : Room c (B.next k y) j := by
  have hh := h.next k hy
  rwa [Nat.cast_succ,show 2*c.L-((j:ℝ)+1)+1=2*c.L-j by ring] at hh
def game (w : Witness S R P) (A B : Path V)
    (j : ℕ) (f : Board V → V → ℝ) :=
  run w.κ (outside P) (factor w) A B j f
def reward (c : Costs (Fintype.card V) (N P)) (x z : V) : ℝ :=
  1 + if z = x then c.bonus else 0
theorem second (w : Witness S R P) (ha : active c A) {y : V} (hy : y ∈ A.used)
    (hb : Room c B j) (hj : j ≤ c.r) :
    game w A B j (fun _ => reward c y) ≤
      (c.a j + (if B.x ∈ A.used then c.b j else 0))*(mass w.κ A B + c.toll j) := by
  induction j generalizing B with
  | zero =>
    rw [game,run_zero]
    have hm := mass_nn w.κ A B
    have hv : reward c y B.x ≤ c.a 0 + (if B.x ∈ A.used then c.b 0 else 0) := by
      by_cases he : B.x = y
      · rw [reward,if_pos he,if_pos (show B.x ∈ A.used from he.symm ▸ hy),
          Costs.b,pow_zero]
        linarith only [(c.pos 0).1]
      rw [reward,if_neg he,add_zero]
      split
      · linarith only [(c.pos 0).1,(c.pos 0).2.1]
      · linarith only [(c.pos 0).1]
    have hp : 0 ≤ reward c y B.x := by unfold reward; split <;> linarith only [c.start]
    rw [mul_comm (mass _ _ _)]
    exact mul_le_mul hv (le_add_of_nonneg_right (c.toll_nn _)) hm (hp.trans hv)
  | succ j ih =>
    rw [game,run_succ]
    refine le_trans ?_ (branches w c A B ha hb.active j (by omega))
    apply mul_le_mul_of_nonneg_left _ (factor_nn w)
    refine sum_le_sum fun k _ => sum_le_sum fun z hz => ?_
    exact ih (hb.step k hz) (by omega)
theorem first_upper (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) (f : Board V → V → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hbase : ∀ B : Path V, active c B → game w (start x) B 0 f ≤
      K * (mass w.κ (start x) B + c.toll c.r)) :
    game w (start x) B j f ≤ K*c.up j*(mass w.κ (start x) B + c.toll (c.r+j)) := by
  induction j generalizing B with
  | zero => simpa [Costs.up] using hbase B hb.active
  | succ j ih =>
    let M := mass w.κ (start x) B + c.toll (c.r+j.succ)
    have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
    have ha := (room_start hx c).active
    have hstep := aggregate w c (start x) B ha hb.active ∅
      (by intro k; simp [start,Trace.nil]) (c.r+j) (outside P \ B.used) sdiff_subset
      (fun h => (mem_sdiff.mp h).2 hb.mem) 1 (Or.inr ⟨rfl,rfl⟩)
    rw [penalty,if_neg (notMem_empty _),add_zero] at hstep
    let F k z := mass w.κ (start x) (B.next k z) + c.toll (c.r+j)
    change factor w * (∑ k, ∑ z ∈ outside P \ B.used, F k z) ≤ (1+c.u)*M at hstep
    rw [game,run_succ]
    calc
      _ ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, K*c.up j * F k z := by
        apply mul_le_mul_of_nonneg_left _ (factor_nn w)
        exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
      _ = K*c.up j*(factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
        simp only [← mul_sum]
        ring
      _ ≤ K*c.up j*((1+c.u)*M) := mul_le_mul_of_nonneg_left hstep
        (mul_nonneg hk (c.pos j).2.2)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (c.recurrence j (by omega)).2.2.1 hk) hm
        change _ ≤ K*c.up (j+1)*M
        linarith only [h]
theorem first_lower (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) :
    c.down j * (mass w.κ (start x) B - c.toll (c.r+j)) ≤
      game w (start x) B j (fun _ _ => 1) := by
  induction j generalizing B with
  | zero =>
    rw [game,run_zero,mul_one,Costs.down,Nat.cast_zero,zero_mul,sub_zero,one_mul]
    exact sub_le_self _ (c.toll_nn _)
  | succ j ih =>
    let M := mass w.κ (start x) B - c.toll (c.r+j.succ)
    have hstep := lesser w c x hx B hb.active (c.r+j)
    let F k z := mass w.κ (start x) (B.next k z) - c.toll (c.r+j)
    change (1-c.u)*M ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z at hstep
    have hpos : 0 ≤ c.down j := by linarith only [(c.limits j (by omega)).2.2]
    rw [game,run_succ]
    by_cases hm : 0 ≤ M
    · calc
        _ ≤ (1-c.u)*c.down j*M := mul_le_mul_of_nonneg_right
          (c.recurrence j (by omega)).2.2.2 hm
        _ ≤ c.down j * (factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
          linarith only [mul_le_mul_of_nonneg_left hstep hpos]
        _ = factor w * ∑ k, ∑ z ∈ outside P \ B.used, c.down j * F k z := by
          simp only [← mul_sum]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (factor_nn w)
          exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
    have ht (l : ℕ) (C : Path V) (b : Board V) :
        0 ≤ travel (outside P) (factor w) b (fun _ => 1) l C := by
      induction l generalizing C with
      | zero => exact zero_le_one
      | succ l h =>
        rw [travel]
        refine mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
        split
        · exact h _
        exact le_rfl
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [(c.limits (j+1) hj).2.2]) (le_of_not_ge hm))
      (mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun b _ => mul_nonneg (dens_nn _ _ _ b) (ht _ _ _)))
end
end Hexagon.Route.Path
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (μ σ : Prob V) (j : Fin k)
omit [Fintype V] in
lemma pre_perm (X : Tuple V k) (b : Perm V) :
    pre (onTuple k b X) j = (pre X j).image b := by
  rw [pre,pre,image_image]
  rfl
lemma sum_perm (f : Finset V → ℝ) :
    (∑ X : Tuple V k, μ.E (fun b => f ((pre X j).image b))) =
      ∑ X : Tuple V k, f (pre X j) := by
  unfold Prob.E
  rw [sum_comm]
  have he (b : Perm V) :
      (∑ X, f ((pre X j).image b)) = ∑ X, f (pre X j) := by
    simp_rw [← pre_perm]
    exact Equiv.sum_comp (onTuple k b) (fun X => f (pre X j))
  simp only [← mul_sum,he,← sum_mul,μ.total,one_mul]
def Input (a : ℝ) :=
  (∑ X, μ.E (fun b => loss (Fintype.card V) (row μ (pre X j) b (X j)))) ≤
    size V k * (a * log (Fintype.card V))
structure Estimate (a : ℝ) where
  D : Extend V
  e : Finset V → ℝ
  nn : ∀ Y, 0 ≤ e Y
  small : ∑ X, e (pre X j)*(log (Fintype.card V)+1) ≤ size V k
  rows : ∀ X x, x ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * loss (Fintype.card V) (trans μ t x)
      ≤ (a + e (pre X j)) * log (Fintype.card V)
  pair : ∀ X x z, x ≠ z → x ∉ pre X j → z ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * collision (Fintype.card V) (trans μ t x) (trans μ t z)
      ≤ 4 + e (pre X j)
def actual {a : ℝ} (hin : Input μ j a) (E : Estimate μ σ j a) :
    View ((μ.thenP σ).thenP μ) j a (Tuple V k × Perm V) (Trial V) where
  X := Prod.fst
  w i := μ.w i.2
  p i := row μ (pre i.1 j) i.2 (i.1 j)
  h i := draw μ σ E.D ((pre i.1 j).image i.2)
  B _ := trans μ
  g i := output i.2
  e i := E.e ((pre i.1 j).image i.2)
  wn _ := μ.nonneg _
  wt := by simp only [Fintype.sum_prod_type,μ.total,sum_const,card_univ,nsmul_eq_mul,mul_one,size]
  pn _ _ := row_nn _ _ _ _ _
  pt _ := row_one _ _ _ _
  hn _ t := mul_nonneg (σ.nonneg _) (mul_nonneg (E.D.nn _ _) (μ.nonneg _))
  ht _ := draw_one _ _ _ _
  bn _ _ _ _ := row_nn _ _ _ _ _
  bu _ _ _ _ := row_le _ _ _ _ _
  en _ := E.nn _
  et := by
    rw [Fintype.sum_prod_type]
    exact (sum_perm μ j (fun y => E.e y * (log (Fintype.card V)+1))).trans_le E.small
  input := by rw [Fintype.sum_prod_type]; exact hin
  rows i x hx := by
    rw [← pre_perm]
    exact E.rows _ x (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
  pair i x z hne hx hz := by
    rw [← pre_perm]
    exact E.pair _ x z hne (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
      (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hz)
  split f hf := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun X _ => split_product μ σ E.D X j (f X) (hf X)
theorem of_estimates {S : Finset (Perm V)} {R : ℕ} {η T : ℝ}
    (hμ : μ.Supported S R) (hσ : σ.Supported S R)
    (h : ∀ i : Fin k, Input μ i (rate η T i.val) ∧
      Nonempty (Estimate μ σ i (rate η T i.val))) :
    ∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T := by
  refine ⟨(μ.thenP σ).thenP μ,?_,?_⟩
  · rw [show 3*R = R+R+R by omega]
    exact (hμ.thenP hσ).thenP hμ
  · intro i
    obtain ⟨hi,⟨E⟩⟩ := h i
    exact ⟨Tuple V k × Perm V,Trial V,inferInstance,inferInstance,⟨actual μ σ i hi E⟩⟩
end
end HexPrefix
end
section
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}
def fill (V : Type) [Fintype V] [DecidableEq V] {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) : Extend V where
  d Y q := if Y.card = i then
       (if q.card = m ∧ Y ⊆ q then 1 / ((Fintype.card V-i).choose (m-i):ℝ) else 0)
    else if Y = q then 1 else 0
  nn _ _ := by split_ifs <;> positivity
  one Y := by
    by_cases hy : Y.card = i
    · have he : (univ.filter fun q : Finset V => q.card = m ∧ Y ⊆ q) =
          ((univ : Finset V).powersetCard m).filter (fun q => Y ⊆ q) := by
        ext q
        simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      have hp : 0 < ((Fintype.card V-i).choose (m-i):ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [hy,↓reduceIte]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,SupersetMap.count_supersets hi
        (⟨Y,hy⟩ : Layer V i),mul_div_cancel₀ _ hp.ne']
    · simp [hy]
  sub Y q h := by
    by_cases e : Y ⊆ q
    · exact e
    have he : Y ≠ q := fun h => e h.subset
    simp [e,he] at h
variable (hi : i ≤ m) (hm : m ≤ Fintype.card V) (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)
lemma fill_card {Y q : Finset V} (hy : Y.card = i) (h : (fill V hi hm).d Y q ≠ 0) : q.card = m := by
  by_contra he
  simp [fill,hy,he] at h
lemma sum_fill {Y : Finset V} (hy : Y.card = i) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d Y q * f q) =
      1 / ((Fintype.card V-i).choose (m-i):ℝ) *
      ∑ Q : Layer V m, if Y ⊆ Q.val then f Q.val else 0 := by
  rw [mul_sum]
  let U := univ.filter fun q : Finset V => q.card = m
  refine Eq.trans (b := ∑ q ∈ U, (fill V hi hm).d Y q * f q) ?_ ?_
  · symm
    apply sum_subset (subset_univ _)
    intro q _ hq
    have he : q.card ≠ m := fun e => hq (mem_filter.mpr ⟨mem_univ _,e⟩)
    simp [fill,hy,he]
  symm
  refine sum_bij (fun Q _ => Q.val) (fun Q _ => mem_filter.mpr ⟨mem_univ _,Q.property⟩)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun q h => ⟨⟨q,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩) ?_
  intro Q _
  simp only [fill,hy,Q.property,↓reduceIte,true_and]
  split <;> simp
lemma fill_move (h : Perm V) (Y q : Finset V) :
    (fill V hi hm).d (Y.image h) (q.image h) = (fill V hi hm).d Y q := by
  have he : Y.image h ⊆ q.image h ↔ Y ⊆ q := by
    refine ⟨fun h₀ y hy => ?_,fun h₀ z hz => ?_⟩
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp (h₀ (mem_image_of_mem h hy))
      exact h.injective hu' ▸ hu
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨u,h₀ hu,hu'⟩
  have hq : Y.image h = q.image h ↔ Y = q := by
    refine ⟨fun e => Subset.antisymm (he.mp e.le) ?_,fun e => by rw [e]⟩
    intro y hy
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (e.ge (mem_image_of_mem h hy))
    exact h.injective hu' ▸ hu
  simp only [fill,card_image_of_injective _ h.injective,he,hq]
def avgRel (Y : Finset V) (x z : V) :=
  σ.E (fun h => ∑ q, D.d (Y.image h) q * F q (h x) (h z))
def fields (F : Finset V → V → V → ℝ) (m : ℕ) : Rows (Entry V m 1) :=
  WithLp.toLp 2 fun e => F e.1.val (e.2.1 0) (e.2.2 0)
theorem avg_entry (P : Tuple V i) (x z : V) :
    avgRel (fill V hi hm) σ F (univ.image P) x z =
      relabel i σ.w (fields F m) (index P, single x, single z) := by
  rw [avgRel,Prob.E,relabel,walk_apply]
  refine sum_congr rfl fun h _ => congrArg (σ.w h * ·) ?_
  change _ = 1 / ((Fintype.card V-i).choose (m-i):ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then F Q.val (h x) (h z) else 0
  have hh : (onLayer i h (index P)).val = (univ.image P).image h := by
    change h.finsetCongr (index P).val = _
    rw [index_val,Equiv.finsetCongr_apply,map_eq_image]
    rfl
  rw [hh]
  exact sum_fill hi hm (by rw [card_image_of_injective _ h.injective,
    card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]) _
lemma fill_samples (Y : Finset V) (h : Perm V) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d (Y.image h) q * f q) =
    ∑ q, (fill V hi hm).d Y q * f (q.image h) := by
  refine (Equiv.sum_comp h.finsetCongr
    (fun q => (fill V hi hm).d (Y.image h) q * f q)).symm.trans ?_
  refine sum_congr rfl fun q _ => ?_
  rw [Equiv.finsetCongr_apply,map_eq_image]
  exact congrArg (· * f (q.image h)) (fill_move hi hm h Y q)
lemma avg_swap {Y : Finset V} {x z : V} (b : Perm V) (hb : Y.image b = Y) :
    avgRel D (Prob.unif V) F Y (b x) (b z) = avgRel D (Prob.unif V) F Y x z := by
  unfold avgRel
  let f (h : Perm V) := ∑ q, D.d (Y.image h) q * F q (h x) (h z)
  refine Eq.trans (b := (Prob.unif V).E (fun h => f (h*b))) ?_ ?_
  · apply congr_E
    intro h _
    have he : Y.image (h*b) = Y.image h := by
      rw [show Y.image (h*b) = (Y.image b).image h by rw [image_image]; rfl,hb]
    unfold f
    rw [he]
    rfl
  · simp only [Prob.E,Prob.unif,uniformWeight,← mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)
variable (μ : Prob V)
lemma col_one (q : Finset V) (g : Perm V) (y : V) : ∑ x, row μ q g x y = 1 := by
  unfold row
  rw [sum_comm]
  have he (a : Perm V) : (∑ x, if a x = y then (fresh μ q g).w a else 0) = (fresh μ q g).w a := by
    rw [Equiv.sum_comp a (fun z => if z = y then (fresh μ q g).w a else 0)]
    simp
  simp only [he,Prob.total]
def overlap (q : Finset V) (g : Perm V) (x z : V) :=
  ∑ y, row μ q g x y * row μ q g z y
lemma overlap_nn (q : Finset V) (g : Perm V) (x z : V) : 0 ≤ overlap μ q g x z :=
  sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (row_nn _ _ _ _ _)
lemma overlap_one (q : Finset V) (g : Perm V) (x : V) : ∑ z, overlap μ q g x z = 1 := by
  unfold overlap
  rw [sum_comm]
  simp only [← mul_sum,col_one,mul_one,row_one]
def G (q : Finset V) (x z : V) := μ.E (fun g => overlap μ q g x z)
def J (q : Finset V) (x _z : V) :=
  μ.E (fun g => loss (Fintype.card V) (row μ q g x) / log (Fintype.card V))
lemma G_nn (q : Finset V) (x z : V) : 0 ≤ G μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g) (overlap_nn _ _ _ _ _)
lemma G_one (q : Finset V) (x : V) : ∑ z, G μ q x z = 1 := by
  unfold G Prob.E
  rw [sum_comm]
  simp only [← mul_sum,overlap_one,mul_one,μ.total]
lemma G_le (q : Finset V) (x z : V) : G μ q x z ≤ 1 :=
  (single_le_sum (fun y _ => G_nn μ q x y) (mem_univ z)).trans_eq (G_one μ q x)
lemma J_nn (hn : 1 < (Fintype.card V:ℝ)) (q : Finset V) (x z : V) : 0 ≤ J μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g)
    (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (excess_nonneg _ _))
      (log_pos hn).le)
lemma J_le (hn : 1 < (Fintype.card V:ℝ)) (q : Finset V) (x z : V) : J μ q x z ≤ 1 := by
  refine le_trans ?_ (μ.E_const 1).le
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ((div_le_one (log_pos hn)).mpr
    (loss_le hn (row_nn μ q g x) (row_one μ q g x))) (μ.nonneg g)
lemma G_draw (Y : Finset V) (x z : V) :
    (∑ t, draw μ σ D Y t * collision (Fintype.card V) (trans μ t x) (trans μ t z)) =
    Fintype.card V * avgRel D σ (G μ) Y x z := by
  rw [draw_sum]
  simp only [avgRel,G,collision,overlap,trans,Prob.E,mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun q _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun y _ => by ring
lemma J_draw (hn : 1 < (Fintype.card V:ℝ)) (Y : Finset V) (x : V) :
    (∑ t, draw μ σ D Y t * loss (Fintype.card V) (trans μ t x)) =
    avgRel D σ (J μ) Y x x * log (Fintype.card V) := by
  rw [draw_sum]
  simp only [avgRel,J,Prob.E,← mul_div_assoc,← sum_div,div_mul_cancel₀ _ (log_pos hn).ne']
  rfl
end
end HexPrefix
end
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement WordBall Eleven Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : Prob V} {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {α : ℝ}
lemma fresh_eq {q : Finset V} {g b : Perm V} (hg : p.w g ≠ 0)
    (hb : same q g b) : fresh p q g = fresh p q b := by
  have he (u : Perm V) : same q g u ↔ same q b u :=
    ⟨fun h x hx => (hb x hx).symm.trans (h x hx),fun h x hx => (hb x hx).trans (h x hx)⟩
  have ht : part p q g = part p q b := by simp only [part,he]
  have hp : 0 < part p q g := part_pos p q g (lt_of_le_of_ne (p.nonneg g) hg.symm)
  apply Prob.ext
  intro u
  simp only [fresh,← ht,hp,he,↓reduceIte]
def points (P : Tuple V i) := univ.image P
def logWeight (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :=
  excess (Fintype.card V) (row p (points P) g x y) / log (Fintype.card V)
def grade (p : Prob V) (P : Tuple V i) (g : Perm V) :=
  ∑ x ∈ outside P, logWeight p P g x (g x)
def meanLoss (p : Prob V) (P : Tuple V i) :=
  ∑ x ∈ outside P, p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
variable (hn : 1 < (Fintype.card V:ℝ))
include hn in
lemma weight_range (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :
    0 ≤ logWeight p P g x y ∧ logWeight p P g x y ≤ 1 := by
  have hl := log_pos hn
  exact ⟨div_nonneg (excess_nonneg _ _) hl.le,
    (div_le_one hl).mpr (excess_le hn (row_nn _ _ _ _ _) (row_le _ _ _ _ _))⟩
include hn in
lemma weight_sum (p : Prob V) (P : Tuple V i) (g : Perm V) (x : V) :
    ∑ y, exp (log (Fintype.card V) * logWeight p P g x y) ≤ 2*(Fintype.card V:ℝ) := by
  let n := (Fintype.card V:ℝ)
  have he (y : V) : exp (log (Fintype.card V) * logWeight p P g x y) ≤
      1 + n*row p (points P) g x y := by
    let a := n*row p (points P) g x y
    have ha := mul_nonneg (zero_lt_one.trans hn).le (row_nn p (points P) g x y)
    unfold logWeight
    rw [mul_div_cancel₀ _ (log_pos hn).ne']
    change exp (max 0 (log a)) ≤ 1+a
    rcases le_total (log a) 0 with h|h
    · rw [max_eq_left h,exp_zero]; exact le_add_of_nonneg_right ha
    · rw [max_eq_right h]
      rcases ha.eq_or_lt with e|e
      · change 0 = a at e
        rw [← e,log_zero,exp_zero,add_zero]
      · rw [exp_log e]; exact le_add_of_nonneg_left zero_le_one
  refine (sum_le_sum (s := univ) fun y _ => he y).trans_eq ?_
  unfold n
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,row_one,mul_one,two_mul]
lemma weight_identity (p : Prob V) (P : Tuple V i) (x : V) :
    p.E (fun g => logWeight p P g x (g x)) =
      p.E (fun g => loss (Fintype.card V) (row p (points P) g x)) / log (Fintype.card V) := by
  let L := log (Fintype.card V)
  have he (g : Perm V) (hg : p.w g ≠ 0) :
      (fresh p (points P) g).E (fun b => logWeight p P b x (b x)) =
      loss (Fintype.card V) (row p (points P) g x) / L := by
    calc
      _ = (fresh p (points P) g).E (fun b => logWeight p P g x (b x)) := by
        apply congr_E
        intro b hb
        unfold logWeight row
        rw [fresh_eq hg (fresh_same p (points P) g b hb)]
      _ = _ := by
        rw [← row_sum p (points P) g x (logWeight p P g x)]
        simp only [loss,phi,logWeight,L,← mul_div_assoc,← sum_div]
  rw [resample p (points P)]
  refine (congr_E p _ _ he).trans ?_
  simp only [Prob.E,← mul_div_assoc,← sum_div,L]
lemma mean_identity (p : Prob V) (P : Tuple V i) :
    p.E (grade p P) = meanLoss p P / log (Fintype.card V) := by
  unfold grade Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  unfold meanLoss
  rw [sum_div]
  exact sum_congr rfl fun x _ => weight_identity p P x
lemma average_ball (S : Finset (Perm V)) (R : ℕ) (f : Perm V → ℝ) :
    (ballLaw S R).E f = ((ball S R).card:ℝ)⁻¹ * ∑ g ∈ ball S R, f g := by
  simp only [Prob.E,ballLaw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
include hn in
lemma large_grade (hα : 0 ≤ α) (hN : 0 < ((outside P).card:ℝ)) (H : 2*α*log (Fintype.card V)*(outside P).card <
      meanLoss (ballLaw S R) P) :
    α*(ball S R).card ≤
      (((ball S R).filter fun g => α*(outside P).card ≤ grade (ballLaw S R) P g).card:ℝ) := by
  let A := ball S R
  let f := grade (ballLaw S R) P
  let N := ((outside P).card:ℝ)
  have h₁ : 2*α*N < (ballLaw S R).E f := by
    unfold f
    rw [mean_identity,lt_div_iff₀ (log_pos hn)]
    unfold N
    linarith only [H]
  rw [average_ball] at h₁
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem _ _⟩)
  have h₂ := (lt_inv_mul_iff₀ hp).mp h₁
  have hh (g : Perm V) : f g ≤ α*N + (if α*N ≤ f g then N else 0) := by
    split
    · have hu : f g ≤ N :=
        (sum_le_sum (s := outside P) fun x _ =>
          (weight_range hn (ballLaw S R) P g x (g x)).2).trans_eq
            (by rw [sum_const,nsmul_eq_mul,mul_one])
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have ht := sum_le_sum (s := A) fun g _ => hh g
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  change α*A.card ≤ ((A.filter (fun g => α*N ≤ f g)).card:ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < N from hN)
  unfold A at *
  linarith only [ht,h₂]
theorem class_pick (H : Finset (Perm V)) (hs : H ⊆ ball S R) (hh : α*(ball S R).card ≤ H.card)
    (P : Tuple V i) (hα : 0 < α) :
    ∃ b ∈ H, ∃ F : Finset (Perm V), F ⊆ H ∧
      (∀ g ∈ F, onTuple i g P = onTuple i b P) ∧
      α*(ball S R).card ≤ (imagesOf S R P).card * (F.card:ℝ) := by
  let Y := imagesOf S R P
  let f (g : Perm V) := onTuple i g P
  let G (y : Tuple V i) := H.filter (fun g => f g = y)
  have hY : Y.Nonempty := ⟨_,mem_image.mpr ⟨_,WordBall.one_mem S R,rfl⟩⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image Y (fun y => (G y).card) hY
  have he : ∑ y ∈ Y, (G y).card = H.card := by
    unfold G
    rw [sum_card_fiberwise_eq_card_filter H Y f,filter_eq_self.mpr]
    exact fun g hg => mem_image.mpr ⟨g,hs hg,rfl⟩
  have hb : H.card ≤ Y.card * (G z).card := by
    rw [← he,← smul_eq_mul,← sum_const]
    exact sum_le_sum hmax
  have ht : α*(ball S R).card ≤ (Y.card:ℝ)*(G z).card := hh.trans (by exact_mod_cast hb)
  have hp : 0 < (ball S R).card := card_pos.mpr ⟨_,WordBall.one_mem _ _⟩
  have hn : 0 < (G z).card := by
    have h := lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr hp)) ht
    exact Nat.cast_pos.mp (pos_of_mul_pos_right h (Nat.cast_nonneg _))
  obtain ⟨b,hb'⟩ := card_pos.mp hn
  exact ⟨b,(mem_filter.mp hb').1,G z,filter_subset _ _,fun g hg =>
    (mem_filter.mp hg).2.trans (mem_filter.mp hb').2.symm,ht⟩
end
end HexPrefix
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k i m : ℕ}
def first (X : Tuple V k) (j : Fin k) : Tuple V j.val :=
  (Fin.castLEEmb j.isLt.le).trans X
omit [Fintype V] in
lemma first_set (X : Tuple V k) (j : Fin k) :
    univ.image (first X j) = pre X j := by
  ext x
  simp only [pre,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.castLE j.isLt.le i,i.isLt,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i.val,h⟩,rfl⟩
lemma size_pos (hk : k ≤ Fintype.card V) : 0 < size V k := by
  have h : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)
def av (f : Tuple V k → ℝ) := (size V k)⁻¹ * ∑ X, f X
lemma av_unif (X : Tuple V k) (f : Tuple V k → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple k g X)) = av f := by
  rw [Prob.E_unif,← mul_sum]
  rfl
lemma av_prefix (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → ℝ) :
    av (fun X => f (first X j)) = av f := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  rw [← av_unif X,← av_unif (first X j)]
  rfl
lemma unif_right (b : Perm V) (f : Perm V → ℝ) :
    (Prob.unif V).E (fun g => f (g*b)) = (Prob.unif V).E f := by
  simp only [Prob.E,Prob.unif,uniformWeight,← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)
lemma av_swap (X : Tuple V k) (j : Fin k) (x : V) (hx : x ∈ outside (first X j))
    (f : Tuple V j.val → V → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple _ g (first X j)) (g x)) =
      av (fun Y => f (first Y j) (Y j)) := by
  have hnext : X j ∈ outside (first X j) := by
    rw [outside,first_set,mem_compl]
    exact pre_next _ _
  let b := swap (X j) x
  rw [← av_unif X,← unif_right b (fun g => f (first (onTuple k g X) j) (onTuple k g X j))]
  apply congr_E
  intro g _
  have He : onTuple j.val (g*b) (first X j) = onTuple j.val g (first X j) := by
    refine Function.Embedding.ext fun i => ?_
    change g (b (first X j i)) = g _
    rw [show b (first X j i) = first X j i from swap_apply_of_ne_of_ne
      (mem_outside.mp hnext i).symm (mem_outside.mp hx i).symm]
    rfl
  change _ = f (onTuple j.val (g*b) (first X j)) (g (b (X j)))
  rw [He,show b (X j) = x from swap_apply_left _ _]
lemma outside_perm (P : Tuple V i) (g : Perm V) :
    outside (onTuple _ g P) = (outside P).image g := by
  ext x
  rw [mem_image,mem_outside]
  constructor
  · intro hx
    refine ⟨g.symm x,mem_outside.mpr ?_,g.apply_symm_apply _⟩
    intro j he
    exact hx j (show x = g (P j) from g.symm_apply_eq.mp he)
  · rintro ⟨y,hy,rfl⟩ j he
    exact mem_outside.mp hy j (g.injective he)
theorem av_next (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → V → ℝ) :
    ((Fintype.card V-j.val:ℕ):ℝ) * av (fun X => f (first X j) (X j)) =
      av (fun P => ∑ x ∈ outside P, f P x) := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  let P := first X j
  have he : (outside P).card = Fintype.card V - j.val := by
    rw [← Fintype.card_coe,Complement.card]
  rw [← he,← nsmul_eq_mul,← sum_const,← av_unif P]
  refine Eq.trans (sum_congr rfl fun x hx => (av_swap X j x hx f).symm) ?_
  have hm (g : Perm V) :
      (∑ x ∈ outside (onTuple j.val g P), f (onTuple j.val g P) x) =
      ∑ x ∈ outside P, f (onTuple j.val g P) (g x) := by
    rw [outside_perm,sum_image]
    exact fun _ _ _ _ h => g.injective h
  simp only [hm,Prob.E,mul_sum]
  rw [sum_comm]
end
end HexPrefix
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
theorem expectation (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) :
    ∑ b : Board V, wt w.κ b *
      score c.bonus (row (outside P) (factor w) b c.r (start x)) ≤ 1/200 := by
  let F (b : Board V) (y : V) := travel (outside P) (factor w) b (reward c y) c.r (start x)
  have hp := room_start hx c
  let K := c.a c.r + c.b c.r
  have hk : 0 ≤ K := add_nonneg (zero_le_one.trans (c.pos _).1) (c.pos _).2.1
  have hbase (A : Path V) (ha : active c A) :
      game w (start x) A 0 F ≤ K*(mass w.κ (start x) A + c.toll c.r) := by
    have ht := second w ha ha.mem hp le_rfl
    have he : mass w.κ A (start x) = mass w.κ (start x) A :=
      sum_congr rfl fun b _ => dens_swap _ _ _ _
    rw [he] at ht
    rw [game]
    unfold F reward
    rw [both]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mass_nn _ _ _) (c.toll_nn _)))
    split
    · exact le_rfl
    exact add_le_add le_rfl (c.pos _).2.1
  have h₂ := first_upper w hx hp le_rfl F hk hbase
  have h₁ := first_lower w hx hp le_rfl
  rw [mass_start,←two_mul] at h₁ h₂
  have hu := h₂.trans c.combined.1
  have hl := c.combined.2.trans h₁
  have he :
      (∑ b : Board V, wt w.κ b *
        score c.bonus (row (outside P) (factor w) b c.r (start x))) =
      game w (start x) (start x) c.r F -
        2 * game w (start x) (start x) c.r (fun _ _ => 1) + 1 := by
    unfold game F reward
    rw [paired,run,mul_sum,← sum_sub_distrib]
    conv_rhs => arg 2; rw [← weight_one w.κ]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [score,row_sum,wt_start,total]
    ring
  rw [he]
  linarith only [hu,hl]
theorem orbit_cover (h : Induct.Frame S) (w : Witness S R P) :
    Last.ShortOrbits S R P := by
  have hbig := long_log h.pos h.logs
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hh := w.many
  have hd : (Fintype.card V:ℝ) ≤ 2*w.d := by
    exact_mod_cast (show Fintype.card V ≤ 2*w.d by omega)
  have hn' : (Fintype.card V:ℝ) ≤ 2*N P := by linarith only [hd,(speed w).2.1]
  obtain ⟨c⟩ := Route.costs hn hbig hn' (Nat.cast_le.mpr (card_le_univ (outside P)))
  exact choose w (factor w) c.bonus c.r c.start c.count (expectation w c)
theorem orbits :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Induct.Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2*(Fintype.card V-k) →
        ∀ P : Tuple V k, Witness S R P → Last.ShortOrbits S R P := by
  intro V _ _ S h R _ k _ P w
  exact orbit_cover h w
end
end Hexagon.Route.Path
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement WordBall Eleven Five Hexagon Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {α η T : ℝ}
lemma out_image {c : Perm V} (hf : fixes P c) :
    (outside P).image c = outside P :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => maps_out hf h)
    (card_image_of_injective _ c.injective).symm.le
lemma translate_weight (hn : 1 < (Fintype.card V:ℝ)) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hα : 0 < α) (hN : 0 < ((outside P).card:ℝ))
    (H : 2*α*log (Fintype.card V)*(outside P).card < meanLoss (ballLaw S R) P) :
    ∃ C : Finset (Perm V), C ⊆ fixball S (2*R) P ∧
      α*(ball S R).card ≤ (imagesOf S R P).card * (C.card:ℝ) ∧
      ∃ u : V → V → ℝ, Weights P C u α := by
  let p := ballLaw S R
  let A := (ball S R).filter (fun g => α*(outside P).card ≤ grade p P g)
  obtain ⟨b,hb,F,hF,hP,hM⟩ := class_pick A (filter_subset _ _)
    (large_grade hn hα.le hN H) P hα
  have hb' := (mem_filter.mp hb).1
  have hbp : p.w b ≠ 0 := by
    have hf : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b,hb'⟩)
    simp only [p,ballLaw,hb',↓reduceIte]
    exact inv_ne_zero hf.ne'
  let C := F.image (fun g => b⁻¹ * g)
  let u (x y : V) := logWeight p P b x (b y)
  have agreeF (g : Perm V) (hg : g ∈ F) : same (points P) b g := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact congrArg (fun X : Tuple V i => X j) (hP g hg).symm
  have hC : C ⊆ fixball S (2*R) P := by
    intro c hc
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    refine mem_fixball.mpr ⟨quotient_mem hs (mem_filter.mp (hF hg)).1 hb',fun j => ?_⟩
    change b.symm (g (P j)) = P j
    rw [← agreeF g hg (P j) (mem_image_of_mem _ (mem_univ _)),b.symm_apply_apply]
  refine ⟨C,hC,?_,u,fun x y => (weight_range hn p P b x (b y)).1,
    fun x y => (weight_range hn p P b x (b y)).2,?_,?_⟩
  · unfold C
    rw [card_image_of_injective _ (mul_right_injective b⁻¹)]
    exact hM
  · intro x
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (exp_pos _).le)).trans ?_
    exact (Equiv.sum_comp b (fun y => exp (log (Fintype.card V) *
      logWeight p P b x y))).trans_le (weight_sum hn p P b x)
  · intro c hc
    have hf := (mem_fixball.mp (hC hc)).2
    have hem : (∑ v ∈ outside P, u (c⁻¹ v) v) =
        ∑ x ∈ outside P, u (c⁻¹ (c x)) (c x) := by
      refine Eq.trans (b := ∑ v ∈ (outside P).image c, u (c⁻¹ v) v) (by rw [out_image hf]) ?_
      rw [sum_image (fun _ _ _ _ h => c.injective h)]
    rw [hem]
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    have hw : logWeight p P b = logWeight p P g := by
      funext x y
      unfold logWeight row
      rw [fresh_eq hbp (agreeF g hg)]
    refine (mem_filter.mp (hF hg)).2.trans_eq ?_
    refine sum_congr rfl fun x _ => ?_
    change logWeight p P g x (g x) = logWeight p P b ((b⁻¹*g)⁻¹ ((b⁻¹*g) x)) (b ((b⁻¹*g) x))
    rw [hw,show (b⁻¹*g)⁻¹ ((b⁻¹*g) x) = x from (b⁻¹*g).symm_apply_apply x,
      ← Perm.mul_apply,mul_inv_cancel_left]
theorem count_translate (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :
    (imagesOf S R P).card * (fixball S (8*R) P).card ≤ (ball S (9*R)).card := by
  let Y := imagesOf S R P
  let B := fixball S (8*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S R, onTuple i g P = y.val := mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥B → ↥(ball S (9*R)) :=
    fun a => ⟨g a.1 * a.2.val,ball_mono (by omega : R+8*R ≤ 9*R)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥B) : onTuple i (f a).val P = a.1.val := by
    change onTuple i (g a.1 * a.2.val) P = _
    rw [onTuple_mul,(mem_filter.mp a.2.property).2,he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ e
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple i t.val P) e).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val e
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc
theorem lemma_nine (W : Witness S R P)
    (hn : 1 < (Fintype.card V:ℝ))
    (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 100000 ≤ log (log (Fintype.card V)))
    (ht : Middle.target (Fintype.card V) ≤ T) (he : η = (log T/log (Fintype.card V))/100000000)
    (hT : T = exponent S R)
    (hi : (i:ℝ) ≤ (1-η/4)*T) (hX : Fintype.card V + 12 ≤ 3*(outside P).card)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    meanLoss (ballLaw S R) P ≤
      2*price η T i*log (Fintype.card V)*(outside P).card := by
  let α := price η T i
  let b := rounds α
  have hN : 0 < ((outside P).card:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hα,_,hal,hb,hba,hb',hg⟩ := trials_scale hL ha ht he hi (show α = _ from rfl)
    (show b = _ from rfl)
  have hαN : 20 ≤ α*(outside P).card := by
    have hX' : (Fintype.card V:ℝ)+12 ≤ 3*(outside P).card := by exact_mod_cast hX
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans hn)
    linarith only [mul_le_mul_of_nonneg_left hX' hα.le,
      mul_le_mul_of_nonneg_left hl hα.le,hal,hα]
  by_contra! H
  obtain ⟨C,hc,hcl,u,hu⟩ := translate_weight hn hs hα hN H
  have hc' := lemma_eight W hu (zero_lt_one.trans hn) hL hX hαN hs hsmall hc hb hba
  have Hball (r : ℕ) : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S r⟩)
  have hC : 0 < (C.card:ℝ) := pos_of_mul_pos_right
    ((mul_pos hα (Hball R)).trans_le hcl) (Nat.cast_nonneg _)
  have hA : 0 < ((fixball S (8*R) P).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_fixball.mpr ⟨WordBall.one_mem _ _,fun _ => rfl⟩⟩)
  have he' : log (ball S R).card = T*log (Fintype.card V) := by
    rw [hT,exponent,div_mul_cancel₀ _ (log_pos hn).ne']
  have hI : log (imagesOf S R P).card ≤ i*log (Fintype.card V) :=
    sub_nonneg.mp (deficit_nn S R P)
  exact contradiction hL hα hal hb' hg hA (Hball R) hC (Hball (9*R))
    (image_pos S R P) he' hI hv hcl (by exact_mod_cast hc')
    (by exact_mod_cast count_translate S R P)
end
end HexPrefix
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement WordBall Eleven Five Hexagon Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {α η T : ℝ}
open Induct
structure Scene (S : Finset (Perm V)) (R : ℕ) (η T : ℝ) : Prop where
  H : Frame S
  hR : 1 ≤ R
  ht : Middle.target (Fintype.card V) ≤ T
  he : η = (log T/log (Fintype.card V))/100000000
  hT : T = exponent S R
  small : ¬ Small S (12*R)
  hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)
  law : ∀ i : ℕ, (i:ℝ) ≤ (1-η/4)*T → Anchor.law S R i
variable (H : Scene S R η T) (hi : (i:ℝ) ≤ (1-η/4)*T)
include H in
lemma Scene.hn : 1 < (Fintype.card V:ℝ) := by
  exact_mod_cast (show 1 < Fintype.card V from lt_of_lt_of_le (by decide) H.H.nine_le)
include H in
lemma Scene.hη : 0 < η := by
  have h := large_scale H.H.large H.H.logs H.ht H.he
  exact pos_of_mul_pos_left (by linarith only [h] :
    0 < η * log (Fintype.card V)) H.H.pos.le
include H hi in
lemma Scene.space : Fintype.card V + 12 ≤ 3*(Fintype.card V-i) ∧
    i ≤ Fintype.card V ∧ Fintype.card V + 3 ≤ 3*(Fintype.card V-i-1) := by
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
  have ht : 0 < T := (exp_pos _).trans_le H.ht
  have hh : (i:ℝ) ≤ T := by linarith only [hi,mul_pos H.hη ht]
  rw [H.hT] at hh
  have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
  omega
lemma loss_trivial (hn : 1 < (Fintype.card V:ℝ)) (p : Prob V) (Y : Tuple V i) :
    meanLoss p Y ≤ log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  have h (x : V) (_ : x ∈ outside Y) :
      p.E (fun g => loss (Fintype.card V) (row p (points Y) g x)) ≤ log (Fintype.card V) :=
    (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (loss_le hn (row_nn p (points Y) g x) (row_one p (points Y) g x)) (p.nonneg g)).trans_eq
      (p.E_const _)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← Fintype.card_coe,Complement.card,mul_comm]
include H hi in
theorem Scene.mean :
    av (fun P : Tuple V i => meanLoss (ballLaw S R) P) ≤
      3*price η T i*log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  let N := ((Fintype.card V-i:ℕ):ℝ)
  let L := log (Fintype.card V)
  let c := price η T i
  let p := ballLaw S R
  obtain ⟨hX,hkn,_⟩ := H.space hi
  obtain ⟨G,hG,hgood⟩ := H.law i hi
  obtain ⟨hc,_,hbig,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he hi (show c = _ from rfl)
    (show rounds c = _ from rfl)
  let B := univ \ G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 < L := H.H.pos
  have hh (P : Tuple V i) :
      meanLoss p P ≤ 2*c*L*N + (if P ∈ B then L*N else 0) := by
    split
    · exact (loss_trivial H.hn p P).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hp
      have hP : P ∈ G := by simpa [B] using hp
      obtain ⟨W⟩ := hgood P hP
      have he : (outside P).card = Fintype.card V-i := by
        rw [← Fintype.card_coe,Complement.card]
      rw [add_zero]
      unfold N
      rw [← he]
      exact lemma_nine W H.hn H.H.large H.H.logs H.ht H.he H.hT hi
        (by rw [he]; exact hX) H.H.symm H.small H.hv
  have hb : (B.card:ℝ) ≤ c*size V i := by
    have he := small_error (zero_lt_one.trans H.hn) H.H.large
    have he' : error (Fintype.card V) ≤ c := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
      linarith only [he,hbig,mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le,hc]
    exact hG.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  unfold av
  apply (inv_mul_le_iff₀ (size_pos hkn)).mpr
  refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  change size V i * (2*c*L*N) + (B.card:ℝ)*(L*N) ≤ size V i * (3*c*L*N)
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]
include H in
theorem Scene.input {k : ℕ} (hk : k ≤ Fintype.card V) (j : Fin k)
    (hj : (j.val:ℝ) ≤ (1-η/4)*T) : Input (ballLaw S R) j (rate η T j.val) := by
  let p := ballLaw S R
  let f (P : Tuple V j.val) (x : V) :=
    p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
  have hh := (av_next hk j f).trans_le (H.mean hj)
  have hn : 0 < ((Fintype.card V-j.val:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
  obtain ⟨hc,_,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he hj
    (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
  have he : av (fun X => f (first X j) (X j)) ≤ rate η T j.val * log (Fintype.card V) := by
    apply le_of_mul_le_mul_left _ hn
    refine hh.trans ?_
    have hp := mul_pos (mul_pos hc H.H.pos) hn
    unfold price at *
    linarith only [hp]
  unfold av at he
  have h := (inv_mul_le_iff₀ (size_pos hk)).mp he
  simp only [f,points,first_set] at h
  exact h
end
end HexPrefix
end
section
namespace HexPrefix
open Real Equiv LowDegree Finset Law _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ} {Y : Finset V} (D : Extend V) (μ : Prob V)
omit [Fintype V] in
lemma swap_fixed {a b : V} (ha : a ∉ Y) (hb : b ∉ Y) : Y.image (swap a b) = Y := by
  refine Eq.trans (b := Y.image id) (image_congr fun y hy => ?_) image_id
  exact swap_apply_of_ne_of_ne (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))
lemma avgG_nn (Y : Finset V) (x z : V) : 0 ≤ avgRel D (Prob.unif V) (G μ) Y x z :=
  sum_nonneg fun h _ => mul_nonneg ((Prob.unif V).nonneg h)
    (sum_nonneg fun _ _ => mul_nonneg (D.nn _ _) (G_nn _ _ _ _))
lemma avgG_row (Y : Finset V) (x : V) : ∑ z, avgRel D (Prob.unif V) (G μ) Y x z = 1 := by
  simp only [avgRel,Prob.E,mul_sum]
  rw [sum_comm]
  refine Eq.trans (b := ∑ h, (Prob.unif V).w h * 1) ?_ (Prob.E_const _ _)
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  have he (q : Finset V) : (∑ z, G μ q (h x) (h z)) = 1 :=
    (Equiv.sum_comp h (G μ q (h x))).trans (G_one _ _ _)
  simp only [← mul_sum,he,mul_one,D.one]
theorem uniform_G (hY : Y.card = i)
    (hn : Fintype.card V ≤ 3*(Fintype.card V-i-1)) {x z : V} (hne : x ≠ z)
    (hx : x ∉ Y) (hz : z ∉ Y) :
    (Fintype.card V:ℝ) * avgRel D (Prob.unif V) (G μ) Y x z ≤ 3 := by
  let f := avgRel D (Prob.unif V) (G μ) Y x
  let U := Yᶜ.erase x
  have he (r : V) (hr : r ∈ U) : f r = f z := by
    have hh := avg_swap D (G μ) (x:=x) (z:=z) (swap z r)
      (swap_fixed hz (mem_compl.mp (mem_erase.mp hr).2))
    rw [swap_apply_left,swap_apply_of_ne_of_ne hne (mem_erase.mp hr).1.symm] at hh
    exact hh
  have hu : (U.card:ℝ) * f z ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_congr rfl fun r hr => (he r hr).symm).le.trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun y _ _ => avgG_nn D μ Y x y)).trans_eq (avgG_row D μ Y x)
  have hc : U.card = Fintype.card V-i-1 := by
    unfold U
    rw [card_erase_of_mem (mem_compl.mpr hx),card_compl,hY]
  have h₁ : (Fintype.card V:ℝ) ≤ 3*U.card := by rw [hc]; exact_mod_cast hn
  have h₂ : 0 ≤ f z := avgG_nn _ _ _ _ _
  change _ * f z ≤ 3
  linarith only [hu,mul_le_mul_of_nonneg_right h₁ h₂]
variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)
omit [Fintype V] in
lemma any_points (q : Finset V) (hq : q.card = m) :
    ∃ P : Tuple V m, points P = q := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥q = m by rwa [Fintype.card_coe])).symm
  let P : Tuple V m := ⟨fun x => (e x).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨P,?_⟩
  ext x
  rw [points,mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e u).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
lemma average_set (q : Finset V) (hq : q.card = m) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => f (q.image g)) =
      av (fun P : Tuple V m => f (points P)) := by
  obtain ⟨P,rfl⟩ := any_points q hq
  rw [← av_unif P]
  apply congr_E
  intro g _
  rw [points,image_image]
  rfl
lemma fill_average (hY : Y.card = i) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => ∑ q, (fill V hi hm).d (Y.image g) q * f q) =
      av (fun P : Tuple V m => f (points P)) := by
  simp_rw [fill_samples hi hm Y _ f]
  let A := av (fun P : Tuple V m => f (points P))
  let D := fill V hi hm
  calc
    _ = ∑ q, D.d Y q * (Prob.unif V).E (fun g => f (q.image g)) := by
      simp only [Prob.E,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun g _ => mul_left_comm _ _ _
    _ = ∑ q, D.d Y q * A := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : D.d Y q = 0
      · rw [hq,zero_mul,zero_mul]
      exact congrArg (D.d Y q * ·) (average_set q (fill_card hi hm hY hq) f)
    _ = _ := by rw [← sum_mul,D.one,one_mul]
def traceLoss (μ : Prob V) (q : Finset V) :=
  ∑ x ∈ qᶜ, μ.E (fun g => loss (Fintype.card V) (row μ q g x))
lemma sumJ (hn : 1 < (Fintype.card V:ℝ)) (hY : Y.card = i)
    {q : Finset V} (h : Perm V) (hq : (fill V hi hm).d (Y.image h) q ≠ 0) :
    (∑ x ∈ Yᶜ, J μ q (h x) (h x)) * log (Fintype.card V) ≤
      traceLoss μ q + ((m-i:ℕ):ℝ) * log (Fintype.card V) := by
  have ht : (Y.image h).card = i := by rw [card_image_of_injective _ h.injective,hY]
  have hs := (fill V hi hm).sub _ _ hq
  have hc : (q \ Y.image h).card = m-i := by
    rw [card_sdiff_of_subset hs,ht,fill_card hi hm ht hq]
  have he : (Yᶜ.image h) = qᶜ ∪ (q \ Y.image h) := by
    ext z
    obtain ⟨x,rfl⟩ := h.surjective z
    have hx : h x ∈ Y.image h ↔ x ∈ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u,hu,e⟩ => h.injective e ▸ hu,fun u => ⟨x,u,rfl⟩⟩
    have ht' : h x ∈ Yᶜ.image h ↔ x ∉ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u,hu,e⟩ => h.injective e ▸ mem_compl.mp hu,
        fun u => ⟨x,mem_compl.mpr u,rfl⟩⟩
    have hh : x ∈ Y → h x ∈ q := fun u => hs (hx.mpr u)
    rw [ht',mem_union,mem_compl,mem_sdiff,hx]
    tauto
  have hd : Disjoint qᶜ (q \ Y.image h) :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (mem_sdiff.mp hy).1
  have hid : (∑ x ∈ Yᶜ, J μ q (h x) (h x)) =
      ∑ x ∈ qᶜ ∪ (q \ Y.image h), J μ q x x := by
    rw [← he,sum_image]
    exact fun _ _ _ _ e => h.injective e
  rw [hid,sum_union hd,add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [J,Prob.E,← mul_div_assoc,← sum_div,div_mul_cancel₀ _ (log_pos hn).ne',traceLoss]
  · apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    exact (sum_le_sum (s := q \ Y.image h) fun x _ => J_le μ hn q x x).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one,hc])
theorem uniform_J (hn : 1 < (Fintype.card V:ℝ)) (hY : Y.card = i) {x : V} (hx : x ∉ Y) :
    ((Fintype.card V-i:ℕ):ℝ) * avgRel (fill V hi hm) (Prob.unif V) (J μ) Y x x *
      log (Fintype.card V) ≤ av (fun P : Tuple V m => meanLoss μ P) +
      ((m-i:ℕ):ℝ) * log (Fintype.card V) := by
  let d := fill V hi hm
  let p := Prob.unif V
  let L := log (Fintype.card V)
  let A := traceLoss μ
  let b := ((m-i:ℕ):ℝ)*L
  have he : (Yᶜ.card:ℝ) * avgRel d p (J μ) Y x x =
      ∑ z ∈ Yᶜ, avgRel d p (J μ) Y z z := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have hu := avg_swap d (J μ) (x:=x) (z:=x) (swap x z) (swap_fixed hx (mem_compl.mp hz))
    rw [swap_apply_left] at hu
    exact hu.symm
  rw [card_compl,hY] at he
  rw [he]
  have hf : av (fun P : Tuple V m => meanLoss μ P) = p.E
      (fun h => ∑ q, d.d (Y.image h) q * A q) := (fill_average hi hm hY A).symm
  rw [hf]
  calc
    _ = p.E (fun h => ∑ q, d.d (Y.image h) q * ((∑ z ∈ Yᶜ, J μ q (h z) (h z))*L)) := by
      simp only [avgRel,Prob.E,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun z _ => by unfold L; ring
    _ ≤ p.E (fun h => ∑ q, d.d (Y.image h) q * (A q+b)) := by
      refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (p.nonneg h)
      by_cases hq : d.d (Y.image h) q = 0
      · simp [hq]
      exact mul_le_mul_of_nonneg_left (sumJ μ hi hm hn hY h hq) (d.nn _ _)
    _ = _ := by
      simp only [Prob.E,mul_add,sum_add_distrib,← sum_mul,d.one,one_mul,p.total]
      rfl
end
end HexPrefix
end
end BabaiDiameter
namespace BabaiDiameter
namespace HexPrefix
open Real Hexagon Hexagon.Induct Hexagon.Anchor
noncomputable section
variable {n m i : ℕ} {η T L : ℝ}
theorem window (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (hn : T ≤ n)
    (he : η = (log T/L)/100000000)
    (hi : (i:ℝ) ≤ (1-η)*T) (hm : m = i+⌈T/L⌉₊) :
    i ≤ m ∧ m ≤ n ∧ 0 < (m:ℝ) ∧ (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ) ∧
    (m:ℝ) ≤ (1-η/4)*T ∧ price η T m ≤ 2*price η T i ∧
    ((m-i:ℕ):ℝ)*L ≤ 2*(n:ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hT := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η*L) hl.le
  have h₁ : L ≤ T :=
    (by simpa using (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 1 ≤ 4)).trans (Last.threshold hL ht).2)
  have hi' : i ≤ m := by omega
  have h₂ : T ≤ ((m:ℝ)-i)*L := by
    rw [hm,Nat.cast_add,add_sub_cancel_left]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h₃ : ((m:ℝ)-i)*L ≤ 2*T := by
    rw [hm,Nat.cast_add,add_sub_cancel_left]
    have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ T/L)) hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne'] at hu
    linarith only [hu,h₁]
  have h₄ : 2*((m:ℝ)-i) ≤ η*T := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [h₃,mul_le_mul_of_nonneg_right hη hT.le,hT]
  have h₅ : (m:ℝ) ≤ (1-η/4)*T := by linarith only [h₄,hi,mul_pos hηp hT]
  have h₆ : (m:ℝ) < T := by linarith only [h₅,mul_pos hηp hT]
  have h₇ : (i:ℝ) < T := by linarith only [hi,mul_pos hηp hT]
  refine ⟨hi',Nat.cast_le.mp (h₆.le.trans hn),?_,?_,h₅,?_,?_⟩
  · have hp := pos_of_mul_pos_left (hT.trans_le h₂) hl.le
    linarith only [hp,Nat.cast_nonneg (α:=ℝ) i]
  · rw [Nat.cast_sub hi']
    linarith only [h₂,h₆,hT]
  · have h₈ : 0 < T-i := sub_pos.mpr h₇
    have h₉ : 0 < T-m := sub_pos.mpr h₆
    unfold price rate
    field_simp
    linarith only [hi,h₄]
  · rw [Nat.cast_sub hi']
    linarith only [h₃,hn]
theorem tiny (hn : 1 < (n:ℝ)) (hL : 100000000 ≤ log n) :
    error n * ((n:ℝ)*(log n+1)) ≤ 1 ∧ (n:ℝ)*error n^2 ≤ 1 ∧ error n^2*log n ≤ 1 := by
  have h := zero_lt_one.trans hn
  have he : ((n:ℝ)^2)*error n ≤ 1 := by
    rw [error,← exp_log h,log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
    nlinarith only [hL]
  have hl := log_le_sub_one_of_pos h
  have he0 : 0 < error n := exp_pos _
  have hu : error n ≤ 1 := by
    rw [error,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hh : (n:ℝ)*error n^2 ≤ 1 := by
    have h₂ : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hn]
    exact (mul_le_mul h₂ (by nlinarith only [he0,hu] : error n^2 ≤ error n)
      (sq_nonneg _) (sq_nonneg _)).trans he
  refine ⟨?_,hh,?_⟩
  · have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hl] : log n+1 ≤ n) h.le
    linarith only [mul_le_mul_of_nonneg_left h₂ he0.le,he]
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (error n)),hh,sq_nonneg (error n)]
theorem row_budget {U W : ℝ} (hn : 1 < (n:ℝ)) (hL : 100000000 ≤ log n)
    (hi : i ≤ m) (hd : n ≤ 3*(n-i))
    (hc : 1000000 ≤ price η T i*log n) (he : price η T m ≤ 2*price η T i)
    (hgap : ((m-i:ℕ):ℝ)*log n ≤ 2*n)
    (hu : ((n-i:ℕ):ℝ)*U*log n ≤ 3*price η T m*log n*(n-m:ℕ) +
      ((m-i:ℕ):ℝ)*log n) (hw : |W-U| ≤ error n^2) :
    W ≤ rate η T i := by
  let N := ((n-i:ℕ):ℝ)
  let M := ((n-m:ℕ):ℝ)
  have hn' : (n:ℝ) ≤ 3*N := by unfold N; exact_mod_cast hd
  have hN : 0 < N := by linarith only [hn',hn]
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hs : M ≤ N := Nat.cast_le.mpr (Nat.sub_le_sub_left hi n)
  have hl := log_pos hn
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (mul_pos hN hl).le
  have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).2.2 hN.le
  have h₃ := mul_le_mul_of_nonneg_right hc hN.le
  have h₄ := mul_le_mul_of_nonneg_right he (mul_nonneg hl.le hM)
  have h₅ := mul_le_mul_of_nonneg_left hs (by linarith only [hc] : 0 ≤ price η T i*log n)
  apply le_of_mul_le_mul_right _ (mul_pos hN hl)
  change N*U*log n ≤ 3*price η T m*log n*M + _ at hu
  unfold price at *
  linarith only [h₁,h₂,h₃,h₄,h₅,hgap,hu,hn',hN]
end
end HexPrefix
end BabaiDiameter
namespace BabaiDiameter
section
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {k i m R : ℕ} {a : ℝ} {σ μ : Prob V} {D : Extend V}
lemma avg_le_one (D : Extend V) (σ : Prob V) {F : Finset V → V → V → ℝ}
    (h : ∀ q x z, F q x z ≤ 1) (Y : Finset V) (x z : V) :
    avgRel D σ F Y x z ≤ 1 := by
  refine le_trans ?_ (σ.E_const 1).le
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  refine (sum_le_sum (s := univ) fun q _ =>
    mul_le_mul_of_nonneg_left (h q (g x) (g z)) (D.nn (Y.image g) q)).trans_eq ?_
  rw [← sum_mul,D.one,one_mul]
def penalty (A : Finset (Tuple V i)) (Y : Finset V) :=
  if Y ∈ A.image points then (0:ℝ) else Fintype.card V
lemma penalty_small (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V j.val) :
    ∑ X, penalty A (pre X j)*(log (Fintype.card V)+1) ≤ size V k := by
  let n := (Fintype.card V:ℝ)
  let c := n*(log n+1)
  let f (P : Tuple V j.val) := penalty A (points P)*(log n+1)
  have hh (P : Tuple V j.val) : f P ≤ if P ∈ univ \ A then c else 0 := by
    by_cases h : P ∈ A
    · have hp := mem_image_of_mem points h
      simp only [f,penalty,hp,↓reduceIte,zero_mul]
      simp [h]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    simp only [f,penalty,h,mem_sdiff,mem_univ,not_false_eq_true,and_self,↓reduceIte]
    split
    · rw [zero_mul]
      exact hc
    · exact le_rfl
  have hf : av f ≤ 1 := by
    unfold av
    rw [inv_mul_le_iff₀ (size_pos (j.isLt.le.trans hk)),mul_one]
    refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    have h₁ := mul_le_mul_of_nonneg_right hA hc
    have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).1 (size_pos (j.isLt.le.trans hk)).le
    unfold c n at *
    linarith only [h₁,h₂]
  rw [← av_prefix hk j f,av,inv_mul_le_iff₀ (size_pos hk),mul_one] at hf
  simp only [f,n,points,first_set] at hf
  exact hf
structure Regular (D : Extend V) (μ σ : Prob V) (a : ℝ) (P : Tuple V i) : Prop where
  row : ∀ x, x ∉ points P → avgRel D σ (J μ) (points P) x x ≤ a
  pair : ∀ x z, x ≠ z → x ∉ points P → z ∉ points P →
    (Fintype.card V:ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4
theorem from_regular (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 0 ≤ a)
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V j.val)
    (hgood : ∀ P ∈ A, Regular D μ σ a P) :
    Nonempty (Estimate μ σ j a) := by
  refine ⟨D,penalty A,?_,penalty_small hk j hn hL A hA,?_,?_⟩
  · intro Y
    unfold penalty
    split <;> positivity
  · intro X x hx
    rw [J_draw D σ μ hn]
    apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    unfold penalty
    split
    · rename_i h
      obtain ⟨P,hP,he⟩ := mem_image.mp h
      rw [← he,add_zero]
      exact (hgood P hP).row x (he.symm ▸ hx)
    exact (avg_le_one D σ (J_le μ hn) _ _ _).trans (hn.le.trans (le_add_of_nonneg_left ha))
  · intro X x z hne hx hz
    rw [G_draw D σ μ]
    unfold penalty
    split
    · rename_i h
      obtain ⟨P,hP,he⟩ := mem_image.mp h
      rw [← he,add_zero]
      exact (hgood P hP).pair x z hne (he.symm ▸ hx) (he.symm ▸ hz)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (avg_le_one D σ (G_le μ) _ _ _)).trans (le_add_of_nonneg_left (by norm_num))
def Matches (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)
    (P : Tuple V i) :=
  ∀ x z : V, |avgRel D σ F (points P) x z -
      avgRel D (Prob.unif V) F (points P) x z| ≤ Anchor.error (Fintype.card V)^2
theorem transfer (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hmp : 0 < (m:ℝ)) (hg : (m:ℝ) ≤ 10^9*log (Fintype.card V)*((m-i:ℕ):ℝ))
    (H : Frame S) (μ σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    ∃ A : Finset (Tuple V i),
      ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V i ∧
      ∀ P ∈ A, Matches (fill V hi hm) σ (J μ) P ∧ Matches (fill V hi hm) σ (G μ) P := by
  let n := Fintype.card V
  let L := log n
  let D := mark n
  have hn : 1 < (n:ℝ) := by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide) H.nine_le)
  have hdn : D ≤ n := (mark_bounds H).2.2.1
  have hl : 100000000 ≤ L := H.large
  have hbig := Anchor.long_log H.pos H.logs
  have hs : ((1:ℕ):ℝ) ≤ 11*L := by rw [Nat.cast_one]; linarith only [hl]
  obtain ⟨hsd,hdec⟩ := Anchor.decay hbig hs (show L^4 ≤ (D:ℝ) from Nat.le_ceil _) hmp hg
  obtain ⟨hcost,_⟩ := Anchor.costs (zero_lt_one.trans hn) hbig hs (by positivity) hdec
  let B (d : ℕ) := if d = 0 then fields (J μ) m else fields (G μ) m
  have hb (d : ℕ) (e : Entry V m 1) : |B d e| ≤ 1 := by
    unfold B
    split
    · exact (abs_of_nonneg (J_nn μ hn e.1.val (e.2.1 0) (e.2.2 0))).trans_le (J_le _ hn _ _ _)
    · exact (abs_of_nonneg (G_nn μ e.1.val (e.2.1 0) (e.2.2 0))).trans_le (G_le _ _ _ _)
  obtain ⟨A,hA,h⟩ := Anchor.concentration hi hm hsd hdn σ hinv hmix B hb (Anchor.error n)
    (Anchor.error n^2) (pow_pos (exp_pos _) _) hcost
  refine ⟨A,hA,fun P hp => ⟨?_,?_⟩⟩
  · intro x z
    unfold points
    rw [avg_entry,avg_entry]
    exact h P hp 0 (Nat.zero_le _) (single x) (single z)
  · intro x z
    unfold points
    rw [avg_entry,avg_entry]
    exact h P hp 1 (le_trans (by decide) H.nine_le) (single x) (single z)
end
end HexPrefix
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall Eleven Five Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {k i m R : ℕ} {η T : ℝ} {σ : Prob V}
variable (H : Scene S R η T)
include H in
lemma Scene.space' (hi : (i:ℝ) ≤ (1-η)*T) : (i:ℝ) ≤ (1-η/4)*T := by
  have hT : 0 < T := (exp_pos _).trans_le H.ht
  linarith only [hi,mul_pos H.hη hT]
include H in
lemma Scene.upper : T ≤ Fintype.card V := by
  rw [H.hT]
  exact Sixteen.exp_upper S R H.H.nine_le
include H in
lemma Scene.regular (hi : (i:ℝ) ≤ (1-η)*T) (P : Tuple V i)
    (him : i ≤ m) (hmn : m ≤ Fintype.card V) (hm : (m:ℝ) ≤ (1-η/4)*T)
    (hc : price η T m ≤ 2*price η T i)
    (hg : ((m-i:ℕ):ℝ)*log (Fintype.card V) ≤ 2*(Fintype.card V:ℝ))
    (hJ : Matches (fill V him hmn) σ (J (ballLaw S R)) P)
    (hG : Matches (fill V him hmn) σ (G (ballLaw S R)) P) :
    Regular (fill V him hmn) (ballLaw S R) σ (rate η T i) P := by
  let n := Fintype.card V
  let μ := ballLaw S R
  let D := fill V him hmn
  have hY : (points P).card = i := by
    rw [points,card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]
  obtain ⟨h₁,_,h₃⟩ := H.space (H.space' hi)
  constructor
  · intro x hx
    have hu := uniform_J μ him hmn H.hn hY hx
    obtain ⟨_,_,hb,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hi)
      (show price η T i = _ from rfl) (show rounds (price η T i) = _ from rfl)
    exact row_budget H.hn H.H.large him (by omega) hb hc hg
      (hu.trans (add_le_add (H.mean hm) le_rfl)) (hJ x x)
  · intro x z hne hx hz
    have hu := uniform_G D μ hY (by omega) hne hx hz
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (hG x z)).2 (Nat.cast_nonneg n)
    have ht := (tiny H.hn H.H.large).2.1
    unfold n at *
    change (Fintype.card V:ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4
    unfold D μ at *
    linarith only [hu,he,ht]
include H in
theorem Scene.estimate (hk : k ≤ Fintype.card V) (j : Fin k) (hj : (j.val:ℝ) ≤ (1-η)*T)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    Nonempty (Estimate (ballLaw S R) σ j (rate η T j.val)) := by
  let m := j.val + ⌈T/log (Fintype.card V)⌉₊
  obtain ⟨him,hmn,hmp,hgap,hm,hc,hg⟩ := window H.H.large H.H.logs H.ht H.upper H.he hj
    (show m = _ from rfl)
  obtain ⟨A,hA,hh⟩ := transfer him hmn hmp hgap H.H (ballLaw S R) σ hinv hmix
  have ha : 0 ≤ rate η T j.val := by
    obtain ⟨h,_,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hj)
      (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
    unfold price at h
    linarith only [h]
  exact from_regular hk j H.hn H.H.large ha A hA fun P hP =>
    H.regular hj P him hmn hm hc hg (hh P hP).1 (hh P hP).2
include H in
theorem Scene.product (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hk : (k:ℝ) ≤ (1-η)*T) :
    ∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T := by
  obtain ⟨σ,hσ,hinv,hmix⟩ := hr
  have hμ : (ballLaw S R).Supported S R := by
    intro g hg
    by_contra h
    simp [ballLaw,h] at hg
  refine of_estimates _ _ hμ hσ fun j => ?_
  have hj : (j.val:ℝ) ≤ (1-η)*T := (Nat.cast_le.mpr j.isLt.le).trans hk
  have hkn := (H.space (H.space' hk)).2.1
  exact ⟨H.input hkn j (H.space' hj),H.estimate hkn j hj hinv hmix⟩
theorem scene (F : Frame S) (hR : 1 ≤ R) (ht : Middle.target (Fintype.card V) ≤ T)
    (he : η = (log T/log (Fintype.card V))/100000000) (hT : T = exponent S R)
    (hs : ¬ Small S (12*R)) (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    Scene S R η T := by
  refine ⟨F,hR,ht,he,hT,hs,hv,fun i hi => ?_⟩
  subst T
  rw [he] at hi
  exact Anchor.seven S F R hR ht hr hs i hi
def OrbitSource : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2*(Fintype.card V-k) →
      ∀ P : Tuple V k, Anchor.Witness S R P → Last.ShortOrbits S R P
include H in
theorem Scene.many (o : OrbitSource) (hk : (k:ℝ) ≤ (1-η)*T) : Many S R k := by
  have hp := H.space' hk
  obtain ⟨A,hA,ho⟩ := H.law k hp
  refine ⟨A,?_,fun P hP => ?_⟩
  · have hn : (2:ℝ) ≤ Fintype.card V := by
      exact_mod_cast (show 2 ≤ Fintype.card V from le_trans (by decide) H.H.nine_le)
    have hb := (mul_le_mul_of_nonneg_right hn
      (show 0 ≤ Anchor.error (Fintype.card V) from (exp_pos _).le)).trans
        (small_error (zero_lt_one.trans H.hn) H.H.large)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ A)] at hA
    unfold size
    linarith only [hA,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tuple V k)))]
  · obtain ⟨W⟩ := ho P hP
    have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
    have ht : 0 < T := (exp_pos _).trans_le H.ht
    have hh : (k:ℝ) ≤ T := by linarith only [hk,mul_pos H.hη ht]
    rw [H.hT] at hh
    have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
    exact o S H.H R H.hR k (by omega) P W
theorem prefix_of_orbits (o : OrbitSource) : Induct.Prefix growth := by
  apply prefix_of_evidence
  intro V _ _ S n F W hw _ hr R hWR hT hs T η k hv
  have hd : 9 ≤ n := F.nine_le
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have ht : Middle.target n ≤ T := by
    rw [rpow_def_of_pos hne,mul_one_div] at hT
    exact hT
  have hr' := hr.mono hWR le_rfl (mark_bounds F).2.2.1
  have H := scene F (hw.trans hWR) ht (show η = _ from rfl) rfl hs hr' hv
  have hu : T ≤ exp (log n) := by rw [exp_log hne]; exact H.upper
  have hk := (parameters F.large F.logs ht hu (show η = _ from rfl) (show k = _ from rfl)).2.2.2.2
  exact ⟨H.product hr' hk,H.many o hk⟩
end
end HexPrefix
end
section
namespace HexPrefix
theorem growth_pos : 0 < growth := by norm_num [growth]
theorem verified : Hexagon.Induct.Prefix growth :=
  prefix_of_orbits Hexagon.Route.Path.orbits
open Equiv Real WordBall Hexagon Hexagon.Last Hexagon.Induct Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {δ : ℝ}
theorem proposition_five (h : Frame S) (hw : 1 ≤ W)
    (hr : Sixteen.Ready S W (mark (Fintype.card V)))
    (hd : 1/log (log (Fintype.card V)) ≤ δ) (hd' : δ ≤ 1/2)
    (ht : (Fintype.card V:ℝ)^δ ≤ exponent S W) :
    Covers S ⌊(W:ℝ)*exp (cost (coefficient growth)*log (Fintype.card V)*log (1/δ))⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.nine_le)
  have hp := rpow_le_rpow_of_exponent_le hn hd
  have hm : Middle.target n ≤ exponent S W := by
    have hi := hp.trans ht
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn),mul_one_div] at hi
    exact hi
  have hf := verified S h W hw hm hr
  have hu : PrefixInput S W δ growth := fun R hR hT => hf R hR (hp.trans hT)
  have hh : 1 < log n := by linarith only [show 100000000 ≤ log n from h.large]
  have hδ := (one_div_pos.mpr (log_pos hh)).trans_le hd
  exact of_gain_exp h.symm h.nine h.degree hw (coefficient_pos growth_pos) hδ hd' ht
    (gain_from_counts h hd (counts_of_input h hd hu))
end HexPrefix
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def tau : ℝ := 1 / 10^160
def radius (n W : ℕ) (C : ℝ) : ℕ := ⌊(W : ℝ) * exp (C * log n)⌋₊
def fixed (g : Perm V) : ℕ := (Finset.univ.filter fun x => g x = x).card
def Many (S : Finset (Perm V)) (R : ℕ) : Prop :=
  ∃ g ∈ ball S R, g ≠ 1 ∧ (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed g : ℝ)
def Precise (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Five.Close p j ((Fintype.card V : ℝ) ^ (-100 * (k : ℝ)))
def ExactAt (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ Precise p k
structure Start (S : Finset (Perm V)) (U : ℕ) : Prop where
  frame : Frame S
  pos : 1 ≤ U
  volume : 4 * (mark (Fintype.card V) : ℝ) ≤ exponent S U
  law : Sixteen.Ready S U (mark (Fintype.card V))
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
lemma ExactAt.mono (h : ExactAt S U k) (hw : U ≤ W) : ExactAt S W k := by
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,fun g hg => ball_mono hw (hq g hg),he⟩
lemma precise_of_err (he : p.Err k δ) (hd : 0 ≤ δ)
    (hk : k ≤ Fintype.card V)
    (hb : δ * (Fintype.card V:ℝ)^k ≤ (Fintype.card V:ℝ)^(-100*(k:ℝ))) :
    Precise p k := by
  intro j hj
  apply Eleven.relative_mono hj hk
  intro x y
  let N := (Fintype.card (Tuple V k):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hh := he.event x {y}
  simp only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one,one_div] at hh
  change |p.imageMass x y - N⁻¹| ≤ δ/2 at hh
  have eq : N * p.imageMass x y - 1 = (p.imageMass x y - N⁻¹)*N := by
    rw [sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
  rw [eq,abs_mul,abs_of_pos hn]
  exact (mul_le_mul (hh.trans (by linarith only [hd]))
    (show N ≤ (Fintype.card V:ℝ)^k by unfold N; exact_mod_cast Five.tuple_bound V k)
    hn.le hd).trans hb
lemma accurate_power (hn : 0 < (n:ℝ)) (hL : 1 ≤ log n) (hk : 1 ≤ k) :
    (2 * exp (-10 * (k:ℝ)))^⌈20 * log n⌉₊ * (n:ℝ)^k ≤ (n:ℝ)^(-100*(k:ℝ)) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 2 * exp (-10 * (k:ℝ)) ≤ exp (-9*k) := by
    rw [show -9*(k:ℝ) = k + -10*k by ring,exp_add]
    exact mul_le_mul_of_nonneg_right ((by linarith only [hkr] : (2:ℝ) ≤ k+1).trans
      (add_one_le_exp k)) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _)
    (by positivity : 0 ≤ (n:ℝ)^k)).trans ?_
  rw [← exp_nat_mul, ← Real.rpow_natCast, rpow_def_of_pos hn, rpow_def_of_pos hn,
    ← exp_add, exp_le_exp]
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (20*log n)) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hc, mul_nonneg (show 0 ≤ log n by linarith only [hL]) (Nat.cast_nonneg (α:=ℝ) k)]
theorem amplify (h : Frame S) (ha : Sixteen.Ready S U k)
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ExactAt S (⌈20*log (Fintype.card V)⌉₊ * U) k := by
  let n := Fintype.card V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hL : 1 ≤ log n := by linarith only [show 100000000 ≤ log n from h.large]
  let l := ⌈20 * log n⌉₊
  have hl : 1 ≤ l := Nat.ceil_pos.mpr (by linarith only [hL])
  obtain ⟨q,hq,_,ha⟩ := ha
  have hh := Prob.copies ((Prob.accurate_iff q k).mp ha) (by positivity) hq (l-1)
  rw [Nat.sub_add_cancel hl] at hh
  obtain ⟨r,he,hr⟩ := hh
  exact ⟨r,hr,precise_of_err he (by positivity) hkn (accurate_power hn hL hk)⟩
theorem amplify_start (h : Start S U) :
    ExactAt S (⌈20*log (Fintype.card V)⌉₊ * U) (mark (Fintype.card V)) := by
  have h' := h.frame
  obtain ⟨ha,hb,hm,_⟩ := mark_bounds h'
  have hk : 1 ≤ mark (Fintype.card V) := by
    have hh := ha.trans (Nat.cast_le.mpr hb)
    exact_mod_cast (show (1:ℝ) ≤ mark (Fintype.card V) by linarith only [h'.large,hh])
  exact amplify h' h.law hk hm
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
def stop (n : ℕ) := (n:ℝ)^((1:ℝ)/20000)
def gate (n : ℕ) := (n:ℝ)^((1:ℝ)/10000)
lemma gate_eq (hn : 0 < n) : gate n = stop n * stop n := by
  rw [gate,stop,← rpow_add (Nat.cast_pos.mpr hn)]
  norm_num
lemma stop_large (hL : 100000000 ≤ log n) (hn : 0 < n) : 1000 ≤ stop n := by
  rw [stop,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  exact le_trans (by linarith only [hL]) (add_one_le_exp _)
lemma room_gate (hn : 9 ≤ n) (hL : 100000000 ≤ log n) : 2 * gate n ≤ n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [gate,rpow_def_of_pos hp]
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_mul (by norm_num) (by positivity),log_exp]
  linarith only [hL,log_two_lt_d9]
lemma mark_large (h : Frame S) : 100000000 ≤ mark (Fintype.card V) := by
  obtain ⟨ha,hb,_⟩ := mark_bounds h
  exact_mod_cast (h.large.trans (ha.trans (Nat.cast_le.mpr hb)))
lemma ExactAt.routes (he : ExactAt S W k) (hk : 1 ≤ k) (hn : 1 < Fintype.card V)
    {j : ℕ} (hj : j ≤ k) : Routes S j W := by
  obtain ⟨p,hp,hc⟩ := he
  have he' : (Fintype.card V:ℝ)^(-100 * (k:ℝ)) < 1 := by
    have hn' : 1 < (Fintype.card V:ℝ) := by exact_mod_cast hn
    exact rpow_lt_one_of_one_lt_of_neg hn' (mul_neg_of_neg_of_pos (by norm_num)
      (Nat.cast_pos.mpr hk))
  intro x y
  by_contra! h
  have hz : p.imageMass x y = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    split
    · rename_i hg
      exact by_contra fun hne => h g (hp g hne) hg
    · rfl
  have hh := (hc j hj x y).trans_lt he'
  rw [hz,mul_zero,zero_sub,abs_neg,abs_one] at hh
  exact lt_irrefl _ hh
theorem ExactAt.volume (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    {j : ℕ} (hj : j ≤ k) (hcap : 2*j ≤ Fintype.card V) :
    (1-1/100000000)*(j:ℝ) ≤ exponent S W := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hx := he.routes hk (by omega) hj
  have h₀ : 0 < (n-j)^j := Nat.pow_pos (by omega)
  have h₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((n-j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-j) by omega)
  have hlog := log_le_log h₁ hsub
  rw [log_mul (by norm_num) h₂.ne'] at hlog
  apply (le_div_iff₀ h.pos).mpr
  refine le_trans ?_ (log_le_log (Nat.cast_pos.mpr h₀) (Nat.cast_le.mpr (hx.card_lower (by omega))))
  rw [Nat.cast_pow,log_pow,mul_right_comm]
  have hh : (1-1/100000000)*log n ≤ log (n-j:ℕ) := by linarith only [hl,hlog,log_two_lt_d9]
  rw [mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
theorem ExactAt.small (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k:ℝ) ≤ gate (Fintype.card V) := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hp : 0 < n := by omega
  have hstop := stop_large hl hp
  let j := ⌈2*stop n⌉₊
  have hj : (j:ℝ) ≤ gate n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*stop n by linarith only [hstop])
    rw [gate_eq hp]
    change (⌈2*stop n⌉₊:ℝ) ≤ _
    nlinarith only [hstop,hh]
  by_contra! hbig
  have hjk : j ≤ k := by exact_mod_cast (hj.trans hbig.le)
  have hcap : 2*j ≤ n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)).trans (room_gate hn hl)
  have hh := (he.volume h hk hjk hcap).trans_lt ht
  have hh' : 2*stop n ≤ (j:ℝ) := Nat.le_ceil _
  change (1-1/100000000)*(j:ℝ) < stop n at hh
  linarith only [hh,hh',hstop]
def exitCost : ℝ := Last.cost (Last.coefficient HexPrefix.growth) * log (1/((1:ℝ)/20000))
theorem finish_mark (h : Start S U) (hw : U ≤ W) (ht : stop (Fintype.card V) ≤ exponent S W) :
    Covers S (radius (Fintype.card V) W exitCost) := by
  have hf := h.frame
  have hl := hf.logs
  have hd : 1/log (log (Fintype.card V)) ≤ 1/20000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  have hm := (mark_bounds hf).2.2.1
  have hh := HexPrefix.proposition_five hf (h.pos.trans hw)
    (h.law.mono hw le_rfl hm) hd (by norm_num) ht
  unfold radius exitCost
  rwa [mul_right_comm]
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
lemma radius_cost {A B C : ℝ} (h : Frame S) (hw : 1 ≤ W) (hr : 1 ≤ R)
    (hl : log R ≤ log W + A*log (Fintype.card V)) (hc : A+B ≤ C) :
    radius (Fintype.card V) R B ≤ radius (Fintype.card V) W C := by
  apply Nat.floor_mono
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (exp_pos _).ne',log_mul hq.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [hl,mul_le_mul_of_nonneg_right hc h.pos.le]
def score (S : Finset (Perm V)) (W k : ℕ) := log (exponent S W) + log k
structure Phase (S : Finset (Perm V)) (R W k : ℕ) : Prop where
  reach : R ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : k ≤ Fintype.card V
  law : ExactAt S W k
variable {C D d : ℝ}
lemma Start.mass (h : Start S U) (hu : U ≤ W) : 1 ≤ exponent S W := by
  have hm : (100000000:ℝ) ≤ mark (Fintype.card V) := by exact_mod_cast mark_large h.frame
  exact (le_trans (by linarith only [hm]) h.volume).trans (exp_mono S h.frame.large hu)
lemma Phase.k_large (hw : Phase S R W k) (h : Frame S) : 100000000 ≤ k :=
  (mark_large h).trans hw.lower
lemma Phase.bounds (hw : Phase S R W k) (h : Start S U) (hu : U ≤ R) :
    0 ≤ score S W k ∧ score S W k ≤ 2*log (Fintype.card V) := by
  have ht := h.mass (hu.trans hw.reach)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (hw.k_large h.frame))
  unfold score
  rw [two_mul]
  exact ⟨add_nonneg (log_nonneg ht) (log_nonneg hk),
    add_le_add (log_le_log (zero_lt_one.trans_le ht) (exp_upper S W h.frame.nine_le))
      (log_le_log (zero_lt_one.trans_le hk) (Nat.cast_le.mpr hw.upper))⟩
def Advance (S : Finset (Perm V)) (R W k : ℕ) (d C : ℝ) : Prop :=
  ∃ W' k', Phase S R W' k' ∧ score S W k + d ≤ score S W' k' ∧
    log W' ≤ log W + C*(score S W' k' - score S W k)
theorem iteration (h : Start S U) (hu : U ≤ R) (he : ExactAt S R (mark (Fintype.card V)))
    (hd : 0 < d) (hc : 0 ≤ C)
    (step : ∀ W k : ℕ, Phase S R W k → exponent S W < stop (Fintype.card V) →
      Covers S (radius (Fintype.card V) W D) ∨ Advance S R W k d C) :
    Covers S (radius (Fintype.card V) R (2*C+max D exitCost)) := by
  let n := Fintype.card V
  let L := log n
  have hr := h.pos.trans hu
  have h₀ : Phase S R R (mark n) := ⟨le_rfl,le_rfl,(mark_bounds h.frame).2.2.1,he⟩
  by_contra hn
  have loop (m : ℕ) : ∃ W k : ℕ, Phase S R W k ∧ m*d ≤ score S W k ∧
      log W ≤ log R + C*score S W k := by
    induction m with
    | zero =>
      have hp := (h₀.bounds h hu).1
      exact ⟨R,mark n,h₀,by simpa using hp,le_add_of_nonneg_right (mul_nonneg hc hp)⟩
    | succ m ih =>
      obtain ⟨W,k,hw,hm,hl⟩ := ih
      have hh : log W ≤ log R + 2*C*L := hl.trans (by
        rw [show 2*C*L = C*(2*L) by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hw.bounds h hu).2 hc) _)
      have hno {B : ℝ} (hb : B ≤ max D exitCost) (hp : Covers S (radius n W B)) : False :=
        hn (hp.mono (radius_cost h.frame hr (hr.trans hw.reach) hh (add_le_add_right hb _)))
      rcases le_or_gt (stop n) (exponent S W) with ht|ht
      · exact (hno (le_max_right _ _) (finish_mark h (hu.trans hw.reach) ht)).elim
      rcases step W k hw ht with hcov|⟨W',k',hw',hs,hc'⟩
      · exact (hno (le_max_left _ _) hcov).elim
      refine ⟨W',k',hw',?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add_left hm d).trans hs
      · linarith only [hl,hc']
  obtain ⟨m,hm⟩ := exists_nat_gt (2*L/d)
  obtain ⟨W,k,hw,hm',_⟩ := loop m
  exact ((div_lt_iff₀ hd).mp hm).not_ge (hm'.trans (hw.bounds h hu).2)
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
variable {m j : ℕ} {d a C ρ : ℝ}
lemma volume_gain (h : Frame S) (hg : ((ball S W).card:ℝ) ^ (1+ρ) ≤ (ball S R).card) :
    (1+ρ)*exponent S W ≤ exponent S R := by
  have hp : 0 < ((ball S W).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_mem S W⟩)
  rw [rpow_def_of_pos hp] at hg
  have hl := log_le_log (exp_pos _) hg
  rw [log_exp] at hl
  unfold exponent
  rw [← mul_div_assoc,mul_comm (1+ρ)]
  exact div_le_div_of_nonneg_right hl h.pos.le
lemma advance_cost (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m*W) j)
    (hs : score S W k+a ≤ score S (m*W) j) :
    Advance S R W k d C := by
  refine ⟨m*W,j,⟨hw.reach.trans (Nat.le_mul_of_pos_left _ hm),hw.lower.trans hj,hjn,hp⟩,
    (add_le_add_right ha _).trans hs,?_⟩
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr ((h.pos.trans hu).trans hw.reach)
  have hd : a ≤ score S (m*W) j - score S W k := by linarith only [hs]
  rw [Nat.cast_mul,log_mul (by positivity) hW.ne',add_comm]
  exact add_le_add_right (he.trans (mul_le_mul_of_nonneg_left hd hc)) _
lemma advance_mass (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hg : exp a * exponent S W ≤ exponent S (m*W)) :
    Advance S R W k d C := by
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hl := log_le_log (mul_pos (exp_pos a) ht) hg
  rw [log_mul (exp_pos _).ne' ht.ne',log_exp] at hl
  apply advance_cost h hu hw hm hc he ha le_rfl hw.upper (hw.law.mono (Nat.le_mul_of_pos_left _ hm))
  unfold score
  linarith only [hl]
theorem rad_small (h : Frame S) (hw : 1 ≤ W) (hs : Small S W) :
    Covers S (radius (Fintype.card V) W 400) := by
  obtain ⟨g,hg,he,hf⟩ := hs
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  apply Covers.mono (proposition_three h.symm h.nine h.degree W hw g hg he hf)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  have heq := Real.exp_nat_mul (log (Fintype.card V)) 400
  rw [exp_log hp] at heq
  norm_num at heq
  rw [heq]
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
variable {b M : ℕ} {ρ : ℝ} {D : ℝ}
lemma slow_small (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k:ℝ) ≤ gate (Fintype.card V) ∧ exponent S W ≤ gate (Fintype.card V) := by
  have hh : 0 < Fintype.card V := le_trans (by decide) h.frame.nine_le
  have hk := hw.k_large h.frame
  refine ⟨hw.law.small h.frame (by omega) ht,?_⟩
  rw [gate_eq hh]
  have hp := (h.mass (hu.trans hw.reach)).trans ht.le
  exact ht.le.trans (le_mul_of_one_le_left (zero_le_one.trans hp) hp)
lemma factor_thirty (h : Frame S) (hw : 1 ≤ W) :
    radius (Fintype.card V) (30*W) D ≤ radius (Fintype.card V) W (1+D) := by
  apply radius_cost h hw (by omega) _ le_rfl
  have hn := h.degree
  have hp : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hp.ne',one_mul,add_comm]
  exact add_le_add_right (log_le_log (by norm_num) (by exact_mod_cast
    (by omega : 30 ≤ Fintype.card V))) _
theorem prepare_phase (h : Start S U) (hu : U ≤ R) (b : ℕ) :
    let n := Fintype.card V
    let Y := R * n^(b+2)
    R ≤ Y ∧ log Y ≤ log R + ((b:ℝ)+2)*log n ∧ ExactAt S Y (mark n) := by
  intro n Y
  have hn : 10^16 ≤ n := h.frame.degree
  have hn' : 1 ≤ n := by omega
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (h.pos.trans hu)
  refine ⟨Nat.le_mul_of_pos_right _ (one_le_pow₀ hn'),?_,(amplify_start h).mono ?_⟩
  · unfold Y
    rw [Nat.cast_mul,Nat.cast_pow,log_mul hr.ne' (by positivity),log_pow]
    push_cast
    exact le_rfl
  · have hc : ⌈20*log n⌉₊ ≤ n^(b+2) := by
      refine le_trans (b := n^2) (Nat.ceil_le.mpr ?_) (Nat.pow_le_pow_right hn' (by omega))
      rw [Nat.cast_pow]
      have hm : (20:ℝ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
      nlinarith only [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hm hp.le]
    rw [mul_comm]
    exact Nat.mul_le_mul hu hc
end
end PolyDiam
end
end BabaiDiameter
end
section
namespace BabaiDiameter
namespace Br
open Finset Real Equiv WordBall Law LowDegree Hexagon.Induct Sixteen PolyDiam
open scoped Pointwise
theorem frame_of {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : exp (exp 100000) ≤ Fintype.card V) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) : Frame S := by
  have h0 : (0 : ℝ) < Fintype.card V := (exp_pos _).trans_le h
  have h1 : exp 100000 ≤ log (Fintype.card V) := (le_log_iff_exp_le h0).mpr h
  have h2 : (100000 : ℝ) ≤ log (log (Fintype.card V)) :=
    (le_log_iff_exp_le ((exp_pos _).trans_le h1)).mpr h1
  have h3 : (100000000 : ℝ) ≤ exp 100000 := by
    have := pow_div_factorial_le_exp (100000 : ℝ) (by norm_num) 2
    norm_num [Nat.factorial] at this
    linarith
  have h4 : (10 : ℝ) ^ 16 ≤ Fintype.card V := by
    have := pow_div_factorial_le_exp (exp 100000) (exp_pos _).le 2
    have h5 : (100000000 : ℝ) ^ 2 ≤ exp 100000 ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
    have h6 := pow_div_factorial_le_exp (exp 100000) (exp_pos _).le 3
    have h7 : (100000000 : ℝ) ^ 3 ≤ exp 100000 ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
    norm_num [Nat.factorial] at h6
    linarith
  exact ⟨hs, h9, by exact_mod_cast h4, h3.trans h1, h2⟩
theorem start_of {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U : ℕ}
    (h : exp (exp 100000) ≤ Fintype.card V) (hU : 1 ≤ U) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hv : 4 * (⌈log (Fintype.card V) ^ 4⌉₊ : ℝ) * log (Fintype.card V) ≤ log #((insert 1 S) ^ U))
    (hl : ∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ U)) ∧
      ∑ g, w g = 1 ∧ ∀ x : Fin ⌈log (Fintype.card V) ^ 4⌉₊ ↪ V,
        ∑ y : Fin ⌈log (Fintype.card V) ^ 4⌉₊ ↪ V,
        |(∑ g, if ∀ i, g (x i) = y i then w g else 0) -
          1 / Fintype.card (Fin ⌈log (Fintype.card V) ^ 4⌉₊ ↪ V)| ≤
          2 * exp (-10 * ⌈log (Fintype.card V) ^ 4⌉₊)) : Start S U :=
  have hf := frame_of h hs h9
  ⟨hf, hU, (exponent_iff hf.pos).mpr hv, (ready_iff _ _ _).mpr hl⟩
theorem precise_iff {V : Type} [Fintype V] [DecidableEq V] (p : Prob V) (k : ℕ) :
    Precise p k ↔ ∀ j ≤ k, ∀ x y : Fin j ↪ V, |Fintype.card (Fin j ↪ V) *
        (∑ g, if ∀ i, g (x i) = y i then p.w g else 0) - 1| ≤
          (Fintype.card V : ℝ) ^ (-100 * k : ℝ) := by
  unfold Precise Five.Close Prob.imageMass
  simp only [sum_iff]
theorem exact_iff {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W k : ℕ) :
    ExactAt S W k ↔ ∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ W)) ∧
      ∑ g, w g = 1 ∧ ∀ j ≤ k, ∀ x y : Fin j ↪ V, |Fintype.card (Fin j ↪ V) *
        (∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1| ≤
          (Fintype.card V : ℝ) ^ (-100 * k : ℝ) := by
  constructor
  · rintro ⟨p, h1, h2⟩
    exact ⟨p.w, fun g => ⟨p.nonneg g, fun h => ball_eq S W ▸ h1 g h⟩, p.total,
      (precise_iff _ _).mp h2⟩
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨⟨w, fun g => (h1 g).1, h2⟩, fun g h => ball_eq S W ▸ (h1 g).2 h,
      (precise_iff _ _).mpr h3⟩
theorem many_iff {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (R : ℕ) :
    Many S R ↔ ∃ g ∈ (insert 1 S) ^ R, g ≠ 1 ∧
      (Fintype.card V : ℝ) ^ (1 - 1 / 10 ^ 160 : ℝ) ≤ #{x | g x = x} := by
  rw [← ball_eq]; rfl
theorem gate_iff {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}
    (h : 0 < log (Fintype.card V)) : exponent S W ≤ gate (Fintype.card V) ↔
      log #((insert 1 S) ^ W) ≤ (Fintype.card V : ℝ) ^ (1 / 10000 : ℝ) * log (Fintype.card V) := by
  rw [← ball_eq, exponent, div_le_iff₀ h]; rfl
end Br
end BabaiDiameter
end

namespace BabaiDiameter.Br
open Finset Real Equiv Diameter WordBall Law LowDegree Hexagon Hexagon.Induct Sixteen PolyDiam
open scoped Pointwise

/-- One improvement in the plain form is one step of the source's iteration. -/
theorem advance_of {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {U R W k Z j A : ℕ} {r d C : ℝ} (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hr : 1 ≤ r) (hd : d ≤ log r) (hC : A ≤ C) (hZ : W ≤ Z) (hZ' : (Z : ℝ) ≤ r ^ A * W)
    (hs : r * log #((insert 1 S) ^ W) ≤ log #((insert 1 S) ^ Z) ∨
      r * k ≤ j ∧ j ≤ Fintype.card V ∧ ExactAt S Z j) : Advance S R W k d C := by
  have hr0 : 0 < r := by linarith only [hr]
  have hlr : 0 ≤ log r := log_nonneg hr
  have hWp : 0 < (W : ℝ) := Nat.cast_pos.mpr ((h.pos.trans hu).trans hw.reach)
  have hZp : 0 < (Z : ℝ) := hWp.trans_le (by exact_mod_cast hZ)
  have ht : 0 < exponent S W := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hw.k_large h.frame))
  have hcost : log Z ≤ log W + A * log r := by
    have h1 := log_le_log hZp hZ'
    rw [log_mul (by positivity) hWp.ne', log_pow] at h1
    linarith only [h1]
  have key : ∀ i : ℕ, k ≤ i → i ≤ Fintype.card V → ExactAt S Z i →
      score S W k + log r ≤ score S Z i → Advance S R W k d C := by
    intro i h1 h2 h3 h4
    refine ⟨Z, i, ⟨hw.reach.trans hZ, hw.lower.trans h1, h2, h3⟩, by linarith only [h4, hd], ?_⟩
    have h5 : log r ≤ score S Z i - score S W k := by linarith only [h4]
    have h6 := mul_le_mul hC h5 hlr ((Nat.cast_nonneg A).trans hC)
    linarith only [hcost, h6]
  rcases hs with h1 | ⟨h1, h2, h3⟩
  · refine key k le_rfl hw.upper (hw.law.mono hZ) ?_
    have h2 : r * exponent S W ≤ exponent S Z := by
      rw [exponent_iff h.frame.pos, exponent, mul_assoc, div_mul_cancel₀ _ h.frame.pos.ne', ball_eq]
      exact h1
    have h3 := log_le_log (mul_pos hr0 ht) h2
    rw [log_mul hr0.ne' ht.ne'] at h3
    unfold score
    linarith only [h3]
  · have h4 : (k : ℝ) ≤ j := (le_mul_of_one_le_left hk.le hr).trans h1
    refine key j (by exact_mod_cast h4) h2 h3 ?_
    have h5 := log_le_log (mul_pos hr0 hk) h1
    rw [log_mul hr0.ne' hk.ne'] at h5
    have h6 := log_le_log ht (exp_mono S h.frame.large hZ)
    unfold score
    linarith only [h5, h6]

/-- The improvement hypothesis of the step, in the source's terms. -/
def Improve {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U A : ℕ) (ρ : ℝ) : Prop :=
  ∀ W k : ℕ, U * Fintype.card V ^ A ≤ W → mark (Fintype.card V) ≤ k →
    (k : ℝ) ≤ gate (Fintype.card V) → exponent S W ≤ gate (Fintype.card V) → ExactAt S W k →
    ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ) → ¬Small S (30 * W) →
    (Many S W ∨ ¬Many S (30 * W)) → ∀ (R : ℕ) (d C : ℝ), U ≤ R → d ≤ log (1 + 1 / 10 ^ 6) → (A : ℝ) ≤ C →
    Phase S R W k → Advance S R W k d C

theorem run {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U R A : ℕ}
    {ρ D : ℝ} (h : Start S U) (hu : U ≤ R) (hp : 0 < ρ) (hp' : ρ ≤ 1 / 10 ^ 6)
    (hi : Improve S U A ρ) (hD : 401 ≤ D)
    (hc : ∀ W, R ≤ W → Many S W ∨ ¬Many S (30 * W) ∨ Covers S (PolyDiam.radius (Fintype.card V) W D)) :
    Covers S (PolyDiam.radius (Fintype.card V) R
      ((A : ℝ) + 2 + (2 * (A + log 30 / log (1 + ρ)) + max D exitCost))) := by
  obtain ⟨hu', hlog, he⟩ := prepare_phase h hu A
  have hr := h.pos.trans hu
  have hl : 0 < log (1 + ρ) := log_pos (by linarith only [hp])
  have h30 : 0 ≤ log 30 / log (1 + ρ) := div_nonneg (log_nonneg (by norm_num)) hl.le
  apply Covers.mono _ (radius_cost h.frame hr (hr.trans hu') hlog le_rfl)
  apply iteration h (hu.trans hu') he hl (by positivity)
  intro W k hw ht
  have hW := hu'.trans hw.reach
  have hW' := hr.trans hW
  by_cases hg : ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  · by_cases small : Small S (30 * W)
    · refine Or.inl ((rad_small h.frame (by omega) small).mono
        ((factor_thirty h.frame hW').trans ?_))
      exact radius_cost h.frame hW' hW' (by linarith only [mul_nonneg le_rfl h.frame.pos.le] :
        log (W : ℝ) ≤ log W + 0 * log (Fintype.card V)) (by linarith only [hD])
    have hn : 1 ≤ Fintype.card V := le_trans (by decide) h.frame.nine_le
    have hb : U * Fintype.card V ^ A ≤ W :=
      (Nat.mul_le_mul hu (Nat.pow_le_pow_right hn (by omega : A ≤ A + 2))).trans hw.reach
    obtain ⟨hk, ht'⟩ := slow_small h (hu.trans hu') hw ht
    have go : Many S W ∨ ¬Many S (30 * W) → Advance S (R * Fintype.card V ^ (A + 2)) W k
        (log (1 + ρ)) (A + log 30 / log (1 + ρ)) := fun hm =>
      hi W k hb hw.lower hk ht' hw.law hg small hm _ _ _ (hu.trans hu')
        (log_le_log (by linarith only [hp]) (by linarith only [hp'])) (le_add_of_nonneg_right h30) hw
    rcases hc W hW with h1 | h1 | h1
    · exact Or.inr (go (Or.inl h1))
    · exact Or.inr (go (Or.inr h1))
    · exact Or.inl h1
  · refine Or.inr (advance_mass h (hu.trans hu') hw (by decide : 1 ≤ 30) (by positivity) ?_ le_rfl ?_)
    · rw [add_mul, div_mul_cancel₀ _ hl.ne', Nat.cast_ofNat]
      exact le_add_of_nonneg_left (by positivity)
    · rw [exp_log (by linarith only [hp])]
      exact volume_gain h.frame (le_of_not_ge hg)

theorem K1_of {ρ : ℝ} (hρ : ρ = 1 / 10 ^ 746) (hp : 0 < ρ) (hp' : ρ ≤ 1 / 10 ^ 6) :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1.H1 := by
  intro A
  let D : ℝ := A + 2 + (2 * (A + log 30 / log (1 + ρ)) + max 401 exitCost)
  let E : ℝ := A + 2 + (2 * (A + log 30 / log (1 + ρ)) + max (1 + D) exitCost)
  have h30 : 0 ≤ log 30 / log (1 + ρ) :=
    div_nonneg (log_nonneg (by norm_num)) (log_pos (by linarith only [hp])).le
  have hD : 400 ≤ D := by
    have h1 : (401 : ℝ) ≤ max 401 exitCost := le_max_left _ _
    have h2 := Nat.cast_nonneg (α := ℝ) A
    unfold D
    linarith only [h1, h2, h30]
  refine ⟨⌈exp (exp 100000)⌉₊ + ⌈E⌉₊, ?_⟩
  intro V _ _ S U n m b F Ex hC hU hs h9 hv hl hstep
  have h := start_of (Nat.ceil_le.mp (le_trans (by omega) hC)) hU hs h9 hv hl
  have hn : 1 ≤ Fintype.card V := le_trans (by decide) h.frame.nine_le
  have hi : Improve S U A ρ := by
    intro W k h1 h2 h3 h4 h5 h6 h7 h8 R d C hu hd hAC hw
    obtain ⟨r, Z, j, a1, a2, a3, a4⟩ := hstep W k h1 h2 h3 ((gate_iff h.frame.pos).mp h4)
      ((exact_iff _ _ _).mp h5) (by simpa only [ball_eq, hρ] using h6)
      (fun g g1 g2 => by
        by_contra hh
        exact h7 ((small_iff S (30 * W)).mpr ⟨g, g1, g2, by omega⟩))
      (h8.imp (many_iff _ _).mp (fun hh hh' => hh ((many_iff _ _).mpr hh')))
    have r1 : 1 ≤ r := le_trans (by norm_num) a1
    have r2 : d ≤ log r := hd.trans (log_le_log (by norm_num) a1)
    rcases a4 with b1 | ⟨b1, b2, b3⟩
    · exact advance_of (j := j) h hu hw r1 r2 hAC a2 a3 (Or.inl b1)
    · exact advance_of h hu hw r1 r2 hAC a2 a3 (Or.inr ⟨b1, b2, (exact_iff _ _ _).mpr b3⟩)
  have many : ∀ R, U ≤ R → Many S R → Covers S (PolyDiam.radius (Fintype.card V) R D) := by
    rintro R hR ⟨g, g1, g2⟩
    exact run h hR hp hp' hi le_rfl fun W hW => Or.inl ⟨g, ball_mono hW g1, g2⟩
  have key := run h le_rfl hp hp' hi (by linarith only [hD] : 401 ≤ 1 + D) fun W hW => by
    by_cases hm : Many S (30 * W)
    · exact Or.inr (Or.inr ((many _ (by omega) hm).mono (factor_thirty h.frame (hU.trans hW))))
    · exact Or.inr (Or.inl hm)
  refine covers_iff.mp (key.mono ?_)
  unfold PolyDiam.radius
  refine Nat.floor_le_of_le ?_
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg U)
  rw [← exp_log_nat hn]
  refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.frame.pos.le)
  push_cast
  exact (Nat.le_ceil E).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end BabaiDiameter.Br

theorem OMA.solution :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1.H1 :=
  BabaiDiameter.Br.K1_of rfl (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))

