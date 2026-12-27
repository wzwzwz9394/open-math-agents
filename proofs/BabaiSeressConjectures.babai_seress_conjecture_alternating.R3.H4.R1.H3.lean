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
open Finset
namespace HarmonicFill
variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]
def Harmonic (f : (ι → α) → ℝ) : Prop :=
  ∀ i z, ∑ a, f (Function.update z i a) = 0
variable [DecidableEq α]
def Supported (Y : Finset α) (f : (ι → α) → ℝ) : Prop :=
  ∀ z, f z ≠ 0 → Function.Injective z ∧ ∀ i, z i ∉ Y
variable {κ J : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J]
def splitTuple (e : J ⊕ ι ≃ κ) (α : Type*) :
    (κ → α) ≃ (J → α) × (ι → α) :=
  (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J ι α)
omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
    [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J] in
private lemma fixed_entry (e : J ⊕ ι ≃ κ) (y : J → α) (z : ι → α) (j : J) :
    (splitTuple e α).symm (y, z) (e (.inl j)) = y j := by
  simp [splitTuple]
omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
    [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J] in
private lemma free_entry (e : J ⊕ ι ≃ κ) (y : J → α) (z : ι → α) (i : ι) :
    (splitTuple e α).symm (y, z) (e (.inr i)) = z i := by
  simp [splitTuple]
def row (e : J ⊕ ι ≃ κ) (f : (κ → α) → ℝ) (y : J → α) (z : ι → α) : ℝ :=
  f ((splitTuple e α).symm (y, z))
omit [Fintype ι] [DecidableEq α] [Fintype κ] [DecidableEq J] [Fintype J] in
lemma row_harmonic {f : (κ → α) → ℝ} (hf : Harmonic f)
    (e : J ⊕ ι ≃ κ) (y : J → α) : Harmonic (row e f y) := by
  intro i z
  refine Eq.trans ?_ (hf (e (.inr i)) ((splitTuple e α).symm (y, z)))
  apply sum_congr rfl
  intro a _
  apply congrArg f
  funext j
  obtain ⟨q, rfl⟩ := e.surjective j
  cases q with
  | inl t =>
    rw [fixed_entry, Function.update_of_ne (by simp), fixed_entry]
  | inr t =>
    by_cases ht : t = i
    · subst t; rw [free_entry, Function.update_self, Function.update_self]
    · rw [free_entry, Function.update_of_ne ht, Function.update_of_ne (by simp [ht]), free_entry]
omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq κ] [DecidableEq J] [DecidableEq ι] in
lemma row_supported {f : (κ → α) → ℝ} (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (e : J ⊕ ι ≃ κ) (y : J → α) : Supported (univ.image y) (row e f y) := by
  intro z h
  have inj := hz ((splitTuple e α).symm (y, z)) h
  constructor
  · intro i j he
    have heq := inj ((free_entry e y z i).trans (he.trans (free_entry e y z j).symm))
    exact Sum.inr.inj (e.injective heq)
  · intro i hi
    obtain ⟨j, _, he⟩ := mem_image.mp hi
    have heq := inj ((fixed_entry e y z j).trans (he.trans (free_entry e y z i).symm))
    exact Sum.inl_ne_inr (e.injective heq)
end HarmonicFill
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
variable {V : Type*} {t s D : ℕ}
abbrev Tuple (V : Type*) (s : ℕ) := Fin s ↪ V
def onTuple (s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Tuple V s) :=
  (Equiv.refl (Fin s)).embeddingCongr g
end
end LowDegree
end
end BabaiDiameter
namespace BabaiDiameter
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
def harmonic (X : A → J → α) (x : A) (f : (I → α) → ℝ) : Prop :=
  (∀ z, ¬ valid (X x) z → f z = 0) ∧
  (∀ z i, ∑ y, f (Function.update z i y) = 0)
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
theorem uniformWeight_sum [Fintype G] [Nonempty G] :
    (∑ g : G, uniformWeight G g) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]
variable [Fintype G] [Fintype X]
variable [Group G]
theorem onTuple_mul (D : ℕ) (g h : Equiv.Perm V) (z : Tuple V D) :
    onTuple D (g*h) z = onTuple D g (onTuple D h z) :=
  Function.Embedding.ext fun _ => rfl
theorem onTuple_one (D : ℕ) (z : Tuple V D) :
    onTuple D (1 : Equiv.Perm V) z = z :=
  Function.Embedding.ext fun _ => rfl
variable [Fintype V] [DecidableEq V]
end
end LowDegree
end
section
open Finset HarmonicFill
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
namespace Complement
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}
def outside (x : Fin i ↪ V) : Finset V := (univ.image x)ᶜ
def restrict (x : Fin i ↪ V) (f : (Fin s → V) → ℝ)
    (z : Fin s → ↥(outside x)) : ℝ := f (fun a => (z a).val)
theorem card (x : Fin i ↪ V) : Fintype.card ↥(outside x) = Fintype.card V - i := by
  rw [Fintype.card_coe, outside, card_compl, card_image_of_injective _ x.injective,
    card_univ, Fintype.card_fin]
theorem mem_outside {x : Fin i ↪ V} {a : V} :
    a ∈ outside x ↔ ∀ j, a ≠ x j := by
  simp [outside, eq_comm]
variable {x : Fin i ↪ V} {f : (Fin s → V) → ℝ}
omit [DecidableEq V] in
private theorem valid_of_ne
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f)
    {z : Fin s → V} (hz : f z ≠ 0) : PrefixMixing.valid x z := by
  by_contra h
  exact hz (hf.1 _ h)
theorem support
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    ∀ z, restrict x f z ≠ 0 → Function.Injective z := by
  intro z hz a b hab
  have h := valid_of_ne hf (z := fun t => (z t).val) hz
  exact h.1 (congrArg Subtype.val hab)
theorem harmonic
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    HarmonicFill.Harmonic (restrict x f) := by
  intro j z
  let u : Fin s → V := fun t => (z t).val
  calc
    _ = ∑ a ∈ outside x, f (Function.update u j a) := by
      refine sum_bij' (fun a _ => a.val) (fun a ha => ⟨a,ha⟩)
        (fun a _ => a.property) (fun _ _ => mem_univ _) (fun _ _ => rfl)
        (fun _ _ => rfl) ?_
      intro a _
      unfold restrict
      apply congrArg f
      funext t
      by_cases h : t = j <;> simp [h, u]
    _ = ∑ a, f (Function.update u j a) := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      by_contra hne
      apply ha
      apply mem_outside.mpr
      intro k
      simpa only [Function.update_self] using (valid_of_ne hf hne).2 j k
    _ = 0 := hf.2 u j
end
end Complement
end
section
open Finset LowDegree PrefixMixing
namespace MatrixTransfer
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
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
def prefixRow (x : Tuple V i) : Fin i → V := x
variable {G C : Type*} [Fintype G] [Fintype C]
end
end MatrixTransfer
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
open Finset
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
end
end WordBall
end
section
open Finset LowDegree
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m : ℕ}
theorem label_card (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (Tuple V m) = (Fintype.card V).descFactorial m := by
  unfold Tuple
  rw [Fintype.card_embedding_eq,Fintype.card_fin]
end
end WordBall
end
section
open Finset LowDegree _root_.BabaiDiameter.Complement MatrixTransfer
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m i s : ℕ}
def exponent (S : Finset (Equiv.Perm V)) (W : ℕ) : ℝ :=
  Real.log (ball S W).card / Real.log (Fintype.card V)
end
end WordBall
end
section
namespace Accuracy
open Finset LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
def Accurate (D : ℕ) (σ : Equiv.Perm V → ℝ) : Prop :=
  ∀ z : Tuple V D, (∑ t : Tuple V D,
    |(∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
      (Fintype.card (Tuple V D) : ℝ)⁻¹|) / 2 ≤ Real.exp (-10 * D)
end Accuracy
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
def reverse (p : Prob V) : Prob V where
  w g := p.w g⁻¹
  nonneg _ := p.nonneg _
  total := (Equiv.sum_comp (Equiv.inv _) p.w).trans p.total
theorem Supported.reverse (hp : p.Supported S R) (hs : ∀ g ∈ S, g⁻¹ ∈ S) :
    p.reverse.Supported S R := by
  intro g hg
  simpa only [inv_inv] using WordBall.inv_mem hs (hp g⁻¹ hg)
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
end Law.Prob
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Ten
open Finset LowDegree Law
theorem overlap {X : Type*} [Fintype X] [Nonempty X] (a b : X → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hea : ∑ z, |a z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8)
    (heb : ∑ z, |b z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8) :
    1 / (2 * (Fintype.card X : ℝ)) ≤ ∑ z, a z * b z := by
  let c := (Fintype.card X : ℝ)⁻¹
  let d (z : X) := min (a z) (b z)
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : 3/4 ≤ ∑ z, d z := calc
    _ ≤ ∑ z, (c - |a z - c| - |b z - c|) := by
      unfold c
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hn.ne']
      linarith only [hea,heb]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => le_min ?_ ?_
      · linarith only [neg_le_abs (a z - c), abs_nonneg (b z - c)]
      · linarith only [neg_le_abs (b z - c), abs_nonneg (a z - c)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hprod : (∑ z, d z ^ 2) ≤ ∑ z, a z * b z := by
    refine sum_le_sum fun z _ => ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (ha z) (hb z)) (ha z)
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hmass 2, hcs,
    mul_le_mul_of_nonneg_left hprod hn.le]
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
theorem collision (p : Prob V) (x y : Tuple V k) :
    (p.thenP p.reverse).imageMass x y = ∑ z, p.imageMass x z * p.imageMass y z := by
  have h (z : Tuple V k) :
      p.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = p.imageMass y z :=
    (image_indicator p.reverse z y).symm.trans (reverse_image p z y)
  rw [image_indicator, Prob.E_thenP]
  simp only [onTuple_mul, h]
  exact p.E_image x (p.imageMass y)
theorem mixing {S : Finset (Equiv.Perm V)} {k R : ℕ} {p : Prob V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S R) (he : p.Err k (1/8)) :
    ∃ u : Prob V, u.Supported S (2*R) ∧ ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ u.imageMass x y := by
  refine ⟨p.thenP p.reverse, ?_, ?_⟩
  · rw [two_mul]
    exact hp.thenP (hp.reverse hs)
  · intro x y
    let : Nonempty (Tuple V k) := ⟨x⟩
    rw [collision]
    have herr := (Prob.err_iff p k _).mp he
    exact overlap _ _ (image_nonneg p x) (image_nonneg p y) (herr x) (herr y)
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
namespace Sixteen
open Finset WordBall LowDegree
noncomputable section
variable {L : ℝ} {a b W R c : ℕ}
lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log n) : 2 ≤ n := by
  by_contra! h
  have hu : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL, Real.log_nonpos (Nat.cast_nonneg n) hu]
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
section
open Finset LowDegree Law Law.Prob Ten
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W U D : ℕ} {σ : Prob V}
theorem reach_mass {R : ℕ} {u : Prob V} (hu : u.Supported S R)
    (hmin : ∀ x y : Tuple V D,
      1 / (2 * (Fintype.card (Tuple V D) : ℝ)) ≤ u.imageMass x y) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S R, ∀ i, g (p i) = q i := by
  intro p q
  have hc : 0 < (Fintype.card (Tuple V D) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hpos : 0 < u.imageMass p q := lt_of_lt_of_le (by positivity) (hmin p q)
  obtain ⟨g,hg,he⟩ : ∃ g ∈ ball S R, onTuple D g p = q := by
    by_contra! hnone
    apply hpos.ne'
    refine sum_eq_zero fun g _ => ?_
    split
    · rename_i he
      by_contra hg
      exact hnone g (hu g hg) he
    · exact rfl
  exact ⟨g,hg,fun i => congrArg (fun t : Tuple V D => t i) he⟩
theorem reach_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hd : 1 ≤ D)
    (hσ : σ.Supported S U) (hmix : Accuracy.Accurate D σ.w) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S (2*U), ∀ i, g (p i) = q i := by
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hlow : 16 ≤ Real.exp (10 * D) := calc
    _ = (4 : ℝ)^2 := by norm_num
    _ ≤ Real.exp (5 * D)^2 :=
      pow_le_pow_left₀ (by norm_num)
        (le_trans (by linarith only [hd']) (Real.add_one_le_exp _)) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have he : 2 * Real.exp (-10 * D) ≤ 1/8 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hlow]
  have herr : σ.Err D (1/8) := fun x f hf => (((accurate_iff σ D).mp hmix) x f hf).trans he
  obtain ⟨u,hu,hmin⟩ := Ten.mixing hs hσ herr
  exact reach_mass hu hmin
end
end WordBall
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
open Finset WordBall LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def Nine (S : Finset (Equiv.Perm V)) : Prop :=
  ∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)),
    ∀ i, g (p i) = q i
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
section
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}
def Close (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ ε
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
section
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {j W N₀ C : ℕ} {S : Finset (Equiv.Perm V)}
lemma n_of_log (n : ℕ) (hL : 100000000 ≤ Real.log n) : 100000000 ≤ n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (Sixteen.two_le n hL))
  exact_mod_cast (show (100000000:ℝ) ≤ n by linarith only [hL,Real.log_le_sub_one_of_pos hn])
end
end Five
end
section
namespace Five
open Finset Law
open scoped Classical
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] {s m C : ℕ}
def trials (w : J → ℝ) (a : Fin s → J) := ∏ i, w (a i)
end
end Five
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace RotationWord
noncomputable section
abbrev Rot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃ₗᵢ[ℝ] E
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end
end RotationWord
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {e : ℝ} {k : ℕ}
def LocalOn (S : Finset V) (F : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h
theorem err_of_close (hc : Five.Close σ k e) : σ.Err k e := by
  rw [err_iff]
  intro x
  let n := Fintype.card (Tuple V k)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => e) ?_) ?_
  · intro y _
    change (n:ℝ) * |σ.imageMass x y - (n:ℝ)⁻¹| ≤ e
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,mul_inv_cancel₀ hn.ne']
    exact hc x y
  · rw [sum_const,card_univ,nsmul_eq_mul]
theorem local_transfer (hσ : σ.Err k e) {S : Finset V} (hs : S.card ≤ k)
    (hn : k ≤ Fintype.card V) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E F - (unif V).E F| ≤ e := by
  let a := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Tuple V S.card := a.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun y : Tuple V S.card => ExtendTuples.extend x y
  have eqn : (fun g : Perm V => F (p (onTuple S.card g x))) = F := by
    funext g
    refine hF _ _ fun z hz => ?_
    obtain ⟨i,hi⟩ := a.surjective ⟨z,hz⟩
    have hx : x i = z := congrArg Subtype.val hi
    rw [← hx]
    exact hp _ i
  have h := hσ.mono hs hn x (fun y => F (p y)) fun _ => hb _
  rwa [eqn] at h
end
end Four.Dist
end
end BabaiDiameter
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
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem power_fixes (h : Perm V) (x : V) (m : ℕ) :
    (h^m) x = x ↔ orderOf (h.cycleOf x) ∣ m := by
  rw [← h.cycleOf_pow_apply_self x m,orderOf_dvd_iff_pow_eq_one]
  by_cases hx : h x = x
  · simp [(h.cycleOf_eq_one_iff).mpr hx]
  · exact ((h.isCycle_cycleOf hx).pow_eq_one_iff'
      (show h.cycleOf x x ≠ x by rwa [h.cycleOf_apply_self])).symm
theorem period_le (h : Perm V) (x : V) : orderOf (h.cycleOf x) ≤ Fintype.card V := by
  by_cases hx : h x = x
  · rw [(h.cycleOf_eq_one_iff).mpr hx,orderOf_one]
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  · rw [(h.isCycle_cycleOf hx).orderOf]
    exact card_le_univ _
theorem period_class (h : Perm V) (m : ℕ) (x : V) (hx : x ∉ (h^m).support) :
    orderOf (h.cycleOf x) ≤
      ((((h^m).support)ᶜ).filter fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)).card := by
  by_cases he : h x = x
  · have hmem : x ∈ (((h^m).support)ᶜ).filter
        (fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)) :=
      mem_filter.mpr ⟨mem_compl.mpr hx,rfl⟩
    exact le_trans (by rw [(h.cycleOf_eq_one_iff).mpr he,orderOf_one] : orderOf (h.cycleOf x) ≤ 1)
      (card_pos.mpr ⟨x,hmem⟩)
  · refine (h.isCycle_cycleOf he).orderOf.le.trans (card_le_card ?_)
    intro y hy
    have hy' := (Perm.mem_support_cycleOf_iff.mp hy).1.cycleOf_eq
    have hd := (power_fixes h x m).mp (Perm.notMem_support.mp hx)
    have hdy : orderOf (h.cycleOf y) ∣ m := by rw [← hy']; exact hd
    exact mem_filter.mpr ⟨mem_compl.mpr (Perm.notMem_support.mpr
      ((power_fixes h y m).mpr hdy)),congrArg orderOf hy'.symm⟩
end Seventeen
end
section
namespace Seventeen
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U T : Finset V} {R c : ℕ} {h : Perm V}
theorem word_power (hh : h ∈ ball S R) (m : ℕ) : h^m ∈ ball S (R*m) := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem S _
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact mul_mem ih hh
end Seventeen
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
end
section
namespace BabaiDiameter
theorem sum_le_sum_of_injOn {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    {f : ι → ℝ} {g : κ → ℝ} (e : ι → κ) (he : Set.InjOn e ↑s) (hst : s.image e ⊆ t)
    (h : ∀ i ∈ s, f i ≤ g (e i)) (h0 : ∀ j ∈ t, j ∉ s.image e → 0 ≤ g j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j :=
  (Finset.sum_le_sum h).trans ((Finset.sum_image he).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hst h0))
section
namespace Hexagon.Middle
open Equiv Real WordBall Sixteen
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {f : Perm V} {W D : ℕ} {H : ℝ}
noncomputable def target (n : ℕ) := exp (log n/log (log n))
end Hexagon.Middle
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Induct
open Real WordBall Equiv Sixteen
noncomputable section
structure Frame {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)
  logs : 100000 ≤ log (log (Fintype.card V))
def base (n : ℕ) := ⌈(100/alpha)*log n⌉₊
def mark (n : ℕ) := ⌈log n^4⌉₊
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R W : ℕ} {A B C H : ℝ}
theorem Frame.nine_le (h : Frame S) : 9 ≤ Fintype.card V :=
  le_trans (by decide) h.degree
theorem Frame.pos (h : Frame S) : 0 < log (Fintype.card V) := by
  linarith only [h.large]
end
end Hexagon.Induct
end
section
namespace Hexagon.Middle
open Equiv Finset Real WordBall LowDegree
theorem many_lengths {n m : ℕ} (hL : 100000000 ≤ log n)
    (hm : m = ⌈10*log n⌉₊) :
    n < Nat.lcmUpto m ∧ m^2 ≤ ⌈log n^4⌉₊ := by
  have hp : 0 < log n := by linarith only [hL]
  have hl : 10*log n ≤ (m:ℝ) := hm.symm ▸ Nat.le_ceil _
  constructor
  · have hn : (0:ℝ) < n := Nat.cast_pos.mpr
      ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hL))
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((m:ℝ)+1)/4)
    rw [log_div (by positivity) (by norm_num)] at hlog
    have hg := Chebyshev.psi_ge m
    rw [Chebyshev.psi_eq_log_lcmUpto] at hg
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply (log_lt_log_iff hn (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))).mp
    linarith only [hl,hL,hg,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]
  · have hs : (m:ℝ) ≤ (log n)^2 := by
      rw [hm]
      have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * log n by positivity)
      nlinarith only [h,hL]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
      ((show ((log n)^2)^2 = log n^4 by ring).le.trans (Nat.le_ceil _))
abbrev Blocks (m : ℕ) := Σ i : Fin m, Fin (i.val+1)
theorem blocks_fit (m : ℕ) : Fintype.card (Blocks m) ≤ m^2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin m, m := sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact i.isLt
    _ = m^2 := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W D m : ℕ}
omit [Fintype V] [DecidableEq V] in
open Fin.NatCast in
theorem forced_order (e : Blocks m ↪ V) (g : Perm V)
    (hg : ∀ (i : Fin m) (j : Fin (i.val+1)), g (e ⟨i,j⟩) = e ⟨i,j+1⟩) :
    Nat.lcmUpto m ∣ orderOf g := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  let i : Fin m := ⟨d-1, by omega⟩
  have h (k : ℕ) : (g^k) (e ⟨i,0⟩) = e ⟨i,(Nat.cast k:Fin (i.val+1))⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : (Nat.cast k : Fin (i.val + 1)) + 1 = Nat.cast (k+1) := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast,Fin.val_one',← Nat.add_mod]
      rw [pow_succ',Perm.mul_apply,ih,hg,hsucc]
  have hp := h (orderOf g)
  rw [pow_orderOf_eq_one,Perm.one_apply] at hp
  have ht : (Nat.cast (orderOf g) : Fin (i.val+1)) = 0 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hp.symm)).2
  have ha := Fin.natCast_eq_zero.mp ht
  rwa [show i.val+1 = d by unfold i; simp; omega] at ha
end Hexagon.Middle
end
section
namespace Hexagon.Induct
open Equiv Finset Real WordBall Middle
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
theorem exponent_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {a : ℝ}
    (h : 0 < log (Fintype.card V)) :
    a ≤ exponent S W ↔ a * log (Fintype.card V) ≤ log #((insert 1 S) ^ W) := by
  rw [← ball_eq, exponent, le_div_iff₀ h]
end Br
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace PolyDiam
open Real Equiv WordBall Sixteen Hexagon Hexagon.Induct Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def tau : ℝ := 1 / 10^160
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
structure Sparse (S : Finset (Perm V)) (U W k b : ℕ) (ρ : ℝ) : Prop extends Start S U where
  budget : U * (Fintype.card V)^b ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ)/10000)
  smallT : exponent S W ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ)/10000)
  precision : ExactAt S W k
  growth : ((ball S (30*W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  few : ¬ Many S (30 * W)
def SparseStep (b M n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b ρ →
    ExactAt S (M * W) (k + k / 100000)
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
lemma ExactAt.mono (h : ExactAt S U k) (hw : U ≤ W) : ExactAt S W k := by
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,fun g hg => ball_mono hw (hq g hg),he⟩
end
end PolyDiam
end
section
namespace PolyDiam
open Real Equiv WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
def gate (n : ℕ) := (n:ℝ)^((1:ℝ)/10000)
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
end
end PolyDiam
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace PolyWalk
open RotationWord Real Finset Five
open scoped RealInnerProductSpace
noncomputable section
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def draw (U : I → Rot E) (Y : I → E) : ∀ j : ℕ, (Fin j → I) → E
  := Nat.rec (motive := fun j => (Fin j → I) → E) (fun _ => 0) fun j prev q =>
    Y (q (Fin.last j)) + U (q (Fin.last j)) (prev (fun i => q i.castSucc))
variable (U : I → Rot E) (Y : I → E)
variable [Fintype I] (w : I → ℝ)
def V (j : ℕ) (Q : E →ₗ[ℝ] E) := ∑ q, trials w q * ‖Q (draw U Y j q)‖^2
def after (Q : E →ₗ[ℝ] E) (a : I) := Q.comp (U a).toLinearEquiv.toLinearMap
end
end PolyWalk
end
section
namespace PolyWalk
open RotationWord Real Finset Five
open scoped RealInnerProductSpace
noncomputable section
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ} {h : ℝ}
def momentSum (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  ∑ i ∈ range t, V U Y w (i+1) Q
def moment (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  momentSum U Y w t Q / (2*(t:ℝ)^2)
end
end PolyWalk
end
end BabaiDiameter
namespace BabaiDiameter
section
section
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def form (i s : ℕ) (p : Prob V) (v u : Tuple V i → (Fin s → V) → ℝ) : ℝ :=
  p.E fun g => ∑ P, ∑ z, v P z * u (onTuple i g P) (postperm (Fin s) g z)
def PrefixBound (i : ℕ) (p : Prob V) (δ : ℝ) : Prop :=
  ∀ x y : Tuple V i → ℝ, (∑ P, x P ^ 2) ≤ 1 → (∑ P, y P ^ 2) ≤ 1 →
    |p.E (fun g => ∑ P, x P * y (onTuple i g P)) -
      (Prob.unif V).E (fun g => ∑ P, x P * y (onTuple i g P))| ≤ δ
def RowBound (i s : ℕ) (p : Prob V) (ε : ℝ) : Prop :=
  ∀ v u : Tuple V i → (Fin s → V) → ℝ,
    (∀ P, harmonic prefixRow P (v P)) →
    (∑ P, ∑ z, v P z ^ 2) ≤ 1 → (∑ P, ∑ z, u P z ^ 2) ≤ 1 →
    |form i s p v u| ≤ ε
variable {i s : ℕ} {p : Prob V}
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {j : ℕ} {p : Prob V} {δ : ℝ}
abbrev Vec (V : Type) (j : ℕ) [Fintype V] [DecidableEq V] := Rows (Tuple V j)
def diff (p : Prob V) (g : Perm V) := p.w g - (Prob.unif V).w g
def op (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (onTuple j)
def tr (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (fun g => onTuple j g⁻¹)
def sqOp (j : ℕ) (p : Prob V) := (op j p).comp (tr j p)
theorem tr_pair (x y : Vec V j) :
    inner ℝ (tr j p x) y = inner ℝ x (op j p y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tr, op, Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Tuple V j)))]
  apply sum_congr rfl
  intro g _
  apply Fintype.sum_equiv (onTuple j g⁻¹)
  intro z
  have he : onTuple j g (onTuple j g⁻¹ z) = z := by
    ext a
    exact g.apply_symm_apply (z a)
  rw [he]
  ring
theorem sqSym (j : ℕ) (p : Prob V) : (sqOp j p).IsSymmetric := by
  intro x y
  change inner ℝ (op j p (tr j p x)) y = inner ℝ x (op j p (tr j p y))
  rw [real_inner_comm, ← tr_pair, real_inner_comm, tr_pair]
theorem tr_pair_eq (x y : Vec V j) :
    inner ℝ (tr j p x) y =
      p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
      (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) := by
  rw [tr_pair, PiLp.inner_apply]
  simp only [op, Real.inner_apply, walk_apply, mul_sum]
  rw [sum_comm, Prob.E, Prob.E, ← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [← sub_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by unfold diff; ring
theorem vec_sq {X : Type} [Fintype X] (x : Rows X) :
    ∑ z, x z ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
theorem dot_zero_bound {X : Type} [Fintype X] (x : Rows X) (hd : 0 ≤ δ)
    (h : ∀ y : Rows X, ‖y‖ ≤ 1 → |inner ℝ x y| ≤ δ) : ‖x‖ ≤ δ := by
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hd
  have hn := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne',
    abs_of_pos hn] at hh
  exact hh
theorem bound_scale {X : Type} [Fintype X] {T : Rows X →ₗ[ℝ] Rows X} (x : Rows X)
    (h : ∀ c : ℝ, ‖c • x‖ ≤ 1 → ‖T (c • x)‖ ≤ δ) :
    ‖T x‖ ≤ δ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have he : ‖(‖x‖⁻¹ : ℝ)‖ = ‖x‖⁻¹ := (Real.norm_eq_abs _).trans (abs_of_pos (inv_pos.mpr hn))
  have hh := h ‖x‖⁻¹ (by rw [norm_smul, he, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, norm_smul, he, inv_mul_le_iff₀ hn, mul_comm] at hh
  exact hh
theorem PrefixBound.tr_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖tr j p x‖ ≤ δ * ‖x‖ := by
  apply bound_scale
  intro c hc
  apply dot_zero_bound _ hd
  intro y hy
  rw [tr_pair_eq]
  exact h (c • x).ofLp y.ofLp
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hc)
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hy)
theorem prefix_of_tr (hd : 0 ≤ δ) (h : ∀ x : Vec V j, ‖tr j p x‖ ≤ δ * ‖x‖) :
    PrefixBound j p δ := by
  intro x y hx hy
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  have ha : ‖a‖ ≤ 1 := by
    have hh : ‖a‖ ^ 2 ≤ 1 := (vec_sq a).symm.trans_le hx
    nlinarith
  have hb : ‖b‖ ≤ 1 := by
    have hh : ‖b‖ ^ 2 ≤ 1 := (vec_sq b).symm.trans_le hy
    nlinarith
  rw [← tr_pair_eq a b]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
      ((h a).trans (mul_le_of_le_one_right hd ha)))
theorem PrefixBound.op_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖op j p x‖ ≤ δ * ‖x‖ := by
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [real_inner_comm, ← tr_pair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((h.tr_contract hd y).trans (mul_le_of_le_one_right hd hy)) (norm_nonneg _))
theorem PrefixBound.sq_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖sqOp j p x‖ ≤ δ^2 * ‖x‖ := by
  rw [sq, mul_assoc]
  exact (h.op_contract hd _).trans (mul_le_mul_of_nonneg_left (h.tr_contract hd _) hd)
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}
def full (f : Vec V j) (x : Fin j → V) : ℝ :=
  if h : Function.Injective x then f ⟨x,h⟩ else 0
lemma full_inj (f : Vec V j) (x : Tuple V j) : full f x = f x := dif_pos x.injective
lemma full_nz (f : Vec V j) (x : Fin j → V) (hx : full f x ≠ 0) : Function.Injective x :=
  by_contra fun h => hx (dif_neg h)
lemma full_walk (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V j) (x : Fin j → V) :
    full (walk w (fun g => onTuple j (a g)) f) x =
    ∑ g, w g * full f (a g ∘ x) := by
  by_cases hx : Function.Injective x
  · rw [full,dif_pos hx,walk_apply]
    exact sum_congr rfl fun g _ => congrArg (w g * ·)
      (full_inj f (onTuple j (a g) ⟨x,hx⟩)).symm
  · rw [full,dif_neg hx]
    symm
    apply sum_eq_zero
    intro g _
    have hb : ¬Function.Injective (a g ∘ x) :=
      fun h => hx fun _ _ e => h (congrArg (a g) e)
    rw [full,dif_neg hb,mul_zero]
def ins (r : Fin (j+1)) (z : Fin j → V) (y : V) : Fin (j+1) → V :=
  r.insertNth (α := fun _ => V) y z
omit [DecidableEq V] [Fintype V] in
lemma ins_relabel (r : Fin (j+1)) (z : Fin j → V) (g : Perm V) (y : V) :
    g ∘ ins r z y = ins r (g ∘ z) (g y) := by
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [ins]
  · funext a
    simp [ins,Fin.removeNth]
def delete (r : Fin (j+1)) : Vec V (j+1) →ₗ[ℝ] Vec V j where
  toFun f := WithLp.toLp 2 fun x => ∑ y, full f (ins r x y)
  map_add' f g := by
    ext x
    change ∑ y, full (f+g) (ins r x y) =
      (∑ y, full f (ins r x y)) + ∑ y, full g (ins r x y)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp
  map_smul' c f := by
    ext x
    change ∑ y, full (c • f) (ins r x y) = c * ∑ y, full f (ins r x y)
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp
lemma delete_walk (r : Fin (j+1)) (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V (j+1)) :
    walk w (fun g => onTuple j (a g)) (delete r f) =
    delete r (walk w (fun g => onTuple (j+1) (a g)) f) := by
  ext x
  change (∑ g, w g * ∑ y, full f (ins r (a g ∘ x) y)) =
    ∑ y, full (walk w (fun g => onTuple (j+1) (a g)) f) (ins r x y)
  simp_rw [full_walk,ins_relabel,mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun g _ => (Equiv.sum_comp (a g) (fun y => w g * full f (ins r (a g ∘ x) y))).symm
lemma delete_sq (r : Fin (j+1)) (f : Vec V (j+1)) :
    sqOp j p (delete r f) = delete r (sqOp (j+1) p f) := by
  change op j p (tr j p (delete r f)) = delete r (op (j+1) p (tr (j+1) p f))
  rw [tr, delete_walk r _ (fun g => g⁻¹)]
  exact delete_walk r _ id _
theorem high_harmonic (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    {a : ℝ} {f : Vec V (j+1)} (he : sqOp (j+1) p f = a • f)
    (ha : δ^2 < |a|) : HarmonicFill.Harmonic (full f) := by
  intro r z
  have heq (y : V) : Function.update z r y = ins r (z ∘ r.succAbove) y := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by simp,
      (Function.update_comp_eq_of_forall_ne z y r.succAbove_ne).symm⟩
  simp_rw [heq]
  by_cases hn : Function.Injective (z ∘ r.succAbove)
  · have hh := kernel_of_large_eigen (delete r) (delete_sq r) (h.sq_contract hd) he ha
    exact congrArg (fun t : Vec V j => t ⟨_,hn⟩) hh
  · apply sum_eq_zero
    intro y _
    apply dif_neg
    intro hin
    apply hn
    have hh := hin.comp (Fin.succAbove_right_injective (p:=r))
    simpa only [ins,Function.comp_def,Fin.insertNth_apply_succAbove] using hh
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}
def slice (i s : ℕ) (f : Vec V (i+s)) (P : Tuple V i) : (Fin s → V) → ℝ :=
  HarmonicFill.row finSumFinEquiv (full f) P
lemma slice_harmonic {f : Vec V (i+s)} (hf : HarmonicFill.Harmonic (full f))
    (P : Tuple V i) : harmonic prefixRow P (slice i s f P) := by
  refine ⟨?_, fun z a => row_harmonic hf finSumFinEquiv P a z⟩
  intro z hz
  by_contra he
  have hs := row_supported (full_nz f) finSumFinEquiv P z he
  exact hz ⟨hs.1, fun a b hab => hs.2 a (mem_image.mpr ⟨b,mem_univ _,hab.symm⟩)⟩
lemma sum_slices (i s : ℕ) (f : (Fin (i+s) → V) → ℝ)
    (hf : ∀ x, ¬Function.Injective x → f x = 0) :
    (∑ P : Tuple V i, ∑ z : Fin s → V, HarmonicFill.row finSumFinEquiv f P z) =
    ∑ x : Tuple V (i+s), f x := by
  rw [← inj_sum f _ (fun _ => rfl) hf, ← (splitTuple finSumFinEquiv V).symm.sum_comp f,
      Fintype.sum_prod_type]
  symm
  apply inj_sum _ _ (fun _ => rfl)
  intro y hy
  apply sum_eq_zero
  intro z _
  apply hf
  intro he
  apply hy
  intro a b hab
  have eq : finSumFinEquiv (Sum.inl a : Fin i ⊕ Fin s) =
      finSumFinEquiv (Sum.inl b) := he (by simp [splitTuple, hab])
  exact Sum.inl.inj (finSumFinEquiv.injective eq)
lemma slice_sq (i s : ℕ) (f : Vec V (i+s)) :
    ∑ P, ∑ z, slice i s f P z ^ 2 = ‖f‖ ^ 2 := by
  have h := sum_slices i s (fun x => full f x ^ 2) (by
    intro x hx; simp only [full,dif_neg hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow])
  simp only [full_inj] at h
  exact h.trans (vec_sq f)
omit [Fintype V] [DecidableEq V] in
lemma combined_move (g : Perm V) (P : Fin i → V) (z : Fin s → V) :
    g ∘ ((splitTuple finSumFinEquiv V).symm (P,z)) =
    (splitTuple finSumFinEquiv V).symm (g ∘ P, g ∘ z) := by
  funext j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
  cases a <;> simp [splitTuple]
lemma slice_form (i s : ℕ) (f u : Vec V (i+s)) (p : Prob V) :
    form i s p (slice i s f) (slice i s u) =
    p.E (fun g => ∑ x, f x * u (onTuple (i+s) g x)) := by
  apply congrArg p.E
  funext g
  have h := sum_slices i s (fun x => full f x * full u (g ∘ x)) (by
    intro x hx; rw [full,dif_neg hx,zero_mul])
  simp only [HarmonicFill.row,combined_move,full_inj] at h
  simp_rw [show ∀ x : Tuple V (i+s), full u (g ∘ x) = u (onTuple (i+s) g x)
    from fun x => full_inj u (onTuple (i+s) g x)] at h
  exact h
theorem harmonic_zero_sum {f : Vec V j} (hj : 1 ≤ j)
    (h : HarmonicFill.Harmonic (full f)) : ∑ x, f x = 0 := by
  classical
  let i : Fin j := ⟨0,hj⟩
  let e := Equiv.funSplitAt i V
  rw [← inj_sum (full f) _ (full_inj f) (fun _ hx => dif_neg hx),
    ← e.symm.sum_comp (full f), Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro y _
  cases isEmpty_or_nonempty V with
  | inl hm => exact sum_of_isEmpty _
  | inr hn =>
    obtain ⟨b⟩ := hn
    have aux (a : V) : Function.update (e.symm (b, y)) i a = e.symm (a, y) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [e, Equiv.funSplitAt]
      · simp [e, Equiv.funSplitAt, hl]
    simpa only [aux] using h i (e.symm (b, y))
lemma uniform_zero_dot {f u : Tuple V j → ℝ} (h : ∑ x, f x = 0) :
    (Prob.unif V).E (fun g => ∑ x, f x * u (onTuple j g x)) = 0 := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  have hh (x : Tuple V j) :
      ∑ g, (Prob.unif V).w g * (f x * u (onTuple j g x)) =
      f x * ∑ y, (Fintype.card (Tuple V j) : ℝ)⁻¹ * u y := by
    rw [← Prob.E_unif x u, Prob.E, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [hh]
  rw [← sum_mul,h,zero_mul]
theorem row_contract (hr : RowBound i s p δ) (hd : 0 ≤ δ) (hs : 1 ≤ s)
    {f : Vec V (i+s)} (hf : HarmonicFill.Harmonic (full f)) :
    ‖tr (i+s) p f‖ ≤ δ * ‖f‖ := by
  apply bound_scale
  intro c hc
  have hcf : HarmonicFill.Harmonic (full (c • f)) := by
    have eq : ∀ x, full (c • f) x = c * full f x := fun x => by
      unfold full; split <;> simp
    intro a z
    simp_rw [eq,← mul_sum,hf a z,mul_zero]
  apply dot_zero_bound _ hd
  intro u hu
  rw [tr_pair_eq,uniform_zero_dot (harmonic_zero_sum (by omega) hcf),sub_zero,← slice_form]
  exact hr _ _ (slice_harmonic hcf) ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hc))
    ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hu))
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}
theorem extend_one (hd : 0 ≤ δ) (h : PrefixBound j p δ)
    (hr : ∃ i s, i+s = j+1 ∧ 1 ≤ s ∧ RowBound i s p δ) :
    PrefixBound (j+1) p δ := by
  have hs : ((tr (j+1) p).comp (op (j+1) p)).IsSymmetric := by
    intro x y
    change inner ℝ (tr (j+1) p (op (j+1) p x)) y =
      inner ℝ x (tr (j+1) p (op (j+1) p y))
    rw [tr_pair,real_inner_comm (tr (j+1) p (op (j+1) p y)),tr_pair,real_inner_comm]
  apply prefix_of_tr hd
  apply bound_of_eigen (sqSym (j+1) p) hs _ (fun _ => rfl) hd
  intro a x he
  rcases le_or_gt |a| (δ^2) with ha|ha
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq,tr_pair]
    change inner ℝ x (sqOp (j+1) p x) ≤ _
    rw [he,real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (sq_nonneg _)
  · have hh := high_harmonic h hd he ha
    obtain ⟨i,s,eq,hs',hr⟩ := hr
    have key : ∀ (l : ℕ), i+s = l → ∀ f : Vec V l, HarmonicFill.Harmonic (full f) →
        ‖tr l p f‖ ≤ δ * ‖f‖ := by
      rintro _ rfl f hf
      exact row_contract hr hd hs' hf
    exact key _ eq x hh
theorem extend_general {m : ℕ} (hd : 0 ≤ δ) (h : PrefixBound k p δ)
    (hr : ∀ j, k < j → j ≤ m → ∃ i s, i+s = j ∧ 1 ≤ s ∧ RowBound i s p δ)
    (hkm : k ≤ m) : PrefixBound m p δ := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ l hkl ih =>
    exact extend_one hd (ih (fun j hj hjl => hr j hj (Nat.le_succ_of_le hjl)))
      (hr _ (Nat.lt_succ_of_le hkl) le_rfl)
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}
theorem op_value (x : Tuple V j) (y : Vec V j) :
    op j p y x = p.E (fun g => y (onTuple j g x)) -
    (Prob.unif V).E (fun g => y (onTuple j g x)) := by
  simp only [op, walk_apply, diff, Prob.E, sub_mul, sum_sub_distrib]
theorem dot_kernel (x y : Tuple V j → ℝ) :
    p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
    (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) =
    ∑ z, ∑ w, (p.imageMass z w - (Fintype.card (Tuple V j):ℝ)⁻¹) * (x z * y w) := by
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  rw [← tr_pair_eq a b,tr_pair,PiLp.inner_apply]
  apply sum_congr rfl
  intro z _
  rw [Real.inner_apply, op_value, Prob.E_diff, mul_sum]
  exact sum_congr rfl fun w _ => by change x z * (_ * y w) = _; ring
theorem prefix_of_close (hd : 0 ≤ δ) (hp : Five.Close p j δ) : PrefixBound j p δ := by
  intro x y hx hy
  rw [dot_kernel]
  let N := (Fintype.card (Tuple V j):ℝ)
  cases isEmpty_or_nonempty (Tuple V j) with
  | inl h => simpa only [sum_of_isEmpty,abs_zero] using hd
  | inr h =>
    have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hl (z w : Tuple V j) : |p.imageMass z w - N⁻¹| ≤ δ / N := by
      rw [le_div_iff₀ hn, mul_comm]
      have h' := hp z w
      have e : |N * (p.imageMass z w - N⁻¹)| ≤ δ := by
        rw [mul_sub,mul_inv_cancel₀ hn.ne']; exact h'
      rwa [abs_mul,abs_of_pos hn] at e
    calc
      _ ≤ ∑ z, ∑ w, δ / N * ((x z)^2 + (y w)^2) / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_))
        rw [abs_mul,mul_div_assoc]
        apply mul_le_mul (hl z w) _ (abs_nonneg _) (by positivity)
        rw [abs_mul]
        nlinarith [sq_nonneg (|x z| - |y w|), sq_abs (x z), sq_abs (y w)]
      _ = (δ / N * (N * (∑ z, x z ^ 2) + N * (∑ w, y w ^ 2))) / 2 := by
        simp only [← sum_div,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,N]
      _ ≤ (δ / N * (N * 1 + N * 1)) / 2 := by gcongr
      _ = δ := by field_simp; ring
theorem precise_prefix (h : Precise p j) :
    PrefixBound j p ((Fintype.card V:ℝ)^(-100*(j:ℝ))) :=
  prefix_of_close (by positivity) (h j le_rfl)
theorem PrefixBound.close (h : PrefixBound j p δ) :
    Five.Close p j (δ * (Fintype.card V:ℝ)^j) := by
  intro z w
  let a (x y : Tuple V j) : ℝ := if y = x then 1 else 0
  have ha (x : Tuple V j) : ∑ y, (a x y)^2 ≤ 1 := by
    simp [a,ite_pow]
  have hh := h _ _ (ha z) (ha w)
  rw [dot_kernel] at hh
  simp only [a,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte] at hh
  let N := (Fintype.card (Tuple V j):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he : N * p.imageMass z w - 1 = (p.imageMass z w - N⁻¹) * N := by
    rw [sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
  rw [he,abs_mul,abs_of_pos hn]
  exact mul_le_mul hh (by unfold N; exact_mod_cast Five.tuple_bound V j)
    hn.le ((abs_nonneg _).trans hh)
theorem PrefixBound.weaken {ε : ℝ} (h : PrefixBound j p δ) (he : δ ≤ ε) : PrefixBound j p ε :=
  fun x y hx hy => (h x y hx hy).trans he
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}
variable {q : Prob V} {ε : ℝ} {W : ℕ} {S : Finset (Perm V)}
theorem op_product (p q : Prob V) (y : Vec V j) :
    op j (p.thenP q) y = op j p (op j q y) := by
  ext x
  rw [op_value, op_value]
  simp_rw [op_value, Prob.E_unif _ (fun t => y t)]
  rw [Prob.E_sub,Prob.E_sub,Prob.E_const,Prob.E_const,sub_sub_sub_cancel_right]
  rw [← Prob.E_unif x y.ofLp, ← Prob.unif_thenP q,Prob.E_thenP,Prob.E_thenP]
  simp only [onTuple_mul,Prob.unif_thenP]
theorem PrefixBound.product (h : PrefixBound j p δ) (hh : PrefixBound j q ε)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) : PrefixBound j (p.thenP q) (δ*ε) := by
  apply prefix_of_tr (mul_nonneg hd he)
  intro x
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [tr_pair,op_product]
  have hl : ‖op j q y‖ ≤ ε := (hh.op_contract he y).trans (mul_le_of_le_one_right he hy)
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm (‖x‖)]
    exact mul_le_mul_of_nonneg_right ((h.op_contract hd _).trans
      (mul_le_mul_of_nonneg_left hl hd)) (norm_nonneg _))
theorem PrefixBound.copies (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Supported S (l*W) ∧ PrefixBound j q (δ^l) := by
  induction l, hl using Nat.le_induction with
  | base => rw [one_mul,pow_one]; exact ⟨p,hw,h⟩
  | succ l _ ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    rw [pow_succ,Nat.succ_mul]
    exact ⟨_,hq.thenP hw,hq'.product h (by positivity) hd⟩
theorem PrefixBound.precise (h : PrefixBound j p δ) (hj : j ≤ Fintype.card V)
    (hc : δ * (Fintype.card V:ℝ)^j ≤ (Fintype.card V:ℝ)^(-100*(j:ℝ))) :
    Precise p j := fun _ hi => Eleven.relative_mono hi hj fun x y => (h.close x y).trans hc
theorem PrefixBound.power (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (hj : j ≤ Fintype.card V) (l : ℕ) (hl : 1 ≤ l)
    (hc : δ^l * (Fintype.card V:ℝ)^j ≤ (Fintype.card V:ℝ)^(-100*(j:ℝ))) :
    ExactAt S (l*W) j := by
  obtain ⟨q,hq,hq'⟩ := h.copies hd hw l hl
  exact ⟨q,hq,hq'.precise hj hc⟩
end
end PolyDiam.ManyStep
end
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
section
namespace BabaiDiameter
section
section
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section
structure Mean (X : Type) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
namespace Mean
variable {X Y : Type} [Fintype X] [Fintype Y]
variable (p : Mean X) (q : Mean Y)
def E (f : X → ℝ) : ℝ := ∑ x, p.w x * f x
theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)
theorem mono_on {f g : X → ℝ} (h : ∀ x, p.w x ≠ 0 → f x ≤ g x) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro x _
  by_cases hh : p.w x = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (h x hh) (p.nn x)
theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g :=
  congrArg p.E (funext h)
theorem const (a : ℝ) : p.E (fun _ => a) = a := by
  rw [E,← sum_mul,p.total,one_mul]
theorem left (a : ℝ) (f : X → ℝ) : p.E (fun x => a * f x) = a * p.E f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _
theorem right (a : ℝ) (f : X → ℝ) : p.E (fun x => f x * a) = p.E f * a := by
  simp only [E,sum_mul,mul_assoc]
theorem add (f g : X → ℝ) : p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E,mul_add,sum_add_distrib]
theorem sub (f g : X → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E,mul_sub,sum_sub_distrib]
theorem swap (f : X → Y → ℝ) :
    p.E (fun x => q.E (fun y => f x y)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
theorem through (f : X → Y → ℝ) :
    p.E (fun x => ∑ y, f x y) = ∑ y, p.E (fun x => f x y) := by
  simp only [E,mul_sum]
  rw [sum_comm]
theorem abs_le (f : X → ℝ) : |p.E f| ≤ p.E (fun x => |f x|) :=
  (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by
    rw [abs_mul,abs_of_nonneg (p.nn x)])
theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  (p.const 0).symm.le.trans (p.mono h)
theorem bounded {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : p.E f ≤ a :=
  (p.mono h).trans_eq (p.const a)
theorem squares (f : X → ℝ) : p.E f ^ 2 ≤ p.E (fun x => f x ^ 2) := by
  have h : p.E (fun x => 2*p.E f*f x - (p.E f)^2) ≤ p.E (fun x => f x ^ 2) :=
    p.mono fun x => by nlinarith only [sq_nonneg (p.E f - f x)]
  rw [sub,left,const] at h
  linarith only [h]
def law {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V) : Mean (Perm V) :=
  ⟨σ.w, σ.nonneg, σ.total⟩
theorem expectation {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
    (f : Perm V → ℝ) : (law σ).E f = σ.E f := rfl
def uniform [Nonempty X] : Mean X where
  w _ := (Fintype.card X:ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hn : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
theorem all [Nonempty X] (f : X → ℝ) :
    uniform.E f = (∑ x, f x) / Fintype.card X := by
  rw [E,div_eq_inv_mul,mul_sum]
  rfl
def pair (t : X → Mean Y) : Mean (X × Y) where
  w xy := p.w xy.1 * (t xy.1).w xy.2
  nn xy := mul_nonneg (p.nn _) ((t _).nn _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,total,mul_one]
theorem pair_E (t : X → Mean Y) (f : X × Y → ℝ) :
    (p.pair t).E f = p.E fun x => (t x).E fun y => f (x,y) := by
  simp only [E,pair,Fintype.sum_prod_type,mul_sum,mul_assoc]
end Mean
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section
variable {V R X : Type} [Fintype V] [Fintype R] [Fintype X] {i s : ℕ}
abbrev Row (V : Type) (s : ℕ) := (Fin s → V) → ℝ
abbrev Rows (V : Type) (i s : ℕ) := Tuple V i → Row V s
def energy (v : Row V s) : ℝ := ∑ z, v z ^ 2
def corr (v u : Row V s) (d : Perm V) : ℝ :=
  ∑ z, v z * u (postperm (Fin s) d z)
lemma corr_shift (v u : Row V s) (γ d : Perm V) :
    corr v u (γ*d) =
      ∑ z, v (postperm (Fin s) d⁻¹ z) * u (postperm (Fin s) γ z) := by
  apply Fintype.sum_equiv (postperm (Fin s) d)
  intro z
  have h : postperm (Fin s) d⁻¹ (postperm (Fin s) d z) = z :=
    (postperm (Fin s) d).symm_apply_apply z
  rw [h]
  rfl
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}
theorem then_reverse_order (q p : Prob V) (f : Perm V → ℝ) :
    (p.thenP q).E f = q.E fun h => p.E fun g => f (h*g) := by
  rw [Prob.E_thenP]
  simp only [Prob.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem PrefixBound.thenP (h : PrefixBound i p δ) (q : Prob V) :
    PrefixBound i (p.thenP q) δ := by
  intro x y hx hy
  rw [← Prob.unif_thenP q,then_reverse_order,then_reverse_order,← Prob.E_sub]
  apply Prob.abs_E_le
  intro a
  simp only [onTuple_mul]
  apply h x (fun z => y (onTuple i a z)) hx
  exact (Equiv.sum_comp (onTuple i a) (fun z => y z ^ 2)).trans_le hy
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section
variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}
def rho (i : ℕ) (H : Finset V) : ℝ :=
  (H.card.descFactorial i : ℝ) / (Fintype.card V).descFactorial i
omit [DecidableEq V] in
lemma rho_nn (H : Finset V) : 0 ≤ rho i H := by
  unfold rho
  positivity
omit [DecidableEq V] in
lemma rho_pos (H : Finset V) (h : i ≤ H.card) : 0 < rho i H :=
  div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (h.trans (card_le_univ H))))
def gate (H : Finset V) (P : Tuple V i) : ℝ := if ∀ j, P j ∈ H then 1 else 0
end
end PolyDiam.ManyStep
end
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section
namespace Family
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V] (σ d : Prob V) {i : ℕ}
omit [Fintype V] in
lemma gate_image (H : Finset V) (h : Perm V) (P : Tuple V i) :
    gate (H.image h) P = gate H (onTuple i h⁻¹ P) := by
  have he (j : Fin i) : P j ∈ H.image h ↔ (onTuple i h⁻¹ P) j ∈ H := by
    rw [mem_image]
    exact ⟨fun ⟨x,hx,e⟩ => by change h.symm (P j) ∈ H; rw [← e,symm_apply_apply]; exact hx,
      fun hy => ⟨_,hy,h.apply_symm_apply _⟩⟩
  simp only [gate,he]
lemma rho_image (H : Finset V) (h : Perm V) : rho i (H.image h) = rho i H := by
  simp only [rho,card_image_of_injective _ h.injective]
end Family
end
end PolyDiam.ManyStep
end
section
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}
def inside (H : Finset V) (i : ℕ) := univ.filter (fun P : Tuple V i => ∀ j, P j ∈ H)
theorem card_inside (H : Finset V) (i : ℕ) : (inside H i).card = H.card.descFactorial i := by
  let f (P : Tuple (↥H) i) : Tuple V i := P.trans (Function.Embedding.subtype _)
  have hf : Function.Injective f := by
    intro P Q h
    exact Function.Embedding.ext fun j => Subtype.ext (congrArg (fun R : Tuple V i => R j) h)
  have he : inside H i = univ.image f := by
    ext P
    simp only [inside,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · intro h
      exact ⟨⟨fun j => ⟨P j,h j⟩,fun _ _ hh => P.injective (congrArg Subtype.val hh)⟩,rfl⟩
    rintro ⟨Q,rfl⟩ j
    exact (Q j).2
  rw [he,card_image_of_injective _ hf,card_univ,WordBall.label_card,Fintype.card_coe]
theorem gate_sum (H : Finset V) (hi : i ≤ Fintype.card V) :
    (∑ P : Tuple V i, gate H P) = Fintype.card (Tuple V i) * rho i H := by
  have hp : (0:ℝ) < (Fintype.card V).descFactorial i :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi)
  simp only [gate,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← inside,card_inside,rho,WordBall.label_card,mul_div_cancel₀ _ hp.ne']
theorem unif_gate (H : Finset V) (P : Tuple V i) :
    (Mean.law (Prob.unif V)).E (fun g => gate H (onTuple i g P)) = rho i H := by
  have hi : i ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding P
  have hp : (0:ℝ) < Fintype.card (Tuple V i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨P⟩)
  rw [Mean.expectation,Prob.E_unif P (gate H),← mul_sum,gate_sum H hi,
    inv_mul_cancel_left₀ hp.ne']
omit [Fintype V] in
theorem gate_range (H : Finset V) (P : Tuple V i) : gate H P ∈ Set.Icc (0:ℝ) 1 := by
  unfold gate
  split <;> simp
lemma reverse_E (σ : Prob V) (f : Perm V → ℝ) :
    (Mean.law σ.reverse).E f = (Mean.law σ).E (fun g => f g⁻¹) := by
  symm
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun g => by
    simp only [Mean.law,Prob.reverse,Equiv.inv_apply,inv_inv]
lemma reverse_err {σ : Prob V} {ε : ℝ} (h : Five.Close σ i ε) : σ.reverse.Err i ε := by
  apply Four.Dist.err_of_close
  intro P Q
  have he : σ.reverse.imageMass P Q = σ.imageMass Q P := by
    symm
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
    have hiff : onTuple i g⁻¹ P = Q ↔ onTuple i g Q = P :=
      ((onTuple i g).symm_apply_eq).trans eq_comm
    simp only [Equiv.inv_apply,Prob.reverse,inv_inv,hiff]
  rw [he]
  exact h Q P
end
end PolyDiam.ManyStep
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace PolyDiam.Arrow
open Finset Real Function
noncomputable section
variable {K V L : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
def box (A : Finset K) (z : K → V) : Finset (K → V) :=
  univ.filter (fun y => ∀ j, j ∉ A → y j = z j)
lemma box_mem {z y : K → V} {A : Finset K} :
    y ∈ box A z ↔ ∀ j, j ∉ A → y j = z j := by simp [box]
lemma box_empty (z : K → V) : box ∅ z = {z} := by
  ext y
  simp [box_mem,funext_iff]
lemma box_full (z : K → V) : box univ z = univ := by
  ext y
  simp [box_mem]
lemma box_update (A : Finset K) (z : K → V) (j : K) (hj : j ∈ A) (f : (K → V) → ℝ) :
    (∑ y ∈ box A z, f y) = ∑ y ∈ box (A.erase j) z, ∑ a, f (update y j a) := by
  let q (x : (K → V) × V) := f (update x.1 j x.2)
  rw [← sum_product _ _ q]
  refine sum_bij' (fun y _ => (update y j (z j),y j)) (fun x _ => update x.1 j x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_product.mpr ⟨box_mem.mpr ?_,mem_univ _⟩
    intro k hk
    by_cases h : k = j
    · subst k; simp
    exact (update_of_ne h _ _).trans
      (box_mem.mp hy k (fun he => hk (mem_erase.mpr ⟨h,he⟩)))
  · intro x hx
    refine box_mem.mpr ?_
    intro k hk
    have he : k ≠ j := fun h => hk (h.symm ▸ hj)
    exact (update_of_ne he _ _).trans
      (box_mem.mp (mem_product.mp hx).1 k (fun hm => hk (mem_erase.mp hm).2))
  · intro y _
    simp only [update_idem,update_eq_self]
  · rintro ⟨y,a⟩ h
    have ht := box_mem.mp (mem_product.mp h).1 j (notMem_erase _ _)
    change y j = z j at ht
    simp only [update_idem,update_self,← ht,update_eq_self]
  · intro y _
    simp only [q,update_idem,update_eq_self]
def reads (A : Finset K) (f : (K → V) → ℝ) : Prop :=
  ∀ y z, (∀ i ∈ A, y i = z i) → f y = f z
def reduceAt (j : K) (A : Finset K) (f : (K → V) → ℝ) (y : K → V) : ℝ :=
  if j ∈ A then √(∑ a, f (update y j a)^2) else f y
variable {A : Finset K} {f : (K → V) → ℝ}
omit [Fintype K] [DecidableEq V] in
lemma reads.reduce (hf : reads A f) (j : K) : reads (A.erase j) (reduceAt j A f) := by
  intro y z h
  unfold reduceAt
  by_cases hj : j ∈ A
  · rw [if_pos hj,if_pos hj]
    congr 1
    refine sum_congr rfl fun a _ => congrArg (fun x : ℝ => x^2) (hf _ _ ?_)
    intro k hk
    by_cases he : k = j
    · subst k; simp
    simp only [update_of_ne he,h k (mem_erase.mpr ⟨he,hk⟩)]
  · rw [if_neg hj,if_neg hj]
    rw [erase_eq_of_notMem hj] at h
    exact hf y z h
omit [Fintype K] [DecidableEq V] in
lemma reduce_nn (hn : ∀ y, 0 ≤ f y) (j : K) (y : K → V) :
    0 ≤ reduceAt j A f y := by
  unfold reduceAt
  split
  · exact sqrt_nonneg _
  · exact hn _
omit [Fintype K] [DecidableEq V] in
lemma reads.major (hf : reads A f) (j : K) (y : K → V) (a : V) :
    f (update y j a) ≤ reduceAt j A f y := by
  unfold reduceAt
  split
  · exact le_sqrt_of_sq_le (single_le_sum (f:=fun b => f (update y j b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
  · rename_i hj
    exact le_of_eq (hf _ _ (fun k hk => update_of_ne (by rintro rfl; exact hj hk) _ _))
lemma reduce_energy (z : K → V) (j : K) :
    (∑ y ∈ box (A.erase j) z, reduceAt j A f y ^ 2) =
      ∑ y ∈ box A z, f y^2 := by
  by_cases hj : j ∈ A
  · rw [box_update A z j hj (fun y => f y^2)]
    refine sum_congr rfl fun y _ => ?_
    exact (congrArg (fun x : ℝ => x^2) (if_pos hj : reduceAt j A f y = _)).trans
      (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  · simp only [reduceAt,hj,↓reduceIte,erase_eq_of_notMem hj]
omit [Fintype K] [DecidableEq V] in
lemma integrate (f : L → (K → V) → ℝ) (S : L → Finset K) (j : K)
    (a b : L) (hab : a ≠ b) (ha : j ∈ S a) (hb : j ∈ S b)
    (hf : ∀ i, reads (S i) (f i)) (hn : ∀ i y, 0 ≤ f i y) (y : K → V) :
    ∑ v, (∏ i, f i (update y j v)) ≤ ∏ i, reduceAt j (S i) (f i) y := by
  let T := (univ.erase a).erase b
  let g i := reduceAt j (S i) (f i) y
  let u i (v : V) := f i (update y j v)
  have hcs : (∑ v, u b v * u a v) ≤ g b * g a := by
    simp only [g,reduceAt,hb,ha,↓reduceIte]
    rw [← sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ (u b) (u a))
  have eq (F : L → ℝ) : (∏ i, F i) = (∏ i ∈ T, F i) * (F b * F a) := by
    rw [← mul_assoc,prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
      prod_erase_mul _ _ (mem_univ a)]
  rw [eq g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs
    (prod_nonneg fun i _ => reduce_nn (hn i) _ _))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [eq (fun i => u i v)]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun i _ => hn i _) (fun i _ => (hf i).major j y v))
    (mul_nonneg (hn b _) (hn a _))
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Real Function
noncomputable section
variable {K V L I : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
theorem double_cover (z : K → V) (A : Finset K) (f : L → (K → V) → ℝ)
    (S : L → Finset K) (hs : ∀ i, S i ⊆ A)
    (hc : ∀ j ∈ A, ∃ a b, a ≠ b ∧ j ∈ S a ∧ j ∈ S b)
    (hf : ∀ i, reads (S i) (f i)) (hn : ∀ i y, 0 ≤ f i y)
    (he : ∀ i, (∑ y ∈ box (S i) z, f i y ^ 2) ≤ 1) :
    ∑ y ∈ box A z, (∏ i, f i y) ≤ 1 := by
  induction A using Finset.induction_on generalizing S f with
  | empty =>
    rw [box_empty,sum_singleton]
    refine prod_le_one (fun i _ => hn i _) (fun i _ => ?_)
    have h := he i
    rw [subset_empty.mp (hs i),box_empty,sum_singleton] at h
    exact (le_sqrt_of_sq_le h).trans_eq sqrt_one
  | @insert j A hj ih =>
    obtain ⟨a,b,hab,ha,hb⟩ := hc j (mem_insert_self _ _)
    let g i := reduceAt j (S i) (f i)
    let T i := (S i).erase j
    have hT (i) : T i ⊆ A := by
      intro k hk
      exact (mem_insert.mp (hs i (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    have hA (k) (hk : k ∈ A) : ∃ a b, a ≠ b ∧ k ∈ T a ∧ k ∈ T b := by
      have hne : k ≠ j := by rintro rfl; contradiction
      obtain ⟨a,b,hab,ha,hb⟩ := hc _ (mem_insert_of_mem hk)
      exact ⟨a,b,hab,mem_erase.mpr ⟨hne,ha⟩,mem_erase.mpr ⟨hne,hb⟩⟩
    rw [box_update _ z j (mem_insert_self j A),erase_insert hj]
    exact (sum_le_sum (fun y _ => integrate f S j a b hab ha hb hf hn y)).trans
      (ih g T hT hA (fun i => (hf i).reduce _)
        (fun i => reduce_nn (hn i) _) (fun i => (reduce_energy z _).trans_le (he i)))
lemma transfer_le {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (p : α → β) (f : α → ℝ) (g : β → ℝ)
    (hp : ∀ x ∈ A, p x ∈ B) (hi : Set.InjOn p ↑A)
    (he : ∀ x ∈ A, f x = g (p x)) (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ A, f x ≤ ∑ y ∈ B, g y := by
  have h : A.image p ⊆ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hp x hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hg y))
  rw [sum_image hi]
  exact (sum_congr rfl he).le
lemma row_norm (p : I → K) (u : (I → V) → ℝ) (z : K → V)
    (hu : (∑ x, u x ^ 2) ≤ 1) :
    (∑ y ∈ box (univ.image p) z, |u (y ∘ p)| ^ 2) ≤ 1 := by
  refine le_trans (transfer_le _ _ (fun y => y ∘ p) _ (fun x => u x ^ 2)
    (fun _ _ => mem_univ _) ?_ (fun _ _ => sq_abs _) (fun _ => sq_nonneg _)) hu
  intro y hy y' hy' he
  funext k
  by_cases h : k ∈ univ.image p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact congrFun he i
  exact (box_mem.mp hy k h).trans (box_mem.mp hy' k h).symm
def tensor (u : (I → V) → ℝ) (z : L × I → V) := ∏ i, u (fun j => z (i,j))
theorem tensor_cover (z : K → V) (e : L × I → K) (u : (I → V) → ℝ)
    (hu : (∑ x, u x ^ 2) ≤ 1)
    (hc : ∀ j ∈ univ.image e, ∃ a b, a ≠ b ∧
      j ∈ univ.image (fun i => e (a,i)) ∧ j ∈ univ.image (fun i => e (b,i))) :
    ∑ y ∈ box (univ.image e) z, |tensor u (y ∘ e)| ≤ 1 := by
  let p (i : L) (j : I) := e (i,j)
  let f i (y : K → V) := |u (y ∘ p i)|
  let S i := univ.image (p i)
  have hs (i) : S i ⊆ univ.image e := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  have hf (i) : reads (S i) (f i) := by
    intro y y' h
    have he : y ∘ p i = y' ∘ p i := funext fun j => h _ (mem_image_of_mem _ (mem_univ j))
    unfold f
    rw [he]
  simp only [tensor,Finset.abs_prod]
  exact double_cover z _ f S hs hc hf (fun _ _ => abs_nonneg _) (fun i => row_norm (p i) u z hu)
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function
open scoped Classical
noncomputable section
variable {K V W : Type}
def Same (x : K → V) (y : K → W) := ∀ a b, x a = x b ↔ y a = y b
lemma Same.symm {x : K → V} {y : K → W} (h : Same x y) : Same y x :=
  fun a b => (h a b).symm
lemma Same.trans {T : Type} {x : K → V} {y : K → W} {z : K → T}
    (h : Same x y) (h' : Same y z) : Same x z :=
  fun a b => (h a b).trans (h' a b)
def Apart (e : K → K) (j : K) := ∀ a, a ≠ j → e j ≠ e a
def Free (z : K → V) (e : K → K) (j : K) :=
  ∀ a b, a ≠ j → b ≠ j → (z a = z b ↔ e a = e b)
variable [DecidableEq K] {z : K → V} {e : K → K} {j t : K}
lemma Free.update_iff (a : V) : Free (update z j a) e j ↔ Free z e j := by
  unfold Free
  exact forall_congr' fun i => forall_congr' fun k =>
    forall_congr' fun hi => forall_congr' fun hk => by
      rw [update_of_ne hi,update_of_ne hk]
lemma merged_free (h : Same z (update e j t)) : Free z e j := by
  intro i k hi hk
  simpa only [update_of_ne hi,update_of_ne hk] using h i k
omit [DecidableEq K] in
lemma Free.exact_or_repeat (he : Apart e j) (h : Free z e j) (hn : ¬ Same z e) :
    ∃ i, i ≠ j ∧ z j = z i := by
  by_contra! hc
  apply hn
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b; simp
    simp only [hc _ hb,he _ hb]
  by_cases hb : b = j
  · subst b
    simp only [(hc _ ha).symm,(he _ ha).symm]
  exact h _ _ ha hb
lemma Free.merged (h : Free z e j) {i : K} (hi : i ≠ j) (hz : z j = z i) :
    Same z (update e j (e i)) := by
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b; simp
    rw [update_self,update_of_ne hb,hz]
    exact h _ _ hi hb
  by_cases hb : b = j
  · subst b
    rw [update_self,update_of_ne ha,hz]
    exact h _ _ ha hi
  rw [update_of_ne ha,update_of_ne hb]
  exact h _ _ ha hb
variable [Fintype K]
def remaining (e : K → K) (j : K) : Finset K := (univ.erase j).image e
lemma previous (ht : t ∈ remaining e j) : ∃ i, i ≠ j ∧ e i = t := by
  simpa [remaining] using ht
lemma remaining_missing (he : Apart e j) : e j ∉ remaining e j := by
  intro h
  obtain ⟨i,hi,hi'⟩ := previous h
  exact he i hi hi'.symm
lemma old_size (he : Apart e j) :
    (univ.image e).card = (remaining e j).card+1 := by
  have hh : univ.image e = insert (e j) (remaining e j) := by
    rw [remaining,← image_insert,insert_erase (mem_univ _)]
  rw [hh,card_insert_of_notMem (remaining_missing he)]
lemma new_image (ht : t ∈ remaining e j) :
    univ.image (update e j t) = remaining e j := by
  have hh : (univ.erase j).image (update e j t) = remaining e j :=
    image_congr fun i hi => update_of_ne (mem_erase.mp hi).1 _ _
  calc
    _ = (insert j (univ.erase j)).image (update e j t) := by rw [insert_erase (mem_univ _)]
    _ = _ := by rw [image_insert,hh,update_self,insert_eq_of_mem ht]
lemma merged_only (ht : t ∈ remaining e j) (hz : Same z (update e j t)) (hz' : Same z e) :
    t = e j := by
  obtain ⟨i,hi,rfl⟩ := previous ht
  apply (hz' i j).mp
  apply (hz i j).mpr
  rw [update_of_ne hi,update_self]
lemma merged_unique {t' : K} (ht : t ∈ remaining e j) (hz : Same z (update e j t))
    (hz' : Same z (update e j t')) : t = t' := by
  obtain ⟨i,hi,rfl⟩ := previous ht
  have h := (hz.symm.trans hz') i j
  rw [update_of_ne hi,update_self,update_of_ne hi,update_self] at h
  exact h.mp rfl
lemma split_private (he : Apart e j) (z : K → V) (b : ℝ) :
    (if Free z e j then b else 0) =
      (if Same z e then b else 0) +
        ∑ t ∈ remaining e j, if Same z (update e j t) then b else 0 := by
  by_cases hz : Same z e
  · have hf : Free z e j := fun i k _ _ => hz i k
    rw [if_pos hz,if_pos hf,sum_eq_zero,add_zero]
    intro t ht
    exact if_neg (fun h => remaining_missing he ((merged_only ht h hz) ▸ ht))
  rw [if_neg hz,zero_add]
  by_cases hf : Free z e j
  · obtain ⟨i,hi,hi'⟩ := hf.exact_or_repeat he hz
    have ht : e i ∈ remaining e j := mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩)
    have hx := hf.merged hi hi'
    rw [if_pos hf,sum_eq_single_of_mem _ ht,if_pos hx]
    intro t ht' hne
    exact if_neg (fun h => hne (merged_unique ht' h hx))
  rw [if_neg hf,sum_eq_zero]
  intro t _
  exact if_neg (fun h => hf (merged_free h))
variable [Fintype V] [DecidableEq V]
def piece (e : K → K) (f : (K → V) → ℝ) := ∑ z, if Same z e then f z else 0
lemma free_zero [Nonempty V] (j : K) (e : K → K) (f : (K → V) → ℝ)
    (hf : ∀ z, ∑ a, f (update z j a) = 0) :
    ∑ z, (if Free z e j then f z else 0) = 0 := by
  let y : K → V := fun _ => Classical.arbitrary V
  rw [← box_full y,box_update _ _ j (mem_univ _)]
  apply sum_eq_zero
  intro z _
  simp only [Free.update_iff]
  by_cases h : Free z e j
  · simp only [h,↓reduceIte,hf]
  simp only [h,↓reduceIte,sum_const_zero]
theorem piece_recurrence [Nonempty V] (he : Apart e j) (f : (K → V) → ℝ)
    (hf : ∀ z, ∑ a, f (update z j a) = 0) :
    piece e f = - ∑ t ∈ remaining e j, piece (update e j t) f := by
  have hz := free_zero j e f hf
  simp_rw [split_private he] at hz
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=remaining e j)] at hz
  exact eq_neg_of_add_eq_zero_left hz
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function HarmonicFill
open scoped Classical
noncomputable section
variable {K V L I : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
omit [Fintype I] [DecidableEq V] in
lemma tensor_harmonic {u : (I → V) → ℝ} (hu : Harmonic u) :
    Harmonic (fun z : L × I → V => tensor u z) := by
  rintro ⟨a,j⟩ z
  have he (x : V) : tensor u (update z (a,j) x) =
      (∏ i ∈ univ.erase a, u (fun k => z (i,k))) * u (update (fun k => z (a,k)) j x) := by
    unfold tensor
    rw [← prod_erase_mul _ _ (mem_univ a)]
    congr 1
    · refine prod_congr rfl fun i hi => congrArg u (funext fun k => ?_)
      exact update_of_ne (fun h => (mem_erase.mp hi).1 (congrArg Prod.fst h)) _ _
    · refine congrArg u (funext fun k => ?_)
      by_cases hk : k = j
      · subst k; simp
      simp [hk]
  simp_rw [he]
  rw [← mul_sum,hu j,mul_zero]
lemma extend_pattern [Nonempty K] (e : K → K) (z y : K → V) (hz : Same z e) :
    ∃ b ∈ box (univ.image e) y, b ∘ e = z := by
  let b (i : K) := if i ∈ univ.image e then z (invFun e i) else y i
  refine ⟨b,box_mem.mpr (fun j hj => if_neg hj),?_⟩
  funext j
  change b (e j) = z j
  rw [show b (e j) = z (invFun e (e j)) from if_pos (mem_image_of_mem e (mem_univ j))]
  exact (hz _ _).mpr (invFun_eq ⟨j,rfl⟩)
lemma abs_piece [Nonempty K] (e : K → K) (f : (K → V) → ℝ) (y : K → V) :
    |piece e f| ≤ ∑ b ∈ box (univ.image e) y, |f (b ∘ e)| := by
  let A := univ.filter (fun z : K → V => Same z e)
  have h (z : K → V) : ∃ b, z ∈ A → b ∈ box (univ.image e) y ∧ b ∘ e = z := by
    by_cases hz : z ∈ A
    · obtain ⟨b,hb,hb'⟩ := extend_pattern e z y (mem_filter.mp hz).2
      exact ⟨b,fun _ => ⟨hb,hb'⟩⟩
    exact ⟨y,fun he => (hz he).elim⟩
  choose b hb using h
  rw [piece,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans
    (transfer_le A _ b _ _ (fun z hz => (hb z hz).1) ?_ ?_ (fun _ => abs_nonneg _))
  · intro z hz z' hz' he
    exact (hb z hz).2.symm.trans ((congrArg (fun x => x ∘ e) he).trans (hb z' hz').2)
  · intro z hz
    rw [(hb z hz).2]
omit [Fintype L] [DecidableEq V] [Fintype V] [DecidableEq L] [Fintype I] [DecidableEq I] in
lemma repeated_row {e : L × I → L × I} (a : L)
    (ha : ¬ Injective (fun i => e (a,i))) {u : (I → V) → ℝ}
    (hu : ∀ x, ¬ Injective x → u x = 0) (z : L × I → V) :
    u (fun i => (z ∘ e) (a,i)) = 0 := by
  apply hu
  exact fun h => ha fun _ _ hij => h (congrArg z hij)
omit [Fintype V] [DecidableEq V] in
lemma covered_labels {e : L × I → L × I} (he : ∀ j, ¬ Apart e j)
    (hi : ∀ a, Injective (fun i => e (a,i))) :
    ∀ j ∈ univ.image e, ∃ a b, a ≠ b ∧
      j ∈ univ.image (fun i => e (a,i)) ∧ j ∈ univ.image (fun i => e (b,i)) := by
  intro j hj
  obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hj
  have h := he (a,i)
  unfold Apart at h
  push Not at h
  obtain ⟨⟨b,k⟩,hne,hk⟩ := h
  refine ⟨a,b,?_,mem_image_of_mem _ (mem_univ i),mem_image.mpr ⟨k,mem_univ _,hk.symm⟩⟩
  rintro rfl
  exact hne (congrArg (Prod.mk a) (hi a hk).symm)
theorem dense_pattern [Nonempty V] [Nonempty L] [Nonempty I]
    {e : L × I → L × I} (he : ∀ j, ¬ Apart e j)
    {u : (I → V) → ℝ} (hu : ∀ x, ¬ Injective x → u x = 0)
    (ht : (∑ x, u x ^ 2) ≤ 1) :
    |piece e (tensor u)| ≤ 1 := by
  let y : L × I → V := fun _ => Classical.arbitrary V
  refine (abs_piece e _ y).trans ?_
  by_cases hi : ∀ a, Injective (fun i => e (a,i))
  · exact tensor_cover y e u ht (covered_labels he hi)
  push Not at hi
  obtain ⟨a,ha⟩ := hi
  refine le_trans (le_of_eq (sum_eq_zero ?_)) zero_le_one
  intro z _
  rw [tensor,prod_eq_zero (mem_univ a) (repeated_row a ha hu z),abs_zero]
theorem pattern_bound [Nonempty V] [Nonempty L] [Nonempty I]
    {u : (I → V) → ℝ} (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1) (e : L × I → L × I) :
    |piece e (tensor u)| ≤ (Fintype.card (L × I) : ℝ)^(univ.image e).card := by
  let D := (Fintype.card (L × I):ℝ)
  have hd : 1 ≤ D := by unfold D; exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card (L × I))
  have main (m : ℕ) : ∀ e : L × I → L × I, (univ.image e).card = m →
      |piece e (tensor u)| ≤ D^m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro e he
      by_cases hy : ∀ j, ¬ Apart e j
      · exact (dense_pattern hy hu ht).trans (one_le_pow₀ hd)
      push Not at hy
      obtain ⟨j,hj⟩ := hy
      have hm := he.symm.trans (old_size hj)
      have h₁ : (remaining e j).card < m := by omega
      rw [piece_recurrence hj (tensor u) (tensor_harmonic hz j),abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans
        (sum_le_sum (fun t ht => ih _ h₁ _ (congrArg card (new_image ht)))) ?_)
      rw [sum_const,nsmul_eq_mul,hm,pow_succ']
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  exact main _ e rfl
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv HarmonicFill
open scoped Classical
noncomputable section
variable {K V L I : Type} [Nonempty K]
def key (z : K → V) (i : K) := Classical.epsilon fun j => z j = z i
lemma key_image (z : K → V) (i : K) : z (key z i) = z i :=
  Classical.epsilon_spec (p:=fun j => z j = z i) ⟨i,rfl⟩
lemma key_same (z : K → V) : Same z (key z) := by
  intro a b
  constructor
  · intro h; unfold key; rw [h]
  · intro h; exact (key_image z a).symm.trans ((congrArg z h).trans (key_image z b))
lemma same_key {z t : K → V} (h : Same z t) : key z = key t := by
  funext i
  unfold key
  exact congrArg Classical.epsilon (funext fun j => propext (h j i))
variable [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem Same.perm {z t : K → V} (h : Same z t) :
    ∃ g : Perm V, ∀ i, g (z i) = t i := by
  let S := Set.range z
  let p : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let q : S ↪ V := ⟨fun x => t (invFun z x.val), by
    intro a b he
    apply Subtype.ext
    exact (invFun_eq a.property).symm.trans
      (((h _ _).mpr he).trans (invFun_eq b.property))⟩
  obtain ⟨g,hg⟩ := ExtendTuples.extend p q
  refine ⟨g,fun i => (hg ⟨z i,⟨i,rfl⟩⟩).trans ?_⟩
  exact (h _ _).mp (invFun_eq ⟨i,rfl⟩)
variable [Fintype K] [DecidableEq K]
def orbitSum (e : K → K) (g : (K → V) → ℝ) :=
  ∑ z, if key z = e then g z else 0
omit [DecidableEq V] in
lemma stratify (g : (K → V) → ℝ) :
    ∑ z, g z = ∑ e, orbitSum e g := by
  unfold orbitSum
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
omit [DecidableEq V] in
lemma orbit_value (f g : (K → V) → ℝ) (t : K → V)
    (hg : ∀ z t, Same z t → g z = g t) :
    orbitSum (key t) (fun z => f z*g z) = piece (key t) f * g t := by
  rw [orbitSum,piece,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : key z = key t
  · have hz := (show Same z (key t) from h ▸ key_same z)
    rw [if_pos h,if_pos hz,hg z t (hz.trans (key_same t).symm)]
  have hh : ¬ Same z (key t) := fun he => h (same_key (he.trans (key_same t).symm))
  rw [if_neg h,if_neg hh,zero_mul]
omit [DecidableEq V] in
lemma invariant_sum {B F : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F)
    (f g : (K → V) → ℝ)
    (h₁ : ∀ e, |piece e f| ≤ F) (hg : ∀ z t, Same z t → g z = g t)
    (h₂ : ∀ z, |g z| ≤ B) :
    |∑ z, f z * g z| ≤ (Fintype.card K:ℝ)^Fintype.card K * (F * B) := by
  rw [stratify]
  have h (e : K → K) : |orbitSum e (fun z => f z * g z)| ≤ F*B := by
    by_cases hx : ∃ z : K → V, key z = e
    · obtain ⟨z,rfl⟩ := hx
      rw [orbit_value f g z hg,abs_mul]
      exact mul_le_mul (h₁ _) (h₂ z) (abs_nonneg _) hf
    push Not at hx
    simp only [orbitSum,hx,↓reduceIte,sum_const_zero,abs_zero]
    exact mul_nonneg hf hb
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => h e).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
variable [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
theorem tensor_estimate [Nonempty V] [Nonempty L] [Nonempty I]
    {B : ℝ} (hb : 0 ≤ B) {u : (I → V) → ℝ}
    (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (g : (L × I → V) → ℝ)
    (hg : ∀ z t, Same z t → g z = g t) (hB : ∀ z, |g z| ≤ B) :
    |∑ z, tensor u z * g z| ≤
      (Fintype.card (L × I):ℝ)^(2 * Fintype.card (L × I)) * B := by
  have h₀ : (1:ℝ) ≤ Fintype.card (L × I) := by
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card (L × I))
  rw [two_mul,pow_add,mul_assoc]
  exact invariant_sum hb (by positivity) _ _ (fun e => (pattern_bound hu hz ht e).trans
    (pow_le_pow_right₀ h₀ (card_le_univ _))) hg hB
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I : Type}
structure Partial (w : V → V → Prop) : Prop where
  next : ∀ {x y z}, w x y → w x z → y = z
  prev : ∀ {x y z}, w x z → w y z → x = y
def Meets (w : V → V → Prop) (x y : I → V) (p : Perm V) :=
  ∀ i, w (p (x i)) (p (y i))
def event (P : Prop) : ℝ := if P then 1 else 0
lemma event_yes {P : Prop} (h : P) : event P = 1 := if_pos h
lemma event_no {P : Prop} (h : ¬ P) : event P = 0 := if_neg h
lemma event_nn (P : Prop) : 0 ≤ event P := by unfold event; split <;> norm_num
lemma event_one (P : Prop) : event P ≤ 1 := by unfold event; split <;> norm_num
lemma event_mono {P Q : Prop} (h : P → Q) : event P ≤ event Q := by
  by_cases hp : P
  · rw [event_yes hp,event_yes (h hp)]
  rw [event_no hp]; exact event_nn _
lemma event_count {T : Type} (S : Finset T) (P : T → Prop) [DecidablePred P] :
    (∑ i ∈ S, event (P i)) = (S.filter P).card := by
  calc
    _ = ∑ i ∈ S, if P i then (1:ℝ) else 0 :=
      sum_congr rfl fun _ _ => by unfold event; split <;> simp_all
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
def Separated (x y : I → V) (D : Finset I) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → x a ≠ y b
lemma Separated.mono {x y : I → V} {D T : Finset I} (h : Separated x y D)
    (hs : T ⊆ D) : Separated x y T :=
  fun a ha b hb hab => h a (hs ha) b (hs hb) hab
variable [DecidableEq I] [DecidableEq V] {x y : I → V}
omit [DecidableEq I] in
lemma fibre_at_most_one (hx : Injective x) (D : Finset I) (v : V) :
    (D.filter fun a => x a = v).card ≤ 1 := by
  refine card_le_one.mpr ?_
  exact fun _ hi _ hj => hx ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
theorem extract_edges (hx : Injective x) (hy : Injective y) (D : Finset I) :
    ∃ T ⊆ D, Separated x y T ∧ D.card ≤ 3*T.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases he : D.Nonempty
    · obtain ⟨a,ha⟩ := he
      let T := D.filter fun b => b ≠ a ∧ x b ≠ y a ∧ y b ≠ x a
      have hn : a ∉ T := by simp [T]
      have ht : T ⊆ D := filter_subset _ _
      obtain ⟨U,hu,hs,hc⟩ := ih _ ((ssubset_iff_of_subset ht).mpr ⟨a,ha,hn⟩)
      refine ⟨insert a U,insert_subset ha (hu.trans ht),?_,?_⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl|hi'
        · rcases mem_insert.mp hj with rfl|hj'
          · exact (hij rfl).elim
          exact ((mem_filter.mp (hu hj')).2.2.2).symm
        rcases mem_insert.mp hj with rfl|hj'
        · exact (mem_filter.mp (hu hi')).2.2.1
        exact hs _ hi' _ hj' hij
      · let F := D.filter fun b => x b = y a
        let G := D.filter fun b => y b = x a
        have hF : F.card ≤ 1 := fibre_at_most_one hx _ _
        have hG : G.card ≤ 1 := fibre_at_most_one hy _ _
        have hsub : D ⊆ T ∪ (F ∪ G) ∪ {a} := by
          intro b hb
          by_cases h : b = a
          · exact mem_union_right _ (mem_singleton.mpr h)
          refine mem_union_left _ ?_
          by_cases h₁ : x b = y a
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hb,h₁⟩))
          by_cases h₂ : y b = x a
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hb,h₂⟩))
          exact mem_union_left _ (mem_filter.mpr ⟨hb,h,h₁,h₂⟩)
        have hh := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_singleton] at hh
        have h₁ := card_union_le T (F ∪ G)
        have h₂ := card_union_le F G
        rw [card_insert_of_notMem (fun h => hn (hu h))]
        omega
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,Subset.rfl,by simp [Separated],by simp⟩
variable [Fintype V]
def fixedSet (w : V → V → Prop) := univ.filter fun v => w v v
def remote (x y : I → V) (D : Finset I) := (D.image x ∪ D.image y)ᶜ
def Holds (w : V → V → Prop) (x y : I → V) (D : Finset I) (p : Perm V) :=
  ∀ i ∈ D, w (p (x i)) (p (y i))
omit [DecidableEq I] in
lemma remote_card (x y : I → V) (D : Finset I) :
    Fintype.card V ≤ (remote x y D).card + 2*D.card := by
  have h := (card_union_le (D.image x) (D.image y)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [remote,card_compl]
  omega
omit [DecidableEq I] in
lemma remote_away {D : Finset I} {v : V} (hv : v ∈ remote x y D) {i : I} (hi : i ∈ D) :
    x i ≠ v ∧ y i ≠ v := by
  have hh := mem_compl.mp hv
  exact ⟨fun h => hh (mem_union_left _ (mem_image.mpr ⟨i,hi,h⟩)),
    fun h => hh (mem_union_right _ (mem_image.mpr ⟨i,hi,h⟩))⟩
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V]
def avg (f : Perm V → ℝ) := (Prob.unif V).E f
lemma avg_mono {f g : Perm V → ℝ} (h : ∀ p, f p ≤ g p) : avg f ≤ avg g :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) ((Prob.unif V).nonneg p)
lemma avg_const (a : ℝ) : avg (V:=V) (fun _ => a) = a := (Prob.unif V).E_const a
lemma avg_nn {f : Perm V → ℝ} (h : ∀ p, 0 ≤ f p) : 0 ≤ avg f :=
  (avg_const _).symm.le.trans (avg_mono h)
lemma avg_add (f g : Perm V → ℝ) :
    avg (fun p => f p + g p) = avg f + avg g := by
  simp only [avg,Prob.E,mul_add,sum_add_distrib]
lemma avg_mul (a : ℝ) (f : Perm V → ℝ) :
    avg (fun p => a * f p) = a * avg f := (Prob.unif V).E_mul a f
lemma avg_sum (s : Finset I) (f : I → Perm V → ℝ) :
    avg (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avg (f i) := by
  simp only [avg,Prob.E,mul_sum]
  rw [sum_comm]
lemma avg_right (g : Perm V) (f : Perm V → ℝ) :
    avg (fun p => f (p*g)) = avg f :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
lemma avg_switch (s : Finset V) (a : V) (f : Perm V → ℝ) :
    avg (fun p => ∑ t ∈ s, f (p * swap a t)) = (s.card:ℝ) * avg f := by
  rw [avg_sum s (fun t p => f (p * swap a t))]
  simp only [avg_right,sum_const,nsmul_eq_mul]
variable {w : V → V → Prop} {x y : I → V} {D : Finset I} {i : I} {p : Perm V} {C : ℕ} [DecidableEq I]
lemma holds_erase (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) {t : V} (ht : t ∈ remote x y D)
    (h : Holds w x y D (p * swap (y i) t)) : Holds w x y (D.erase i) p := by
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  obtain ⟨ha,hb⟩ := remote_away ht hj'
  have he := h j hj'
  rw [Perm.mul_apply,Perm.mul_apply,swap_apply_of_ne_of_ne (hs j hj' i hi hne) ha,
    swap_apply_of_ne_of_ne (hy.ne hne) hb] at he
  exact he
omit [DecidableEq I] in
lemma count_switch (hw : Partial w) (hi : i ∈ D)
    (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) (p : Perm V) :
    ((remote x y D).filter (fun t => Holds w x y D (p * swap (y i) t))).card ≤ C := by
  split at hc
  · rename_i he
    refine le_trans (card_le_card_of_injOn p ?_ p.injective.injOn) hc
    intro t ht
    have ha := (mem_filter.mp ht).2 i hi
    rw [he,Perm.mul_apply,swap_apply_left] at ha
    exact mem_filter.mpr ⟨mem_univ _,ha⟩
  · rename_i he
    have h₁ (t : V) (ht : t ∈ remote x y D)
        (hh : Holds w x y D (p * swap (y i) t)) : w (p (x i)) (p t) := by
      have ha := hh i hi
      rw [Perm.mul_apply,Perm.mul_apply,
        swap_apply_of_ne_of_ne he (remote_away ht hi).1,swap_apply_left] at ha
      exact ha
    refine le_trans (card_le_one.mpr ?_) hc
    intro a ha b hb
    exact p.injective (hw.next (h₁ a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      (h₁ b (mem_filter.mp hb).1 (mem_filter.mp hb).2))
lemma switch_price (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C)
    (p : Perm V) :
    (∑ t ∈ remote x y D, event (Holds w x y D (p * swap (y i) t))) ≤
      C * event (Holds w x y (D.erase i) p) := by
  by_cases h : Holds w x y (D.erase i) p
  · rw [event_yes h,mul_one,event_count]
    exact Nat.cast_le.mpr (count_switch hw hi hc p)
  rw [event_no h,mul_zero,sum_eq_zero]
  exact fun t ht => event_no (fun h' => h (holds_erase hy hs hi ht h'))
def incidence (w : V → V → Prop) (x y : I → V) (D : Finset I) :=
  avg fun p => event (Holds w x y D p)
theorem remove_edge (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) :
    (remote x y D).card * incidence w x y D ≤
      C * incidence w x y (D.erase i) := by
  unfold incidence
  rw [← avg_switch _ (y i),← avg_mul]
  exact avg_mono (switch_price hw hy hs hi hc)
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {w : V → V → Prop} {x y : I → V} {D : Finset I} {n C : ℕ} {A B : ℝ}
omit [DecidableEq I] in
lemma remote_size (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V)
    (x y : I → V) (D : Finset I) :
    (n:ℝ) ≤ 4 * ((remote x y D).card:ℝ) := by
  have h := remote_card x y D
  have hc := card_le_univ D
  exact_mod_cast (show n ≤ 4 * (remote x y D).card by omega)
lemma incidence_bound (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hc : ∀ i ∈ D, if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) :
    incidence w x y D ≤ (4*(C:ℝ)/n)^D.card := by
  induction D using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    exact (avg_mono (fun _ => event_one _)).trans_eq (avg_const _)
  | insert i D hi ih =>
    have hsub : D ⊆ insert i D := subset_insert _ _
    have ha := remove_edge hw hy hs (mem_insert_self _ _) (hc i (mem_insert_self _ _))
    rw [erase_insert hi] at ha
    have hb := ih (hs.mono hsub) (fun j hj => hc j (hsub hj))
    have h₀ : 0 ≤ incidence w x y (insert i D) := avg_nn fun _ => event_nn _
    have ht := mul_le_mul_of_nonneg_right (remote_size hn x y (insert i D)) h₀
    have h : (n:ℝ)*incidence w x y (insert i D) ≤
        4 * ((C:ℝ) * (4*(C:ℝ)/n)^D.card) := by
      rw [mul_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (ha.trans
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) (by norm_num))
    rw [card_insert_of_notMem hi,pow_succ',div_mul_eq_mul_div,le_div_iff₀ (by positivity),
      mul_comm _ (n:ℝ),mul_assoc 4]
    exact h
def Large (x y : I → V) :=
  Fintype.card I ≤ 2*(univ.filter (fun i => x i = y i)).card
def ManyLoops (w : V → V → Prop) (x : I → V) (p : Perm V) :=
  ∃ D : Finset I, Fintype.card I ≤ 2 * D.card ∧ Holds w x x D p
omit [Fintype V] [DecidableEq I] in
lemma Large.loops {p : Perm V} (h : Large x y) (hm : Meets w x y p) : ManyLoops w x p := by
  refine ⟨univ.filter (fun i => x i = y i),h,?_⟩
  intro i hi
  simpa only [(mem_filter.mp hi).2] using hm i
omit [Fintype V] [DecidableEq I] in
lemma Large.loops' {p : Perm V} (h : Large x y) (hm : Meets w x y p) : ManyLoops w y p := by
  refine ⟨univ.filter (fun i => x i = y i),h,?_⟩
  intro i hi
  simpa only [(mem_filter.mp hi).2] using hm i
theorem many_loops (hw : Partial w) (hx : Injective x)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (ha : 0 ≤ A) (hc : ∀ m : ℕ, Fintype.card I ≤ 2*m →
      (4*((fixedSet w).card:ℝ)/n)^m ≤ A) :
    avg (fun p => event (ManyLoops w x p)) ≤ 2^Fintype.card I * A := by
  let T := (univ : Finset I).powerset.filter (fun D => Fintype.card I ≤ 2*D.card)
  have hT : T.card ≤ 2^Fintype.card I := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_powerset,card_univ]
  have hp (p : Perm V) :
      event (ManyLoops w x p) ≤ ∑ D ∈ T, event (Holds w x x D p) := by
    by_cases h : ManyLoops w x p
    · rw [event_yes h]
      obtain ⟨D,hd,hh⟩ := h
      have h₁ : D ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hd⟩
      exact (event_yes hh).symm.le.trans (single_le_sum
        (f:=fun R => event (Holds w x x R p)) (fun _ _ => event_nn _) h₁)
    rw [event_no h]
    exact sum_nonneg fun _ _ => event_nn _
  refine (avg_mono hp).trans ?_
  rw [avg_sum T (fun D p => event (Holds w x x D p))]
  have ht (D : Finset I) (hd : D ∈ T) : incidence w x x D ≤ A := by
    have hs : Separated x x D := fun _ _ _ _ h => hx.ne h
    exact (incidence_bound hw hx hs hn hn' (fun _ _ => by simp)).trans
      (hc _ (mem_filter.mp hd).2)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ha
theorem few_loops (hw : Partial w) (hx : Injective x) (hy : Injective y)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hc : ∀ m : ℕ, Fintype.card I ≤ 6*m → (4/(n:ℝ))^m ≤ B)
    (h : ¬ Large x y) :
    avg (fun p => event (Meets w x y p)) ≤ B := by
  let D := univ.filter fun i => ¬ x i = y i
  obtain ⟨T,ht,hs,hd⟩ := extract_edges hx hy D
  have hm : Fintype.card I ≤ 6*T.card := by
    have hh := card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
    rw [card_univ] at hh
    unfold Large at h
    unfold D at hd
    omega
  have ht' (i) (hi : i ∈ T) : if x i = y i then (fixedSet w).card ≤ 1 else 1 ≤ 1 := by
    rw [if_neg (mem_filter.mp (ht hi)).2]
  have hh := incidence_bound hw hy hs hn hn' ht'
  rw [Nat.cast_one,mul_one] at hh
  refine le_trans ?_ (hh.trans (hc _ hm))
  exact avg_mono (fun _ => event_mono (fun h i _ => h i))
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I T : Type} {w : V → V → Prop} {m : T → T → Prop}
lemma Partial.list (hw : Partial w) (p : Perm V) :
    Partial (fun x y : I → V => Meets w x y p) where
  next h h' := funext fun i => p.injective (hw.next (h i) (h' i))
  prev h h' := funext fun i => p.injective (hw.prev (h i) (h' i))
lemma Partial.sub (hm : Partial m) {q : T → T → Prop} (h : ∀ x y, q x y → m x y) :
    Partial q where
  next a b := hm.next (h _ _ a) (h _ _ b)
  prev a b := hm.prev (h _ _ a) (h _ _ b)
variable [Fintype T]
lemma sum_hits (A : T → Prop) (P : Prop) (h : ∀ a b, A a → A b → a = b) (hp : ∀ a, A a → P) :
    (∑ a, event (A a)) ≤ event P := by
  by_cases hh : P
  · rw [event_yes hh,event_count]
    have hu : (univ.filter A).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => h _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact_mod_cast hu
  rw [event_no hh,sum_eq_zero]
  exact fun a _ => event_no (fun ha => hh (hp a ha))
theorem transport (hm : Partial m) (P : T → Prop) (hp : ∀ x y, m x y → P x ∧ P y)
    (u : T → ℝ) :
    |∑ x, ∑ y, u x * u y * event (m x y)| ≤ ∑ x, u x ^ 2 * event (P x) := by
  have ha : (∑ x, ∑ y, u x ^ 2 * event (m x y)) ≤ ∑ x, u x ^ 2 * event (P x) := by
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_hits _ _ (fun _ _ a b => hm.next a b) (fun y h => (hp x y h).1)) (sq_nonneg _)
  have hb : (∑ x, ∑ y, u y ^ 2 * event (m x y)) ≤ ∑ x, u x ^ 2 * event (P x) := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_hits _ _ (fun _ _ a b => hm.prev a b) (fun x h => (hp x y h).2)) (sq_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y _ => (show |u x * u y * event (m x y)| ≤
      (u x^2 * event (m x y) + u y^2 * event (m x y))/2 from ?_))) ?_
  · rw [abs_mul,abs_of_nonneg (event_nn _),← add_mul,← div_mul_eq_mul_div,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (|u x|-|u y|),sq_abs (u x),sq_abs (u y)]) (event_nn _)
  · simp only [← sum_div,sum_add_distrib]
    linarith only [ha,hb]
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
def coeff (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p)
def heavy (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p ∧ Large x y)
def light (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)
variable {u : (I → V) → ℝ}
lemma split_coeff (hu : ∀ x, ¬ Injective x → u x = 0) (w : V → V → Prop) (p : Perm V) :
    coeff w u p = heavy w u p + light w u p := by
  rw [coeff,heavy,light,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : Injective x
  · by_cases hy : Injective y
    · by_cases h : Large x y <;> simp [event,h,hx,hy]
    simp [hu y hy]
  simp [hu x hx]
omit [DecidableEq V] in
lemma coeff_le_one (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1) (p : Perm V) :
    |coeff w u p| ≤ 1 := by
  have h := transport (hw.list p) (fun _ => True) (fun _ _ _ => ⟨trivial,trivial⟩) u
  exact h.trans
    (show (∑ x, u x^2 * event True) ≤ 1 by simpa only [event_yes trivial,mul_one] using ht)
lemma heavy_price (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1) (p : Perm V) :
    heavy w u p * coeff w u p ≤ ∑ x, u x ^ 2 * event (ManyLoops w x p) := by
  have h : Partial (fun x y : I → V => Meets w x y p ∧ Large x y) :=
    (hw.list p).sub (fun _ _ h => h.1)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (coeff_le_one hw ht p)).trans
    (transport h _ (fun _ _ h => ⟨h.2.loops h.1,h.2.loops' h.1⟩) u)
theorem heavy_avg {A : ℝ} (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hu : ∀ x, ¬ Injective x → u x = 0) (ha : 0 ≤ A)
    (h : ∀ x : I → V, Injective x → avg (fun p => event (ManyLoops w x p)) ≤ A) :
    avg (fun p => heavy w u p * coeff w u p) ≤ A := by
  refine (avg_mono (heavy_price hw ht)).trans ?_
  rw [avg_sum _ (fun x p => u x ^ 2 * event (ManyLoops w x p))]
  refine le_trans ?_ (show (∑ x, u x ^ 2 * A) ≤ A from by
    rw [← sum_mul]; exact mul_le_of_le_one_left ha ht)
  refine sum_le_sum fun x _ => ?_
  rw [avg_mul]
  by_cases hx : Injective x
  · exact mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)
  simp only [hu _ hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,le_refl]
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill
open scoped Classical
noncomputable section
variable {V I : Type}
abbrev Quad (I V : Type) := (Bool × Bool) × I → V
def line (z : Quad I V) (a b : Bool) (i : I) := z ((a,b),i)
def pack : (((I → V) × (I → V)) × ((I → V) × (I → V))) ≃ Quad I V where
  toFun x o := cond o.1.1 (cond o.1.2 (x.1.1 o.2) (x.1.2 o.2))
    (cond o.1.2 (x.2.1 o.2) (x.2.2 o.2))
  invFun z := ((line z true true,line z true false),(line z false true,line z false false))
  left_inv x := rfl
  right_inv z := by
    funext o
    rcases o with ⟨⟨_|_,_|_⟩,i⟩ <;> rfl
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {w : V → V → Prop} {u : (I → V) → ℝ}
def test (w : V → V → Prop) (p : Perm V) (x y : I → V) :=
  event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)
def twice (w : V → V → Prop) (z : Quad I V) (p : Perm V) :=
  test w p (line z true true) (line z true false) *
    event (Meets w (line z false true) (line z false false) p)
theorem light_expand (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :
    light w u p * coeff w u p = ∑ z : Quad I V, tensor u z * twice w z p := by
  rw [← pack.sum_comp]
  simp only [light,coeff,sum_mul]
  simp only [mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  rw [tensor,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change u x * u y * test w p x y * (u v * u t * event (Meets w v t p)) =
    (u x * u y * (u v * u t)) * (test w p x y * event (Meets w v t p))
  ring
omit [Fintype V] [DecidableEq I] in
lemma large_comp (g : Perm V) (x y : I → V) : Large (g ∘ x) (g ∘ y) ↔ Large x y := by
  simp [Large]
omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma inj_comp (g : Perm V) (x : I → V) : Injective (g ∘ x) ↔ Injective x :=
  ⟨fun h _ _ he => h (congrArg g he),g.injective.comp⟩
omit [Fintype V] [DecidableEq I] in
lemma twice_comp (w : V → V → Prop) (g : Perm V) (z : Quad I V) (p : Perm V) :
    twice w (g ∘ z) p = twice w z (p*g) := by
  have h (a b) : line (g ∘ z) a b = g ∘ line z a b := rfl
  simp only [twice,test,h,large_comp,inj_comp]
  rfl
omit [DecidableEq I] in
lemma same_avg [Nonempty I] (w : V → V → Prop) (z t : Quad I V) (h : Same z t) :
    avg (twice w z) = avg (twice w t) := by
  obtain ⟨g,hg⟩ := h.perm
  rw [show t = g ∘ z from (funext hg).symm,← avg_right g (twice w z)]
  exact congrArg avg (funext fun p => (twice_comp w g z p).symm)
omit [DecidableEq I] in
lemma avg_test_bound {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) (x y : I → V) :
    avg (fun p => test w p x y) ≤ B := by
  by_cases h : ¬ Large x y ∧ Injective x ∧ Injective y
  · exact (avg_mono (fun _ => event_mono (fun he => he.1))).trans (hf x y h.2.1 h.2.2 h.1)
  refine le_trans ?_ hb
  rw [← avg_const (V:=V) 0]
  exact avg_mono (fun _ => (event_no (fun he => h he.2)).le)
omit [DecidableEq I] in
lemma twice_bound {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) (z : Quad I V) :
    |avg (twice w z)| ≤ B := by
  have h₀ : 0 ≤ avg (twice w z) := avg_nn (fun _ => mul_nonneg (event_nn _) (event_nn _))
  rw [abs_of_nonneg h₀]
  refine le_trans ?_ (avg_test_bound hb hf (line z true true) (line z true false))
  exact avg_mono (fun _ => mul_le_of_le_one_right (event_nn _) (event_one _))
theorem light_avg [Nonempty V] [Nonempty I] {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, ¬ Injective x → u x = 0) (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) :
    avg (fun p => light w u p * coeff w u p) ≤
      (4*(Fintype.card I:ℝ))^(8 * Fintype.card I) * B := by
  simp_rw [light_expand]
  rw [avg_sum _ (fun z p => tensor u z * twice w z p)]
  simp_rw [avg_mul]
  have h := tensor_estimate hb hu hz ht _ (same_avg w) (twice_bound hb hf)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    show 2*(2*2*Fintype.card I) = 8*Fintype.card I by omega,Nat.cast_mul,
    show ((2*2:ℕ):ℝ) = 4 by norm_num] at h
  exact (le_abs_self _).trans h
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Real
noncomputable section
variable {n τ : ℝ} {s m : ℕ}
lemma four_le (hn : 0 < n) {a : ℝ} (h : 3 ≤ a * log n) : 4 ≤ n ^ a := by
  rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hn _),log_rpow hn]
  exact (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)).trans (by linarith only [h])
lemma loop_rate (hn : 1 ≤ n) (hl : 100 ≤ τ * log n)
    {F : ℝ} (hf : F ≤ n^(1-τ)) :
    4*F/n ≤ n^(-τ/2) := by
  have hn' := zero_lt_one.trans_le hn
  have hc : 4 ≤ n ^ (τ/2) := four_le hn' (by linarith only [hl])
  rw [div_le_iff₀ hn']
  refine (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn'.le _)).trans_eq ?_
  rw [← rpow_add hn',show τ/2+(1-τ) = -τ/2+1 by ring,rpow_add hn',rpow_one]
lemma edge_rate (hn : 1 ≤ n) (hl : 10000 ≤ log n) :
    4/n ≤ n^(-(1:ℝ)/2) := by
  have h₀ := zero_lt_one.trans_le hn
  rw [div_le_iff₀ h₀]
  have hc : 4 ≤ n ^ (1/2:ℝ) := four_le h₀ (by linarith only [hl])
  exact hc.trans_eq (by rw [show (1:ℝ)/2 = -1/2+1 by ring,rpow_add h₀,rpow_one])
lemma loop_product (hn : 1 ≤ n) (ht : 0 < τ) (hl : 100 ≤ τ * log n)
    {F : ℝ} (hf : F ≤ n^(1-τ)) (hf' : 0 ≤ F) (hm : s ≤ 2*m) :
    (4*F/n)^m ≤ n^(-τ*(s:ℝ)/4) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (s:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm
  refine (pow_le_pow_left₀ (by positivity) (loop_rate hn hl hf) m).trans ?_
  rw [← rpow_mul_natCast hn'.le]
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_le_mul_of_nonneg_left hm' ht.le])
lemma edge_product (hn : 1 ≤ n) (hl : 10000 ≤ log n) (hm : s ≤ 6*m) :
    (4/n)^m ≤ n^(-(s:ℝ)/12) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (s:ℝ) ≤ 6*(m:ℝ) := by exact_mod_cast hm
  refine (pow_le_pow_left₀ (by positivity) (edge_rate hn hl) m).trans ?_
  rw [← rpow_mul_natCast hn'.le]
  exact rpow_le_rpow_of_exponent_le hn (by linarith only [hm'])
lemma loop_total (hn : 1 ≤ n) (ht : 0 < τ) (hl : 100 ≤ τ * log n) (s : ℕ) :
    2^s * n^(-τ*(s:ℝ)/4) ≤ n^(-τ*(s:ℝ)/16) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 2 ≤ n^(τ/8) := (by norm_num : (2:ℝ) ≤ 4).trans
    (four_le hn' (by linarith only [hl]))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh s)
    (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) s)])
lemma tensor_total (hn : 1 ≤ n) (ht : τ ≤ 1) (hl : 10000 ≤ log n)
    (hs : (s:ℝ) ≤ n ^ ((1:ℝ)/10000)) :
    (4*(s:ℝ))^(8*s) * n^(-(s:ℝ)/12) ≤ n^(-τ*(s:ℝ)/16) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 4 ≤ n ^ ((9:ℝ)/10000) := four_le hn' (by linarith only [hl])
  have hx : 4*(s:ℝ) ≤ n ^ ((1:ℝ)/1000) := by
    refine (mul_le_mul hh hs (Nat.cast_nonneg _) (rpow_nonneg hn'.le _)).trans_eq ?_
    rw [← rpow_add hn']; norm_num
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx (8*s))
    (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn',Nat.cast_mul,Nat.cast_ofNat]
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) s),
      Nat.cast_nonneg (α:=ℝ) s])
lemma total_price (hn : 1 ≤ n) (ht : 0 < τ) (ht' : τ ≤ 1) (hl : 10000 ≤ log n)
    (hl' : 100 ≤ τ * log n) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ n ^ ((1:ℝ)/10000)) :
    2^s * n^(-τ*(s:ℝ)/4) + (4*(s:ℝ))^(8*s) * n^(-(s:ℝ)/12) ≤
      n^(-τ*(s:ℝ)/1000) := by
  have hn' := zero_lt_one.trans_le hn
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hh : 2 ≤ n^(τ*(s:ℝ)/32) := by
    refine (by norm_num : (2:ℝ) ≤ 4).trans (four_le hn' ?_)
    linarith only [hl',mul_le_mul_of_nonneg_left hs₁ (by linarith only [hl'] : 0 ≤ τ * log n)]
  refine (add_le_add (loop_total hn ht hl' s) (tensor_total hn ht' hl hs')).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) s)])
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill Real
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {w : V → V → Prop} {u : (I → V) → ℝ} {n s : ℕ} {τ : ℝ}
theorem second_moment [Nonempty I] [Nonempty V]
    (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ m : ℕ, Fintype.card I ≤ 2*m → (4*((fixedSet w).card:ℝ)/n)^m ≤ A)
    (hd : ∀ m : ℕ, Fintype.card I ≤ 6*m → (4/(n:ℝ))^m ≤ B) :
    avg (fun p => coeff w u p ^ 2) ≤
      2 ^ Fintype.card I * A + (4*(Fintype.card I:ℝ))^(8 * Fintype.card I) * B := by
  have he (p : Perm V) : coeff w u p ^ 2 =
      heavy w u p * coeff w u p + light w u p * coeff w u p := by
    rw [sq,← add_mul,← split_coeff hu]
  simp_rw [he]
  rw [avg_add]
  exact add_le_add (heavy_avg hw ht hu (by positivity)
    (fun _ hx => many_loops hw hx hn hn' ha hc))
    (light_avg hb hu hz ht (fun _ _ hx hy => few_loops hw hx hy hn hn' hd))
theorem partial_injection_raw (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ Fintype.card I) (hs' : (Fintype.card I:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000))
    (hf : ((fixedSet w).card:ℝ) ≤ (n:ℝ)^(1-τ)) :
    avg (fun p => coeff w u p ^ 2) ≤ (n:ℝ)^(-τ*(Fintype.card I:ℝ)/1000) := by
  let : Nonempty I := Fintype.card_pos_iff.mp hs
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine le_trans ?_ (total_price h₁ hτ hτ' hl hl' hs hs')
  exact second_moment hw hu hz ht hn hn' (by positivity) (by positivity)
    (fun _ h => loop_product h₁ hτ hl' hf (Nat.cast_nonneg _) h)
    (fun _ h => edge_product h₁ hl h)
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill Real ManyStep
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n s : ℕ} {τ : ℝ} {w : V → V → Prop} {u : Row V s}
omit [DecidableEq V] in
lemma energy_scale (u : Row V s) (a : ℝ) :
    energy (fun x => a*u x) = a^2 * energy u := by
  simp only [energy,mul_pow,mul_sum]
omit [DecidableEq V] in
lemma coeff_scale (u : Row V s) (w : V → V → Prop) (p : Perm V) (a : ℝ) :
    coeff w (fun x => a*u x) p = a^2 * coeff w u p := by
  simp only [coeff,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
omit [DecidableEq V] in
lemma entry_energy (u : Row V s) (x : Fin s → V) : u x ^ 2 ≤ energy u :=
  single_le_sum (f:=fun y => u y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
theorem homogeneous {B : ℝ} (hz : Harmonic u) (hu : ∀ x, ¬ Injective x → u x = 0)
    (h : ∀ v : Row V s, Harmonic v → (∀ x, ¬ Injective x → v x = 0) →
      energy v ≤ 1 → avg (fun p => coeff w v p ^ 2) ≤ B) :
    avg (fun p => coeff w u p ^ 2) ≤ B * energy u ^ 2 := by
  by_cases ht : 0 < energy u
  · let a := (√(energy u))⁻¹
    let v : Row V s := fun x => a * u x
    have ha : a^2 = (energy u)⁻¹ := by unfold a; rw [inv_pow,sq_sqrt ht.le]
    have hv : Harmonic v := by
      intro j z
      simp only [v,← mul_sum,hz j,mul_zero]
    have hh (x : Fin s → V) (hx : ¬ Injective x) : v x = 0 := by
      unfold v; rw [hu x hx,mul_zero]
    have hv' : energy v = 1 := by
      unfold v
      rw [energy_scale,ha,inv_mul_cancel₀ ht.ne']
    have he := h v hv hh hv'.le
    simp only [v,coeff_scale,mul_pow,ha,avg_mul,inv_pow] at he
    rw [inv_mul_le_iff₀ (by positivity),mul_comm] at he
    exact he
  have hx : energy u = 0 := le_antisymm (le_of_not_gt ht)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have he (x) : u x = 0 := by
    have hh := (entry_energy u x).trans hx.le
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  simp [coeff,he,avg_const,hx]
theorem scaled_injection (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (hn : n + 8*s ≤ 4*Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000))
    (hf : ((fixedSet w).card:ℝ) ≤ (n:ℝ)^(1-τ)) :
    avg (fun p => coeff w u p ^ 2) ≤ (n:ℝ)^(-τ*(s:ℝ)/1000) * energy u ^ 2 := by
  refine homogeneous hz hu ?_
  intro v hv hv' ht
  have hh := partial_injection_raw hw hv' hv ht (by rwa [Fintype.card_fin]) hn'
    hτ hτ' hl hl' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hf
  rwa [Fintype.card_fin] at hh
end
end PolyDiam.Arrow
end
section
namespace PolyDiam.Arrow
open Finset Function Equiv Law Real ManyStep LowDegree MatrixTransfer PrefixMixing
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ} {P : Tuple V i} {u : Row V s} {τ : ℝ}
def arrows (P : Tuple V i) (g w : Perm V) (x y : ↥(Complement.outside P)) :=
  w (g x.val) = g y.val
lemma arrows_partial (P : Tuple V i) (g w : Perm V) : Partial (arrows P g w) where
  next a b := Subtype.ext (g.injective (a.symm.trans b))
  prev a b := Subtype.ext (g.injective (w.injective (a.trans b.symm)))
lemma arrows_fixed (P : Tuple V i) (g w : Perm V) :
    (fixedSet (arrows P g w)).card ≤ fixed w := by
  refine card_le_card_of_injOn (fun x : ↥(Complement.outside P) => g x.val) ?_
    (g.injective.comp Subtype.val_injective).injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
lemma restrict_sum (hu : harmonic prefixRow P u) (f : Row V s)
    (hf : ∀ z, u z = 0 → f z = 0) :
    (∑ z, f z) = ∑ z : Fin s → ↥(Complement.outside P), f (fun j => (z j).val) := by
  let lift (z : Fin s → ↥(Complement.outside P)) := fun j => (z j).val
  have hi : Injective lift := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have he : (∑ z ∈ univ.image lift, f z) = ∑ z, f (lift z) := sum_image hi.injOn
  refine (sum_subset (subset_univ _) ?_).symm.trans he
  intro x _ hx
  apply hf
  apply hu.1
  intro h
  let y (j : Fin s) : ↥(Complement.outside P) := ⟨x j,Complement.mem_outside.mpr (h.2 j)⟩
  exact hx (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
lemma restrict_energy (hu : harmonic prefixRow P u) :
    energy u = energy (Complement.restrict P u) :=
  restrict_sum hu (fun z => u z^2) (fun z hz => by rw [hz]; norm_num)
omit [Fintype V] [DecidableEq V] in
lemma arrow_entry (g w : Perm V) (x y : Fin s → V) :
    (∀ j, w (g (x j)) = g (y j)) ↔ postperm (Fin s) (g⁻¹ * w * g) x = y := by
  rw [funext_iff]
  exact forall_congr' fun j => (g.symm_apply_eq).symm
lemma ambient_coeff (hu : harmonic prefixRow P u) (g w : Perm V)
    (p : Perm ↥(Complement.outside P)) :
    corr u u ((g * Perm.ofSubtype p)⁻¹ * w * (g * Perm.ofSubtype p)) =
      coeff (arrows P g w) (Complement.restrict P u) p := by
  let a := g * Perm.ofSubtype p
  let d := a⁻¹ * w * a
  have he (x : Fin s → ↥(Complement.outside P)) (j : Fin s) :
      a (x j).val = g (p (x j)).val := by
    rw [show a = g * Perm.ofSubtype p from rfl,Perm.mul_apply,
      Perm.ofSubtype_apply_of_mem _ (x j).property]
  let lift (z : Fin s → ↥(Complement.outside P)) := fun j => (z j).val
  have hm (x y : Fin s → ↥(Complement.outside P)) :
      Meets (arrows P g w) x y p ↔ postperm (Fin s) d (lift x) = lift y := by
    rw [← arrow_entry a w]
    unfold lift
    simp only [he]
    rfl
  rw [corr,restrict_sum hu _ (fun z hz => by rw [hz,zero_mul]),coeff]
  refine sum_congr rfl fun x _ => ?_
  let f (y : Fin s → V) := u (lift x) * u y * event (postperm (Fin s) d (lift x) = y)
  have hh : (∑ y, f y) = u (lift x) * u (postperm (Fin s) d (lift x)) := by
    simp only [f,event,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  refine hh.symm.trans ((restrict_sum hu f (fun z hz => by simp [f,hz])).trans ?_)
  refine sum_congr rfl fun y _ => ?_
  rw [hm]
  rfl
theorem ambient (hu : harmonic prefixRow P u) (g w : Perm V)
    (hn : Fintype.card V + 8*s ≤ 4*(Fintype.card V-i)) (hn' : 0 < Fintype.card V)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log (Fintype.card V))
    (hl' : 100 ≤ τ * log (Fintype.card V))
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/10000))
    (hf : (fixed w:ℝ) ≤ (Fintype.card V:ℝ)^(1-τ)) :
    (Prob.unif ↥(Complement.outside P)).E (fun p =>
      corr u u ((g * Perm.ofSubtype p)⁻¹ * w * (g * Perm.ofSubtype p)) ^ 2) ≤
      (Fintype.card V:ℝ)^(-τ*(s:ℝ)/1000) * energy u ^ 2 := by
  have hv : ∀ x, ¬ Injective x → Complement.restrict P u x = 0 :=
    fun x hx => Classical.byContradiction fun h => hx (Complement.support hu x h)
  simp_rw [ambient_coeff hu]
  rw [restrict_energy hu]
  exact scaled_injection (arrows_partial P g w) hv (Complement.harmonic hu)
    (by rwa [Complement.card]) hn' hτ hτ' hl hl' hs hs'
    ((Nat.cast_le.mpr (arrows_fixed P g w)).trans hf)
end
end PolyDiam.Arrow
end
end BabaiDiameter
namespace BabaiDiameter
section
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
def TestBound (p : Prob V) (E : Finset V) (b m : ℕ) (δ : ℝ) : Prop :=
  ∀ (R : Tuple V b) (B : Finset V), B.card ≤ m → (∀ j, R j ∉ B) →
    ∀ F : Perm V → Perm V → ℝ, (∀ h g, |F h g| ≤ 1) →
    (∀ h g g' : Perm V, (∀ x ∈ B, g x = g' x) → F h g = F h g') →
    |p.E (fun h => p.E (fun g => ManyStep.gate (E.image h) (onTuple b g R) * F h g)) -
      p.E (fun h => (Prob.unif V).E (fun g => ManyStep.gate (E.image h) (onTuple b g R) * F h g))| ≤
      rho b E * δ
def Comparison (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (σ : Prob X) (k : ℕ) (E : Finset X),
    let n := Fintype.card X
    n₀ ≤ n → 100000000 ≤ log n → mark n ≤ k → (k:ℝ) ≤ PolyDiam.gate n →
      Precise σ k → (n:ℝ)^((49:ℝ)/100) ≤ E.card →
      TestBound σ E (k/4) (k - k/4 + 4*(k/100000)) ((n:ℝ)^(-(k:ℝ)/100))
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
lemma average_sq (μ : Mean X) (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x)^2 ≤ u x * v x) :
    (μ.E f)^2 ≤ μ.E u * μ.E v := by
  let a (x : X) := √(μ.w x * u x)
  let b (x : X) := √(μ.w x * v x)
  have ha (x) : a x ^ 2 = μ.w x * u x := sq_sqrt (mul_nonneg (μ.nn _) (hu _))
  have hb (x) : b x ^ 2 = μ.w x * v x := sq_sqrt (mul_nonneg (μ.nn _) (hv _))
  have ht : |μ.E f| ≤ ∑ x, a x * b x := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [sq_abs,mul_pow,mul_pow,ha,hb]
    have hh := mul_le_mul_of_nonneg_left (hf x) (sq_nonneg (μ.w x))
    exact hh.trans_eq (by ring)
  have hh := sum_mul_sq_le_sq_mul_sq univ a b
  simp_rw [ha,hb] at hh
  exact (sq_abs (μ.E f)).symm.trans_le
    ((pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hh)
lemma average_fourth (μ : Mean X) (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x)^4 ≤ (u x)^2 * v x) :
    (μ.E f)^4 ≤ (μ.E u)^2 * μ.E v := by
  have bound (x) : f x^2 ≤ u x * √(v x) := by
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hu _) (sqrt_nonneg _))).mp
    rw [mul_pow,sq_sqrt (hv _),← pow_mul]
    exact hf _
  have h := average_sq μ f u _ hu (fun _ => sqrt_nonneg _) bound
  have hs := μ.squares (fun x => √(v x))
  simp_rw [sq_sqrt (hv _)] at hs
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
lemma mean_products (μ : Mean X) (a b : X → ℝ) :
    (μ.E fun x => a x*b x)^2 ≤ (μ.E fun x => a x^2) * μ.E (fun x => b x^2) :=
  average_sq μ _ _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow ..).le)
lemma sum_sq (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x)^2 ≤ u x * v x) :
    (∑ x, f x)^2 ≤ (∑ x, u x) * ∑ x, v x := by
  cases isEmpty_or_nonempty X with
  | inl h => simp [sum_of_isEmpty]
  | inr h =>
    have h₀ := average_sq Mean.uniform f u v hu hv hf
    rw [Mean.all,Mean.all,Mean.all,div_pow,div_mul_div_comm,← _root_.sq] at h₀
    exact (div_le_div_iff_of_pos_right (by positivity)).mp h₀
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y]
def pool (r : X → I) (x : X) := univ.filter fun y => r y = r x
lemma own (r : X → I) (x : X) : x ∈ pool r x := mem_filter.mpr ⟨mem_univ _,rfl⟩
lemma pos_pool (r : X → I) (x : X) : 0 < ((pool r x).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,own _ _⟩)
lemma pool_eq {r : X → I} {x y : X} (h : r y = r x) : pool r y = pool r x := by
  simp only [pool,h]
def draw (r : X → I) (x : X) : Mean X where
  w y := if r y = r x then ((pool r x).card:ℝ)⁻¹ else 0
  nn _ := by split <;> positivity
  total := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (pos_pool r x).ne'
lemma draw_E (r : X → I) (x : X) (f : X → ℝ) :
    (draw r x).E f = ((pool r x).card:ℝ)⁻¹ * ∑ y ∈ pool r x, f y := by
  simp only [Mean.E,draw,ite_mul,zero_mul,← sum_filter,← mul_sum,pool]
lemma draw_only {r : X → I} {x y : X} (h : (draw r x).w y ≠ 0) : r y = r x :=
  by_contra fun e => h (if_neg e)
lemma draw_same {r : X → I} {x y : X} (h : r y = r x) : draw r y = draw r x := by
  unfold draw
  congr 1
  funext z
  simp only [h,pool_eq h]
lemma draw_symm (r : X → I) (x y : X) : (draw r x).w y = (draw r y).w x := by
  by_cases h : r y = r x
  · simp only [draw,h,pool_eq h,↓reduceIte]
  · simp only [draw,h,Ne.symm h,↓reduceIte]
lemma reroll [Nonempty X] (r : X → I) (f : X → ℝ) :
    Mean.uniform.E (fun x => (draw r x).E f) = Mean.uniform.E f := by
  rw [Mean.all,Mean.all]
  apply congrArg (· / (Fintype.card X:ℝ))
  unfold Mean.E
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [fun y => draw_symm r y x]
  rw [← sum_mul,(draw r x).total,one_mul]
def refineBy (r : X → I) (c : X → Y) (x : X) := (r x,c x)
lemma pool_finer (r : X → I) (c : X → Y) (x y : X) (hy : y ∈ pool r x) :
    pool (refineBy r c) y = (pool r x).filter fun z => c z = c y := by
  rw [← pool_eq (mem_filter.mp hy).2]
  ext z
  simp [pool,refineBy]
omit [Fintype X] in
lemma class_sum (A : Finset X) (c : X → Y) :
    ∑ x ∈ A, (((A.filter fun z => c z = c x).card:ℝ))⁻¹ = (A.image c).card := by
  rw [← sum_fiberwise_of_maps_to (t:=A.image c) (g:=c) (fun x hx => mem_image_of_mem c hx)]
  rw [show ((A.image c).card : ℝ) = ∑ _ ∈ A.image c, (1:ℝ) by simp]
  apply sum_congr rfl
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hp : (0:ℝ) < (A.filter fun z => c z = c x).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  rw [sum_congr rfl (fun z hz => by
    rw [(mem_filter.mp hz).2] : ∀ z ∈ A.filter (fun z => c z = c x),
      (((A.filter fun u => c u = c z).card:ℝ))⁻¹ = (((A.filter fun u => c u = c x).card:ℝ))⁻¹)]
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y]
variable (r : X → I) (c : X → Y)
def ratio (x : X) : ℝ :=
  (pool r x).card * ((pool (refineBy r c) x).card:ℝ)⁻¹
def weight (x y : X) := if c y = c x then ratio r c x else 0
lemma refine_draw (x : X) (f : X → ℝ) :
    (draw r x).E (fun y => weight r c x y * f y) = (draw (refineBy r c) x).E f := by
  unfold Mean.E
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  apply congrArg (· * f y)
  by_cases h : r y = r x
  · by_cases he : c y = c x
    · have h₁ := pos_pool r x
      simp only [draw,weight,h,he,↓reduceIte,ratio,inv_mul_cancel_left₀ h₁.ne']
      simp [refineBy,h,he]
    · simp [draw,refineBy,weight,h,he]
  · simp [draw,h,refineBy]
lemma weight_sq (x : X) :
    (draw r x).E (fun y => weight r c x y ^ 2) = ratio r c x := by
  have e (y) : weight r c x y ^ 2 = weight r c x y * ratio r c x := by
    unfold weight
    split <;> ring
  simp_rw [e]
  rw [refine_draw,Mean.const]
lemma ratio_mean (x : X) :
    (draw r x).E (ratio r c) = ((pool r x).image c).card := by
  rw [draw_E,← class_sum]
  have h (y) (hy : y ∈ pool r x) : ratio r c y =
      (pool r x).card * (((pool r x).filter fun z => c z = c y).card:ℝ)⁻¹ := by
    rw [ratio,pool_eq (mem_filter.mp hy).2,pool_finer r c x y hy]
  rw [sum_congr rfl h,← mul_sum,inv_mul_cancel_left₀ (pos_pool r x).ne']
variable [Nonempty X]
lemma forget {K : ℝ} (hl : ∀ x, (((pool r x).image c).card:ℝ) ≤ K)
    (F : X → X → ℝ) :
    (Mean.uniform.E (fun x => (draw (refineBy r c) x).E (F x)))^2 ≤
      K * Mean.uniform.E (fun x => (draw r x).E (fun y => F x y ^ 2)) := by
  let μ : Mean (X × X) := Mean.uniform.pair (draw r)
  have h := mean_products μ (fun z => weight r c z.1 z.2) (fun z => F z.1 z.2)
  simp only [μ,Mean.pair_E,refine_draw,weight_sq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Mean.nonneg _ fun _ =>
    Mean.nonneg _ fun _ => sq_nonneg _))
  rw [← reroll r]
  exact Mean.bounded _ fun x => (ratio_mean r c x).trans_le (hl x)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y] [Fintype Z] [Nonempty X]
def conditional (r : X → I) (v : X → Z → ℝ) (x : X) (z : Z) :=
  (draw r x).E fun y => v y z
lemma conditional_test (r : X → I) (v u : X → Z → ℝ)
    (hu : ∀ x y, r y = r x → u y = u x) :
    Mean.uniform.E (fun x => ∑ z, conditional r v x z * u x z) =
    Mean.uniform.E (fun x => ∑ z, v x z * u x z) := by
  conv_rhs => rw [← reroll r]
  apply Mean.congr
  intro x
  rw [Mean.through]
  apply sum_congr rfl
  intro z _
  rw [conditional,← Mean.right]
  apply le_antisymm
  · exact Mean.mono_on _ fun y hy => by rw [hu x y (draw_only hy)]
  · exact Mean.mono_on _ fun y hy => by rw [hu x y (draw_only hy)]
lemma conditional_energy (r : X → I) (v : X → Z → ℝ) :
    Mean.uniform.E (fun x => ∑ z, (conditional r v x z)^2) =
    Mean.uniform.E (fun x => (draw r x).E fun y => ∑ z, v x z * v y z) := by
  simp_rw [_root_.sq]
  rw [conditional_test r v (conditional r v) (fun x y h => by funext z; rw [conditional, conditional, draw_same h])]
  apply Mean.congr
  intro x
  rw [Mean.through]
  exact sum_congr rfl fun _ _ => (Mean.left ..).symm
theorem fourth (r : X → I) (c : X → Y) (v : X → Z → ℝ) (u : Y → Z → ℝ)
    {K : ℝ} (hl : ∀ x, (((pool r x).image c).card:ℝ) ≤ K) :
    (Mean.uniform.E (fun x => ∑ z, v x z * u (c x) z))^4 ≤
      (Mean.uniform.E (fun x => ∑ z, u (c x) z ^ 2))^2 *
      (K * Mean.uniform.E (fun x => (draw r x).E fun y => (∑ z, v x z * v y z)^2)) := by
  let T := refineBy r c
  let a := conditional T v
  have he : ∀ x y, T y = T x → u (c y) = u (c x) :=
    fun _ _ hh => congrArg u (congrArg Prod.snd hh)
  have h := average_sq Mean.uniform (fun x => ∑ z, a x z * u (c x) z)
    (fun x => ∑ z, a x z ^ 2) (fun x => ∑ z, u (c x) z ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun x => sum_mul_sq_le_sq_mul_sq univ _ _)
  rw [show 4 = 2*2 by rfl,pow_mul,← conditional_test T v (fun x => u (c x)) he]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow,mul_comm,conditional_energy]
  exact mul_le_mul_of_nonneg_left (forget r c hl (fun x y => ∑ z, v x z * v y z)) (sq_nonneg _)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
structure Split (P : Tuple V i) (R : Tuple V b) (B : Finset V) : Prop where
  size : B.card = i-b
  inside : ∀ x ∈ B, ∃ j, P j = x
  apart : ∀ j, R j ∉ B
  hide : ∀ j, ∃ l, P l = R j
  cover : ∀ j, P j ∈ B ∨ ∃ l, R l = P j
omit [Fintype V] in
lemma split_prefix (P : Tuple V i) (hb : b ≤ i) :
    ∃ (R : Tuple V b) (B : Finset V), Split P R B := by
  let R := (Fin.castLEEmb hb).trans P
  let B := (univ.image P) \ (univ.image R)
  have f (j : Fin b) : ∃ l, P l = R j := ⟨Fin.castLE hb j,rfl⟩
  have sub : univ.image R ⊆ univ.image P := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ ((Fin.castLEEmb hb) j))
  refine ⟨R,B,?_,?_,?_,f,?_⟩
  · simp only [B,card_sdiff_of_subset sub,card_image_of_injective _ P.injective,
      card_image_of_injective _ R.injective,card_univ,Fintype.card_fin]
  · intro x hx
    simpa using (mem_sdiff.mp hx).1
  · intro j h
    exact (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
  · intro j
    by_cases hx : P j ∈ univ.image R
    · right; simpa using hx
    exact Or.inl (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),hx⟩)
abbrev Sample (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) :=
  ↥(ball S W) × ↥A
def word (x : Sample S W A) := x.1.val
def code (h : Perm V) (x : Sample S W A) := word x * h * x.2.val⁻¹
def recKey (B : Finset V) (g h : Perm V) (x : Sample S W A) : Perm V × (↥B → V) :=
  (code h x,fun y => word x (g y))
def output (P : Tuple V i) (g : Perm V) (x : Sample S W A) :=
  onTuple i (word x*g) P
lemma code_word {x y : Sample S W A} (he : code h y = code h x) (hw : word y = word x) :
    y = x := by
  unfold code at he
  rw [hw] at he
  exact Prod.ext (Subtype.ext hw) (Subtype.ext (inv_injective (mul_left_cancel he)))
lemma code_eval (x : Sample S W A) (g h : Perm V) (v : V) :
    code h x (x.2.val (h⁻¹ (g v))) = word x (g v) := by
  simp [code,Perm.mul_apply]
lemma on_record {x y : Sample S W A} (e : recKey B g h y = recKey B g h x)
    {z : V} (hz : z ∈ B) : word y (g z) = word x (g z) :=
  congrFun (congrArg Prod.snd e) ⟨z,hz⟩
lemma directions {x y : Sample S W A} (hp : Split P R B)
    (e : recKey B g h y = recKey B g h x)
    (he : ∀ j, word y (g (R j)) = word x (g (R j))) :
    output P g y = output P g x := by
  apply Function.Embedding.ext
  intro j
  change word y (g (P j)) = word x (g (P j))
  rcases hp.cover j with hz|⟨l,hl⟩
  · exact on_record e hz
  rw [← hl,he]
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
lemma pool_labels (hp : Split P R B)
    (he : ∀ j, (onTuple b g R) j ∈ E.image h)
    {L : ℝ} (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (x : Sample S W A) :
    (((pool (recKey B g h) x).image (output P g)).card:ℝ) ≤ L^b := by
  choose f hf using hp.hide
  let φ (Q : Tuple V i) (j : Fin b) := (code h x)⁻¹ (Q (f j))
  let T (j : Fin b) := A.image fun a => a (h⁻¹ (g (R j)))
  have hm (j) : h⁻¹ (g (R j)) ∈ E := by
    obtain ⟨z,hz,hz'⟩ := mem_image.mp (he j)
    change h z = g (R j) at hz'
    rw [← hz']; simpa using hz
  have hh (y : Sample S W A) (hy : y ∈ pool (recKey B g h) x) (j : Fin b) :
      φ (output P g y) j = y.2.val (h⁻¹ (g (R j))) := by
    have hcode : code h y = code h x := congrArg Prod.fst (mem_filter.mp hy).2
    change (code h x).symm (word y (g (P (f j)))) = _
    rw [← hcode,hf,← code_eval y g h (R j),Equiv.symm_apply_apply]
  have sub : ((pool (recKey B g h) x).image (output P g)).card ≤
      (Fintype.piFinset T).card := by
    apply card_le_card_of_injOn φ
    · intro Q hQ
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
      exact Fintype.mem_piFinset.mpr fun j => mem_image.mpr ⟨_,y.2.property,(hh y hy j).symm⟩
    intro Q hQ Q' hQ' e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hQ'
    apply directions hp ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    intro j
    have eq := (code h x).symm.injective (congrFun e j)
    change word y (g (P (f j))) = word z (g (P (f j))) at eq
    rwa [hf] at eq
  rw [Fintype.card_piFinset] at sub
  refine (Nat.cast_le.mpr sub).trans ?_
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _ : Fin b, L := by
      exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hl _ (hm j))
    _ = _ := by simp
lemma records_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W)
    (hh : h ∈ ball S W) (B : Finset V) (g : Perm V) :
    (univ.image (recKey (S:=S) (W:=W) (A:=A) B g h)).card ≤
      (ball S (30*W)).card * (Fintype.card V)^B.card := by
  have hc : univ.image (recKey (S:=S) (W:=W) (A:=A) B g h) ⊆
      ball S (30*W) ×ˢ (univ : Finset (↥B → V)) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have hx : word x ∈ ball S W := x.1.property
    have hy : x.2.val ∈ ball S W := ha x.2.property
    exact mem_product.mpr ⟨ball_mono (by omega : W+W+W ≤ 30*W)
      (WordBall.mul_mem (WordBall.mul_mem hx hh) (WordBall.inv_mem hs hy)),mem_univ _⟩
  simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_coe] using card_le_card hc
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
lemma average_word (f : Perm V → ℝ) :
    Mean.uniform.E (fun x : Sample S W A => f (word x)) =
      (Mean.law (Five.ballLaw S W)).E f := by
  rw [Mean.all]
  simp only [Sample,word,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,Mean.E,Mean.law,Five.ballLaw,
    ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  rw [show (∑ x : ↥(ball S W), f x.val) = ∑ x ∈ ball S W, f x from Finset.sum_attach _ _]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=↥A))
  rw [Fintype.card_coe] at hp
  have hn : 0 < ((ball S W).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem S W⟩)
  field_simp
def quotient (x y : Sample S W A) := (word y)⁻¹ * word x
def second (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) [Nonempty ↥A]
    (B : Finset V) (v : Row V s) (h g : Perm V) :=
  Mean.uniform.E fun x : Sample S W A =>
    (draw (recKey B g h) x).E fun y =>
      (corr v v (g⁻¹ * quotient x y * g))^2
def workRow (S : Finset (Perm V)) (W : ℕ) (g : Perm V) (P : Tuple V i)
    (v : Row V s) (u : Rows V i s) :=
  (Mean.law (Five.ballLaw S W)).E fun d =>
    corr v (u (onTuple i (d*g) P)) (d*g)
def outputCost (S : Finset (Perm V)) (W : ℕ) (g : Perm V)
    (P : Tuple V i) (u : Rows V i s) :=
  (Mean.law (Five.ballLaw S W)).E fun d => energy (u (onTuple i (d*g) P))
lemma second_nn (v : Row V s) :
    0 ≤ second S W A B v h g :=
  Mean.nonneg _ fun _ => Mean.nonneg _ fun _ => sq_nonneg _
lemma output_nn (u : Rows V i s) :
    0 ≤ outputCost S W g P u :=
  Mean.nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
lemma pay (hp : Split P R B)
    (he : ∀ j, (onTuple b g R) j ∈ E.image h)
    {L : ℝ} (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (v : Row V s) (u : Rows V i s) :
    workRow S W g P v u ^4 ≤
      outputCost S W g P u ^2 * (L^b * second S W A B v h g) := by
  let a (x : Sample S W A) (z : Fin s → V) := v (postperm (Fin s) (word x*g)⁻¹ z)
  have aux (x : Sample S W A) :
      (∑ z, a x z * u (output P g x) z) =
        corr v (u (output P g x)) (word x*g) := by
    have h1 : postperm (Fin s) (1 : Perm V) = 1 := Equiv.ext fun _ => rfl
    simpa only [one_mul,h1,Perm.one_apply] using (corr_shift v (u (output P g x)) 1 (word x*g)).symm
  have aux' (x y : Sample S W A) :
      (∑ z, a x z * a y z) = corr v v (g⁻¹ * quotient x y * g) := by
    rw [show g⁻¹ * quotient x y * g = (word y*g)⁻¹ * (word x*g) by
      simp only [quotient,mul_inv_rev,mul_assoc]]
    exact (corr_shift v v (word y*g)⁻¹ (word x*g)).symm
  have hh := fourth (recKey B g h) (output P g) a u (pool_labels hp he hl)
  simp_rw [aux,aux'] at hh
  unfold workRow outputCost
  rw [← average_word (A:=A),← average_word (A:=A)]
  exact hh
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
def gated (p q : Prob V) (E : Finset V) (R : Tuple V b)
    (F : Perm V → Perm V → ℝ) :=
  (Mean.law p).E fun h => (Mean.law q).E fun g =>
    ManyStep.gate (E.image h) (onTuple b g R) * F h g
lemma reverse_mass (p : Prob V) (P Q : Tuple V b) : p.reverse.imageMass P Q = p.imageMass Q P := by
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  have hiff : onTuple b g⁻¹ P = Q ↔ onTuple b g Q = P :=
    ((onTuple b g).symm_apply_eq).trans eq_comm
  simp only [Equiv.inv_apply,Prob.reverse,inv_inv,hiff]
lemma input_mass (hp : Five.Close p b ((1:ℝ)/2)) (E : Finset V) (R : Tuple V b) :
    rho b E / 2 ≤ (Mean.law p).E (fun h => ManyStep.gate (E.image h) R) := by
  have hn : (0:ℝ) < Fintype.card (Tuple V b) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨R⟩)
  simp only [Family.gate_image]
  rw [← reverse_E p (fun g => ManyStep.gate E (onTuple b g R)),Mean.expectation,
    Prob.E_image p.reverse R (ManyStep.gate E),← unif_gate E R,Mean.expectation,
    Prob.E_unif R (ManyStep.gate E),sum_div]
  apply sum_le_sum
  intro Q _
  rw [reverse_mass,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (gate_range _ _).1
  have hh := (abs_le.mp (hp Q R)).1
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← mul_div_assoc,mul_inv_cancel₀ hn.ne']
  linarith only [hh]
lemma average_pay (hp : Split P R B) (he : b ≤ E.card)
    (hc : Five.Close p b ((1:ℝ)/2))
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (v : Row V s) (u : Rows V i s) :
    ((Mean.law p).E fun g => workRow S W g P v u)^4 ≤
      ((Mean.law p).E fun g => outputCost S W g P u)^2 *
        ((2*L^b/rho b E) * gated p p E R (second S W A B v)) := by
  let μ := Mean.law p
  let F (g h : Perm V) := ManyStep.gate (E.image h) (onTuple b g R)
  let H (g : Perm V) := μ.E fun h => F g h * second S W A B v h g
  have hρ := rho_pos E he
  have hx : gated p p E R (second S W A B v) = μ.E H := μ.swap μ _
  rw [hx,← Mean.left]
  refine average_fourth μ _ _ _ (fun g => output_nn _) (fun g =>
    mul_nonneg (by positivity) (μ.nonneg fun h => mul_nonneg (gate_range _ _).1 (second_nn _))) ?_
  intro g
  let w := workRow S W g P v u
  let C := outputCost S W g P u
  have hpt (h : Perm V) :
      F g h * w^4 ≤ (C^2*L^b) * (F g h * second S W A B v h g) := by
    unfold F ManyStep.gate
    split
    · rename_i hh
      rw [one_mul,one_mul,mul_assoc]
      exact pay hp hh hl v u
    · simp
  have ht := μ.mono hpt
  rw [Mean.right,Mean.left] at ht
  have hy : rho b E/2*w^4 ≤ (C^2 * L^b) * H g :=
    (mul_le_mul_of_nonneg_right (input_mass hc E (onTuple b g R)) (by positivity)).trans ht
  change w^4 ≤ C^2*(2*L^b/rho b E * H g)
  apply (mul_le_mul_iff_right₀ (half_pos hρ)).mp
  exact hy.trans_eq (by field_simp)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
lemma form_E (p : Prob V) (S : Finset (Perm V)) (W : ℕ) (v u : Rows V i s) :
    form i s (p.thenP (Five.ballLaw S W)) v u =
      ∑ P, (Mean.law p).E fun g => workRow S W g P (v P) u := by
  rw [ManyStep.form,Prob.E_thenP]
  change (Mean.law p).E (fun g => (Mean.law (Five.ballLaw S W)).E
    (fun d => ∑ P, corr (v P) (u (onTuple i (d*g) P)) (d*g))) = _
  simp_rw [Mean.through]
  rfl
lemma output_total (p : Prob V) (S : Finset (Perm V)) (W : ℕ) (u : Rows V i s) :
    (∑ P, (Mean.law p).E fun g => outputCost S W g P u) =
    ∑ P, energy (u P) := by
  simp only [outputCost,← Mean.through]
  have he (d g : Perm V) :
      (∑ P, energy (u (onTuple i (d*g) P))) = ∑ P, energy (u P) :=
    Equiv.sum_comp (onTuple i (d*g)) (fun P => energy (u P))
  simp only [he,Mean.const]
theorem row_bound (hb : b ≤ i) (he : b ≤ E.card) (hc : Five.Close p b ((1:ℝ)/2))
    {L δ : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (hsec : ∀ (P : Tuple V i) (R : Tuple V b) (B : Finset V), Split P R B →
      ∀ v : Row V s, harmonic prefixRow P v →
      2*L^b/rho b E * gated p p E R (second S W A B v) ≤ δ^4 * energy v ^ 2) :
    RowBound i s (p.thenP (Five.ballLaw S W)) δ := by
  intro v u hh hv hu
  let X (P : Tuple V i) := (Mean.law p).E fun g => workRow S W g P (v P) u
  let Y (P : Tuple V i) := (Mean.law p).E fun g => outputCost S W g P u
  have hy (P) : 0 ≤ Y P := Mean.nonneg _ fun _ => output_nn _
  have hz (P) : 0 ≤ energy (v P) := sum_nonneg fun _ _ => sq_nonneg _
  have hxy (P) : (X P)^2 ≤ Y P * (δ^2 * energy (v P)) := by
    obtain ⟨R,B,hs⟩ := split_prefix P hb
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hy P) (mul_nonneg (sq_nonneg _) (hz P)))).mp
    rw [← pow_mul,mul_pow,mul_pow,← pow_mul]
    exact (average_pay hs he hc hL hl (v P) u).trans
      (mul_le_mul_of_nonneg_left (hsec P R B hs _ (hh P)) (sq_nonneg _))
  apply (sq_le_sq₀ (abs_nonneg _) hd).mp
  rw [sq_abs,form_E]
  refine (sum_sq X Y _ hy (fun P => mul_nonneg (sq_nonneg _) (hz P)) hxy).trans ?_
  have hu' : ∑ P, Y P ≤ 1 := (output_total p S W u).trans_le hu
  have hv' : ∑ P, δ^2 * energy (v P) ≤ δ^2 := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) hv
  exact le_trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hz _)) hu') hv'
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
abbrev Pair (V : Type) (s : ℕ) := (Fin s → V) × (Fin s → V)
abbrev Four (V : Type) (s : ℕ) := Pair V s × Pair V s
def pairTerm (v : Row V s) (x : Pair V s) := v x.1 * v x.2
def factor (v : Row V s) (x : Four V s) := pairTerm v x.1 * pairTerm v x.2
def fits (a : Perm V) (x : Pair V s) : ℝ :=
  if postperm (Fin s) a x.1 = x.2 then 1 else 0
def both (a : Perm V) (x : Four V s) := fits a x.1 * fits a x.2
lemma corr_pairs (v : Row V s) (a : Perm V) :
    corr v v a = ∑ x, pairTerm v x * fits a x := by
  rw [Fintype.sum_prod_type]
  simp only [pairTerm,fits,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  rfl
lemma corr_four (v : Row V s) (a : Perm V) :
    corr v v a ^ 2 = ∑ x, factor v x * both a x := by
  rw [corr_pairs,_root_.sq,sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by unfold factor both; dsimp; ring
def decision (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) [Nonempty ↥A]
    (B : Finset V) (z : Four V s) (h g : Perm V) :=
  Mean.uniform.E fun x : Sample S W A =>
    (draw (recKey B g h) x).E fun y => both (g⁻¹ * quotient x y * g) z
lemma decision_unit (z : Four V s) :
    |decision S W A B z h g| ≤ 1 := by
  refine (Mean.abs_le _ _).trans (Mean.bounded _ fun _ => ?_)
  refine (Mean.abs_le _ _).trans (Mean.bounded _ fun _ => ?_)
  unfold both fits
  split <;> split <;> norm_num
lemma second_four (v : Row V s) :
    second S W A B v h g = ∑ z, factor v z * decision S W A B z h g := by
  simp only [second,corr_four,Mean.through,Mean.left,decision]
lemma gated_four (v : Row V s) (q : Prob V) :
    gated p q E R (second S W A B v) =
      ∑ z, factor v z * gated p q E R (decision S W A B z) := by
  simp only [gated,second_four,mul_sum,Mean.through]
  apply sum_congr rfl
  intro z _
  rw [← Mean.left]
  apply Mean.congr
  intro h
  rw [← Mean.left]
  apply Mean.congr
  intro g
  ring
omit [DecidableEq V] in
lemma factor_sum (v : Row V s) :
    (∑ z, |factor v z|) ≤ (Fintype.card V:ℝ)^(2*s) * energy v ^ 2 := by
  have h₁ : (∑ z, |v z|)^2 ≤ (Fintype.card V:ℝ)^s * energy v := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin s → V => (1:ℝ)) (fun z => |v z|)
    simpa [Fintype.card_fun,energy] using hh
  have h₂ : ∑ z, |pairTerm v z| = (∑ z, |v z|)^2 := by
    rw [Fintype.sum_prod_type,_root_.sq]
    simp only [pairTerm,abs_mul,← mul_sum,← sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [factor,abs_mul,← mul_sum,← sum_mul,h₂]
  rw [← _root_.sq,mul_comm 2 s,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h₁ 2
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
def coords (x : Pair V s) := univ.image x.1 ∪ univ.image x.2
def seen (B : Finset V) (x : Four V s) := B ∪ (coords x.1 ∪ coords x.2)
omit [Fintype V] in
lemma coords_le (x : Pair V s) : (coords x).card ≤ s+s := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (by simpa using (card_image_le (f:=x.1) (s:=univ)))
    (by simpa using (card_image_le (f:=x.2) (s:=univ)))
omit [Fintype V] in
lemma seen_le (x : Four V s) : (seen B x).card ≤ B.card+4*s := by
  have h := (card_union_le _ _).trans (Nat.add_le_add (coords_le x.1) (coords_le x.2))
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (by omega :
    (coords x.1 ∪ coords x.2).card ≤ 4*s))
omit [Fintype V] [DecidableEq V] in
lemma fits_iff (a g : Perm V) (x : Pair V s) :
    postperm (Fin s) (g⁻¹*a*g) x.1 = x.2 ↔ ∀ l, a (g (x.1 l)) = g (x.2 l) := by
  rw [funext_iff]
  exact forall_congr' fun _ => g.symm_apply_eq
omit [Fintype V] in
lemma fits_congr (a g g' : Perm V) (x : Pair V s)
    (e : ∀ y ∈ coords x, g y = g' y) :
    fits (g⁻¹*a*g) x = fits (g'⁻¹*a*g') x := by
  unfold fits
  have e₁ (l) := e _ (mem_union.mpr (Or.inl (mem_image_of_mem x.1 (mem_univ l))))
  have e₂ (l) := e _ (mem_union.mpr (Or.inr (mem_image_of_mem x.2 (mem_univ l))))
  simp only [fits_iff,e₁,e₂]
omit [Nonempty ↥A] in
lemma rec_congr {g' : Perm V} (e : ∀ y ∈ B, g y = g' y) :
    recKey (S:=S) (W:=W) (A:=A) B g h = recKey B g' h := by
  funext x
  exact Prod.ext rfl (funext fun y => congrArg (word x) (e _ y.property))
lemma decision_congr (z : Four V s) (h g g' : Perm V)
    (e : ∀ y ∈ seen B z, g y = g' y) :
    decision S W A B z h g = decision S W A B z h g' := by
  have e₀ : ∀ y ∈ B, g y = g' y := fun y hy => e y (mem_union_left _ hy)
  have e₁ : ∀ y ∈ coords z.1, g y = g' y :=
    fun y hy => e y (mem_union_right _ (mem_union_left _ hy))
  have e₂ : ∀ y ∈ coords z.2, g y = g' y :=
    fun y hy => e y (mem_union_right _ (mem_union_right _ hy))
  simp only [decision,rec_congr e₀,both,fits_congr _ g g' z.1 e₁,fits_congr _ g g' z.2 e₂]
lemma fresh_pair (hp : Split P R B) (v : Row V s) (hv : harmonic prefixRow P v)
    (z : Pair V s) (hz : pairTerm v z ≠ 0) (j : Fin b) : R j ∉ coords z := by
  obtain ⟨l,hl⟩ := hp.hide j
  have h (x : Fin s → V) (hx : v x ≠ 0) : R j ∉ univ.image x := by
    have hval : valid (prefixRow P) x := by_contra fun h => hx (hv.1 x h)
    intro hr
    obtain ⟨a,_,ha⟩ := mem_image.mp hr
    exact hval.2 a l (ha.trans hl.symm)
  exact fun he => (mem_union.mp he).elim (h _ (left_ne_zero_of_mul hz))
    (h _ (right_ne_zero_of_mul hz))
lemma fresh_seen (hp : Split P R B) (v : Row V s) (hv : harmonic prefixRow P v)
    (z : Four V s) (hz : factor v z ≠ 0) (j : Fin b) : R j ∉ seen B z := by
  intro he
  rcases mem_union.mp he with h|h
  · exact hp.apart j h
  exact (mem_union.mp h).elim (fresh_pair hp v hv _ (left_ne_zero_of_mul hz) j)
    (fresh_pair hp v hv _ (right_ne_zero_of_mul hz) j)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
theorem comparison {m : ℕ} {δ : ℝ} (hp : Split P R B)
    (hm : i-b+4*s ≤ m) (hd : 0 ≤ δ) (ht : TestBound p E b m δ)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    gated p p E R (second S W A B v) ≤
      gated p (Prob.unif V) E R (second S W A B v) +
      (Fintype.card V:ℝ)^(2*s) * energy v ^ 2 * (rho b E * δ) := by
  have he : 0 ≤ rho b E * δ := mul_nonneg (rho_nn _) hd
  rw [gated_four,gated_four,← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_sum v) he)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  by_cases hz : factor v z = 0
  · simp [hz]
  have hu : (seen B z).card ≤ m := (seen_le _).trans (by rwa [hp.size])
  have hx := ht R (seen B z) hu (fresh_seen hp v hv z hz) (decision S W A B z)
    (fun _ _ => decision_unit _) (decision_congr z)
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
lemma draw_self (r : Sample S W A → Perm V × (↥B → V)) :
    Mean.uniform.E (fun x => (draw r x).E fun y => if x = y then (1:ℝ) else 0) =
    (univ.image r).card / ((ball S W).card * (A.card:ℝ)) := by
  rw [Mean.all]
  have he (x) : (draw r x).E (fun y => if x = y then (1:ℝ) else 0) =
      ((pool r x).card:ℝ)⁻¹ := by
    rw [draw_E]
    simp [own]
  simp_rw [he]
  rw [show (∑ x, ((pool r x).card:ℝ)⁻¹) = ((univ.image r).card:ℝ) from class_sum univ r]
  simp only [Sample,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
def diagonal (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V))
    (m : ℕ) : ℝ :=
  ((ball S (30*W)).card:ℝ) * (Fintype.card V:ℝ)^m / ((ball S W).card * (A.card:ℝ))
lemma identity_bound (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W) (hh : h ∈ ball S W) :
    Mean.uniform.E (fun x : Sample S W A => (draw (recKey B g h) x).E fun y =>
      if x = y then (1:ℝ) else 0) ≤ diagonal S W A B.card := by
  rw [draw_self]
  exact div_le_div_of_nonneg_right (by exact_mod_cast records_count hs ha hh B g) (by positivity)
end
end PolyDiam.Deferred
end
end
section
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
structure Room (n i s : ℕ) : Prop where
  slots : n + 8*s ≤ 4*(n-i)
  pos : 0 < n
  logN : 10000 ≤ log n
  tauLog : 100 ≤ tau*log n
  lower : 1 ≤ s
  upper : (s:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000)
def saving (n s : ℕ) := (n:ℝ)^(-tau*(s:ℝ)/1000)
lemma move_on (P : Tuple V i) (a : Perm ↥(Complement.outside P)) (j : Fin i) :
    (Perm.ofSubtype a) (P j) = P j :=
  Perm.ofSubtype_apply_of_not_mem a (fun he => Complement.mem_outside.mp he j rfl)
lemma move_gate (hp : Split P R B) (a : Perm ↥(Complement.outside P)) (g : Perm V) :
    onTuple b (g * Perm.ofSubtype a) R = onTuple b g R := by
  apply Function.Embedding.ext
  intro j
  change g (Perm.ofSubtype a (R j)) = g (R j)
  obtain ⟨l,hl⟩ := hp.hide j
  rw [← hl,move_on]
omit [Nonempty ↥A] in
lemma move_key (hp : Split P R B) (a : Perm ↥(Complement.outside P)) (g h : Perm V) :
    recKey (S:=S) (W:=W) (A:=A) B (g * Perm.ofSubtype a) h = recKey B g h := by
  apply rec_congr
  intro x hx
  obtain ⟨j,rfl⟩ := hp.inside x hx
  rw [Perm.mul_apply,move_on]
omit [Nonempty ↥A] in
lemma reference_pair (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30*W))
    (v : Row V s) (hv : harmonic prefixRow P v) (g : Perm V)
    (x y : Sample S W A) (he : code h y = code h x) :
    (Mean.law (Prob.unif ↥(Complement.outside P))).E (fun a =>
      corr v v ((g * Perm.ofSubtype a)⁻¹ * quotient x y * (g * Perm.ofSubtype a)) ^ 2) ≤
    ((if x = y then (1:ℝ) else 0) + saving (Fintype.card V) s) * energy v ^ 2 := by
  by_cases e : x = y
  · subst y
    have hi : postperm (Fin s) (1:Perm V) = 1 := Equiv.ext fun _ => rfl
    simp only [quotient,inv_mul_cancel,mul_one,corr,hi,Perm.one_apply,← _root_.sq,Mean.const,
      ↓reduceIte]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by unfold saving; positivity))
  have hm := WordBall.quotient_mem hs (a:=word x) (b:=word y) x.1.property y.1.property
  have hn : quotient x y ≠ 1 := by
    intro hz
    have hy : word y = word x := inv_mul_eq_one.mp hz
    exact e (code_word he hy).symm
  have hu : (fixed (quotient x y):ℝ) ≤ (Fintype.card V:ℝ)^(1-tau) :=
    le_of_not_ge fun hall => hf ⟨_,ball_mono (by omega : 2*W ≤ 30*W) hm,hn,hall⟩
  rw [if_neg e,zero_add]
  exact Arrow.ambient hv g _ hr.slots hr.pos (by norm_num [tau]) (by norm_num [tau])
    hr.logN hr.tauLog hr.lower hr.upper hu
lemma reference_fibre (hp : Split P R B) (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30*W))
    (ha : A ⊆ ball S W) (hh : h ∈ ball S W)
    (v : Row V s) (hv : harmonic prefixRow P v) (g : Perm V) :
    (Mean.law (Prob.unif ↥(Complement.outside P))).E (fun a =>
      second S W A B v h (g * Perm.ofSubtype a)) ≤
    (diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2 := by
  let H (x y : Sample S W A) :=
    ((if x = y then (1:ℝ) else 0) + saving (Fintype.card V) s) * energy v ^ 2
  simp only [second,move_key hp]
  rw [Mean.swap]
  apply le_trans (b:=Mean.uniform.E fun x => (draw (recKey B g h) x).E (H x))
  · apply Mean.mono
    intro x
    rw [Mean.swap]
    apply Mean.mono_on
    intro y hy
    exact reference_pair hr hs hf v hv g x y (congrArg Prod.fst (draw_only hy))
  · simp only [H,Mean.right,Mean.add,Mean.const]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (identity_bound hs ha hh) _) (sq_nonneg _)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
lemma unif_shift (a : Perm V) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E (fun g => F (g*a)) = (Mean.law (Prob.unif V)).E F :=
  Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl
lemma insert_shift (P : Tuple V i) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E F =
    (Mean.law (Prob.unif V)).E fun g =>
      (Mean.law (Prob.unif ↥(Complement.outside P))).E fun a => F (g * Perm.ofSubtype a) := by
  rw [Mean.swap]
  simp_rw [unif_shift,Mean.const]
theorem reference_mean (hp : Split P R B) (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30*W))
    (ha : A ⊆ ball S W) (hw : p.Supported S W)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    gated p (Prob.unif V) E R (second S W A B v) ≤
    rho b E * ((diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2) := by
  let C := (diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2
  unfold gated
  conv_rhs => rw [← (Mean.law p).const (rho b E*C)]
  apply Mean.mono_on
  intro h hh
  rw [insert_shift P]
  refine le_trans (b:=(Mean.law (Prob.unif V)).E fun g =>
    ManyStep.gate (E.image h) (onTuple b g R) * C) ?_ ?_
  · apply Mean.mono
    intro g
    simp only [move_gate hp]
    rw [Mean.left]
    exact mul_le_mul_of_nonneg_left (reference_fibre hp hr hs hf ha (hw _ hh) v hv g)
      (gate_range _ _).1
  rw [Mean.right,unif_gate,Family.rho_image]
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable {m n : ℕ} {T ρ : ℝ}
lemma diagonal_price (hn : 1 ≤ (n:ℝ)) (hρ : ρ ≤ (1:ℝ)/1000)
    (hT : (1-1/100000000)*(k:ℝ) ≤ T) (hm : (m:ℝ) ≤ 4/5*(k:ℝ)) :
    ((n:ℝ)^T)^(1+ρ) * (n:ℝ)^m / ((n:ℝ)^T * ((n:ℝ)^T)^((99:ℝ)/100)) ≤
      (n:ℝ)^(-(k:ℝ)/10) := by
  have hp := zero_lt_one.trans_le hn
  have ht : 0 ≤ T := (mul_nonneg (by norm_num : (0:ℝ) ≤ 1-1/100000000)
    (Nat.cast_nonneg _)).trans hT
  rw [← rpow_mul hp.le,← rpow_mul hp.le,← rpow_natCast (n:ℝ) m,
    ← rpow_add hp,← rpow_add hp,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [hm,hT,mul_le_mul_of_nonneg_left hρ ht,Nat.cast_nonneg (α:=ℝ) k]
lemma diagonal_small (h : Frame S)
    (hk : 100000000 ≤ k) (hkn : 2*k ≤ Fintype.card V) (hp : ExactAt S W k)
    (hρ : ρ ≤ (1:ℝ)/1000)
    (hg : ((ball S (30*W)).card:ℝ) ≤ ((ball S W).card:ℝ)^(1+ρ))
    (ha : ((ball S W).card:ℝ)^((99:ℝ)/100) ≤ A.card)
    (hm : m ≤ k-k/4) :
    diagonal S W A m ≤ (Fintype.card V:ℝ)^(-(k:ℝ)/10) := by
  let n := Fintype.card V
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : 0 < ((ball S W).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem S W⟩)
  have he : (n:ℝ)^(exponent S W) = ((ball S W).card:ℝ) := by
    have hl : 0 < log n := h.pos
    change (n:ℝ)^(log (ball S W).card / log n) = _
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn),mul_div_cancel₀ _ hl.ne',exp_log hb]
  have hm' : (m:ℝ) ≤ 4/5*(k:ℝ) := by
    have hi : 5*(m:ℝ) ≤ 4*k := by exact_mod_cast (show 5*m ≤ 4*k by omega)
    linarith only [hi]
  have ht := hp.volume h (by omega) le_rfl hkn
  have hw := diagonal_price hn hρ ht hm'
  rw [he] at hw
  refine le_trans ?_ hw
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hg (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left ha hb.le)
def rate (n s : ℕ) : ℝ := (n:ℝ)^(-tau*(s:ℝ)/8000)
def listSize (n : ℕ) : ℝ := (n:ℝ)^((1:ℝ)/10^180)
lemma other_costs (hn : 1 ≤ (n:ℝ)) (hs : 100000*s ≤ k) :
    (n:ℝ)^(-(k:ℝ)/10) ≤ saving n s ∧
    (n:ℝ)^(2*s) * (n:ℝ)^(-(k:ℝ)/100) ≤ saving n s := by
  have h₁ : 100000*(s:ℝ) ≤ k := by exact_mod_cast hs
  rw [← rpow_natCast (n:ℝ) (2*s),← rpow_add (zero_lt_one.trans_le hn)]
  push_cast
  unfold saving tau
  constructor <;> apply rpow_le_rpow_of_exponent_le hn <;>
    linarith only [h₁,Nat.cast_nonneg (α:=ℝ) s]
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {n : ℕ}
lemma all_costs (hn : 1 ≤ (n:ℝ)) (hL : 100000 ≤ tau*log n)
    (hs : 1 ≤ s) (hb : b ≤ 200000*s) :
    6 * (listSize n)^b * saving n s ≤ rate n s ^ 4 := by
  have hp := zero_lt_one.trans_le hn
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hm : 6 ≤ (n:ℝ)^(tau*s/4000) := by
    rw [rpow_def_of_pos hp]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) s),
      hs']) (add_one_le_exp _)
  have hb' : (b:ℝ) ≤ 200000*s := by exact_mod_cast hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (show 0 ≤ listSize n ^ b by unfold listSize; positivity))
    (show 0 ≤ saving n s by unfold saving; positivity)).trans ?_
  unfold saving rate listSize
  rw [← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  push_cast
  unfold tau
  linarith only [hb',hs']
def copies : ℕ := 10^175
lemma rate_ge (hn : 1 ≤ (n:ℝ)) (hs : s ≤ k) :
    (n:ℝ)^(-100*(k:ℝ)) ≤ rate n s := by
  apply rpow_le_rpow_of_exponent_le hn
  unfold tau
  linarith only [show (s:ℝ) ≤ k by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) s]
lemma power_rate (hn : 1 ≤ (n:ℝ)) (hs : k ≤ 200000*s) :
    (rate n s)^copies * (n:ℝ)^(k+s) ≤ (n:ℝ)^(-100*((k+s:ℕ):ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hk : (k:ℝ) ≤ 200000*s := by exact_mod_cast hs
  unfold rate
  rw [← rpow_mul_natCast hp.le,← rpow_natCast (n:ℝ) (k+s),← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  unfold tau copies
  push_cast
  linarith only [hk,Nat.cast_nonneg (α:=ℝ) s]
lemma pay_all {u x d e m w q t L Y : ℝ} (hw : 0 < w) (hl : 0 ≤ L)
    (h₁ : u ≤ x + m * Y^2 * (w * e)) (h₂ : x ≤ w * ((d+q)*Y^2))
    (h₃ : d ≤ q) (h₄ : m * e ≤ q) (h₅ : 6*L*q ≤ t^4) :
    2*L/w * u ≤ t^4 * Y^2 := by
  have hh : u ≤ 3*q*Y^2*w := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ Y^2*w by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ Y^2*w by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (div_nonneg (by positivity) hw.le)).trans
  rw [show 2*L/w*(3*q*Y^2*w) = 6*L*q * Y^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
theorem room_n (h : Frame S) (hk : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V)) :
    12*k ≤ Fintype.card V := by
  let n := Fintype.card V
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  have hl : 100000000 ≤ log n := h.large
  have hu : 12 * PolyDiam.gate n ≤ n := by
    rw [PolyDiam.gate]
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow hp]
    linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  exact_mod_cast (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 12)).trans hu
lemma room (h : Frame S) (hL : 100000 ≤ tau * log (Fintype.card V))
    (hk : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (hi : i ≤ k) (hs : 1 ≤ s) (hs' : s ≤ k) :
    Room (Fintype.card V) i s := by
  have h₁ := room_n h hk
  exact ⟨by omega,by omega,by linarith only [h.large],by linarith only [hL],
    hs,(Nat.cast_le.mpr hs').trans hk⟩
lemma half_close (h : Frame S) (hp : Precise p k) (hk : 1 ≤ k) (hb : b ≤ k) :
    Five.Close p b ((1:ℝ)/2) := by
  intro x y
  refine (hp b hb x y).trans ?_
  have hn : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (le_trans (by decide : 2 ≤ 9) h.nine_le)
  refine le_trans (b:=(Fintype.card V:ℝ)^(-(1:ℝ))) ?_ ?_
  · apply rpow_le_rpow_of_exponent_le (by linarith only [hn])
    linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
  rw [rpow_neg (by positivity),rpow_one,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn
lemma uniform_support (S : Finset (Perm V)) (W : ℕ) :
    (Five.ballLaw S W).Supported S W := by
  intro g hg
  by_contra he
  exact hg (if_neg he)
lemma restore {q : Prob V} (hs : k ≤ 200000*s) (hs' : s ≤ k)
    (hkn : k+s ≤ Fintype.card V) (hn : 1 ≤ (Fintype.card V:ℝ))
    (hp : Precise p k) (hw : p.Supported S W) (hq : q.Supported S W)
    (hh : ∀ j, k < j → j ≤ k+s → ∃ i t, i+t = j ∧ 1 ≤ t ∧
      RowBound i t (p.thenP q) (rate (Fintype.card V) s)) :
    ExactAt S ((2*copies)*W) (k+s) := by
  have ht : 0 ≤ rate (Fintype.card V) s := by unfold rate; positivity
  have hu := ((precise_prefix hp).thenP q).weaken (rate_ge hn hs')
  have h := extend_general ht hu hh (by omega)
  rw [show 2*copies*W = copies*(W+W) by ring]
  exact h.power ht (hw.thenP hq) hkn copies (by unfold copies; decide) (power_rate hn hs)
end
end PolyDiam.Deferred
end
section
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b} {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
variable {c : ℕ} {ρ : ℝ}
theorem longer_row (h : Sparse S U W k c ρ) (hρ : ρ ≤ (1:ℝ)/1000)
    (hL : 100000 ≤ tau * log (Fintype.card V))
    (ha : A ⊆ ball S W) (ha' : ((ball S W).card:ℝ)^((99:ℝ)/100) ≤ A.card)
    (hl : ∀ y ∈ E, ((A.image fun a => a y).card:ℝ) ≤ listSize (Fintype.card V))
    (he : k/4 ≤ E.card) (hp : Precise p k) (hw : p.Supported S W)
    (ht : TestBound p E (k/4) (k-k/4+4*(k/100000)) ((Fintype.card V:ℝ)^(-(k:ℝ)/100)))
    (hi : k/4 ≤ i) (hi' : i ≤ k) :
    RowBound i (k/100000) (p.thenP (Five.ballLaw S W)) (rate (Fintype.card V) (k/100000)) := by
  let n := Fintype.card V
  let s := k/100000
  have hf := h.frame
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) hf.nine_le)
  have hk := (mark_large hf).trans h.lower
  have hkn := room_n hf h.upper
  have hr := room hf hL h.upper hi' (by omega : 1 ≤ k/100000) (by omega)
  have hd : 0 ≤ rate n s := by unfold rate; positivity
  have hl' : 0 ≤ listSize n := by unfold listSize; positivity
  apply row_bound hi he (half_close hf hp (by omega) (by omega)) hl' hd hl
  intro P R B hb v hv
  have h₁ := comparison (S:=S) (W:=W) (A:=A) hb (by omega : i-k/4+4*(k/100000) ≤ k-k/4+4*(k/100000))
    (by positivity : 0 ≤ (n:ℝ)^(-(k:ℝ)/100)) ht v hv
  have h₂ := reference_mean (E:=E) hb hr hf.symm h.few ha hw v hv
  obtain ⟨hu,h₄⟩ := other_costs hn (by unfold s; omega : 100000*s ≤ k)
  have h₃ := (diagonal_small (m:=B.card) hf hk (by omega) h.precision hρ h.growth ha'
    (by rw [hb.size]; omega)).trans hu
  exact pay_all (rho_pos E he) (by unfold listSize; positivity) h₁ h₂ h₃ h₄
    (all_costs hn hL (by unfold s; omega : 1 ≤ s) (by unfold s; omega : k/4 ≤ 200000*s))
theorem longer (h : Sparse S U W k c ρ) (hρ : ρ ≤ (1:ℝ)/1000)
    (hL : 100000 ≤ tau * log (Fintype.card V))
    (ha : A ⊆ ball S W) (ha' : ((ball S W).card:ℝ)^((99:ℝ)/100) ≤ A.card)
    (hl : ∀ y ∈ E, ((A.image fun a => a y).card:ℝ) ≤ listSize (Fintype.card V))
    (he : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ E.card)
    (hp : Precise p k) (hw : p.Supported S W)
    (ht : TestBound p E (k/4) (k-k/4+4*(k/100000)) ((Fintype.card V:ℝ)^(-(k:ℝ)/100))) :
    ExactAt S ((2*copies)*W) (k+k/100000) := by
  have hf := h.frame
  have hn : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) hf.nine_le)
  have hk := (mark_large hf).trans h.lower
  have hkn := room_n hf h.upper
  have he' : k/4 ≤ E.card := by
    have hh : PolyDiam.gate (Fintype.card V) ≤ (Fintype.card V:ℝ)^((49:ℝ)/100) :=
      rpow_le_rpow_of_exponent_le hn (by norm_num)
    exact le_trans (Nat.div_le_self _ _) (Nat.cast_le (α:=ℝ) |>.mp (h.upper.trans (hh.trans he)))
  apply restore (by omega) (by omega) (by omega) hn hp hw (uniform_support S W)
  intro j hj hj'
  exact ⟨j-k/100000,k/100000,by omega,by omega,
    longer_row h hρ hL ha ha' hl he' hp hw ht (by omega) (by omega)⟩
end
end PolyDiam.Deferred
end
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace PolyDiam
open Real Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def Lists (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ (A : Finset (Perm V)) (E : Finset V), A ⊆ ball S W ∧
    ((ball S W).card : ℝ) ^ ((99 : ℝ)/100) ≤ A.card ∧
    (Fintype.card V : ℝ) ^ ((49 : ℝ)/100) ≤ E.card ∧
    ∀ y ∈ E, ((A.image fun a => a y).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / (10:ℝ)^180)
def ListStep (b n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b ρ → Lists S W
end
end PolyDiam
end
section
namespace PolyDiam.Short
open Finset Real Equiv WordBall LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}
def central (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :=
  (ball S (8*W)).filter fun g => g*h = h*g
theorem central_nonempty (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :
    (central S W h).Nonempty :=
  ⟨1,mem_filter.mpr ⟨one_mem _ _,by simp⟩⟩
theorem conjugate_count {D : Type} [Fintype D] {h : Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (B : Finset (Perm V))
    (u P : D → Perm V)
    (hu : ∀ d, u d ∈ ball S (2*W))
    (hp : ∀ d, P d ∈ B)
    (he : ∀ a b, P a = P b → u a * h * (u a)⁻¹ = u b * h * (u b)⁻¹)
    (hi : ∀ a b, P a = P b → u a = u b → a = b) :
    Fintype.card D ≤ B.card * (central S W h).card := by
  let L := univ.image P
  have H (p : ↥L) : ∃ d, P d = p.val := by
    obtain ⟨d,_,hd⟩ := mem_image.mp p.property
    exact ⟨d,hd⟩
  choose r hr using H
  let q (a : D) : ↥L := ⟨P a,mem_image_of_mem P (mem_univ _)⟩
  let v (a : D) := u (r (q a))
  have hv (a : D) : (v a)⁻¹ * u a ∈ central S W h := by
    refine mem_filter.mpr ⟨ball_mono (by omega : 2*(2*W) ≤ 8*W)
      (quotient_mem hs (hu a) (hu _)),?_⟩
    have hx : v a * h * (v a)⁻¹ = u a * h * (u a)⁻¹ :=
      he _ _ (hr (q a))
    apply_fun fun x => (v a)⁻¹ * x * u a at hx
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hx.symm
  let f (d : D) : ↥B × ↥(central S W h) :=
    (⟨P d,hp d⟩,⟨(v d)⁻¹ * u d,hv d⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have he' : P a = P b := congrArg (fun z => z.1.val) hab
    have he'' : (v a)⁻¹ * u a = (v b)⁻¹ * u b := congrArg (fun z => z.2.val) hab
    have hq : q a = q b := Subtype.ext he'
    unfold v at he''
    rw [hq] at he''
    exact hi a b he' (mul_left_cancel he'')
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf
def inverseOptions {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Finset (Perm V)) (F : Finset V) (x : ι → V) : Finset (ι → V) := by
  classical
  exact univ.filter fun y => (∀ i, y i ∈ F) ∧ ∃ v ∈ B, ∀ i, v (y i) = x i
theorem option_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Finset (Perm V)} {F : Finset V} {x y : ι → V} :
    y ∈ inverseOptions B F x ↔ (∀ i, y i ∈ F) ∧ ∃ v ∈ B, ∀ i, v (y i) = x i := by
  classical
  simp [inverseOptions]
theorem preimage_card {ι : Type} [Fintype ι] [DecidableEq ι]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) {h : Perm V} (hh : h ∈ ball S W)
    {F : Finset V} (hf : ∀ y ∈ F, h y = y) (x : ι → V) :
    (ball S W).card * (inverseOptions (ball S W) F x).card ≤
      (ball S (30*W)).card * (central S W h).card := by
  classical
  let B := ball S W
  let Z := inverseOptions B F x
  have hv (y : ↥Z) : ∃ v ∈ B, ∀ i, v (y.val i) = x i :=
    (option_mem.mp y.property).2
  choose v hv he using hv
  let f (u : ↥B) (i : ι) := u.val (x i)
  let r := Function.invFun f
  have hr (u : ↥B) : f (r (f u)) = f u :=
    Function.invFun_eq ⟨u,rfl⟩
  let w (d : ↥B × ↥Z) := d.1.val * v d.2
  let P (d : ↥B × ↥Z) := w d * h * (w d)⁻¹ * (r (f d.1)).val
  have hw (d) : w d ∈ ball S (2*W) := by
    rw [two_mul]
    exact WordBall.mul_mem d.1.property (hv d.2)
  have hx (d : ↥B × ↥Z) (i : ι) : w d (d.2.val i) = f d.1 i := by
    simp only [w,Perm.mul_apply,he,f]
  have hp (d : ↥B × ↥Z) (i : ι) : P d (x i) = f d.1 i := by
    have ht : (r (f d.1)).val (x i) = f d.1 i := congrFun (hr d.1) i
    simp only [P,Perm.mul_apply,ht,← hx d i,show (w d)⁻¹ (w d (d.2.val i)) = d.2.val i from (w d).symm_apply_apply _,
      hf _ ((option_mem.mp d.2.property).1 i)]
  have hq (a b : ↥B × ↥Z) (e : P a = P b) : f a.1 = f b.1 :=
    funext fun i => by rw [← hp a i,e,hp]
  have hcount := conjugate_count (W := W) (h := h) hs (ball S (30*W)) w P hw
    (fun d => ball_mono (by omega : 2*W+W+2*W+W ≤ 30*W)
      (WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem (hw d) hh)
        (inv_mem hs (hw d))) (r (f d.1)).property))
    (by
      intro a b e
      have hq' := hq a b e
      unfold P at e
      rw [hq'] at e
      exact mul_right_cancel e)
    (by
      intro a b e e'
      have h₂ : a.2 = b.2 := Subtype.ext (funext fun i => (w b).injective (by
        rw [← e',hx a i,e',hx b i,hq a b e]))
      have h₁ : a.1 = b.1 := by
        unfold w at e'
        rw [h₂] at e'
        exact Subtype.ext (mul_right_cancel e')
      exact Prod.ext h₁ h₂)
  simpa only [Fintype.card_prod,Fintype.card_coe] using hcount
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real
noncomputable section
variable {V : Type}
abbrev Path (V : Type) := (ℕ → V) × (ℕ → V)
def Before (p q : Path V) (i : ℕ) : Prop := ∀ j < i, p.2 j = q.2 j
theorem Before.symm {p q : Path V} {i : ℕ} (e : Before p q i) : Before q p i :=
  fun j h => (e j h).symm
theorem Before.trans {p q z : Path V} {i : ℕ} (e : Before p q i) (f : Before q z i) :
    Before p z i := fun j h => (e j h).trans (f j h)
theorem before_step {p q : Path V} {i : ℕ} :
    Before p q (i+1) ↔ Before p q i ∧ p.2 i = q.2 i := by
  refine ⟨fun e => ⟨fun j h => e j (by omega),e i (by omega)⟩,?_⟩
  rintro ⟨e,h⟩ j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
  · exact e j hj
  · rwa [hj]
def cohort (Ω : Finset (Path V)) (p : Path V) (i : ℕ) : Finset (Path V) := by
  classical
  exact Ω.filter fun q => Before q p i
theorem mem_cohort {Ω : Finset (Path V)} {p q : Path V} {i : ℕ} :
    q ∈ cohort Ω p i ↔ q ∈ Ω ∧ Before q p i := by classical simp [cohort]
theorem cohort_same {p q : Path V} {i : ℕ} (Ω : Finset (Path V))
    (e : Before p q i) : cohort Ω p i = cohort Ω q i := by
  ext z
  simp only [mem_cohort]
  exact and_congr_right fun _ => ⟨fun h => h.trans e,fun h => h.trans e.symm⟩
@[simp] theorem cohort_zero (Ω : Finset (Path V)) (p : Path V) :
    cohort Ω p 0 = Ω := by
  ext z
  simp [mem_cohort,Before]
theorem cohort_self {Ω : Finset (Path V)} {p : Path V} (hp : p ∈ Ω) (i : ℕ) :
    p ∈ cohort Ω p i := mem_cohort.mpr ⟨hp,fun _ _ => rfl⟩
variable [DecidableEq V]
theorem cohort_split (Ω : Finset (Path V)) (p : Path V) (i : ℕ) :
    cohort Ω p (i+1) = (cohort Ω p i).filter fun q => q.2 i = p.2 i := by
  ext q
  simp only [mem_cohort,before_step,mem_filter,and_assoc]
def frac (Ω : Finset (Path V)) (p : Path V) (i : ℕ) : ℝ :=
  ((cohort Ω p (i+1)).card : ℝ) / (cohort Ω p i).card
omit [DecidableEq V] in
theorem frac_nonneg (Ω : Finset (Path V)) (p : Path V) (i : ℕ) :
    0 ≤ frac Ω p i := by unfold frac; positivity
omit [DecidableEq V] in
theorem frac_prod (Ω : Finset (Path V)) {p : Path V} (hp : p ∈ Ω) (r : ℕ) :
    (∏ i ∈ range r, frac Ω p i) * Ω.card = (cohort Ω p r).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht : 0 < ((cohort Ω p r).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨p,cohort_self hp r⟩)
    rw [prod_range_succ,mul_right_comm,ih,frac,mul_div_cancel₀ _ ht.ne']
def charge (Ω : Finset (Path V)) (I : Finset ℕ) (r a : ℕ) (p : Path V) : ℝ :=
  ∏ i ∈ Ico a r \ I, frac Ω p i
omit [DecidableEq V] in
theorem charge_nonneg (Ω : Finset (Path V)) (I : Finset ℕ) (r a : ℕ) (p : Path V) :
    0 ≤ charge Ω I r a p := prod_nonneg fun i _ => frac_nonneg Ω p i
omit [DecidableEq V] in
theorem charge_step (Ω : Finset (Path V)) (I : Finset ℕ) {r a : ℕ} (h : a < r)
    (p : Path V) :
    charge Ω I r a p = (if a ∈ I then 1 else frac Ω p a) * charge Ω I r (a+1) p := by
  unfold charge
  split
  next ha =>
    rw [one_mul]
    congr 1
    ext x
    simp only [mem_sdiff,mem_Ico]
    grind
  next ha =>
    have hs : Ico a r \ I = insert a (Ico (a+1) r \ I) := by
      ext x
      simp only [mem_sdiff,mem_Ico,mem_insert]
      grind
    rw [hs,prod_insert (by simp)]
variable [Fintype V]
theorem charge_bound_aux {Ω T : Finset (Path V)} {I : Finset ℕ} {r : ℕ}
    (_hsub : T ⊆ Ω)
    (hdet : ∀ p ∈ T, ∀ q ∈ T, Before p q r → p = q)
    (hfix : ∀ p ∈ T, ∀ q ∈ T, ∀ j ∈ I, p.2 j = q.2 j) :
    ∀ a ≤ r, ∀ p : Path V, ∑ q ∈ cohort T p a, charge Ω I r a q ≤ 1 := by
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self =>
    intro p
    have h : (cohort T p r).card ≤ 1 := by
      apply card_le_one.mpr
      intro q hq z hz
      obtain ⟨hq,eq⟩ := mem_cohort.mp hq
      obtain ⟨hz,ez⟩ := mem_cohort.mp hz
      exact hdet q hq z hz (eq.trans ez.symm)
    simpa [charge] using (Nat.cast_le.mpr h : ((cohort T p r).card:ℝ) ≤ (↑(1:ℕ):ℝ))
  | of_succ a ha ih =>
    intro p
    by_cases h : a ∈ I
    · rcases (cohort T p a).eq_empty_or_nonempty with he | ⟨q,hq⟩
      · simp [he]
      have ht := mem_cohort.mp hq
      have hsame : cohort T p a = cohort T q (a+1) := by
        rw [cohort_split,cohort_same T ht.2]
        exact (filter_eq_self.mpr fun z hz =>
          hfix z (mem_cohort.mp hz).1 q ht.1 a h).symm
      rw [hsame]
      simpa only [charge_step Ω I ha,h,ite_true,one_mul] using ih q
    have hs (y : V) :
        ∑ q ∈ (cohort T p a).filter (fun q => q.2 a = y), charge Ω I r a q ≤
        (((cohort Ω p a).filter (fun q => q.2 a = y)).card : ℝ) / (cohort Ω p a).card := by
      rcases ((cohort T p a).filter (fun q => q.2 a = y)).eq_empty_or_nonempty with he|⟨q,hq⟩
      · rw [he,sum_empty]; positivity
      obtain ⟨hmem,hy⟩ := mem_filter.mp hq
      have hpre := (mem_cohort.mp hmem).2
      rw [← hy,← cohort_same T hpre,← cohort_split,← cohort_same Ω hpre,← cohort_split]
      refine le_trans ?_ (mul_le_of_le_one_right (frac_nonneg Ω q a) (ih q))
      rw [mul_sum]
      apply le_of_eq
      refine sum_congr rfl ?_
      intro z hz
      have he := (mem_cohort.mp hz).2
      simp only [charge_step Ω I ha,h,ite_false]
      unfold frac
      rw [cohort_same Ω he,cohort_same Ω (before_step.mp he).1]
    rw [← sum_fiberwise (cohort T p a) (fun q => q.2 a)]
    refine (sum_le_sum (fun y _ => hs y)).trans ?_
    rw [← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ,filter_true]
    exact div_self_le_one _
theorem charge_bound {Ω T : Finset (Path V)} {I : Finset ℕ} {r : ℕ}
    (hsub : T ⊆ Ω)
    (hdet : ∀ p ∈ T, ∀ q ∈ T, Before p q r → p = q)
    (hfix : ∀ p ∈ T, ∀ q ∈ T, ∀ j ∈ I, p.2 j = q.2 j) :
    ∑ q ∈ T, charge Ω I r 0 q ≤ 1 := by
  rcases T.eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp [he]
  simpa only [cohort_zero] using charge_bound_aux hsub hdet hfix 0 (Nat.zero_le _) p
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real
noncomputable section
theorem prod_le_real_short {ι : Type} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    simp only [forall_mem_insert] at hf hg
    exact mul_le_mul hg.1 (ih hf.2 hg.2) (prod_nonneg hf.2) (hf.1.trans hg.1)
variable {V : Type}
structure Tree (P : Finset (Path V)) (r : ℕ) : Prop where
  det : ∀ p ∈ P, ∀ q ∈ P, Before p q r → p = q
  query : ∀ p ∈ P, ∀ q ∈ P, ∀ i < r, Before p q i → p.1 i = q.1 i
def questions (I : Finset ℕ) (p : Path V) : ↥I → V := fun i => p.1 i.val
def responses (I : Finset ℕ) (p : Path V) : ↥I → V := fun i => p.2 i.val
variable [DecidableEq V]
def fibre (P : Finset (Path V)) (I : Finset ℕ) (x : ↥I → V) :=
  P.filter fun p => questions I p = x
def keep (P : Finset (Path V)) (I : Finset ℕ) (Q : ℝ) (p : Path V) (i : ℕ) : Prop :=
  frac (fibre P I (questions I p)) p i ≤ 1/Q
theorem keep_insert {P : Finset (Path V)} {r i : ℕ} (ht : Tree P r) {p : Path V} (hp : p ∈ P)
    (I : Finset ℕ) (hi : i < r) (Q : ℝ) {j : ℕ} (hj : i ≤ j) :
    keep P (insert i I) Q p j ↔ keep P I Q p j := by
  have he (k : ℕ) (hk : i ≤ k) :
      cohort (fibre P (insert i I) (questions (insert i I) p)) p k =
      cohort (fibre P I (questions I p)) p k := by
    ext q
    simp only [mem_cohort,fibre,mem_filter]
    constructor
    · rintro ⟨⟨hq,he⟩,hpre⟩
      exact ⟨⟨hq,funext fun t => congrFun he ⟨t.val,mem_insert_of_mem t.property⟩⟩,hpre⟩
    rintro ⟨⟨hq,he⟩,hpre⟩
    refine ⟨⟨hq,?_⟩,hpre⟩
    funext ⟨t,ht'⟩
    rcases mem_insert.mp ht' with h | h
    · subst t
      exact ht.query q hq p hp i hi (fun z hz => hpre z (hz.trans_le hk))
    · exact congrFun he ⟨t,h⟩
  unfold keep frac
  rw [he j hj,he (j+1) (by omega)]
def Chosen (P : Finset (Path V)) (r : ℕ) (Q : ℝ) (I : Finset ℕ) (p : Path V) : Prop :=
  ∀ j < r, j ∈ I ↔ keep P I Q p j
theorem choose_mask {P : Finset (Path V)} {r : ℕ} (ht : Tree P r) {p : Path V}
    (hp : p ∈ P) (Q : ℝ) : ∃ I ⊆ range r, Chosen P r Q I p := by
  have H : ∀ i ≤ r, ∃ I ⊆ Ico i r, ∀ j ∈ Ico i r, j ∈ I ↔ keep P I Q p j := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨∅,empty_subset _,by simp⟩
    | of_succ i hi ih =>
      obtain ⟨I,hI,hkey⟩ := ih
      have hsub : I ⊆ Ico i r := fun j hj => by
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hI hj)
        exact mem_Ico.mpr ⟨by omega,h₂⟩
      by_cases h : keep P I Q p i
      · refine ⟨insert i I,insert_subset (mem_Ico.mpr ⟨le_rfl,hi⟩) hsub,?_⟩
        intro j hj
        obtain ⟨hle,hlt⟩ := mem_Ico.mp hj
        rw [keep_insert ht hp _ hi _ hle]
        rcases lt_or_eq_of_le hle with hlt'|rfl
        · rw [mem_insert,or_iff_right hlt'.ne']
          exact hkey j (mem_Ico.mpr ⟨hlt',hlt⟩)
        · exact iff_of_true (mem_insert_self _ _) h
      · refine ⟨I,hsub,?_⟩
        intro j hj
        obtain ⟨hle,hlt⟩ := mem_Ico.mp hj
        rcases lt_or_eq_of_le hle with hlt'|rfl
        · exact hkey j (mem_Ico.mpr ⟨hlt',hlt⟩)
        · exact iff_of_false (fun hi' => (Nat.lt_irrefl _) (mem_Ico.mp (hI hi')).1) h
  simpa only [Nat.Ico_zero_eq_range,mem_range,Chosen] using H 0 (Nat.zero_le _)
theorem charge_lower {P : Finset (Path V)} {r : ℕ} {I : Finset ℕ} {Q : ℝ} {p : Path V}
    (hQ : 1 ≤ Q) (hc : Chosen P r Q I p) :
    1 ≤ charge (fibre P I (questions I p)) I r 0 p * Q^r := by
  let Ω := fibre P I (questions I p)
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have h (j) (hj : j ∈ range r \ I) : 1 ≤ frac Ω p j * Q :=
    (div_le_iff₀ hp).mp (lt_of_not_ge (mt (hc j (mem_range.mp (mem_sdiff.mp hj).1)).mpr
      (mem_sdiff.mp hj).2)).le
  have he := prod_le_real_short (fun j _ => le_of_lt zero_lt_one) h
  rw [prod_mul_distrib,prod_const,one_pow,prod_const] at he
  unfold charge
  rw [Nat.Ico_zero_eq_range]
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ
    ((card_le_card sdiff_subset).trans_eq (card_range r))) (prod_nonneg fun _ _ => frac_nonneg _ _ _))
theorem charge_large {P : Finset (Path V)} {r : ℕ} {I : Finset ℕ} {Q : ℝ} {p : Path V}
    (hQ : 1 ≤ Q) (hp : p ∈ P) (hi : I ⊆ range r) (hc : Chosen P r Q I p) :
    let Ω := fibre P I (questions I p)
    Q^I.card ≤ charge Ω I r 0 p * Ω.card := by
  intro Ω
  have hpos : 0 < Q := zero_lt_one.trans_le hQ
  have hm : p ∈ Ω := mem_filter.mpr ⟨hp,rfl⟩
  have hs : 1 ≤ (∏ i ∈ range r, frac Ω p i) * Ω.card := by
    rw [frac_prod Ω hm]
    exact_mod_cast card_pos.mpr (⟨p,cohort_self hm r⟩ : (cohort Ω p r).Nonempty)
  have hsmall : ∏ i ∈ I, frac Ω p i ≤ 1/Q^I.card := by
    have he := prod_le_real_short (s := I) (f := frac Ω p) (g := fun _ => 1/Q)
      (fun i _ => frac_nonneg _ _ _) (fun i hi' => (hc i (mem_range.mp (hi hi'))).mp hi')
    rwa [prod_const,div_pow,one_pow] at he
  rw [← prod_sdiff hi] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsmall (prod_nonneg fun _ _ => frac_nonneg _ _ _))
    (Nat.cast_nonneg _))
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at ht
  simpa only [charge,Nat.Ico_zero_eq_range] using ht
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {B : Finset (Perm V)} {F : Finset V} {P : Finset (Path V)} {r : ℕ} {Q R : ℝ}
def Options (B : Finset (Perm V)) (F : Finset V) (R : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V),
    ((inverseOptions B F x).card : ℝ) ≤ R
def Witnesses (P : Finset (Path V)) (r : ℕ) (B : Finset (Perm V)) (F : Finset V) : Prop :=
  ∀ p ∈ P, (∀ i < r, p.2 i ∈ F) ∧ ∃ v ∈ B, ∀ i < r, v (p.2 i) = p.1 i
theorem charge_total (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) {I : Finset ℕ} (hi : I ⊆ range r) (x : ↥I → V) :
    let Ω := fibre P I x
    ∑ p ∈ Ω, charge Ω I r 0 p ≤ R := by
  intro Ω
  have hsub : Ω ⊆ P := filter_subset _ _
  have hm (p) (hp : p ∈ Ω) : responses I p ∈ inverseOptions B F x := by
    obtain ⟨hf,v,hv,he⟩ := hw p (hsub hp)
    rw [← (mem_filter.mp hp).2]
    exact option_mem.mpr ⟨fun i => hf i.val (mem_range.mp (hi i.property)),
      v,hv,fun i => he i.val (mem_range.mp (hi i.property))⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
  · intro y _
    refine charge_bound (filter_subset _ _) ?_ ?_
    · intro p hp q hq
      exact ht.det p (hsub (mem_filter.mp hp).1) q (hsub (mem_filter.mp hq).1)
    · intro p hp q hq i hi'
      exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) ⟨i,hi'⟩
  · simpa only [nsmul_eq_mul,mul_one] using ho ↥I x
def marked (P : Finset (Path V)) (r : ℕ) (Q : ℝ) (I : Finset ℕ) : Finset (Path V) := by
  classical
  exact P.filter fun p => Chosen P r Q I p
omit [Fintype V] in
theorem marked_sub (P : Finset (Path V)) (r : ℕ) (Q : ℝ) (I : Finset ℕ) :
    marked P r Q I ⊆ P := by classical exact filter_subset _ _
theorem marked_small (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) {I : Finset ℕ} (hi : I ⊆ range r) (hQ : 1 ≤ Q) :
    ((marked P r Q I).card:ℝ) ≤ (Fintype.card V:ℝ)^I.card * (R*Q^r) := by
  classical
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have he (x : ↥I → V) : ((fibre (marked P r Q I) I x).card:ℝ) ≤ R*Q^r := by
    let Ω := fibre P I x
    have hs : fibre (marked P r Q I) I x ⊆ Ω :=
      filter_subset_filter _ (marked_sub _ _ _ _)
    calc
      _ = ∑ _p ∈ fibre (marked P r Q I) I x, (1:ℝ) := by simp
      _ ≤ ∑ p ∈ fibre (marked P r Q I) I x, charge Ω I r 0 p * Q^r := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨hp,hx⟩ := mem_filter.mp hp
        have h := charge_lower hQ (show Chosen P r Q I p from (mem_filter.mp hp).2)
        rwa [hx] at h
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => charge_nonneg _ _ _ _ _)).trans
            (charge_total ht hw ho hi x)) (pow_nonneg hQ₀ _)
  have hb := sum_le_sum (s := univ) fun x _ => he x
  unfold fibre at hb
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hb
  simpa only [mem_univ,filter_true] using hb
theorem marked_large (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) {I : Finset ℕ} (hi : I ⊆ range r) (hQ : 1 ≤ Q) :
    ((marked P r Q I).card:ℝ) * Q^I.card ≤ R*P.card := by
  classical
  have he (x : ↥I → V) :
      ((fibre (marked P r Q I) I x).card:ℝ) * Q^I.card ≤ R*(fibre P I x).card := by
    let Ω := fibre P I x
    have hs : fibre (marked P r Q I) I x ⊆ Ω :=
      filter_subset_filter _ (marked_sub _ _ _ _)
    calc
      _ = ∑ _p ∈ fibre (marked P r Q I) I x, Q^I.card := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ fibre (marked P r Q I) I x, charge Ω I r 0 p * Ω.card := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨hp,hx⟩ := mem_filter.mp hp
        have h := charge_large hQ (marked_sub P r Q I hp) hi
          (show Chosen P r Q I p from (mem_filter.mp hp).2)
        simp only [hx] at h
        exact h
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => charge_nonneg _ _ _ _ _)).trans
            (charge_total ht hw ho hi x)) (Nat.cast_nonneg _)
  have hb := sum_le_sum (s := univ) fun x _ => he x
  unfold fibre at hb
  rw [← sum_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    ← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter] at hb
  simpa only [mem_univ,filter_true] using hb
theorem no_tree (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) (hQ : 1 ≤ Q) (hr : 0 < r) (hp : 0 < (P.card:ℝ))
    (hmask : ∀ j : ℕ, (Fintype.card V:ℝ)^j * (R*Q^r) * 4^r ≤ P.card ∨
      R*4^r ≤ Q^j) : False := by
  classical
  have hcase {I : Finset ℕ} (hi : I ∈ (range r).powerset) :
      ((marked P r Q I).card:ℝ)*4^r ≤ P.card := by
    have hI := mem_powerset.mp hi
    rcases hmask I.card with h|h
    · exact (mul_le_mul_of_nonneg_right (marked_small ht hw ho hI hQ)
        (by positivity : (0:ℝ) ≤ 4^r)).trans h
    apply le_of_mul_le_mul_right _ (by have : 0 < Q := zero_lt_one.trans_le hQ; positivity : 0 < Q^I.card)
    calc
      _ = ((marked P r Q I).card:ℝ)*Q^I.card*4^r := by ring
      _ ≤ R*P.card*4^r := mul_le_mul_of_nonneg_right (marked_large ht hw ho hI hQ) (by positivity)
      _ = (P.card:ℝ)*(R*4^r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le
  have hcover : P ⊆ (range r).powerset.biUnion (marked P r Q) := by
    intro p hp'
    obtain ⟨I,hi,hc⟩ := choose_mask ht hp' Q
    exact mem_biUnion.mpr ⟨I,mem_powerset.mpr hi,mem_filter.mpr ⟨hp',hc⟩⟩
  have h : (P.card:ℝ)*4^r ≤ (2:ℝ)^r*P.card := by
    have hk := sum_le_sum (s := (range r).powerset) fun I hi => hcase hi
    rw [← sum_mul,← Nat.cast_sum,sum_const,nsmul_eq_mul,card_powerset,card_range,
      Nat.cast_pow,Nat.cast_ofNat] at hk
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hcover).trans card_biUnion_le)) (by positivity)).trans hk
  exact (not_lt.mpr (show 4^r ≤ (2:ℝ)^r from le_of_mul_le_mul_left
    (by rwa [mul_comm (P.card:ℝ) ((2:ℝ)^r)]) hp))
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) hr.ne')
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def preimages (A : Finset (Perm V)) (F : Finset V) (x : V) : Finset V := by
  classical
  exact F.filter fun y => ∃ v ∈ A, v y = x
omit [Fintype V] in
theorem mem_preimages {A : Finset (Perm V)} {F : Finset V} {x y : V} :
    y ∈ preimages A F x ↔ y ∈ F ∧ ∃ v ∈ A, v y = x := by classical simp [preimages]
def slot (D : Finset (Perm V)) (x y : V) : Finset (Perm V) :=
  D.filter fun v => v y = x
def freq (D : Finset (Perm V)) (F : Finset V) (x : V) : Finset V :=
  F.filter fun y => D.card ≤ (Fintype.card V)^3 * (slot D x y).card
theorem trim_freq (hn : 2 ≤ Fintype.card V) (D : Finset (Perm V)) (F : Finset V) :
    ∃ A ⊆ D, D.card ≤ 2*A.card ∧ ∀ x, preimages A F x ⊆ freq D F x := by
  classical
  let n := Fintype.card V
  let loss (p : V × V) := if D.card ≤ n^3 * (slot D p.1 p.2).card then ∅ else slot D p.1 p.2
  let B := univ.biUnion loss
  let A := D \ B
  have h (p) : n^3 * (loss p).card ≤ D.card := by
    unfold loss
    split
    · simp
    · omega
  have hl : 2*B.card ≤ D.card := by
    have he := sum_le_sum (s := univ) fun p _ => h p
    rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_prod] at he
    have hn' : 2 ≤ n := hn
    apply le_of_mul_le_mul_left _ (by positivity : 0 < n*n)
    calc
      n*n*(2*B.card) ≤ n^3*B.card := by
        rw [show n^3*B.card = n*n*(n*B.card) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn')
      _ ≤ _ := (Nat.mul_le_mul_left _ card_biUnion_le).trans he
  refine ⟨A,sdiff_subset,?_,?_⟩
  · have he : D.card ≤ A.card + B.card := (card_le_card (show D ⊆ A ∪ B from by
      intro d hd
      by_cases hb : d ∈ B
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hd,hb⟩))).trans (card_union_le _ _)
    omega
  intro x y hy
  obtain ⟨hf,v,hv,e⟩ := mem_preimages.mp hy
  refine mem_filter.mpr ⟨hf,?_⟩
  by_contra hne
  apply (mem_sdiff.mp hv).2
  refine mem_biUnion.mpr ⟨(x,y),mem_univ _,?_⟩
  change v ∈ if D.card ≤ n^3 * (slot D x y).card then ∅ else slot D x y
  simp only [show ¬D.card ≤ n^3 * (slot D x y).card from hne,ite_false]
  exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,e⟩
def pool (B : Finset (Perm V)) (p : Path V) (i : ℕ) : Finset (Perm V) := by
  classical
  exact B.filter fun v => ∀ j < i, v (p.2 j) = p.1 j
omit [Fintype V] in
theorem mem_pool {B : Finset (Perm V)} {v : Perm V} {p : Path V} {i : ℕ} :
    v ∈ pool B p i ↔ v ∈ B ∧ ∀ j < i, v (p.2 j) = p.1 j := by classical simp [pool]
def appendQA (p : Path V) (i : ℕ) (x y : V) : Path V :=
  (Function.update p.1 i x, Function.update p.2 i y)
omit [Fintype V] [DecidableEq V] in
theorem append_before (p : Path V) (i : ℕ) (x y : V) :
    Before (appendQA p i x y) p i := fun _ hj => Function.update_of_ne hj.ne _ _
omit [Fintype V] in
theorem append_pool (B : Finset (Perm V)) (p : Path V) (i : ℕ) (x y : V) :
    pool B (appendQA p i x y) (i+1) = slot (pool B p i) x y := by
  ext v
  simp only [slot,mem_filter,mem_pool,appendQA]
  refine ⟨fun h => ⟨⟨h.1,?_⟩,?_⟩,fun h => ⟨h.1.1,?_⟩⟩
  · intro j hj
    simpa only [Function.update_of_ne hj.ne] using h.2 j (by omega)
  · simpa only [Function.update_self] using h.2 i (by omega)
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
    · simpa only [Function.update_of_ne h'.ne] using h.1.2 j h'
    · simpa only [Function.update_self] using h.2
structure Search (B : Finset (Perm V)) (F : Finset V) (M : ℝ)
    (P : Finset (Path V)) (i : ℕ) : Prop extends Tree P i where
  count : M^i ≤ P.card
  bound : ∀ p ∈ P, B.card ≤ (Fintype.card V)^(3*i) * (pool B p i).card
  label : ∀ p ∈ P, ∀ j < i, p.2 j ∈ F
variable {B : Finset (Perm V)} {F : Finset V} {M : ℝ} {P : Finset (Path V)} {i : ℕ}
theorem Search.witnesses (h : Search B F M P i) (hb : B.Nonempty) :
    Witnesses P i B F := by
  intro p hp
  have hpos := (card_pos.mpr hb).trans_le (h.bound p hp)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  exact ⟨h.label p hp,v,mem_pool.mp hv⟩
theorem Search.next (h : Search B F M P i) (hm : 0 ≤ M)
    (question : ∀ p ∈ P, ∃ x : V, M ≤ (freq (pool B p i) F x).card) :
    ∃ P', Search B F M P' (i+1) := by
  classical
  by_cases hP : P.Nonempty
  swap
  · have hzero : (P.card:ℝ) = 0 := by rw [not_nonempty_iff_eq_empty.mp hP]; simp
    have hx := h.count
    rw [hzero] at hx
    exact ⟨∅,⟨⟨by simp,by simp⟩,by simpa [pow_succ] using mul_nonpos_of_nonpos_of_nonneg hx hm,
      by simp,by simp⟩⟩
  obtain ⟨p₀,h₀⟩ := hP
  have : Nonempty V := ⟨p₀.1 0⟩
  choose! x hx using question
  let D (p : Path V) := freq (pool B p i) F (x p)
  let A (p : Path V) := (D p).image (appendQA p i (x p))
  let U := P.biUnion A
  have hprev (z) (hz : z ∈ U) :
      ∃ p ∈ P, ∃ y ∈ D p, z = appendQA p i (x p) y := by
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨p,hp,y,hy,rfl⟩
  have hdet (p) (hp : p ∈ P) (q) (hq : q ∈ P) (y z)
      (he : Before (appendQA p i (x p) y) (appendQA q i (x q) z) i) :
      p = q := h.det p hp q hq
    (((append_before _ _ _ _).symm.trans he).trans (append_before _ _ _ _))
  refine ⟨U,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · intro a ha b hb e
    obtain ⟨p,hp,y,_,rfl⟩ := hprev a ha
    obtain ⟨q,hq,z,_,rfl⟩ := hprev b hb
    obtain ⟨e,ey⟩ := before_step.mp e
    rw [hdet p hp q hq y z e]
    simp only [appendQA,Function.update_self] at ey
    rw [ey]
  · intro a ha b hb j hj e
    obtain ⟨p,hp,y,_,rfl⟩ := hprev a ha
    obtain ⟨q,hq,z,_,rfl⟩ := hprev b hb
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · have eh : Before p q j := by
        intro k hk
        simpa only [appendQA,Function.update_of_ne (hk.trans hj').ne] using e k hk
      simpa only [appendQA,Function.update_of_ne hj'.ne] using h.query p hp q hq j hj' eh
    · rw [hdet p hp q hq y z e]
      rfl
  · have hdis : (P : Set (Path V)).PairwiseDisjoint A := by
      intro p hp q hq hne
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      obtain ⟨u,_,he⟩ := mem_image.mp hz'
      exact hne (hdet p hp q hq y u (by rw [he]; exact fun _ _ => rfl))
    have hA (p) : (A p).card = (D p).card := by
      apply card_image_iff.mpr
      intro y _ z _ he
      simpa only [appendQA,Function.update_self] using congrArg (fun a => a.2 i) he
    unfold U
    rw [card_biUnion hdis,Nat.cast_sum,pow_succ]
    refine (mul_le_mul_of_nonneg_right h.count hm).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => by rw [hA p]; exact hx p hp
  · intro z hz
    obtain ⟨p,hp,y,hy,rfl⟩ := hprev z hz
    rw [append_pool,Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_assoc]
    exact (h.bound p hp).trans (Nat.mul_le_mul_left _ (mem_filter.mp hy).2)
  · intro z hz j hj
    obtain ⟨p,hp,y,hy,rfl⟩ := hprev z hz
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · simpa only [appendQA,Function.update_of_ne hj'.ne] using h.label p hp j hj'
    · simpa only [appendQA,Function.update_self] using (mem_filter.mp hy).1
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {B : Finset (Perm V)} {F : Finset V}
theorem inverse_search (hn : 2 ≤ Fintype.card V) (hb : B.Nonempty) {M R Q C : ℝ}
    (hM : 0 < M) (hQ : 1 ≤ Q)
    (ho : Options B F R) {r : ℕ} (hr : 0 < r)
    (hcost : ∀ i < r, 2*(Fintype.card V:ℝ)^(3*i)*C ≤ B.card)
    (hmask : ∀ j : ℕ, (Fintype.card V:ℝ)^j * (R*Q^r) * 4^r ≤ M^r ∨ R*4^r ≤ Q^j) :
    ∃ A ⊆ B, C ≤ A.card ∧ ∀ x, ((preimages A F x).card:ℝ) ≤ M := by
  classical
  by_contra! bad
  have hstart : ∃ v : V, True := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact ⟨v,trivial⟩
  have H : ∀ i ≤ r, ∃ P, Search B F M P i := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨v,_⟩ := hstart
      let p : Path V := (fun _ => v,fun _ => v)
      have hpool : pool B p 0 = B := by ext; simp [mem_pool]
      exact ⟨{p},⟨⟨by simp,by simp⟩,by simp,by simp [hpool],by simp⟩⟩
    | succ i ih =>
      obtain ⟨P,h⟩ := ih (by omega)
      refine h.next hM.le ?_
      intro p hp
      obtain ⟨A,hA,ht,hs⟩ := trim_freq hn (pool B p i) F
      have hk : C ≤ A.card := by
        have hpos : 0 < 2*(Fintype.card V:ℝ)^(3*i) := by
          have : 0 < Fintype.card V := by omega
          positivity
        apply le_of_mul_le_mul_left _ hpos
        refine (hcost i hi).trans ?_
        rw [mul_comm (2:ℝ),mul_assoc]
        exact_mod_cast (h.bound p hp).trans (Nat.mul_le_mul_left _ ht)
      obtain ⟨x,hx⟩ := bad A (hA.trans (filter_subset _ _)) hk
      exact ⟨x,hx.le.trans (Nat.cast_le.mpr (card_le_card (hs x)))⟩
  obtain ⟨P,hp⟩ := H r le_rfl
  exact no_tree hp.toTree (hp.witnesses hb) ho hQ hr
    ((pow_pos hM r).trans_le hp.count) (fun j => (hmask j).imp_left fun h => h.trans hp.count)
def kappa : ℝ := 1 / 10^182
def theta : ℝ := 1 / 10^370
def optExp : ℝ := 1 / 10^738
def zeta : ℝ := 1 / 10^740
def rho : ℝ := 1 / 10^746
def powerBudget : ℕ := 3*10^21+8
def samples : ℕ := 10^183
theorem kappa_pos : 0 < kappa := by norm_num [kappa]
theorem theta_pos : 0 < theta := by norm_num [theta]
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem big370 : (10:ℝ)^370 = 10^185*10^185 := pow_add 10 185 185
theorem big738 : (10:ℝ)^738 = 10^246*10^246*10^246 := by
  rw [show 738 = 246+246+246 from rfl,pow_add,pow_add]
theorem big740 : (10:ℝ)^740 = 10^250*10^250*10^240 := by
  rw [show 740 = 250+250+240 from rfl,pow_add,pow_add]
theorem big746 : (10:ℝ)^746 = 10^250*10^250*10^246 := by
  rw [show 746 = 250+250+246 from rfl,pow_add,pow_add]
theorem big1000 : (10:ℝ)^1000 = 10^250*10^250*(10^250*10^250) := by
  rw [show 1000 = 250+250+(250+250) from rfl,pow_add,pow_add]
theorem search_numbers {n B : ℝ} (hn : 0 < n) (hl : 10^1000 ≤ log n) (hb : n ≤ B) :
    ∃ r : ℕ, 0 < r ∧ (∀ i < r, 2*n^(3*i)*B^(1-theta) ≤ B) ∧
    ∀ j : ℕ, n^j * (B^optExp*(n^(kappa/2))^r) * 4^r ≤ (n^kappa)^r ∨
      B^optExp * 4^r ≤ (n^(kappa/2))^j := by
  have hB := hn.trans_le hb
  have hlp : 0 < log n := (by norm_num : (0:ℝ) < 10^1000).trans_le hl
  have hbl := log_le_log hn hb
  let a := theta * log B / (4 * log n)
  have ha : 0 < a := div_pos (mul_pos theta_pos (hlp.trans_le hbl)) (by positivity)
  let r := ⌈a⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr ha
  have h₁ : theta * log B ≤ (r:ℝ) * (4 * log n) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil a)
  have h₂ : (4:ℝ) ≤ theta*log B :=
    (by rw [theta,big370,big1000]; norm_num : (4:ℝ) ≤ theta*(10^1000)).trans
      (mul_le_mul_of_nonneg_left (hl.trans hbl) theta_pos.le)
  refine ⟨r,hr,?_,?_⟩
  · intro i hi
    have hx : (i:ℝ) < a := Nat.lt_ceil.mp hi
    have hx' := (lt_div_iff₀ (by positivity : 0 < 4*log n)).mp hx
    rw [← log_le_log_iff (by positivity) hB,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_rpow hB]
    push_cast
    linarith only [hx',h₂,log_two_lt_d9]
  intro j
  have h₄ : log 4 ≤ 3 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog : (10:ℝ)^1000*r ≤ (r:ℝ)*log n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg r)
  by_cases hj : (j:ℝ) ≤ kappa/4*r
  · left
    have ht := mul_le_mul_of_nonneg_right hj hlp.le
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow hB,log_pow,log_rpow hn,log_pow,log_pow,log_rpow hn]
    unfold kappa optExp at *
    unfold theta at h₁
    simp only [big370,big738,big740,big746,big1000] at *
    linarith only [h₁,h₃,hlog,ht,Nat.cast_nonneg (α:=ℝ) r]
  · right
    have ht := mul_le_mul_of_nonneg_right (lt_of_not_ge hj).le hlp.le
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow hB,log_pow,log_pow,log_rpow hn]
    unfold kappa optExp at *
    unfold theta at h₁
    simp only [big370,big738,big740,big746,big1000] at *
    linarith only [h₁,h₃,hlog,ht,Nat.cast_nonneg (α:=ℝ) r]
theorem inverse_lists (hn : 2 ≤ Fintype.card V)
    (hl : 10^1000 ≤ log (Fintype.card V)) (hb : Fintype.card V ≤ B.card)
    (ho : Options B F ((B.card:ℝ)^optExp)) :
    ∃ A ⊆ B, (B.card:ℝ)^(1-theta) ≤ A.card ∧
      ∀ x, ((preimages A F x).card:ℝ) ≤ (Fintype.card V:ℝ)^kappa := by
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  obtain ⟨r,hr,hcost,hmask⟩ := search_numbers hn' hl (Nat.cast_le.mpr hb)
  refine inverse_search hn ?_ ?_ ?_ ho hr hcost hmask
  · exact card_pos.mp (by omega)
  · positivity
  · exact one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Fintype.card V)) (half_pos kappa_pos).le
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Real Equiv Finset Seventeen
noncomputable section
def gap (l r : ℕ) := l / l.gcd r
theorem gap_pos {l : ℕ} (hl : 0 < l) (r : ℕ) : 0 < gap l r :=
  Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left l r)) (Nat.gcd_pos_of_pos_left _ hl)
theorem gap_mul (l r : ℕ) : gap l r * r = l.lcm r := by
  rw [Nat.lcm_eq_mul_div,mul_comm l r,Nat.mul_div_assoc r (Nat.gcd_dvd_left l r)]
  exact Nat.mul_comm _ _
theorem gap_cross (l r : ℕ) : gap l r * r = gap r l * l := by
  rw [gap_mul,gap_mul,Nat.lcm_comm]
theorem gap_injective {l : ℕ} (hl : 0 < l) :
    Function.Injective (fun r => (gap l r,gap r l)) := by
  intro r s h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  apply Nat.eq_of_mul_eq_mul_left (gap_pos hl r)
  rw [gap_cross,f,e,gap_cross]
variable {V : Type} [Fintype V] [DecidableEq V]
def period (h : Perm V) (x : V) := orderOf (h.cycleOf x)
def bands (h : Perm V) := univ.image (period h)
def cyc (h : Perm V) (r : ℕ) := univ.filter fun x => period h x = r
def near (h : Perm V) (l : ℕ) (Q : ℝ) :=
  univ.filter fun x => (gap l (period h x):ℝ) ≤ Q^2
theorem period_mem (h : Perm V) (x : V) : period h x ∈ bands h :=
  mem_image_of_mem _ (mem_univ _)
theorem period_pos (h : Perm V) (x : V) : 0 < period h x := orderOf_pos _
theorem band_info {h : Perm V} {r : ℕ} (hr : r ∈ bands h) :
    1 ≤ r ∧ r ≤ Fintype.card V ∧ r ≤ (cyc h r).card := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  refine ⟨period_pos h x,Seventeen.period_le h x,?_⟩
  have hc := Seventeen.period_class h 0 x (by simp)
  simp at hc
  exact hc
theorem period_fixed (h : Perm V) (x : V) (j : ℕ) :
    (h^j) x = x ↔ period h x ∣ j := power_fixes h x j
theorem period_shift (h : Perm V) (x : V) (j : ℕ) : period h ((h^j) x) = period h x := by
  have he (k : ℕ) : period h ((h^j) x) ∣ k ↔ period h x ∣ k := by
    rw [← period_fixed,← period_fixed,← Perm.mul_apply,← pow_add,add_comm,pow_add,
      Perm.mul_apply,Equiv.apply_eq_iff_eq]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)
theorem period_under {h a : Perm V} (ha : a * h = h * a) (x : V) :
    period h (a x) = period h x := by
  have hc : Commute a h := ha
  have he (k : ℕ) : period h (a x) ∣ k ↔ period h x ∣ k := by
    rw [← period_fixed,← period_fixed,← Perm.mul_apply,← (hc.pow_right k).eq,
      Perm.mul_apply,Equiv.apply_eq_iff_eq]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)
theorem sum_bands (h : Perm V) (U : Finset ℕ) :
    (∑ r ∈ U, ((cyc h r).card:ℝ)) =
    ((univ.filter fun x => period h x ∈ U).card:ℝ) := by
  unfold cyc
  exact_mod_cast sum_card_fiberwise_eq_card_filter univ U (period h)
theorem sum_bands_total (h : Perm V) :
    (∑ r ∈ bands h, ((cyc h r).card:ℝ)) = Fintype.card V := by
  rw [sum_bands,filter_eq_self.mpr (fun x _ => period_mem h x),card_univ]
theorem near_size {h : Perm V} {l : ℕ} {Q : ℝ} (hl : l ∈ bands h)
    (hq : (∑ k ∈ Icc 1 (Fintype.card V), (k:ℝ)⁻¹) ≤ Q)
    (hmax : ∀ r ∈ bands h, r*(cyc h r).card ≤ l*(cyc h l).card) :
    ((near h l Q).card:ℝ) ≤ (cyc h l).card * Q^5 := by
  let n := Fintype.card V
  let f := (cyc h l).card
  let D := (bands h).filter fun r => (gap l r:ℝ) ≤ Q^2
  let m := ⌊Q^2⌋₊
  have hl' := (band_info hl).1
  have hq' : 0 ≤ Q := (sum_nonneg fun _ _ => by positivity).trans hq
  have hD : (∑ r ∈ D, ((cyc h r).card:ℝ)) = (near h l Q).card := by
    rw [sum_bands]
    have he : univ.filter (fun x => period h x ∈ D) = near h l Q := by
      ext x
      simp [D,period_mem,near]
    rw [he]
  let g (p : ℕ × ℕ) : ℝ := (f*Q^2) * (p.2:ℝ)⁻¹
  rw [← hD]
  calc
    _ ≤ ∑ p ∈ Icc 1 m ×ˢ Icc 1 n, g p := by
      apply sum_le_sum_of_injOn (fun r => (gap l r,gap r l)) (gap_injective hl').injOn
      · refine image_subset_iff.mpr ?_
        intro r hr
        obtain ⟨hr,hb⟩ := mem_filter.mp hr
        obtain ⟨hp,hu,_⟩ := band_info hr
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨gap_pos hl' _,Nat.le_floor hb⟩,
          mem_Icc.mpr ⟨gap_pos hp _,(Nat.div_le_self _ _).trans hu⟩⟩
      · intro r hr
        obtain ⟨hr,hb⟩ := mem_filter.mp hr
        have hp := (band_info hr).1
        have hu : (cyc h r).card * gap r l ≤ f * gap l r := by
          apply Nat.le_of_mul_le_mul_left _ hl'
          calc
            _ = (gap l r) * (r * (cyc h r).card) := by
              rw [← mul_assoc (gap l r),gap_cross l r]
              ring
            _ ≤ _ := (Nat.mul_le_mul_left _ (hmax r hr)).trans_eq (by unfold f; ring)
        unfold g
        rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr (gap_pos hp _))]
        exact (show ((cyc h r).card:ℝ)*gap r l ≤ (f:ℝ)*gap l r by exact_mod_cast hu).trans
          (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
      · intro p _ _
        unfold g
        positivity
    _ = (m:ℝ) * ((f*Q^2) * ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹) := by
      simp only [sum_product,g,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ Q^2 * ((f*Q^2) * Q) := mul_le_mul (Nat.floor_le (sq_nonneg Q))
      (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold f; ring
theorem best_length (h : Perm V) {Q : ℝ} (hn : 0 < Fintype.card V)
    (hq : (∑ k ∈ Icc 1 (Fintype.card V), (k:ℝ)⁻¹) ≤ Q) :
    ∃ l ∈ bands h, (Fintype.card V:ℝ) ≤ ((cyc h l).card:ℝ)^2*Q ∧
      ((near h l Q).card:ℝ) ≤ (cyc h l).card * Q^5 := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨l,hl,hm⟩ := exists_max_image (bands h) (fun r => r*(cyc h r).card)
    ⟨period h x,period_mem _ _⟩
  refine ⟨l,hl,?_,near_size hl hq hm⟩
  let f := (cyc h l).card
  rw [← sum_bands_total h]
  calc
    _ ≤ ∑ r ∈ bands h, (f:ℝ)^2 * (r:ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro r hr
      rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr (band_info hr).1)]
      have hu : (cyc h r).card * r ≤ f^2 := by
        rw [mul_comm,sq]
        exact (hm r hr).trans (Nat.mul_le_mul_right _ (band_info hl).2.2)
      exact_mod_cast hu
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hq) (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg
        (fun r hr => mem_Icc.mpr ⟨(band_info hr).1,(band_info hr).2.1⟩)
        (fun _ _ _ => by positivity)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Equiv Real
noncomputable section
theorem fibres_real {U V : Type} [DecidableEq V] {A : Finset U} {B : Finset V}
    (f : U → V) (hf : ∀ a ∈ A, f a ∈ B) {R : ℝ}
    (hb : ∀ b ∈ B, ((A.filter fun a => f a = b).card:ℝ) ≤ R) :
    (A.card:ℝ) ≤ B.card * R := by
  have he := sum_le_card_nsmul B (fun b => ((A.filter fun a => f a = b).card:ℝ)) R hb
  rwa [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr hf,nsmul_eq_mul] at he
variable {V : Type} [Fintype V] [DecidableEq V]
theorem pow_eq_mod (h : Perm V) (x : V) (j : ℕ) :
    (h^j) x = (h^(j % period h x)) x := by
  have hd := (period_fixed h x (period h x * (j / period h x))).mpr (dvd_mul_right _ _)
  calc
    _ = (h^(j % period h x + period h x * (j / period h x))) x := by
      rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,Perm.mul_apply,hd]
theorem diff_period (h : Perm V) {x : V} {a b : ℕ} (ha : a ≤ b)
    (he : (h^a) x = (h^b) x) : period h x ∣ b-a := by
  apply (period_fixed _ _ _).mp
  apply (h^a).injective
  rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le ha,he]
theorem pair_code {h : Perm V} {x y : V} {a b : ℕ}
    (hr : a % period h x = b % period h x)
    (hy : (h^a) y = (h^b) y)
    (hq : a / (period h y).lcm (period h x) = b / (period h y).lcm (period h x)) :
    a = b := by
  let L := (period h y).lcm (period h x)
  have hx : (h^a) x = (h^b) x := by rw [pow_eq_mod h x a,pow_eq_mod h x b,hr]
  have H (i j : ℕ) (hi : i ≤ j) (hx : (h^i) x = (h^j) x) (hy : (h^i) y = (h^j) y) :
      i % L = j % L :=
    (Nat.modEq_iff_dvd' hi).mpr (Nat.lcm_dvd (diff_period _ hi hy) (diff_period _ hi hx))
  have hm : a % L = b % L := by
    rcases le_total a b with e|e
    · exact H a b e hx hy
    · exact (H b a e hx.symm hy.symm).symm
  calc
    _ = a % L + L * (a / L) := (Nat.mod_add_div a L).symm
    _ = _ := by
      change a / L = b / L at hq
      rw [hm,hq,Nat.mod_add_div]
def passes (A : Finset (Perm V)) (F : Finset V) (h c : Perm V) (x y : V) (j : ℕ) : Prop :=
  (h^j) y ∈ preimages A F (c ((h^j) x))
def allowed (A : Finset (Perm V)) (F : Finset V) (h c : Perm V) (x y : V) (N : ℕ) :
    Finset (Fin N) := by
  classical
  exact univ.filter fun j => passes A F h c x y j.val
omit [Fintype V] in
theorem mem_allowed {A : Finset (Perm V)} {F : Finset V} {h c : Perm V}
    {x y : V} {N : ℕ} {j : Fin N} :
    j ∈ allowed A F h c x y N ↔ passes A F h c x y j.val := by
  classical
  simp [allowed]
theorem single_test {A : Finset (Perm V)} {F : Finset V} {Q : ℝ}
    (hl : ∀ z, ((preimages A F z).card:ℝ) ≤ Q)
    (h c : Perm V) (x y : V) (N : ℕ) :
    ((allowed A F h c x y N).card:ℝ) ≤
      (((period h x * (N / (period h y).lcm (period h x) + 1) : ℕ):ℝ)) * Q := by
  let r := period h x
  let L := (period h y).lcm r
  let f (j : Fin N) := (j.val % r,j.val / L)
  let B := range r ×ˢ range (N/L+1)
  have hb : r * (N / L + 1) = B.card := by simp [B]
  change _ ≤ ((r * (N / L + 1):ℕ):ℝ) * Q
  rw [hb]
  apply fibres_real f
  · intro j _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (period_pos h x)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le))⟩
  intro b _
  refine le_trans ?_ (hl (c ((h^b.1) x)))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun j : Fin N => (h^j.val) y)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hr : j.val % period h x = b.1 := congrArg Prod.fst he
    have hpass := mem_allowed.mp hj
    unfold passes at hpass
    rw [pow_eq_mod h x j.val,hr] at hpass
    exact hpass
  intro i hi j hj e
  have he : f i = f j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact Fin.ext (pair_code (x := x) (y := y) (h := h)
    (congrArg Prod.fst he) e (congrArg Prod.snd he))
theorem remote_test {A : Finset (Perm V)} {F : Finset V} {Q : ℝ}
    (hl : ∀ z, ((preimages A F z).card:ℝ) ≤ Q) (hq : 0 < Q)
    (h c : Perm V) {l : ℕ} {x y : V} (hx : x ∉ near h l Q) (hy : y ∈ cyc h l) :
    let N := (Fintype.card V)^2
    ((allowed A F h c x y N).card:ℝ) ≤ (N:ℝ) * (2/Q) := by
  intro N
  let L := (period h y).lcm (period h x)
  let d := period h x * (N/L+1)
  have hL : L ≤ N := (Nat.lcm_le_mul (period_pos h y) (period_pos h x)).trans
    ((Nat.mul_le_mul (Seventeen.period_le h y) (Seventeen.period_le h x)).trans_eq (sq _).symm)
  have hg : Q^2 ≤ (gap (period h y) (period h x):ℝ) := by
    rw [(mem_filter.mp hy).2]
    exact (lt_of_not_ge (fun h' => hx (mem_filter.mpr ⟨mem_univ _,h'⟩))).le
  have hd : d * gap (period h y) (period h x) ≤ N * 2 := by
    unfold d
    rw [mul_comm (period h x),mul_assoc,mul_comm (period h x),gap_mul,add_mul,one_mul]
    change N / L * L + L ≤ N * 2
    rw [mul_two]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hL
  refine (single_test hl h c x y N).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ hq,mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg d)).trans (by exact_mod_cast hd)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Equiv Real
noncomputable section
theorem average_good {D J : Type} [Fintype D] [Fintype J] [Nonempty J] [DecidableEq D] (G : J → Finset D)
    (h : ∀ d, Fintype.card J ≤ 2 * (univ.filter fun j => d ∈ G j).card)
    :
    ∃ j, Fintype.card D ≤ 2*(G j).card := by
  classical
  have hh := sum_le_sum (s := univ) fun d _ => h d
  have he (j : J) : (∑ d, if d ∈ G j then (1:ℕ) else 0) = (G j).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp
  have hf (d : D) : (univ.filter fun j => d ∈ G j).card =
      ∑ j, if d ∈ G j then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp_rw [hf] at hh
  rw [sum_const,smul_eq_mul,card_univ,← mul_sum,sum_comm] at hh
  simp_rw [he] at hh
  have h' : ∑ _j : J, Fintype.card D ≤ ∑ j, 2*(G j).card := by
    rw [sum_const,smul_eq_mul,card_univ,mul_comm,← mul_sum]
    exact hh
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty h'
  exact ⟨j,hj⟩
theorem good_records {D J R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype J] [Nonempty J] [Fintype R] [DecidableEq R] (G : J → Finset D)
    (key : J → D → R)
    (h : ∀ d, Fintype.card J ≤ 2 * (univ.filter fun j => d ∈ G j).card) :
    ∃ j, ∃ d ∈ G j, Fintype.card D ≤ 2 * Fintype.card R *
      ((G j).filter fun z => key j z = key j d).card := by
  obtain ⟨j,hj⟩ := average_good G h
  let H (r : R) := (G j).filter fun z => key j z = r
  have hsum : ∑ _r : R, Fintype.card D ≤
      ∑ r, 2 * Fintype.card R * (H r).card := by
    unfold H
    rw [sum_const,smul_eq_mul,card_univ,← mul_sum,sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ,filter_true]
    rw [mul_comm 2 (Fintype.card R),mul_assoc]
    exact Nat.mul_le_mul_left _ hj
  have hD := Fintype.card_pos (α := D)
  have : Nonempty R := ⟨key j (Classical.arbitrary D)⟩
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le univ_nonempty hsum
  obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hD.trans_le hr))
  refine ⟨j,d,(mem_filter.mp hd).1,?_⟩
  rw [(mem_filter.mp hd).2]
  exact hr
theorem joint_count {b N : ℕ} (C : Fin b → Finset (Fin N)) {L : ℝ}
    (h : ∀ i, ((C i).card:ℝ) ≤ L) :
    ((univ.filter fun j : Fin b → Fin N => ∀ i, j i ∈ C i).card:ℝ) ≤ L^b := by
  let T := univ.filter fun j : Fin b → Fin N => ∀ i, j i ∈ C i
  let f (j : ↥T) : (i : Fin b) → ↥(C i) := fun i => ⟨j.val i,(mem_filter.mp j.property).2 i⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_pi,Fintype.card_coe] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_prod]
  have h' := prod_le_real_short (s := univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (C i).card)
    (fun i _ => h i)
  simpa only [prod_const,card_univ,Fintype.card_fin] using h'
variable {V : Type} [Fintype V] [DecidableEq V] {b : ℕ}
abbrev Trial (A : Finset (Perm V)) (b : ℕ) := ↥A × (Fin b → ↥A)
abbrev Rolls (V : Type) [Fintype V] (b : ℕ) := Fin b → Fin ((Fintype.card V)^2)
def clean {A : Finset (Perm V)} (h : Perm V) (l : ℕ) (Q : ℝ)
    (c : Trial A b) (j : Rolls V b) : Prop :=
  ∀ x, x ∉ near h l Q → ∀ y ∈ cyc h l, ¬∀ i,
    passes A (cyc h l) h (c.2 i).val x y (j i).val
def good (A : Finset (Perm V)) (h : Perm V) (l : ℕ) (Q : ℝ)
    (j : Rolls V b) : Finset (Trial A b) := by
  classical
  exact univ.filter fun c => clean h l Q c j
theorem mem_good {A : Finset (Perm V)} {h : Perm V} {l : ℕ} {Q : ℝ}
    {c : Trial A b} {j : Rolls V b} :
    c ∈ good A h l Q j ↔ clean h l Q c j := by classical simp [good]
theorem clean_count {A : Finset (Perm V)} {h : Perm V} {l : ℕ} {Q : ℝ}
    (hl : ∀ z, ((preimages A (cyc h l) z).card:ℝ) ≤ Q) (hq : 0 < Q)
    (hb : 2*(Fintype.card V:ℝ)^2 * (2/Q)^b ≤ 1)
    (c : Trial A b) :
    Fintype.card (Rolls V b) ≤ 2 * (univ.filter fun j : Rolls V b => c ∈ good A h l Q j).card := by
  classical
  let N := (Fintype.card V)^2
  let J := Rolls V b
  let T := ((near h l Q)ᶜ ×ˢ cyc h l)
  let C (p : V × V) (i : Fin b) := allowed A (cyc h l) h (c.2 i).val p.1 p.2 N
  let bad (p : V × V) := univ.filter fun j : J => ∀ i, j i ∈ C p i
  let B := univ.filter fun j : Rolls V b => ¬ c ∈ good A h l Q j
  have he : B ⊆ T.biUnion bad := by
    intro j hj
    have hn := mt mem_good.mpr (mem_filter.mp hj).2
    unfold clean at hn
    push Not at hn
    obtain ⟨x,hx,y,hy,he⟩ := hn
    exact mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨mem_compl.mpr hx,hy⟩,
      mem_filter.mpr ⟨mem_univ _,fun i => mem_allowed.mpr (he i)⟩⟩
  have hbad : 2*(B.card:ℝ) ≤ (Fintype.card J:ℝ) := by
    have hc (p) (hp : p ∈ T) : ((bad p).card:ℝ) ≤ ((N:ℝ)*(2/Q))^b := by
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact joint_count (C p) fun i => remote_test hl hq h (c.2 i).val (mem_compl.mp hx) hy
    have hT : T.card ≤ (Fintype.card V)^2 := by
      simpa only [Fintype.card_prod,sq] using card_le_univ T
    have hm : (B.card:ℝ) ≤ T.card * ((N:ℝ)*(2/Q))^b := by
      refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
      rw [Nat.cast_sum,← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hc
    have ht : (T.card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by exact_mod_cast hT
    calc
      _ ≤ 2*((Fintype.card V:ℝ)^2 * ((N:ℝ)*(2/Q))^b) := mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_right ht (by positivity))) (by norm_num)
      _ = (2*(Fintype.card V:ℝ)^2*(2/Q)^b)*(N:ℝ)^b := by rw [mul_pow]; ring
      _ ≤ (N:ℝ)^b := mul_le_of_le_one_left (by positivity) hb
      _ = _ := by simp only [J,Rolls,N,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hbad' : 2*B.card ≤ Fintype.card (Rolls V b) := by exact_mod_cast hbad
  have hsum := card_filter_add_card_filter_not (s := univ)
    (fun j : Rolls V b => c ∈ good A h l Q j)
  rw [card_univ] at hsum
  change _ + B.card = _ at hsum
  omega
end
end PolyDiam.Short
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace PolyDiam.Short
open Finset Equiv WordBall LowDegree Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {A : Finset (Perm V)} {h : Perm V} {l b : ℕ} {Q : ℝ}
def record (h : Perm V) (j : Rolls V b) (c : Trial A b) (i : Fin b) :=
  c.1.val * (h^(j i).val)⁻¹ * (c.2 i).val⁻¹
theorem in_record (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W)
    (hh : ∀ j < (Fintype.card V)^2, h^j ∈ ball S W) (j : Rolls V b)
    (c : Trial A b) (i : Fin b) : record h j c i ∈ ball S (30*W) :=
  ball_mono (by omega : W+W+W ≤ 30*W) (WordBall.mul_mem (WordBall.mul_mem
    (ha c.1.property) (inv_mem hs (hh _ (j i).isLt))) (inv_mem hs (ha (c.2 i).property)))
omit [DecidableEq V] in
theorem record_inj {j : Rolls V b} {c d : Trial A b}
    (he : record h j c = record h j d) (h₁ : c.1.val = d.1.val) : c = d := by
  refine Prod.ext (Subtype.ext h₁) (funext fun i => Subtype.ext ?_)
  have hx := congrFun he i
  unfold record at hx
  rw [h₁] at hx
  exact inv_injective (mul_left_cancel hx)
theorem record_shift {j : Rolls V b} {c d : Trial A b}
    (he : record h j c = record h j d) {y : V} (hy : y ∈ cyc h l) (i : Fin b) :
    passes A (cyc h l) h (c.2 i).val (c.1.val⁻¹ (d.1.val y)) y (j i).val := by
  refine mem_preimages.mpr ⟨mem_filter.mpr ⟨mem_univ _,(period_shift _ _ _).trans
    (mem_filter.mp hy).2⟩,(d.2 i).val,(d.2 i).property,?_⟩
  have he' := congrArg (fun g : Perm V => g⁻¹ (d.1.val y)) (congrFun he i).symm
  simpa only [record,mul_inv_rev,inv_inv,Perm.mul_apply,
    show d.1.val⁻¹ (d.1.val y) = y from d.1.val.symm_apply_apply y] using he'
theorem range_record {j : Rolls V b} {c d : Trial A b}
    (hg : clean h l Q c j) (he : record h j c = record h j d) {y : V}
    (hy : y ∈ cyc h l) : d.1.val y ∈ (near h l Q).image c.1.val := by
  by_contra hnot
  have hbad : c.1.val⁻¹ (d.1.val y) ∉ near h l Q := fun he' =>
    hnot (mem_image.mpr ⟨_,he',c.1.val.apply_symm_apply _⟩)
  exact hg _ hbad y hy (record_shift he hy)
theorem common_range (hn : 0 < Fintype.card V) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (ha : A ⊆ ball S W) (ha' : A.Nonempty)
    (hh : ∀ j < (Fintype.card V)^2, h^j ∈ ball S W)
    (hl : ∀ z, ((preimages A (cyc h l) z).card:ℝ) ≤ Q) (hq : 0 < Q)
    (hb : 2*(Fintype.card V:ℝ)^2 * (2/Q)^b ≤ 1) :
    ∃ A' ⊆ A, ∃ U : Finset V, U.card ≤ (near h l Q).card ∧
      (∀ d ∈ A', ∀ y ∈ cyc h l, d y ∈ U) ∧
      A.card^(b+1) ≤ 2*(ball S (30*W)).card^b*A'.card := by
  classical
  have : Nonempty ↥A := ha'.coe_sort
  have : Nonempty (Rolls V b) := ⟨fun _ => ⟨0,pow_pos hn 2⟩⟩
  let key (j : Rolls V b) (c : Trial A b) (i : Fin b) : ↥(ball S (30*W)) :=
    ⟨record h j c i,in_record hs ha hh j c i⟩
  obtain ⟨j,c,hc,hb'⟩ :=
    good_records (good A h l Q) key (clean_count hl hq hb)
  let D := (good A h l Q j).filter fun d => key j d = key j c
  let A' := D.image fun d => d.1.val
  have hrec (d) (hd : d ∈ D) : record h j c = record h j d :=
    funext fun i => congrArg Subtype.val (congrFun (mem_filter.mp hd).2.symm i)
  have he : A'.card = D.card := by
    apply card_image_iff.mpr
    intro d hd e he e'
    exact record_inj ((hrec d hd).symm.trans (hrec e he)) e'
  refine ⟨A',image_subset_iff.mpr (fun d _ => d.1.property),
    (near h l Q).image c.1.val,card_image_le,?_,?_⟩
  · intro v hv y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact range_record (mem_good.mp hc) (hrec d hd) hy
  · simp only [Trial,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hb'
    rw [he,pow_succ,mul_comm (A.card^b)]
    exact hb'
omit [Fintype V] in
theorem forward_sum {A' : Finset (Perm V)} {F U : Finset V} (ha : A' ⊆ A)
    (hr : ∀ d ∈ A', ∀ y ∈ F, d y ∈ U)
    (hl : ∀ z, ((preimages A F z).card:ℝ) ≤ Q) :
    ∑ y ∈ F, (((A'.image fun d => d y).card):ℝ) ≤ U.card * Q := by
  classical
  have he (y) (hy : y ∈ F) :
      (((A'.image fun d => d y).card):ℝ) ≤ ∑ z ∈ U, if y ∈ preimages A F z then (1:ℝ) else 0 := by
    rw [sum_boole]
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨hr d hd y hy,mem_preimages.mpr ⟨hy,d,ha hd,rfl⟩⟩
  refine (sum_le_sum he).trans ?_
  rw [sum_comm,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro z _
  rw [sum_boole]
  exact (Nat.cast_le.mpr (card_le_card fun y hy => (mem_filter.mp hy).2)).trans (hl z)
omit [Fintype V] in
theorem many_forward {A' : Finset (Perm V)} {F : Finset V} (hq : 2 ≤ Q)
    (hs : ∑ y ∈ F, (((A'.image fun d => d y).card):ℝ) ≤ F.card * Q^6) :
    ∃ E : Finset V, F.card ≤ 2*E.card ∧
      ∀ y ∈ E, (((A'.image fun d => d y).card):ℝ) ≤ Q^7 := by
  let L (y : V) := (((A'.image fun d => d y).card):ℝ)
  let E := F.filter fun y => L y ≤ Q^7
  let U := F.filter fun y => ¬ L y ≤ Q^7
  have hpos : 0 < Q := by linarith only [hq]
  have hu : 2 * U.card ≤ F.card := by
    suffices he : (2:ℝ) * U.card ≤ F.card by exact_mod_cast he
    apply le_of_mul_le_mul_right _ (pow_pos hpos 6)
    calc
      _ ≤ Q * U.card * Q^6 := by gcongr
      _ = ∑ _y ∈ U, Q^7 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ U, L y := sum_le_sum fun y hy => (lt_of_not_ge (mem_filter.mp hy).2).le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)).trans hs
  have he : E.card + U.card = F.card :=
    card_filter_add_card_filter_not (fun y => L y ≤ Q^7)
  exact ⟨E,by omega,fun _ hy => (mem_filter.mp hy).2⟩
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Equiv Real WordBall Hexagon.Induct
noncomputable section
theorem log_floor {n : ℕ} (h : 100000 ≤ log (log n)) (h' : 0 < log n) :
    10^1000 ≤ log n := by
  rw [← log_le_log_iff (by positivity) h',log_pow]
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  norm_num
  linarith only [hh,h]
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ} {ρ : ℝ}
theorem size_of_start (h : Start S U) (hw : U ≤ W) : Fintype.card V ≤ (ball S W).card := by
  have hB : (0:ℝ) < (ball S W).card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem _ _⟩)
  have hT := h.volume.trans (Sixteen.exp_mono S h.frame.large hw)
  have hL := (mark_bounds h.frame).1.trans (Nat.cast_le.mpr (mark_bounds h.frame).2.1)
  have h₁ : 1 ≤ exponent S W := by linarith only [hT,hL,h.frame.large]
  have hlog := (le_div_iff₀ h.frame.pos).mp
    (show 1 ≤ log (ball S W).card / log (Fintype.card V) from h₁)
  rw [one_mul] at hlog
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr
    ((by decide : 0 < 9).trans_le h.frame.nine_le)) hB).mp hlog)
theorem sparse_size (h : Sparse S U W k b ρ) : Fintype.card V ≤ (ball S W).card :=
  size_of_start h.toStart ((Nat.le_mul_of_pos_right _ (pow_pos
    ((by decide : 0 < 9).trans_le h.frame.nine_le) _)).trans h.budget)
theorem listScale {n : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n) :
    let Q := (n:ℝ)^kappa
    2 ≤ Q ∧ (∑ i ∈ Icc 1 n, (i:ℝ)⁻¹) ≤ Q ∧
    2*(n:ℝ)^2*(2/Q)^samples ≤ 1 ∧
    Q^7 ≤ (n:ℝ)^(1/(10:ℝ)^180) ∧
    (2*(n:ℝ)^((49:ℝ)/100))^2*Q ≤ n := by
  intro Q
  have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hL : (1:ℝ) ≤ log n := (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 10^1000).trans hl
  have hqp : 0 < Q := rpow_pos_of_pos hnp _
  have hq : 1 + log n ≤ Q := by
    have he : 4 ≤ kappa^2 * log n :=
      (by rw [kappa,big1000]; norm_num : (4:ℝ) ≤ kappa^2 * 10^1000).trans
        (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    unfold Q
    rw [rpow_def_of_pos hnp,mul_comm]
    refine le_trans ?_ (pow_div_factorial_le_exp _ (mul_nonneg kappa_pos.le
      (zero_le_one.trans hL)) 2)
    norm_num [Nat.factorial]
    linarith only [hL,mul_le_mul_of_nonneg_right he (zero_le_one.trans hL)]
  refine ⟨by linarith only [hq,hL],?_,?_,?_,?_⟩
  · have he := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at he
    simpa only [Rat.cast_inv,Rat.cast_natCast] using he.trans hq
  · rw [← log_le_log_iff (by positivity) zero_lt_one,log_one,log_mul (by positivity)
      (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,log_div
      (by norm_num) hqp.ne',show log Q = _ from log_rpow hnp kappa]
    unfold samples kappa
    push_cast
    simp only [big370,big738,big740,big746,big1000] at hl ⊢
    linarith only [hl,log_two_lt_d9]
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hnp,log_rpow hnp]
    unfold kappa
    norm_num
    linarith only [hL]
  · rw [← log_le_log_iff (by positivity) hnp,log_mul (by positivity) hqp.ne',
      log_pow,log_mul (by norm_num) (by positivity),log_rpow hnp,
      show log Q = _ from log_rpow hnp kappa]
    unfold kappa
    push_cast
    simp only [big370,big738,big740,big746,big1000] at hl ⊢
    linarith only [hl,log_two_lt_d9]
theorem family_size {B A M C : ℕ} (hb : 0 < B) (hl : 10^1000 ≤ log B)
    (hA : (B:ℝ)^(1-theta) ≤ A)
    (hM : (M:ℝ) ≤ (B:ℝ)^(1+rho))
    (hc : A^(samples+1) ≤ 2*M^samples*C) :
    (B:ℝ)^((99:ℝ)/100) ≤ C := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hb
  have hbt : 0 < (B:ℝ)^(1+rho) := by positivity
  have hcost : (B:ℝ)^((99:ℝ)/100) * (2*((B:ℝ)^(1+rho))^samples) ≤
      ((B:ℝ)^(1-theta))^(samples+1) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,
      log_rpow hp,log_rpow hp,log_rpow hp]
    unfold samples theta rho
    push_cast
    simp only [big370,big738,big740,big746,big1000] at hl ⊢
    linarith only [hl,log_two_lt_d9]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*((B:ℝ)^(1+rho))^samples)
  calc
    _ ≤ (A:ℝ)^(samples+1) := hcost.trans (pow_le_pow_left₀ (by positivity) hA _)
    _ ≤ 2*(M:ℝ)^samples*C := by exact_mod_cast hc
    _ ≤ _ := by
      rw [mul_comm _ (C:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) (by norm_num))
        (by positivity)
theorem option_size {B Z M C : ℕ} (hb : 0 < B)
    (hC : (C:ℝ) ≤ (B:ℝ)^zeta) (hM : (M:ℝ) ≤ (B:ℝ)^(1+rho))
    (hZ : B*Z ≤ M*C) : (Z:ℝ) ≤ (B:ℝ)^optExp := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hb
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (M:ℝ)*C := by exact_mod_cast hZ
    _ ≤ (B:ℝ)^(1+rho)*(B:ℝ)^zeta := mul_le_mul hM hC (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp]
      rw [show (B:ℝ)*(B:ℝ)^optExp = (B:ℝ)^((1:ℝ)+optExp) by
        rw [rpow_add hp,rpow_one]]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hb)
        (by rw [rho,zeta,optExp,big738,big740,big746]; norm_num)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ}
structure Powers (S : Finset (Perm V)) (W : ℕ) (h : Perm V) : Prop where
  words : ∀ j < (Fintype.card V)^2, h^j ∈ ball S W
  short : ∀ j, 1 ≤ j → j ≤ Fintype.card V →
    ((central S W (h^j)).card:ℝ) ≤ ((ball S W).card:ℝ)^zeta
theorem options_of_powers (H : Sparse S U W k b rho) {h : Perm V}
    (hp : Powers S W h) (l : ℕ) (hl : l ∈ bands h) :
    Options (ball S W) (cyc h l) (((ball S W).card:ℝ)^optExp) := by
  obtain ⟨hlo,hhi,_⟩ := band_info hl
  have hn := H.frame.nine_le
  have hu : l < (Fintype.card V)^2 := hhi.trans_lt (by nlinarith)
  have hf (y) (hy : y ∈ cyc h l) : (h^l) y = y :=
    (period_fixed h y l).mpr ((mem_filter.mp hy).2.dvd)
  intro ι _ _ x
  exact option_size (card_pos.mpr ⟨1,one_mem _ _⟩) (hp.short l hlo hhi)
    H.growth (preimage_card H.frame.symm (hp.words _ hu) hf x)
theorem lists_of_powers (H : Sparse S U W k b rho) {h : Perm V}
    (hp : Powers S W h) : Lists S W := by
  let n := Fintype.card V
  let Q := (n:ℝ)^kappa
  have hn : 2 ≤ n := (by decide : 2 ≤ 9).trans H.frame.nine_le
  have hn' : 0 < Fintype.card V := (by decide : 0 < 2).trans_le hn
  have hl := log_floor H.frame.logs H.frame.pos
  obtain ⟨hq,harm,hunion,hsmall,hf⟩ := listScale hn' hl
  have hqp : 0 < Q := (by norm_num : (0:ℝ) < 2).trans_le hq
  obtain ⟨l,hmem,hbig,hnear⟩ := best_length h hn' harm
  obtain ⟨A,ha,hsize,hlist⟩ := inverse_lists hn hl (sparse_size H)
    (options_of_powers H hp l hmem)
  have hB : 0 < (ball S W).card := card_pos.mpr ⟨_,one_mem _ _⟩
  have ha' : A.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((by positivity : (0:ℝ) < ((ball S W).card:ℝ)^(1-theta)).trans_le hsize))
  obtain ⟨A',ha',E₀,he₀,hr,hcount⟩ :=
    common_range hn' H.frame.symm ha ha' hp.words hlist hqp hunion
  have hlB := hl.trans (log_le_log (Nat.cast_pos.mpr hn') (Nat.cast_le.mpr (sparse_size H)))
  have hsize' := family_size hB hlB hsize H.growth hcount
  have hsum := forward_sum ha' hr hlist
  have hsum' : ∑ y ∈ cyc h l, (((A'.image fun d => d y).card):ℝ) ≤ (cyc h l).card * Q^6 :=
    hsum.trans ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr he₀).trans hnear) hqp.le).trans_eq
      (by change (↑(cyc h l).card * Q^5 * Q:ℝ) = _; ring))
  obtain ⟨E,he,hfwd⟩ := many_forward hq hsum'
  refine ⟨A',E,ha'.trans ha,hsize',?_,fun y hy => (hfwd y hy).trans hsmall⟩
  have hb := le_of_mul_le_mul_right (hf.trans hbig) hqp
  have htop := le_of_sq_le_sq hb (Nat.cast_nonneg (α:=ℝ) _)
  have hbot : ((cyc h l).card:ℝ) ≤ 2*E.card := by exact_mod_cast he
  exact le_of_mul_le_mul_left (htop.trans hbot) (by norm_num : (0:ℝ) < 2)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv WordBall
noncomputable section
def K : ℕ := 10^18
def iterations : ℕ := 3000
def limit : ℕ := K*iterations + 5
theorem K_pos : 1 ≤ K := by norm_num [K]
theorem many_tiny {n : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n) :
    (1000:ℝ)*K*(n:ℝ)^(1-tau) < n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht := log_le_sub_one_of_pos (by norm_num [K] : 0 < (1000:ℝ)*K)
  rw [← log_lt_log_iff (by have hk := K_pos; positivity) hp,log_mul
    (by have hk := K_pos; positivity) (by positivity),log_rpow hp]
  unfold K tau at *
  push_cast at ht ⊢
  rw [big1000] at hl
  norm_num at hl ht ⊢
  linarith only [ht,hl]
variable {V : Type} [Fintype V] [DecidableEq V] {g : Perm V} {S : Finset (Perm V)} {W : ℕ}
def heavy (g : Perm V) (t : ℕ) := univ.filter fun x => t < (cyc g (period g x)).card
structure Threshold (g : Perm V) (t : ℕ) : Prop where
  pos : 0 < t
  cap : K*t ≤ Fintype.card V
  exceptional : 1000*(heavy g t).card ≤ Fintype.card V
  large : Fintype.card V ≤ 2*t^2
def upper (g : Perm V) (t : ℕ) := (bands g).filter fun r => t ≤ (cyc g r).card
theorem heavy_count (g : Perm V) (t : ℕ) :
    ∑ r ∈ upper g (t+1), ((cyc g r).card:ℝ) = (heavy g t).card := by
  rw [sum_bands]
  have he : univ.filter (fun x => period g x ∈ upper g (t+1)) = heavy g t := by
    ext x
    simp [heavy,upper,period_mem]
  rw [he]
theorem small_total {t : ℕ} (h : 1000*(heavy g t).card ≤ Fintype.card V) :
    Fintype.card V ≤ 2*t^2 := by
  let L := (bands g).filter fun r => (cyc g r).card ≤ t
  have hm : L ⊆ Icc 1 t := by
    intro r hr
    obtain ⟨hr,ht⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(band_info hr).1,(band_info hr).2.2.trans ht⟩
  have hl : L.card ≤ t := by simpa using card_le_card hm
  have hc : ∑ r ∈ L, (cyc g r).card ≤ t^2 := by
    refine (sum_le_card_nsmul L (fun r => (cyc g r).card) t
      (fun r hr => (mem_filter.mp hr).2)).trans ?_
    rw [smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hl
  have he : (∑ r ∈ L, (cyc g r).card) + (heavy g t).card = Fintype.card V := by
    have he' := sum_filter_add_sum_filter_not (bands g) (fun r => (cyc g r).card ≤ t)
      (fun r => ((cyc g r).card:ℝ))
    rw [sum_bands_total] at he'
    have hu : ((bands g).filter fun r => ¬ (cyc g r).card ≤ t) = upper g (t+1) := by
      ext r
      simp [upper]
    rw [hu,heavy_count] at he'
    unfold L
    exact_mod_cast he'
  omega
theorem small_bands {n : ℕ} (_hn : n = Fintype.card V)
    (ht : (1000:ℝ)*K*(n:ℝ)^(1-tau) < n)
    (hg : ∀ r ∈ bands g, ((cyc g r).card:ℝ) ≤ (n:ℝ)^(1-tau))
    {D : Finset ℕ} (hd : D ⊆ bands g) (hc : D.card ≤ K) :
    1000*(∑ r ∈ D, ((cyc g r).card:ℝ)) < n := by
  apply lt_of_le_of_lt _ ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := sum_le_card_nsmul D (fun r => ((cyc g r).card:ℝ)) ((n:ℝ)^(1-tau))
    (fun r h => hg r (hd h))
  rw [nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
theorem kth (hn : 0 < Fintype.card V)
    (ht : (1000:ℝ)*K*(Fintype.card V:ℝ)^(1-tau) < Fintype.card V)
    (hg : ∀ r ∈ bands g, ((cyc g r).card:ℝ) ≤ (Fintype.card V:ℝ)^(1-tau)) :
    ∃ t : ℕ, 0 < t ∧ K ≤ (upper g t).card ∧ 1000*(heavy g t).card ≤ Fintype.card V := by
  let n := Fintype.card V
  have hu : K ≤ (upper g 1).card := by
    have he : upper g 1 = bands g := filter_eq_self.mpr fun r hr =>
      (band_info hr).1.trans (band_info hr).2.2
    rw [he]
    by_contra! h
    have hb := small_bands rfl ht hg (Subset.rfl) h.le
    rw [sum_bands_total] at hb
    linarith only [hb,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  let M := (Icc 1 n).filter fun t => K ≤ (upper g t).card
  obtain ⟨t,ht',hmax⟩ := exists_max_image M id ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,hu⟩⟩
  obtain ⟨ht',hU⟩ := mem_filter.mp ht'
  have hp := (mem_Icc.mp ht').1
  have hnext : (upper g (t+1)).card < K := by
    by_contra! h
    obtain ⟨r,hr⟩ := card_pos.mp (K_pos.trans h)
    have ht'' := (mem_filter.mp hr).2.trans (card_le_univ _)
    exact (Nat.lt_irrefl _) (hmax (t+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht''⟩,h⟩))
  have hv := small_bands rfl ht hg (show upper g (t+1) ⊆ bands g from filter_subset _ _) hnext.le
  rw [heavy_count] at hv
  exact ⟨t,hp,hU,by exact_mod_cast hv.le⟩
theorem threshold_power (hn : 0 < Fintype.card V)
    (hl : 10^1000 ≤ log (Fintype.card V))
    (hg : ∀ r ∈ bands g, ((cyc g r).card:ℝ) ≤ (Fintype.card V:ℝ)^(1-tau)) :
    ∃ t q : ℕ, Threshold g t ∧ 1 ≤ q ∧ q ≤ (Fintype.card V)^K ∧
      K*t ≤ PolyDiam.fixed (g^q) := by
  obtain ⟨t,hp,hU,he⟩ := kth hn (many_tiny hn hl) hg
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq hU
  let q := ∏ r ∈ D, r
  have hm : D ⊆ bands g := hD.trans (filter_subset _ _)
  have h₁ : 0 < q := prod_pos fun r hr => (band_info (hm hr)).1
  have h₂ : q ≤ (Fintype.card V)^K := by
    rw [← hc,← prod_const]
    exact prod_le_prod' fun r hr => (band_info (hm hr)).2.1
  have h₃ : K*t ≤ PolyDiam.fixed (g^q) := by
    have hf : (∑ r ∈ D, (cyc g r).card) =
        (univ.filter fun x => period g x ∈ D).card := by exact_mod_cast sum_bands g D
    calc
      _ = ∑ _r ∈ D, t := by rw [sum_const,smul_eq_mul,hc]
      _ ≤ ∑ r ∈ D, (cyc g r).card := sum_le_sum fun r hr => (mem_filter.mp (hD hr)).2
      _ ≤ _ := by
        rw [hf]
        refine card_le_card ?_
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(period_fixed _ _ _).mpr
          (dvd_prod_of_mem id (mem_filter.mp hx).2)⟩
  exact ⟨t,q,⟨hp,h₃.trans (card_le_univ _),he,small_total he⟩,h₁,h₂,h₃⟩
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Equiv Real WordBall LowDegree Hexagon.Middle
noncomputable section
theorem limit_pos : 0 < limit := by unfold limit; omega
theorem budget_eq : powerBudget = limit + 3 := by
  norm_num [powerBudget,limit,K,iterations]
theorem length_room {n : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n) :
    let m := ⌈10*log (n^limit:ℕ)⌉₊
    n^limit < Nat.lcmUpto m ∧ m^2 ≤ ⌈log n^4⌉₊ ∧ 0 < m := by
  intro m
  have hl' : 10^100 ≤ log n := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) hl
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : log (n^limit:ℕ) = limit*log n := by rw [Nat.cast_pow,log_pow]
  have ht : 100000000 ≤ log (n^limit:ℕ) := by
    rw [he]
    have hh : (1:ℝ) ≤ limit := by exact_mod_cast limit_pos
    exact le_trans ((by norm_num : (100000000:ℝ) ≤ 10^100).trans hl')
      (le_mul_of_one_le_left (by linarith only [hl']) hh)
  refine ⟨(many_lengths ht rfl).1,?_,Nat.ceil_pos.mpr (by linarith only [ht])⟩
  have hu : (m:ℝ) ≤ (log n)^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10*log (n^limit:ℕ) by linarith only [ht])
    rw [he] at h
    unfold limit K iterations at h
    norm_num at h
    unfold m
    rw [he]
    unfold limit K iterations
    norm_num
    nlinarith only [h,hl']
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans
    ((show ((log n)^2)^2 = log n^4 by ring).le.trans (Nat.le_ceil _))
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k : ℕ} {ρ : ℝ}
theorem forcing (H : Start S U) :
    ∃ g ∈ ball S (2*U), (Fintype.card V)^limit < orderOf g := by
  let n := Fintype.card V
  let m := ⌈10*log (n^limit:ℕ)⌉₊
  have hn := (Hexagon.Induct.mark_bounds H.frame).2.2.1
  have hp : 0 < n := (by decide : 0 < 9).trans_le H.frame.nine_le
  obtain ⟨h₁,h₂,hm⟩ := length_room hp (log_floor H.frame.logs H.frame.pos)
  let t := Fintype.card (Blocks m)
  have ht : t ≤ Hexagon.Induct.mark n := (blocks_fit m).trans h₂
  have ht' : 1 ≤ t := Fintype.card_pos_iff.mpr ⟨⟨⟨0,hm⟩,0⟩⟩
  obtain ⟨σ,hσ,_,ha⟩ := H.law.mono le_rfl ht hn
  obtain ⟨e⟩ : Nonempty (Blocks m ↪ V) := Function.Embedding.nonempty_of_card_le (ht.trans hn)
  let b : Fin t ≃ Blocks m := (Fintype.equivFin _).symm
  let rot : Perm (Blocks m) := Equiv.sigmaCongrRight (fun i => Equiv.addRight (1:Fin (i.val+1)))
  obtain ⟨g,hg,hgp⟩ := reach_accurate H.frame.symm ht' hσ ha
    (b.toEmbedding.trans e) ((b.trans rot).toEmbedding.trans e)
  refine ⟨g,hg,h₁.trans_le (Nat.le_of_dvd (orderOf_pos _) (forced_order e g ?_))⟩
  intro i j
  obtain ⟨x,hx⟩ := b.surjective ⟨i,j⟩
  have he : g (e (b x)) = e (rot (b x)) := hgp x
  rw [hx] at he
  exact he
structure Long (S : Finset (Perm V)) (W : ℕ) (g : Perm V) : Prop where
  words : ∀ j ≤ (Fintype.card V)^limit, g^j ∈ ball S W
  fresh : ∀ j, 0 < j → j ≤ (Fintype.card V)^limit → g^j ≠ 1
theorem long_word (H : Sparse S U W k powerBudget ρ) : ∃ g, Long S W g := by
  obtain ⟨g,hg,ho⟩ := forcing H.toStart
  refine ⟨g,?_,?_⟩
  · intro j hj
    refine ball_mono (le_trans ?_ H.budget) (Seventeen.word_power hg j)
    have hn : 2 ≤ (Fintype.card V)^3 :=
      ((by decide : 2 ≤ 9).trans H.frame.nine_le).trans
        (le_self_pow₀ (by have := H.frame.nine_le; omega) (by decide))
    rw [budget_eq,pow_add,show 2*U*j = U*(j*2) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hj hn)
  · intro j hp hj he
    exact (hj.trans_lt ho).not_ge (Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr he))
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Equiv Real WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ} {ρ : ℝ} {g : Perm V}
def orbit (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :=
  (ball S W).image fun a => a * h * a⁻¹
theorem orbit_size (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Perm V) :
    (ball S W).card ≤ (orbit S W h).card * (central S W h).card := by
  have he := conjugate_count (W := W) (h := h) hs (orbit S W h)
    (fun d : ↥(ball S W) => d.val) (fun d => d.val*h*d.val⁻¹)
    (fun d => ball_mono (by omega : W ≤ 2*W) d.property)
    (fun d => mem_image_of_mem _ d.property) (fun _ _ h => h) (fun _ _ _ h => Subtype.ext h)
  rwa [Fintype.card_coe] at he
def Product (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ (g : Perm V) (t : ℕ), Threshold g t →
    ∀ h ∈ ball S W, K*t ≤ PolyDiam.fixed h →
      (central S W g).card * (orbit S W h).card * (central S W g).card ≤
        2 * (ball S (30*W)).card
theorem central_pair (hs : ∀ g ∈ S, g⁻¹ ∈ S) (prod : Product S W)
    {t : ℕ} (ht : Threshold g t) {h : Perm V}
    (hh : h ∈ ball S W) (hf : K*t ≤ PolyDiam.fixed h) :
    (central S W g).card^2 * (ball S W).card ≤
      2 * (ball S (30*W)).card * (central S W h).card := by
  refine (Nat.mul_le_mul_left _ (orbit_size hs h)).trans ?_
  rw [show (central S W g).card^2 * ((orbit S W h).card * (central S W h).card) =
    ((central S W g).card * (orbit S W h).card * (central S W g).card) *
      (central S W h).card by ring]
  exact Nat.mul_le_mul_right _ (prod g t ht h hh hf)
theorem log_central_pair (H : Sparse S U W k b ρ) (prod : Product S W)
    {t : ℕ} (ht : Threshold g t) {h : Perm V}
    (hh : h ∈ ball S W) (hf : K*t ≤ PolyDiam.fixed h) :
    2*log (central S W g).card ≤ log (central S W h).card + ρ * log (ball S W).card + 1 := by
  have hB : (0:ℝ) < (ball S W).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem _ _⟩)
  have hC : (0:ℝ) < (central S W g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
  have hD : (0:ℝ) < (central S W h).card :=
    Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
  have h₁ : ((central S W g).card:ℝ)^2 * (ball S W).card ≤
      2 * ((ball S W).card:ℝ)^(1+ρ) * (central S W h).card := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.growth (by norm_num : (0:ℝ) ≤ 2)) hD.le)
    exact_mod_cast central_pair H.frame.symm prod ht hh hf
  have hx := log_le_log (by positivity) h₁
  rw [log_mul (by positivity) hB.ne',log_mul (by positivity) hD.ne',
    log_mul (by norm_num) (by positivity),log_pow,log_rpow hB] at hx
  push_cast at hx
  linarith only [hx,log_two_lt_d9]
theorem power_bands (H : Sparse S U W k b ρ) (h : Long S W g)
    {a : ℕ} (ha : 0 < a) (hu : a*(Fintype.card V)^K ≤ (Fintype.card V)^limit) :
    ∀ d ∈ bands (g^a), ((cyc (g^a) d).card:ℝ) ≤ (Fintype.card V:ℝ)^(1-tau) := by
  intro d hd
  obtain ⟨hd₁,hd₂,_⟩ := band_info hd
  have hD : a*d ≤ (Fintype.card V)^limit := (Nat.mul_le_mul_left a
    (hd₂.trans (le_self_pow₀ ((by decide : 1 ≤ 9).trans H.frame.nine_le)
    (Nat.ne_of_gt K_pos)))).trans hu
  have hc : (cyc (g^a) d).card ≤ PolyDiam.fixed (g^(a*d)) := by
    refine card_le_card ?_
    intro x hx
    rw [pow_mul]
    exact mem_filter.mpr ⟨mem_univ _,(period_fixed _ _ _).mpr ((mem_filter.mp hx).2.dvd)⟩
  apply le_trans (Nat.cast_le.mpr hc)
  by_contra! hlt
  exact H.few ⟨g^(a*d),ball_mono (by omega : W ≤ 30*W) (h.words _ hD),
    h.fresh _ (Nat.mul_pos ha hd₁) hD,hlt.le⟩
theorem next_central (H : Sparse S U W k b ρ) (prod : Product S W) (h : Long S W g)
    {a : ℕ} (ha : 0 < a) (hu : a*(Fintype.card V)^K ≤ (Fintype.card V)^limit) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (Fintype.card V)^K ∧
      2*log (central S W (g^a)).card ≤
      log (central S W (g^(a*q))).card + ρ * log (ball S W).card + 1 := by
  have hn : 0 < Fintype.card V := (by decide : 0 < 9).trans_le H.frame.nine_le
  obtain ⟨t,q,ht,hq,hup,hf⟩ := threshold_power hn
    (log_floor H.frame.logs H.frame.pos) (power_bands H h ha hu)
  have hw := h.words _ ((Nat.mul_le_mul_left _ hup).trans hu)
  rw [pow_mul] at hw
  refine ⟨q,hq,hup,?_⟩
  rw [pow_mul]
  exact log_central_pair H prod ht hw hf
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Real WordBall Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ} {ρ : ℝ} {g : Perm V}
theorem central_iterations (H : Sparse S U W k b ρ) (prod : Product S W) (h : Long S W g)
    (hrho : 0 ≤ ρ) (r : ℕ) {a : ℕ} (ha : 0 < a)
    (hu : a*(Fintype.card V)^(K*r) ≤ (Fintype.card V)^limit) :
    log (central S W (g^a)).card ≤
      (1/2:ℝ)^r * ((1+ρ) * log (ball S W).card) + (ρ*log (ball S W).card+1) := by
  induction r generalizing a with
  | zero =>
    have hC : (0:ℝ) < (central S W (g^a)).card :=
      Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
    have hB : (1:ℝ) ≤ (ball S W).card := by
      exact_mod_cast (show 1 ≤ (ball S W).card from card_pos.mpr ⟨1,one_mem _ _⟩)
    have hsub : central S W (g^a) ⊆ ball S (30*W) :=
      (filter_subset _ _).trans (ball_mono (by omega : 8*W ≤ 30*W))
    have hle := log_le_log hC ((Nat.cast_le.mpr (card_le_card hsub)).trans H.growth)
    rw [log_rpow (zero_lt_one.trans_le hB)] at hle
    rw [pow_zero,one_mul]
    exact le_add_of_le_of_nonneg hle (add_nonneg (mul_nonneg hrho (log_nonneg hB)) zero_le_one)
  | succ r ih =>
    have hn : 0 < Fintype.card V := (by decide : 0 < 9).trans_le H.frame.nine_le
    rw [Nat.mul_succ,add_comm (K*r),pow_add,← mul_assoc] at hu
    have hu' := (Nat.le_mul_of_pos_right _ (pow_pos hn _)).trans hu
    obtain ⟨q,hq,hup,he⟩ := next_central H prod h ha hu'
    have hc := ih (Nat.mul_pos ha hq)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hup)).trans hu)
    rw [pow_succ]
    linarith only [he,hc]
theorem central_scale {B : ℕ} (hl : 10^1000 ≤ log B) :
    (1/2:ℝ)^iterations * ((1+rho) * log B) + (rho*log B+1) ≤ zeta * log B := by
  unfold iterations rho zeta
  rw [show (1/2:ℝ)^3000 = ((1/2)^250)^12 from pow_mul _ 250 12]
  simp only [big370,big738,big740,big746,big1000] at hl ⊢
  norm_num at hl ⊢
  linarith only [hl]
theorem powers_of_product (H : Sparse S U W k powerBudget rho)
    (prod : Product S W) : ∃ g, Powers S W g := by
  obtain ⟨g,hg⟩ := long_word H
  have hn := H.frame.nine_le
  have hn' : 1 ≤ Fintype.card V := by omega
  refine ⟨g,?_,?_⟩
  · intro j hj
    exact hg.words j (hj.le.trans
      (Nat.pow_le_pow_right hn' (by unfold limit; omega : 2 ≤ limit)))
  intro j hj hj'
  have hu : j*(Fintype.card V)^(K*iterations) ≤ (Fintype.card V)^limit := by
    rw [limit,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (hj'.trans (le_self_pow₀ hn' (by decide)))
  have hl := (log_floor H.frame.logs H.frame.pos).trans
    (log_le_log (Nat.cast_pos.mpr hn') (Nat.cast_le.mpr (sparse_size H)))
  have hb : (0:ℝ) < (ball S W).card := Nat.cast_pos.mpr (hn'.trans (sparse_size H))
  have hc : (0:ℝ) < (central S W (g^j)).card :=
    Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
  rw [← log_le_log_iff hc (by positivity),log_rpow hb]
  exact (central_iterations H prod hg rho_pos.le iterations hj hu).trans (central_scale hl)
theorem lists_of_product (H : Sparse S U W k powerBudget rho)
    (prod : Product S W) : Lists S W := by
  obtain ⟨g,hg⟩ := powers_of_product H prod
  exact lists_of_powers H hg
def ProductStep (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k powerBudget rho → Product S W
theorem step_of_product {n₀ : ℕ} (h : ProductStep n₀) : ListStep powerBudget n₀ rho := by
  intro X _ _ S U W k hn hs
  exact lists_of_product hs (h S U W k hn hs)
end
end PolyDiam.Short
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
def bias (p : Prob V) (F : Perm V → ℝ) :=
  (Mean.law p).E F - (Mean.law (Prob.unif V)).E F
variable {X : Type} [Fintype X]
lemma through (p : Prob V) (F : Perm V → X → ℝ) :
    bias p (fun g => ∑ x, F g x) = ∑ x, bias p (fun g => F g x) := by
  simp only [bias,Mean.through,sum_sub_distrib]
lemma exchange (p : Prob V) (μ : Mean X) (F : Perm V → X → ℝ) :
    bias p (fun g => μ.E (F g)) = μ.E (fun x => bias p (fun g => F g x)) := by
  unfold bias
  rw [Mean.sub,Mean.swap,Mean.swap (Mean.law (Prob.unif V)) μ]
lemma bias_left (p : Prob V) (c : ℝ) (F : Perm V → ℝ) :
    bias p (fun g => c * F g) = c * bias p F := by
  simp only [bias,Mean.left,mul_sub]
lemma bias_right (p : Prob V) (c : ℝ) (F : Perm V → ℝ) :
    bias p (fun g => F g * c) = bias p F * c := by
  simp only [bias,Mean.right,sub_mul]
lemma bias_sq (p : Prob V) (F : Perm V → ℝ) :
    bias p F ^ 2 = bias p fun g => bias p fun g' => F g * F g' := by
  simp_rw [bias_left p, bias_right p (bias p F) F]
  rw [sq]
lemma bias_bound {F : Perm V → ℝ} (h : ∀ g, |F g| ≤ δ) : |bias p F| ≤ 2 * δ := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (p.abs_E_le F h) ((Prob.unif V).abs_E_le F h))
lemma change_bias {F G : Perm V → ℝ} (h : ∀ g, |F g - G g| ≤ δ) :
    |bias p F| ≤ |bias p G| + 2*δ := by
  have hh := bias_bound (p:=p) h
  rw [bias,Mean.sub,Mean.sub] at hh
  have he := sub_sub_sub_comm (Mean.law p |>.E F) (Mean.law (Prob.unif V) |>.E F)
      (Mean.law p |>.E G) (Mean.law (Prob.unif V) |>.E G)
  rw [← he] at hh
  change |bias p F - bias p G| ≤ _ at hh
  linarith only [hh,abs_sub_abs_le_abs_sub (bias p F) (bias p G)]
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
variable {Y : Type} [Fintype Y] [DecidableEq Y]
def discrepancy (p : Prob V) (obs : Perm V → Y) (a : Perm V → ℝ) (y : Y) :=
  bias p fun g => if obs g = y then a g else 0
def correlation (p : Prob V) (a : Perm V → Perm V → ℝ) (g g' : Perm V) :=
  (Mean.law p).E (fun h => a h g * a h g')
lemma collapse (z z' : Y) (a c : ℝ) :
    (∑ y, (if z = y then a else 0) * (if z' = y then c else 0)) =
      if z' = z then a*c else 0 := by
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,mul_ite,mul_zero]
  simp only [eq_comm (a:=z)]
theorem collision (p : Prob V) (obs : Perm V → Y) (a : Perm V → Perm V → ℝ) :
    (Mean.law p).E (fun h => ∑ y, discrepancy p obs (a h) y ^ 2) =
    bias p (fun g => bias p (fun g' =>
      if obs g' = obs g then correlation p a g g' else 0)) := by
  have hh (h) : ∑ y, discrepancy p obs (a h) y ^ 2 =
      bias p (fun g => bias p (fun g' => if obs g' = obs g then a h g * a h g' else 0)) := by
    simp only [discrepancy,bias_sq,← through,collapse]
  simp_rw [hh,← exchange]
  apply congrArg (bias p)
  funext g
  apply congrArg (bias p)
  funext g'
  split
  · rfl
  · rw [Mean.const]
lemma discrepancy_test (obs : Perm V → Y) (a F : Perm V → ℝ)
    (hb : ∀ g, |F g| ≤ 1)
    (hf : ∀ g g', obs g = obs g' → F g = F g') :
    |bias p (fun g => a g * F g)| ≤ ∑ y, |discrepancy p obs a y| := by
  have h (g : Perm V) : a g * F g =
      ∑ y, (if obs g = y then a g else 0) * F g := by simp [ite_mul]
  simp_rw [h]
  rw [through]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  by_cases he : ∃ g, obs g = y
  · obtain ⟨z,rfl⟩ := he
    have hh (g) : (if obs g = obs z then a g else 0) * F g =
        (if obs g = obs z then a g else 0) * F z := by
      split
      · rename_i he'; rw [hf _ _ he']
      · simp
    simp_rw [hh,bias_right,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb z)
  push Not at he
  simp only [discrepancy,he,↓reduceIte,zero_mul,le_refl]
theorem change_of_law (obs : Perm V → Y) (a F : Perm V → Perm V → ℝ)
    (hb : ∀ h g, |F h g| ≤ 1)
    (hf : ∀ h g g', obs g = obs g' → F h g = F h g')
    (hk : ∀ g, |bias p (fun g' => if obs g' = obs g then correlation p a g g' else 0)| ≤ ε) :
    ((Mean.law p).E fun h => bias p (fun g => a h g * F h g))^2 ≤
      (Fintype.card Y:ℝ) * (2*ε) := by
  let D := fun h => discrepancy p obs (a h)
  have hh (h) : (bias p (fun g => a h g * F h g))^2 ≤
      (Fintype.card Y:ℝ) * ∑ y, D h y ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (discrepancy_test obs _ _ (hb h) (hf h)) 2).trans ?_
    simpa [D] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1:ℝ)) (fun y => |D h y|)
  refine ((Mean.squares _ _).trans (Mean.mono _ hh)).trans ?_
  rw [Mean.left,collision]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bias_bound hk)) (Nat.cast_nonneg _)
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
def labels (R : Tuple V b) (g : Perm V) : Finset V := univ.image (onTuple b g R)
def leftGate (E U : Finset V) (h : Perm V) : ℝ := if U ⊆ E.image h then 1 else 0
def sampled (E : Finset V) (R : Tuple V b) (h g : Perm V) : ℝ :=
  ManyStep.gate (E.image h) (onTuple b g R)
omit [Fintype V] in
lemma labels_size (R : Tuple V b) (g : Perm V) : (labels R g).card = b := by
  rw [labels,card_image_of_injective _ (onTuple b g R).injective,card_univ,Fintype.card_fin]
omit [Fintype V] in
lemma as_gate (E : Finset V) (R : Tuple V b) (h g : Perm V) :
    sampled E R h g = leftGate E (labels R g) h := by
  simp [sampled,ManyStep.gate,leftGate,labels,image_subset_iff]
omit [Fintype V] in
lemma pair_gate (E U T : Finset V) (h : Perm V) :
    leftGate E U h * leftGate E T h = leftGate E (U ∪ T) h := by
  simp [leftGate,union_subset_iff,ite_and]
  split <;> simp_all
lemma cover_local (E U : Finset V) : LocalOn U (fun h => leftGate E U h⁻¹) := by
  intro g h heq
  have he (p : Perm V) : U ⊆ E.image (p⁻¹ : Perm V) ↔ ∀ x ∈ U, p x ∈ E := by
    constructor
    · intro h x hx
      obtain ⟨y,hy,hxy⟩ := mem_image.mp (h hx)
      rw [← hxy]
      simpa using hy
    intro h x hx
    exact mem_image.mpr ⟨p x,h x hx,p.symm_apply_apply _⟩
  have hh : (∀ x ∈ U, g x ∈ E) ↔ ∀ x ∈ U, h x ∈ E :=
    ⟨fun h' x hx => heq x hx ▸ h' x hx,fun h' x hx => (heq x hx).symm ▸ h' x hx⟩
  simp only [leftGate,he,hh]
lemma cover_unif (E : Finset V) (R : Tuple V b) (g : Perm V) :
    (Mean.law (Prob.unif V)).E (leftGate E (labels R g)) = rho b E := by
  have hh (h : Perm V) : leftGate E (labels R g) h =
      ManyStep.gate E (onTuple b h⁻¹ (onTuple b g R)) := by
    rw [← as_gate,sampled,Family.gate_image]
  simp_rw [show leftGate E (labels R g) = _ from funext hh]
  rw [← reverse_E (Prob.unif V) (fun h => ManyStep.gate E (onTuple b h (onTuple b g R)))]
  exact unif_gate E (onTuple b g R)
lemma cover_compare (h : Five.Close p k ε) (hn : k ≤ Fintype.card V)
    (E U : Finset V) (hu : U.card ≤ k) : |bias p (leftGate E U)| ≤ ε := by
  have hh := local_transfer (reverse_err h) hu hn _ (cover_local E U)
    (by intro g; unfold leftGate; split <;> simp)
  have ht (q : Prob V) :
      q.reverse.E (fun g => leftGate E U g⁻¹) = (Mean.law q).E (leftGate E U) := by
    change (Mean.law q.reverse).E _ = _
    rw [reverse_E]
    simp only [inv_inv]
  rw [ht] at hh
  unfold bias
  rw [← ht (Prob.unif V)]
  exact hh
lemma correlation_close (h : Five.Close p k ε) (hn : k ≤ Fintype.card V)
    (hb : 2*b ≤ k) (E : Finset V) (R : Tuple V b) (g g' : Perm V) :
    |correlation p (sampled E R) g g' - correlation (Prob.unif V) (sampled E R) g g'| ≤ ε := by
  simp only [correlation,as_gate,pair_gate]
  exact cover_compare h hn _ _ ((card_union_le _ _).trans (by rw [labels_size,labels_size]; omega))
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
lemma auxiliary (U : Finset V) (hb : b + U.card ≤ Fintype.card V) :
    ∃ D : Tuple V b, ∀ j, D j ∉ U := by
  have hh : Fintype.card (Fin b) ≤ Fintype.card ↥(Uᶜ : Finset V) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨f.trans (Function.Embedding.subtype _),fun j => mem_compl.mp (f j).property⟩
omit [Fintype V] in
lemma reroute {D : Tuple V b} (hd : ∀ j, D j ∉ U) (Y : Tuple V b) :
    ∃ a : Perm V, (∀ x ∈ U, a x = x) ∧ ∀ j, Y j ∉ U → a (D j) = Y j := by
  let I := {j // Y j ∉ U}
  let F : I → {x // x ∉ U} := fun j => ⟨D j.val,hd _⟩
  let G : I → {x // x ∉ U} := fun j => ⟨Y j.val,j.property⟩
  have hf : Function.Injective F :=
    fun _ _ e => Subtype.ext (D.injective (congrArg Subtype.val e))
  have hg : Function.Injective G :=
    fun _ _ e => Subtype.ext (Y.injective (congrArg Subtype.val e))
  obtain ⟨a,ha⟩ := Perm.exists_extending_pair F G hf hg
  refine ⟨Perm.ofSubtype a,fun x hx => Perm.ofSubtype_apply_of_not_mem a (not_not.mpr hx),?_⟩
  intro j hj
  rw [Perm.ofSubtype_apply_of_mem a (hd j)]
  exact congrArg Subtype.val (ha ⟨j,hj⟩)
def missing (E : Finset V) (R D : Tuple V b) (h : Perm V) :=
  (univ.filter (fun j => D j ∉ E.image h)).image R
def forced (U T : Finset V) (g : Perm V) : ℝ :=
  if ∀ x ∈ T, g x ∈ U then 1 else 0
omit [Fintype V] in
lemma reroute_mem (a h : Perm V) (E : Finset V) (x : V) :
    a x ∈ E.image (a*h : Perm V) ↔ x ∈ E.image h := by
  rw [mem_image,mem_image]
  simp only [Perm.mul_apply, a.injective.eq_iff]
lemma moved_gate (E : Finset V) (R D : Tuple V b) (h g a : Perm V)
    (ha : ∀ x ∈ U, a x = x) (ha' : ∀ j, g (R j) ∉ U → a (D j) = g (R j)) :
    leftGate E U (a*h) * sampled E R (a*h) g =
      leftGate E U h * forced U (missing E R D h) g := by
  have eq : U ⊆ E.image (a*h : Perm V) ↔ U ⊆ E.image h := by
    have he (x) (hx : x ∈ U) : x ∈ E.image (a*h : Perm V) ↔ x ∈ E.image h := by
      have h₀ := reroute_mem a h E x
      rwa [ha x hx] at h₀
    exact ⟨fun hs x hx => (he x hx).mp (hs hx),fun hs x hx => (he x hx).mpr (hs hx)⟩
  simp only [leftGate,eq]
  by_cases hx : U ⊆ E.image h
  · simp only [hx,↓reduceIte,one_mul,sampled,ManyStep.gate,forced]
    apply if_congr _ rfl rfl
    change (∀ j, g (R j) ∈ E.image (a*h : Perm V)) ↔ _
    constructor
    · intro he x hmem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      by_contra hu
      exact (mem_filter.mp hj).2 ((reroute_mem a h E _).mp (by rw [ha' _ hu]; exact he j))
    · intro he j
      by_cases hu : g (R j) ∈ U
      · exact eq.mpr hx hu
      rw [← ha' j hu,reroute_mem]
      exact by_contra fun hnot => hu (he _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j,hnot⟩)))
  simp only [hx,↓reduceIte,zero_mul]
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
def view (B : Finset V) (g : Perm V) : ↥B → V := fun x => g x
def required (B U T : Finset V) (g g' : Perm V) : ℝ :=
  if view B g' = view B g then forced U T g' else 0
lemma shift_left (a : Perm V) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E F = (Mean.law (Prob.unif V)).E (fun h => F (a*h)) :=
  by symm; exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl
lemma cover_rule (B E : Finset V) (R D : Tuple V b) (g g' : Perm V)
    (hd : ∀ j, D j ∉ labels R g) :
    (if view B g' = view B g then correlation (Prob.unif V) (sampled E R) g g' else 0) =
    (Mean.law (Prob.unif V)).E (fun h =>
      leftGate E (labels R g) h * required B (labels R g) (missing E R D h) g g') := by
  by_cases e : view B g' = view B g
  · obtain ⟨a,ha,ha'⟩ := reroute hd (onTuple b g' R)
    rw [if_pos e,correlation,shift_left a]
    apply Mean.congr
    intro h
    rw [required,if_pos e,as_gate E R _ g]
    exact moved_gate _ _ _ _ _ _ ha ha'
  simp only [e,↓reduceIte,required,mul_zero,Mean.const]
lemma private_rule (p : Prob V) (B E : Finset V) (R D : Tuple V b) (g : Perm V)
    (hd : ∀ j, D j ∉ labels R g)
    (ht : ∀ T, Disjoint B T → T.card ≤ b →
      |bias p (required B (labels R g) T g)| ≤ δ)
    (hf : ∀ j, R j ∉ B) :
    |bias p (fun g' => if view B g' = view B g then
      correlation (Prob.unif V) (sampled E R) g g' else 0)| ≤ rho b E * δ := by
  simp_rw [fun g' => cover_rule B E R D g g' hd]
  rw [exchange,← cover_unif E R g,← Mean.right]
  refine (Mean.abs_le _ _).trans (Mean.mono _ fun h => ?_)
  rw [bias_left,abs_mul]
  have hn : 0 ≤ leftGate E (labels R g) h := by unfold leftGate; split <;> norm_num
  rw [abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_left _ hn
  apply ht
  · apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact hf j hx
  · exact card_image_le.trans (by simpa only [card_univ,Fintype.card_fin] using
      (card_filter_le (univ : Finset (Fin b)) (fun j => D j ∉ E.image h)))
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
omit [Fintype V] [DecidableEq V] in
lemma view_eq (g g' : Perm V) (B : Finset V) :
    view B g' = view B g ↔ ∀ x ∈ B, g' x = g x :=
  ⟨fun h x hx => congrFun h ⟨x,hx⟩,fun h => funext fun x => h _ x.property⟩
lemma required_eq (g g' : Perm V) (B U T : Finset V) :
    required B U T g g' = if (∀ x ∈ B, g' x = g x) ∧ (∀ x ∈ T, g' x ∈ U) then 1 else 0 := by
  simp only [required,view_eq,forced,ite_and]
lemma req_local (B U T : Finset V) (g : Perm V) : LocalOn (B ∪ T) (required B U T g) := by
  intro h h' he
  have h₁ : (∀ x ∈ B, h x = g x) ↔ (∀ x ∈ B, h' x = g x) :=
    forall_congr' fun x => forall_congr' fun hx => by rw [he x (mem_union_left _ hx)]
  have h₂ : (∀ x ∈ T, h x ∈ U) ↔ (∀ x ∈ T, h' x ∈ U) :=
    forall_congr' fun x => forall_congr' fun hx => by rw [he x (mem_union_right _ hx)]
  simp only [required_eq,h₁,h₂]
lemma req_range (B U T : Finset V) (g h : Perm V) :
    required B U T g h ∈ Set.Icc (0:ℝ) 1 := by
  rw [required_eq]; split <;> simp
lemma req_of_nonzero {g h : Perm V} (hx : required B U T g h ≠ 0) :
    (∀ x ∈ B, h x = g x) ∧ ∀ x ∈ T, h x ∈ U := by
  rw [required_eq] at hx
  exact by_contra fun e => hx (if_neg e)
lemma req_mono {D : Finset V} (hs : D ⊆ T) (g h : Perm V) :
    required B U T g h ≤ required B U D g h := by
  by_cases he : required B U T g h = 0
  · rw [he]; exact (req_range _ _ _ _ _).1
  obtain ⟨h₁,h₂⟩ := req_of_nonzero he
  refine (req_range _ _ _ _ _).2.trans ?_
  rw [required_eq,if_pos (And.intro h₁ (fun y hy => h₂ _ (hs hy)))]
lemma req_precise (hp : Five.Close p k ε) (hkn : k ≤ Fintype.card V)
    (hm : B.card + T.card ≤ k) (g : Perm V) :
    |bias p (required B U T g)| ≤ ε := by
  apply local_transfer (err_of_close hp) ((card_union_le _ _).trans hm) hkn _ (req_local _ _ _ _)
  intro h
  exact (abs_of_nonneg (req_range _ _ _ _ _).1).trans_le (req_range _ _ _ _ _).2
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
lemma event_count (B U T : Finset V) (g : Perm V)
    (e : Fin m ≃ ↥(B ∪ T : Finset V)) :
    let x := e.toEmbedding.trans (Function.Embedding.subtype _)
    let S := univ.filter fun h => required B U T g h ≠ 0
    (S.image fun h => onTuple m h x).card ≤ U.card ^ T.card := by
  intro x S
  let enc (z : Tuple V m) (a : ↥T) := z (e.symm ⟨a.val,mem_union_right _ a.property⟩)
  have he (h : Perm V) (a : ↥T) : enc (onTuple m h x) a = h a.val := by
    change h (e (e.symm ⟨a.val,mem_union_right _ a.property⟩)).val = _
    rw [Equiv.apply_symm_apply]
  have hm : (Fintype.piFinset (fun _ : ↥T => U)).card = U.card ^ T.card := by
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe]
  rw [← hm]
  apply card_le_card_of_injOn enc
  · intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    refine Fintype.mem_piFinset.mpr fun a => ?_
    rw [he]
    exact (req_of_nonzero (mem_filter.mp hh).2).2 _ a.property
  intro z hz w hw eq
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
  obtain ⟨h',hh',rfl⟩ := mem_image.mp hw
  apply Function.Embedding.ext
  intro j
  change h (e j).val = h' (e j).val
  rcases mem_union.mp (e j).property with hB|hT
  · exact ((req_of_nonzero (mem_filter.mp hh).2).1 _ hB).trans
      ((req_of_nonzero (mem_filter.mp hh').2).1 _ hB).symm
  · exact (he _ ⟨_,hT⟩).symm.trans ((congrFun eq ⟨_,hT⟩).trans (he _ _))
theorem req_probability (hd : Disjoint B T) (U : Finset V) (g : Perm V) :
    (Mean.law (Prob.unif V)).E (required B U T g) ≤
    (U.card:ℝ)^T.card / (Fintype.card V).descFactorial (B.card+T.card) := by
  let m := (B ∪ T).card
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (B ∪ T))).symm
  let x : Tuple V m := e.toEmbedding.trans (Function.Embedding.subtype _)
  let S := univ.filter fun h => required B U T g h ≠ 0
  let Z := S.image fun h => onTuple m h x
  let F (z : Tuple V m) : ℝ := if z ∈ Z then 1 else 0
  have hZ : (Z.card:ℝ) ≤ (U.card:ℝ)^T.card := by
    exact_mod_cast event_count B U T g e
  have he (h : Perm V) : required B U T g h ≤ F (onTuple m h x) := by
    by_cases hh : required B U T g h = 0
    · rw [hh]; unfold F; split <;> norm_num
    have hm : onTuple m h x ∈ Z := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
    rw [show F (onTuple m h x) = 1 from if_pos hm]
    exact (req_range _ _ _ _ _).2
  refine (Mean.mono _ he).trans ?_
  rw [Mean.expectation,Prob.E_unif x F,← mul_sum,label_card,← card_union_of_disjoint hd,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [F,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] using hZ
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
lemma truncated (hp : Five.Close p k ε) (hkn : k ≤ Fintype.card V)
    (hm : B.card + t ≤ k) (hd : Disjoint B T) (g : Perm V)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hc : (U.card:ℝ)^t / (Fintype.card V).descFactorial (B.card+t) ≤ δ) :
    |bias p (required B U T g)| ≤ ε + δ := by
  rcases le_total T.card t with h|h
  · exact (req_precise hp hkn (by omega) _).trans (le_add_of_nonneg_right hδ)
  obtain ⟨D,hs,hD⟩ := exists_subset_card_eq h
  have h₁ : (Mean.law (Prob.unif V)).E (required B U D g) ≤ δ :=
    (req_probability (hd.mono_right hs) U g).trans (by rwa [hD])
  have h₂ := (abs_le.mp (req_precise (U:=U) (T:=D) (B:=B) hp hkn (by omega) g)).2
  unfold bias at h₂ ⊢
  have hv : ∀ q : Prob V, 0 ≤ (Mean.law q).E (required B U T g) :=
    fun _ => Mean.nonneg _ fun _ => (req_range _ _ _ _ _).1
  have hu : ∀ q : Prob V,
      (Mean.law q).E (required B U T g) ≤ (Mean.law q).E (required B U D g) :=
    fun _ => Mean.mono _ (req_mono hs _)
  exact abs_le.mpr ⟨by linarith only [hv p,hu (Prob.unif V),h₁,he],
    by linarith only [hv (Prob.unif V),hu p,h₁,h₂]⟩
theorem kernel_estimate (hp : Five.Close p k ε) (hkn : k ≤ Fintype.card V)
    (hb : 2*b ≤ k) (hm : B.card+t ≤ k) (hf : ∀ j, R j ∉ B)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hc : (b:ℝ)^t / (Fintype.card V).descFactorial (B.card+t) ≤ δ)
    (E : Finset V) (g : Perm V) :
    |bias p (fun g' => if view B g' = view B g then
      correlation p (sampled E R) g g' else 0)| ≤ rho b E * (ε+δ) + 2*ε := by
  obtain ⟨D,hD⟩ := auxiliary (labels R g) (b:=b) (by rw [labels_size]; omega)
  refine le_trans (change_bias (G:=fun g' => if view B g' = view B g then
    correlation (Prob.unif V) (sampled E R) g g' else 0) (δ:=ε) ?_) ?_
  · intro g'
    split
    · exact correlation_close hp hkn hb _ _ _ _
    · simpa only [sub_self,abs_zero] using he
  refine add_le_add_left (private_rule p B E R D g hD ?_ hf) _
  intro T hd _
  exact truncated hp hkn hm hd _ hδ he (by rw [labels_size]; exact hc)
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
variable {n d : ℕ}
lemma falling (x t : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (h : (t:ℝ) + w ≤ x) : w^t ≤ (x.descFactorial t : ℝ) := by
  have ht : t ≤ x := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hw,h])
  have hp : w ≤ ((x+1-t:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [h]
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial x t)
  rw [Nat.cast_pow] at hh
  exact (pow_le_pow_left₀ hw hp t).trans hh
lemma enough (hn : 0 < (n:ℝ)) (hl : 100000000 ≤ log n)
    {a c : ℝ} (ha : a + 1/1000 ≤ c) :
    2*(n:ℝ)^a ≤ (n:ℝ)^c := by
  have he : (2:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) := by
    rw [rpow_def_of_pos hn]
    exact le_trans (by linarith only [hl]) (add_one_le_exp _)
  have hm : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp hn)
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)^a)).trans ?_
  rw [← rpow_add hn,add_comm]
  exact rpow_le_rpow_of_exponent_le hm ha
omit [DecidableEq V] in
lemma cover_lower (hn : 1 ≤ (Fintype.card V:ℝ))
    (hl : 100000000 ≤ log (Fintype.card V)) (hb : 4*b ≤ k)
    (hk : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V)) (hkn : k ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ E.card) :
    (Fintype.card V:ℝ)^(-3*(k:ℝ)/20) ≤ rho b E := by
  let n := Fintype.card V
  have hp := zero_lt_one.trans_le hn
  have h₁ : (b:ℝ) ≤ (n:ℝ)^((4:ℝ)/10) :=
    (Nat.cast_le.mpr (show b ≤ k by omega)).trans
      (hk.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have h₂ : 2*(n:ℝ)^((4:ℝ)/10) ≤ E.card :=
    (enough hp hl (by norm_num : (4:ℝ)/10 + 1/1000 ≤ 49/100)).trans he
  have hu := falling E.card b (show 0 ≤ (n:ℝ)^((4:ℝ)/10) by positivity)
    (by linarith only [h₁,h₂])
  have h₃ : (n.descFactorial b : ℝ) ≤ (n:ℝ)^b := by exact_mod_cast Nat.descFactorial_le_pow n b
  have h₄ : 0 < (n.descFactorial b:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by change b ≤ Fintype.card V; omega))
  refine le_trans ?_ (div_le_div₀ (Nat.cast_nonneg _) hu h₄ h₃)
  rw [← rpow_mul_natCast hp.le, ← rpow_natCast (n:ℝ) b,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [show 4*(b:ℝ) ≤ k by exact_mod_cast hb]
def drop (n m k : ℕ) := (n:ℝ)^(-(m:ℝ)-(k:ℝ)/5)
lemma count_price (hn : 1 ≤ (n:ℝ)) (hl : 100000000 ≤ log n)
    (hb : b ≤ k) (hk : (k:ℝ) ≤ PolyDiam.gate n)
    (hm : m+t ≤ k) (ht : 22*k ≤ 100*t) :
    (b:ℝ)^t / n.descFactorial (m+t) ≤ drop n m k := by
  have hp := zero_lt_one.trans_le hn
  have h₁ : (m:ℝ)+t ≤ k := by exact_mod_cast hm
  have h₂ : (k:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000) :=
    hk.trans (rpow_le_rpow_of_exponent_le hn (by norm_num))
  have h₃ : 2*(n:ℝ)^((999:ℝ)/1000) ≤ n := by
    simpa only [rpow_one] using enough hp hl (by norm_num : (999:ℝ)/1000 + 1/1000 ≤ 1)
  have hu := falling n (m+t) (show 0 ≤ (n:ℝ)^((999:ℝ)/1000) by positivity)
    (by rw [Nat.cast_add]; linarith only [h₁,h₂,h₃])
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) b)
    ((Nat.cast_le.mpr hb).trans hk) t
  unfold PolyDiam.gate at hv
  refine (div_le_div₀ (by positivity) hv (by positivity) hu).trans ?_
  rw [← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le,← rpow_sub hp,Nat.cast_add]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [h₁,show 22*(k:ℝ) ≤ 100*t by exact_mod_cast ht,Nat.cast_nonneg (α:=ℝ) t]
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
variable {n : ℕ}
lemma combine_errors (hn : 1 ≤ (n:ℝ)) (hl : 100000000 ≤ log n)
    (hk : 1 ≤ k) (hm : m ≤ k)
    {r : ℝ} (hr : (n:ℝ)^(-3*(k:ℝ)/20) ≤ r) :
    (n:ℝ)^m * (2*(r*((n:ℝ)^(-100*(k:ℝ))+drop n m k) + 2*(n:ℝ)^(-100*(k:ℝ)))) ≤
      (r*(n:ℝ)^(-(k:ℝ)/50))^2 := by
  have hp := zero_lt_one.trans_le hn
  have hrp : 0 ≤ r := (rpow_pos_of_pos hp _).le.trans hr
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (n:ℝ)^(-100*(k:ℝ)) ≤ drop n m k := by
    apply rpow_le_rpow_of_exponent_le hn
    linarith only [hm',hk']
  have h₂ : (n:ℝ)^(-100*(k:ℝ)) ≤ r*drop n m k := by
    unfold drop
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hm',hk'])
  have h₃ : (8:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) := by
    rw [rpow_def_of_pos hp]
    exact le_trans (by linarith only [hl]) (add_one_le_exp _)
  have h₄ : 8*(n:ℝ)^m * drop n m k ≤ r*((n:ℝ)^(-(k:ℝ)/50))^2 := by
    unfold drop
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (n:ℝ)^m)) (by positivity))
      (le_trans ?_ (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))
    rw [← rpow_natCast (n:ℝ) m,← rpow_add hp,← rpow_add hp,← rpow_mul_natCast hp.le,
      ← rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    push_cast
    linarith only [hk']
  calc
    _ ≤ (n:ℝ)^m * (8*r*drop n m k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hrp]
    _ = r * (8*(n:ℝ)^m * drop n m k) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₄ hrp).trans_eq (by ring)
end
end PolyDiam.Switch
end
section
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ} {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}
theorem compare_test (hp : Precise p k) (hL : 100000000 ≤ log (Fintype.card V))
    (hk : 100000000 ≤ k) (hk' : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (he : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ E.card) :
    Deferred.TestBound p E (k/4) (k - k/4 + 4*(k/100000)) ((Fintype.card V:ℝ)^(-(k:ℝ)/50)) := by
  intro R B hm hf F hF hobs
  let n := Fintype.card V
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (Five.n_of_log _ hL))
  have hkn : k ≤ n := by
    exact Nat.cast_le (α:=ℝ) |>.mp (hk'.trans (rpow_le_self_of_one_le hn (by norm_num)))
  let t := 23*k/100
  have ht : 22*k ≤ 100*t := by unfold t; omega
  have ht' : B.card+t ≤ k := by unfold t; omega
  have hr := cover_lower hn hL (by omega : 4*(k/4) ≤ k) hk' hkn he
  have hc := count_price hn hL (by omega : k/4 ≤ k) hk' ht' ht
  have hb := change_of_law (view B) (sampled E R) F hF
    (fun h g g' heq => hobs _ _ _ (fun x hx => congrFun heq ⟨x,hx⟩))
    (kernel_estimate (hp k le_rfl) hkn (by omega) ht' hf
      (by unfold drop; positivity) (by positivity) hc E)
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hb
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (rho_nn _) (by positivity))).mp
  rw [sq_abs]
  simp only [bias,Mean.sub] at hb
  exact hb.trans (combine_errors hn hL (by omega : 1 ≤ k) (by omega) hr)
theorem verified : Deferred.Comparison 0 := by
  intro X _ _ p k E n _ hL hk hk' hp he
  have h : (100000000:ℝ) ≤ k := by
    have hh : log n ≤ log n^4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ log n by linarith only [hL])
        (by decide : 1 ≤ 4)
    exact hL.trans (hh.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)))
  intro R B hm hf F hF hobs
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (Five.n_of_log _ hL))
  exact (compare_test hp hL (by exact_mod_cast h) hk' he R B hm hf F hF hobs).trans
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn (by linarith only [h])) (rho_nn _))
end
end PolyDiam.Switch
end
end
section
namespace PolyDiam
open Real Equiv WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Deferred
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}
theorem sparse_step {n₀ n₁ b : ℕ} {ρ : ℝ} (hρ : ρ ≤ (1:ℝ)/1000)
    (hl : ListStep b n₀ ρ) (hc : Comparison n₁) :
    ∃ d : ℕ, SparseStep b (2*Deferred.copies) d ρ := by
  refine ⟨max n₀ (max n₁ ⌈exp (100000/tau)⌉₊),?_⟩
  intro X _ _ S U W k hn h
  obtain ⟨hn₀,h'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,h''⟩ := max_le_iff.mp h'
  have hp : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.frame.nine_le)
  have hL : 100000 ≤ tau*log (Fintype.card X) := by
    rw [mul_comm,← div_le_iff₀ (by norm_num [tau] : 0 < tau)]
    exact (le_log_iff_exp_le hp).mpr (Nat.ceil_le.mp h'')
  obtain ⟨A,E,ha,ha',he,hy⟩ := hl S U W k hn₀ h
  obtain ⟨p,hw,hp⟩ := h.precision
  have hu : 0 < ((ball S W).card:ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨_,one_mem S W⟩)
  have : Nonempty ↥A := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe]
    exact (Nat.cast_pos (α:=ℝ)).mp ((rpow_pos_of_pos hu _).trans_le ha'))
  exact longer h hρ hL ha ha' hy he hp hw
    (hc p k E hn₁ h.frame.large h.lower h.upper hp he)
end
end PolyDiam
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {m t : ℕ}
def retained (h : Perm V) (t m : ℕ) : Finset V :=
  univ.filter fun x => m ≤ period h x ∧ (cyc h (period h x)).card ≤ t
def segment (h : Perm V) (m : ℕ) (x : V) :=
  (range m).image fun j => (h^j) x
def agree (a b : Perm V) :=
  univ.filter fun x => a x = b x
theorem segment_card {x : V} (hx : m ≤ period h x) : (segment h m x).card = m := by
  have he (a b : ℕ) (ha : a < m) (hb : b < m) (hh : (h^a) x = (h^b) x) : b ≤ a := by
    by_contra! e
    have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt e) (diff_period h e.le hh)
    omega
  refine (card_image_iff.mpr ?_).trans (card_range m)
  intro a ha b hb hh
  exact Nat.le_antisymm (he b a (mem_range.mp hb) (mem_range.mp ha) hh.symm)
    (he a b (mem_range.mp ha) (mem_range.mp hb) hh)
omit [Fintype V] [DecidableEq V] in
theorem commute_shift {a b : Perm V} (ha : a*h = h*a) (hb : b*h = h*b) (j : ℕ) (x : V) :
    a ((h^j) x) = b ((h^j) x) ↔ a x = b x := by
  have ca : Commute a h := ha
  have cb : Commute b h := hb
  rw [← Perm.mul_apply,← Perm.mul_apply,(ca.pow_right j).eq,(cb.pow_right j).eq,
    Perm.mul_apply,Perm.mul_apply,Equiv.apply_eq_iff_eq]
omit [Fintype V] in
theorem segment_inter {x y : V} (hxy : ¬Disjoint (segment h m x) (segment h m y)) :
    (∃ i < m, (h^i) x = y) ∨ (∃ i < m, (h^i) y = x) := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,he⟩ := mem_image.mp hz'
  rcases le_total j i with hij|hij
  · left
    refine ⟨i-j,(Nat.sub_le ..).trans_lt (mem_range.mp hi),(h^j).injective ?_⟩
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hij,he]
  · right
    refine ⟨j-i,(Nat.sub_le ..).trans_lt (mem_range.mp hj),(h^i).injective ?_⟩
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hij,he]
structure Bins (h : Perm V) (t m : ℕ) where
  centres : Finset V
  pick : V → V
  sub : centres ⊆ retained h t m
  packed : (centres : Set V).PairwiseDisjoint (segment h m)
  assigned : ∀ x ∈ retained h t m,
    pick x ∈ centres ∧ ¬Disjoint (segment h m x) (segment h m (pick x))
theorem make_bins (h : Perm V) (t m : ℕ) (hm : 1 ≤ m) : Nonempty (Bins h t m) := by
  classical
  let X := retained h t m
  let M := X.powerset.filter fun C : Finset V => (C : Set V).PairwiseDisjoint (segment h m)
  have hM : M.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image M Finset.card hM
  obtain ⟨hc,hdis⟩ := mem_filter.mp hC
  have hs := mem_powerset.mp hc
  have H (x : V) : ∃ y, x ∈ X → y ∈ C ∧ ¬Disjoint (segment h m x) (segment h m y) := by
    by_cases hx : x ∈ X
    swap
    · exact ⟨x,fun hx' => False.elim (hx hx')⟩
    by_contra! hno
    have hne : x ∉ C := by
      intro he
      have hd := (hno x).2 he
      have hx' := mem_image_of_mem (fun j => (h^j) x) (mem_range.mpr hm)
      exact disjoint_left.mp hd hx' hx'
    have hsub : insert x C ∈ M := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),?_⟩
      intro a ha₀ b hb₀ he
      rcases mem_insert.mp ha₀ with rfl|ha <;> rcases mem_insert.mp hb₀ with rfl|hb
      · exact False.elim (he rfl)
      · exact (hno _).2 hb
      · exact ((hno _).2 ha).symm
      · exact hdis ha hb he
    have hn := hmax _ hsub
    rw [card_insert_of_notMem hne] at hn
    omega
  choose f hf using H
  exact ⟨⟨C,f,hs,hdis,hf⟩⟩
namespace Bins
variable (B : Bins h t m)
def box (y : V) := (retained h t m).filter fun x => B.pick x = y
theorem in_box {x : V} (hx : x ∈ retained h t m) : x ∈ B.box (B.pick x) :=
  mem_filter.mpr ⟨hx,rfl⟩
theorem box_card (y : V) : (B.box y).card ≤ 2*m := by
  have hs : B.box y ⊆ segment h m y ∪ (range m).image (fun j => (h^j)⁻¹ y) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hxy := (B.assigned x hx).2
    rw [he] at hxy
    rcases segment_inter hxy with ⟨i,hi,he'⟩|⟨i,hi,he'⟩
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,
        (h^i).symm_apply_eq.mpr he'.symm⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,he'⟩)
  refine ((card_le_card hs).trans (card_union_le _ _)).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans_eq (card_range _))
    (card_image_le.trans_eq (card_range _))
theorem centre_agree {a b : Perm V} (ha : a*h = h*a) (hb : b*h = h*b)
    {x : V} (hx : x ∈ retained h t m) :
    a (B.pick x) = b (B.pick x) ↔ a x = b x := by
  rcases segment_inter (B.assigned x hx).2 with ⟨i,_,he⟩|⟨i,_,he⟩
  · rw [← he,commute_shift ha hb]
  · exact ((commute_shift ha hb i (B.pick x)).symm.trans
      (show a ((h^i) (B.pick x)) = b ((h^i) (B.pick x)) ↔ a x = b x by rw [he]))
theorem extend {a b : Perm V} (ha : a*h = h*a) (hb : b*h = h*b)
    {x y : V} (hx : x ∈ retained h t m) (hy : y ∈ retained h t m)
    (e : B.pick x = B.pick y) (he : a x = b x) : a y = b y :=
  (B.centre_agree ha hb hy).mp (by rw [← e]; exact (B.centre_agree ha hb hx).mpr he)
theorem total_segments {D : Finset V} (hd : D ⊆ B.centres) :
    (D.biUnion (segment h m)).card = D.card*m := by
  have hs : (D : Set V).PairwiseDisjoint (segment h m) :=
    fun _ hx _ hy hne => B.packed (hd hx) (hd hy) hne
  rw [card_biUnion hs]
  refine (sum_congr rfl (fun x hx => segment_card (h := h)
    ((mem_filter.mp (B.sub (hd hx))).2.1))).trans ?_
  rw [sum_const,smul_eq_mul]
theorem centre_count : B.centres.card*m ≤ Fintype.card V := by
  rw [← B.total_segments Subset.rfl]
  exact card_le_univ _
theorem agree_count {a b : Perm V} (ha : a*h = h*a) (hb : b*h = h*b) :
    (B.centres.filter fun x => a x = b x).card*m ≤ (agree a b).card := by
  rw [← B.total_segments (filter_subset _ _)]
  refine card_le_card ?_
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_univ _,(commute_shift ha hb _ _).mpr (mem_filter.mp hx).2⟩
end Bins
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short.Graph
open Finset
variable {X : Type} [DecidableEq X] {Y : Type} {s : ℕ}
structure Walk (Adj : X → X → Prop) (B : Finset X) (p : ℕ → X) (d : ℕ) : Prop where
  mem : ∀ i < d, p i ∈ B
  inj : ∀ i < d, ∀ j < d, p i = p j → i = j
  linked : ∀ i, i+1 < d → Adj (p i) (p (i+1))
def seen (U : Finset X) (p : ℕ → X) (d : ℕ) := U ∪ (range d).image p
theorem mem_seen {U : Finset X} {p : ℕ → X} {d : ℕ} {x : X} :
    x ∈ seen U p d ↔ x ∈ U ∨ ∃ j < d, p j = x := by simp [seen,mem_image]
structure Stack (Adj : X → X → Prop) (B : Finset X) (s : ℕ)
    (U : Finset X) (p : ℕ → X) (d : ℕ) : Prop extends Walk Adj B p d where
  sub : U ⊆ B
  bound : U.card ≤ s
  fresh : ∀ i < d, p i ∉ U
  closed : ∀ x ∈ U, ∀ y ∈ B, Adj x y → y ∈ seen U p d
variable {Adj : X → X → Prop} {B U : Finset X} {p : ℕ → X} {d : ℕ}
theorem Stack.push (H : Stack Adj B s U p d) {y : X} (hy : y ∈ B) (hf : y ∉ seen U p d)
    (he : ∀ i, i+1=d → Adj (p i) y) :
    Stack Adj B s U (Function.update p d y) (d+1) := by
  let q := Function.update p d y
  have h₁ (i) (hi : i < d) : q i = p i := Function.update_of_ne hi.ne _ _
  have h₂ : q d = y := Function.update_self _ _ _
  have h₃ (i) (hi : i < d) : p i ≠ y := fun h =>
    hf (mem_seen.mpr (.inr ⟨i,hi,h⟩))
  change Stack Adj B s U q (d+1)
  refine ⟨⟨?_,?_,?_⟩,H.sub,H.bound,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
    · rw [h₁ i e]
      exact H.mem i e
    · rwa [h₂]
  · intro i hi j hj e
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ei|rfl <;>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ej|rfl
    · rw [h₁ _ ei,h₁ _ ej] at e
      exact H.inj _ ei _ ej e
    · rw [h₁ _ ei,h₂] at e
      exact False.elim (h₃ _ ei e)
    · rw [h₁ _ ej,h₂] at e
      exact False.elim (h₃ _ ej e.symm)
    · rfl
  · intro i hi
    rw [h₁ i (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
    · rw [h₁ _ e]
      exact H.linked i e
    · rw [e,h₂]
      exact he i e
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
    · rw [h₁ i e]
      exact H.fresh _ e
    rw [e,h₂]
    exact fun h => hf (mem_seen.mpr (.inl h))
  intro x hx z hz e
  apply mem_seen.mpr
  rcases mem_seen.mp (H.closed x hx z hz e) with h|⟨i,hi,rfl⟩
  · exact .inl h
  exact .inr ⟨i,by omega,h₁ i hi⟩
theorem Stack.pop (H : Stack Adj B s U p (d+1)) (hu : U.card < s)
    (he : ∀ y ∈ B, Adj (p d) y → y ∈ seen U p (d+1)) :
    Stack Adj B s (insert (p d) U) p d := by
  have hsub : seen U p (d+1) ⊆ seen (insert (p d) U) p d := by
    intro x hx
    apply mem_seen.mpr
    rcases mem_seen.mp hx with h|⟨i,hi,rfl⟩
    · exact .inl (mem_insert_of_mem h)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
    · exact .inr ⟨i,e,rfl⟩
    · exact .inl (mem_insert_self ..)
  refine ⟨⟨fun i hi => H.mem i (by omega),fun i hi j hj => H.inj i (by omega) j (by omega),
    fun i hi => H.linked i (by omega)⟩,insert_subset (H.mem d (by omega)) H.sub,?_,?_,?_⟩
  · exact (card_insert_le _ _).trans hu
  · intro i hi h
    rcases mem_insert.mp h with e|e
    · exact hi.ne (H.inj i (by omega) d (by omega) e)
    · exact H.fresh i (by omega) e
  intro x hx y hy e
  apply hsub
  rcases mem_insert.mp hx with rfl|h
  · exact he y hy e
  exact H.closed x h y hy e
theorem blocked (hs : 0 < s) (hb : s < B.card)
    (hn : ¬ ∃ p, Walk Adj B p (s+1)) :
    ∃ U p d, Stack Adj B s U p d ∧ U.card = s ∧ d ≤ s := by
  classical
  have hd {U p d} (H : Stack Adj B s U p d) : d ≤ s := by
    by_contra! h
    exact hn ⟨p,fun i hi => H.mem i (hi.trans_le h),
      fun i hi j hj => H.inj i (hi.trans_le h) j (hj.trans_le h),
      fun i hi => H.linked i (hi.trans_le h)⟩
  let A := (range (3*s+1)).filter fun c =>
    ∃ U p d, Stack Adj B s U p d ∧ 2*U.card + d = c
  have hm {U p d} (H : Stack Adj B s U p d) : 2*U.card+d ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (by have := hd H; have := H.bound; omega),U,p,d,H,rfl⟩
  obtain ⟨y,_⟩ := card_pos.mp (hs.trans hb)
  have he : Stack Adj B s ∅ (fun _ => y) 0 :=
    ⟨⟨by simp,by simp,by simp⟩,empty_subset _,by simp,by simp,by simp⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image A id ⟨_,hm he⟩
  obtain ⟨U,p,d,H,rfl⟩ := (mem_filter.mp hc).2
  refine ⟨U,p,d,H,?_,hd H⟩
  apply le_antisymm H.bound
  by_contra! hu
  cases d with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B \ U).card by
      rw [card_sdiff_of_subset H.sub]; omega)
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hst := H.push hx (by simpa [seen] using hx') (by simp)
    have h := hmax _ (hm hst)
    simp at h
  | succ d =>
    by_cases he : ∃ x ∈ B, Adj (p d) x ∧ x ∉ seen U p (d+1)
    · obtain ⟨x,hx,ha,hx'⟩ := he
      have hst := H.push hx hx' (by intro i hi; rwa [Nat.succ.inj hi])
      have h := hmax _ (hm hst)
      simp at h
    push Not at he
    have h := hmax _ (hm (H.pop hu he))
    simp only [id_eq,card_insert_of_notMem (H.fresh d (by omega))] at h
    omega
end PolyDiam.Short.Graph
end
section
namespace PolyDiam.Short.Graph
open Finset
variable {X Y : Type} [DecidableEq X] {s : ℕ} {E : Finset Y} {B : Finset X} {u v : Y → X}
def inside (E : Finset Y) (u v : Y → X) (B : Finset X) :=
  E.filter fun y => u y ∈ B ∧ v y ∈ B
def Joins (u v : Y → X) (y : Y) (a b : X) :=
  (u y = a ∧ v y = b) ∨ (u y = b ∧ v y = a)
def adjacent (E : Finset Y) (u v : Y → X) (a b : X) :=
  ∃ y ∈ E, Joins u v y a b
theorem dense (hcover : ∀ e ∈ E, u e ∈ B ∧ v e ∈ B)
    (hd : 4*s + 4*B.card ≤ E.card)
    (hs : ∀ D ⊆ B, D.card ≤ 2*s → (inside E u v D).card < 4*s) :
    ∃ D ⊆ B, s < D.card ∧ ∀ U ⊆ D,
      (inside E u v (D \ U)).card + 4*U.card ≤ (inside E u v D).card := by
  let f (D : Finset X) := (inside E u v D).card + 4*(B.card - D.card)
  obtain ⟨D,hD,hm⟩ := exists_max_image B.powerset f ⟨B,mem_powerset.mpr Subset.rfl⟩
  have hdb := mem_powerset.mp hD
  refine ⟨D,hdb,?_,?_⟩
  · have h := hm B (mem_powerset.mpr Subset.rfl)
    unfold f at h
    have he : inside E u v B = E := filter_eq_self.mpr hcover
    rw [he] at h
    by_contra! hsmall
    have ht := hs D hdb (by omega)
    omega
  intro U hu
  have hm' := hm (D \ U) (mem_powerset.mpr (sdiff_subset.trans hdb))
  unfold f at hm'
  rw [card_sdiff_of_subset hu] at hm'
  have := card_le_card hu
  have := card_le_card hdb
  omega
theorem walk_exists (hcover : ∀ e ∈ E, u e ∈ B ∧ v e ∈ B)
    (hd : 4*s + 4*B.card ≤ E.card) (hp : 0 < s)
    (hs : ∀ D ⊆ B, D.card ≤ 2*s → (inside E u v D).card < 4*s) :
    ∃ p, Walk (adjacent E u v) B p (s+1) := by
  classical
  obtain ⟨D,hD,hb,hm⟩ := dense hcover hd hs
  suffices hex : ∃ p, Walk (adjacent E u v) D p (s+1) by
    obtain ⟨p,hp⟩ := hex
    exact ⟨p,fun i hi => hD (hp.mem i hi),hp.inj,hp.linked⟩
  by_contra hno
  obtain ⟨U,p,d,H,hu,hds⟩ := blocked hp hb hno
  have hseen : seen U p d ⊆ D := by
    intro x hx
    rcases mem_seen.mp hx with h|⟨i,hi,rfl⟩
    · exact H.sub h
    exact H.mem i hi
  have hn : (seen U p d).card ≤ 2*s := by
    refine (card_union_le _ _).trans ?_
    have hh : ((range d).image p).card ≤ d := card_image_le.trans_eq (card_range _)
    omega
  have hinside : inside E u v D ⊆
      inside E u v (D \ U) ∪ inside E u v (seen U p d) := by
    intro e he
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp he
    by_cases hx : u e ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨he,mem_seen.mpr (.inl hx),
        H.closed _ hx _ h₂ ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩)
    by_cases hy : v e ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨he,
        H.closed _ hy _ h₁ ⟨e,he,.inr ⟨rfl,rfl⟩⟩,mem_seen.mpr (.inl hy)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨h₁,hx⟩,mem_sdiff.mpr ⟨h₂,hy⟩⟩)
  have he := (hm U H.sub).trans ((card_le_card hinside).trans (card_union_le _ _))
  exact (hs _ (hseen.trans hD) hn).not_ge (by simpa only [hu] using Nat.le_of_add_le_add_left he)
omit [DecidableEq X] in
theorem walk_edges {p : ℕ → X} (h : Walk (adjacent E u v) B p (s+1)) :
    ∃ e : Fin s → Y, Function.Injective e ∧
      ∀ i : Fin s, e i ∈ E ∧ Joins u v (e i) (p i.val) (p (i.val+1)) := by
  have h' (i : Fin s) : ∃ z ∈ E, Joins u v z (p i.val) (p (i.val+1)) :=
    h.linked _ (Nat.succ_lt_succ i.isLt)
  choose e he hf using h'
  refine ⟨e,?_,fun i => ⟨he i,hf i⟩⟩
  intro i j hij
  have hj := hf j
  rw [← hij] at hj
  have hi := i.isLt
  have hj' := j.isLt
  apply Fin.ext
  rcases hf i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hj with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    have hx := h.inj _ (by omega) _ (by omega) (h₁.symm.trans h₃) <;>
    have hy := h.inj _ (by omega) _ (by omega) (h₂.symm.trans h₄) <;> omega
variable {Z : Type} [DecidableEq Z]
def front (x y : Z) (d : Bool) := if d then x else y
def back (x y : Z) (d : Bool) := if d then y else x
structure Route (E : Finset Y) (x y : Y → Z) (e : Fin s → Y) (d : Fin s → Bool) : Prop where
  injective : Function.Injective e
  edges : ∀ i, e i ∈ E
  turn : ∀ i j : Fin s, i.val+1 = j.val → d j = !(d i)
  matchBox : ∀ i j : Fin s, i.val+1 = j.val →
    back (x (e i)) (y (e i)) (d i) = front (x (e j)) (y (e j)) (d j)
theorem route {x y : Y → Z} {C : Finset (Z ⊕ Z)}
    (hcover : ∀ e ∈ E, Sum.inl (x e) ∈ C ∧ Sum.inr (y e) ∈ C)
    (hd : 4*s + 4*C.card ≤ E.card) (hp : 0 < s)
    (hs : ∀ D ⊆ C, D.card ≤ 2*s →
      (inside E (fun e => Sum.inl (x e)) (fun e => Sum.inr (y e)) D).card < 4*s) :
    ∃ (e : Fin s → Y) (d : Fin s → Bool), Route E x y e d := by
  obtain ⟨p,hp'⟩ := walk_exists (u := fun e => Sum.inl (x e)) (v := fun e => Sum.inr (y e))
    hcover hd hp hs
  obtain ⟨e,he,hj⟩ := walk_edges hp'
  have hd' (i : Fin s) : ∃ d : Bool,
      p i.val = (if d then Sum.inl (x (e i)) else Sum.inr (y (e i))) ∧
      p (i.val+1) = (if d then Sum.inr (y (e i)) else Sum.inl (x (e i))) := by
    rcases (hj i).2 with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨true,hx.symm,hy.symm⟩
    · exact ⟨false,hy.symm,hx.symm⟩
  choose d hf hb using hd'
  refine ⟨e,d,he,fun i => (hj i).1,?_,?_⟩ <;> intro i j h
  all_goals
    have hr := hb i
    rw [h,hf j] at hr
    cases hi : d i <;> cases hj : d j <;> simp_all only [back,front,
      Bool.false_eq_true,↓reduceIte,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Bool.not_false,
      Bool.not_true]
end PolyDiam.Short.Graph
end
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
structure Dist (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ u, 0 ≤ w u
  total : ∑ u, w u = 1
namespace Dist
variable {Ω : Type} [Fintype Ω] (p : Dist Ω)
def avg (f : Ω → ℝ) := ∑ u, p.w u * f u
def mass (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ u, if P u then p.w u else 0
theorem mono {f g : Ω → ℝ} (h : ∀ u, f u ≤ g u) : p.avg f ≤ p.avg g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.nn u)
theorem const (a : ℝ) : p.avg (fun _ => a) = a := by rw [avg,← sum_mul,p.total,one_mul]
theorem add (f g : Ω → ℝ) : p.avg (fun u => f u + g u) = p.avg f + p.avg g := by
  simp only [avg,mul_add,sum_add_distrib]
theorem scale (a : ℝ) (f : Ω → ℝ) : p.avg (fun u => a*f u) = a*p.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..
theorem exchange {I : Type} (A : Finset I) (f : Ω → I → ℝ) :
    p.avg (fun u => ∑ i ∈ A, f u i) = ∑ i ∈ A, p.avg (fun u => f u i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
theorem ind (P : Ω → Prop) [DecidablePred P] :
    p.avg (fun u => if P u then 1 else 0) = p.mass P := by
  unfold avg mass
  refine sum_congr rfl fun u _ => ?_
  by_cases h : P u <;> simp [h]
theorem nonneg (P : Ω → Prop) : 0 ≤ p.mass P := by
  unfold mass
  exact sum_nonneg fun u _ => by split <;> first | exact p.nn _ | exact le_rfl
theorem bound {P Q : Ω → Prop} (h : ∀ u, P u → Q u) : p.mass P ≤ p.mass Q := by
  unfold mass
  refine sum_le_sum fun u _ => ?_
  by_cases h₁ : P u
  · simp [h₁,h u h₁]
  by_cases h₂ : Q u <;> simp [h₁,h₂,p.nn u]
theorem zero {P : Ω → Prop} (h : ∀ u, ¬P u) : p.mass P = 0 := by simp [mass,h]
theorem fail (P : Ω → Prop) : p.mass (fun u => ¬P u) + p.mass P = 1 := by
  unfold mass
  rw [← sum_add_distrib,← p.total]
  exact sum_congr rfl fun u _ => by by_cases h : P u <;> simp [h]
theorem union {P Q R : Ω → Prop} (h : ∀ u, P u → Q u ∨ R u) :
    p.mass P ≤ p.mass Q + p.mass R := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hn := p.nn u
  have he := h u
  split_ifs <;> first | linarith only [hn] | tauto
theorem upper (P : Ω → Prop) : p.mass P ≤ 1 := by
  linarith only [p.fail P,p.nonneg (fun u => ¬P u)]
theorem markov {f : Ω → ℝ} {P : Ω → Prop} {a : ℝ}
    (hn : ∀ u, 0 ≤ f u) (hh : ∀ u, P u → a ≤ f u) : a*p.mass P ≤ p.avg f := by
  classical
  rw [← p.ind P,← scale]
  apply p.mono
  intro u
  split
  next h => simpa using hh _ h
  next => simpa using hn u
theorem cover {I : Type} {P : Ω → Prop} (A : Finset I) (f : I → Ω → Prop)
    (hc : ∀ u, P u → ∃ i ∈ A, f i u) :
    p.mass P ≤ ∑ i ∈ A, p.mass (f i) := by
  classical
  simp_rw [← p.ind]
  rw [← p.exchange A (fun u i => if f i u then 1 else 0)]
  apply p.mono
  intro u
  split
  next h =>
    obtain ⟨i,hi,he⟩ := hc u h
    rw [sum_boole]
    exact_mod_cast (show 1 ≤ (A.filter fun i => f i u).card from
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩)
  next => exact sum_nonneg fun _ _ => by split <;> norm_num
theorem cover_bound {I : Type} {P : Ω → Prop} (A : Finset I) (f : I → Ω → Prop)
    (hc : ∀ u, P u → ∃ i ∈ A, f i u) {e : ℝ} (hh : ∀ i ∈ A, p.mass (f i) ≤ e) :
    p.mass P ≤ A.card*e :=
  (p.cover A f hc).trans ((sum_le_card_nsmul _ _ e hh).trans_eq (nsmul_eq_mul ..))
theorem count {I : Type} (A : Finset I) (f : Ω → I → Prop) [∀ u, DecidablePred (f u)] :
    p.avg (fun u => ((A.filter (f u)).card:ℝ)) = ∑ i ∈ A, p.mass (fun u => f u i) := by
  simp_rw [← sum_boole,← p.ind]
  exact p.exchange A (fun u i => if f u i then 1 else 0)
theorem coded {T C : Type} [Fintype C] {P : Ω → Prop} (u : T → Ω) (name : T → C)
    (h : ∀ g, P g → ∃ t, u t = g) {ε : ℝ} (he : 0 ≤ ε)
    (hname : ∀ t, p.mass (fun g => ∃ z, u z = g ∧ name z = name t) ≤ ε) :
    p.mass P ≤ (Fintype.card C:ℝ)*ε := by
  rw [← card_univ]
  refine p.cover_bound univ (fun c g => ∃ z, u z = g ∧ name z = c) ?_ ?_
  · intro g hg
    obtain ⟨t,rfl⟩ := h g hg
    exact ⟨_,mem_univ _,t,rfl,rfl⟩
  · intro c _
    by_cases h' : ∃ t, name t = c
    · obtain ⟨t,rfl⟩ := h'
      exact hname t
    rw [p.zero (by rintro g ⟨z,_,e⟩; exact h' ⟨z,e⟩)]
    exact he
theorem large {D : Type} [Fintype D] (f : Ω → D → Prop) [∀ u, DecidablePred (f u)]
    (h : ∀ d, (1:ℝ)/2 ≤ p.mass (fun u => f u d)) :
    ∃ u, p.w u ≠ 0 ∧ Fintype.card D ≤ 2*(univ.filter (f u)).card := by
  have h₁ : Fintype.card D * (1/2:ℝ) ≤
      p.avg (fun u => ((univ.filter (f u)).card:ℝ)) := by
    rw [p.count]
    simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s := univ) fun d _ => h d
  obtain ⟨z,hz⟩ : ∃ z, 0 < p.w z := by
    by_contra! h'
    have hn := sum_nonpos (s := univ) fun u _ => h' u
    rw [p.total] at hn
    norm_num at hn
  by_contra! hall
  have hl (u) (hu : p.w u ≠ 0) :
      p.w u * ((univ.filter (f u)).card:ℝ) < p.w u * ((Fintype.card D:ℝ)*(1/2)) := by
    apply mul_lt_mul_of_pos_left _ (lt_of_le_of_ne (p.nn _) (Ne.symm hu))
    have ht : 2*((univ.filter (f u)).card:ℝ) < Fintype.card D := by exact_mod_cast hall u hu
    linarith
  apply h₁.not_gt
  refine lt_of_lt_of_eq ?_ (p.const _)
  refine sum_lt_sum (fun u _ => ?_) ⟨z,mem_univ _,hl z hz.ne'⟩
  by_cases he : p.w u = 0
  · simp [he]
  exact (hl u he).le
end Dist
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv LowDegree Law
noncomputable section
variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {p : Dist Ω} {G H : Ω → Perm V} {k : ℕ} {a : ℝ}
def Spread (p : Dist Ω) (G : Ω → Perm V) (k : ℕ) (a : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k →
    ∀ x y : I → V, Function.Injective x →
    p.mass (fun g => ∀ i, G g (x i) = y i) ≤ a^(Fintype.card I)
structure PairSpread (p : Dist Ω) (G H : Ω → Perm V) (k : ℕ) (a : ℝ) : Prop where
  fst : Spread p G k a
  snd : Spread p H k a
  both : ∀ {I J : Type} [Fintype I] [Fintype J],
    Fintype.card I ≤ k → Fintype.card J ≤ k →
    ∀ (x y : I → V) (z w : J → V), Function.Injective x → Function.Injective z →
    p.mass (fun g => (∀ i, G g (x i) = y i) ∧ (∀ j, H g (z j) = w j)) ≤
      a^(Fintype.card I) * a^(Fintype.card J)
omit [Fintype V] in
theorem spread_inv (hg : Spread p G k a) (ha : 0 ≤ a) (b : Perm V) :
    Spread p (fun u => (G u*b)⁻¹) k a := by
  intro I _ hi x y hx
  by_cases h : Function.Injective y
  · refine (p.bound ?_).trans (hg hi (fun i => b (y i)) x (b.injective.comp h))
    intro g h i
    exact ((G g*b).symm_apply_eq.mp (h i)).symm
  rw [p.zero ?_]
  · positivity
  intro g he
  exact h fun i j hij => hx ((G g*b)⁻¹.injective (by rw [he,he,hij]))
omit [Fintype V] in
theorem pair_inv (hg : PairSpread p G H k a) (ha : 0 ≤ a) (b c : Perm V) :
    PairSpread p (fun u => (G u*b)⁻¹) (fun u => (H u*c)⁻¹) k a := by
  refine ⟨spread_inv hg.fst ha b,spread_inv hg.snd ha c,?_⟩
  intro I J _ _ hi hj x y z w hx hz
  by_cases h : Function.Injective y ∧ Function.Injective w
  · refine (p.bound ?_).trans (hg.both hi hj (fun i => b (y i)) x (fun j => c (w j)) z
      (b.injective.comp h.1) (c.injective.comp h.2))
    intro g he
    exact ⟨fun i => ((G g*b).symm_apply_eq.mp (he.1 i)).symm,
      fun j => ((H g*c).symm_apply_eq.mp (he.2 j)).symm⟩
  rw [p.zero ?_]
  · positivity
  intro g he
  exact h ⟨fun i j hij => hx ((G g*b)⁻¹.injective (by rw [he.1,he.1,hij])),
    fun i j hij => hz ((H g*c)⁻¹.injective (by rw [he.2,he.2,hij]))⟩
def single (q : Prob V) : Dist (Perm V) := ⟨q.w,q.nonneg,q.total⟩
def pair (q : Prob V) : Dist (Perm V × Perm V) where
  w g := q.w g.1 * q.w g.2
  nn g := mul_nonneg (q.nonneg _) (q.nonneg _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,q.total,mul_one]
theorem pair_mass (q : Prob V) (A B : Perm V → Prop) :
    (pair q).mass (fun g => A g.1 ∧ B g.2) = (single q).mass A * (single q).mass B := by
  classical
  unfold Dist.mass
  rw [Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases ha : A x <;> by_cases hb : B y <;> simp [ha,hb,pair,single]
theorem pair_spread {q : Prob V} (ha : 0 ≤ a) (h : Spread (single q) id k a) :
    PairSpread (pair q) Prod.fst Prod.snd k a := by
  have h₁ : (single q).mass (fun _ => True) = 1 := by simp [single,Dist.mass,q.total]
  constructor
  · intro I _ hi x y hx
    have he := pair_mass q (fun g => ∀ i, g (x i) = y i) (fun _ => True)
    simp only [and_true,h₁,mul_one] at he
    exact he.le.trans (h hi x y hx)
  · intro I _ hi x y hx
    have he := pair_mass q (fun _ => True) (fun g => ∀ i, g (x i) = y i)
    simp only [true_and,h₁,one_mul] at he
    exact he.le.trans (h hi x y hx)
  · intro I J _ _ hi hj x y z w hx hz
    rw [pair_mass q (fun g => ∀ i, g (x i) = y i) (fun g => ∀ j, g (z j) = w j)]
    exact mul_le_mul (h hi x y hx) (h hj z w hz) ((single q).nonneg _) (by positivity)
theorem arrow_bound {q : Prob V} (h : Precise q k) {j : ℕ} (hj : j ≤ k)
    (hn : 0 < Fintype.card V) (hm : 2*j ≤ Fintype.card V)
    (x y : Tuple V j) : q.imageMass x y ≤ (4/(Fintype.card V:ℝ))^j := by
  let n := Fintype.card V
  have he := (le_abs_self _).trans (h j hj x y)
  rw [WordBall.label_card] at he
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : (n:ℝ)^(-100*(k:ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n from hn)) (by
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h₂ : ((n.descFactorial j):ℝ) * q.imageMass x y ≤ 2 := by
    change (n.descFactorial j:ℝ) * q.imageMass x y - 1 ≤ _ at he
    linarith only [he,h₁]
  by_cases hzero : j = 0
  · subst j
    rw [pow_zero]
    unfold Prob.imageMass
    refine le_trans ?_ q.total.le
    exact sum_le_sum fun g _ => by split <;> first | exact le_rfl | exact q.nonneg g
  have hp' : 0 < ((n.descFactorial j):ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  apply le_of_mul_le_mul_left _ hp'
  refine h₂.trans ?_
  have hsub : (n:ℝ)/2 ≤ (n+1-j:ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (n+1-j)*2 by omega)
  have hb : ((n:ℝ)/2)^j ≤ (n.descFactorial j:ℝ) :=
    (pow_le_pow_left₀ (by positivity) hsub _).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (4/(n:ℝ))^j))
  rw [← mul_pow,show (n:ℝ)/2 * (4/(n:ℝ)) = 2 by field_simp; ring]
  exact le_self_pow₀ (by norm_num) hzero
theorem precise_spread {q : Prob V} (h : Precise q k) {s : ℕ}
    (hs : s ≤ k) (hn : 0 < Fintype.card V) (hm : 2*s ≤ Fintype.card V) :
    PairSpread (pair q) Prod.fst Prod.snd s (4/(Fintype.card V:ℝ)) := by
  classical
  apply pair_spread (by positivity)
  intro I _ hi x y hx
  by_cases hy : Function.Injective y
  · let e := (Fintype.equivFin I).symm
    let X := e.toEmbedding.trans (⟨x,hx⟩ : I ↪ V)
    let Y := e.toEmbedding.trans (⟨y,hy⟩ : I ↪ V)
    refine le_trans ?_ (arrow_bound h (hi.trans hs) hn (by omega) X Y)
    unfold Prob.imageMass Dist.mass
    refine sum_le_sum fun g _ => ?_
    split
    next he =>
      have hh : onTuple _ g X = Y := Function.Embedding.ext fun i => he (e i)
      simp only [hh,↓reduceIte,single,le_refl]
    next => split <;> first | exact q.nonneg _ | exact le_rfl
  rw [Dist.zero _ ?_]
  · positivity
  intro g he
  exact hy fun i j e => hx (g.injective (by rw [show g (x i) = _ from he i,
    show g (x j) = _ from he j,e]))
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Real Finset WordBall
noncomputable section
structure Scale (n t m s : ℕ) : Prop where
  degree : 1000 ≤ n
  bin : 0 < m
  path : 10 ≤ s
  bands : 0 < t
  cap : K*t ≤ n
  large : n ≤ 2*t^2
  small : 10000*(m*t) ≤ n
  cover : n ≤ 20000*(m*t)
  spare : 4*s ≤ t
  room : 2*(4*s) ≤ n
  enough : 4*log n ≤ s
  power : (10:ℝ)^100 * (s:ℝ)^8 ≤ n
variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {t m s : ℕ}
theorem power_room {n s : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n)
    (hu : (s:ℝ) ≤ 5*log n) : (10:ℝ)^100 * (s:ℝ)^8 ≤ n := by
  have hh : 10^200 ≤ log n := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) hl
  have ht : 0 ≤ log n := le_trans (by norm_num) hh
  have hpow := pow_div_factorial_le_exp (log n) ht 9
  rw [exp_log (Nat.cast_pos.mpr hn)] at hpow
  calc
    _ ≤ (10:ℝ)^100 * (5*log n)^8 := by gcongr
    _ ≤ log n^9 / (Nat.factorial 9:ℝ) := by
      rw [mul_pow,pow_succ (log n) 8,mul_div_assoc,← mul_assoc,mul_comm _ ((log n)^8)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      norm_num [Nat.factorial]
      linarith only [hh]
    _ ≤ _ := hpow
theorem choose_scale (ht : Threshold h t) (hn : 1000 ≤ Fintype.card V)
    (hl : 10^1000 ≤ log (Fintype.card V)) :
    ∃ m s : ℕ, Scale (Fintype.card V) t m s ∧ 4*s ≤ Hexagon.Induct.mark (Fintype.card V) := by
  let n := Fintype.card V
  let m := n/(10000*t)
  let s := ⌈4*log n⌉₊
  have hp : 0 < n := by omega
  have ht' := ht.pos
  have hl' : 100000000 ≤ log n :=
    (by norm_num : (100000000:ℝ) ≤ 10^100).trans ((pow_le_pow_right₀ (by norm_num)
      (by decide : 100 ≤ (1000:ℕ))).trans hl)
  have hle : 10000*t ≤ n :=
    (Nat.mul_le_mul_right _ (by norm_num [K] : 10000 ≤ K)).trans ht.cap
  have hpos : 0 < m := Nat.div_pos hle (by positivity)
  have hb : 10000*(m*t) ≤ n := by
    rw [show 10000*(m*t) = m*(10000*t) by ring]
    exact Nat.div_mul_le_self _ _
  have hc : n ≤ 20000*(m*t) := by
    have hu : n < (m+1)*(10000*t) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10000*t)).mp (Nat.lt_succ_self _)
    rw [show 20000*(m*t) = (2*m)*(10000*t) by ring]
    exact hu.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hs : 4*log n ≤ (s:ℝ) := Nat.le_ceil _
  have hs' : (s:ℝ) ≤ 5*log n := (Nat.ceil_lt_add_one (by linarith only [hl'] :
    (0:ℝ) ≤ 4*log n)).le.trans (by linarith only [hl'])
  have h₁ : 10 ≤ s := by exact_mod_cast (by linarith only [hs,hl'] : (10:ℝ) ≤ s)
  have h₂ := power_room hp hl hs'
  have h₃ : (10:ℕ)^100 * s^8 ≤ n := by exact_mod_cast h₂
  have h₄ : 16*s^2 ≤ t^2 := by
    have he : 32*s^2 ≤ 10^100*s^8 :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))
    have hf : n ≤ 2*t^2 := ht.large
    omega
  have h₅ : 4*s ≤ t := by nlinarith
  have h₆ : 2*(4*s) ≤ n :=
    (Nat.mul_le_mul (by norm_num [K] : 2 ≤ K) h₅).trans ht.cap
  refine ⟨m,s,⟨hn,hpos,h₁,ht',ht.cap,ht.large,hb,hc,h₅,h₆,hs,h₂⟩,?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  have hx : 20*log n ≤ (log n)^2 := by nlinarith only [hl']
  exact (show 4*(s:ℝ) ≤ (log n)^2 by linarith only [hs',hx]).trans
    (pow_le_pow_right₀ (by linarith only [hl'] : 1 ≤ log n) (by decide))
theorem excluded_size (ht : Threshold h t) (H : Scale (Fintype.card V) t m s) :
    10000*(retained h t m)ᶜ.card ≤ 11*Fintype.card V := by
  let D := (Icc 1 m).filter fun r => (cyc h r).card ≤ t
  let U := univ.filter fun x => period h x ∈ D
  have hd : D.card ≤ m := by simpa using
    (card_filter_le (Icc 1 m) (fun r => (cyc h r).card ≤ t))
  have hu : U.card ≤ m*t := by
    have he : ∑ r ∈ D, (cyc h r).card = U.card := by exact_mod_cast sum_bands h D
    rw [← he]
    refine (sum_le_card_nsmul D _ t fun r hr => (mem_filter.mp hr).2).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd
  have hsub : (retained h t m)ᶜ ⊆ heavy h t ∪ U := by
    intro x hx
    by_cases he : t < (cyc h (period h x)).card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    have hm : period h x < m := lt_of_not_ge fun hle =>
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,hle,le_of_not_gt he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨period_pos _ _,hm.le⟩,le_of_not_gt he⟩⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have := ht.exceptional
  have := H.small
  omega
theorem Bins.size (B : Bins h t m) (H : Scale (Fintype.card V) t m s) :
    B.centres.card ≤ 20000*t := by
  apply Nat.le_of_mul_le_mul_right _ H.bin
  exact B.centre_count.trans (H.cover.trans_eq (by ring))
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] {h : Perm V} {t m s : ℕ} {p : Dist Ω} {G : Ω → Perm V} {a : ℝ}
omit [Fintype V] [DecidableEq V] in
theorem Spread.one (hg : Spread p G (4*s) a) (hs : 1 ≤ s) (x y : V) :
    p.mass (fun u => G u x = y) ≤ a := by
  have hx : Function.Injective (fun _ : Unit => x) := fun _ _ _ => Subsingleton.elim ..
  simpa using hg (by simp; omega : Fintype.card Unit ≤ 4*s) _ (fun _ => y) hx
omit [Fintype V] [DecidableEq V] in
theorem Spread.two (hg : Spread p G (4*s) a) (hs : 1 ≤ s)
    {x y : V} (h : x ≠ y) (u v : V) :
    p.mass (fun g => G g x = u ∧ G g y = v) ≤ a^2 := by
  let X := fun i : Bool => if i then y else x
  let Y := fun i : Bool => if i then v else u
  have hx : Function.Injective X := by intro i j; cases i <;> cases j <;> simp [X,h,h.symm]
  simpa [X,Y,Bool.forall_bool] using hg (by simp; omega : Fintype.card Bool ≤ 4*s) X Y hx
def missed (h : Perm V) (t m : ℕ) (F : Finset V) (g : Perm V) :=
  F.filter fun z => g z ∉ retained h t m
namespace Bins
variable (B : Bins h t m)
def alike (x y : V) : Prop :=
  x ∈ retained h t m ∧ y ∈ retained h t m ∧ B.pick x = B.pick y
instance (x y : V) : Decidable (B.alike x y) := by unfold alike; infer_instance
def ties (F : Finset V) (g : Perm V) :=
  (F ×ˢ F).filter fun z => B.alike (g z.1) (g z.2)
def stable (F : Finset V) (g : Perm V) : Prop :=
  10*(K*(missed h t m F g).card + (B.ties F g).card) ≤ K*F.card
theorem miss_avg (hg : Spread p G (4*s) a) (hs : 1 ≤ s) (F : Finset V) :
    p.avg (fun u => ((missed h t m F (G u)).card:ℝ)) ≤
    F.card * (((retained h t m)ᶜ.card:ℝ) * a) := by
  unfold missed
  rw [p.count F (fun u z => G u z ∉ retained h t m),← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro z _
  exact p.cover_bound (retained h t m)ᶜ (fun x u => G u z = x)
    (fun u hu => ⟨_,mem_compl.mpr hu,rfl⟩) (fun x _ => hg.one hs z x)
theorem alike_mass (hg : Spread p G (4*s) a) (hs : 1 ≤ s)
    {x y : V} (hxy : x ≠ y) :
    p.mass (fun u => B.alike (G u x) (G u y)) ≤ (Fintype.card V:ℝ)*(2*m*a^2) := by
  rw [← card_univ]
  refine p.cover_bound univ
    (fun z u => G u x = z ∧ G u y ∈ B.box (B.pick z)) ?_ ?_
  · intro u hu
    exact ⟨_,mem_univ _,rfl,mem_filter.mpr ⟨hu.2.1,hu.2.2.symm⟩⟩
  intro z _
  have hb : ((B.box (B.pick z)).card:ℝ) ≤ 2*m := by exact_mod_cast B.box_card _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  exact p.cover_bound _ (fun w u => G u x = z ∧ G u y = w)
    (fun u hu => ⟨_,hu.2,hu.1,rfl⟩) (fun w _ => hg.two hs hxy z w)
theorem ties_avg (hg : Spread p G (4*s) a) (hs : 1 ≤ s) (F : Finset V) :
    p.avg (fun u => ((B.ties F (G u)).card:ℝ)) ≤
    F.card * (1 + F.card * (Fintype.card V * (2*m*a^2))) := by
  unfold ties
  rw [p.count (F ×ˢ F) (fun u z => B.alike (G u z.1) (G u z.2)),sum_product,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro x hx
  let c := (Fintype.card V:ℝ)*(2*m*a^2)
  calc
    _ ≤ ∑ y ∈ F, ((if y = x then (1:ℝ) else 0) + c) := by
      refine sum_le_sum ?_
      intro y _
      by_cases e : y = x
      · simp only [e,↓reduceIte]
        exact (p.upper _).trans (le_add_of_nonneg_right (by unfold c; positivity))
      simp only [e,↓reduceIte,zero_add]
      exact B.alike_mass hg hs (Ne.symm e)
    _ = _ := by rw [sum_add_distrib,sum_ite_eq' _ _ _]; simp [hx,c]
end Bins
theorem occupancy_num {n t m s f d : ℕ} (H : Scale n t m s)
    (hf : f = K*t) (hd : 10000*d ≤ 11*n) :
    (K:ℝ) * (f * ((d:ℝ) * (4/n))) +
      f * (1 + f * (n * (2*m*(4/(n:ℝ))^2))) ≤ K * (f:ℝ) / 100 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) H.degree)
  have hd' : (d:ℝ) * (4/n) ≤ 44/10000 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn (by norm_num)]
    have hh : (10000:ℝ)*d ≤ 11*n := by exact_mod_cast hd
    linarith only [hh]
  have hm' : (f:ℝ) * (n * (2*m*(4/(n:ℝ))^2)) ≤ K*(32/10000) := by
    have hh : (10000:ℝ)*(m*t) ≤ n := by exact_mod_cast H.small
    calc
      _ = K * (32*(m*t)/n:ℝ) := by rw [hf,Nat.cast_mul]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hn (by norm_num)).mpr (by linarith only [hh])) (Nat.cast_nonneg _)
  have hh : (1:ℝ) + (f:ℝ) * (n * (2*m*(4/(n:ℝ))^2)) ≤ K*(40/10000) := by
    unfold K at *
    norm_num at hm' ⊢
    linarith only [hm']
  linarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ (K:ℝ)*f by positivity),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) f),show 0 ≤ (K:ℝ)*f by positivity]
theorem Bins.unstable (B : Bins h t m) (ht : Threshold h t) (H : Scale (Fintype.card V) t m s)
    (hg : Spread p G (4*s) (4/(Fintype.card V:ℝ))) {F : Finset V} (hf : F.card = K*t) :
    p.mass (fun u => ¬ B.stable F (G u)) ≤ 1/10 := by
  have hs : 1 ≤ s := le_trans (by decide) H.path
  let L := fun u => (K:ℝ)*(missed h t m F (G u)).card + (B.ties F (G u)).card
  have hL : p.avg L ≤ K*(F.card:ℝ)/100 := by
    unfold L
    rw [p.add,p.scale]
    exact (add_le_add (mul_le_mul_of_nonneg_left (Bins.miss_avg hg hs F)
      (Nat.cast_nonneg _)) (B.ties_avg hg hs F)).trans
      (occupancy_num H hf (excluded_size ht H))
  have h₀ : 0 < F.card := hf.symm ▸ Nat.mul_pos K_pos H.bands
  have h₁ : 0 < K := K_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K*(F.card:ℝ)/10)
  refine (p.markov (f := L) (fun _ => by unfold L; positivity) ?_).trans ?_
  · intro u hu
    apply (div_le_iff₀ (by norm_num)).mpr
    rw [mul_comm _ (10:ℝ)]
    unfold L
    exact_mod_cast (lt_of_not_ge hu).le
  · linarith only [hL]
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Real Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {t m s : ℕ} {F : Finset V}
def usable (h : Perm V) (t m : ℕ) (a b : Perm V) (x : V) : Prop :=
  x ∈ retained h t m ∧ (a ≠ b → a x ≠ b x)
instance (a b : Perm V) (x : V) : Decidable (usable h t m a b x) := by
  unfold usable
  infer_instance
namespace Bins
variable (B : Bins h t m)
theorem tied {Z : Finset V} {a b g : Perm V} (ha : a*h = h*a) (hb : b*h = h*b)
    (hz : ∀ z ∈ Z, g z ∈ retained h t m ∧ a (g z) = b (g z)) (hu : Z ⊆ F) :
    K*Z.card ≤ (B.centres.filter fun x => a x = b x).card*K^2 + (B.ties F g).card := by
  let D := B.centres.filter fun x => a x = b x
  let c := fun z => B.pick (g z)
  let W (x) := Z.filter fun z => c z = x
  have hc : ∑ x ∈ D, (W x).card = Z.card := by
    unfold W
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
    intro z ht
    obtain ⟨h₁,h₂⟩ := hz z ht
    exact mem_filter.mpr ⟨(B.assigned _ h₁).1,(B.centre_agree ha hb h₁).mpr h₂⟩
  have hs : ∑ x ∈ D, (W x).card^2 ≤ (B.ties F g).card := by
    have he (x : V) : (W x).card^2 ≤ ((B.ties F g).filter fun p => c p.1 = x).card := by
      rw [sq,← card_product]
      apply card_le_card
      rintro ⟨z,w⟩ hw
      obtain ⟨h₁,h₂⟩ := mem_product.mp hw
      obtain ⟨h₁,e₁⟩ := mem_filter.mp h₁
      obtain ⟨h₂,e₂⟩ := mem_filter.mp h₂
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu h₁,hu h₂⟩,
        (hz _ h₁).1,(hz _ h₂).1,e₁.trans e₂.symm⟩,e₁⟩
    refine (sum_le_sum fun x _ => he x).trans ?_
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [← hc,mul_sum]
  calc
    _ ≤ ∑ x ∈ D, (K^2 + (W x).card^2) := by
      refine sum_le_sum ?_
      intro x _
      rcases le_total K (W x).card with he|he <;> nlinarith
    _ ≤ _ := by rw [sum_add_distrib,sum_const,smul_eq_mul]; exact Nat.add_le_add_left hs _
theorem usable_size (H : Scale (Fintype.card V) t m s) (hf : F.card = K*t)
    {g a b : Perm V} (hg : B.stable F g)
    (ha : a*h = h*a) (hb : b*h = h*b)
    (he : a ≠ b → 200000*(agree a b).card ≤ Fintype.card V) :
    5*(F.filter fun z => ¬ usable h t m a b (g z)).card ≤ F.card := by
  let Z := F.filter fun z => g z ∈ retained h t m ∧ a ≠ b ∧ a (g z) = b (g z)
  have hm : (F.filter fun z => ¬ usable h t m a b (g z)) ⊆ missed h t m F g ∪ Z := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    by_cases h₁ : g z ∈ retained h t m
    swap
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h₁⟩)
    apply mem_union_right
    unfold usable at hn
    exact mem_filter.mpr ⟨hz,h₁,by tauto⟩
  have hz : 10*(K*Z.card) ≤ K*F.card + 10*(B.ties F g).card := by
    by_cases e : a = b
    · simp [Z,e]
    have hd := (B.agree_count ha hb)
    let D := B.centres.filter fun x => a x = b x
    have hc : 10*D.card ≤ t := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 20000*m from Nat.mul_pos (by decide) H.bin)
      calc
        _ = 200000*(D.card*m) := by ring
        _ ≤ 200000*(agree a b).card := Nat.mul_le_mul_left _ hd
        _ ≤ _ := (he e).trans (H.cover.trans_eq (by ring))
    have hu := B.tied (Z := Z) (F := F) (g := g) ha hb
      (fun _ hx => ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.2⟩) (filter_subset _ _)
    refine (Nat.mul_le_mul_left 10 hu).trans ?_
    rw [Nat.mul_add]
    apply Nat.add_le_add_right
    rw [hf,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)
  have hh := Nat.mul_le_mul_left K ((card_le_card hm).trans (card_union_le _ _))
  rw [Nat.mul_add] at hh
  apply Nat.le_of_mul_le_mul_left _ K_pos
  rw [mul_left_comm K 5]
  unfold stable at hg
  omega
end Bins
theorem separated {S : Finset (Perm V)} {U W k b : ℕ} {ρ : ℝ}
    (H : Sparse S U W k b ρ) {a c : Perm V}
    (ha : a ∈ ball S (8*W)) (hc : c ∈ ball S (8*W)) (hne : a ≠ c) :
    200000*(agree a c).card ≤ Fintype.card V := by
  have hn : 0 < Fintype.card V := (by decide : 0 < 9).trans_le H.frame.nine_le
  have hm : c⁻¹*a ∈ ball S (30*W) :=
    ball_mono (by omega : 2*(8*W) ≤ 30*W) (quotient_mem H.frame.symm ha hc)
  have hne' : c⁻¹*a ≠ 1 := fun e => hne (inv_mul_eq_one.mp e).symm
  have hlt : (PolyDiam.fixed (c⁻¹*a):ℝ) < (Fintype.card V:ℝ)^(1-tau) :=
    lt_of_not_ge fun he => H.few ⟨_,hm,hne',he⟩
  have ht := many_tiny hn (log_floor H.frame.logs H.frame.pos)
  have he : (agree a c).card ≤ PolyDiam.fixed (c⁻¹*a) := by
    refine card_le_card ?_
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,c.symm_apply_eq.mpr (mem_filter.mp hx).2⟩
  have hu : 1000*K*(agree a c).card ≤ Fintype.card V := by
    have hu' := (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr he).trans hlt.le)
      (by positivity : (0:ℝ) ≤ 1000*K)).trans ht.le
    exact_mod_cast hu'
  exact (Nat.mul_le_mul_right _ (by norm_num [K] : 200000 ≤ 1000*K)).trans hu
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Finset Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def Apart (g a b : Perm V) (D : Finset V) :=
  a ≠ b → ∀ z ∈ D, ∀ w ∈ D, a (g z) ≠ b (g w)
def shadows (g a b : Perm V) (D : Finset V) :=
  D.image (fun z => (b*g)⁻¹ ((a*g) z)) ∪ D.image (fun z => (a*g)⁻¹ ((b*g) z))
omit [Fintype V] in
theorem shadow_count (g a b : Perm V) (D : Finset V) : (shadows g a b D).card ≤ 2*D.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
omit [Fintype V] in
theorem apart_insert {g a b : Perm V} {D : Finset V} {z : V} (h : Apart g a b D)
    (hl : a ≠ b → a (g z) ≠ b (g z)) (he : z ∉ shadows g a b D) :
    Apart g a b (insert z D) := by
  intro hne u hu w hw e
  rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hw with rfl|hw'
  · exact hl hne e
  · exact he (mem_union_right _ (mem_image.mpr ⟨w,hw',(a*g).symm_apply_eq.mpr e.symm⟩))
  · exact he (mem_union_left _ (mem_image.mpr ⟨u,hu',(b*g).symm_apply_eq.mpr e⟩))
  · exact h hne u hu' w hw' e
omit [Fintype V] in
theorem extract_apart (F : Finset V) (g u a b c d : Perm V)
    (hx : ∀ z ∈ F, a ≠ b → a (g z) ≠ b (g z))
    (hy : ∀ z ∈ F, c ≠ d → c (u z) ≠ d (u z)) :
    ∃ D ⊆ F, F.card ≤ 5*D.card ∧ Apart g a b D ∧ Apart u c d D := by
  classical
  let A := F.powerset.filter fun D => Apart g a b D ∧ Apart u c d D
  have he : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Apart]⟩⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image A Finset.card he
  obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hD
  have hsub := mem_powerset.mp hs
  refine ⟨D,hsub,?_,h₁,h₂⟩
  have hc : F ⊆ D ∪ (shadows g a b D ∪ shadows u c d D) := by
    intro z hz
    by_contra hne
    have hh : z ∉ D := fun h => hne (mem_union_left _ h)
    have hi : insert z D ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hsub),
      apart_insert h₁ (hx z hz) (fun h => hne (mem_union_right _ (mem_union_left _ h))),
      apart_insert h₂ (hy z hz) (fun h => hne (mem_union_right _ (mem_union_right _ h)))⟩
    have hn := hmax _ hi
    rw [card_insert_of_notMem hh] at hn
    omega
  have H := (card_le_card hc).trans (card_union_le _ _)
  have hle := (card_union_le _ _).trans (Nat.add_le_add (shadow_count g a b D) (shadow_count u c d D))
  omega
structure Eligible (h : Perm V) (t m : ℕ) (F : Finset V)
    (X Y a b c d : Perm V) (D : Finset V) : Prop where
  sub : D ⊆ F
  size : F.card ≤ 10*D.card
  left : ∀ z ∈ D, X z ∈ retained h t m
  right : ∀ z ∈ D, Y z ∈ retained h t m
  first : Apart X a b D
  second : Apart Y c d D
variable {h : Perm V} {t m s : ℕ} {F : Finset V}
theorem Bins.thin (B : Bins h t m) (H : Scale (Fintype.card V) t m s)
    (hf : F.card = K*t) {X Y a b c d : Perm V}
    (hX : B.stable F X) (hY : B.stable F Y)
    (ha : a*h = h*a) (hb : b*h = h*b) (hc : c*h = h*c) (hd : d*h = h*d)
    (he : a ≠ b → 200000*(agree a b).card ≤ Fintype.card V)
    (he' : c ≠ d → 200000*(agree c d).card ≤ Fintype.card V) :
    ∃ D, Eligible h t m F X Y a b c d D := by
  let L := fun z => usable h t m a b (X z)
  let R := fun z => usable h t m c d (Y z)
  let Z := F.filter fun z => L z ∧ R z
  have hZ : F.card ≤ 2*Z.card := by
    have hx := B.usable_size H hf hX ha hb he
    have hy := B.usable_size H hf hY hc hd he'
    have hs : F.filter (fun z => ¬ (L z ∧ R z)) ⊆
        F.filter (fun z => ¬L z) ∪ F.filter (fun z => ¬R z) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      by_cases h : L z
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,fun h' => he ⟨h,h'⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    have hcard := (card_le_card hs).trans (card_union_le _ _)
    have hsum : Z.card + (F.filter fun z => ¬ (L z ∧ R z)).card = F.card :=
      card_filter_add_card_filter_not (s := F) (fun z => L z ∧ R z)
    change 5*(F.filter fun z => ¬ L z).card ≤ F.card at hx
    change 5*(F.filter fun z => ¬ R z).card ≤ F.card at hy
    omega
  obtain ⟨D,hD,hsize,h₁,h₂⟩ := extract_apart Z X Y a b c d
    (fun _ hz => (mem_filter.mp hz).2.1.2) (fun _ hz => (mem_filter.mp hz).2.2.2)
  exact ⟨D,hD.trans (filter_subset _ _),by omega,fun _ hz => (mem_filter.mp (hD hz)).2.1.1,
    fun _ hz => (mem_filter.mp (hD hz)).2.2.1,h₁,h₂⟩
end
end PolyDiam.Short
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] {p : Dist Ω} {G H : Ω → Perm V} {a : ℝ} {s : ℕ}
theorem cover_by_list {X : Type} [DecidableEq X] {B D : Finset X}
    (hd : D ⊆ B) {r : ℕ} (hr : D.card ≤ r) (hb : B.Nonempty) :
    ∃ f : Fin r → ↥B, D ⊆ univ.image (fun i => (f i).val) := by
  classical
  have : Nonempty ↥B := hb.coe_sort
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin r) := Function.Embedding.nonempty_of_card_le (by simpa)
  let g (d : ↥D) : ↥B := ⟨d.val,hd d.property⟩
  let f := Function.extend e g (fun _ => Classical.arbitrary ↥B)
  refine ⟨f,?_⟩
  intro x hx
  let z : ↥D := ⟨x,hx⟩
  refine mem_image.mpr ⟨e z,mem_univ _,?_⟩
  unfold f
  rw [e.injective.extend_apply]
theorem numbered {X : Type} {D : Finset X} {r : ℕ} (hr : r ≤ D.card) :
    ∃ e : Fin r → X, Function.Injective e ∧ ∀ i, e i ∈ D := by
  obtain ⟨e⟩ : Nonempty (Fin r ↪ ↥D) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
omit [Fintype V] [DecidableEq V] in
theorem PairSpread.all_in (hg : PairSpread p G H s a) (_ha : 0 ≤ a)
    {x : Fin s → V} (hx : Function.Injective x) (L R : Finset V) :
    p.mass (fun g => ∀ i, G g (x i) ∈ L ∧ H g (x i) ∈ R) ≤
      (L.card:ℝ)^s * (R.card:ℝ)^s * (a^s * a^s) := by
  classical
  let C := (Fin s → ↥L) × (Fin s → ↥R)
  let A := fun (z : C) g => (∀ i, G g (x i) = (z.1 i).val) ∧ (∀ i, H g (x i) = (z.2 i).val)
  have h (z : C) (_ : z ∈ univ) : p.mass (A z) ≤ a^s * a^s := by
    simpa only [Fintype.card_fin] using hg.both
      (by simp : Fintype.card (Fin s) ≤ s) (by simp : Fintype.card (Fin s) ≤ s)
      x (fun i => (z.1 i).val) x (fun i => (z.2 i).val) hx hx
  have he : (L.card:ℝ)^s * (R.card:ℝ)^s = (univ : Finset C).card := by
    simp [C]
  rw [he]
  refine p.cover_bound univ A ?_ h
  intro g he
  exact ⟨(fun i => ⟨_,(he i).1⟩,fun i => ⟨_,(he i).2⟩),mem_univ _,fun _ => rfl,fun _ => rfl⟩
omit [Fintype V] in
theorem PairSpread.rect (hg : PairSpread p G H s a) (ha : 0 ≤ a)
    (F L R : Finset V) :
    p.mass (fun g => s ≤ (F.filter fun z => G g z ∈ L ∧ H g z ∈ R).card) ≤
      (F.card:ℝ)^s * ((L.card:ℝ)^s * (R.card:ℝ)^s * (a^s * a^s)) := by
  classical
  let f := fun (z : Fin s → ↥F) g =>
    Function.Injective z ∧ ∀ i, G g (z i).val ∈ L ∧ H g (z i).val ∈ R
  have he : (F.card:ℝ)^s = (univ : Finset (Fin s → ↥F)).card := by
    simp
  rw [he]
  refine p.cover_bound univ f ?_ ?_
  · intro g hh
    obtain ⟨e,hi,hm⟩ := numbered hh
    exact ⟨fun i => ⟨_,(mem_filter.mp (hm i)).1⟩,mem_univ _,
      fun i j h => hi (congrArg Subtype.val h),fun i => (mem_filter.mp (hm i)).2⟩
  intro z _
  by_cases hz : Function.Injective z
  · exact (p.bound (fun u (hu : f z u) => hu.2)).trans (hg.all_in ha
      (x := fun i => (z i).val) (Subtype.val_injective.comp hz) L R)
  rw [p.zero (fun _ hu => hz hu.1)]
  positivity
namespace Bins
variable {h : Perm V} {t m : ℕ} (B : Bins h t m)
def vertices := B.centres.disjSum B.centres
def region (ι : V → V ⊕ V) (D : Finset (V ⊕ V)) :=
  (retained h t m).filter fun z => ι (B.pick z) ∈ D
def sparse (s : ℕ) (F : Finset V) (X Y : Perm V) : Prop :=
  ∀ D ⊆ B.vertices, D.card ≤ 2*s →
    (F.filter fun z => X z ∈ B.region Sum.inl D ∧ Y z ∈ B.region Sum.inr D).card < 4*s
theorem region_bound {ι : V → V ⊕ V} (hi : Function.Injective ι) (D : Finset (V ⊕ V)) :
    (B.region ι D).card ≤ D.card * (2*m) := by
  let U := B.centres.filter fun x => ι x ∈ D
  have hu : U.card ≤ D.card := card_le_card_of_injOn ι (fun _ h => (mem_filter.mp h).2) hi.injOn
  have hsub : B.region ι D ⊆ U.biUnion B.box := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨(B.assigned x hx).1,he⟩,B.in_box hx⟩
  have hh := sum_le_card_nsmul U (fun i => (B.box i).card) (2*m) (fun i _ => B.box_card i)
  rw [smul_eq_mul] at hh
  exact ((card_le_card hsub).trans card_biUnion_le).trans (hh.trans (Nat.mul_le_mul_right _ hu))
theorem vertices_bound (H : Scale (Fintype.card V) t m s) :
    B.vertices.card ≤ 40000*t := by
  rw [vertices,card_disjSum]
  have := B.size H
  omega
theorem density_bound (hp : PairSpread p G H (4*s) a) (ha : 0 ≤ a)
    (hs : 0 < s) (F : Finset V) :
    p.mass (fun u => ¬ B.sparse s F (G u) (H u)) ≤
      (B.vertices.card:ℝ)^(2*s) *
      ((F.card:ℝ)^(4*s)*(((4*s*m:ℝ)^(4*s))^2*(a^(4*s)*a^(4*s)))) := by
  classical
  let L := Fin (2*s) → ↥B.vertices
  let D (l : L) := univ.image fun i => (l i).val
  let f := fun (l : L) g => 4*s ≤ (F.filter fun z =>
    G g z ∈ B.region Sum.inl (D l) ∧ H g z ∈ B.region Sum.inr (D l)).card
  have he : (B.vertices.card:ℝ)^(2*s) = (univ : Finset L).card := by
    simp [L]
  rw [he]
  refine p.cover_bound univ f ?_ ?_
  · intro g hn
    unfold sparse at hn
    push Not at hn
    obtain ⟨Z,hZ,hs',hh⟩ := hn
    obtain ⟨z,hz⟩ := card_pos.mp ((Nat.mul_pos (by decide) hs).trans_le hh)
    have hmem := (mem_filter.mp (mem_filter.mp hz).2.1).2
    obtain ⟨l,hl⟩ := cover_by_list hZ hs' ⟨_,hZ hmem⟩
    refine ⟨l,mem_univ _,hh.trans (card_le_card ?_)⟩
    intro y hy
    obtain ⟨hy,hx,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,mem_filter.mpr ⟨(mem_filter.mp hx).1,hl (mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨(mem_filter.mp hy').1,hl (mem_filter.mp hy').2⟩⟩
  intro l _
  have hd : (D l).card ≤ 2*s := card_image_le.trans_eq (by simp)
  have hu {ι} (hi : Function.Injective ι) : ((B.region ι (D l)).card:ℝ) ≤ 4*s*m := by
    have hle := (B.region_bound hi (D l)).trans (Nat.mul_le_mul_right _ hd)
    exact_mod_cast (hle.trans_eq (by ring : 2*s*(2*m) = 4*s*m))
  refine (hp.rect ha F (B.region Sum.inl (D l)) (B.region Sum.inr (D l))).trans ?_
  rw [sq]
  have hl := hu Sum.inl_injective
  have hr := hu Sum.inr_injective
  gcongr
end Bins
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Real Finset Equiv
noncomputable section
variable {n t m s : ℕ}
theorem Scale.sparse_num (H : Scale n t m s) {c f : ℕ}
    (hc : c ≤ 40000*t) (hf : f = K*t) :
    (c:ℝ)^(2*s) * ((f:ℝ)^(4*s)*(((4*s*m:ℝ)^(4*s))^2 *
      ((4/(n:ℝ))^(4*s)*(4/(n:ℝ))^(4*s)))) ≤ 1/10 := by
  let u : ℝ := 4*s*m*(4/(n:ℝ))
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr H.bands
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : t*u ≤ (s:ℝ) := by
    have hh : 10000*((m:ℝ)*t) ≤ n := by exact_mod_cast H.small
    have hm : (16:ℝ)*(m*t) ≤ n := by linarith only [hh,show (0:ℝ) ≤ m*t by positivity]
    unfold u
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) s)]
  have hc' : (c:ℝ) ≤ 40000*t := by exact_mod_cast hc
  have hl : (n:ℝ) ≤ 2*(t:ℝ)^2 := by exact_mod_cast H.large
  have h₂ : (c:ℝ)^2 * (f:ℝ)^4 * u^8 ≤ 1/10 := by
    apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    rw [hf,Nat.cast_mul]
    calc
      _ ≤ (t:ℝ)^2 * ((40000*t:ℝ)^2 * (K*t:ℝ)^4 * u^8) := by gcongr
      _ = 40000^2 * (K:ℝ)^4 * (t*u)^8 := by ring
      _ ≤ 40000^2 * (K:ℝ)^4 * (s:ℝ)^8 := by gcongr
      _ ≤ _ := by
        have he := H.power
        unfold K
        norm_num
        linarith only [he,hl,show (0:ℝ) ≤ (s:ℝ)^8 by positivity]
  have hs : 1 ≤ s := (by decide : 1 ≤ 10).trans H.path
  calc
    _ = ((c:ℝ)^2 * (f:ℝ)^4 * u^8)^s := by
      have idn (x y : ℝ) : (c:ℝ)^(2*s) * ((f:ℝ)^(4*s) * ((x^(4*s))^2 * (y^(4*s)*y^(4*s)))) =
          ((c:ℝ)^2 * (f:ℝ)^4 * (x*y)^8)^s := by
        simp only [pow_mul,mul_pow]
        ring
      exact idn _ _
    _ ≤ (1/10:ℝ)^s := pow_le_pow_left₀ (by positivity) h₂ s
    _ ≤ _ := by simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) hs
theorem Scale.path_num (H : Scale n t m s) :
    (n:ℝ)^2 * (4*(n:ℝ)^3*t*m)^s * ((4/(n:ℝ))^(2*s)*(4/(n:ℝ))^(2*s)) ≤ 1/10 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  have h₁ : 4*(n:ℝ)^3*t*m*(4/(n:ℝ))^4 ≤ 1/4 := by
    have hh : 10000*((m:ℝ)*t) ≤ n := by exact_mod_cast H.small
    field_simp
    linarith only [hh,show (0:ℝ) ≤ m*t by positivity]
  have h₂ : (n:ℝ)^2 * (1/4:ℝ)^s ≤ 1/10 := by
    have hl : (2:ℝ) ≤ log n := le_trans
      (by linarith only [log_two_gt_d9] : (2:ℝ) ≤ 5*log 2) (by
        rw [← show ((5:ℕ):ℝ) = 5 by norm_num,← log_pow]
        exact log_le_log (by norm_num) ((by norm_num : (2:ℝ)^5 ≤ 1000).trans
          (by exact_mod_cast H.degree)))
    have hh : (log (1/4):ℝ) ≤ -1 := by
      rw [log_div (by norm_num) (by norm_num),log_one,
        show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith only [log_two_gt_d9]
    have h₃ : (log (1/10):ℝ) ≥ -4 := by
      rw [log_div (by norm_num) (by norm_num),log_one]
      have hg : log 10 ≤ log ((2:ℝ)^4) := log_le_log (by norm_num) (by norm_num)
      rw [log_pow] at hg
      norm_num at hg
      linarith only [hg,log_two_lt_d9]
    rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity)
      (by positivity),log_pow,log_pow]
    push_cast
    linarith only [hl,H.enough,h₃,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s)]
  refine le_trans ?_ h₂
  rw [mul_assoc ((n:ℝ)^2),← pow_add,show 2*s+2*s = 4*s by omega, pow_mul _ 4,
    ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ s) (sq_nonneg _)
theorem Scale.star_num (H : Scale n t m s) :
    (n:ℝ)^2 * (2*m*n:ℝ)^10 * (4/(n:ℝ))^20 ≤ 1/10 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  let u : ℝ := 32*m/n
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : (t:ℝ)*u ≤ 1 := by
    have hh : 10000*((m:ℝ)*t) ≤ n := by exact_mod_cast H.small
    rw [show (t:ℝ)*u = 32*(m*t)/n by unfold u; ring, div_le_iff₀ hn]
    linarith only [hh,show (0:ℝ) ≤ m*t by positivity]
  have h₂ : (n:ℝ)*u^2 ≤ 2 := by
    have hl : (n:ℝ) ≤ 2*(t:ℝ)^2 := by exact_mod_cast H.large
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (by
      rw [mul_assoc,← mul_pow]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) h₁))
  have h₃ : (1000:ℝ) ≤ n := by exact_mod_cast H.degree
  apply le_of_mul_le_mul_left _ (pow_pos hn 3)
  calc
    _ = ((n:ℝ)*u^2)^5 := by unfold u; field_simp; ring
    _ ≤ (2:ℝ)^5 := pow_le_pow_left₀ (by positivity) h₂ _
    _ ≤ (1000:ℝ)^3 * (1/10) := by norm_num
    _ ≤ _ := by gcongr
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {m t s : ℕ}
omit [Fintype V] [DecidableEq V] in
theorem name_exists (D : Finset V) {k : ℕ} (hp : 0 < k) :
    ∃ f : V → Fin k, D.card ≤ k → Set.InjOn f D := by
  classical
  by_cases he : D.card ≤ k
  swap
  · exact ⟨fun _ => ⟨0,hp⟩,fun h => False.elim (he h)⟩
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa)
  let f (x : V) := if hx : x ∈ D then e ⟨x,hx⟩ else (⟨0,hp⟩ : Fin k)
  refine ⟨f,fun _ x hx y hy h => ?_⟩
  have hx' : x ∈ D := hx
  have hy' : y ∈ D := hy
  simp only [f,hx',hy',↓reduceDIte] at h
  exact congrArg Subtype.val (e.injective h)
def label (D : Finset V) {k : ℕ} (hp : 0 < k) : V → Fin k :=
  Classical.choose (name_exists D hp)
def location (B : Bins h t m) (hm : 0 < m) (x : V) : Fin (2*m) :=
  label (B.box (B.pick x)) (Nat.mul_pos (by decide) hm) x
theorem location_inj (B : Bins h t m) (hm : 0 < m) {x y : V}
    (hx : x ∈ retained h t m) (hy : y ∈ retained h t m) (e : B.pick x = B.pick y)
    (he : location B hm x = location B hm y) : x = y := by
  unfold location at he
  rw [e] at he
  exact (Classical.choose_spec (name_exists (B.box (B.pick y)) (Nat.mul_pos (by decide : 0 < 2) hm))) (B.box_card _)
    (show x ∈ B.box (B.pick y) from e ▸ B.in_box hx) (B.in_box hy) he
def className (h : Perm V) (ht : 0 < t) (x y : V) : Fin t :=
  label (cyc h (period h x)) ht y
theorem className_inj (ht : 0 < t) {x : V} {a b : Perm V}
    (ha : a*h = h*a) (hb : b*h = h*b)
    (hx : x ∈ retained h t m)
    (he : className h ht x (a x) = className h ht x (b x)) : a x = b x := by
  have hu := (mem_filter.mp hx).2.2
  exact (Classical.choose_spec (name_exists (cyc h (period h x)) ht)) hu
    (mem_filter.mpr ⟨mem_univ _,period_under ha _⟩)
    (mem_filter.mpr ⟨mem_univ _,period_under hb _⟩) he
def arrowInputs (a b : Perm V) (x : Fin s → V) : Fin s ⊕ Fin s → V :=
  Sum.elim (fun i => a (x i)) (fun i => b (x i))
omit [Fintype V] [DecidableEq V] in
theorem arrowInputs_inj {a b : Perm V} {x : Fin s → V}
    (hx : Function.Injective x) (hd : ∀ i j, a (x i) ≠ b (x j)) :
    Function.Injective (arrowInputs a b x) := by
  intro i j e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hx (a.injective e))
    | inr j => exact False.elim (hd i j e)
  | inr i =>
    cases j with
    | inl j => exact False.elim (hd j i e.symm)
    | inr j => exact congrArg Sum.inr (hx (b.injective e))
namespace Bins
variable (B : Bins h t m)
theorem star_points {D : Finset V} (X : Perm V) (hs : 10*B.centres.card ≤ D.card)
    (hp : 0 < D.card) (hl : ∀ z ∈ D, X z ∈ retained h t m) :
    ∃ e : Fin 10 → V, Function.Injective e ∧ (∀ i, e i ∈ D) ∧
      ∀ i j, B.pick (X (e i)) = B.pick (X (e j)) := by
  let f := fun z => B.pick (X z)
  have he : ∑ _x ∈ B.centres, 10 ≤
      ∑ x ∈ B.centres, (D.filter fun z => f z = x).card := by
    rw [sum_const,smul_eq_mul,mul_comm,sum_card_fiberwise_eq_card_filter,
      filter_eq_self.mpr (fun z hz => (B.assigned _ (hl z hz)).1)]
    exact hs
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨u,_,hu⟩ := exists_le_of_sum_le ⟨f z,(B.assigned _ (hl z hz)).1⟩ he
  obtain ⟨e,hi,hm⟩ := numbered hu
  exact ⟨e,hi,fun i => (mem_filter.mp (hm i)).1,
    fun i j => (mem_filter.mp (hm i)).2.trans (mem_filter.mp (hm j)).2.symm⟩
end Bins
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] {h : Perm V} {m t s : ℕ} {B : Bins h t m} {G : Ω → Perm V} {a b : Perm V}
structure Star (B : Bins h t m) (G : Ω → Perm V) (a b : Perm V) where
  draw : Ω
  alt : Perm V
  x : Fin 10 → V
  commute : alt*h = h*alt
  live : ∀ i, x i ∈ retained h t m
  same : ∀ i j, B.pick (x i) = B.pick (x j)
  adj : ∀ i, G draw (alt (x i)) = b (G draw (a (x i)))
  inj : Function.Injective x
  free : ∀ i j, a (x i) ≠ alt (x j)
def starEvent (B : Bins h t m) (G : Ω → Perm V) (a b : Perm V) (u : Ω) : Prop :=
  ∃ w : Star B G a b, w.draw = u
namespace Star
def name (hm : 0 < m) (w : Star B G a b) : (V × V) × (Fin 10 → Fin (2*m) × V) :=
  ((w.x 0,w.alt (w.x 0)),fun i => (location B hm (w.x i),G w.draw (a (w.x i))))
theorem decode {hm : 0 < m} {v w : Star B G a b} (e : name hm v = name hm w) :
    ∀ i, G v.draw (a (w.x i)) = G w.draw (a (w.x i)) ∧
      G v.draw (w.alt (w.x i)) = G w.draw (w.alt (w.x i)) := by
  intro i
  have h₀ : v.x 0 = w.x 0 := congrArg (fun z => z.1.1) e
  have ha : v.alt (v.x 0) = w.alt (w.x 0) := congrArg (fun z => z.1.2) e
  have hu : location B hm (v.x i) = location B hm (w.x i) := congrArg (fun z => (z.2 i).1) e
  have hx := location_inj B hm (v.live i) (w.live i)
    (by rw [v.same i 0,h₀,w.same 0 i]) hu
  rw [h₀] at ha
  have hy := B.extend v.commute w.commute (w.live 0) (w.live i) (w.same 0 i) ha
  have hh : G v.draw (a (v.x i)) = G w.draw (a (w.x i)) := congrArg (fun z => (z.2 i).2) e
  refine ⟨by rwa [hx] at hh,?_⟩
  rw [w.adj,← hy,← hh,← hx,v.adj]
variable [Fintype Ω] {p : Dist Ω}
end Star
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] {h : Perm V} {m t s : ℕ} {B : Bins h t m} {G H : Ω → Perm V} {a b c : Perm V}
structure Travel (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V) (a b c : Perm V) where
  draw : Ω
  left : Perm V
  right : Perm V
  x : Fin s → V
  y : Fin s → V
  dir : Fin s → Bool
  cl : left*h = h*left
  cr : right*h = h*right
  lx : ∀ i, x i ∈ retained h t m
  ly : ∀ i, y i ∈ retained h t m
  main : ∀ i, H draw (c (y i)) = b (G draw (a (x i)))
  alt : ∀ i, H draw (right (y i)) = G draw (left (x i))
  ix : Function.Injective x
  iy : Function.Injective y
  fx : ∀ i j, a (x i) ≠ left (x j)
  fy : ∀ i j, c (y i) ≠ right (y j)
  turn : ∀ i j : Fin s, i.val+1 = j.val → dir j = !(dir i)
  link : ∀ i j : Fin s, i.val+1 = j.val →
    Graph.back (B.pick (x i)) (B.pick (y i)) (dir i) =
    Graph.front (B.pick (x j)) (B.pick (y j)) (dir j)
def travelEvent (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V) (a b c : Perm V) (u : Ω) : Prop :=
  ∃ w : Travel B s G H a b c, w.draw = u
namespace Travel
variable (w : Travel B s G H a b c)
def entry (i : Fin s) := Graph.front (w.x i) (w.y i) (w.dir i)
def exitPt (i : Fin s) := Graph.back (w.x i) (w.y i) (w.dir i)
def enterMap (i : Fin s) := if w.dir i then w.left else w.right
def exitMap (i : Fin s) := if w.dir i then w.right else w.left
theorem entry_live (i : Fin s) : w.entry i ∈ retained h t m := by
  unfold entry Graph.front
  split
  · exact w.lx _
  exact w.ly _
theorem exit_live (i : Fin s) : w.exitPt i ∈ retained h t m := by
  unfold exitPt Graph.back
  split
  · exact w.ly _
  exact w.lx _
theorem exit_comm (i : Fin s) : w.exitMap i * h = h * w.exitMap i := by
  unfold exitMap
  split
  · exact w.cr
  exact w.cl
theorem join (i j : Fin s) (hij : i.val+1 = j.val) :
    B.pick (w.exitPt i) = B.pick (w.entry j) := by
  have he := w.link i j hij
  cases h₁ : w.dir i <;> cases h₂ : w.dir j <;>
    simpa only [exitPt,entry,Graph.back,Graph.front,h₁,h₂,Bool.false_eq_true,↓reduceIte] using he
theorem nextMap (i j : Fin s) (hij : i.val+1 = j.val) :
    w.enterMap j = w.exitMap i := by cases hi : w.dir i <;> simp [enterMap,exitMap,w.turn i j hij,hi]
abbrev Name (V : Type) (s t m : ℕ) :=
  (V × V) × (Fin s → Bool × V × V × V × Fin t × Fin (2*m))
def name (hs : 0 < s) (ht : 0 < t) (hm : 0 < m) (w : Travel B s G H a b c) : Name V s t m :=
  let i : Fin s := ⟨0,hs⟩
  ((w.entry i,w.enterMap i (w.entry i)),fun j => (w.dir j,G w.draw (a (w.x j)),
    G w.draw (w.left (w.x j)),w.exitPt j,className h ht (w.exitPt j) (w.exitMap j (w.exitPt j)),
    location B hm (w.entry j)))
variable {w} {v : Travel B s G H a b c} {hs : 0 < s} {ht : 0 < t} {hm : 0 < m}
theorem know_exit (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    v.exitPt i = w.exitPt i ∧
    v.exitMap i (v.exitPt i) = w.exitMap i (w.exitPt i) := by
  have he : v.exitPt i = w.exitPt i := congrArg (fun z => (z.2 i).2.2.2.1) e
  have hu : className h ht (v.exitPt i) (v.exitMap i (v.exitPt i)) =
      className h ht (w.exitPt i) (w.exitMap i (w.exitPt i)) :=
    congrArg (fun z => (z.2 i).2.2.2.2.1) e
  refine ⟨he,?_⟩
  rw [he] at hu ⊢
  exact className_inj ht (v.exit_comm i) (w.exit_comm i) (w.exit_live i) hu
theorem know_entry (e : name hs ht hm v = name hs ht hm w) (j : Fin s) :
    v.entry j = w.entry j ∧ v.enterMap j (v.entry j) = w.enterMap j (w.entry j) := by
  by_cases hj : j.val = 0
  · have hj' : j = ⟨0,hs⟩ := Fin.ext hj
    subst j
    exact ⟨congrArg (fun z => z.1.1) e,congrArg (fun z => z.1.2) e⟩
  let i : Fin s := ⟨j.val-1,by omega⟩
  have hij : i.val+1 = j.val := by unfold i; simp; omega
  obtain ⟨hx,hv⟩ := know_exit e i
  have hbox : B.pick (v.entry j) = B.pick (w.entry j) := by
    rw [← v.join i j hij,hx,w.join i j hij]
  have hloc : location B hm (v.entry j) = location B hm (w.entry j) :=
    congrArg (fun z => (z.2 j).2.2.2.2.2) e
  have he := location_inj B hm (v.entry_live j) (w.entry_live j) hbox hloc
  refine ⟨he,?_⟩
  rw [he,v.nextMap i j hij,w.nextMap i j hij]
  rw [hx] at hv
  exact B.extend (v.exit_comm i) (w.exit_comm i) (w.exit_live i) (w.entry_live j)
    (w.join i j hij) hv
theorem know_ends (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    v.x i = w.x i ∧ v.y i = w.y i ∧ v.left (v.x i) = w.left (w.x i) ∧
      v.right (v.y i) = w.right (w.y i) := by
  have hd : v.dir i = w.dir i := congrArg (fun z => (z.2 i).1) e
  have h₁ := know_entry e i
  have h₂ := know_exit e i
  cases hdir : w.dir i <;>
    simp only [entry,exitPt,enterMap,exitMap,Graph.front,Graph.back,hd,hdir,↓reduceIte] at h₁ h₂ <;>
    tauto
theorem decode (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    G v.draw (a (w.x i)) = G w.draw (a (w.x i)) ∧
    G v.draw (w.left (w.x i)) = G w.draw (w.left (w.x i)) ∧
    H v.draw (c (w.y i)) = H w.draw (c (w.y i)) ∧
    H v.draw (w.right (w.y i)) = H w.draw (w.right (w.y i)) := by
  obtain ⟨hx,hy,hl,hr⟩ := know_ends e i
  have he : G v.draw (a (v.x i)) = G w.draw (a (w.x i)) := congrArg (fun z => (z.2 i).2.1) e
  have hf : G v.draw (v.left (v.x i)) = G w.draw (w.left (w.x i)) :=
    congrArg (fun z => (z.2 i).2.2.1) e
  exact ⟨by rwa [hx] at he,by rwa [hl] at hf,by rw [← hy,v.main,he,hy,w.main],
    by rw [← hr,v.alt,hf,hr,w.alt]⟩
theorem rare [Fintype Ω] {p : Dist Ω} (L : Scale (Fintype.card V) t m s)
    (hg : PairSpread p G H (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (travelEvent B s G H a b c) ≤ 1/10 := by
  let q : ℝ := 4/(Fintype.card V:ℝ)
  have hs : 0 < s := lt_of_lt_of_le (by decide) L.path
  have hl : (Fintype.card (Name V s t m):ℝ) * (q^(2*s)*q^(2*s)) ≤ 1/10 := by
    have he : (Fintype.card (Name V s t m):ℝ) =
        (Fintype.card V:ℝ)^2 * (4*(Fintype.card V:ℝ)^3*t*m)^s := by
      simp only [Name,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      apply congrArg₂ (· * ·)
      · ring
      exact congrArg (fun z : ℝ => z^s) (by ring)
    rw [he]
    exact L.path_num
  refine le_trans (p.coded (fun w : Travel B s G H a b c => w.draw) (name hs L.bands L.bin)
    (fun _ h => h) (show 0 ≤ q^(2*s)*q^(2*s) by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.left w.x
  let y := arrowInputs c w.right w.y
  have ht : Fintype.card (Fin s ⊕ Fin s) = 2*s := by simp [two_mul]
  have he := hg.both (ht.le.trans (by omega)) (ht.le.trans (by omega))
    x (fun i => G w.draw (x i)) y (fun i => H w.draw (y i))
    (arrowInputs_inj w.ix w.fx) (arrowInputs_inj w.iy w.fy)
  rw [ht] at he
  refine (p.bound ?_).trans he
  rintro u ⟨v,rfl,e⟩
  constructor <;> rintro (i|i)
  · exact (decode e i).1
  · exact (decode e i).2.1
  · exact (decode e i).2.2.1
  · exact (decode e i).2.2.2
end Travel
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Finset Real
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] {h : Perm V} {m t s : ℕ} {B : Bins h t m} {X Y a a' b c c' : Perm V} {D F : Finset V}
structure Sound (B : Bins h t m) (s : ℕ) (F : Finset V) (X Y : Perm V) : Prop where
  first : B.stable F X
  second : B.stable F Y
  sparse : B.sparse s F X Y
theorem marked_path (L : Scale (Fintype.card V) t m s) (hf : F.card = K*t)
    (hg : Sound B s F X Y) (hd : Eligible h t m F X Y a a' c c' D) :
    ∃ (e : Fin s → V) (d : Fin s → Bool),
      Graph.Route D (fun z => B.pick (X z)) (fun z => B.pick (Y z)) e d := by
  have hcover (z) (hz : z ∈ D) :
      Sum.inl (B.pick (X z)) ∈ B.vertices ∧ Sum.inr (B.pick (Y z)) ∈ B.vertices :=
    ⟨inl_mem_disjSum.mpr (B.assigned _ (hd.left z hz)).1,
      inr_mem_disjSum.mpr (B.assigned _ (hd.right z hz)).1⟩
  have hcard : 4*s + 4*B.vertices.card ≤ D.card := by
    have hh := hd.size
    have hv := B.vertices_bound L
    have hs := L.spare
    unfold K at hf
    omega
  refine Graph.route hcover hcard ((by decide : 0 < 10).trans_le L.path) ?_
  intro U hU hcap
  apply lt_of_le_of_lt _ (hg.sparse U hU hcap)
  apply card_le_card
  intro z hz
  obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hd.sub hz,mem_filter.mpr ⟨hd.left z hz,hx⟩,
    mem_filter.mpr ⟨hd.right z hz,hy⟩⟩
def suspect (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V)
    (a b c : Perm V) (u : Ω) : Prop :=
  starEvent B G a b u ∨ starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u
theorem detect (L : Scale (Fintype.card V) t m s) (hf : F.card = K*t)
    (hg : Sound B s F X Y) (hd : Eligible h t m F X Y a a' c c' D)
    (ha : a'*h = h*a') (hc : c'*h = h*c') (he : a ≠ a' ∨ c ≠ c')
    {G H : Ω → Perm V} {u : Ω}
    (hm : ∀ z ∈ F, H u (c (Y z)) = b (G u (a (X z))))
    (hw : ∀ z ∈ F, H u (c' (Y z)) = G u (a' (X z))) :
    suspect B s G H a b c u := by
  have hs : 10*B.centres.card ≤ D.card := by
    have hh := hd.size
    have hv := B.size L
    unfold K at hf
    omega
  have hp : 0 < D.card := by
    have hh := hd.size
    have hx : 0 < F.card := hf.symm ▸ Nat.mul_pos K_pos L.bands
    omega
  by_cases h₁ : c = c'
  · have he' := he.resolve_right (not_not.mpr h₁)
    obtain ⟨e,hi,hd',hbox⟩ := B.star_points X hs hp hd.left
    refine .inl ⟨⟨u,a',fun i => X (e i),ha,fun i => hd.left _ (hd' i),hbox,?_,
      X.injective.comp hi,fun i j => hd.first he' _ (hd' i) _ (hd' j)⟩,rfl⟩
    intro i
    have hx := hd.sub (hd' i)
    rw [← hw _ hx,← h₁,hm _ hx]
  by_cases h₂ : a = a'
  · obtain ⟨e,hi,hd',hbox⟩ := B.star_points Y hs hp hd.right
    refine .inr (.inl ⟨⟨u,c',fun i => Y (e i),hc,fun i => hd.right _ (hd' i),hbox,?_,
      Y.injective.comp hi,fun i j => hd.second h₁ _ (hd' i) _ (hd' j)⟩,rfl⟩)
    intro i
    have hx := hd.sub (hd' i)
    rw [hw _ hx,← h₂,hm _ hx]
    exact (b.symm_apply_apply _).symm
  obtain ⟨e,d,hpath⟩ := marked_path L hf hg hd
  refine .inr (.inr ⟨⟨u,a',c',fun i => X (e i),fun i => Y (e i),d,ha,hc,
    fun i => hd.left _ (hpath.edges i),fun i => hd.right _ (hpath.edges i),
    fun i => hm _ (hd.sub (hpath.edges i)),fun i => hw _ (hd.sub (hpath.edges i)),
    X.injective.comp hpath.injective,Y.injective.comp hpath.injective,
    fun i j => hd.first h₂ _ (hpath.edges i) _ (hpath.edges j),
    fun i j => hd.second h₁ _ (hpath.edges i) _ (hpath.edges j),
    hpath.turn,hpath.matchBox⟩,rfl⟩)
theorem sound_failure [Fintype Ω] {p : Dist Ω} {G H : Ω → Perm V}
    (B : Bins h t m) (ht : Threshold h t) (L : Scale (Fintype.card V) t m s)
    (hf : F.card = K*t)
    (hp : PairSpread p G H (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (fun u => ¬ Sound B s F (G u) (H u)) ≤ 3/10 := by
  let f (u : Ω) := ¬ B.stable F (G u)
  let g (u : Ω) := ¬ B.stable F (H u)
  let r (u : Ω) := ¬ B.sparse s F (G u) (H u)
  have h₁ : p.mass f ≤ 1/10 := B.unstable ht L hp.fst hf
  have h₂ : p.mass g ≤ 1/10 := B.unstable ht L hp.snd hf
  have h₃ : p.mass r ≤ 1/10 :=
    (B.density_bound hp (by positivity) ((by decide : 0 < 10).trans_le L.path) F).trans
      (L.sparse_num (B.vertices_bound L) hf)
  have hh : p.mass (fun u => g u ∨ r u) ≤ p.mass g + p.mass r := p.union fun _ h => h
  refine (p.union (Q := f) (R := fun u => g u ∨ r u) ?_).trans ?_
  · intro u hu
    by_contra! H'
    exact hu ⟨by simpa [f] using H'.1,by simpa [g] using H'.2.1,by simpa [r] using H'.2.2⟩
  linarith only [h₁,h₂,h₃,hh]
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Finset Real
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] {h : Perm V} {m t s : ℕ} {B : Bins h t m} {G H : Ω → Perm V} {a b c : Perm V} {p : Dist Ω}
theorem Star.root_bound (L : Scale (Fintype.card V) t m s)
    (hg : Spread p G (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (starEvent B G a b) ≤ 1/100 := by
  let n := Fintype.card V
  let C := (V × Fin t) × (Fin 10 → Fin (2*m) × V)
  let f (w : Star B G a b) : C :=
    ((w.x 0,className h L.bands (w.x 0) (w.alt (w.x 0))),(name L.bin w).2)
  let q : ℝ := 4/(n:ℝ)
  have hl : (Fintype.card C:ℝ) * q^20 ≤ 1/100 := by
    have he : (Fintype.card C:ℝ) = ((n:ℝ)*t) * (2*m*n:ℝ)^10 := by simp [C,n]
    have ht : (10:ℝ)*t ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_right t (by norm_num [K] : 10 ≤ K)).trans L.cap
    have ht' : (n:ℝ)*t ≤ (n:ℝ)^2/10 := by
      linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]
    rw [he]
    calc
      _ ≤ ((n:ℝ)^2/10) * (2*m*n:ℝ)^10 * q^20 := by gcongr
      _ = ((n:ℝ)^2 * (2*m*n:ℝ)^10 * q^20)/10 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right L.star_num (by norm_num : (0:ℝ) ≤ 10)).trans_eq
        (by norm_num)
  refine le_trans (p.coded (fun w : Star B G a b => w.draw) f
    (fun _ h => h) (show 0 ≤ q^20 by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.alt w.x
  let y := fun i => G w.draw (x i)
  have ht : Fintype.card (Fin 10 ⊕ Fin 10) = 20 := by simp
  have hu := hg (ht.le.trans (by have := L.path; omega)) x y (arrowInputs_inj w.inj w.free)
  rw [ht] at hu
  refine (p.bound ?_).trans hu
  rintro u ⟨v,rfl,e⟩
  have h₁ : v.x 0 = w.x 0 := congrArg (fun z => z.1.1) e
  have h₂ : className h L.bands (v.x 0) (v.alt (v.x 0)) =
      className h L.bands (w.x 0) (w.alt (w.x 0)) := congrArg (fun z => z.1.2) e
  rw [h₁] at h₂
  have h₃ := className_inj L.bands v.commute w.commute (w.live 0) h₂
  have he : name L.bin v = name L.bin w := Prod.ext
    (Prod.ext h₁ (by change v.alt (v.x 0) = w.alt (w.x 0); rwa [h₁])) (congrArg (fun z : C => z.2) e)
  rintro (i|i)
  · exact (decode he i).1
  exact (decode he i).2
theorem suspect_rare (L : Scale (Fintype.card V) t m s)
    (hg : PairSpread p G H (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (suspect B s G H a b c) ≤ 1/5 := by
  have hr := p.union (Q := starEvent B H c b⁻¹) (R := travelEvent B s G H a b c)
    (P := fun u => starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u) (fun _ h => h)
  refine (p.union (Q := starEvent B G a b)
    (R := fun u => starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u)
    (fun _ h => h)).trans ?_
  have he := add_le_add (Star.root_bound (B := B) (a := a) (b := b) L hg.fst)
    (hr.trans (add_le_add (Star.root_bound L hg.snd) (Travel.rare L hg)))
  exact he.trans (by norm_num)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Finset Real WordBall Law
noncomputable section
abbrev Connector (V : Type) := Perm V × Perm V
variable {V : Type} [Fintype V] [DecidableEq V] {h : Perm V} {t m s : ℕ} {B : Bins h t m} {A C : Finset (Perm V)}
abbrev Triple (A C : Finset (Perm V)) := ↥A × ↥C × ↥A
def word (u : Connector V) (d : Triple A C) : Perm V :=
  (u.2 * d.2.2.val)⁻¹ * (d.2.1.val * (u.1 * d.1.val))
def uniqueGood (B : Bins h t m) (s : ℕ) (F : ↥C → Finset V)
    (u : Connector V) (d : Triple A C) : Prop :=
  Sound B s (F d.2.1) (u.1 * d.1.val)⁻¹ (u.2 * d.2.2.val)⁻¹ ∧
  ¬ suspect B s Prod.fst Prod.snd d.1.val d.2.1.val d.2.2.val u
theorem many_unique {p : Prob V} (B : Bins h t m)
    (L : Scale (Fintype.card V) t m s) (ht : Threshold h t)
    (hp : PairSpread (pair p) Prod.fst Prod.snd (4*s) (4/(Fintype.card V:ℝ)))
    {F : ↥C → Finset V} (hf : ∀ b, (F b).card = K*t) (d : Triple A C) :
    1/2 ≤ (pair p).mass (fun u => uniqueGood B s F u d) := by
  let U := fun u : Connector V => Sound B s (F d.2.1) (u.1 * d.1.val)⁻¹ (u.2 * d.2.2.val)⁻¹
  let R := suspect B s Prod.fst Prod.snd d.1.val d.2.1.val d.2.2.val
  have hu : (pair p).mass (fun u => ¬ U u) ≤ 3/10 :=
    sound_failure B ht L (hf _) (pair_inv hp (by positivity) _ _)
  have hr : (pair p).mass R ≤ 1/5 := suspect_rare L hp
  have he := (pair p).fail (fun u => uniqueGood B s F u d)
  have hh := (pair p).union (P := fun u => ¬ uniqueGood B s F u d)
    (Q := fun u => ¬ U u) (R := R) (by
      intro u h'
      by_cases e : U u
      · exact .inr (of_not_not fun hn => h' ⟨e,hn⟩)
      exact .inl e)
  linarith only [hu,hr,he,hh]
omit [Fintype V] [DecidableEq V] in
theorem true_arrow {u : Connector V} {d : Triple A C} {x y : V}
    (e : word u d x = y) :
    u.2 (d.2.2.val y) = d.2.1.val (u.1 (d.1.val x)) :=
  ((u.2 * d.2.2.val).symm_apply_eq.mp e).symm
omit [Fintype V] [DecidableEq V] in
theorem marked_arrow {u : Connector V} {d e : Triple A C} (he : word u d = word u e)
    (z : V) (hz : e.2.1.val z = z) :
    let x := (u.1 * e.1.val)⁻¹ z
    let y := (u.2 * e.2.2.val)⁻¹ z
    u.2 (d.2.2.val y) = d.2.1.val (u.1 (d.1.val x)) := by
  intro x y
  apply true_arrow (u := u) (d := d)
  rw [he]
  have hx : (u.1 * e.1.val) x = z := (u.1 * e.1.val).apply_symm_apply _
  change (u.2 * e.2.2.val)⁻¹ (e.2.1.val ((u.1 * e.1.val) x)) = _
  rw [hx,hz]
omit [Fintype V] [DecidableEq V] in
theorem endpoints_equal {u : Connector V} {d e : Triple A C}
    (he : word u d = word u e) (hl : d.1.val = e.1.val) (hr : d.2.2.val = e.2.2.val) : d = e := by
  unfold word at he
  rw [hl,hr] at he
  exact Prod.ext (Subtype.ext hl)
    (Prod.ext (Subtype.ext (mul_right_cancel (mul_left_cancel he))) (Subtype.ext hr))
theorem unique_inj (L : Scale (Fintype.card V) t m s) {F : ↥C → Finset V}
    (hf : ∀ b, (F b).card = K*t) (hfix : ∀ b, ∀ z ∈ F b, b.val z = z)
    (hm : ∀ a ∈ A, a*h = h*a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 200000*(agree a b).card ≤ Fintype.card V)
    {u : Connector V} {d e : Triple A C}
    (hd : uniqueGood B s F u d) (he : uniqueGood B s F u e)
    (hword : word u d = word u e) : d = e := by
  by_cases hends : d.1.val = e.1.val ∧ d.2.2.val = e.2.2.val
  · exact endpoints_equal hword hends.1 hends.2
  obtain ⟨D,hD⟩ := B.thin L (hf e.2.1) he.1.first he.1.second
    (hm _ d.1.property) (hm _ e.1.property) (hm _ d.2.2.property) (hm _ e.2.2.property)
    (hsep _ d.1.property _ e.1.property) (hsep _ d.2.2.property _ e.2.2.property)
  refine False.elim (hd.2 (detect L (hf e.2.1) he.1 hD (hm _ e.1.property)
    (hm _ e.2.2.property) (not_and_or.mp hends) ?_ ?_))
  · intro z hz
    exact marked_arrow hword z (hfix _ _ hz)
  intro z _
  exact ((u.2 * e.2.2.val).apply_symm_apply z).trans ((u.1 * e.1.val).apply_symm_apply z).symm
theorem product_count {p : Prob V} (B : Bins h t m)
    (L : Scale (Fintype.card V) t m s) (ht : Threshold h t)
    (hp : PairSpread (pair p) Prod.fst Prod.snd (4*s) (4/(Fintype.card V:ℝ)))
    {F : ↥C → Finset V} (hf : ∀ b, (F b).card = K*t) (hfix : ∀ b, ∀ z ∈ F b, b.val z = z)
    (hm : ∀ a ∈ A, a*h = h*a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 200000*(agree a b).card ≤ Fintype.card V)
    {T : Finset (Perm V)} (hw : ∀ u, (pair p).w u ≠ 0 → ∀ d : Triple A C, word u d ∈ T) :
    A.card*C.card*A.card ≤ 2*T.card := by
  classical
  obtain ⟨u,hu,hsize⟩ := (pair p).large (fun u (d : Triple A C) => uniqueGood B s F u d)
    (many_unique B L ht hp hf)
  let D := univ.filter fun d : Triple A C => uniqueGood B s F u d
  have he : D.card ≤ T.card := by
    apply card_le_card_of_injOn (word u) (fun _ _ => hw u hu _)
    intro d hd e he
    exact unique_inj L hf hfix hm hsep (mem_filter.mp hd).2 (mem_filter.mp he).2
  simp only [Triple,Fintype.card_prod,Fintype.card_coe] at hsize
  rw [mul_assoc A.card]
  exact hsize.trans (Nat.mul_le_mul_left _ he)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
open Equiv Real Finset WordBall Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ} {ρ : ℝ} {a h : Perm V}
theorem orbit_marks {d : ℕ} (hd : d ≤ PolyDiam.fixed h) (v : ↥(orbit S W h)) :
    ∃ F : Finset V, F.card = d ∧ ∀ z ∈ F, v.val z = z := by
  obtain ⟨E,he,hc⟩ := exists_subset_card_eq
    (show d ≤ (univ.filter fun x => h x = x).card from hd)
  obtain ⟨g,_,hg⟩ := mem_image.mp v.property
  refine ⟨E.image g,(card_image_of_injective _ g.injective).trans hc,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [← hg,Perm.mul_apply,Perm.mul_apply,show g⁻¹ (g x) = x from g.symm_apply_apply _,
    (mem_filter.mp (he hx)).2]
theorem word_length {p : Prob V} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hh : h ∈ ball S W)
    (hp : p.Supported S W) (u : Connector V) (hu : (pair p).w u ≠ 0)
    (d : Triple (central S W a) (orbit S W h)) : word u d ∈ ball S (30*W) := by
  have h₁ := hp u.1 (fun ht => hu (by simp [pair,ht]))
  have h₂ := hp u.2 (fun ht => hu (by simp [pair,ht]))
  have hm : d.2.1.val ∈ ball S (W+W+W) := by
    obtain ⟨g,hg,he⟩ := mem_image.mp d.2.1.property
    rw [← he]
    exact WordBall.mul_mem (WordBall.mul_mem hg hh) (inv_mem hs hg)
  exact ball_mono (by omega : W+8*W+(W+W+W+(W+8*W)) ≤ 30*W)
    (WordBall.mul_mem (inv_mem hs (WordBall.mul_mem h₂ (mem_filter.mp d.2.2.property).1))
      (WordBall.mul_mem hm (WordBall.mul_mem h₁ (mem_filter.mp d.1.property).1)))
theorem query_product (H : Sparse S U W k b ρ) : Product S W := by
  intro a t ht h hh hf
  have hn : 1000 ≤ Fintype.card V := le_trans (by decide) H.frame.degree
  obtain ⟨m,s,L,hscale⟩ := choose_scale ht hn (log_floor H.frame.logs H.frame.pos)
  obtain ⟨B⟩ := make_bins a t m L.bin
  obtain ⟨p,hp,hprec⟩ := H.precision
  have hq := precise_spread hprec (hscale.trans H.lower) ((by decide : 0 < 1000).trans_le hn) L.room
  choose F hF hfix using orbit_marks (S := S) (W := W) hf
  exact product_count B L ht hq hF hfix
    (fun _ hg => (mem_filter.mp hg).2)
    (fun _ hg _ hh => separated H (mem_filter.mp hg).1 (mem_filter.mp hh).1)
    (word_length H.frame.symm hh hp)
end
end PolyDiam.Short
end
section
namespace PolyDiam.Short
theorem product_step : ProductStep 0 := by
  intro X _ _ S U W k _ H
  exact query_product H
theorem list_step : ListStep powerBudget 0 rho := step_of_product product_step
end PolyDiam.Short
end
end BabaiDiameter
end

open Finset Real Equiv BabaiDiameter BabaiDiameter.WordBall BabaiDiameter.Hexagon.Induct
  BabaiDiameter.PolyDiam in
theorem BabaiDiameter.Br.K3_of {B M d : ℕ} {ρ : ℝ} (hr : ρ = 1 / 10 ^ 746)
    (hd : SparseStep B M d ρ) :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1.H3 := by
  refine ⟨d + ⌈exp (exp 100000)⌉₊ + B + M, ?_⟩
  intro V _ _ S U W k n m b P hC hU hUW hs h9 hv' hl hmk hk ht hE hg hF
  have h0 : exp (exp 100000) ≤ Fintype.card V :=
    Nat.ceil_le.mp (le_trans (by omega) hC)
  have h := Br.start_of h0 hU hs h9 hv' hl
  have hn : 1 ≤ Fintype.card V := le_trans (by decide) h.frame.nine_le
  obtain ⟨w, ⟨h1, h2, h3⟩, h4⟩ := hE
  have hx : Sparse S U W k B ρ := {
    toStart := h
    budget := (Nat.mul_le_mul_left U (Nat.pow_le_pow_right hn (by omega))).trans hUW
    lower := hmk
    upper := hk
    smallT := (Br.gate_iff h.frame.pos).mpr ht
    precision := (Br.exact_iff _ _ _).mpr ⟨w, fun g => ⟨h1 g, h4 g⟩, h2, h3⟩
    growth := by simpa only [Br.ball_eq, hr] using hg
    few := by
      rw [Br.many_iff]
      rintro ⟨g, a1, a2, a3⟩
      exact absurd (hF g a1 a2) (not_lt.mpr a3) }
  obtain ⟨w', a1, a2, a3⟩ := (Br.exact_iff _ _ _).mp
    ((hd S U W k (le_trans (by omega) hC) hx).mono (Nat.mul_le_mul_right W (by omega) :
      M * W ≤ (d + ⌈exp (exp 100000)⌉₊ + B + M) * W))
  exact ⟨w', ⟨fun g => (a1 g).1, a2, a3⟩, fun g => (a1 g).2⟩

theorem OMA.solution :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1.H3 := by
  have hρ : BabaiDiameter.PolyDiam.Short.rho ≤ (1 : ℝ) / 1000 := by
    rw [BabaiDiameter.PolyDiam.Short.rho, BabaiDiameter.PolyDiam.Short.big746]; norm_num
  obtain ⟨d, hd⟩ := BabaiDiameter.PolyDiam.sparse_step hρ BabaiDiameter.PolyDiam.Short.list_step
    BabaiDiameter.PolyDiam.Switch.verified
  exact BabaiDiameter.Br.K3_of rfl hd

