import OMAStatements.S_wp_grunbaum_nash_williams_conjecture

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/


namespace List.IsChain
lemma subseg {α : Type*} {R : α → α → Prop} {l l' : List α}
    (h : l.IsChain R) (h' : l' <:+: l) : l'.IsChain R := by
  rcases h' with ⟨s, t, rfl⟩
  exact (List.isChain_append.1 (List.isChain_append.1 h).1).2.1
end List.IsChain

-- === MOD 0: GNW.Embedding ===
section
open Equiv Function
namespace GNW
public structure CMap (D : Type*) where
  σ : Perm D
  α : Perm D
  α_α : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d
namespace CMap
variable {D : Type*} (M : CMap D)
public def φ : Perm D := M.σ * M.α
@[simp] lemma φ_apply (d : D) : M.φ d = M.σ (M.α d) := rfl
@[simp] lemma α_α' (d : D) : M.α (M.α d) = d := M.α_α d
lemma α_symm_apply (d : D) : M.α.symm d = M.α d := by
  apply M.α.injective; simp
public def vertexSetoid : Setoid D := Perm.SameCycle.setoid M.σ
public def edgeSetoid : Setoid D := Perm.SameCycle.setoid M.α
public def faceSetoid : Setoid D := Perm.SameCycle.setoid M.φ
public def Vertex : Type _ := Quotient M.vertexSetoid
public def Edge : Type _ := Quotient M.edgeSetoid
public def Face : Type _ := Quotient M.faceSetoid
public def vert (d : D) : M.Vertex := Quotient.mk M.vertexSetoid d
public def head (d : D) : M.Vertex := M.vert (M.α d)
public def edge (d : D) : M.Edge := Quotient.mk M.edgeSetoid d
public def face (d : D) : M.Face := Quotient.mk M.faceSetoid d
public def cornerFace (c : D) : M.Face := M.face (M.σ c)
lemma vert_eq_iff (d e : D) : M.vert d = M.vert e ↔ M.σ.SameCycle d e := Quotient.eq
lemma edge_eq_iff (d e : D) : M.edge d = M.edge e ↔ M.α.SameCycle d e := Quotient.eq
lemma face_eq_iff (d e : D) : M.face d = M.face e ↔ M.φ.SameCycle d e := Quotient.eq
@[simp] lemma vert_σ (d : D) : M.vert (M.σ d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)
@[simp] lemma face_φ (d : D) : M.face (M.φ d) = M.face d :=
  (M.face_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)
@[simp] lemma edge_α (d : D) : M.edge (M.α d) = M.edge d :=
  (M.edge_eq_iff _ _).2 (Perm.SameCycle.refl _ _ |>.apply_left)
lemma face_α_eq_face_σ (c : D) : M.face (M.α c) = M.face (M.σ c) := by
  rw [← M.face_φ (M.α c)]; simp
lemma cornerFace_eq (c : D) : M.cornerFace c = M.face (M.α c) :=
  (M.face_α_eq_face_σ c).symm
lemma vert_surjective : Surjective M.vert := Quotient.mk_surjective
lemma face_surjective : Surjective M.face := Quotient.mk_surjective
lemma edge_surjective : Surjective M.edge := Quotient.mk_surjective
section Finite
variable [Fintype D] [DecidableEq D]
public instance : DecidableRel M.vertexSetoid.r := Perm.instDecidableRelSameCycle M.σ
public instance : DecidableRel M.edgeSetoid.r := Perm.instDecidableRelSameCycle M.α
public instance : DecidableRel M.faceSetoid.r := Perm.instDecidableRelSameCycle M.φ
public instance : Fintype M.Vertex := Quotient.fintype _
public instance : Fintype M.Edge := Quotient.fintype _
public instance : Fintype M.Face := Quotient.fintype _
public instance : DecidableEq M.Vertex := Quotient.decidableEq
public instance : DecidableEq M.Edge := Quotient.decidableEq
public instance : DecidableEq M.Face := Quotient.decidableEq
end Finite
public noncomputable def numV : ℕ := Nat.card M.Vertex
public noncomputable def numE : ℕ := Nat.card M.Edge
public noncomputable def numF : ℕ := Nat.card M.Face
public noncomputable def euler : ℤ := (M.numV : ℤ) - M.numE + M.numF
public def Connected : Prop :=
  ∀ d e : D, Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e
public def IsSphere : Prop := M.Connected ∧ M.euler = 2
public def IsTorus : Prop := M.Connected ∧ M.euler = 0
public def Adj (v w : M.Vertex) : Prop := ∃ d : D, M.vert d = v ∧ M.head d = w
section Split
variable [DecidableEq D]
public def splitCorners (cs : List (D × D)) : CMap D where
  σ := M.σ * (cs.map fun p => swap p.1 p.2).prod
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne
@[simp] lemma splitCorners_α (cs : List (D × D)) : (M.splitCorners cs).α = M.α := rfl
@[simp] lemma splitCorners_nil : M.splitCorners [] = M := by
  cases M; simp [splitCorners]
end Split
public structure VFCurve (n : ℕ) where
  inC : Fin (n + 1) → D
  outC : Fin (n + 1) → D
  same_vertex : ∀ i, M.σ.SameCycle (inC i) (outC i)
  ne : ∀ i, inC i ≠ outC i
  same_face : ∀ i, M.cornerFace (outC i) = M.cornerFace (inC (i + 1))
namespace VFCurve
variable {M} {n : ℕ} (S : M.VFCurve n)
public def vertex (i : Fin (n + 1)) : M.Vertex := M.vert (S.inC i)
public def face (i : Fin (n + 1)) : M.Face := M.cornerFace (S.outC i)
public def IsSimple : Prop := Injective S.vertex ∧ Injective S.face
public def pairs : List (D × D) := (List.finRange (n + 1)).map fun i => (S.inC i, S.outC i)
public def cut [DecidableEq D] : CMap D := M.splitCorners S.pairs
end VFCurve
end CMap
end GNW
namespace SimpleGraph
open GNW
variable {V : Type*} (G : SimpleGraph V)
public def dartSymmPerm : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm
public structure RotationSystem where
  σ : Perm G.Dart
  fst_σ : ∀ d, (σ d).fst = d.fst
  sameCycle : ∀ d e : G.Dart, d.fst = e.fst → σ.SameCycle d e
namespace RotationSystem
variable {G} (ρ : G.RotationSystem)
public def toCMap : CMap G.Dart where
  σ := ρ.σ
  α := G.dartSymmPerm
  α_α := Dart.symm_symm
  α_ne := fun d => Dart.symm_ne d
public noncomputable def numFaces : ℕ := ρ.toCMap.numF
public noncomputable def euler : ℤ :=
  (Nat.card V : ℤ) - Nat.card G.edgeSet + ρ.numFaces
end RotationSystem
public def IsPlanar : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected ∧ ∃ ρ : H.RotationSystem, ρ.euler = 2
public def IsToroidal : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ H.Preconnected ∧ ∃ ρ : H.RotationSystem, 0 ≤ ρ.euler
public def IsKVertexConnected (k : ℕ) : Prop :=
  (k : ℕ∞) < ENat.card V ∧ ∀ S : Set V, S.encard < k → (G.induce Sᶜ).Connected
end SimpleGraph
end

-- === MOD 1: GNW.EmbeddingCount ===
section
open Equiv Function
namespace GNW
variable {α : Type*}
section Classes
variable [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
public def cls (z : α) : Finset α := Finset.univ.filter (R z)
variable {R}
lemma mem_cls {z w : α} : w ∈ cls R z ↔ R z w := by simp [cls]
lemma cls_eq_iff (hR : Equivalence R) {z w : α} : cls R z = cls R w ↔ R z w := by
  constructor
  · intro h
    have : w ∈ cls R w := mem_cls.2 (hR.refl w)
    rw [← h] at this
    exact mem_cls.1 this
  · intro h
    ext u
    simp only [mem_cls]
    exact ⟨fun h' => hR.trans (hR.symm h) h', fun h' => hR.trans h h'⟩
variable (R)
public def classes : Finset (Finset α) := Finset.univ.image (cls R)
public def avoidClasses (x y : α) : Finset (Finset α) :=
  (Finset.univ.filter fun z => ¬ R z x ∧ ¬ R z y).image (cls R)
variable {R}
lemma natCard_quotient (hR : Equivalence R) :
    Nat.card (Quotient (⟨R, hR⟩ : Setoid α)) = (classes R).card := by
  let f : Quotient (⟨R, hR⟩ : Setoid α) → {s // s ∈ classes R} :=
    Quotient.lift (fun z => ⟨cls R z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩)
      (fun a b h => Subtype.ext ((cls_eq_iff hR).2 h))
  have hf : Bijective f := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound ((cls_eq_iff hR).1 (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Quotient.mk _ z, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]
lemma card_classes (hR : Equivalence R) (x y : α) :
    (classes R).card = (avoidClasses R x y).card + (if R x y then 1 else 2) := by
  have hsplit : classes R = avoidClasses R x y ∪ {cls R x, cls R y} := by
    ext s
    simp only [classes, avoidClasses, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hx : R z x
      · exact Or.inr (Or.inl ((cls_eq_iff hR).2 hx))
      by_cases hy : R z y
      · exact Or.inr (Or.inr ((cls_eq_iff hR).2 hy))
      exact Or.inl ⟨z, ⟨hx, hy⟩, rfl⟩
    · rintro (⟨z, -, rfl⟩ | rfl | rfl)
      · exact ⟨z, rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  have hdisj : Disjoint (avoidClasses R x y) {cls R x, cls R y} := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [avoidClasses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs
    obtain ⟨z, ⟨hx, hy⟩, rfl⟩ := hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with h | h
    · exact hx ((cls_eq_iff hR).1 h)
    · exact hy ((cls_eq_iff hR).1 h)
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with h
  · rw [(cls_eq_iff hR).2 h]; simp
  · rw [Finset.card_pair]
    intro h'; exact h ((cls_eq_iff hR).1 h')
lemma avoidClasses_congr {S : α → α → Prop} [DecidableRel S] (x y : α)
    (hav : ∀ z, (¬ R z x ∧ ¬ R z y) ↔ (¬ S z x ∧ ¬ S z y))
    (hcls : ∀ z, ¬ R z x → ¬ R z y → ∀ w, R z w ↔ S z w) :
    avoidClasses R x y = avoidClasses S x y := by
  unfold avoidClasses
  rw [Finset.filter_congr (fun z _ => hav z)]
  apply Finset.image_congr
  intro z hz
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
  have hz' := (hav z).2 hz
  ext w
  simp only [mem_cls]
  exact hcls z hz'.1 hz'.2 w
end Classes
section Perm
open Equiv.Perm
variable [Fintype α] [DecidableEq α]
public noncomputable def numCycles (f : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid f))
lemma sameCycle_iff_nat {f : Perm α} {a b : α} : f.SameCycle a b ↔ ∃ n : ℕ, (f ^ n) a = b := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    exact ⟨i, hi⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa [zpow_natCast] using hn⟩
lemma sameCycle_equivalence (f : Perm α) : Equivalence f.SameCycle :=
  ⟨SameCycle.refl f, SameCycle.symm, SameCycle.trans⟩
lemma numCycles_eq_card (f : Perm α) :
    numCycles f = (classes f.SameCycle).card :=
  natCard_quotient (R := f.SameCycle) (sameCycle_equivalence f)
variable {f : Perm α} {x y : α}
lemma mul_swap_apply_of_ne {z : α} (hx : z ≠ x) (hy : z ≠ y) : (f * swap x y) z = f z := by
  simp [swap_apply_of_ne_of_ne hx hy]
lemma mul_swap_mul_swap (f : Perm α) (x y : α) : f * swap x y * swap x y = f := by
  rw [mul_assoc, swap_mul_self, mul_one]
lemma sameCycle_mul_swap_iff_of_avoid {z : α} (hzx : ¬ f.SameCycle z x) (hzy : ¬ f.SameCycle z y)
    (w : α) : (f * swap x y).SameCycle z w ↔ f.SameCycle z w := by
  have key : ∀ n : ℕ, ((f * swap x y) ^ n) z = (f ^ n) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      apply mul_swap_apply_of_ne
      · intro h; exact hzx ⟨n, by simpa [zpow_natCast] using h⟩
      · intro h; exact hzy ⟨n, by simpa [zpow_natCast] using h⟩
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [key]
lemma avoid_mul_swap_iff (z : α) :
    (¬ (f * swap x y).SameCycle z x ∧ ¬ (f * swap x y).SameCycle z y) ↔
      (¬ f.SameCycle z x ∧ ¬ f.SameCycle z y) := by
  constructor
  · rintro ⟨h1, h2⟩
    have e := sameCycle_mul_swap_iff_of_avoid (f := f * swap x y) (x := x) (y := y) h1 h2
    rw [mul_swap_mul_swap] at e
    exact ⟨fun h => h1 ((e x).1 h), fun h => h2 ((e y).1 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((sameCycle_mul_swap_iff_of_avoid h1 h2 x).1 h),
      fun h => h2 ((sameCycle_mul_swap_iff_of_avoid h1 h2 y).1 h)⟩
lemma exists_period (f : Perm α) (x : α) : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = x :=
  ⟨orderOf f, orderOf_pos f, by rw [pow_orderOf_eq_one]; rfl⟩
lemma pow_sub_apply_eq {f : Perm α} {x : α} {i k : ℕ} (hki : k ≤ i) (h : (f ^ i) x = (f ^ k) x) :
    (f ^ (i - k)) x = x := by
  have : (f ^ k) ((f ^ (i - k)) x) = (f ^ k) x := by
    rw [← mul_apply, ← pow_add, Nat.add_sub_cancel' hki, h]
  exact (f ^ k).injective this
lemma sameCycle_mul_swap_of_not (hxy : ¬ f.SameCycle x y) : (f * swap x y).SameCycle y x := by
  classical
  have hP := exists_period f x
  set L := Nat.find hP with hL
  have hLpos : 0 < L := (Nat.find_spec hP).1
  have hLx : (f ^ L) x = x := (Nat.find_spec hP).2
  have hmin : ∀ i, 0 < i → i < L → (f ^ i) x ≠ x := by
    intro i hi hiL h
    exact Nat.find_min hP hiL ⟨hi, h⟩
  have claim : ∀ i, 1 ≤ i → i ≤ L → ((f * swap x y) ^ i) y = (f ^ i) x := by
    intro i hi hiL
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · rw [pow_succ', mul_apply, ih hi0 (by omega), pow_succ', mul_apply (f := f)]
        apply mul_swap_apply_of_ne
        · exact hmin i hi0 (by omega)
        · intro h; exact hxy ⟨i, by simpa [zpow_natCast] using h⟩
  exact sameCycle_iff_nat.2 ⟨L, by rw [claim L hLpos le_rfl, hLx]⟩
lemma not_sameCycle_mul_swap_of_sameCycle (hne : x ≠ y) (hxy : f.SameCycle x y) :
    ¬ (f * swap x y).SameCycle x y := by
  classical
  have hP := exists_period f x
  set L := Nat.find hP with hL
  have hLpos : 0 < L := (Nat.find_spec hP).1
  have hLx : (f ^ L) x = x := (Nat.find_spec hP).2
  have hmin : ∀ i, 0 < i → i < L → (f ^ i) x ≠ x := by
    intro i hi hiL h
    exact Nat.find_min hP hiL ⟨hi, h⟩
  have hperiod : ∀ q r : ℕ, (f ^ (L * q + r)) x = (f ^ r) x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show L * (q + 1) + r = L + (L * q + r) by ring, pow_add, mul_apply, ih]
      rw [← mul_apply, ← pow_add, add_comm, pow_add, mul_apply, hLx]
  obtain ⟨k0, hk0⟩ := sameCycle_iff_nat.1 hxy
  set k := k0 % L with hk
  have hky : (f ^ k) x = y := by
    rw [← hk0, ← hperiod (k0 / L) k, hk, Nat.div_add_mod]
  have hkL : k < L := Nat.mod_lt _ hLpos
  have hk0' : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hky; simp at hky; exact absurd hky hne
    · exact h
  have inv : ∀ n : ℕ, ∃ i, k < i ∧ i ≤ L ∧ ((f * swap x y) ^ n) x = (f ^ i) x := by
    intro n
    induction n with
    | zero => exact ⟨L, hkL, le_rfl, by simp [hLx]⟩
    | succ n ih =>
      obtain ⟨i, hki, hiL, hi⟩ := ih
      rw [pow_succ', mul_apply, hi]
      rcases lt_or_eq_of_le hiL with hiL' | rfl
      · refine ⟨i + 1, by omega, by omega, ?_⟩
        rw [mul_swap_apply_of_ne, pow_succ', mul_apply]
        · exact hmin i (by omega) hiL'
        · intro h
          rw [← hky] at h
          exact hmin (i - k) (by omega) (by omega) (pow_sub_apply_eq hki.le h)
      · refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [hLx, mul_apply, swap_apply_left, ← hky, pow_succ', mul_apply]
  intro h
  obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
  obtain ⟨i, hki, hiL, hi⟩ := inv n
  rw [hn, ← hky] at hi
  have := pow_sub_apply_eq hki.le hi.symm
  exact hmin (i - k) (by omega) (by omega) this
theorem numCycles_mul_swap_of_sameCycle (hne : x ≠ y) (h : f.SameCycle x y) :
    numCycles (f * swap x y) = numCycles f + 1 := by
  rw [numCycles_eq_card, numCycles_eq_card,
    card_classes (sameCycle_equivalence (f * swap x y)) x y,
    card_classes (sameCycle_equivalence f) x y,
    avoidClasses_congr (S := f.SameCycle) x y avoid_mul_swap_iff
      (fun z h1 h2 w => by
        have h1' := ((avoid_mul_swap_iff z).1 ⟨h1, h2⟩)
        exact sameCycle_mul_swap_iff_of_avoid h1'.1 h1'.2 w)]
  simp only [not_sameCycle_mul_swap_of_sameCycle hne h, h, ite_true, ite_false]
theorem numCycles_mul_swap_of_not_sameCycle (h : ¬ f.SameCycle x y) :
    numCycles (f * swap x y) + 1 = numCycles f := by
  rw [numCycles_eq_card, numCycles_eq_card,
    card_classes (sameCycle_equivalence (f * swap x y)) x y,
    card_classes (sameCycle_equivalence f) x y,
    avoidClasses_congr (S := f.SameCycle) x y avoid_mul_swap_iff
      (fun z h1 h2 w => by
        have h1' := ((avoid_mul_swap_iff z).1 ⟨h1, h2⟩)
        exact sameCycle_mul_swap_iff_of_avoid h1'.1 h1'.2 w)]
  simp only [(sameCycle_mul_swap_of_not h).symm, h, ite_true, ite_false]
theorem sameCycle_mul_swap_iff_of_not (h : ¬ f.SameCycle x y) (z w : α) :
    (f * swap x y).SameCycle z w ↔
      f.SameCycle z w ∨ ((f.SameCycle z x ∨ f.SameCycle z y) ∧
        (f.SameCycle w x ∨ f.SameCycle w y)) := by
  have hxy' : (f * swap x y).SameCycle x y := (sameCycle_mul_swap_of_not h).symm
  have toX : ∀ u, (f.SameCycle u x ∨ f.SameCycle u y) → (f * swap x y).SameCycle u x := by
    intro u hu
    by_contra hcon
    have hcy : ¬ (f * swap x y).SameCycle u y := fun h' => hcon (h'.trans hxy'.symm)
    have := (avoid_mul_swap_iff u).1 ⟨hcon, hcy⟩
    rcases hu with hu | hu
    · exact this.1 hu
    · exact this.2 hu
  constructor
  · intro hzw
    by_cases hz : f.SameCycle z x ∨ f.SameCycle z y
    · right
      refine ⟨hz, ?_⟩
      by_contra hw
      push_neg at hw
      have hw' := (avoid_mul_swap_iff w).2 hw
      exact hw'.1 (hzw.symm.trans (toX z hz))
    · left
      push_neg at hz
      exact (sameCycle_mul_swap_iff_of_avoid hz.1 hz.2 w).1 hzw
  · rintro (hzw | ⟨hz, hw⟩)
    · by_cases hz : f.SameCycle z x ∨ f.SameCycle z y
      · have hw : f.SameCycle w x ∨ f.SameCycle w y := by
          rcases hz with hz | hz
          · exact Or.inl (hzw.symm.trans hz)
          · exact Or.inr (hzw.symm.trans hz)
        exact (toX z hz).trans (toX w hw).symm
      · push_neg at hz
        exact (sameCycle_mul_swap_iff_of_avoid hz.1 hz.2 w).2 hzw
    · exact (toX z hz).trans (toX w hw).symm
end Perm
end GNW
end

-- === MOD 2: GNW.EmbeddingEuler ===
section
open Equiv Function
namespace GNW
section PermFacts
open Equiv.Perm
variable {X : Type*} [Fintype X] [DecidableEq X]
lemma numCycles_one : numCycles (1 : Perm X) = Fintype.card X := by
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := X)]
  symm
  apply Nat.card_eq_of_bijective (Quotient.mk (SameCycle.setoid (1 : Perm X)))
  refine ⟨fun a b h => ?_, Quotient.mk_surjective⟩
  exact sameCycle_one.1 (Quotient.exact h)
lemma numCycles_le_card (f : Perm X) : numCycles f ≤ Fintype.card X := by
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := X)]
  exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
theorem sign_eq_neg_one_pow_add (f : Perm X) :
    Perm.sign f = (-1) ^ (Fintype.card X + numCycles f) := by
  induction f using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [numCycles_one, ← two_mul, pow_mul]
    simp
  | mul_swap f x y hxy ih =>
    rw [Perm.sign_mul, Perm.sign_swap hxy, ih]
    by_cases h : f.SameCycle x y
    · rw [numCycles_mul_swap_of_sameCycle hxy h, ← add_assoc, pow_succ]
    · have h' := numCycles_mul_swap_of_not_sameCycle h
      rw [← h', ← add_assoc, pow_succ, mul_assoc]
      simp
theorem sign_eq_neg_one_pow (f : Perm X) :
    Perm.sign f = (-1) ^ (Fintype.card X - numCycles f) := by
  rw [sign_eq_neg_one_pow_add]
  have h := numCycles_le_card f
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card X = numCycles f + k := ⟨_, (Nat.add_sub_cancel' h).symm⟩
  rw [hk, Nat.add_sub_cancel_left, add_comm (numCycles f) k, add_assoc, ← two_mul, pow_add,
    pow_mul]
  simp
theorem two_mul_numCycles_of_involutive (f : Perm X) (hff : ∀ a, f (f a) = a)
    (hne : ∀ a, f a ≠ a) : 2 * numCycles f = Fintype.card X := by
  classical
  have hpow : ∀ (n : ℕ) (a : X), (f ^ n) a = a ∨ (f ^ n) a = f a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [pow_succ', mul_apply]
      rcases ih a with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (hff a)
  have hsc : ∀ a b : X, f.SameCycle b a ↔ b = a ∨ b = f a := by
    intro a b
    rw [sameCycle_iff_nat]
    constructor
    · rintro ⟨n, hn⟩
      rcases hpow n b with h | h
      · exact Or.inl (h ▸ hn)
      · right; rw [← hn, h, hff]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [hff]⟩
  have hfib : ∀ q : Quotient (SameCycle.setoid f),
      (Finset.univ.filter fun b => Quotient.mk (SameCycle.setoid f) b = q).card = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      have : (Finset.univ.filter fun b => Quotient.mk (SameCycle.setoid f) b =
          Quotient.mk (SameCycle.setoid f) a) = {a, f a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [Quotient.eq]
        exact hsc a b
      rw [this, Finset.card_pair (hne a).symm]
  unfold numCycles
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := Quotient.mk (SameCycle.setoid f)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
public def orbRel (f g : Perm X) : X → X → Prop := Relation.EqvGen (fun a b => b = f a ∨ b = g a)
lemma orbRel_equivalence (f g : Perm X) : Equivalence (orbRel f g) :=
  Relation.EqvGen.is_equivalence _
public def orbSetoid (f g : Perm X) : Setoid X := ⟨orbRel f g, orbRel_equivalence f g⟩
public noncomputable def numOrbits (f g : Perm X) : ℕ := Nat.card (Quotient (orbSetoid f g))
variable {f g : Perm X}
lemma orbRel_left (a : X) : orbRel f g a (f a) := Relation.EqvGen.rel _ _ (Or.inl rfl)
lemma orbRel_right (a : X) : orbRel f g a (g a) := Relation.EqvGen.rel _ _ (Or.inr rfl)
lemma eqvGen_le {r : X → X → Prop} {S : X → X → Prop} (hS : Equivalence S)
    (h : ∀ a b, r a b → S a b) {a b : X} (hab : Relation.EqvGen r a b) : S a b := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl a => exact hS.refl a
  | symm a b _ ih => exact hS.symm ih
  | trans a b c _ _ ih1 ih2 => exact hS.trans ih1 ih2
lemma orbRel_of_sameCycle {h : Perm X} (hstep : ∀ c, orbRel f g c (h c)) {a b : X}
    (hab : h.SameCycle a b) : orbRel f g a b := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hab
  clear hab
  induction n with
  | zero => exact (orbRel_equivalence f g).refl a
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact (orbRel_equivalence f g).trans ih (hstep _)
lemma orbRel_of_sameCycle_mul {a b : X} (hab : (f * g).SameCycle a b) : orbRel f g a b :=
  orbRel_of_sameCycle (fun c => (orbRel_equivalence f g).trans (orbRel_right c)
    (orbRel_left (g c))) hab
lemma orbRel_of_sameCycle_right {a b : X} (hab : g.SameCycle a b) : orbRel f g a b :=
  orbRel_of_sameCycle orbRel_right hab
lemma numCycles_le_numOrbits_one (f : Perm X) : numCycles f ≤ numOrbits f 1 := by
  unfold numCycles numOrbits
  have hle : ∀ a b, orbRel f 1 a b → f.SameCycle a b := fun a b hab =>
    eqvGen_le (sameCycle_equivalence f) (fun a b h => by
      rcases h with h | h
      · rw [h]; exact (SameCycle.refl f a).apply_right
      · rw [h, Perm.one_apply]) hab
  exact Nat.card_le_card_of_surjective
    (Quotient.map' id (fun a b h => hle a b h) : Quotient (orbSetoid f 1) → _)
    (fun q => by
      induction q using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ a, rfl⟩)
section Step
variable {x y : X}
lemma orbRel_swap_step (hxy : g.SameCycle x y) :
    ∀ a b, orbRel f (g * swap x y) a b → orbRel f g a b := by
  intro a b hab
  have hR := orbRel_equivalence f g
  have hRxy : orbRel f g x y := orbRel_of_sameCycle_right hxy
  have hsw : ∀ c, orbRel f g c (swap x y c) := by
    intro c
    rcases eq_or_ne c x with rfl | hcx
    · rw [swap_apply_left]; exact hRxy
    rcases eq_or_ne c y with rfl | hcy
    · rw [swap_apply_right]; exact hR.symm hRxy
    rw [swap_apply_of_ne_of_ne hcx hcy]; exact hR.refl c
  refine eqvGen_le hR (fun c d hcd => ?_) hab
  rcases hcd with rfl | rfl
  · exact orbRel_left c
  · rw [mul_apply]; exact hR.trans (hsw c) (orbRel_right _)
lemma orbRel_le_merge (z w : X) (hzw : orbRel f g z w) :
    orbRel f (g * swap x y) z w ∨
      ((orbRel f (g * swap x y) z x ∨ orbRel f (g * swap x y) z y) ∧
        (orbRel f (g * swap x y) w x ∨ orbRel f (g * swap x y) w y)) := by
  set S := orbRel f (g * swap x y) with hSdef
  have hS : Equivalence S := orbRel_equivalence f _
  let T : X → X → Prop := fun z w => S z w ∨ ((S z x ∨ S z y) ∧ (S w x ∨ S w y))
  have hT : Equivalence T := by
    refine ⟨fun a => Or.inl (hS.refl a), ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩)
      · exact Or.inl (hS.symm h)
      · exact Or.inr ⟨h2, h1⟩
    · rintro a b c (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (hS.trans h h')
      · refine Or.inr ⟨?_, h2'⟩
        rcases h1' with h1' | h1'
        · exact Or.inl (hS.trans h h1')
        · exact Or.inr (hS.trans h h1')
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (hS.trans (hS.symm h') h2)
        · exact Or.inr (hS.trans (hS.symm h') h2)
      · exact Or.inr ⟨h1, h2'⟩
  refine eqvGen_le hT (fun c d hcd => ?_) hzw
  rcases hcd with rfl | rfl
  · exact Or.inl (orbRel_left c)
  ·
    have hg : g c = (g * swap x y) (swap x y c) := by simp
    rcases eq_or_ne c x with rfl | hcx
    · right
      refine ⟨Or.inl (hS.refl _), Or.inr ?_⟩
      rw [hg, swap_apply_left]
      exact hS.symm (orbRel_right _)
    rcases eq_or_ne c y with rfl | hcy
    · right
      refine ⟨Or.inr (hS.refl _), Or.inl ?_⟩
      rw [hg, swap_apply_right]
      exact hS.symm (orbRel_right _)
    left
    rw [hg, swap_apply_of_ne_of_ne hcx hcy]
    exact orbRel_right c
lemma numOrbits_eq_of_orbRel (hxy : g.SameCycle x y) (hS : orbRel f (g * swap x y) x y) :
    numOrbits f g = numOrbits f (g * swap x y) := by
  have heq : orbSetoid f g = orbSetoid f (g * swap x y) := by
    have hS' := orbRel_equivalence f (g * swap x y)
    ext a b
    show orbRel f g a b ↔ orbRel f (g * swap x y) a b
    constructor
    · intro h
      rcases orbRel_le_merge a b h with h | ⟨h1, h2⟩
      · exact h
      · have ha : orbRel f (g * swap x y) a x := by
          rcases h1 with h1 | h1
          · exact h1
          · exact hS'.trans h1 (hS'.symm hS)
        have hb : orbRel f (g * swap x y) b x := by
          rcases h2 with h2 | h2
          · exact h2
          · exact hS'.trans h2 (hS'.symm hS)
        exact hS'.trans ha (hS'.symm hb)
    · exact orbRel_swap_step hxy a b
  unfold numOrbits
  rw [heq]
lemma numOrbits_add_one_of_not_orbRel (hxy : g.SameCycle x y)
    (hS : ¬ orbRel f (g * swap x y) x y) :
    numOrbits f g + 1 = numOrbits f (g * swap x y) := by
  classical
  set S := orbRel f (g * swap x y) with hSdef
  have hSe : Equivalence S := orbRel_equivalence f _
  have hRe : Equivalence (orbRel f g) := orbRel_equivalence f g
  have hRxy : orbRel f g x y := orbRel_of_sameCycle_right hxy
  have hSR : ∀ a b, S a b → orbRel f g a b := orbRel_swap_step hxy
  unfold numOrbits
  rw [show orbSetoid f g = ⟨orbRel f g, hRe⟩ from rfl,
    show orbSetoid f (g * swap x y) = ⟨S, hSe⟩ from rfl,
    natCard_quotient hRe, natCard_quotient hSe, card_classes hRe x y, card_classes hSe x y]
  simp only [hRxy, hS, ↓reduceIte]
  have hav : ∀ z, (¬ orbRel f g z x ∧ ¬ orbRel f g z y) ↔ (¬ S z x ∧ ¬ S z y) := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (hSR _ _ h), fun h => h2 (hSR _ _ h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases orbRel_le_merge z x h with h | ⟨h', -⟩
        · exact h1 h
        · rcases h' with h' | h'
          · exact h1 h'
          · exact h2 h'
      · rcases orbRel_le_merge z y h with h | ⟨h', -⟩
        · exact h2 h
        · rcases h' with h' | h'
          · exact h1 h'
          · exact h2 h'
  have hcls : ∀ z, ¬ orbRel f g z x → ¬ orbRel f g z y → ∀ w, orbRel f g z w ↔ S z w := by
    intro z h1 h2 w
    constructor
    · intro h
      rcases orbRel_le_merge z w h with h | ⟨h', -⟩
      · exact h
      · rcases h' with h' | h'
        · exact absurd (hSR _ _ h') h1
        · exact absurd (hSR _ _ h') h2
    · exact hSR z w
  rw [avoidClasses_congr x y hav hcls]
end Step
theorem numCycles_add_le (f g : Perm X) :
    numCycles f + numCycles g + numCycles (f * g) ≤ Fintype.card X + 2 * numOrbits f g := by
  induction hm : Fintype.card X - numCycles g using Nat.strong_induction_on generalizing g with
  | _ m ih =>
    by_cases hg : g = 1
    · subst hg
      rw [numCycles_one, mul_one]
      have := numCycles_le_numOrbits_one f
      omega
    obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
      by_contra h
      exact hg (Perm.ext fun a => by
        by_contra ha
        exact h ⟨a, ha⟩)
    set y := g x with hy
    have hxy : x ≠ y := fun h => hx h.symm
    have hsc : g.SameCycle x y := ⟨1, by simp [hy]⟩
    have hc' : numCycles (g * swap x y) = numCycles g + 1 :=
      numCycles_mul_swap_of_sameCycle hxy hsc
    have hcard := numCycles_le_card (g * swap x y)
    have ih' := ih (Fintype.card X - numCycles (g * swap x y)) (by omega) (g * swap x y) rfl
    have hfg : f * g = f * (g * swap x y) * swap x y := by
      rw [mul_assoc, mul_assoc, swap_mul_self, mul_one]
    by_cases hS : orbRel f (g * swap x y) x y
    · have hk := numOrbits_eq_of_orbRel (f := f) hsc hS
      have hfc : numCycles (f * g) ≤ numCycles (f * (g * swap x y)) + 1 := by
        rw [hfg]
        by_cases h : (f * (g * swap x y)).SameCycle x y
        · rw [numCycles_mul_swap_of_sameCycle hxy h]
        · have := numCycles_mul_swap_of_not_sameCycle h
          omega
      omega
    · have hk := numOrbits_add_one_of_not_orbRel (f := f) hsc hS
      have hnot : ¬ (f * (g * swap x y)).SameCycle x y := fun h => hS (orbRel_of_sameCycle_mul h)
      have hfc : numCycles (f * g) + 1 = numCycles (f * (g * swap x y)) := by
        rw [hfg]; exact numCycles_mul_swap_of_not_sameCycle hnot
      omega
end PermFacts
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
lemma numV_eq : M.numV = numCycles M.σ := rfl
lemma numE_eq : M.numE = numCycles M.α := rfl
lemma numF_eq : M.numF = numCycles M.φ := rfl
theorem two_mul_numE : 2 * M.numE = Fintype.card D :=
  two_mul_numCycles_of_involutive M.α M.α_α M.α_ne
theorem even_euler : Even M.euler := by
  have hs : Perm.sign M.φ = Perm.sign M.σ * Perm.sign M.α := Perm.sign_mul _ _
  rw [sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, ← pow_add,
    ← M.numV_eq, ← M.numE_eq, ← M.numF_eq, ← M.two_mul_numE] at hs
  have hs' := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs'
  have hab : Even (2 * M.numE + M.numF) ↔
      Even (2 * M.numE + M.numV + (2 * M.numE + M.numE)) := by
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite] at hs'
    split_ifs at hs' with h1 h2 h2 <;> tauto
  clear hs hs'
  unfold euler
  simp only [Int.even_add, Int.even_sub, Int.even_coe_nat, Nat.even_add] at hab ⊢
  have h2 : Even (2 * M.numE) := even_two_mul _
  tauto
public noncomputable def numComponents : ℕ := numOrbits M.σ M.α
public def step (M : CMap D) (x y : D) : Prop := y = M.σ x ∨ y = M.α x
lemma reflTransGen_pow (f : Perm D) (hf : ∀ a, M.step a (f a)) (a : D) (n : ℕ) :
    Relation.ReflTransGen M.step a ((f ^ n) a) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (hf _)
lemma reflTransGen_symm_step {a b : D} (h : M.step a b) : Relation.ReflTransGen M.step b a := by
  have key : ∀ f : Perm D, (∀ c, M.step c (f c)) → ∀ c, Relation.ReflTransGen M.step (f c) c := by
    intro f hf c
    have hpos := orderOf_pos f
    have hpow := M.reflTransGen_pow f hf (f c) (orderOf f - 1)
    rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one] at hpow
  rcases h with rfl | rfl
  · exact key M.σ (fun c => Or.inl rfl) a
  · exact key M.α (fun c => Or.inr rfl) a
lemma reflTransGen_symm {a b : D} (h : Relation.ReflTransGen M.step a b) :
    Relation.ReflTransGen M.step b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact (M.reflTransGen_symm_step hcd).trans ih
lemma eqvGen_iff_reflTransGen (a b : D) :
    Relation.EqvGen M.step a b ↔ Relation.ReflTransGen M.step a b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Relation.ReflTransGen.single h
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact M.reflTransGen_symm ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hcd ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hcd)
lemma orbRel_eq_eqvGen : orbRel M.σ M.α = Relation.EqvGen M.step := rfl
theorem connected_iff_numComponents_le_one : M.Connected ↔ M.numComponents ≤ 1 := by
  unfold numComponents numOrbits
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  · intro h
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        show orbRel M.σ M.α a b
        rw [orbRel_eq_eqvGen, eqvGen_iff_reflTransGen]
        exact h a b
  · intro h a b
    have := Subsingleton.elim (Quotient.mk (orbSetoid M.σ M.α) a) (Quotient.mk _ b)
    have hab : orbRel M.σ M.α a b := Quotient.exact this
    rw [orbRel_eq_eqvGen, eqvGen_iff_reflTransGen] at hab
    exact hab
theorem connected_iff_numComponents_eq_one [Nonempty D] :
    M.Connected ↔ M.numComponents = 1 := by
  rw [connected_iff_numComponents_le_one]
  have : 0 < M.numComponents := by
    unfold numComponents numOrbits
    have : Nonempty (Quotient (orbSetoid M.σ M.α)) :=
      Nonempty.map (Quotient.mk _) inferInstance
    exact Nat.card_pos
  omega
theorem euler_le_two_mul_numComponents : M.euler ≤ 2 * M.numComponents := by
  have h := numCycles_add_le M.σ M.α
  have h2 := M.two_mul_numE
  rw [← M.numV_eq, ← M.numE_eq, show M.σ * M.α = M.φ from rfl, ← M.numF_eq] at h
  unfold euler numComponents
  omega
theorem Connected.euler_le_two {M : CMap D} (h : M.Connected) : M.euler ≤ 2 := by
  have h1 := (M.connected_iff_numComponents_le_one).1 h
  have h2 := M.euler_le_two_mul_numComponents
  omega
theorem Connected.euler_eq_two_or_le_zero {M : CMap D} (h : M.Connected) :
    M.euler = 2 ∨ M.euler ≤ 0 := by
  have h1 := h.euler_le_two
  obtain ⟨k, hk⟩ := M.even_euler
  omega
end CMap
end GNW
end

-- === MOD 3: GNW.EmbeddingRotation ===
section
open Equiv Function
namespace GNW
lemma sameCycle_invariant {α β : Type*} {f : Perm α} (P : α → β)
    (hP : ∀ x, P (f x) = P x) {x y : α} (h : f.SameCycle x y) : P x = P y := by
  have hn : ∀ n : ℕ, ∀ z, P ((f ^ n) z) = P z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ', Perm.mul_apply, hP, ih]
  obtain ⟨i, rfl⟩ := h
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast]
    have := hn n ((f ^ n)⁻¹ x)
    simpa using this
namespace CMap
variable {D : Type*} (M : CMap D)
lemma reach_σ_pow (d : D) (n : ℕ) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d ((M.σ ^ n) d) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (Or.inl rfl)
lemma reach_of_sameCycle_σ [Finite D] {d e : D} (h : M.σ.SameCycle d e) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e := by
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
  exact M.reach_σ_pow d n
lemma reach_α (d : D) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d (M.α d) :=
  Relation.ReflTransGen.single (Or.inr rfl)
end CMap
end GNW
namespace SimpleGraph
open GNW
namespace RotationSystem
variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)
@[simp] lemma toCMap_σ : ρ.toCMap.σ = ρ.σ := rfl
@[simp] lemma toCMap_α_apply (d : G.Dart) : ρ.toCMap.α d = d.symm := rfl
lemma fst_eq_of_sameCycle {d e : G.Dart} (h : ρ.σ.SameCycle d e) : d.fst = e.fst :=
  GNW.sameCycle_invariant (fun d : G.Dart => d.fst) ρ.fst_σ h
lemma sameCycle_iff_fst_eq (d e : G.Dart) : ρ.σ.SameCycle d e ↔ d.fst = e.fst :=
  ⟨ρ.fst_eq_of_sameCycle, ρ.sameCycle d e⟩
public def vertexToV : ρ.toCMap.Vertex → V :=
  Quotient.lift (s := ρ.toCMap.vertexSetoid) (fun d : G.Dart => d.fst)
    (fun _ _ h => ρ.fst_eq_of_sameCycle h)
@[simp] lemma vertexToV_vert (d : G.Dart) : ρ.vertexToV (ρ.toCMap.vert d) = d.fst := rfl
lemma vertexToV_injective : Injective ρ.vertexToV := by
  intro a b h
  obtain ⟨d, rfl⟩ := ρ.toCMap.vert_surjective a
  obtain ⟨e, rfl⟩ := ρ.toCMap.vert_surjective b
  rw [CMap.vert_eq_iff]
  exact (ρ.sameCycle_iff_fst_eq d e).2 h
lemma vertexToV_surjective (hiso : ∀ v, ∃ w, G.Adj v w) : Surjective ρ.vertexToV := by
  intro v
  obtain ⟨w, hw⟩ := hiso v
  exact ⟨ρ.toCMap.vert ⟨(v, w), hw⟩, rfl⟩
@[simp] lemma vertexToV_head (d : G.Dart) : ρ.vertexToV (ρ.toCMap.head d) = d.snd := rfl
lemma vert_eq_vert_iff (d e : G.Dart) : ρ.toCMap.vert d = ρ.toCMap.vert e ↔ d.fst = e.fst := by
  rw [CMap.vert_eq_iff]; exact ρ.sameCycle_iff_fst_eq d e
lemma head_eq_vert_iff (d e : G.Dart) : ρ.toCMap.head d = ρ.toCMap.vert e ↔ d.snd = e.fst :=
  ρ.vert_eq_vert_iff d.symm e
lemma toCMap_adj_iff_vertexToV (a b : ρ.toCMap.Vertex) :
    ρ.toCMap.Adj a b ↔ G.Adj (ρ.vertexToV a) (ρ.vertexToV b) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact d.adj
  · intro h
    refine ⟨⟨(ρ.vertexToV a, ρ.vertexToV b), h⟩, ?_, ?_⟩
    · apply ρ.vertexToV_injective; rfl
    · apply ρ.vertexToV_injective; rfl
@[simp] lemma toCMap_adj_vert_iff (d e : G.Dart) :
    ρ.toCMap.Adj (ρ.toCMap.vert d) (ρ.toCMap.vert e) ↔ G.Adj d.fst e.fst :=
  ρ.toCMap_adj_iff_vertexToV _ _
public noncomputable def vertexEquiv (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.toCMap.Vertex ≃ V :=
  Equiv.ofBijective ρ.vertexToV ⟨ρ.vertexToV_injective, ρ.vertexToV_surjective hiso⟩
section vertexEquiv
variable (hiso : ∀ v, ∃ w, G.Adj v w)
lemma vertexEquiv_apply (a : ρ.toCMap.Vertex) : ρ.vertexEquiv hiso a = ρ.vertexToV a := rfl
@[simp] lemma vertexEquiv_vert (d : G.Dart) : ρ.vertexEquiv hiso (ρ.toCMap.vert d) = d.fst := rfl
@[simp] lemma vertexEquiv_head (d : G.Dart) : ρ.vertexEquiv hiso (ρ.toCMap.head d) = d.snd := rfl
@[simp] lemma vertexEquiv_symm_fst (d : G.Dart) :
    (ρ.vertexEquiv hiso).symm d.fst = ρ.toCMap.vert d :=
  (Equiv.symm_apply_eq _).2 rfl
@[simp] lemma vertexEquiv_symm_snd (d : G.Dart) :
    (ρ.vertexEquiv hiso).symm d.snd = ρ.toCMap.head d :=
  (Equiv.symm_apply_eq _).2 rfl
lemma toCMap_adj_iff (a b : ρ.toCMap.Vertex) :
    ρ.toCMap.Adj a b ↔ G.Adj (ρ.vertexEquiv hiso a) (ρ.vertexEquiv hiso b) :=
  ρ.toCMap_adj_iff_vertexToV a b
@[simp] lemma toCMap_adj_symm_iff (u v : V) :
    ρ.toCMap.Adj ((ρ.vertexEquiv hiso).symm u) ((ρ.vertexEquiv hiso).symm v) ↔ G.Adj u v := by
  rw [ρ.toCMap_adj_iff hiso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
end vertexEquiv
theorem numV_toCMap (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.toCMap.numV = Nat.card V :=
  Nat.card_congr (ρ.vertexEquiv hiso)
lemma sameCycle_α_iff (d e : G.Dart) : ρ.toCMap.α.SameCycle d e ↔ d.edge = e.edge := by
  constructor
  · intro h
    exact GNW.sameCycle_invariant Dart.edge (fun x => by simp) h
  · intro h
    rcases (dart_edge_eq_iff d e).1 h with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · have := (Perm.SameCycle.refl ρ.toCMap.α e.symm).apply_right
      simpa using this
public def edgeToSet : ρ.toCMap.Edge → G.edgeSet :=
  Quotient.lift (s := ρ.toCMap.edgeSetoid) (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩)
    (fun _ _ h => Subtype.ext ((ρ.sameCycle_α_iff _ _).1 h))
@[simp] lemma edgeToSet_edge (d : G.Dart) :
    ρ.edgeToSet (ρ.toCMap.edge d) = ⟨d.edge, d.edge_mem⟩ := rfl
lemma edgeToSet_injective : Injective ρ.edgeToSet := by
  intro a b h
  obtain ⟨d, rfl⟩ := ρ.toCMap.edge_surjective a
  obtain ⟨e, rfl⟩ := ρ.toCMap.edge_surjective b
  rw [CMap.edge_eq_iff]
  rw [edgeToSet_edge, edgeToSet_edge] at h
  exact (ρ.sameCycle_α_iff d e).2 (congrArg Subtype.val h)
lemma edgeToSet_surjective : Surjective ρ.edgeToSet := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨ρ.toCMap.edge ⟨(a, b), (mem_edgeSet G).1 he⟩, rfl⟩
lemma edge_eq_edge_iff (d e : G.Dart) : ρ.toCMap.edge d = ρ.toCMap.edge e ↔ d.edge = e.edge := by
  rw [CMap.edge_eq_iff]; exact ρ.sameCycle_α_iff d e
public noncomputable def edgeEquiv : ρ.toCMap.Edge ≃ G.edgeSet :=
  Equiv.ofBijective ρ.edgeToSet ⟨ρ.edgeToSet_injective, ρ.edgeToSet_surjective⟩
lemma edgeEquiv_apply (a : ρ.toCMap.Edge) : ρ.edgeEquiv a = ρ.edgeToSet a := rfl
@[simp] lemma edgeEquiv_edge (d : G.Dart) :
    ρ.edgeEquiv (ρ.toCMap.edge d) = ⟨d.edge, d.edge_mem⟩ := rfl
@[simp] lemma coe_edgeEquiv_edge (d : G.Dart) :
    (ρ.edgeEquiv (ρ.toCMap.edge d) : Sym2 V) = d.edge := rfl
@[simp] lemma edgeEquiv_symm_edge (d : G.Dart) :
    ρ.edgeEquiv.symm ⟨d.edge, d.edge_mem⟩ = ρ.toCMap.edge d :=
  (Equiv.symm_apply_eq _).2 rfl
theorem numE_toCMap : ρ.toCMap.numE = Nat.card G.edgeSet :=
  Nat.card_congr ρ.edgeEquiv
theorem euler_eq_toCMap_euler (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.euler = ρ.toCMap.euler := by
  rw [RotationSystem.euler, CMap.euler, ρ.numV_toCMap hiso, ρ.numE_toCMap]
  rfl
lemma reachable_of_reach {d e : G.Dart}
    (h : Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e) :
    G.Reachable d.fst e.fst := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hst ih =>
    rename_i b c _
    rcases hst with rfl | rfl
    · rw [toCMap_σ, ρ.fst_σ]; exact ih
    · rw [toCMap_α_apply, Dart.symm_toProd, Prod.fst_swap]
      exact ih.trans b.adj.reachable
theorem preconnected_of_toCMap_connected (h : ρ.toCMap.Connected)
    (hiso : ∀ v, ∃ w, G.Adj v w) : G.Preconnected := by
  intro u v
  obtain ⟨u', hu⟩ := hiso u
  obtain ⟨v', hv⟩ := hiso v
  exact ρ.reachable_of_reach (h ⟨(u, u'), hu⟩ ⟨(v, v'), hv⟩)
theorem connected_of_toCMap_connected [Nonempty V] (h : ρ.toCMap.Connected)
    (hiso : ∀ v, ∃ w, G.Adj v w) : G.Connected :=
  (connected_iff G).2 ⟨ρ.preconnected_of_toCMap_connected h hiso, inferInstance⟩
section Finite
variable [Fintype V] [DecidableRel G.Adj]
lemma reach_of_fst_eq {d e : G.Dart} (h : d.fst = e.fst) :
    Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e :=
  ρ.toCMap.reach_of_sameCycle_σ (ρ.sameCycle d e h)
theorem toCMap_connected_of_preconnected (hG : G.Preconnected) : ρ.toCMap.Connected := by
  intro d e
  obtain ⟨p⟩ := hG d.fst e.fst
  suffices H : ∀ (u w : V) (_ : G.Walk u w) (d e : G.Dart), d.fst = u → e.fst = w →
      Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e from
    H _ _ p d e rfl rfl
  intro u w p
  induction p with
  | nil =>
    intro d e hd he
    exact ρ.reach_of_fst_eq (hd.trans he.symm)
  | @cons u v w huv p ih =>
    intro d e hd he
    let d0 : G.Dart := ⟨(u, v), huv⟩
    exact ((ρ.reach_of_fst_eq (d := d) (e := d0) hd).trans (ρ.toCMap.reach_α d0)).trans
      (ih d0.symm e rfl he)
theorem toCMap_connected_of_connected (hG : G.Connected) : ρ.toCMap.Connected :=
  ρ.toCMap_connected_of_preconnected hG.preconnected
theorem connected_iff_toCMap_connected [Nonempty V] (hiso : ∀ v, ∃ w, G.Adj v w) :
    G.Connected ↔ ρ.toCMap.Connected :=
  ⟨ρ.toCMap_connected_of_connected, fun h => ρ.connected_of_toCMap_connected h hiso⟩
end Finite
end RotationSystem
theorem Connected.exists_adj_of_two_le_card {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Nat.card V) (v : V) : ∃ w, G.Adj v w := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v u
  cases p with
  | nil => exact absurd rfl hu
  | cons h _ => exact ⟨_, h⟩
namespace RotationSystem
variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)
theorem numV_toCMap_of_connected (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    ρ.toCMap.numV = Nat.card V :=
  ρ.numV_toCMap (hG.exists_adj_of_two_le_card hV)
theorem euler_eq_toCMap_euler_of_connected (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    ρ.euler = ρ.toCMap.euler :=
  ρ.euler_eq_toCMap_euler (hG.exists_adj_of_two_le_card hV)
end RotationSystem
end SimpleGraph
end

-- === MOD 4: GNW.EmbeddingRestrict ===
section
open Equiv Function
namespace GNW
section Remove
variable {α : Type*} [Fintype α] [DecidableEq α]
open Equiv.Perm
private lemma perm_apply_inv_m4 (f : Perm α) (x : α) : f (f⁻¹ x) = x := by simp
private lemma perm_inv_apply_m4 (f : Perm α) (x : α) : f⁻¹ (f x) = x := by simp
public def removeFrom (f : Perm α) (d : α) : Perm α := f * swap (f⁻¹ d) d
lemma removeFrom_apply_self (f : Perm α) (d : α) : removeFrom f d d = d := by
  simp [removeFrom, swap_apply_right]
lemma removeFrom_apply_of_fixed {f : Perm α} {d x : α} (hx : f x = x) :
    removeFrom f d x = x := by
  by_cases hxd : x = d
  · subst hxd; exact removeFrom_apply_self f x
  have hxa : x ≠ f⁻¹ d := by
    intro h
    apply hxd
    have h' : f x = d := by rw [h, perm_apply_inv_m4]
    exact hx.symm.trans h'
  simp only [removeFrom, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxd, hx]
lemma removeFrom_eq_self {f : Perm α} {d : α} (hd : f d = d) : removeFrom f d = f := by
  have : f⁻¹ d = d := by rw [Perm.inv_eq_iff_eq, hd]
  ext x
  simp [removeFrom, this, swap_self]
lemma removeFrom_mul {f τ : Perm α} {d : α} (hτ : τ d = d) :
    removeFrom f d * τ = removeFrom (f * τ) d := by
  have hτ' : τ⁻¹ d = d := by rw [Perm.inv_eq_iff_eq, hτ]
  ext x
  simp only [removeFrom, Perm.mul_apply, mul_inv_rev]
  by_cases h1 : x = τ⁻¹ (f⁻¹ d)
  · subst h1
    rw [perm_apply_inv_m4, swap_apply_left, swap_apply_left, hτ]
  by_cases h2 : x = d
  · subst h2
    rw [hτ, swap_apply_right, swap_apply_right]
    simp
  have h1' : τ x ≠ f⁻¹ d := by
    intro h; apply h1; rw [← h, perm_inv_apply_m4]
  have h2' : τ x ≠ d := by
    intro h; apply h2; rw [← hτ] at h; exact τ.injective h
  rw [swap_apply_of_ne_of_ne h1' h2', swap_apply_of_ne_of_ne h1 h2]
lemma numCycles_removeFrom_of_ne {f : Perm α} {d : α} (hd : f d ≠ d) :
    numCycles (removeFrom f d) = numCycles f + 1 := by
  have hne : f⁻¹ d ≠ d := by
    intro h; apply hd; rw [Perm.inv_eq_iff_eq] at h; exact h.symm
  have hsc : f.SameCycle (f⁻¹ d) d := ⟨1, by simp⟩
  exact numCycles_mul_swap_of_sameCycle hne hsc
lemma numCycles_le_removeFrom (f : Perm α) (d : α) :
    numCycles f ≤ numCycles (removeFrom f d) := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd]
  · rw [numCycles_removeFrom_of_ne hd]; omega
lemma sameCycle_of_fixed {f : Perm α} {d w : α} (hd : f d = d) (h : f.SameCycle d w) :
    w = d :=
  (h.eq_of_left hd).symm
lemma sameCycle_removeFrom_iff {f : Perm α} {d z w : α} (hz : z ≠ d) (hw : w ≠ d) :
    (removeFrom f d).SameCycle z w ↔ f.SameCycle z w := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd]
  set g := removeFrom f d with hg
  set a := f⁻¹ d with ha
  have hgd : g d = d := removeFrom_apply_self f d
  have hfg : g * swap a d = f := by
    rw [hg, removeFrom, mul_swap_mul_swap]
  have hne : a ≠ d := by
    intro h; apply hd; rw [ha, Perm.inv_eq_iff_eq] at h; exact h.symm
  have hnot : ¬ g.SameCycle a d := fun h => hne (sameCycle_of_fixed hgd h.symm)
  have key := sameCycle_mul_swap_iff_of_not hnot z w
  rw [hfg] at key
  have hzd : ¬ g.SameCycle z d := fun h => hz (sameCycle_of_fixed hgd h.symm)
  have hwd : ¬ g.SameCycle w d := fun h => hw (sameCycle_of_fixed hgd h.symm)
  rw [key]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd h2 hwd
      · exact absurd h1 hzd
lemma sameCycle_of_removeFrom {f : Perm α} {d z w : α}
    (h : (removeFrom f d).SameCycle z w) : f.SameCycle z w := by
  have hgd : removeFrom f d d = d := removeFrom_apply_self f d
  by_cases hz : z = d
  · subst hz
    rw [sameCycle_of_fixed hgd h]
  by_cases hw : w = d
  · subst hw
    rw [sameCycle_of_fixed hgd h.symm]
  exact (sameCycle_removeFrom_iff hz hw).1 h
end Remove
section Semiconj
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
open Equiv.Perm
lemma pow_semiconj {f : Perm α} {g : Perm β} {ι : β → α} (hcomm : ∀ b, ι (g b) = f (ι b))
    (n : ℕ) (b : β) : ι ((g ^ n) b) = (f ^ n) (ι b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hcomm, ih, pow_succ', Perm.mul_apply]
lemma sameCycle_semiconj_iff {f : Perm α} {g : Perm β} {ι : β → α} (hι : Injective ι)
    (hcomm : ∀ b, ι (g b) = f (ι b)) (a b : β) :
    f.SameCycle (ι a) (ι b) ↔ g.SameCycle a b := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hι (by rw [pow_semiconj hcomm, hn])⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← pow_semiconj hcomm, hn]⟩
lemma numCycles_semiconj {f : Perm α} {g : Perm β} {ι : β → α} (hι : Injective ι)
    (hcomm : ∀ b, ι (g b) = f (ι b)) (p : α → Prop) (hp : ∀ x, p x ↔ ∃ b, ι b = x)
    (hfix : ∀ x, ¬ p x → f x = x) :
    numCycles f = numCycles g + Nat.card {x // ¬ p x} := by
  classical
  have hrange : ∀ (a : β) (y : α), f.SameCycle (ι a) y → p y := by
    intro a y h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [← pow_semiconj hcomm] at hn
    exact (hp y).2 ⟨_, hn⟩
  let F : Quotient (SameCycle.setoid g) ⊕ {x // ¬ p x} → Quotient (SameCycle.setoid f) :=
    fun s => match s with
      | Sum.inl q => Quotient.lift (fun b => Quotient.mk (SameCycle.setoid f) (ι b))
          (fun a b h => Quotient.sound ((sameCycle_semiconj_iff hι hcomm a b).2 h)) q
      | Sum.inr x => Quotient.mk (SameCycle.setoid f) x.1
  have hF : Bijective F := by
    constructor
    · rintro (q1 | x1) (q2 | x2) h
      · induction q1 using Quotient.inductionOn
        induction q2 using Quotient.inductionOn
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_semiconj_iff hι hcomm _ _).1
          (Quotient.exact h)))
      · induction q1 using Quotient.inductionOn
        exact absurd (hrange _ _ (Quotient.exact h)) x2.2
      · induction q2 using Quotient.inductionOn
        exact absurd (hrange _ _ (Quotient.exact h).symm) x1.2
      · have h' : f.SameCycle x1.1 x2.1 := Quotient.exact h
        exact congrArg Sum.inr (Subtype.ext (h'.eq_of_left (hfix _ x1.2)))
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hx : p x
        · obtain ⟨b, rfl⟩ := (hp x).1 hx
          exact ⟨Sum.inl (Quotient.mk _ b), rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  unfold numCycles
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum]
end Semiconj
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
open Equiv.Perm
public structure IsRestrict (T : Finset D) (σT αT : Perm D) : Prop where
  α_apply : ∀ x, αT x = if x ∈ T then x else M.α x
  σ_fixed : ∀ x ∈ T, σT x = x
  sameCycle_le : ∀ x y, σT.SameCycle x y → M.σ.SameCycle x y
  sameCycle_ge : ∀ x y, x ∉ T → y ∉ T → M.σ.SameCycle x y → σT.SameCycle x y
  card_le : 2 * numCycles M.φ + T.card ≤ 2 * numCycles (σT * αT)
lemma isRestrict_empty : M.IsRestrict ∅ M.σ M.α where
  α_apply := by simp
  σ_fixed := by simp
  sameCycle_le := fun _ _ h => h
  sameCycle_ge := fun _ _ _ _ h => h
  card_le := by
    show 2 * numCycles M.φ + (∅ : Finset D).card ≤ 2 * numCycles M.φ
    simp
lemma isRestrict_insert (hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x)) {T : Finset D}
    {σT αT : Perm D} (h : M.IsRestrict T σT αT) {d : D} (hd : d ∉ T) (hd' : M.α d ∉ T) :
    M.IsRestrict (insert d (insert (M.α d) T)) (removeFrom (removeFrom σT d) (M.α d))
      (αT * swap d (M.α d)) := by
  set d' := M.α d with hd'def
  have hdd' : d ≠ d' := (M.α_ne d).symm
  have hαd' : M.α d' = d := M.α_α d
  have hαTd : αT d = d' := by rw [h.α_apply, if_neg hd]
  have hαTd' : αT d' = d := by rw [h.α_apply, if_neg hd', hαd']
  have mem : ∀ x, x ∈ insert d (insert d' T) ↔ x = d ∨ x = d' ∨ x ∈ T := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Perm.mul_apply]
    by_cases h1 : x = d
    · subst h1
      rw [swap_apply_left, hαTd', if_pos ((mem _).2 (Or.inl rfl))]
    by_cases h2 : x = d'
    · subst h2
      rw [swap_apply_right, hαTd, if_pos ((mem _).2 (Or.inr (Or.inl rfl)))]
    rw [swap_apply_of_ne_of_ne h1 h2, h.α_apply]
    by_cases h3 : x ∈ T
    · rw [if_pos h3, if_pos ((mem _).2 (Or.inr (Or.inr h3)))]
    · rw [if_neg h3, if_neg (by rw [mem]; tauto)]
  · intro x hx
    rcases (mem x).1 hx with rfl | rfl | hx
    · exact removeFrom_apply_of_fixed (removeFrom_apply_self σT x)
    · exact removeFrom_apply_self _ _
    · exact removeFrom_apply_of_fixed (removeFrom_apply_of_fixed (h.σ_fixed x hx))
  · intro x y hxy
    exact h.sameCycle_le _ _ (sameCycle_of_removeFrom (sameCycle_of_removeFrom hxy))
  · intro x y hx hy hxy
    rw [mem] at hx hy
    push_neg at hx hy
    rw [sameCycle_removeFrom_iff hx.2.1 hy.2.1, sameCycle_removeFrom_iff hx.1 hy.1]
    exact h.sameCycle_ge x y hx.2.2 hy.2.2 hxy
  ·
    have hcard : (insert d (insert d' T)).card = T.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hd']
      rw [Finset.mem_insert]; push_neg; exact ⟨hdd', hd⟩
    set φT := σT * αT with hφT
    set ψ := φT * swap d d' with hψ
    have hτd : (αT * swap d d') d = d := by rw [Perm.mul_apply, swap_apply_left, hαTd']
    have hτd' : (αT * swap d d') d' = d' := by rw [Perm.mul_apply, swap_apply_right, hαTd]
    have heq : removeFrom (removeFrom σT d) d' * (αT * swap d d') =
        removeFrom (removeFrom ψ d) d' := by
      rw [removeFrom_mul hτd', removeFrom_mul hτd, hψ, hφT, mul_assoc]
    have hψd : ψ d = σT d := by
      rw [hψ, Perm.mul_apply, swap_apply_left, hφT, Perm.mul_apply, hαTd']
    have hψd' : ψ d' = σT d' := by
      rw [hψ, Perm.mul_apply, swap_apply_right, hφT, Perm.mul_apply, hαTd]
    have hφd : φT d = σT d' := by rw [hφT, Perm.mul_apply, hαTd]
    have hφd' : φT d' = σT d := by rw [hφT, Perm.mul_apply, hαTd']
    have key : numCycles φT + 1 ≤ numCycles (removeFrom (removeFrom ψ d) d') := by
      by_cases hsc : φT.SameCycle d d'
      · have h1 : numCycles ψ = numCycles φT + 1 := numCycles_mul_swap_of_sameCycle hdd' hsc
        have h2 := numCycles_le_removeFrom ψ d
        have h3 := numCycles_le_removeFrom (removeFrom ψ d) d'
        omega
      · have h1 : numCycles ψ + 1 = numCycles φT := numCycles_mul_swap_of_not_sameCycle hsc
        have hσd : σT d ≠ d := by
          intro e
          apply hsc
          have : φT d' = d := by rw [hφd', e]
          have hs : φT.SameCycle d' d := ⟨1, by simpa using this⟩
          exact hs.symm
        have hσd' : σT d' ≠ d' := by
          intro e
          apply hsc
          have : φT d = d' := by rw [hφd, e]
          exact ⟨1, by simpa using this⟩
        have h2 : numCycles (removeFrom ψ d) = numCycles ψ + 1 :=
          numCycles_removeFrom_of_ne (by rw [hψd]; exact hσd)
        have hψ1 : removeFrom ψ d d' ≠ d' := by
          simp only [removeFrom, Perm.mul_apply]
          by_cases hinv : ψ⁻¹ d = d'
          · rw [hinv, swap_apply_left, hψd]
            intro e
            apply hloop d
            have : σT.SameCycle d (σT d) := sameCycle_apply_right.2 (SameCycle.refl _ _)
            have := h.sameCycle_le _ _ this
            rwa [e] at this
          · rw [swap_apply_of_ne_of_ne (Ne.symm hinv) hdd'.symm, hψd']
            exact hσd'
        have h3 : numCycles (removeFrom (removeFrom ψ d) d') =
            numCycles (removeFrom ψ d) + 1 := numCycles_removeFrom_of_ne hψ1
        omega
    have hc : 2 * numCycles M.φ + T.card ≤ 2 * numCycles φT := h.card_le
    rw [hcard, heq]
    omega
theorem exists_isRestrict (hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x)) (T : Finset D)
    (hT : ∀ x ∈ T, M.α x ∈ T) : ∃ σT αT : Perm D, M.IsRestrict T σT αT := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨_, _, M.isRestrict_empty⟩
    set T₀ := (T.erase d).erase (M.α d) with hT₀
    have hmem : ∀ x, x ∈ T₀ ↔ x ≠ M.α d ∧ x ≠ d ∧ x ∈ T := by
      intro x; simp [hT₀]
    have hdT₀ : d ∉ T₀ := by rw [hmem]; tauto
    have hd'T₀ : M.α d ∉ T₀ := by rw [hmem]; tauto
    have hsub : T₀ ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, hd, hdT₀⟩
      · intro x hx; exact ((hmem x).1 hx).2.2
    have hT₀cl : ∀ x ∈ T₀, M.α x ∈ T₀ := by
      intro x hx
      rw [hmem] at hx ⊢
      refine ⟨fun e => hx.2.1 (M.α.injective e), fun e => hx.1 ?_, hT x hx.2.2⟩
      rw [← e, M.α_α]
    obtain ⟨σ₀, α₀, h₀⟩ := ih T₀ hsub hT₀cl
    have hTeq : insert d (insert (M.α d) T₀) = T := by
      ext x
      rw [Finset.mem_insert, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hx⟩)
        · exact hd
        · exact hT _ hd
        · exact hx
      · intro hx
        by_cases h1 : x = d
        · exact Or.inl h1
        by_cases h2 : x = M.α d
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
    exact ⟨_, _, hTeq ▸ M.isRestrict_insert hloop h₀ hdT₀ hd'T₀⟩
end CMap
end GNW
namespace SimpleGraph
namespace RotationSystem
open GNW Equiv Function
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma fst_eq_of_sameCycle_restrict {H : SimpleGraph V} [DecidableRel H.Adj] (ρ : H.RotationSystem)
    {x y : H.Dart} (h : ρ.σ.SameCycle x y) : x.fst = y.fst := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ρ.fst_σ, ih]
theorem exists_restrict_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (ρ : H.RotationSystem) : ∃ ρ' : G.RotationSystem, ρ.euler ≤ ρ'.euler := by
  classical
  set M := ρ.toCMap with hM
  have hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x) := by
    intro x hx
    have := fst_eq_of_sameCycle_restrict ρ hx
    exact x.fst_ne_snd this
  set T : Finset H.Dart := Finset.univ.filter (fun x => ¬ G.Adj x.fst x.snd) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ ¬ G.Adj x.fst x.snd := by intro x; simp [hTdef]
  have hT : ∀ x ∈ T, M.α x ∈ T := by
    intro x hx
    rw [hmemT] at hx ⊢
    intro h'
    exact hx h'.symm
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict hloop T hT
  let ι : G.Dart → H.Dart := fun d => ⟨d.toProd, hGH d.adj⟩
  have hι : Injective ι := by
    intro a b hab
    have h' : (ι a).toProd = (ι b).toProd := congrArg Dart.toProd hab
    exact Dart.ext _ _ h'
  have hpres : ∀ x : H.Dart, G.Adj x.fst x.snd → G.Adj (σT x).fst (σT x).snd := by
    intro x hx
    have hxT : x ∉ T := by rw [hmemT]; exact not_not.2 hx
    by_contra hc
    have hc' : σT x ∈ T := (hmemT _).2 hc
    have := h.σ_fixed _ hc'
    exact hxT (σT.injective this ▸ hc')
  have hpres' : ∀ x : H.Dart, G.Adj x.fst x.snd → G.Adj (σT⁻¹ x).fst (σT⁻¹ x).snd := by
    intro x hx
    have hxT : x ∉ T := by rw [hmemT]; exact not_not.2 hx
    by_contra hc
    have hc' : σT⁻¹ x ∈ T := (hmemT _).2 hc
    have := h.σ_fixed _ hc'
    rw [perm_apply_inv_m4] at this
    exact hxT (this ▸ hc')
  let f1 : G.Dart → G.Dart := fun d => ⟨(σT (ι d)).toProd, hpres (ι d) d.adj⟩
  let f2 : G.Dart → G.Dart := fun d => ⟨(σT⁻¹ (ι d)).toProd, hpres' (ι d) d.adj⟩
  have hf1 : ∀ d, ι (f1 d) = σT (ι d) := fun d => rfl
  have hf2 : ∀ d, ι (f2 d) = σT⁻¹ (ι d) := fun d => rfl
  let σ' : Perm G.Dart :=
    { toFun := f1
      invFun := f2
      left_inv := fun d => hι (by rw [hf2, hf1, perm_inv_apply_m4])
      right_inv := fun d => hι (by rw [hf1, hf2, perm_apply_inv_m4]) }
  have hcomm : ∀ d, ι (σ' d) = σT (ι d) := fun d => rfl
  have hnotT : ∀ d : G.Dart, ι d ∉ T := by
    intro d; rw [hmemT]; exact not_not.2 d.adj
  let ρ' : G.RotationSystem :=
    { σ := σ'
      fst_σ := fun d => by
        have h1 : σT.SameCycle (ι d) (σT (ι d)) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        exact (fst_eq_of_sameCycle_restrict ρ (h.sameCycle_le _ _ h1)).symm
      sameCycle := fun d e hde => by
        have h1 : ρ.σ.SameCycle (ι d) (ι e) := ρ.sameCycle (ι d) (ι e) hde
        have h2 := h.sameCycle_ge _ _ (hnotT d) (hnotT e) h1
        exact (sameCycle_semiconj_iff hι hcomm d e).1 h2 }
  refine ⟨ρ', ?_⟩
  have hfaces : numCycles (σT * αT) =
      numCycles ρ'.toCMap.φ + Nat.card {x : H.Dart // ¬ G.Adj x.fst x.snd} := by
    refine numCycles_semiconj hι (fun b => ?_) (fun x => G.Adj x.fst x.snd) (fun x => ?_)
      (fun x hx => ?_)
    · show σT (ι b.symm) = σT (αT (ι b))
      rw [h.α_apply, if_neg (hnotT b)]
      rfl
    · exact ⟨fun hx => ⟨⟨x.toProd, hx⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.adj⟩
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, if_pos hxT, h.σ_fixed x hxT]
  have hTcard : Nat.card {x : H.Dart // ¬ G.Adj x.fst x.snd} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let e : G.Dart ≃ {x : H.Dart // G.Adj x.fst x.snd} :=
    { toFun := fun d => ⟨ι d, d.adj⟩
      invFun := fun x => ⟨x.1.toProd, x.2⟩
      left_inv := fun d => rfl
      right_inv := fun x => rfl }
  have hdarts : Fintype.card H.Dart = Fintype.card G.Dart + T.card := by
    rw [Fintype.card_congr e, Fintype.card_subtype, hTdef,
      Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hEH : Fintype.card H.Dart = 2 * Nat.card H.edgeSet := by
    rw [H.dart_card_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  have hEG : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
    rw [G.dart_card_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  have hc := h.card_le
  have e1 : ρ.numFaces = numCycles M.φ := rfl
  have e2 : ρ'.numFaces = numCycles ρ'.toCMap.φ := rfl
  unfold RotationSystem.euler
  rw [e1, e2]
  omega
theorem exists_restrict {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (_hG : G.Connected) (ρ : H.RotationSystem) :
    ∃ ρ' : G.RotationSystem, ρ.euler ≤ ρ'.euler :=
  exists_restrict_of_le hGH ρ
end RotationSystem
end SimpleGraph
end

-- === MOD 5: GNW.Statement ===
section
universe u
namespace GNW
open SimpleGraph
public def GrunbaumNashWilliams : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → G.IsToroidal → G.IsHamiltonian
public def PlanarCase : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → G.IsPlanar → G.IsHamiltonian
public def TorusCase : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → ∀ ρ : G.RotationSystem, ρ.toCMap.IsTorus → ¬ G.IsPlanar →
      G.IsHamiltonian
public abbrev Torus : Type := UnitAddTorus (Fin 2)
public structure TorusDrawing {V : Type*} (G : SimpleGraph V) where
  pos : V → Torus
  pos_injective : Function.Injective pos
  arc : ∀ d : G.Dart, Path (pos d.fst) (pos d.snd)
  arc_symm : ∀ d : G.Dart, arc d.symm = (arc d).symm
  arc_injective : ∀ d : G.Dart, Function.Injective (arc d)
  arc_avoid : ∀ (d : G.Dart) (t : unitInterval), 0 < t → t < 1 → ∀ v, arc d t ≠ pos v
  arc_disjoint : ∀ (d e : G.Dart), d.edge ≠ e.edge → ∀ s t : unitInterval, 0 < s → s < 1 →
    arc d s ≠ arc e t
public def HasTorusDrawing {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (TorusDrawing G)
public def TorusDrawingBridge : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), HasTorusDrawing G → G.IsToroidal
public def GrunbaumNashWilliamsTop : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → HasTorusDrawing G → G.IsHamiltonian
theorem grunbaumNashWilliamsTop_of (h : GrunbaumNashWilliams.{u})
    (hb : TorusDrawingBridge.{u}) : GrunbaumNashWilliamsTop.{u} := by
  intro V _ _ G _ h4 hd
  exact h V G h4 (hb V G hd)
end GNW
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
lemma IsKVertexConnected.connected {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) :
    G.Connected := by
  have h0 := h.2 ∅ (by simpa using hk)
  have hsurj : Function.Surjective (Embedding.induce (G := G) (∅ : Set V)ᶜ).toHom := by
    intro v
    exact ⟨⟨v, by simp⟩, rfl⟩
  exact h0.map _ hsurj
lemma IsKVertexConnected.one_lt_card {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) :
    1 < ENat.card V := by
  have := h.1
  calc (1 : ℕ∞) ≤ k := by exact_mod_cast hk
    _ < ENat.card V := this
lemma IsKVertexConnected.exists_ne {k : ℕ} (h : G.IsKVertexConnected k) (hk : 0 < k) (v : V) :
    ∃ w, w ≠ v := by
  by_contra hcon
  push_neg at hcon
  have hsub : Subsingleton V := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
  have := h.one_lt_card hk
  have h1 : ENat.card V ≤ 1 := (ENat.card_le_one_iff_subsingleton V).2 hsub
  exact absurd (lt_of_lt_of_le this h1) (lt_irrefl _)
lemma Connected.exists_adj_of_exists_ne (hG : G.Connected) {v : V} (hv : ∃ w, w ≠ v) :
    ∃ w, G.Adj v w := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact ⟨_, hadj⟩
end SimpleGraph
namespace GNW
open SimpleGraph
lemma two_le_natCard_of_four_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h4 : G.IsKVertexConnected 4) : 2 ≤ Nat.card V := by
  have h := h4.1
  rw [ENat.card_eq_coe_fintype_card] at h
  have : 4 < Fintype.card V := by exact_mod_cast h
  rw [Nat.card_eq_fintype_card]
  omega
theorem grunbaumNashWilliams_of_cases (hP : PlanarCase.{u}) (hT : TorusCase.{u}) :
    GrunbaumNashWilliams.{u} := by
  intro V _ _ G _ h4 hTor
  by_cases hpl : G.IsPlanar
  · exact hP V G h4 hpl
  classical
  obtain ⟨H, hGH, -, ρ, hρ⟩ := hTor
  have hGc : G.Connected := h4.connected (by norm_num)
  obtain ⟨ρ', hρ'⟩ := RotationSystem.exists_restrict hGH hGc ρ
  have hV : 2 ≤ Nat.card V := two_le_natCard_of_four_connected h4
  have he : ρ'.euler = ρ'.toCMap.euler := ρ'.euler_eq_toCMap_euler_of_connected hGc hV
  have hc : ρ'.toCMap.Connected := ρ'.toCMap_connected_of_connected hGc
  rcases hc.euler_eq_two_or_le_zero with h2 | h0
  · exact absurd ⟨G, le_rfl, hGc, ρ', by rw [he]; exact h2⟩ hpl
  · exact hT V G h4 ρ' ⟨hc, by linarith⟩ hpl
end GNW
end

-- === MOD 6: GNW.DiscJordan ===
section
open Equiv Function Module
namespace GNW
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide
lemma zmod2_add_eq_one_iff (a b : ZMod 2) : a + b = 1 ↔ (a = 1 ↔ ¬ b = 1) := by
  revert a b; decide
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
omit [Fintype D] [DecidableEq D] in
lemma α_pow_apply (n : ℕ) (d : D) : (M.α ^ n) d = d ∨ (M.α ^ n) d = M.α d := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h
    · right; rw [h]
    · left; rw [h, M.α_α]
omit [DecidableEq D] in
lemma edge_eq_edge_iff (d d' : D) : M.edge d' = M.edge d ↔ d' = d ∨ d' = M.α d := by
  rw [edge_eq_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rcases M.α_pow_apply n d' with h1 | h1
    · left; rw [← hn, h1]
    · right; rw [← hn, h1, M.α_α]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
omit [Fintype D] [DecidableEq D] in
lemma face_σ_eq_face_α (d : D) : M.face (M.σ d) = M.face (M.α d) :=
  (M.face_α_eq_face_σ d).symm
public def bd : (M.Edge → ZMod 2) →ₗ[ZMod 2] (M.Vertex → ZMod 2) where
  toFun g v := ∑ d, if M.vert d = v then g (M.edge d) else 0
  map_add' := by
    intro g h; funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' := by
    intro c g; funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
lemma bd_apply (g : M.Edge → ZMod 2) (v : M.Vertex) :
    M.bd g v = ∑ d, if M.vert d = v then g (M.edge d) else 0 := rfl
public def fbd : (M.Face → ZMod 2) →ₗ[ZMod 2] (M.Edge → ZMod 2) where
  toFun g e := ∑ d, if M.edge d = e then g (M.face d) else 0
  map_add' := by
    intro g h; funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' := by
    intro c g; funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
lemma sum_edge_eq (d : D) (f : D → ZMod 2) :
    (∑ d', if M.edge d' = M.edge d then f d' else 0) = f d + f (M.α d) := by
  have hne : d ≠ M.α d := fun h => M.α_ne d h.symm
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun d' => M.edge d' = M.edge d) = {d, M.α d} := by
    ext d'; simp [M.edge_eq_edge_iff]
  rw [this, Finset.sum_pair hne]
lemma fbd_edge (g : M.Face → ZMod 2) (d : D) :
    M.fbd g (M.edge d) = g (M.face d) + g (M.face (M.α d)) :=
  M.sum_edge_eq d (fun d' => g (M.face d'))
lemma bd_fbd (g : M.Face → ZMod 2) : M.bd (M.fbd g) = 0 := by
  funext v
  rw [bd_apply]
  simp only [fbd_edge]
  have h1 : (∑ d, if M.vert d = v then g (M.face d) + g (M.face (M.α d)) else 0) =
      (∑ d, if M.vert d = v then g (M.face d) else 0) +
      (∑ d, if M.vert d = v then g (M.face (M.α d)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 : (∑ d, if M.vert d = v then g (M.face (M.α d)) else 0) =
      (∑ d, if M.vert d = v then g (M.face d) else 0) := by
    rw [← Equiv.sum_comp M.σ (fun d => if M.vert d = v then g (M.face d) else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [M.face_σ_eq_face_α]
  rw [h1, h2, zmod2_add_self]
  rfl
lemma range_fbd_le : LinearMap.range M.fbd ≤ LinearMap.ker M.bd := by
  rintro _ ⟨g, rfl⟩
  exact M.bd_fbd g
lemma ker_fbd_le (hc : M.Connected) :
    LinearMap.ker M.fbd ≤ Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
  intro g hg
  rw [LinearMap.mem_ker] at hg
  have hα : ∀ d, g (M.face (M.α d)) = g (M.face d) := by
    intro d
    have := congrFun hg (M.edge d)
    rw [fbd_edge] at this
    exact (zmod2_eq_of_add_eq_zero this).symm
  have hstep : ∀ d e, Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e →
      g (M.face e) = g (M.face d) := by
    intro d e h
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      rcases hxy with rfl | rfl
      · rw [M.face_σ_eq_face_α, hα, ih]
      · rw [hα, ih]
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    rw [Submodule.mem_span_singleton]
    refine ⟨g (M.face d0), ?_⟩
    funext f
    obtain ⟨d, rfl⟩ := M.face_surjective f
    simp [hstep d0 d (hc d0 d)]
  · have : IsEmpty M.Face := by
      constructor; intro f
      obtain ⟨d, -⟩ := M.face_surjective f
      exact hD ⟨d⟩
    have : g = 0 := funext fun f => isEmptyElim f
    rw [this]; exact Submodule.zero_mem _
public def vsum : (M.Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun h := ∑ v, h v
  map_add' := by intro g h; simp [Finset.sum_add_distrib]
  map_smul' := by intro c g; simp [Finset.mul_sum]
lemma bd_single_edge (d : D) :
    M.bd (Pi.single (M.edge d) 1) = Pi.single (M.vert d) 1 + Pi.single (M.head d) 1 := by
  funext v
  rw [bd_apply]
  have : ∀ d', (if M.vert d' = v then (Pi.single (M.edge d) (1 : ZMod 2) : M.Edge → ZMod 2) (M.edge d')
      else 0) = if M.edge d' = M.edge d then (if M.vert d' = v then 1 else 0) else 0 := by
    intro d'
    by_cases h1 : M.edge d' = M.edge d <;> by_cases h2 : M.vert d' = v <;>
      simp [h1, h2]
  simp only [this]
  rw [M.sum_edge_eq d (fun d' => if M.vert d' = v then (1 : ZMod 2) else 0)]
  simp only [Pi.add_apply, Pi.single_apply, head]
  by_cases h1 : v = M.vert d <;> by_cases h2 : v = M.vert (M.α d) <;> simp [h1, h2, eq_comm]
lemma fun_add_add {ι : Type*} (a b c : ι → ZMod 2) : (a + b) + (a + c) = c + b := by
  funext i
  simp only [Pi.add_apply]
  have := zmod2_add_self (a i)
  linear_combination this
lemma single_add_mem_range (hc : M.Connected) (d0 : D) (v : M.Vertex) :
    (Pi.single v (1 : ZMod 2) + Pi.single (M.vert d0) 1 : M.Vertex → ZMod 2) ∈
      LinearMap.range M.bd := by
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  induction hc d0 d with
  | refl =>
    have : (Pi.single (M.vert d0) (1 : ZMod 2) + Pi.single (M.vert d0) 1 : M.Vertex → ZMod 2) = 0 := by
      funext i; simp [zmod2_add_self]
    rw [this]; exact Submodule.zero_mem _
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | rfl
    · simpa using ih
    · have hmem := Submodule.add_mem _ ih ⟨_, M.bd_single_edge x⟩
      rw [fun_add_add] at hmem
      simpa [head] using hmem
lemma ker_vsum_le (hc : M.Connected) : LinearMap.ker M.vsum ≤ LinearMap.range M.bd := by
  intro h hh
  rw [LinearMap.mem_ker] at hh
  change ∑ v, h v = 0 at hh
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    have key : h = ∑ v, h v • (Pi.single v (1 : ZMod 2) + Pi.single (M.vert d0) 1) := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hh, zero_mul, add_zero]
      simp [Pi.single_apply]
    rw [key]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (M.single_add_mem_range hc d0 v)
  · have : IsEmpty M.Vertex := by
      constructor; intro v
      obtain ⟨d, -⟩ := M.vert_surjective v
      exact hD ⟨d⟩
    have : h = 0 := funext fun v => isEmptyElim v
    rw [this]; exact Submodule.zero_mem _
theorem range_fbd_eq_ker_bd (hs : M.IsSphere) :
    LinearMap.range M.fbd = LinearMap.ker M.bd := by
  obtain ⟨hc, he⟩ := hs
  apply Submodule.eq_of_le_of_finrank_le M.range_fbd_le
  have h1 := LinearMap.finrank_range_add_finrank_ker M.fbd
  have h2 := LinearMap.finrank_range_add_finrank_ker M.bd
  have h3 := LinearMap.finrank_range_add_finrank_ker M.vsum
  have h4 : finrank (ZMod 2) (LinearMap.ker M.fbd) ≤ 1 := by
    refine (Submodule.finrank_mono (M.ker_fbd_le hc)).trans ?_
    refine (finrank_span_le_card ({fun _ => (1 : ZMod 2)} : Set (M.Face → ZMod 2))).trans ?_
    simp
  have h5 : finrank (ZMod 2) (LinearMap.range M.vsum) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h6 : finrank (ZMod 2) (LinearMap.ker M.vsum) ≤ finrank (ZMod 2) (LinearMap.range M.bd) :=
    Submodule.finrank_mono (M.ker_vsum_le hc)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  have he' : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge + Fintype.card M.Face = 2 := by
    simpa [euler, numV, numE, numF, Nat.card_eq_fintype_card] using he
  omega
theorem even_eq_faceBoundary (hs : M.IsSphere) (E : Finset D) (hE : ∀ d ∈ E, M.α d ∈ E)
    (hev : ∀ v, Even (E.filter fun d => M.vert d = v).card) :
    ∃ S : Set M.Face, ∀ d, d ∈ E ↔ (M.face d ∈ S ↔ M.face (M.α d) ∉ S) := by
  classical
  let z : M.Edge → ZMod 2 := fun e => if ∃ d ∈ E, M.edge d = e then 1 else 0
  have hz : ∀ d, z (M.edge d) = if d ∈ E then 1 else 0 := by
    intro d
    by_cases hd : d ∈ E
    · have : ∃ d' ∈ E, M.edge d' = M.edge d := ⟨d, hd, rfl⟩
      simp [z, hd, this]
    · have : ¬ ∃ d' ∈ E, M.edge d' = M.edge d := by
        rintro ⟨d', hd', he⟩
        rcases (M.edge_eq_edge_iff d d').1 he with rfl | rfl
        · exact hd hd'
        · exact hd (by simpa [M.α_α] using hE _ hd')
      simp [z, hd, this]
  have hbd : M.bd z = 0 := by
    funext v
    rw [bd_apply]
    simp only [hz]
    have : (∑ d, if M.vert d = v then (if d ∈ E then (1 : ZMod 2) else 0) else 0) =
        ((E.filter fun d => M.vert d = v).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.vert d = v <;> simp [h, hd]
      · intro d _ hd
        by_cases h : M.vert d = v <;> simp [h, hd]
    rw [this]
    obtain ⟨k, hk⟩ := hev v
    rw [hk]; push_cast; exact zmod2_add_self _
  have hmem : z ∈ LinearMap.range M.fbd := by
    rw [M.range_fbd_eq_ker_bd hs]; exact hbd
  obtain ⟨g, hg⟩ := hmem
  refine ⟨{f | g f = 1}, fun d => ?_⟩
  have := congrFun hg (M.edge d)
  rw [fbd_edge, hz] at this
  simp only [Set.mem_ofPred_eq]
  rw [← zmod2_add_eq_one_iff, this]
  by_cases hd : d ∈ E <;> simp [hd]
theorem even_side (hs : M.IsSphere) (E : Finset D) (hE : ∀ d ∈ E, M.α d ∈ E)
    (hev : ∀ v, Even (E.filter fun d => M.vert d = v).card) :
    ∃ s : D → Prop, (∀ d, s (M.φ d) ↔ s d) ∧ ∀ d, d ∈ E ↔ (s d ↔ ¬ s (M.α d)) := by
  obtain ⟨S, hS⟩ := M.even_eq_faceBoundary hs E hE hev
  exact ⟨fun d => M.face d ∈ S, fun d => by simp only [M.face_φ], hS⟩
end CMap
end GNW
end

-- === MOD 7: GNW.PlanarBasic ===
section
open Classical
namespace GNW
public structure PGraph (V : Type*) where
  verts : Finset V
  adj : V → V → Prop
  adj_symm : ∀ {u v}, adj u v → adj v u
  adj_irrefl : ∀ v, ¬ adj v v
  adj_mem : ∀ {u v}, adj u v → u ∈ verts
  rot : V → V → V
  rot_adj : ∀ {v u}, adj v u → adj v (rot v u)
  rot_inj : ∀ {v u w}, adj v u → adj v w → rot v u = rot v w → u = w
  rot_orbit : ∀ {v u w}, adj v u → adj v w → ∃ n, (rot v)^[n] u = w
  jordan : ∀ E : V → V → Prop, (∀ {u v}, E u v → E v u) → (∀ {u v}, E u v → adj u v) →
    (∀ v, Even (verts.filter (fun u => E v u)).card) →
    ∃ s : V → V → Bool, (∀ {u v}, adj u v → s v (rot v u) = s u v) ∧
      (∀ {u v}, adj u v → (s u v ≠ s v u ↔ E u v))
public def UsesEdge {V : Type*} (l : List V) (a b : V) : Prop := [a, b] <:+: l ∨ [b, a] <:+: l
public def CycleUsesEdge {V : Type*} (l : List V) (a b : V) : Prop :=
  UsesEdge l a b ∨ (l.head? = some a ∧ l.getLast? = some b) ∨ (l.head? = some b ∧ l.getLast? = some a)
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma adj_mem' {u v : V} (h : P.adj u v) : v ∈ P.verts := P.adj_mem (P.adj_symm h)
lemma adj_ne {u v : V} (h : P.adj u v) : u ≠ v := fun e => P.adj_irrefl u (e ▸ h)
lemma rot_iterate_adj {v u : V} (h : P.adj v u) (n : ℕ) : P.adj v ((P.rot v)^[n] u) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.rot_adj ih
lemma rot_period {v u : V} (h : P.adj v u) : ∃ n, 0 < n ∧ (P.rot v)^[n] u = u := by
  obtain ⟨m, hm⟩ := P.rot_orbit (P.rot_adj h) h
  exact ⟨m + 1, Nat.succ_pos _, by rw [Function.iterate_succ_apply]; exact hm⟩
lemma rot_iterate_inj {v u w : V} (hu : P.adj v u) (hw : P.adj v w) (n : ℕ)
    (h : (P.rot v)^[n] u = (P.rot v)^[n] w) : u = w := by
  induction n generalizing u w with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact P.rot_inj hu hw (ih (P.rot_adj hu) (P.rot_adj hw) h)
public def adjIn (A : Set V) (a b : V) : Prop := P.adj a b ∧ a ∈ A ∧ b ∈ A
public def ReachIn (A : Set V) : V → V → Prop := Relation.ReflTransGen (P.adjIn A)
public noncomputable def comp (S : Finset V) (u : V) : Finset V :=
  (P.verts \ S).filter (fun w => P.ReachIn (↑(P.verts \ S)) u w)
public noncomputable def att (S : Finset V) (u : V) : Finset V :=
  S.filter (fun p => ∃ w ∈ P.comp S u, P.adj w p)
public def IsTutte (S : Finset V) : Prop := ∀ u ∈ P.verts \ S, (P.att S u).card ≤ 3
public def Controls (S : Finset V) (X : Set V) : Prop :=
  ∀ u ∈ P.verts \ S, (∃ w ∈ P.comp S u, w ∈ X) → (P.att S u).card ≤ 2
public def IsPath (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain P.adj ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ P.verts
public def IsPathFT (l : List V) (x y : V) : Prop :=
  P.IsPath l ∧ l.head? = some x ∧ l.getLast? = some y
public def IsCycle (l : List V) : Prop :=
  P.IsPath l ∧ 3 ≤ l.length ∧ ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ P.adj b a
public def dartSeq (u v : V) : ℕ → V × V
  | 0 => (u, v)
  | n + 1 => ((dartSeq u v n).2, P.rot (dartSeq u v n).2 (dartSeq u v n).1)
public def faceSeq (u v : V) (n : ℕ) : V := (P.dartSeq u v n).1
public def OnFace (u v x : V) : Prop := ∃ n, P.faceSeq u v n = x
public def DartOnFace (u v a b : V) : Prop := ∃ n, P.dartSeq u v n = (a, b)
public structure SubData where
  W : Finset V
  K : V → V → Prop
  K_symm : ∀ {u v}, K u v → K v u
  K_adj : ∀ {u v}, K u v → P.adj u v
  K_mem : ∀ {u v}, K u v → u ∈ W
  W_sub : W ⊆ P.verts
public noncomputable def subRot (K : V → V → Prop) (v u : V) : V :=
  if h : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) then (P.rot v)^[Nat.find h] u else u
section subRot
variable {P} {K : V → V → Prop} (hK : ∀ {u v}, K u v → P.adj u v)
include hK
lemma subRot_exists {v u : V} (h : K v u) : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := by
  obtain ⟨n, hn, hnu⟩ := P.rot_period (hK h)
  exact ⟨n, hn, by rwa [hnu]⟩
lemma subRot_eq {v u : V} (h : K v u) :
    P.subRot K v u = (P.rot v)^[Nat.find (subRot_exists hK h)] u := by
  unfold subRot; rw [dif_pos (subRot_exists hK h)]
lemma subRot_K {v u : V} (h : K v u) : K v (P.subRot K v u) := by
  rw [subRot_eq hK h]; exact (Nat.find_spec (subRot_exists hK h)).2
lemma subRot_inj {v u w : V} (hu : K v u) (hw : K v w) (h : P.subRot K v u = P.subRot K v w) :
    u = w := by
  rw [subRot_eq hK hu, subRot_eq hK hw] at h
  set a := Nat.find (subRot_exists hK hu) with ha
  set b := Nat.find (subRot_exists hK hw) with hb
  have ha0 : 0 < a := (Nat.find_spec (subRot_exists hK hu)).1
  have hb0 : 0 < b := (Nat.find_spec (subRot_exists hK hw)).1
  have key : ∀ {u w : V} (hu : K v u) (hw : K v w) (a b : ℕ), 0 < a →
      (∀ m, m < b → ¬ (0 < m ∧ K v ((P.rot v)^[m] w))) → a ≤ b →
      (P.rot v)^[a] u = (P.rot v)^[b] w → u = w := by
    intro u w hu hw a b ha0 hbmin hab h
    have h' : (P.rot v)^[a] u = (P.rot v)^[a] ((P.rot v)^[b - a] w) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab]; exact h
    have hu' := P.rot_iterate_inj (hK hu) (P.rot_iterate_adj (hK hw) _) a h'
    by_cases hba : b - a = 0
    · rw [hba] at hu'; simpa using hu'
    · exfalso
      exact hbmin (b - a) (by omega) ⟨by omega, hu' ▸ hu⟩
  rcases le_total a b with hab | hab
  · exact key hu hw a b ha0 (fun m hm => Nat.find_min (subRot_exists hK hw) hm) hab h
  · exact (key hw hu b a hb0 (fun m hm => Nat.find_min (subRot_exists hK hu) hm) hab h.symm).symm
lemma subRot_orbit {v u w : V} (hu : K v u) (hw : K v w) :
    ∃ n, (P.subRot K v)^[n] u = w := by
  obtain ⟨m, hm⟩ := P.rot_orbit (hK hu) (hK hw)
  induction m using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact ⟨0, by simpa [h0] using hm⟩
    · have hk : Nat.find (subRot_exists hK hu) ≤ m :=
        Nat.find_min' (subRot_exists hK hu) ⟨hpos, hm ▸ hw⟩
      have hk0 : 0 < Nat.find (subRot_exists hK hu) := (Nat.find_spec (subRot_exists hK hu)).1
      have h2 : (P.rot v)^[m - Nat.find (subRot_exists hK hu)] (P.subRot K v u) = w := by
        rw [subRot_eq hK hu, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]; exact hm
      obtain ⟨n, hn⟩ := ih _ (by omega) (subRot_K hK hu) h2
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
lemma subRot_side (E : V → V → Prop) (hE : ∀ {u v}, E u v → K u v) (s : V → V → Bool)
    (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
    (hflip : ∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ E u v)) {u v : V} (huv : K u v)
    (hvu : K v u) : s v (P.subRot K v u) = s u v := by
  rw [subRot_eq hK hvu]
  have key : ∀ j, 0 < j → j ≤ Nat.find (subRot_exists hK hvu) →
      s v ((P.rot v)^[j] u) = s u v := by
    intro j hj0 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simpa using hface (hK huv)
      · have hjlt : j < Nat.find (subRot_exists hK hvu) := by omega
        have hnot := Nat.find_min (subRot_exists hK hvu) hjlt
        have hw : P.adj v ((P.rot v)^[j] u) := P.rot_iterate_adj (hK hvu) j
        have hnE : ¬ E v ((P.rot v)^[j] u) := fun he => hnot ⟨hpos, hE he⟩
        have hsym : s v ((P.rot v)^[j] u) = s ((P.rot v)^[j] u) v := by
          by_contra hne; exact hnE ((hflip hw).1 hne)
        rw [Function.iterate_succ_apply', hface (P.adj_symm hw), ← hsym]
        exact ih hpos (by omega)
  exact key _ (Nat.find_spec (subRot_exists hK hvu)).1 le_rfl
end subRot
public noncomputable def restrict (D : P.SubData) : PGraph V where
  verts := D.W
  adj := D.K
  adj_symm := D.K_symm
  adj_irrefl v h := P.adj_irrefl v (D.K_adj h)
  adj_mem := D.K_mem
  rot := P.subRot D.K
  rot_adj := fun h => subRot_K D.K_adj h
  rot_inj := fun hu hw h => subRot_inj D.K_adj hu hw h
  rot_orbit := fun hu hw => subRot_orbit D.K_adj hu hw
  jordan := by
    intro E hEs hEK hEv
    have hEadj : ∀ {u v}, E u v → P.adj u v := fun h => D.K_adj (hEK h)
    have hev : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
      intro v
      have : P.verts.filter (fun u => E v u) = D.W.filter (fun u => E v u) := by
        ext u; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨-, h⟩; exact ⟨D.K_mem (D.K_symm (hEK h)), h⟩
        · rintro ⟨-, h⟩; exact ⟨P.adj_mem' (hEadj h), h⟩
      rw [this]; exact hEv v
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hev
    exact ⟨s, fun h => subRot_side D.K_adj E hEK s hface hflip h (D.K_symm h),
      fun h => hflip (D.K_adj h)⟩
@[simp] lemma restrict_verts (D : P.SubData) : (P.restrict D).verts = D.W := rfl
@[simp] lemma restrict_adj (D : P.SubData) : (P.restrict D).adj = D.K := rfl
@[simp] lemma restrict_rot (D : P.SubData) : (P.restrict D).rot = P.subRot D.K := rfl
public noncomputable def deleteVerts (Z : Finset V) : PGraph V := P.restrict
  { W := P.verts \ Z
    K := fun u v => P.adj u v ∧ u ∉ Z ∧ v ∉ Z
    K_symm := fun ⟨h, hu, hv⟩ => ⟨P.adj_symm h, hv, hu⟩
    K_adj := fun h => h.1
    K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨P.adj_mem h, hu⟩
    W_sub := Finset.sdiff_subset }
public noncomputable def deleteEdge (a b : V) : PGraph V := P.restrict
  { W := P.verts
    K := fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
    K_symm := fun ⟨h, hn⟩ => ⟨P.adj_symm h, fun h' => hn (by tauto)⟩
    K_adj := fun h => h.1
    K_mem := fun h => P.adj_mem h.1
    W_sub := subset_rfl }
public noncomputable def rotInv (v u : V) : V :=
  if h : ∃ w, P.adj v w ∧ P.rot v w = u then Classical.choose h else u
lemma rotInv_spec {v u : V} (h : P.adj v u) : P.adj v (P.rotInv v u) ∧ P.rot v (P.rotInv v u) = u := by
  have hex : ∃ w, P.adj v w ∧ P.rot v w = u := by
    obtain ⟨n, hn, hnu⟩ := P.rot_period h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨(P.rot v)^[m] u, P.rot_iterate_adj h m, by rw [← Function.iterate_succ_apply' (P.rot v) m u]; exact hnu⟩
  unfold rotInv; rw [dif_pos hex]; exact Classical.choose_spec hex
lemma rot_rotInv {v u : V} (h : P.adj v u) : P.rot v (P.rotInv v u) = u := (P.rotInv_spec h).2
lemma rotInv_rot {v u : V} (h : P.adj v u) : P.rotInv v (P.rot v u) = u :=
  P.rot_inj (P.rotInv_spec (P.rot_adj h)).1 h (P.rot_rotInv (P.rot_adj h))
lemma rotInv_adj {v u : V} (h : P.adj v u) : P.adj v (P.rotInv v u) := (P.rotInv_spec h).1
public def Connected : Prop := ∀ u ∈ P.verts, ∀ v ∈ P.verts, P.ReachIn ↑P.verts u v
public def TwoConnected : Prop :=
  3 ≤ P.verts.card ∧ P.Connected ∧ ∀ z ∈ P.verts, (P.deleteVerts {z}).Connected
public def IsFaceCycle (u v : V) (n : ℕ) : Prop :=
  P.adj u v ∧ 3 ≤ n ∧ P.dartSeq u v n = (u, v) ∧
    ∀ i j, i < n → j < n → P.faceSeq u v i = P.faceSeq u v j → i = j
public def faceSeg (u0 v0 : V) (i j : ℕ) : Set V := {w | ∃ t, i ≤ t ∧ t ≤ j ∧ P.faceSeq u0 v0 t = w}
public def SegInj (u0 v0 : V) (i j : ℕ) : Prop :=
  ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → P.faceSeq u0 v0 s = P.faceSeq u0 v0 t → s = t
end PGraph
end GNW
end

-- === MOD 8: GNW.PlanarFromMap ===
section
open Classical
namespace GNW
namespace PGraph
section ofRotation
variable {V : Type*} {H : SimpleGraph V} (ρ : H.RotationSystem)
public noncomputable def rotOf (v u : V) : V :=
  if h : H.Adj v u then (ρ.σ ⟨(v, u), h⟩).snd else u
lemma rotOf_eq {v u : V} (h : H.Adj v u) : rotOf ρ v u = (ρ.σ ⟨(v, u), h⟩).snd := dif_pos h
lemma rotOf_adj {v u : V} (h : H.Adj v u) : H.Adj v (rotOf ρ v u) := by
  rw [rotOf_eq ρ h]
  have := (ρ.σ ⟨(v, u), h⟩).adj
  rwa [ρ.fst_σ] at this
lemma σ_toProd (d : H.Dart) : (ρ.σ d).toProd = (d.fst, rotOf ρ d.fst d.snd) := by
  ext
  · exact ρ.fst_σ d
  · rw [rotOf_eq ρ d.adj]
lemma fst_σ_pow (d : H.Dart) (n : ℕ) : ((ρ.σ ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ρ.fst_σ, ih]
lemma rotOf_iterate {v u : V} (h : H.Adj v u) (n : ℕ) :
    (rotOf ρ v)^[n] u = ((ρ.σ ^ n) ⟨(v, u), h⟩).snd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
    have h1 := congrArg Prod.snd (σ_toProd ρ ((ρ.σ ^ n) ⟨(v, u), h⟩))
    simp only at h1
    rw [h1, fst_σ_pow]
theorem jordan_of_sphere [Fintype V] (hs : ρ.toCMap.IsSphere) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → H.Adj u v)
    (hEv : ∀ v, Even ((Finset.univ : Finset V).filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, H.Adj u v → s v (rotOf ρ v u) = s u v) ∧
      (∀ {u v}, H.Adj u v → (s u v ≠ s v u ↔ E u v)) := by
  let Ed : Finset H.Dart := Finset.univ.filter (fun d => E d.fst d.snd)
  have hmem : ∀ d, d ∈ Ed ↔ E d.fst d.snd := by
    intro d; simp [Ed]
  have hE : ∀ d ∈ Ed, ρ.toCMap.α d ∈ Ed := by
    intro d hd
    rw [hmem] at hd ⊢
    simpa using hEs hd
  have hev : ∀ x, Even (Ed.filter fun d => ρ.toCMap.vert d = x).card := by
    intro x
    obtain ⟨d0, rfl⟩ := ρ.toCMap.vert_surjective x
    have hcard : (Ed.filter fun d => ρ.toCMap.vert d = ρ.toCMap.vert d0).card =
        ((Finset.univ : Finset V).filter (fun u => E d0.fst u)).card := by
      apply Finset.card_bij (fun d _ => d.snd)
      · intro d hd
        rw [Finset.mem_filter, hmem, ρ.vert_eq_vert_iff] at hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hd.2]; exact hd.1
      · intro d hd e he hde
        rw [Finset.mem_filter, ρ.vert_eq_vert_iff] at hd he
        apply SimpleGraph.Dart.ext
        exact Prod.ext (hd.2.trans he.2.symm) hde
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨⟨(d0.fst, u), hEa hu⟩, ?_, rfl⟩
        rw [Finset.mem_filter, hmem, ρ.vert_eq_vert_iff]
        exact ⟨hu, rfl⟩
    rw [hcard]; exact hEv d0.fst
  obtain ⟨s, hface, hside⟩ := ρ.toCMap.even_side hs Ed hE hev
  refine ⟨fun u v => if h : H.Adj u v then decide (s ⟨(u, v), h⟩) else false, ?_, ?_⟩
  · intro u v h
    have h' := rotOf_adj ρ h.symm
    dsimp only
    rw [dif_pos h', dif_pos h]
    have hφ : ρ.toCMap.φ ⟨(u, v), h⟩ = ⟨(v, rotOf ρ v u), h'⟩ := by
      apply SimpleGraph.Dart.ext
      rw [CMap.φ_apply, SimpleGraph.RotationSystem.toCMap_α_apply, SimpleGraph.RotationSystem.toCMap_σ,
        σ_toProd]
      rfl
    rw [← hφ]
    exact decide_eq_decide.2 (hface _)
  · intro u v h
    dsimp only
    rw [dif_pos h, dif_pos h.symm]
    have hα : ρ.toCMap.α ⟨(u, v), h⟩ = ⟨(v, u), h.symm⟩ := rfl
    have key := hside ⟨(u, v), h⟩
    rw [hmem, hα] at key
    change E u v ↔ _ at key
    rw [key]
    by_cases h1 : s ⟨(u, v), h⟩ <;> by_cases h2 : s ⟨(v, u), h.symm⟩ <;> simp [h1, h2]
variable [Fintype V]
public noncomputable def ofRotation (hc : H.Connected) (he : ρ.euler = 2) : PGraph V where
  verts := Finset.univ
  adj := H.Adj
  adj_symm h := h.symm
  adj_irrefl _ := H.irrefl
  adj_mem _ := Finset.mem_univ _
  rot := rotOf ρ
  rot_adj h := rotOf_adj ρ h
  rot_inj := by
    intro v u w hu hw h
    rw [rotOf_eq ρ hu, rotOf_eq ρ hw] at h
    have h1 : ρ.σ ⟨(v, u), hu⟩ = ρ.σ ⟨(v, w), hw⟩ := by
      apply SimpleGraph.Dart.ext
      refine Prod.ext ?_ h
      exact (ρ.fst_σ ⟨(v, u), hu⟩).trans (ρ.fst_σ ⟨(v, w), hw⟩).symm
    exact congrArg (fun d : H.Dart => d.toProd.2) (ρ.σ.injective h1)
  rot_orbit := by
    intro v u w hu hw
    obtain ⟨n, hn⟩ := (ρ.sameCycle ⟨(v, u), hu⟩ ⟨(v, w), hw⟩ rfl).exists_nat_pow_eq
    exact ⟨n, by rw [rotOf_iterate ρ hu, hn]⟩
  jordan := by
    intro E hEs hEa hEv
    by_cases hV : 2 ≤ Nat.card V
    · have hs : ρ.toCMap.IsSphere :=
        ⟨ρ.toCMap_connected_of_connected hc,
          (ρ.euler_eq_toCMap_euler_of_connected hc hV) ▸ he⟩
      exact jordan_of_sphere ρ hs E hEs hEa hEv
    · refine ⟨fun _ _ => false, fun _ => rfl, fun {u v} h => ?_⟩
      exfalso
      have : Nontrivial V := ⟨⟨u, v, H.ne_of_adj h⟩⟩
      have := Finite.one_lt_card_iff_nontrivial.2 this
      omega
@[simp] lemma ofRotation_verts (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).verts = Finset.univ := rfl
@[simp] lemma ofRotation_adj (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).adj = H.Adj := rfl
@[simp] lemma ofRotation_rot (hc : H.Connected) (he : ρ.euler = 2) :
    (ofRotation ρ hc he).rot = rotOf ρ := rfl
end ofRotation
end PGraph
theorem pgraph_of_planar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hp : G.IsPlanar) :
    ∃ P : PGraph V, P.verts = Finset.univ ∧ ∀ u v, P.adj u v ↔ G.Adj u v := by
  obtain ⟨H, hGH, hc, ρ, he⟩ := hp
  let P := PGraph.ofRotation ρ hc he
  let D : P.SubData :=
    { W := Finset.univ
      K := G.Adj
      K_symm := fun h => h.symm
      K_adj := fun h => hGH h
      K_mem := fun _ => Finset.mem_univ _
      W_sub := fun _ _ => Finset.mem_univ _ }
  exact ⟨P.restrict D, rfl, fun _ _ => Iff.rfl⟩
end GNW
end

-- === MOD 9: GNW.PlanarFaceDelete ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
public def faceStep (d : V × V) : V × V := (d.2, P.rot d.2 d.1)
lemma dartSeq_eq_iterate (u v : V) (n : ℕ) : P.dartSeq u v n = P.faceStep^[n] (u, v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl
lemma dartSeq_shift (u v : V) (m n : ℕ) :
    P.dartSeq u v (m + n) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 n := by
  rw [dartSeq_eq_iterate, dartSeq_eq_iterate, dartSeq_eq_iterate, Nat.add_comm,
    Function.iterate_add_apply]
lemma faceStep_adj {d : V × V} (h : P.adj d.1 d.2) : P.adj (P.faceStep d).1 (P.faceStep d).2 :=
  P.rot_adj (P.adj_symm h)
lemma faceStep_inj {d e : V × V} (hd : P.adj d.1 d.2) (he : P.adj e.1 e.2)
    (h : P.faceStep d = P.faceStep e) : d = e := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨e1, e2⟩ := e
  simp only [faceStep, Prod.mk.injEq] at h hd he
  obtain ⟨rfl, h2⟩ := h
  rw [P.rot_inj (P.adj_symm hd) (P.adj_symm he) h2]
lemma faceStep_iterate_adj {d : V × V} (h : P.adj d.1 d.2) (n : ℕ) :
    P.adj (P.faceStep^[n] d).1 (P.faceStep^[n] d).2 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.faceStep_adj ih
lemma faceStep_iterate_inj {d e : V × V} (hd : P.adj d.1 d.2) (he : P.adj e.1 e.2) (n : ℕ)
    (h : P.faceStep^[n] d = P.faceStep^[n] e) : d = e := by
  induction n generalizing d e with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact P.faceStep_inj hd he (ih (P.faceStep_adj hd) (P.faceStep_adj he) h)
lemma faceStep_period {d : V × V} (h : P.adj d.1 d.2) : ∃ n, 0 < n ∧ P.faceStep^[n] d = d := by
  have hmem : ∀ n, P.faceStep^[n] d ∈ P.verts ×ˢ P.verts := fun n =>
    Finset.mem_product.2 ⟨P.adj_mem (P.faceStep_iterate_adj h n),
      P.adj_mem' (P.faceStep_iterate_adj h n)⟩
  let f : ℕ → (P.verts ×ˢ P.verts : Finset (V × V)) := fun n => ⟨P.faceStep^[n] d, hmem n⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ i j, i < j → P.faceStep^[i] d = P.faceStep^[j] d →
      ∃ n, 0 < n ∧ P.faceStep^[n] d = d := by
    intro i j hij he
    refine ⟨j - i, by omega, ?_⟩
    have : P.faceStep^[i] (P.faceStep^[j - i] d) = P.faceStep^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]; exact he.symm
    exact P.faceStep_iterate_inj (P.faceStep_iterate_adj h _) h i this
  have hf' : P.faceStep^[i] d = P.faceStep^[j] d := congrArg Subtype.val hf
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hf'
  · exact key j i hlt hf'.symm
lemma dartSeq_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)
lemma dartSeq_periodic {u v : V} (h : P.adj u v) : ∃ n, 0 < n ∧ P.dartSeq u v n = (u, v) := by
  obtain ⟨n, hn, he⟩ := P.faceStep_period (d := (u, v)) h
  exact ⟨n, hn, by rw [dartSeq_eq_iterate]; exact he⟩
lemma dartOnFace_symm {u v a b : V} (h : P.adj u v) (hf : P.DartOnFace u v a b) :
    P.DartOnFace a b u v := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨p, hp, hpe⟩ := P.faceStep_period (d := (u, v)) h
  refine ⟨(p - 1) * n, ?_⟩
  rw [dartSeq_eq_iterate] at hn ⊢
  rw [← hn, ← Function.iterate_add_apply]
  have hpn : (p - 1) * n + n = p * n := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [hpn]
  exact Function.IsPeriodicPt.mul_const (f := P.faceStep) (m := p) (x := (u, v)) hpe n
lemma dartOnFace_trans {u v a b c d : V} (h1 : P.DartOnFace u v a b) (h2 : P.DartOnFace a b c d) :
    P.DartOnFace u v c d := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨n + m, ?_⟩
  rw [dartSeq_shift, hn]; exact hm
lemma dartOnFace_refl (u v : V) : P.DartOnFace u v u v := ⟨0, rfl⟩
lemma dartOnFace_one (u v : V) : P.DartOnFace u v v (P.rot v u) := ⟨1, rfl⟩
lemma dartOnFace_step_iff {a b u v : V} (h : P.adj u v) :
    P.DartOnFace a b v (P.rot v u) ↔ P.DartOnFace a b u v :=
  ⟨fun h1 => P.dartOnFace_trans h1 (P.dartOnFace_symm h (P.dartOnFace_one u v)),
    fun h1 => P.dartOnFace_trans h1 (P.dartOnFace_one u v)⟩
public def FaceBd (a b x y : V) : Prop := P.adj x y ∧ (P.DartOnFace a b x y ↔ ¬ P.DartOnFace a b y x)
lemma faceBd_symm {a b x y : V} (h : P.FaceBd a b x y) : P.FaceBd a b y x :=
  ⟨P.adj_symm h.1, by have := h.2; tauto⟩
lemma faceBd_even {a b : V} (v : V) :
    Even (P.verts.filter (fun u => P.FaceBd a b v u)).card := by
  set A := P.verts.filter (fun u => P.adj v u ∧ P.DartOnFace a b u v) with hA
  set B := P.verts.filter (fun u => P.adj v u ∧ P.DartOnFace a b v u) with hB
  have himg : A.image (P.rot v) = B := by
    ext w
    simp only [Finset.mem_image, hA, hB, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨-, hvu, hf⟩, rfl⟩
      exact ⟨P.adj_mem' (P.rot_adj hvu), P.rot_adj hvu,
        (P.dartOnFace_step_iff (P.adj_symm hvu)).2 hf⟩
    · rintro ⟨-, hvw, hf⟩
      refine ⟨P.rotInv v w, ⟨P.adj_mem' (P.rotInv_adj hvw), P.rotInv_adj hvw, ?_⟩,
        P.rot_rotInv hvw⟩
      have h' : P.DartOnFace a b v (P.rot v (P.rotInv v w)) := by rw [P.rot_rotInv hvw]; exact hf
      exact (P.dartOnFace_step_iff (P.adj_symm (P.rotInv_adj hvw))).1 h'
  have hcard : B.card = A.card := by
    rw [← himg]
    exact Finset.card_image_of_injOn (fun x hx y hy hxy =>
      P.rot_inj (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1 hxy)
  have hsplit : P.verts.filter (fun u => P.FaceBd a b v u) = (B \ A) ∪ (A \ B) := by
    ext u
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, hA, hB]
    unfold FaceBd
    tauto
  have hdisj : (B \ A) ∩ (A \ B) = ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro h; exact absurd h.1.1 h.2.2
    · intro h; simp at h
  have e1 := Finset.card_union_add_card_inter (B \ A) (A \ B)
  have e2 := Finset.card_sdiff_add_card_inter B A
  have e3 := Finset.card_sdiff_add_card_inter A B
  rw [hdisj, Finset.card_empty, ← hsplit] at e1
  rw [Finset.inter_comm] at e2
  exact ⟨A.card - (A ∩ B).card, by omega⟩
public inductive Merged (D : P.SubData) (u0 v0 : V) : V → V → Prop
  | base : Merged D u0 v0 u0 v0
  | step {a b : V} : Merged D u0 v0 a b → Merged D u0 v0 b (P.rot b a)
  | cross {a b : V} : Merged D u0 v0 a b → ¬ D.K a b → Merged D u0 v0 b a
lemma merged_adj (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b : V}
    (h : P.Merged D u0 v0 a b) : P.adj a b := by
  induction h with
  | base => exact h0
  | step _ ih => exact P.rot_adj (P.adj_symm ih)
  | cross _ _ ih => exact P.adj_symm ih
lemma merged_dartSeq (D : P.SubData) (u0 v0 : V) (n : ℕ) :
    P.Merged D u0 v0 (P.dartSeq u0 v0 n).1 (P.dartSeq u0 v0 n).2 := by
  induction n with
  | zero => exact Merged.base
  | succ n ih => exact Merged.step ih
lemma onFace_merged (D : P.SubData) {u0 v0 x : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x) :
    ∃ u, P.Merged D u0 v0 u x := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨p, hp, hpe⟩ := P.dartSeq_periodic h0
  refine ⟨(P.dartSeq u0 v0 (n + p - 1)).1, ?_⟩
  have h := P.merged_dartSeq D u0 v0 (n + p - 1)
  have hnp : P.dartSeq u0 v0 (p + n) = P.dartSeq u0 v0 n := by
    rw [dartSeq_shift, hpe]
  have h2 : (P.dartSeq u0 v0 (n + p - 1 + 1)).1 = x := by
    rw [Nat.sub_add_cancel (show 1 ≤ n + p by omega), Nat.add_comm, hnp]; exact hn
  have he : (P.dartSeq u0 v0 (n + p - 1)).2 = x := h2
  rw [he] at h; exact h
private lemma bool_flip_aux {p q r : Bool} {X Y : Prop} (h : p ≠ q ↔ (X ↔ ¬ Y)) :
    (q = r ↔ Y) ↔ (p = r ↔ X) := by
  cases p <;> cases q <;> cases r <;> by_cases hX : X <;> by_cases hY : Y <;> simp_all
theorem merged_sameFace (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b c d : V}
    (hab : D.K a b) (hcd : D.K c d) (h1 : P.Merged D u0 v0 a b) (h2 : P.Merged D u0 v0 c d)
    (hconn : (P.restrict D).ReachIn ↑D.W a c) : (P.restrict D).DartOnFace a b c d := by
  set Q := P.restrict D with hQ
  let E : V → V → Prop := Q.FaceBd a b
  have hEK : ∀ {x y}, E x y → D.K x y := fun h => h.1
  have hEs : ∀ {x y}, E x y → E y x := fun h => Q.faceBd_symm h
  have hEadj : ∀ {x y}, E x y → P.adj x y := fun h => D.K_adj h.1
  have hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
    intro v
    have : P.verts.filter (fun u => E v u) = Q.verts.filter (fun u => E v u) := by
      ext u; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩; exact ⟨D.K_mem (D.K_symm (hEK h)), h⟩
      · rintro ⟨-, h⟩; exact ⟨P.adj_mem' (hEadj h), h⟩
    rw [this]; exact Q.faceBd_even (a := a) (b := b) v
  obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
  have hM : ∀ {x y}, P.Merged D u0 v0 x y → s x y = s u0 v0 := by
    intro x y hm
    induction hm with
    | base => rfl
    | @step x y hm ih => rw [hface (P.merged_adj D h0 hm), ih]
    | @cross x y hm hK ih =>
      have hxy := P.merged_adj D h0 hm
      have : s x y = s y x := by
        by_contra hne
        exact hK (hEK ((hflip hxy).1 hne))
      rw [← this, ih]
  have hsK : ∀ {x y}, D.K x y → s y (Q.rot y x) = s x y := fun h =>
    subRot_side D.K_adj E hEK s hface hflip h (D.K_symm h)
  let R : V → V → Prop := fun x y => (s x y = s a b ↔ Q.DartOnFace a b x y)
  have hRab : R a b := ⟨fun _ => Q.dartOnFace_refl a b, fun _ => rfl⟩
  have hR1 : ∀ {x y}, D.K x y → (R y (Q.rot y x) ↔ R x y) := by
    intro x y h
    show (s y (Q.rot y x) = s a b ↔ Q.DartOnFace a b y (Q.rot y x)) ↔
      (s x y = s a b ↔ Q.DartOnFace a b x y)
    rw [hsK h, Q.dartOnFace_step_iff (a := a) (b := b) (show Q.adj x y from h)]
  have hR2 : ∀ {x y}, D.K x y → (R y x ↔ R x y) := by
    intro x y h
    have h' : s x y ≠ s y x ↔ (Q.DartOnFace a b x y ↔ ¬ Q.DartOnFace a b y x) :=
      (hflip (D.K_adj h)).trans ⟨fun he => he.2, fun he => ⟨h, he⟩⟩
    show (s y x = s a b ↔ Q.DartOnFace a b y x) ↔ (s x y = s a b ↔ Q.DartOnFace a b x y)
    exact bool_flip_aux h'
  have hR3 : ∀ {x y z}, D.K x y → D.K x z → R x y → R x z := by
    intro x y z hy hz hr
    have key : ∀ n, R x ((Q.rot x)^[n] y) := by
      intro n
      induction n with
      | zero => exact hr
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hw : D.K x ((Q.rot x)^[n] y) := Q.rot_iterate_adj (show Q.adj x y from hy) n
        exact (hR1 (D.K_symm hw)).2 ((hR2 hw).2 ih)
    obtain ⟨n, hn⟩ := Q.rot_orbit (show Q.adj x y from hy) (show Q.adj x z from hz)
    rw [← hn]; exact key n
  have hR4 : ∀ x, Relation.ReflTransGen (Q.adjIn ↑D.W) a x → ∀ y, D.K x y → R x y := by
    intro x hx
    induction hx with
    | refl => intro y hy; exact hR3 hab hy hRab
    | @tail x' x'' _ hst ih =>
      intro y hy
      have hk : D.K x' x'' := hst.1
      exact hR3 (D.K_symm hk) hy ((hR2 hk).2 (ih x'' hk))
  exact (hR4 c hconn d hcd).1 (by rw [hM h2, hM h1])
lemma merged_subRot (D : P.SubData) {u0 v0 u x : V} (hx : P.Merged D u0 v0 u x)
    (hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u)) :
    P.Merged D u0 v0 x ((P.rot x)^[Nat.find hex] u) := by
  have hm : ∀ j, 0 < j → j ≤ Nat.find hex → P.Merged D u0 v0 x ((P.rot x)^[j] u) := by
    intro j hj0 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with hj | hpos
      · subst hj; exact Merged.step hx
      · have hjlt : j < Nat.find hex := by omega
        have hnot := Nat.find_min hex hjlt
        have hnK : ¬ D.K x ((P.rot x)^[j] u) := fun hK => hnot ⟨hpos, hK⟩
        have := Merged.cross (ih hpos (by omega)) hnK
        rw [Function.iterate_succ_apply']
        exact Merged.step this
  exact hm _ (Nat.find_spec hex).1 le_rfl
theorem merged_onFace (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) {a b u x : V}
    (hab : D.K a b) (h1 : P.Merged D u0 v0 a b) (hx : P.Merged D u0 v0 u x) (hxW : x ∈ D.W)
    (hxdeg : ∃ w, D.K x w) (hconn : (P.restrict D).ReachIn ↑D.W a x) :
    (P.restrict D).OnFace a b x := by
  have hux : P.adj u x := P.merged_adj D h0 hx
  obtain ⟨w, hw⟩ := hxdeg
  have hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u) := by
    obtain ⟨n, hn⟩ := P.rot_orbit (P.adj_symm hux) (D.K_adj hw)
    obtain ⟨p, hp, hpu⟩ := P.rot_period (P.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hw
  have hy := P.merged_subRot D hx hex
  obtain ⟨n, hn⟩ := P.merged_sameFace D h0 hab (Nat.find_spec hex).2 h1 hy hconn
  exact ⟨n, by show ((P.restrict D).dartSeq a b n).1 = x; rw [hn]⟩
end PGraph
end GNW
end

-- === MOD 10: GNW.PlanarInsert ===
section
open Classical
namespace GNW
public noncomputable def cycIns {V : Type*} (f : V → V) (x y u : V) : V :=
  if u = x then y else if u = y then f x else f u
section cycIns
variable {V : Type*} {S : V → Prop} {f : V → V} {x y : V}
lemma cycIns_mem (hS : ∀ {u}, S u → S (f u)) (hx : S x) {u : V} (hu : S u ∨ u = y) :
    S (cycIns f x y u) ∨ cycIns f x y u = y := by
  unfold cycIns
  split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl (hS hx)
  · rcases hu with hu | hu
    · exact Or.inl (hS hu)
    · exact absurd hu h2
lemma cycIns_inj (hS : ∀ {u}, S u → S (f u)) (hinj : ∀ {u w}, S u → S w → f u = f w → u = w)
    (hx : S x) (hy : ¬ S y) {u w : V} (hu : S u ∨ u = y) (hw : S w ∨ w = y)
    (h : cycIns f x y u = cycIns f x y w) : u = w := by
  have hfx : S (f x) := hS hx
  have key : ∀ {u}, S u ∨ u = y → u ≠ y → S u := fun hu hne => hu.resolve_right hne
  unfold cycIns at h
  by_cases hux : u = x
  · by_cases hwx : w = x
    · rw [hux, hwx]
    · exfalso
      rw [if_pos hux, if_neg hwx] at h
      by_cases hwy : w = y
      · rw [if_pos hwy] at h; exact hy (h ▸ hfx)
      · rw [if_neg hwy] at h; exact hy (h ▸ hS (key hw hwy))
  · by_cases hwx : w = x
    · exfalso
      rw [if_neg hux, if_pos hwx] at h
      by_cases huy : u = y
      · rw [if_pos huy] at h; exact hy (h.symm ▸ hfx)
      · rw [if_neg huy] at h; exact hy (h.symm ▸ hS (key hu huy))
    · rw [if_neg hux, if_neg hwx] at h
      by_cases huy : u = y
      · by_cases hwy : w = y
        · rw [huy, hwy]
        · rw [if_pos huy, if_neg hwy] at h
          exact absurd (hinj hx (key hw hwy) h).symm hwx
      · by_cases hwy : w = y
        · rw [if_neg huy, if_pos hwy] at h
          exact absurd (hinj (key hu huy) hx h) hux
        · rw [if_neg huy, if_neg hwy] at h
          exact hinj (key hu huy) (key hw hwy) h
lemma cycIns_iterate_mem (hS : ∀ {u}, S u → S (f u)) {u : V} (hu : S u) (n : ℕ) : S (f^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact hS ih
lemma cycIns_orbit (hS : ∀ {u}, S u → S (f u)) (horb : ∀ {u w}, S u → S w → ∃ n, f^[n] u = w)
    (hx : S x) (hy : ¬ S y) {u w : V} (hu : S u ∨ u = y) (hw : S w ∨ w = y) :
    ∃ n, (cycIns f x y)^[n] u = w := by
  set g := cycIns f x y with hg
  have hfx : S (f x) := hS hx
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have gx : g x = y := by simp [hg, cycIns]
  have gy : g y = f x := by simp [hg, cycIns, hxy.symm]
  have step : ∀ {u}, S u → ∃ k, g^[k] u = f u := by
    intro u hu
    by_cases hux : u = x
    · refine ⟨2, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hux, gx, gy]
    · refine ⟨1, ?_⟩
      have huy : u ≠ y := fun e => hy (e ▸ hu)
      simp [hg, cycIns, hux, huy]
  have lift : ∀ n {u}, S u → ∃ k, g^[k] u = f^[n] u := by
    intro n
    induction n with
    | zero => intro u _; exact ⟨0, rfl⟩
    | succ n ih =>
      intro u hu
      obtain ⟨k, hk⟩ := ih hu
      obtain ⟨k', hk'⟩ := step (cycIns_iterate_mem (S := S) (f := f) hS hu n)
      refine ⟨k' + k, ?_⟩
      rw [Function.iterate_add_apply, hk, hk', Function.iterate_succ_apply']
  have reach : ∀ {u w}, S u → S w → ∃ k, g^[k] u = w := by
    intro u w hu hw
    obtain ⟨n, hn⟩ := horb hu hw
    obtain ⟨k, hk⟩ := lift n hu
    exact ⟨k, hk.trans hn⟩
  rcases hu with hu | rfl
  · rcases hw with hw | rfl
    · exact reach hu hw
    · obtain ⟨k, hk⟩ := reach hu hx
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, gx]⟩
  · rcases hw with hw | rfl
    · obtain ⟨k, hk⟩ := reach hfx hw
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, gy, hk]⟩
    · exact ⟨0, rfl⟩
end cycIns
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma ins_dartSeq_succ (u v : V) (n : ℕ) :
    P.dartSeq u v (n + 1) = ((P.dartSeq u v n).2, P.rot (P.dartSeq u v n).2 (P.dartSeq u v n).1) :=
  rfl
lemma ins_dartSeq_add (u v : V) (n k : ℕ) :
    P.dartSeq u v (n + k) = P.dartSeq (P.dartSeq u v n).1 (P.dartSeq u v n).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, ins_dartSeq_succ, ih, ins_dartSeq_succ]
lemma ins_dartSeq_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)
lemma ins_succ_inj {p q p' q' : V} (h : P.adj p q) (h' : P.adj p' q')
    (e : (q, P.rot q p) = (q', P.rot q' p')) : (p, q) = (p', q') := by
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [P.rot_inj (P.adj_symm h) (P.adj_symm h') e2]
lemma ins_dartSeq_cancel {u v : V} (h : P.adj u v) (p : ℕ) :
    ∀ i, P.dartSeq u v (i + p) = P.dartSeq u v i → P.dartSeq u v p = (u, v) := by
  intro i
  induction i with
  | zero => intro e; rw [Nat.zero_add] at e; exact e
  | succ i ih =>
    intro e
    apply ih
    rw [Nat.add_right_comm, ins_dartSeq_succ, ins_dartSeq_succ] at e
    exact P.ins_succ_inj (P.ins_dartSeq_adj h _) (P.ins_dartSeq_adj h _) e
lemma ins_dartSeq_period {u v : V} (h : P.adj u v) : ∃ p, 0 < p ∧ P.dartSeq u v p = (u, v) := by
  have hmaps : ∀ n ∈ Finset.range ((P.verts ×ˢ P.verts).card + 1),
      P.dartSeq u v n ∈ P.verts ×ˢ P.verts := by
    intro n _
    have := P.ins_dartSeq_adj h n
    exact Finset.mem_product.2 ⟨P.adj_mem this, P.adj_mem' this⟩
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, P.ins_dartSeq_cancel h (j - i) i ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]; exact e.symm
  · refine ⟨i - j, by omega, P.ins_dartSeq_cancel h (i - j) j ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]; exact e
lemma ins_dartSeq_mul_add {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (q r : ℕ) :
    P.dartSeq u v (p * q + r) = P.dartSeq u v r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm, ins_dartSeq_add, hp, ih]
lemma ins_dartSeq_mod {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (n : ℕ) :
    P.dartSeq u v n = P.dartSeq u v (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  exact P.ins_dartSeq_mul_add hp _ _
lemma ins_dartOnFace_symm {u v a b : V} (h : P.adj u v) (hf : P.DartOnFace u v a b) :
    P.DartOnFace a b u v := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨p, hp0, hp⟩ := P.ins_dartSeq_period h
  refine ⟨p * (k + 1) - k, ?_⟩
  have hle : k ≤ p * (k + 1) := by nlinarith
  have := P.ins_dartSeq_add u v k (p * (k + 1) - k)
  rw [Nat.add_sub_cancel' hle, hk] at this
  rw [← this, ← Nat.add_zero (p * (k + 1)), P.ins_dartSeq_mul_add hp]
  rfl
lemma ins_dartOnFace_trans {u v a b c d : V} (h1 : P.DartOnFace u v a b)
    (h2 : P.DartOnFace a b c d) : P.DartOnFace u v c d := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [ins_dartSeq_add, hk, hl]⟩
lemma ins_dartOnFace_refl (u v : V) : P.DartOnFace u v u v := ⟨0, rfl⟩
lemma ins_dartSeq_noReturn {x y p q : V} {m : ℕ} (hm : P.dartSeq x y m = (p, q))
    (hne : (p, q) ≠ (x, y)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq x y t ≠ (p, q))
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) : P.dartSeq x y t ≠ (x, y) := by
  intro e
  have hmod := P.ins_dartSeq_mod e m
  rw [hm] at hmod
  have hlt : m % t < t := Nat.mod_lt _ ht0
  rcases Nat.eq_zero_or_pos (m % t) with h0 | hpos
  · rw [h0] at hmod; exact hne hmod
  · exact hmin _ hpos (by omega) hmod.symm
lemma ins_side_dartSeq {s : V → V → Bool} (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
    {u v : V} (h : P.adj u v) (n : ℕ) : s (P.dartSeq u v n).1 (P.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ins_dartSeq_succ]; exact (hface (P.ins_dartSeq_adj h n)).trans ih
lemma ins_dartSeq_congr {Q : PGraph V} (h : P.rot = Q.rot) (u v : V) (n : ℕ) :
    P.dartSeq u v n = Q.dartSeq u v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ins_dartSeq_succ, ins_dartSeq_succ, ih, h]
lemma ins_card_filter_xor (s : Finset V) (p q r c : V → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] [DecidablePred c] (hr : ∀ x, r x ↔ ¬ (p x ↔ q x))
    (hc : ∀ x, c x ↔ p x ∧ q x) :
    (s.filter r).card + 2 * (s.filter c).card = (s.filter p).card + (s.filter q).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 := hr x
  have h2 := hc x
  by_cases hp : p x <;> by_cases hq : q x <;> by_cases hrx : r x <;> by_cases hcx : c x <;>
    simp [hp, hq, hrx, hcx] at h1 h2 ⊢
lemma ins_even_filter_xor (s : Finset V) (p q r : V → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (hr : ∀ x, r x ↔ ¬ (p x ↔ q x)) (hp : Even (s.filter p).card)
    (hq : Even (s.filter q).card) : Even (s.filter r).card := by
  have := ins_card_filter_xor s p q r (fun x => p x ∧ q x) hr (fun _ => Iff.rfl)
  rw [Nat.even_iff] at hp hq ⊢
  omega
public def insAdj (a b : V) (u v : V) : Prop := P.adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
public noncomputable def insRot (a b a' b' : V) (v u : V) : V :=
  if v = a then cycIns (P.rot a) a' b u else if v = b then cycIns (P.rot b) b' a u else P.rot v u
section insertEdgeData
variable {P} {a b a' b' : V}
lemma insAdj_symm {u v : V} (h : P.insAdj a b u v) : P.insAdj a b v u := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (P.adj_symm h)
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
lemma insAdj_of_adj {u v : V} (h : P.adj u v) : P.insAdj a b u v := Or.inl h
lemma insAdj_ab : P.insAdj a b a b := Or.inr (Or.inl ⟨rfl, rfl⟩)
lemma insAdj_ba : P.insAdj a b b a := Or.inr (Or.inr ⟨rfl, rfl⟩)
lemma insAdj_at_a (hab : a ≠ b) (u : V) : P.insAdj a b a u ↔ P.adj a u ∨ u = b := by
  unfold insAdj
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
lemma insAdj_at_b (hab : a ≠ b) (u : V) : P.insAdj a b b u ↔ P.adj b u ∨ u = a := by
  unfold insAdj
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact absurd h.symm hab
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
lemma insAdj_at_other {v : V} (hva : v ≠ a) (hvb : v ≠ b) (u : V) :
    P.insAdj a b v u ↔ P.adj v u := by
  unfold insAdj
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h hva
    · exact absurd h hvb
  · exact Or.inl
lemma insRot_at_a (u : V) : P.insRot a b a' b' a u = cycIns (P.rot a) a' b u := by
  unfold insRot; rw [if_pos rfl]
lemma insRot_at_b (hab : a ≠ b) (u : V) : P.insRot a b a' b' b u = cycIns (P.rot b) b' a u := by
  unfold insRot; rw [if_neg (Ne.symm hab), if_pos rfl]
lemma insRot_at_other {v : V} (hva : v ≠ a) (hvb : v ≠ b) (u : V) :
    P.insRot a b a' b' v u = P.rot v u := by
  unfold insRot; rw [if_neg hva, if_neg hvb]
lemma insRot_a_a' : P.insRot a b a' b' a a' = b := by
  rw [insRot_at_a]; unfold cycIns; rw [if_pos rfl]
lemma insRot_a_b (hba' : b ≠ a') : P.insRot a b a' b' a b = P.rot a a' := by
  rw [insRot_at_a]; unfold cycIns; rw [if_neg hba', if_pos rfl]
lemma insRot_b_b' (hab : a ≠ b) : P.insRot a b a' b' b b' = a := by
  rw [insRot_at_b hab]; unfold cycIns; rw [if_pos rfl]
lemma insRot_b_a (hab : a ≠ b) (hab' : a ≠ b') : P.insRot a b a' b' b a = P.rot b b' := by
  rw [insRot_at_b hab]; unfold cycIns; rw [if_neg hab', if_pos rfl]
lemma insRot_old (hab : a ≠ b) (hnadj : ¬ P.adj a b) {u v : V} (h : P.adj u v)
    (h1 : ¬ (u = a' ∧ v = a)) (h2 : ¬ (u = b' ∧ v = b)) : P.insRot a b a' b' v u = P.rot v u := by
  by_cases hva : v = a
  · rw [hva] at h h1 ⊢
    rw [insRot_at_a]
    have hua' : u ≠ a' := fun e => h1 ⟨e, rfl⟩
    have hub : u ≠ b := by rintro rfl; exact hnadj (P.adj_symm h)
    unfold cycIns; rw [if_neg hua', if_neg hub]
  · by_cases hvb : v = b
    · rw [hvb] at h h2 ⊢
      rw [insRot_at_b hab]
      have hub' : u ≠ b' := fun e => h2 ⟨e, rfl⟩
      have hua : u ≠ a := by rintro rfl; exact hnadj h
      unfold cycIns; rw [if_neg hub', if_neg hua]
    · exact insRot_at_other hva hvb u
lemma insRot_swap (hab : a ≠ b) : P.insRot a b a' b' = P.insRot b a b' a' := by
  funext v u
  unfold insRot
  by_cases hva : v = a
  · rw [if_pos hva, if_neg (hva ▸ hab), if_pos hva]
  · rw [if_neg hva]
    by_cases hvb : v = b
    · rw [if_pos hvb, if_pos hvb]
    · rw [if_neg hvb, if_neg hvb, if_neg hva]
lemma insAdj_irrefl (hab : a ≠ b) (v : V) : ¬ P.insAdj a b v v := by
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact P.adj_irrefl v h
  · exact hab (h1.symm.trans h2)
  · exact hab (h2.symm.trans h1)
lemma insRot_adj (hab : a ≠ b) (ha : P.adj a a') (hb : P.adj b b') {v u : V}
    (h : P.insAdj a b v u) : P.insAdj a b v (P.insRot a b a' b' v u) := by
  by_cases hva : v = a
  · rw [hva] at h ⊢
    rw [insAdj_at_a hab] at h ⊢
    rw [insRot_at_a]
    exact cycIns_mem (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h) ha h
  · by_cases hvb : v = b
    · rw [hvb] at h ⊢
      rw [insAdj_at_b hab] at h ⊢
      rw [insRot_at_b hab]
      exact cycIns_mem (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h) hb h
    · rw [insAdj_at_other hva hvb] at h ⊢
      rw [insRot_at_other hva hvb]
      exact P.rot_adj h
lemma insRot_inj (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {v u w : V} (hu : P.insAdj a b v u) (hw : P.insAdj a b v w)
    (h : P.insRot a b a' b' v u = P.insRot a b a' b' v w) : u = w := by
  by_cases hva : v = a
  · rw [hva] at hu hw h
    rw [insAdj_at_a hab] at hu hw
    rw [insRot_at_a, insRot_at_a] at h
    exact cycIns_inj (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h)
      (fun h1 h2 e => P.rot_inj h1 h2 e) ha hnadj hu hw h
  · by_cases hvb : v = b
    · rw [hvb] at hu hw h
      rw [insAdj_at_b hab] at hu hw
      rw [insRot_at_b hab, insRot_at_b hab] at h
      exact cycIns_inj (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h)
        (fun h1 h2 e => P.rot_inj h1 h2 e) hb (fun h => hnadj (P.adj_symm h)) hu hw h
    · rw [insAdj_at_other hva hvb] at hu hw
      rw [insRot_at_other hva hvb, insRot_at_other hva hvb] at h
      exact P.rot_inj hu hw h
lemma insRot_orbit (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {v u w : V} (hu : P.insAdj a b v u) (hw : P.insAdj a b v w) :
    ∃ n, (P.insRot a b a' b' v)^[n] u = w := by
  by_cases hva : v = a
  · rw [hva] at hu hw ⊢
    rw [insAdj_at_a hab] at hu hw
    have e : P.insRot a b a' b' a = cycIns (P.rot a) a' b := funext fun u => insRot_at_a u
    rw [e]
    exact cycIns_orbit (S := P.adj a) (f := P.rot a) (fun h => P.rot_adj h)
      (fun h1 h2 => P.rot_orbit h1 h2) ha hnadj hu hw
  · by_cases hvb : v = b
    · rw [hvb] at hu hw ⊢
      rw [insAdj_at_b hab] at hu hw
      have e : P.insRot a b a' b' b = cycIns (P.rot b) b' a := funext fun u => insRot_at_b hab u
      rw [e]
      exact cycIns_orbit (S := P.adj b) (f := P.rot b) (fun h => P.rot_adj h)
        (fun h1 h2 => P.rot_orbit h1 h2) hb (fun h => hnadj (P.adj_symm h)) hu hw
    · rw [insAdj_at_other hva hvb] at hu hw
      have e : P.insRot a b a' b' v = P.rot v := funext fun u => insRot_at_other hva hvb u
      rw [e]
      exact P.rot_orbit hu hw
lemma insRot_iterate_adj (hab : a ≠ b) (ha : P.adj a a') (hb : P.adj b b') {v u : V}
    (h : P.insAdj a b v u) (n : ℕ) : P.insAdj a b v ((P.insRot a b a' b' v)^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact insRot_adj hab ha hb ih
lemma insSucc_inj (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {p q p' q' : V} (h : P.insAdj a b p q) (h' : P.insAdj a b p' q')
    (e : (q, P.insRot a b a' b' q p) = (q', P.insRot a b a' b' q' p')) : (p, q) = (p', q') := by
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [insRot_inj hab hnadj ha hb (insAdj_symm h) (insAdj_symm h') e2]
theorem insertEdge_jordan_noab (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → P.insAdj a b u v)
    (hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card) (hEab : ¬ E a b) :
    ∃ s : V → V → Bool, (∀ {u v}, P.insAdj a b u v → s v (P.insRot a b a' b' v u) = s u v) ∧
      (∀ {u v}, P.insAdj a b u v → (s u v ≠ s v u ↔ E u v)) := by
  have hEadj : ∀ {u v}, E u v → P.adj u v := by
    intro u v h
    rcases hEa h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h'
    · exact absurd (h1 ▸ h2 ▸ h) hEab
    · exact absurd (hEs (h1 ▸ h2 ▸ h)) hEab
  obtain ⟨s, hs1, hs2⟩ := P.jordan E hEs hEadj hEv
  have ha'a : P.adj a' a := P.adj_symm ha
  have hb'b : P.adj b' b := P.adj_symm hb
  have hsab : s b' b = s a' a := by
    obtain ⟨n, hn⟩ := hface
    have := P.ins_side_dartSeq hs1 ha'a n
    rw [hn] at this; exact this
  have hba' : b ≠ a' := by rintro rfl; exact hnadj ha
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  let s' : V → V → Bool := fun u v =>
    if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then s a' a else s u v
  have s'_old : ∀ {u v}, P.adj u v → s' u v = s u v := by
    intro u v h
    have hn : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnadj (h1 ▸ h2 ▸ h)
      · exact hnadj (P.adj_symm (h1 ▸ h2 ▸ h))
    simp only [s']; rw [if_neg hn]
  have s'_ab : s' a b = s a' a := by simp [s']
  have s'_ba : s' b a = s a' a := by simp [s']
  refine ⟨s', ?_, ?_⟩
  · intro u v huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases e1 : u = a' ∧ v = a
      · obtain ⟨e1, e2⟩ := e1
        rw [e1, e2] at h ⊢
        rw [insRot_a_a', s'_ab, s'_old h]
      · by_cases e2 : u = b' ∧ v = b
        · obtain ⟨e1, e2⟩ := e2
          rw [e1, e2] at h ⊢
          rw [insRot_b_b' hab, s'_ba, s'_old h, hsab]
        · rw [insRot_old hab hnadj h e1 e2, s'_old (P.rot_adj (P.adj_symm h)), s'_old h]
          exact hs1 h
    · rw [h1, h2, insRot_b_a hab hab', s'_old (P.rot_adj hb), s'_ab, hs1 hb'b, hsab]
    · rw [h1, h2, insRot_a_b hba', s'_old (P.rot_adj ha), s'_ba, hs1 ha'a]
  · intro u v huv
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [s'_old h, s'_old (P.adj_symm h)]; exact hs2 h
    · rw [h1, h2, s'_ab, s'_ba]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hEab⟩
    · rw [h1, h2, s'_ab, s'_ba]
      exact ⟨fun h => absurd rfl h, fun h => absurd (hEs h) hEab⟩
public def insFaceA (P : PGraph V) (a b b' : V) (m : ℕ) (d : V × V) : Prop :=
  d = (a, b) ∨ ∃ t, 1 ≤ t ∧ t ≤ m ∧ P.dartSeq b' b t = d
lemma insSeg_rot (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ}
    (hm : P.dartSeq b' b m = (a', a)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) :
    P.insRot a b a' b' (P.dartSeq b' b t).2 (P.dartSeq b' b t).1 =
      P.rot (P.dartSeq b' b t).2 (P.dartSeq b' b t).1 := by
  have hb'b : P.adj b' b := P.adj_symm hb
  have hne : (a', a) ≠ (b', b) := fun e => hab (Prod.mk.inj e).2
  have h1 := hmin t ht0 htm
  have h2 := P.ins_dartSeq_noReturn hm hne hmin ht0 htm
  apply insRot_old hab hnadj (P.ins_dartSeq_adj hb'b t)
  · rintro ⟨e1, e2⟩; exact h1 (Prod.ext e1 e2)
  · rintro ⟨e1, e2⟩; exact h2 (Prod.ext e1 e2)
lemma insFaceA_fwd (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ} (hm0 : 0 < m)
    (hm : P.dartSeq b' b m = (a', a)) (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {u v : V} (hA : P.insFaceA a b b' m (u, v)) :
    P.insFaceA a b b' m (v, P.insRot a b a' b' v u) := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  rcases hA with e | ⟨t, ht1, htm, e⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2]
    right; refine ⟨1, le_rfl, hm0, ?_⟩
    rw [insRot_b_a hab hab']; rfl
  · rcases lt_or_eq_of_le htm with htm | htm
    · have hr := insSeg_rot hab hnadj hb hm hmin (t := t) (by omega) htm
      rw [e] at hr
      dsimp only at hr
      right; refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [ins_dartSeq_succ, e]; dsimp only; rw [hr]
    · rw [htm, hm] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1, ← e2]
      left; rw [insRot_a_a']
lemma insFaceA_bwd (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a') (hb : P.adj b b')
    {m : ℕ} (hm0 : 0 < m) (hm : P.dartSeq b' b m = (a', a))
    (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a))
    {u v : V} (huv : P.insAdj a b u v) (hA : P.insFaceA a b b' m (v, P.insRot a b a' b' v u)) :
    P.insFaceA a b b' m (u, v) := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  rcases hA with e | ⟨t, ht1, htm, e⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1] at e2 huv
    have hu : u = a' := insRot_inj hab hnadj ha hb (insAdj_symm huv) (insAdj_of_adj ha)
      (e2.trans insRot_a_a'.symm)
    right; exact ⟨m, hm0, le_rfl, by rw [hm, hu, e1]⟩
  · rcases Nat.lt_or_ge 1 t with h1t | h1t
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      have hr := insSeg_rot hab hnadj hb hm hmin (t := k) (by omega) (by omega)
      have hd := P.ins_dartSeq_adj (P.adj_symm hb) k
      rw [ins_dartSeq_succ, ← hr] at e
      have := insSucc_inj hab hnadj ha hb (insAdj_of_adj hd) huv e
      right; exact ⟨k, by omega, by omega, by rw [← this]⟩
    · have ht : t = 1 := by omega
      rw [ht] at e
      change (b, P.rot b b') = (v, P.insRot a b a' b' v u) at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1] at e2 huv
      have hu : u = a := insRot_inj hab hnadj ha hb (insAdj_symm huv) insAdj_ba
        (e2.symm.trans (insRot_b_a hab hab').symm)
      left; rw [hu, ← e1]
lemma insFaceA_ab {m : ℕ} : P.insFaceA a b b' m (a, b) := Or.inl rfl
lemma insFaceA_not_ba (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ} :
    ¬ P.insFaceA a b b' m (b, a) := by
  rintro (e | ⟨t, -, -, e⟩)
  · exact hab (Prod.mk.inj e).2
  · have := P.ins_dartSeq_adj (P.adj_symm hb) t
    rw [e] at this
    exact hnadj (P.adj_symm this)
lemma ins_xor_ne_iff (x1 x2 y1 y2 : Bool) :
    (xor x1 y1 ≠ xor x2 y2) ↔ ¬ ((x1 ≠ x2) ↔ (y1 ≠ y2)) := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
lemma ins_xor_cancel (p q : Prop) : ¬ (¬ (p ↔ q) ↔ q) ↔ p := by
  tauto
theorem insertEdge_jordan (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) (E : V → V → Prop)
    (hEs : ∀ {u v}, E u v → E v u) (hEa : ∀ {u v}, E u v → P.insAdj a b u v)
    (hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, P.insAdj a b u v → s v (P.insRot a b a' b' v u) = s u v) ∧
      (∀ {u v}, P.insAdj a b u v → (s u v ≠ s v u ↔ E u v)) := by
  by_cases hEab : E a b
  swap
  · exact insertEdge_jordan_noab hab hnadj ha hb hface E hEs hEa hEv hEab
  have hex : ∃ m, 0 < m ∧ P.dartSeq b' b m = (a', a) := by
    obtain ⟨n, hn⟩ := P.ins_dartOnFace_symm (P.adj_symm ha) hface
    refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
    rintro rfl
    exact hab (Prod.mk.inj hn).2.symm
  set m := Nat.find hex with hmdef
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hm : P.dartSeq b' b m = (a', a) := (Nat.find_spec hex).2
  have hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a) :=
    fun t ht0 htm e => Nat.find_min hex htm ⟨ht0, e⟩
  set A := P.insFaceA a b b' m with hA
  let χ : V → V → Bool := fun u v => decide (A (u, v))
  have hmemv : ∀ {u v}, P.insAdj a b u v → u ∈ P.verts := by
    rintro u v (h | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  have hχface : ∀ {u v}, P.insAdj a b u v → χ v (P.insRot a b a' b' v u) = χ u v := by
    intro u v huv
    simp only [χ]
    exact decide_eq_decide.2 ⟨insFaceA_bwd hab hnadj ha hb hm0 hm hmin huv,
      insFaceA_fwd hab hnadj hb hm0 hm hmin⟩
  let F : V → V → Prop := fun u v => P.insAdj a b u v ∧ χ u v ≠ χ v u
  have hFs : ∀ {u v}, F u v → F v u := fun ⟨h1, h2⟩ => ⟨insAdj_symm h1, Ne.symm h2⟩
  have hFv : ∀ v, Even (P.verts.filter (fun u => F v u)).card := by
    intro v
    have hXY : P.verts.filter (fun u => P.insAdj a b v u ∧ A (v, u)) =
        (P.verts.filter (fun u => P.insAdj a b v u ∧ A (u, v))).image (P.insRot a b a' b' v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hw, hvw, hAw⟩
        obtain ⟨n, hn⟩ := insRot_orbit hab hnadj ha hb (insRot_adj hab ha hb hvw) hvw
        have hvu : P.insAdj a b v ((P.insRot a b a' b' v)^[n] w) := insRot_iterate_adj hab ha hb hvw n
        have hru : P.insRot a b a' b' v ((P.insRot a b a' b' v)^[n] w) = w := by
          rw [← Function.iterate_succ_apply' (P.insRot a b a' b' v), Function.iterate_succ_apply]
          exact hn
        refine ⟨_, ⟨hmemv (insAdj_symm hvu), hvu, ?_⟩, hru⟩
        apply insFaceA_bwd hab hnadj ha hb hm0 hm hmin (insAdj_symm hvu)
        rw [hru]; exact hAw
      · rintro ⟨u, ⟨-, hvu, hAu⟩, rfl⟩
        have h2 := insRot_adj hab ha hb hvu
        exact ⟨hmemv (insAdj_symm h2), h2, insFaceA_fwd hab hnadj hb hm0 hm hmin hAu⟩
    have hcard : (P.verts.filter (fun u => P.insAdj a b v u ∧ A (v, u))).card =
        (P.verts.filter (fun u => P.insAdj a b v u ∧ A (u, v))).card := by
      rw [hXY]
      apply Finset.card_image_of_injOn
      intro u hu w hw e
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hw
      exact insRot_inj hab hnadj ha hb hu.2.1 hw.2.1 e
    have key := ins_card_filter_xor P.verts (fun u => P.insAdj a b v u ∧ A (v, u))
      (fun u => P.insAdj a b v u ∧ A (u, v)) (fun u => F v u)
      (fun u => (P.insAdj a b v u ∧ A (v, u)) ∧ (P.insAdj a b v u ∧ A (u, v)))
      (by
        intro u
        simp only [F, χ, ne_eq, decide_eq_decide]
        constructor
        · rintro ⟨hI, hne⟩ h
          exact hne ⟨fun x => (h.1 ⟨hI, x⟩).2, fun y => (h.2 ⟨hI, y⟩).2⟩
        · intro h
          by_cases hI : P.insAdj a b v u
          · exact ⟨hI, fun hxy => h ⟨fun hx => ⟨hI, hxy.1 hx.2⟩, fun hy => ⟨hI, hxy.2 hy.2⟩⟩⟩
          · exact absurd ⟨fun h1 => absurd h1.1 hI, fun h1 => absurd h1.1 hI⟩ h)
      (fun _ => Iff.rfl)
    rw [Nat.even_iff]
    omega
  let E' : V → V → Prop := fun u v => ¬ (E u v ↔ F u v)
  have hFab : F a b := by
    refine ⟨insAdj_ab, ?_⟩
    simp only [χ, ne_eq, decide_eq_decide]
    exact fun h => insFaceA_not_ba hab hnadj hb (h.1 insFaceA_ab)
  have hE's : ∀ {u v}, E' u v → E' v u := by
    intro u v h h'
    exact h ⟨fun e => hFs (h'.1 (hEs e)), fun e => hEs (h'.2 (hFs e))⟩
  have hE'a : ∀ {u v}, E' u v → P.insAdj a b u v := by
    intro u v h
    by_cases he : E u v
    · exact hEa he
    · by_cases hf : F u v
      · exact hf.1
      · exact absurd ⟨fun e => absurd e he, fun e => absurd e hf⟩ h
  have hE'v : ∀ v, Even (P.verts.filter (fun u => E' v u)).card := fun v =>
    ins_even_filter_xor P.verts (fun u => E v u) (fun u => F v u) (fun u => E' v u)
      (fun _ => Iff.rfl) (hEv v) (hFv v)
  have hE'ab : ¬ E' a b := fun h => h ⟨fun _ => hFab, fun _ => hEab⟩
  obtain ⟨s1, hs1, hs2⟩ := insertEdge_jordan_noab hab hnadj ha hb hface E' hE's hE'a
    (fun v => by convert hE'v v) hE'ab
  refine ⟨fun u v => xor (s1 u v) (χ u v), ?_, ?_⟩
  · intro u v huv
    simp only
    rw [hs1 huv, hχface huv]
  · intro u v huv
    rw [ins_xor_ne_iff, hs2 huv]
    have hF : F u v ↔ χ u v ≠ χ v u := ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
    rw [← hF]
    exact ins_xor_cancel _ _
end insertEdgeData
end PGraph
end GNW
namespace GNW
namespace PGraph
variable {V : Type*}
public noncomputable def insertEdge (P : PGraph V) (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := fun {u v} h => by
    rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv
section insertEdge
variable (P : PGraph V) {a b a' b' : V} (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b)
@[simp] lemma insertEdge_verts : (P.insertEdge a b a' b' hab hnadj ha hb hface).verts = P.verts := rfl
@[simp] lemma insertEdge_adj :
    (P.insertEdge a b a' b' hab hnadj ha hb hface).adj = P.insAdj a b := rfl
@[simp] lemma insertEdge_rot :
    (P.insertEdge a b a' b' hab hnadj ha hb hface).rot = P.insRot a b a' b' := rfl
end insertEdge
public noncomputable def mirror (P : PGraph V) : PGraph V where
  verts := P.verts
  adj := P.adj
  adj_symm := P.adj_symm
  adj_irrefl := P.adj_irrefl
  adj_mem := P.adj_mem
  rot := P.rotInv
  rot_adj := fun h => P.rotInv_adj h
  rot_inj := fun {v u w} hu hw h => by
    rw [← P.rot_rotInv hu, ← P.rot_rotInv hw, h]
  rot_orbit := fun {v u w} hu hw => by
    obtain ⟨m, hm⟩ := P.rot_orbit hw hu
    refine ⟨m, ?_⟩
    rw [← hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        P.rotInv_rot (P.rot_iterate_adj hw m)]
      exact ih
  jordan := fun E hEs hEa hEv => by
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEa hEv
    refine ⟨fun u v => s v u, fun {u v} h => ?_, fun {u v} h => ?_⟩
    · have hw : P.adj v (P.rotInv v u) := P.rotInv_adj (P.adj_symm h)
      have := hface (P.adj_symm hw)
      rw [P.rot_rotInv (P.adj_symm h)] at this
      exact this.symm
    · have := hflip (P.adj_symm h)
      constructor
      · intro hne; exact hEs (this.1 hne)
      · intro he; exact this.2 (hEs he)
@[simp] lemma mirror_verts (P : PGraph V) : P.mirror.verts = P.verts := rfl
@[simp] lemma mirror_adj (P : PGraph V) : P.mirror.adj = P.adj := rfl
@[simp] lemma mirror_rot (P : PGraph V) : P.mirror.rot = P.rotInv := rfl
end PGraph
end GNW
end

-- === MOD 11: GNW.PlanarGlue ===
section
open Classical
namespace GNW
section UsesEdge
variable {V : Type*}
lemma usesEdge_comm {l : List V} {a b : V} : UsesEdge l a b ↔ UsesEdge l b a := by
  unfold UsesEdge; exact Or.comm
lemma UsesEdge.symm {l : List V} {a b : V} (h : UsesEdge l a b) : UsesEdge l b a :=
  usesEdge_comm.1 h
lemma UsesEdge.mono {l m : List V} {a b : V} (h : UsesEdge l a b) (hlm : l <:+: m) :
    UsesEdge m a b :=
  h.imp (fun h' => h'.trans hlm) (fun h' => h'.trans hlm)
lemma UsesEdge.append_right {l : List V} {a b : V} (h : UsesEdge l a b) (m : List V) :
    UsesEdge (l ++ m) a b :=
  h.mono (List.prefix_append l m).isInfix
lemma UsesEdge.append_left {l : List V} {a b : V} (h : UsesEdge l a b) (m : List V) :
    UsesEdge (m ++ l) a b :=
  h.mono (List.suffix_append m l).isInfix
lemma usesEdge_reverse {l : List V} {a b : V} : UsesEdge l.reverse a b ↔ UsesEdge l a b := by
  unfold UsesEdge
  have h1 : [a, b] <:+: l.reverse ↔ [b, a] <:+: l := by
    rw [show [a, b] = [b, a].reverse by simp, List.reverse_infix]
  have h2 : [b, a] <:+: l.reverse ↔ [a, b] <:+: l := by
    rw [show [b, a] = [a, b].reverse by simp, List.reverse_infix]
  rw [h1, h2, or_comm]
lemma UsesEdge.reverse {l : List V} {a b : V} (h : UsesEdge l a b) : UsesEdge l.reverse a b :=
  usesEdge_reverse.2 h
lemma usesEdge_append_of_getLast_head {l₁ l₂ : List V} {a b : V} (ha : l₁.getLast? = some a)
    (hb : l₂.head? = some b) : UsesEdge (l₁ ++ l₂) a b := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 ha
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hb
  left
  exact ⟨s, t, by simp⟩
lemma UsesEdge.mem_left {l : List V} {a b : V} (h : UsesEdge l a b) : a ∈ l := by
  rcases h with h | h
  · exact h.subset (by simp)
  · exact h.subset (by simp)
lemma UsesEdge.mem_right {l : List V} {a b : V} (h : UsesEdge l a b) : b ∈ l :=
  h.symm.mem_left
end UsesEdge
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma adjIn_symm {A : Set V} {a b : V} (h : P.adjIn A a b) : P.adjIn A b a :=
  ⟨P.adj_symm h.1, h.2.2, h.2.1⟩
lemma reachIn_refl (A : Set V) (u : V) : P.ReachIn A u u := Relation.ReflTransGen.refl
lemma reachIn_of_adjIn {A : Set V} {u v : V} (h : P.adjIn A u v) : P.ReachIn A u v :=
  Relation.ReflTransGen.single h
lemma reachIn_of_adj {A : Set V} {u v : V} (h : P.adj u v) (hu : u ∈ A) (hv : v ∈ A) :
    P.ReachIn A u v :=
  P.reachIn_of_adjIn ⟨h, hu, hv⟩
lemma reachIn_symm {A : Set V} {u v : V} (h : P.ReachIn A u v) : P.ReachIn A v u := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (P.adjIn_symm hbc) ih
lemma reachIn_comm {A : Set V} {u v : V} : P.ReachIn A u v ↔ P.ReachIn A v u :=
  ⟨P.reachIn_symm, P.reachIn_symm⟩
lemma reachIn_trans {A : Set V} {u v w : V} (h₁ : P.ReachIn A u v) (h₂ : P.ReachIn A v w) :
    P.ReachIn A u w :=
  Relation.ReflTransGen.trans h₁ h₂
lemma reachIn_mono {A B : Set V} (hAB : A ⊆ B) {u v : V} (h : P.ReachIn A u v) :
    P.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hAB hbc.2.1, hAB hbc.2.2⟩
lemma reachIn_mem_left {A : Set V} {u v : V} (h : P.ReachIn A u v) (hne : u ≠ v) :
    u ∈ A ∧ u ∈ P.verts := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact absurd h hne
  · exact ⟨hc.2.1, P.adj_mem hc.1⟩
lemma reachIn_mem_right {A : Set V} {u v : V} (h : P.ReachIn A u v) (hne : u ≠ v) :
    v ∈ A ∧ v ∈ P.verts :=
  P.reachIn_mem_left (P.reachIn_symm h) (Ne.symm hne)
lemma reachIn_mem_of_mem {A : Set V} {u v : V} (h : P.ReachIn A u v) (hu : u ∈ A) : v ∈ A := by
  by_cases huv : u = v
  · exact huv ▸ hu
  · exact (P.reachIn_mem_right h huv).1
lemma reachIn_of_isChain {A : Set V} :
    ∀ (l : List V) (x : V), (x :: l).IsChain P.adj → (∀ z ∈ x :: l, z ∈ A) →
      ∀ y, (x :: l).getLast? = some y → P.ReachIn A x y
  | [], x, _, _, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy; exact Relation.ReflTransGen.refl
  | b :: t, x, hc, hA, y, hy => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have ih := reachIn_of_isChain t b hc.2 (fun z hz => hA z (List.mem_cons_of_mem _ hz)) y hy
    exact Relation.ReflTransGen.head ⟨hc.1, hA x (by simp), hA b (by simp)⟩ ih
section Paths
variable {P}
lemma IsPath.ne_nil {l : List V} (h : P.IsPath l) : l ≠ [] := h.1
lemma IsPath.isChain {l : List V} (h : P.IsPath l) : l.IsChain P.adj := h.2.1
lemma IsPath.nodup {l : List V} (h : P.IsPath l) : l.Nodup := h.2.2.1
lemma IsPath.mem_verts {l : List V} (h : P.IsPath l) {z : V} (hz : z ∈ l) : z ∈ P.verts :=
  h.2.2.2 z hz
lemma IsPath.toFinset_subset {l : List V} (h : P.IsPath l) : l.toFinset ⊆ P.verts :=
  fun _ hz => h.mem_verts (List.mem_toFinset.1 hz)
lemma IsPath.card_toFinset {l : List V} (h : P.IsPath l) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup h.nodup
lemma IsPath.adj_of_usesEdge {l : List V} (h : P.IsPath l) {a b : V} (hab : UsesEdge l a b) :
    P.adj a b := by
  rcases hab with hab | hab
  · exact List.isChain_pair.1 (h.isChain.subseg hab)
  · exact P.adj_symm (List.isChain_pair.1 (h.isChain.subseg hab))
lemma IsPath.subseg {l l' : List V} (h : P.IsPath l) (h' : l' <:+: l) (hne : l' ≠ []) :
    P.IsPath l' :=
  ⟨hne, h.isChain.subseg h', h.nodup.sublist h'.sublist, fun _ hx => h.mem_verts (h'.subset hx)⟩
lemma IsPath.take {l : List V} (h : P.IsPath l) {n : ℕ} (hn : 0 < n) : P.IsPath (l.take n) :=
  h.subseg (List.take_prefix n l).isInfix (by
    rw [Ne, List.take_eq_nil_iff]; rintro (h0 | h0); · omega
    · exact h.ne_nil h0)
lemma IsPath.drop {l : List V} (h : P.IsPath l) {n : ℕ} (hn : n < l.length) :
    P.IsPath (l.drop n) :=
  h.subseg (List.drop_suffix n l).isInfix (by
    rw [Ne, List.drop_eq_nil_iff]; omega)
lemma IsPath.reverse {l : List V} (h : P.IsPath l) : P.IsPath l.reverse :=
  ⟨by simpa using h.ne_nil, List.isChain_reverse.2 (h.isChain.imp fun _ _ hab => P.adj_symm hab),
    List.nodup_reverse.2 h.nodup, fun _ hx => h.mem_verts (List.mem_reverse.1 hx)⟩
lemma IsPathFT.isPath {l : List V} {x y : V} (h : P.IsPathFT l x y) : P.IsPath l := h.1
lemma IsPathFT.head? {l : List V} {x y : V} (h : P.IsPathFT l x y) : l.head? = some x := h.2.1
lemma IsPathFT.getLast? {l : List V} {x y : V} (h : P.IsPathFT l x y) : l.getLast? = some y :=
  h.2.2
lemma IsPathFT.mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) {z : V} (hz : z ∈ l) :
    z ∈ P.verts :=
  h.1.mem_verts hz
lemma IsPathFT.first_mem {l : List V} {x y : V} (h : P.IsPathFT l x y) : x ∈ l :=
  List.mem_of_mem_head? (by rw [h.2.1]; rfl)
lemma IsPathFT.last_mem {l : List V} {x y : V} (h : P.IsPathFT l x y) : y ∈ l :=
  List.mem_of_getLast? h.2.2
lemma IsPathFT.first_mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) : x ∈ P.verts :=
  h.mem_verts h.first_mem
lemma IsPathFT.last_mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) : y ∈ P.verts :=
  h.mem_verts h.last_mem
lemma IsPathFT.reverse {l : List V} {x y : V} (h : P.IsPathFT l x y) : P.IsPathFT l.reverse y x :=
  ⟨h.1.reverse, by rw [List.head?_reverse, h.2.2], by rw [List.getLast?_reverse, h.2.1]⟩
lemma isPathFT_singleton {x : V} (hx : x ∈ P.verts) : P.IsPathFT [x] x x :=
  ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, List.nodup_singleton _,
    fun z hz => by rw [List.mem_singleton.1 hz]; exact hx⟩, rfl, rfl⟩
lemma IsPathFT.eq_singleton {l : List V} {x : V} (h : P.IsPathFT l x x) : l = [x] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases t with
  | nil => rfl
  | cons b t =>
    exfalso
    have hl := h.2.2
    rw [List.getLast?_cons_cons] at hl
    have hx : x ∈ b :: t := List.mem_of_getLast? hl
    exact (List.nodup_cons.1 h.1.nodup).1 hx
lemma IsPathFT.two_le_length {l : List V} {x y : V} (h : P.IsPathFT l x y) (hxy : x ≠ y) :
    2 ≤ l.length := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases t with
  | nil =>
    exfalso; have := h.2.2
    simp only [List.getLast?_singleton, Option.some.injEq] at this
    exact hxy this
  | cons b t => simp
lemma IsPathFT.ne_of_two_le_length {l : List V} {x y : V} (h : P.IsPathFT l x y)
    (hl : 2 ≤ l.length) : x ≠ y := by
  rintro rfl; rw [h.eq_singleton] at hl; simp at hl
lemma IsPathFT.cons {l : List V} {x y a : V} (h : P.IsPathFT l x y) (hax : P.adj a x)
    (ha : a ∉ l) : P.IsPathFT (a :: l) a y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  refine ⟨⟨List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨hax, h.1.isChain⟩,
    List.nodup_cons.2 ⟨ha, h.1.nodup⟩, ?_⟩, rfl, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact P.adj_mem hax
    · exact h.mem_verts hz
  · rw [List.getLast?_cons_cons]; exact h.2.2
lemma IsPathFT.concat {l : List V} {x y a : V} (h : P.IsPathFT l x y) (hya : P.adj y a)
    (ha : a ∉ l) : P.IsPathFT (l ++ [a]) x a := by
  have := (h.reverse.cons (P.adj_symm hya) (by simpa using ha)).reverse
  simpa using this
lemma IsPathFT.split {l₁ l₂ : List V} {a x y : V} (h : P.IsPathFT (l₁ ++ a :: l₂) x y) :
    P.IsPathFT (l₁ ++ [a]) x a ∧ P.IsPathFT (a :: l₂) a y := by
  have hpre : l₁ ++ [a] <:+: l₁ ++ a :: l₂ := by
    have : l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ := by simp
    rw [this]; exact (List.prefix_append _ _).isInfix
  have hsuf : a :: l₂ <:+: l₁ ++ a :: l₂ := (List.suffix_append _ _).isInfix
  refine ⟨⟨h.1.subseg hpre (by simp), ?_, by simp⟩, ⟨h.1.subseg hsuf (by simp), rfl, ?_⟩⟩
  · rw [← h.2.1]; cases l₁ <;> simp
  · rw [← h.2.2, List.getLast?_append]
    cases hl : (a :: l₂).getLast? with
    | none => simp at hl
    | some c => rfl
lemma IsPathFT.exists_split {l : List V} {x y a : V} (h : P.IsPathFT l x y) (ha : a ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ P.IsPathFT (l₁ ++ [a]) x a ∧ P.IsPathFT (a :: l₂) a y := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  exact ⟨l₁, l₂, rfl, h.split.1, h.split.2⟩
lemma IsPathFT.reachIn {l : List V} {x y : V} {A : Set V} (h : P.IsPathFT l x y)
    (hA : ∀ z ∈ l, z ∈ A) : P.ReachIn A x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  exact P.reachIn_of_isChain t x h.1.isChain hA y h.2.2
end Paths
lemma isPathFT_append {l₁ l₂ : List V} {x v y : V} (h₁ : P.IsPathFT l₁ x v) (h₂ : P.IsPathFT l₂ v y)
    (hdisj : ∀ z, z ∈ l₁ → z ∈ l₂ → z = v) : P.IsPathFT (l₁ ++ l₂.tail) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h₁.2.2
  simp only [List.tail_cons]
  have hvt : v ∉ t := (List.nodup_cons.1 h₂.1.nodup).1
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact h₁.1.isChain.append_overlap h₂.1.isChain (List.cons_ne_nil _ _)
  · refine List.Nodup.append h₁.1.nodup (List.nodup_cons.1 h₂.1.nodup).2 ?_
    intro z hz1 hz2
    have := hdisj z hz1 (List.mem_cons_of_mem _ hz2)
    subst this; exact hvt hz2
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h₁.mem_verts hz
    · exact h₂.mem_verts (List.mem_cons_of_mem _ hz)
  · rw [List.head?_append, h₁.2.1]; rfl
  · cases t with
    | nil =>
      have := h₂.2.2
      simp only [List.getLast?_singleton, Option.some.injEq] at this
      subst this; simp
    | cons b t =>
      have hy := h₂.2.2
      rw [List.getLast?_cons_cons] at hy
      rw [List.getLast?_append, hy]; rfl
theorem exists_isPathFT_of_reachIn {A : Set V} {u v : V} (h : P.ReachIn A u v)
    (hu : u ∈ P.verts) (huA : u ∈ A) : ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A := by
  have hv : v ∈ P.verts ∧ v ∈ A := by
    by_cases huv : u = v
    · exact huv ▸ ⟨hu, huA⟩
    · obtain ⟨h1, h2⟩ := P.reachIn_mem_right h huv; exact ⟨h2, h1⟩
  clear hu huA
  unfold ReachIn at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], isPathFT_singleton hv.1, by simpa using hv.2⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hl, hlA⟩ := ih
    by_cases hal : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
      exact ⟨a :: l₂, hl.split.2, fun z hz => hlA z (List.mem_append_right _ hz)⟩
    · refine ⟨a :: l, hl.cons hac.1 hal, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hac.2.1
      · exact hlA z hz
theorem Connected.exists_isPathFT {P : PGraph V} (hc : P.Connected) {u v : V} (hu : u ∈ P.verts)
    (hv : v ∈ P.verts) : ∃ l, P.IsPathFT l u v := by
  obtain ⟨l, hl, -⟩ := P.exists_isPathFT_of_reachIn (hc u hu v hv) hu hu
  exact ⟨l, hl⟩
lemma reachIn_iff_exists_isPathFT {A : Set V} {u v : V} (hu : u ∈ P.verts) (huA : u ∈ A) :
    P.ReachIn A u v ↔ ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A :=
  ⟨fun h => P.exists_isPathFT_of_reachIn h hu huA, fun ⟨_, hl, hA⟩ => hl.reachIn hA⟩
lemma mem_comp {S : Finset V} {u w : V} :
    w ∈ P.comp S u ↔ w ∈ P.verts \ S ∧ P.ReachIn ↑(P.verts \ S) u w := by
  unfold comp; rw [Finset.mem_filter]
lemma mem_att {S : Finset V} {u p : V} :
    p ∈ P.att S u ↔ p ∈ S ∧ ∃ w ∈ P.comp S u, P.adj w p := by
  unfold att; rw [Finset.mem_filter]
lemma comp_subset (S : Finset V) (u : V) : P.comp S u ⊆ P.verts \ S := Finset.filter_subset _ _
lemma att_subset (S : Finset V) (u : V) : P.att S u ⊆ S := Finset.filter_subset _ _
lemma not_mem_comp_of_mem {S : Finset V} {u w : V} (hw : w ∈ S) : w ∉ P.comp S u :=
  fun h => (Finset.mem_sdiff.1 (P.comp_subset S u h)).2 hw
lemma mem_verts_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : w ∈ P.verts :=
  (Finset.mem_sdiff.1 (P.comp_subset S u hw)).1
lemma not_mem_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : w ∉ S :=
  (Finset.mem_sdiff.1 (P.comp_subset S u hw)).2
lemma mem_comp_self {S : Finset V} {u : V} (hu : u ∈ P.verts \ S) : u ∈ P.comp S u :=
  P.mem_comp.2 ⟨hu, Relation.ReflTransGen.refl⟩
lemma comp_eq_empty {S : Finset V} {u : V} (hu : u ∉ P.verts \ S) : P.comp S u = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hw
  rw [mem_comp] at hw
  have hne : u ≠ w := fun h => hu (h ▸ hw.1)
  exact hu (P.reachIn_mem_left hw.2 hne).1
lemma att_eq_empty {S : Finset V} {u : V} (hu : u ∉ P.verts \ S) : P.att S u = ∅ := by
  ext p; simp [mem_att, P.comp_eq_empty hu]
lemma comp_nonempty_iff {S : Finset V} {u : V} : (P.comp S u).Nonempty ↔ u ∈ P.verts \ S :=
  ⟨fun ⟨_, hw⟩ => by_contra fun hu => by simp [P.comp_eq_empty hu] at hw,
    fun hu => ⟨u, P.mem_comp_self hu⟩⟩
lemma mem_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : u ∈ P.verts \ S :=
  P.comp_nonempty_iff.1 ⟨w, hw⟩
lemma comp_eq_of_mem {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) :
    P.comp S w = P.comp S u := by
  rw [mem_comp] at hw
  ext z; simp only [mem_comp]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, P.reachIn_trans hw.2 h⟩
  · rintro ⟨hz, h⟩; exact ⟨hz, P.reachIn_trans (P.reachIn_symm hw.2) h⟩
lemma att_eq_of_mem {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : P.att S w = P.att S u := by
  unfold att; rw [P.comp_eq_of_mem hw]
lemma mem_comp_symm {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : u ∈ P.comp S w := by
  rw [P.comp_eq_of_mem hw]; exact P.mem_comp_self (P.mem_of_mem_comp hw)
lemma comp_eq_or_disjoint (S : Finset V) (u w : V) :
    P.comp S u = P.comp S w ∨ Disjoint (P.comp S u) (P.comp S w) := by
  by_cases h : ∃ z, z ∈ P.comp S u ∧ z ∈ P.comp S w
  · obtain ⟨z, hzu, hzw⟩ := h
    left; rw [← P.comp_eq_of_mem hzu, P.comp_eq_of_mem hzw]
  · right; rw [Finset.disjoint_left]; intro z hzu hzw; exact h ⟨z, hzu, hzw⟩
lemma mem_comp_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u) (hadj : P.adj w z)
    (hz : z ∉ S) : z ∈ P.comp S u := by
  rw [mem_comp] at hw ⊢
  have hz' : z ∈ P.verts \ S := Finset.mem_sdiff.2 ⟨P.adj_mem' hadj, hz⟩
  exact ⟨hz', hw.2.tail ⟨hadj, hw.1, hz'⟩⟩
lemma mem_att_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u) (hadj : P.adj w z)
    (hz : z ∈ S) : z ∈ P.att S u :=
  P.mem_att.2 ⟨hz, w, hw, hadj⟩
lemma mem_comp_or_att_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (hadj : P.adj w z) : z ∈ P.comp S u ∨ z ∈ P.att S u := by
  by_cases hz : z ∈ S
  · exact Or.inr (P.mem_att_of_adj hw hadj hz)
  · exact Or.inl (P.mem_comp_of_adj hw hadj hz)
lemma reachIn_comp {S : Finset V} {u w : V} (h : P.ReachIn ↑(P.verts \ S) u w) :
    P.ReachIn ↑(P.comp S u) u w := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hb : b ∈ P.comp S u := P.mem_comp.2 ⟨hbc.2.1, hab⟩
    have hc : c ∈ P.comp S u := P.mem_comp.2 ⟨hbc.2.2, hab.tail hbc⟩
    exact ih.tail ⟨hbc.1, hb, hc⟩
lemma reachIn_of_mem_comp {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (hz : z ∈ P.comp S u) : P.ReachIn ↑(P.comp S u) w z := by
  rw [← P.comp_eq_of_mem hw] at hz ⊢
  exact P.reachIn_comp (P.mem_comp.1 hz).2
lemma mem_comp_of_reachIn_compl_att {S : Finset V} {u z : V} (hu : u ∈ P.verts \ S)
    (h : P.ReachIn ↑(P.verts \ P.att S u) u z) : z ∈ P.comp S u := by
  unfold ReachIn at h
  induction h with
  | refl => exact P.mem_comp_self hu
  | @tail b c _ hbc ih =>
    have hc : c ∉ P.att S u := (Finset.mem_sdiff.1 hbc.2.2).2
    rcases P.mem_comp_or_att_of_adj ih hbc.1 with h | h
    · exact h
    · exact absurd h hc
lemma mem_comp_of_reachIn_compl_att' {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (h : P.ReachIn ↑(P.verts \ P.att S u) w z) : z ∈ P.comp S u := by
  rw [← P.att_eq_of_mem hw] at h
  rw [← P.comp_eq_of_mem hw]
  exact P.mem_comp_of_reachIn_compl_att (P.comp_subset S u hw) h
lemma comp_subset_comp {S T : Finset V} (hST : S ⊆ T) (u : V) : P.comp T u ⊆ P.comp S u := by
  intro w hw
  rw [mem_comp] at hw ⊢
  have hsub : P.verts \ T ⊆ P.verts \ S := Finset.sdiff_subset_sdiff (subset_refl _) hST
  exact ⟨hsub hw.1, P.reachIn_mono (Finset.coe_subset.2 hsub) hw.2⟩
lemma att_subset_of_subset {S T : Finset V} (hST : S ⊆ T) (u : V) :
    P.att T u ⊆ P.att S u ∪ (T ∩ P.comp S u) := by
  intro p hp
  obtain ⟨hpT, w, hw, hwp⟩ := P.mem_att.1 hp
  have hwS := P.comp_subset_comp hST u hw
  by_cases hpS : p ∈ S
  · exact Finset.mem_union_left _ (P.mem_att_of_adj hwS hwp hpS)
  · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hpT, P.mem_comp_of_adj hwS hwp hpS⟩)
lemma comp_att_eq_of_disjoint {S T : Finset V} (hST : S ⊆ T) {u : V}
    (hdisj : ∀ z ∈ T, z ∉ P.comp S u) :
    P.comp T u = P.comp S u ∧ P.att T u = P.att S u := by
  have hcomp : P.comp T u = P.comp S u := by
    refine Finset.Subset.antisymm (P.comp_subset_comp hST u) ?_
    intro w hw
    have hsub : (↑(P.comp S u) : Set V) ⊆ ↑(P.verts \ T) := by
      intro z hz
      exact Finset.mem_sdiff.2 ⟨P.mem_verts_of_mem_comp hz, fun h => hdisj z h hz⟩
    exact P.mem_comp.2 ⟨hsub hw, P.reachIn_mono hsub (P.reachIn_comp (P.mem_comp.1 hw).2)⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, hcomp]
  constructor
  · rintro ⟨hpT, w, hw, hwp⟩
    refine ⟨?_, w, hw, hwp⟩
    by_contra hpS
    exact hdisj p hpT (P.mem_comp_of_adj hw hwp hpS)
  · rintro ⟨hpS, h⟩; exact ⟨hST hpS, h⟩
lemma controls_iff {S : Finset V} {X : Set V} :
    P.Controls S X ↔ ∀ x ∈ X, x ∈ P.verts \ S → (P.att S x).card ≤ 2 := by
  constructor
  · intro h x hx hxS
    exact h x hxS ⟨x, P.mem_comp_self hxS, hx⟩
  · rintro h u - ⟨w, hw, hwX⟩
    rw [← P.att_eq_of_mem hw]
    exact h w hwX (P.comp_subset S u hw)
lemma Controls.mono {P : PGraph V} {S : Finset V} {X Y : Set V} (h : P.Controls S X)
    (hYX : Y ⊆ X) : P.Controls S Y :=
  fun u hu ⟨w, hw, hwY⟩ => h u hu ⟨w, hw, hYX hwY⟩
lemma controls_union {S : Finset V} {X Y : Set V} :
    P.Controls S (X ∪ Y) ↔ P.Controls S X ∧ P.Controls S Y := by
  refine ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩, ?_⟩
  rintro ⟨hX, hY⟩ u hu ⟨w, hw, hwXY⟩
  rcases hwXY with hwX | hwY
  · exact hX u hu ⟨w, hw, hwX⟩
  · exact hY u hu ⟨w, hw, hwY⟩
lemma controls_empty (S : Finset V) : P.Controls S ∅ := fun _ _ ⟨_, _, h⟩ => by simp at h
lemma controls_of_disjoint {S : Finset V} {X : Set V} (hX : ∀ x ∈ X, x ∉ P.verts \ S) :
    P.Controls S X :=
  fun u _ ⟨w, hw, hwX⟩ => absurd (P.comp_subset S u hw) (hX w hwX)
lemma controls_of_subset {S : Finset V} {X : Set V} (hX : X ⊆ ↑S) : P.Controls S X :=
  P.controls_of_disjoint fun x hx hxS => (Finset.mem_sdiff.1 hxS).2 (hX hx)
lemma controls_inter_iff {S : Finset V} {X : Set V} :
    P.Controls S X ↔ P.Controls S (X ∩ ↑(P.verts \ S)) := by
  constructor
  · intro h; exact h.mono Set.inter_subset_left
  · intro h u hu ⟨w, hw, hwX⟩
    exact h u hu ⟨w, hw, hwX, P.comp_subset S u hw⟩
lemma isTutte_of_controls {S : Finset V} {X : Set V} (h : P.Controls S X)
    (hX : ↑(P.verts \ S) ⊆ X) : P.IsTutte S :=
  fun u hu => le_trans (h u hu ⟨u, P.mem_comp_self hu, hX hu⟩) (by norm_num)
lemma isTutte_iff_forall_comp {S : Finset V} :
    P.IsTutte S ↔ ∀ u ∈ P.verts \ S, ∀ w ∈ P.comp S u, (P.att S w).card ≤ 3 := by
  constructor
  · intro h u hu w hw; rw [P.att_eq_of_mem hw]; exact h u hu
  · intro h u hu; exact h u hu u (P.mem_comp_self hu)
lemma reachIn_of_restrict (D : P.SubData) {A : Set V} {u v : V}
    (h : (P.restrict D).ReachIn A u v) : P.ReachIn A u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨D.K_adj hbc.1, hbc.2.1, hbc.2.2⟩
lemma restrict_isPath_iff (D : P.SubData) {l : List V} :
    (P.restrict D).IsPath l ↔ P.IsPath l ∧ (∀ x ∈ l, x ∈ D.W) ∧ ∀ a b, [a, b] <:+: l → D.K a b := by
  constructor
  · rintro ⟨hne, hc, hnd, hW⟩
    exact ⟨⟨hne, hc.imp fun _ _ h => D.K_adj h, hnd, fun x hx => D.W_sub (hW x hx)⟩, hW,
      fun a b hab => List.isChain_pair.1 (hc.subseg hab)⟩
  · rintro ⟨⟨hne, -, hnd, -⟩, hW, hK⟩
    exact ⟨hne, (List.isChain_isInfix l).imp fun a b h => hK a b h, hnd, hW⟩
lemma IsPath.of_restrict {P : PGraph V} {D : P.SubData} {l : List V}
    (h : (P.restrict D).IsPath l) : P.IsPath l :=
  ((P.restrict_isPath_iff D).1 h).1
lemma IsPathFT.of_restrict {P : PGraph V} {D : P.SubData} {l : List V} {x y : V}
    (h : (P.restrict D).IsPathFT l x y) : P.IsPathFT l x y :=
  ⟨IsPath.of_restrict h.1, h.2.1, h.2.2⟩
@[simp] lemma deleteVerts_verts (Z : Finset V) : (P.deleteVerts Z).verts = P.verts \ Z := rfl
lemma deleteVerts_adj (Z : Finset V) {a b : V} :
    (P.deleteVerts Z).adj a b ↔ P.adj a b ∧ a ∉ Z ∧ b ∉ Z := Iff.rfl
lemma deleteVerts_adjIn (Z : Finset V) (A : Set V) {a b : V} :
    (P.deleteVerts Z).adjIn A a b ↔ P.adjIn (A \ ↑Z) a b := by
  unfold adjIn
  rw [deleteVerts_adj]
  simp only [Set.mem_sdiff, Finset.mem_coe]
  tauto
lemma deleteVerts_reachIn (Z : Finset V) (A : Set V) :
    (P.deleteVerts Z).ReachIn A = P.ReachIn (A \ ↑Z) := by
  unfold ReachIn
  congr 1
  ext a b
  exact P.deleteVerts_adjIn Z A
lemma deleteVerts_connected_iff (Z : Finset V) :
    (P.deleteVerts Z).Connected ↔
      ∀ u ∈ P.verts \ Z, ∀ v ∈ P.verts \ Z, P.ReachIn ↑(P.verts \ Z) u v := by
  unfold Connected
  rw [deleteVerts_verts, deleteVerts_reachIn]
  have : (↑(P.verts \ Z) : Set V) \ ↑Z = ↑(P.verts \ Z) := by
    ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]; tauto
  rw [this]
lemma deleteVerts_isPath_iff (Z : Finset V) {l : List V} :
    (P.deleteVerts Z).IsPath l ↔ P.IsPath l ∧ ∀ x ∈ l, x ∉ Z := by
  unfold deleteVerts
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨hp, hW, -⟩
    exact ⟨hp, fun x hx => (Finset.mem_sdiff.1 (hW x hx)).2⟩
  · rintro ⟨hp, hZ⟩
    refine ⟨hp, fun x hx => Finset.mem_sdiff.2 ⟨hp.mem_verts hx, hZ x hx⟩, ?_⟩
    intro a b hab
    exact ⟨List.isChain_pair.1 (hp.isChain.subseg hab), hZ a (hab.subset (by simp)),
      hZ b (hab.subset (by simp))⟩
lemma deleteVerts_isPathFT_iff (Z : Finset V) {l : List V} {x y : V} :
    (P.deleteVerts Z).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ∀ z ∈ l, z ∉ Z := by
  unfold IsPathFT
  rw [deleteVerts_isPath_iff]
  tauto
lemma deleteEdge_isPath_iff (a b : V) {l : List V} :
    (P.deleteEdge a b).IsPath l ↔ P.IsPath l ∧ ¬ UsesEdge l a b := by
  unfold deleteEdge
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨hp, -, hK⟩
    refine ⟨hp, ?_⟩
    rintro (h | h)
    · exact (hK a b h).2 (Or.inl ⟨rfl, rfl⟩)
    · exact (hK b a h).2 (Or.inr ⟨rfl, rfl⟩)
  · rintro ⟨hp, hU⟩
    refine ⟨hp, fun x hx => hp.mem_verts hx, ?_⟩
    intro x y hxy
    refine ⟨List.isChain_pair.1 (hp.isChain.subseg hxy), ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hU (Or.inl hxy)
    · exact hU (Or.inr hxy)
lemma deleteEdge_isPathFT_iff (a b : V) {l : List V} {x y : V} :
    (P.deleteEdge a b).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ¬ UsesEdge l a b := by
  unfold IsPathFT
  rw [deleteEdge_isPath_iff]
  tauto
theorem comp_att_restrict (D : P.SubData) (X : Finset V) (hX : X ⊆ D.W)
    (hbd : ∀ {a b}, P.adj a b → a ∈ D.W → a ∉ X → D.K a b)
    {S : Finset V} (hXS : X ⊆ S) {u : V} (hu : u ∈ D.W \ S) :
    P.comp S u = (P.restrict D).comp (S ∩ D.W) u ∧ P.att S u = (P.restrict D).att (S ∩ D.W) u := by
  have hQv : (P.restrict D).verts \ (S ∩ D.W) = D.W \ S := by
    ext x; simp only [restrict_verts, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have fwd : ∀ w, P.ReachIn ↑(P.verts \ S) u w →
      w ∈ D.W ∧ (P.restrict D).ReachIn ↑(D.W \ S) u w := by
    intro w h
    unfold ReachIn at h
    induction h with
    | refl => exact ⟨(Finset.mem_sdiff.1 hu).1, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
      have hK : D.K b c := hbd hbc.1 hb (fun h => hbS (hXS h))
      have hc : c ∈ D.W := D.K_mem (D.K_symm hK)
      exact ⟨hc, Relation.ReflTransGen.tail ih
        ⟨hK, Finset.mem_sdiff.2 ⟨hb, hbS⟩, Finset.mem_sdiff.2 ⟨hc, hcS⟩⟩⟩
  have bwd : ∀ w, (P.restrict D).ReachIn ↑(D.W \ S) u w → P.ReachIn ↑(P.verts \ S) u w := by
    intro w h
    have hsub : (↑(D.W \ S) : Set V) ⊆ ↑(P.verts \ S) :=
      Finset.coe_subset.2 (Finset.sdiff_subset_sdiff D.W_sub (subset_refl _))
    exact P.reachIn_mono hsub (P.reachIn_of_restrict D h)
  have hcomp : P.comp S u = (P.restrict D).comp (S ∩ D.W) u := by
    ext w
    rw [mem_comp, mem_comp, hQv]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨hwW, h'⟩ := fwd w h
      exact ⟨Finset.mem_sdiff.2 ⟨hwW, (Finset.mem_sdiff.1 hw).2⟩, h'⟩
    · rintro ⟨hw, h⟩
      exact ⟨Finset.mem_sdiff.2 ⟨D.W_sub (Finset.mem_sdiff.1 hw).1, (Finset.mem_sdiff.1 hw).2⟩,
        bwd w h⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, ← hcomp]
  simp only [restrict_adj, Finset.mem_inter]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    have hwW : w ∈ D.W := (fwd w (P.mem_comp.1 hw).2).1
    have hwS : w ∉ S := P.not_mem_of_mem_comp hw
    have hK := hbd hwp hwW (fun h => hwS (hXS h))
    exact ⟨⟨hpS, D.K_mem (D.K_symm hK)⟩, w, hw, hK⟩
  · rintro ⟨⟨hpS, -⟩, w, hw, hK⟩
    exact ⟨hpS, w, hw, D.K_adj hK⟩
public def KConnected (k : ℕ) : Prop :=
  k < P.verts.card ∧ ∀ Z : Finset V, Z.card < k → (P.deleteVerts Z).Connected
theorem tutte_four_connected_all (h4 : P.KConnected 4) {S : Finset V} (hS : S ⊆ P.verts)
    (hcard : 4 ≤ S.card) (hT : P.IsTutte S) : S = P.verts := by
  refine Finset.Subset.antisymm hS ?_
  intro u hu
  by_contra huS
  have hu' : u ∈ P.verts \ S := Finset.mem_sdiff.2 ⟨hu, huS⟩
  have hA : (P.att S u).card ≤ 3 := hT u hu'
  obtain ⟨s, hsS, hsA⟩ : ∃ s ∈ S, s ∉ P.att S u := by
    have : ¬ S ⊆ P.att S u := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    exact Finset.not_subset.1 this
  have hconn := (P.deleteVerts_connected_iff _).1 (h4.2 (P.att S u) (by omega))
  have huA : u ∈ P.verts \ P.att S u :=
    Finset.mem_sdiff.2 ⟨hu, fun h => huS (P.att_subset S u h)⟩
  have hsA' : s ∈ P.verts \ P.att S u := Finset.mem_sdiff.2 ⟨hS hsS, hsA⟩
  have hs : s ∈ P.comp S u := P.mem_comp_of_reachIn_compl_att hu' (hconn u huA s hsA')
  exact P.not_mem_of_mem_comp hs hsS
end PGraph
end GNW
end

-- === MOD 12: GNW.PlanarJordanFacts ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma adj_dartSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)
lemma dartSeq_succ (u v : V) (n : ℕ) :
    P.dartSeq u v (n + 1) = ((P.dartSeq u v n).2, P.rot (P.dartSeq u v n).2 (P.dartSeq u v n).1) :=
  rfl
lemma dartSeq_add (u v : V) (m k : ℕ) :
    P.dartSeq u v (m + k) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, dartSeq_succ, ih, dartSeq_succ]
lemma faceSeq_succ (u v : V) (n : ℕ) : P.faceSeq u v (n + 1) = (P.dartSeq u v n).2 := rfl
lemma dartSeq_eq (u v : V) (n : ℕ) :
    P.dartSeq u v n = (P.faceSeq u v n, P.faceSeq u v (n + 1)) := rfl
lemma adj_faceSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.faceSeq u v n) (P.faceSeq u v (n + 1)) := P.adj_dartSeq h n
lemma rot_faceSeq (u v : V) (n : ℕ) :
    P.rot (P.faceSeq u v (n + 1)) (P.faceSeq u v n) = P.faceSeq u v (n + 2) := rfl
lemma dartSeq_step_inj {a b a' b' : V} (h : P.adj a b) (h' : P.adj a' b')
    (e : (b, P.rot b a) = (b', P.rot b' a')) : (a, b) = (a', b') := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  have := P.rot_inj (P.adj_symm h) (P.adj_symm h') e2
  rw [this]
lemma dartSeq_cancel {u v : V} (h : P.adj u v) {a b : ℕ} (hab : a ≤ b)
    (e : P.dartSeq u v a = P.dartSeq u v b) : P.dartSeq u v (b - a) = (u, v) := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, ← e]; rfl
  | succ a ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [dartSeq_succ, dartSeq_succ] at e
    have e' := P.dartSeq_step_inj (P.adj_dartSeq h a) (P.adj_dartSeq h b) e
    have := ih (by omega) e'
    rwa [show b + 1 - (a + 1) = b - a by omega]
lemma exists_period {u v : V} (h : P.adj u v) : ∃ n, 0 < n ∧ P.dartSeq u v n = (u, v) := by
  have hmaps : ∀ a ∈ Finset.range ((P.verts ×ˢ P.verts).card + 1),
      P.dartSeq u v a ∈ P.verts ×ˢ P.verts := by
    intro a _
    have := P.adj_dartSeq h a
    exact Finset.mem_product.2 ⟨P.adj_mem this, P.adj_mem' this⟩
  obtain ⟨a, ha, b, hb, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨b - a, by omega, P.dartSeq_cancel h hlt.le e⟩
  · exact ⟨a - b, by omega, P.dartSeq_cancel h hlt.le e.symm⟩
section side
variable {P} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
  (hflip : ∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ E u v))
include hflip in
lemma side_symm_of_not {x y : V} (h : P.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))
include hface
lemma side_dartSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    s (P.dartSeq u v n).1 (P.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dartSeq_succ]; exact (hface (P.adj_dartSeq h n)).trans ih
include hflip
lemma side_flip {x y : V} (h : P.adj x y) (hE : E x y) : s x (P.rot x y) = !s x y := by
  rw [hface (P.adj_symm h)]
  have := (hflip h).2 hE
  cases hs : s x y <;> cases hs' : s y x <;> simp_all
lemma side_arc {x y : V} (hy : P.adj x y) (m : ℕ)
    (hm : ∀ m' < m, ¬ E x ((P.rot x)^[m'] y)) : s x ((P.rot x)^[m] y) = s x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hadj := P.rot_iterate_adj hy m
    rw [hface (P.adj_symm hadj),
      side_symm_of_not hflip hadj (hm m (by omega))]
    exact ih (fun m' hm' => hm m' (by omega))
lemma side_const {x y z : V} (hy : P.adj x y) (hz : P.adj x z) (hx : ∀ w, P.adj x w → ¬ E x w) :
    s x z = s x y := by
  obtain ⟨m, rfl⟩ := P.rot_orbit hy hz
  exact side_arc hface hflip hy m (fun m' _ => hx _ (P.rot_iterate_adj hy m'))
lemma side_two {x y1 y2 z : V} (h1 : P.adj x y1) (hz : P.adj x z)
    (hE : ∀ w, P.adj x w → (E x w ↔ w = y1 ∨ w = y2)) (hrot : P.rot x y1 = y2) (hzy : z ≠ y2) :
    s x z = !s x y2 := by
  classical
  have hex : ∃ r, (P.rot x)^[r] z = y1 := P.rot_orbit hz h1
  have hr := Nat.find_spec hex
  have hmin : ∀ r' < Nat.find hex, ¬ E x ((P.rot x)^[r'] z) := by
    intro r' hr' hE'
    have hadj := P.rot_iterate_adj hz r'
    rcases (hE _ hadj).1 hE' with h | h
    · exact Nat.find_min hex hr' h
    · rcases r' with _ | r''
      · exact hzy (by simpa using h)
      · rw [Function.iterate_succ_apply', ← hrot] at h
        exact Nat.find_min hex (by omega : r'' < Nat.find hex)
          (P.rot_inj (P.rot_iterate_adj hz r'') h1 h)
  have := side_arc hface hflip hz _ hmin
  rw [hr] at this
  rw [← hrot, side_flip hface hflip h1 ((hE _ h1).2 (Or.inl rfl)), this]
  simp
end side
public def toSG : SimpleGraph V where
  Adj := P.adj
  symm := ⟨fun _ _ h => P.adj_symm h⟩
  loopless := ⟨fun v h => P.adj_irrefl v h⟩
lemma toSG_adj {x y : V} (h : P.adj x y) : P.toSG.Adj x y := h
public def sgIn (A : Set V) : SimpleGraph V where
  Adj := P.adjIn A
  symm := ⟨fun _ _ h => ⟨P.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => P.adj_irrefl v h.1⟩
lemma reachIn_iff (A : Set V) (x y : V) : P.ReachIn A x y ↔ (P.sgIn A).Reachable x y :=
  ((P.sgIn A).reachable_iff_reflTransGen x y).symm
lemma card_filter_edges {a b : V} (c : P.toSG.Walk a b) (hc : c.IsTrail) (v : V) :
    (P.verts.filter (fun u => s(v, u) ∈ c.edges)).card = c.edges.countP (fun e => v ∈ e) := by
  classical
  have hinj : Set.InjOn (fun u => s(v, u)) ↑(P.verts.filter (fun u => s(v, u) ∈ c.edges)) := by
    intro x _ y _ e
    exact Sym2.congr_right.1 e
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (P.verts.filter (fun u => s(v, u) ∈ c.edges)).image (fun u => s(v, u)) =
      c.edges.toFinset.filter (fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      exact ⟨hu, Sym2.mem_mk_left _ _⟩
    · rintro ⟨he, hv⟩
      refine ⟨Sym2.Mem.other hv, ⟨?_, ?_⟩, Sym2.other_spec hv⟩
      · have hadj : P.adj v (Sym2.Mem.other hv) := by
          have := c.edges_subset_edgeSet he
          rw [← Sym2.other_spec hv] at this
          exact this
        exact P.adj_mem' hadj
      · rw [Sym2.other_spec hv]; exact he
  rw [himg, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _)]
  congr 1
  ext e; simp
lemma even_closedTrail {a : V} (c : P.toSG.Walk a a) (hc : c.IsTrail) (v : V) :
    Even (P.verts.filter (fun u => s(v, u) ∈ c.edges)).card := by
  classical
  rw [P.card_filter_edges c hc v]
  have := (hc.even_countP_edges_iff v).2 (fun h => absurd rfl h)
  convert this
lemma side_of_closedTrail {a : V} (c : P.toSG.Walk a a) (hc : c.IsTrail) :
    ∃ s : V → V → Bool, (∀ {u v}, P.adj u v → s v (P.rot v u) = s u v) ∧
      (∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ s(u, v) ∈ c.edges)) :=
  P.jordan (fun u v => s(u, v) ∈ c.edges) (fun h => by rwa [Sym2.eq_swap])
    (fun h => c.adj_of_mem_edges h) (fun v => by convert P.even_closedTrail c hc v)
theorem sameFace_bridge {a b : V} (h : P.adj a b) (hf : P.DartOnFace a b b a) :
    ¬ (P.deleteEdge a b).ReachIn ↑P.verts a b := by
  intro hr
  rw [reachIn_iff] at hr
  obtain ⟨w⟩ := hr
  let R := w.toPath
  have hle : (P.deleteEdge a b).sgIn ↑P.verts ≤ P.toSG := fun x y hxy => hxy.1.1
  let R' := (R : ((P.deleteEdge a b).sgIn ↑P.verts).Walk a b).mapLe hle
  have hR' : R'.IsTrail := R.2.isTrail.mapLe hle
  have hnot : s(b, a) ∉ R'.edges := by
    intro hm
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hm
    have := (R : ((P.deleteEdge a b).sgIn ↑P.verts).Walk a b).adj_of_mem_edges hm
    exact this.1.2 (Or.inr ⟨rfl, rfl⟩)
  have hba : P.toSG.Adj b a := P.adj_symm h
  obtain ⟨s, hface, hflip⟩ := P.side_of_closedTrail (SimpleGraph.Walk.cons hba R')
    (hR'.cons hba hnot)
  have hab : s a b ≠ s b a := (hflip h).2 (by
    rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self)
  obtain ⟨n, hn⟩ := hf
  have := side_dartSeq hface h n
  rw [hn] at this
  exact hab this.symm
lemma sgIn_le (Q : PGraph V) (A : Set V) (hQ : ∀ {x y}, Q.adj x y → P.adj x y) :
    Q.sgIn A ≤ P.toSG := fun _ _ hab => hQ hab.1
lemma exists_path_of_reachIn (Q : PGraph V) (A : Set V) (hQ : ∀ {x y}, Q.adj x y → P.adj x y)
    {x y : V} (h : Q.ReachIn A x y) :
    ∃ R : (Q.sgIn A).Walk x y, R.IsPath ∧ (R.mapLe (P.sgIn_le Q A hQ)).IsPath := by
  classical
  rw [reachIn_iff] at h
  obtain ⟨w⟩ := h
  refine ⟨w.toPath, w.toPath.2, ?_⟩
  exact (SimpleGraph.Walk.isPath_mapLe _).2 w.toPath.2
theorem twoConnected_faceCycle (h2 : P.TwoConnected) {u v : V} (h : P.adj u v) :
    ∃ n, P.IsFaceCycle u v n := by
  classical
  obtain ⟨hcard, -, hdel⟩ := h2
  have hex := P.exists_period h
  obtain ⟨n, ⟨hn0, hnp⟩, hmin⟩ : ∃ n, (0 < n ∧ P.dartSeq u v n = (u, v)) ∧
      ∀ m < n, ¬ (0 < m ∧ P.dartSeq u v m = (u, v)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hper : ∀ k, P.dartSeq u v (n + k) = P.dartSeq u v k := by
    intro k; rw [dartSeq_add, hnp]
  have hdist : ∀ a b, a < b → b < a + n → P.dartSeq u v a ≠ P.dartSeq u v b := by
    intro a b hab hb e
    exact hmin (b - a) (by omega) ⟨by omega, P.dartSeq_cancel h hab.le e⟩
  have hdelpath : ∀ w ∈ P.verts, ∀ x y, P.adj x w → P.adj y w →
      ∃ R : P.toSG.Walk x y, R.IsTrail ∧ ∀ z, s(w, z) ∉ R.edges := by
    intro w hw x y hx hy
    have hxw : x ∈ (P.deleteVerts {w}).verts :=
      Finset.mem_sdiff.2 ⟨P.adj_mem hx, by simpa using P.adj_ne hx⟩
    have hyw : y ∈ (P.deleteVerts {w}).verts :=
      Finset.mem_sdiff.2 ⟨P.adj_mem hy, by simpa using P.adj_ne hy⟩
    have hr := hdel w hw x hxw y hyw
    have hQ : ∀ {a b}, (P.deleteVerts {w}).adj a b → P.adj a b := fun hab => hab.1
    obtain ⟨R, hR, hR'⟩ := P.exists_path_of_reachIn _ _ hQ hr
    refine ⟨_, hR'.isTrail, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hz
    have := R.adj_of_mem_edges hz
    exact this.1.2.1 (Finset.mem_singleton_self w)
  refine ⟨n, h, ?_, hnp, ?_⟩
  ·
    by_contra hlt
    push_neg at hlt
    interval_cases n
    ·
      have e : P.dartSeq u v 1 = (u, v) := hnp
      rw [dartSeq_succ] at e
      simp only [Prod.mk.injEq] at e
      exact P.adj_ne h e.1.symm
    ·
      have e : P.dartSeq u v 2 = (u, v) := hnp
      rw [dartSeq_succ, dartSeq_succ] at e
      simp only [Prod.mk.injEq] at e
      have hfix : P.rot v u = u := e.1
      obtain ⟨w, hw, hwu, hwv⟩ : ∃ w ∈ P.verts, w ≠ u ∧ w ≠ v := by
        by_contra hc
        push_neg at hc
        have hsub : P.verts ⊆ {u, v} := by
          intro w hw
          by_cases hwu : w = u
          · simp [hwu]
          · simp [hc w hw hwu]
        have := Finset.card_le_card hsub
        have := Finset.card_le_two (a := u) (b := v)
        omega
      have hvu : v ∈ (P.deleteVerts {u}).verts :=
        Finset.mem_sdiff.2 ⟨P.adj_mem' h, by simpa using (P.adj_ne h).symm⟩
      have hwu' : w ∈ (P.deleteVerts {u}).verts :=
        Finset.mem_sdiff.2 ⟨hw, by simpa using hwu⟩
      have hr := hdel u (P.adj_mem h) v hvu w hwu'
      rcases hr.cases_head with hvw | ⟨y, hy, -⟩
      · exact hwv hvw.symm
      · have hyadj : P.adj v y := hy.1.1
        have hyu : y ≠ u := by simpa using hy.1.2.2
        obtain ⟨m, hm⟩ := P.rot_orbit (P.adj_symm h) hyadj
        rw [Function.iterate_fixed hfix] at hm
        exact hyu hm.symm
  ·
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have key : ∀ i j, i < j → j < n' + 1 → P.faceSeq u v i = P.faceSeq u v j → False := by
      intro i j hij hj e
      have hin : ∀ t, (P.dartSeq u v (t + n')).2 = P.faceSeq u v t := by
        intro t
        show (P.dartSeq u v (t + n' + 1)).1 = _
        rw [show t + n' + 1 = (n' + 1) + t by omega, hper]; rfl
      set w := P.faceSeq u v i with hwdef
      set p := (P.dartSeq u v (i + n')).1 with hpdef
      set q := (P.dartSeq u v (j + n')).1 with hqdef
      have hDi : P.dartSeq u v (i + n') = (p, w) := Prod.ext rfl (hin i)
      have hDj : P.dartSeq u v (j + n') = (q, w) := Prod.ext rfl ((hin j).trans e.symm)
      have hpq : p ≠ q := by
        intro hpq
        exact hdist (i + n') (j + n') (by omega) (by omega) (by rw [hDi, hDj, hpq])
      have hpw : P.adj p w := by simpa [hDi] using P.adj_dartSeq h (i + n')
      have hqw : P.adj q w := by simpa [hDj] using P.adj_dartSeq h (j + n')
      have hwp : P.toSG.Adj w p := P.adj_symm hpw
      have hqw' : P.toSG.Adj q w := hqw
      obtain ⟨R, hR, hRw⟩ := hdelpath w (P.adj_mem' hpw) p q hpw hqw
      have hT1 : (SimpleGraph.Walk.cons hwp R).IsTrail := hR.cons hwp (hRw p)
      have hT2 : (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).IsTrail := by
        refine hT1.cons hqw' ?_
        rw [SimpleGraph.Walk.edges_cons]
        intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact P.adj_ne hqw h1
          · exact hpq h1.symm
        · exact hRw q (by rwa [Sym2.eq_swap])
      obtain ⟨s, hface, hflip⟩ := P.side_of_closedTrail _ hT2
      have hEw : ∀ y, P.adj w y →
          (s(w, y) ∈ (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).edges ↔
            y = p ∨ y = q) := by
        intro y _
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
        constructor
        · rintro (hm | hm | hm)
          · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨-, h1⟩
            · exact absurd h1.symm (P.adj_ne hqw)
            · exact Or.inr h1
          · exact Or.inl (Sym2.congr_right.1 hm)
          · exact absurd hm (hRw y)
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
      have hsp : s p w = s u v := by
        have := side_dartSeq hface h (i + n'); rwa [hDi] at this
      have hsq : s q w = s u v := by
        have := side_dartSeq hface h (j + n'); rwa [hDj] at this
      have hy0 : P.adj w (P.rot w p) := P.rot_adj (P.adj_symm hpw)
      have exm : ∃ m, (P.rot w)^[m] (P.rot w p) = q := P.rot_orbit hy0 (P.adj_symm hqw)
      obtain ⟨m, hm, hmmin⟩ : ∃ m, (P.rot w)^[m] (P.rot w p) = q ∧
          ∀ m' < m, (P.rot w)^[m'] (P.rot w p) ≠ q :=
        ⟨Nat.find exm, Nat.find_spec exm, fun m' h' => Nat.find_min exm h'⟩
      have harc : ∀ m' < m, ¬ s(w, (P.rot w)^[m'] (P.rot w p)) ∈
          (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).edges := by
        intro m' hm' hE
        rcases (hEw _ (P.rot_iterate_adj hy0 m')).1 hE with h1 | h1
        ·
          have hfix' : (P.rot w)^[m' + 1] (P.rot w p) = P.rot w p := by
            rw [Function.iterate_succ_apply', h1]
          have e1 := hm
          rw [show m = (m - m' - 1) + (m' + 1) by omega, Function.iterate_add_apply, hfix'] at e1
          exact hmmin (m - m' - 1) (by omega) e1
        · exact hmmin m' hm' h1
      have h1 := side_arc hface hflip hy0 m harc
      rw [hm] at h1
      have h2 : s w (P.rot w p) = s p w := hface hpw
      have h3 : s w q ≠ s q w :=
        (hflip (P.adj_symm hqw)).2 ((hEw q (P.adj_symm hqw)).2 (Or.inr rfl))
      exact h3 (by rw [h1, h2, hsp, hsq])
    intro i j hi hj e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (key i j hij hj e).elim
    · exact hij
    · exact (key j i hij hi e.symm).elim
public def listWalk : (x : V) → (t : List V) → (x :: t).IsChain P.adj →
    P.toSG.Walk x ((x :: t).getLast (List.cons_ne_nil x t))
  | _, [], _ => SimpleGraph.Walk.nil
  | x, y :: t, h => (SimpleGraph.Walk.cons (P.toSG_adj (List.isChain_cons_cons.1 h).1)
      (listWalk y t (List.isChain_cons_cons.1 h).2)).copy rfl List.getLast_cons_cons.symm
lemma support_listWalk (x : V) (t : List V) (h : (x :: t).IsChain P.adj) :
    (P.listWalk x t h).support = x :: t := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    rw [listWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, ih]
lemma exists_walk_of_isPathFT {l : List V} {x y : V} (hl : P.IsPathFT l x y) :
    ∃ W : P.toSG.Walk x y, W.IsPath ∧ W.support = l := by
  obtain ⟨⟨hne, hch, hnd, -⟩, hh, hlast⟩ := hl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast
  refine ⟨(P.listWalk a t hch).copy rfl hlast, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, support_listWalk]; exact hnd
  · rw [SimpleGraph.Walk.support_copy, support_listWalk]
public def seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) :
    (m d : ℕ) → P.toSG.Walk (f m) (f (m + d))
  | _, 0 => SimpleGraph.Walk.nil
  | m, d + 1 => SimpleGraph.Walk.cons (P.toSG_adj (hf m))
      ((seqWalk f hf (m + 1) d).copy rfl (congrArg f (by omega)))
lemma mem_support_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ) (x : V) :
    x ∈ (P.seqWalk f hf m d).support ↔ ∃ t ≤ d, x = f (m + t) := by
  induction d generalizing m with
  | zero => simp [seqWalk]
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, congrArg f (by omega)⟩
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, congrArg f (by omega)⟩
lemma mem_edges_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ)
    (e : Sym2 V) :
    e ∈ (P.seqWalk f hf m d).edges ↔ ∃ t < d, e = s(f (m + t), f (m + t + 1)) := by
  induction d generalizing m with
  | zero => simp [seqWalk]
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, by rw [show m + 1 + t = m + (t + 1) by omega]⟩
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, by rw [show m + 1 + t = m + (t + 1) by omega]⟩
lemma isPath_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ)
    (hinj : ∀ a b, a ≤ d → b ≤ d → f (m + a) = f (m + b) → a = b) :
    (P.seqWalk f hf m d).IsPath := by
  induction d generalizing m with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_copy,
      SimpleGraph.Walk.support_copy]
    refine ⟨ih (m + 1) (fun a b ha hb e => ?_), fun hm => ?_⟩
    · have := hinj (a + 1) (b + 1) (by omega) (by omega)
        (by rw [show m + (a + 1) = m + 1 + a by omega, show m + (b + 1) = m + 1 + b by omega]
            exact e)
      omega
    · obtain ⟨t, ht, e⟩ := (P.mem_support_seqWalk f hf (m + 1) d (f m)).1 hm
      have := hinj 0 (t + 1) (by omega) (by omega)
        (by rw [show m + (t + 1) = m + 1 + t by omega]; simpa using e)
      omega
lemma even_xor {a b : V} (W1 W2 : P.toSG.Walk a b) (h1 : W1.IsTrail) (h2 : W2.IsTrail) (v : V) :
    Even (P.verts.filter (fun u => ¬ (s(v, u) ∈ W1.edges ↔ s(v, u) ∈ W2.edges))).card := by
  classical
  have e1 := P.card_filter_edges W1 h1 v
  have e2 := P.card_filter_edges W2 h2 v
  have p1 := h1.even_countP_edges_iff v
  have p2 := h2.even_countP_edges_iff v
  have hsum : (P.verts.filter (fun u => s(v, u) ∈ W1.edges)).card +
      (P.verts.filter (fun u => s(v, u) ∈ W2.edges)).card =
      (P.verts.filter (fun u => ¬ (s(v, u) ∈ W1.edges ↔ s(v, u) ∈ W2.edges))).card +
      2 * (P.verts.filter (fun u => s(v, u) ∈ W1.edges ∧ s(v, u) ∈ W2.edges)).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hA : s(v, u) ∈ W1.edges <;> by_cases hB : s(v, u) ∈ W2.edges <;> simp [hA, hB]
  have hE : Even ((P.verts.filter (fun u => s(v, u) ∈ W1.edges)).card +
      (P.verts.filter (fun u => s(v, u) ∈ W2.edges)).card) := by
    rw [Nat.even_add, e1, e2]
    constructor
    · intro h; convert p2.2 (p1.1 (by convert h))
    · intro h; convert p1.2 (p2.1 (by convert h))
  rw [hsum, Nat.even_add] at hE
  exact hE.2 (even_two_mul _)
theorem faceCycle_noCross {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n) {p q : List V}
    (hp : P.IsPathFT p (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 l)) : ∃ z, z ∈ p ∧ z ∈ q := by
  classical
  by_contra hdisj
  push_neg at hdisj
  obtain ⟨hadj0, -, -, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq hadj0
  obtain ⟨Wq, hWq, hWqs⟩ := P.exists_walk_of_isPathFT hq
  obtain ⟨Wp, -, hWps⟩ := P.exists_walk_of_isPathFT hp
  have hjl : j + (l - j) = l := by omega
  let WA : P.toSG.Walk (c j) (c l) := (P.seqWalk c hcadj j (l - j)).copy rfl (congrArg c hjl)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj j (l - j) (fun a b ha hb e => by
      have := hinj (j + a) (j + b) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, j ≤ t ∧ t ≤ l ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - j, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, j ≤ t ∧ t < l ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - j, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ Wq.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ Wq.edges
      · exact Wq.adj_of_mem_edges hA
      · have hB : s(x, y) ∈ WA.edges := by
          by_contra hB; exact h (iff_of_false hA hB)
        exact WA.adj_of_mem_edges hB)
    (fun v => by convert P.even_xor Wq WA hWq.isTrail hWA.isTrail v)
  set σ := s u0 v0 with hσdef
  have hσ : ∀ m, s (c m) (c (m + 1)) = σ := fun m => side_dartSeq hface hadj0 m
  have hfree : ∀ x, x ∉ q → x ∉ WA.support → ∀ y, ¬ E x y := by
    intro x hxq hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ Wq.edges
    · exact hxq (hWqs ▸ Wq.fst_mem_support_of_mem_edges hA)
    · have hB : s(x, y) ∈ WA.edges := by
        by_contra hB; exact hE (iff_of_false hA hB)
      exact hxA (WA.fst_mem_support_of_mem_edges hB)
  have hcjq : c j ∈ q := hWqs ▸ Wq.start_mem_support
  have hclq : c l ∈ q := hWqs ▸ Wq.end_mem_support
  have hmid : ∀ t, j < t → t < l → c t ∉ q → ∀ y,
      (E (c t) y ↔ y = c (t - 1) ∨ y = c (t + 1)) := by
    intro t h1 h2 hq' y
    have hnq : s(c t, y) ∉ Wq.edges := fun hm => hq' (hWqs ▸ Wq.fst_mem_support_of_mem_edges hm)
    simp only [E, hnq, false_iff, not_not, edgeA]
    constructor
    · rintro ⟨m, hm1, hm2, hm⟩
      rcases Sym2.eq_iff.1 hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := hinj t m (by omega) (by omega) e1; subst this; exact Or.inr e2
      · have := hinj t (m + 1) (by omega) (by omega) e1
        subst this; exact Or.inl (by rw [e2]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨t - 1, by omega, by omega, by
          rw [show t - 1 + 1 = t by omega, Sym2.eq_swap]⟩
      · exact ⟨t, by omega, by omega, rfl⟩
  have claim : ∀ (L : List V) (x : V), (x :: L).IsChain P.adj → (∀ z ∈ x :: L, z ∉ q) →
      x ∉ WA.support → (∀ y, P.adj x y → s x y = σ) →
      (∃ z ∈ x :: L, ∃ t, j < t ∧ t < l ∧ z = c t) → False := by
    intro L
    induction L with
    | nil =>
      intro x _ _ hxA _ hz
      obtain ⟨z, hz, t, h1, h2, rfl⟩ := hz
      rw [List.mem_singleton] at hz
      subst hz
      exact hxA ((memA _).2 ⟨t, by omega, by omega, rfl⟩)
    | cons y L ih =>
      intro x hch hnq hxA hxs hz
      have hxy : P.adj x y := (List.isChain_cons_cons.1 hch).1
      have hyx : s y x = σ := by
        rw [side_symm_of_not hflip hxy (hfree x (hnq x (by simp)) hxA y)]; exact hxs y hxy
      have hyq : y ∉ q := hnq y (by simp)
      by_cases hyo : ∃ t, j < t ∧ t < l ∧ y = c t
      · obtain ⟨t, h1, h2, rfl⟩ := hyo
        have ht1 : P.adj (c t) (c (t - 1)) := by
          have := hcadj (t - 1); rw [show t - 1 + 1 = t by omega] at this; exact P.adj_symm this
        have hrot : P.rot (c t) (c (t - 1)) = c (t + 1) := by
          have := P.rot_faceSeq u0 v0 (t - 1)
          rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at this
          exact this
        have hxne : x ≠ c (t + 1) := by
          rintro rfl; exact hxA ((memA _).2 ⟨t + 1, by omega, by omega, rfl⟩)
        have := side_two hface hflip ht1 (P.adj_symm hxy)
          (fun w _ => hmid t h1 h2 hyq w) hrot hxne
        rw [hyx, hσ t] at this
        cases σ <;> simp at this
      · have hyA : y ∉ WA.support := by
          intro hyA
          obtain ⟨t, h1, h2, rfl⟩ := (memA _).1 hyA
          rcases Nat.lt_or_ge j t with h1' | h1'
          · rcases Nat.lt_or_ge t l with h2' | h2'
            · exact hyo ⟨t, h1', h2', rfl⟩
            · exact hyq (by rw [show t = l by omega]; exact hclq)
          · exact hyq (by rw [show t = j by omega]; exact hcjq)
        refine ih y (List.isChain_cons_cons.1 hch).2 (fun z hz => hnq z (by simp [hz])) hyA
          (fun z hz => by
            rw [side_const hface hflip (P.adj_symm hxy) hz (fun w _ => hfree y hyq hyA w)]
            exact hyx) ?_
        obtain ⟨z, hz, hzo⟩ := hz
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨t, h1, h2, rfl⟩ := hzo
          exact absurd ((memA _).2 ⟨t, by omega, by omega, rfl⟩) hxA
        · exact ⟨z, hz, hzo⟩
  obtain ⟨⟨hne, hch, -, -⟩, hh, -⟩ := hp
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hxq : ∀ z ∈ c i :: L, z ∉ q := fun z hz hzq => hdisj z hz hzq
  have hxA : c i ∉ WA.support := by
    intro hm
    obtain ⟨t, h1, h2, e⟩ := (memA _).1 hm
    have := hinj i t (by omega) (by omega) e
    omega
  have hxs : ∀ y, P.adj (c i) y → s (c i) y = σ := by
    intro y hy
    rw [side_const hface hflip (hcadj i) hy (fun w _ => hfree _ (hxq _ (by simp)) hxA w)]
    exact hσ i
  refine claim L (c i) hch hxq hxA hxs ⟨c k, ?_, k, hjk, hkl, rfl⟩
  rw [← hWps]; exact Wp.end_mem_support
end PGraph
end GNW
end

-- === MOD 13: GNW.PlanarOzekiII ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
public def OzekiIProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y a b : V⦄, Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts → Q.OnFace u0 v0 y →
    x ≠ y → Q.DartOnFace u0 v0 a b → (∃ l, Q.IsPathFT l x y ∧ UsesEdge l a b) →
    ∃ l, Q.IsPathFT l x y ∧ UsesEdge l a b ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}
public noncomputable def oz2Ins (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b) (ha : P.adj a a')
    (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := by
    rintro u v (h | ⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact P.adj_mem h
    · exact P.adj_mem ha
    · exact P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv
lemma oz2_subRot_eq_rot {K : V → V → Prop} {v u : V} (h : K v (P.rot v u)) :
    P.subRot K v u = P.rot v u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨1, Nat.one_pos, h⟩
  unfold subRot
  rw [dif_pos hex]
  have h1 : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨Nat.one_pos, h⟩
  have h0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have : Nat.find hex = 1 := by omega
  rw [this]; rfl
lemma oz2_rtg_mono {α : Type*} {r s : α → α → Prop} (h : ∀ a b, r a b → s a b) {x y : α}
    (hr : Relation.ReflTransGen r x y) : Relation.ReflTransGen s x y := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)
lemma oz2_comp_att {Q Q' : PGraph V} {Z S' : Finset V} (hv : Q'.verts = Q.verts \ Z)
    (hadj : ∀ a b, a ∉ S' ∪ Z → b ∉ Z → (Q.adj a b ↔ Q'.adj a b)) (u : V) :
    Q.comp (S' ∪ Z) u = Q'.comp S' u ∧
      ∀ p, p ∉ Z → (p ∈ Q.att (S' ∪ Z) u ↔ p ∈ Q'.att S' u) := by
  have hA : Q'.verts \ S' = Q.verts \ (S' ∪ Z) := by
    ext w
    simp only [hv, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hreach : ∀ w, Q.ReachIn ↑(Q.verts \ (S' ∪ Z)) u w ↔ Q'.ReachIn ↑(Q'.verts \ S') u w := by
    intro w
    rw [hA]
    unfold ReachIn
    constructor
    · intro h
      refine oz2_rtg_mono ?_ h
      rintro a b ⟨hab, ha, hb⟩
      have ha' := Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)
      exact ⟨(hadj a b ha'.2 (fun h => hb'.2 (Finset.mem_union_right _ h))).1 hab, ha, hb⟩
    · intro h
      refine oz2_rtg_mono ?_ h
      rintro a b ⟨hab, ha, hb⟩
      have ha' := Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)
      exact ⟨(hadj a b ha'.2 (fun h => hb'.2 (Finset.mem_union_right _ h))).2 hab, ha, hb⟩
  have hcomp : Q.comp (S' ∪ Z) u = Q'.comp S' u := by
    ext w
    rw [Q.mem_comp, Q'.mem_comp, hreach, hA]
  refine ⟨hcomp, fun p hp => ?_⟩
  rw [Q.mem_att, Q'.mem_att, hcomp]
  have hw0 : ∀ w ∈ Q'.comp S' u, w ∉ S' ∪ Z := by
    intro w hw
    have := Q'.comp_subset S' u hw
    rw [hA] at this
    exact (Finset.mem_sdiff.1 this).2
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨?_, w, hw, (hadj w p (hw0 w hw) hp).1 hwp⟩
    rcases Finset.mem_union.1 hpS with h | h
    · exact h
    · exact absurd h hp
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨Finset.mem_union_left _ hpS, w, hw, (hadj w p (hw0 w hw) hp).2 hwp⟩
lemma oz2_comp_att_same {Q Q' : PGraph V} {S : Finset V} (hv : Q'.verts = Q.verts)
    (hadj : ∀ a b, a ∉ S → (Q.adj a b ↔ Q'.adj a b)) (u : V) :
    Q.comp S u = Q'.comp S u ∧ Q.att S u = Q'.att S u := by
  have h := oz2_comp_att (Z := ∅) (S' := S) (Q := Q) (Q' := Q') (by rw [hv, Finset.sdiff_empty])
    (fun a b ha _ => hadj a b (by simpa using ha)) u
  rw [Finset.union_empty] at h
  refine ⟨h.1, ?_⟩
  ext p
  exact h.2 p (Finset.notMem_empty p)
lemma oz2_tutte_congr {Q Q' : PGraph V} {S : Finset V} (hv : Q'.verts = Q.verts)
    (hadj : ∀ a b, a ∉ S → (Q.adj a b ↔ Q'.adj a b)) : Q'.IsTutte S → Q.IsTutte S := by
  intro h u hu
  rw [(oz2_comp_att_same hv hadj u).2]
  exact h u (by rw [hv]; exact hu)
lemma oz2_controls_congr {Q Q' : PGraph V} {S : Finset V} (hv : Q'.verts = Q.verts)
    (hadj : ∀ a b, a ∉ S → (Q.adj a b ↔ Q'.adj a b)) {X : Set V} :
    Q'.Controls S X → Q.Controls S X := by
  intro h u hu hX
  rw [(oz2_comp_att_same hv hadj u).2]
  rw [(oz2_comp_att_same hv hadj u).1] at hX
  exact h u (by rw [hv]; exact hu) hX
public def oz2Seg (g : ℕ → V) : ℕ → ℕ → List V
  | a, 0 => [g a]
  | a, n + 1 => g a :: oz2Seg g (a + 1) n
lemma oz2Seg_mem (g : ℕ → V) (a n : ℕ) (w : V) :
    w ∈ oz2Seg g a n ↔ ∃ r, a ≤ r ∧ r ≤ a + n ∧ g r = w := by
  induction n generalizing a with
  | zero =>
    simp only [oz2Seg, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨a, le_rfl, by omega, rfl⟩
    · rintro ⟨r, h1, h2, rfl⟩; rw [show r = a by omega]
  | succ n ih =>
    simp only [oz2Seg, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r, h1, h2, rfl⟩)
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · exact ⟨r, by omega, by omega, rfl⟩
    · rintro ⟨r, h1, h2, rfl⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left; rw [h]
      · right; exact ⟨r, by omega, by omega, rfl⟩
lemma oz2Seg_head (g : ℕ → V) (a n : ℕ) : (oz2Seg g a n).head? = some (g a) := by
  cases n <;> rfl
lemma oz2Seg_isPathFT {Q : PGraph V} (g : ℕ → V) (a n : ℕ)
    (hadj : ∀ r, a ≤ r → r < a + n → Q.adj (g r) (g (r + 1)))
    (hinj : ∀ s t, a ≤ s → s ≤ a + n → a ≤ t → t ≤ a + n → g s = g t → s = t)
    (hmem : g a ∈ Q.verts) :
    Q.IsPathFT (oz2Seg g a n) (g a) (g (a + n)) := by
  induction n generalizing a with
  | zero => exact isPathFT_singleton hmem
  | succ n ih =>
    have h1 : Q.adj (g a) (g (a + 1)) := hadj a le_rfl (by omega)
    have ih' := ih (a + 1) (fun r h1 h2 => hadj r (by omega) (by omega))
      (fun s t h1 h2 h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e)
      (Q.adj_mem' h1)
    have hnot : g a ∉ oz2Seg g (a + 1) n := by
      rw [oz2Seg_mem]
      rintro ⟨r, h1, h2, e⟩
      have := hinj r a (by omega) (by omega) le_rfl (by omega) e
      omega
    have := ih'.cons h1 hnot
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact this
lemma oz2_isPathFT_mono {Q Q' : PGraph V} (hadj : ∀ u v, Q.adj u v → Q'.adj u v)
    (hv : Q.verts ⊆ Q'.verts) {l : List V} {x y : V} (h : Q.IsPathFT l x y) :
    Q'.IsPathFT l x y :=
  ⟨⟨h.1.1, h.1.2.1.imp (fun _ _ hab => hadj _ _ hab), h.1.2.2.1, fun z hz => hv (h.1.2.2.2 z hz)⟩,
    h.2.1, h.2.2⟩
lemma oz2_isChain_of {R S : V → V → Prop} {l : List V} (hl : l.IsChain R)
    (h : ∀ a b, a ∈ l → b ∈ l → R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => exact List.isChain_singleton x
    | cons y t' =>
      rw [List.isChain_cons_cons] at hl ⊢
      exact ⟨h x y (by simp) (by simp) hl.1, ih hl.2 (fun a b ha hb =>
        h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))⟩
lemma oz2_second {z e : V} {L : List V} (hnd : (z :: L).Nodup) (h : UsesEdge (z :: L) z e) :
    L.head? = some e := by
  have hzL : z ∉ L := (List.nodup_cons.1 hnd).1
  rcases h with ⟨s, t, hst⟩ | ⟨s, t, hst⟩
  · cases s with
    | nil =>
      have : z :: e :: t = z :: L := by simpa using hst
      rw [← (List.cons.inj this).2]; rfl
    | cons c s =>
      have : c :: (s ++ z :: e :: t) = z :: L := by simpa using hst
      have hL := (List.cons.inj this).2
      exact absurd (by rw [← hL]; simp) hzL
  · cases s with
    | nil =>
      have : e :: z :: t = z :: L := by simpa using hst
      have hL := (List.cons.inj this).2
      exact absurd (by rw [← hL]; simp) hzL
    | cons c s =>
      have : c :: (s ++ e :: z :: t) = z :: L := by simpa using hst
      have hL := (List.cons.inj this).2
      exact absurd (by rw [← hL]; simp) hzL
variable {P}
lemma oz2_period {u0 v0 : V} (h0 : P.adj u0 v0) : ∃ p, 0 < p ∧
    (∀ n, P.dartSeq u0 v0 (n + p) = P.dartSeq u0 v0 n) ∧
    ∀ r₁ r₂, r₁ < r₂ → r₂ < r₁ + p → P.dartSeq u0 v0 r₁ ≠ P.dartSeq u0 v0 r₂ := by
  have hex := P.exists_period h0
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun n => ?_, fun r₁ r₂ h12 h2 e => ?_⟩
  · rw [Nat.add_comm, P.dartSeq_add, (Nat.find_spec hex).2]
  · have := P.dartSeq_cancel h0 h12.le e
    exact Nat.find_min hex (show r₂ - r₁ < Nat.find hex by omega) ⟨by omega, this⟩
lemma oz2_faceSeq_mul {u0 v0 : V} {p : ℕ} (hper : ∀ n, P.dartSeq u0 v0 (n + p) = P.dartSeq u0 v0 n)
    (n q : ℕ) : P.faceSeq u0 v0 (n + q * p) = P.faceSeq u0 v0 n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (congrArg Prod.fst (hper (n + q * p))).trans ih
lemma oz2_first_occ {u0 v0 : V} {p : ℕ} (hp0 : 0 < p)
    (hper : ∀ n, P.dartSeq u0 v0 (n + p) = P.dartSeq u0 v0 n) (i : ℕ) {Z : V → Prop}
    (hZ : ∃ n, Z (P.faceSeq u0 v0 n)) :
    ∃ s, i ≤ s ∧ s < i + p ∧ Z (P.faceSeq u0 v0 s) ∧
      ∀ r, i ≤ r → r < s → ¬ Z (P.faceSeq u0 v0 r) := by
  obtain ⟨n, hn⟩ := hZ
  have hex : ∃ s, i ≤ s ∧ Z (P.faceSeq u0 v0 s) :=
    ⟨n + i * p, le_trans (Nat.le_mul_of_pos_right i hp0) (Nat.le_add_left _ _),
      by rw [oz2_faceSeq_mul hper]; exact hn⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
    fun r h1 h2 hr => Nat.find_min hex h2 ⟨h1, hr⟩⟩
  by_contra hlt
  have hge : i ≤ Nat.find hex - p := by omega
  have e : P.faceSeq u0 v0 (Nat.find hex - p) = P.faceSeq u0 v0 (Nat.find hex) := by
    have := congrArg Prod.fst (hper (Nat.find hex - p))
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  exact Nat.find_min hex (show Nat.find hex - p < Nat.find hex by omega)
    ⟨hge, by rw [e]; exact (Nat.find_spec hex).2⟩
variable (P)
theorem oz2_insert_seg {u0 v0 : V} (h0 : P.adj u0 v0) {i t : ℕ} (hit : i < t)
    (hne : P.faceSeq u0 v0 i ≠ P.faceSeq u0 v0 t)
    (hdinj : ∀ r₁ r₂, i ≤ r₁ → r₁ < t → i ≤ r₂ → r₂ < t →
      P.dartSeq u0 v0 r₁ = P.dartSeq u0 v0 r₂ → r₁ = r₂)
    (hnot : ∀ r, i ≤ r → r < t →
      ¬ ((P.faceSeq u0 v0 r = P.faceSeq u0 v0 t ∧ P.faceSeq u0 v0 (r + 1) = P.faceSeq u0 v0 i) ∨
        (P.faceSeq u0 v0 r = P.faceSeq u0 v0 i ∧ P.faceSeq u0 v0 (r + 1) = P.faceSeq u0 v0 t))) :
    ∃ G : PGraph V, G.verts = P.verts ∧
      (∀ u v, G.adj u v ↔ P.adj u v ∨ (u = P.faceSeq u0 v0 t ∧ v = P.faceSeq u0 v0 i) ∨
        (u = P.faceSeq u0 v0 i ∧ v = P.faceSeq u0 v0 t)) ∧
      ∀ r, r < t - i → G.dartSeq (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 i) (r + 1) =
        P.dartSeq u0 v0 (i + r) := by
  set f := P.faceSeq u0 v0 with hf
  set a := f t with ha_def
  set b := f i with hb_def
  set P' := P.deleteEdge a b with hP'
  have hP'adj : ∀ u v, P'.adj u v ↔ P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) :=
    fun _ _ => Iff.rfl
  have hP'rot : P'.rot = P.subRot (fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :=
    rfl
  have hF1 : ∀ r, i ≤ r → r < t → P'.adj (f r) (f (r + 1)) := by
    intro r h1 h2
    rw [hP'adj]
    exact ⟨P.adj_faceSeq h0 r, hnot r h1 h2⟩
  have hF2 : ∀ r, i ≤ r → r + 2 ≤ t → P'.rot (f (r + 1)) (f r) = f (r + 2) := by
    intro r h1 h2
    rw [hP'rot, oz2_subRot_eq_rot]
    · exact P.rot_faceSeq u0 v0 r
    · rw [P.rot_faceSeq u0 v0 r]; exact hF1 (r + 1) (by omega) (by omega)
  have hF3 : ∀ n, i + n < t → P'.dartSeq (f i) (f (i + 1)) n = P.dartSeq u0 v0 (i + n) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [P'.dartSeq_succ, ih (by omega)]
      show (f (i + n + 1), P'.rot (f (i + n + 1)) (f (i + n))) =
        (f (i + (n + 1)), f (i + (n + 1) + 1))
      rw [hF2 (i + n) (by omega) (by omega)]
      rfl
  set a' := f (t - 1) with ha'
  have hP'aa' : P'.adj a a' := by
    have := hF1 (t - 1) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    exact P'.adj_symm this
  have hP'bi : P'.adj b (f (i + 1)) := hF1 i le_rfl hit
  set b' := P'.rotInv b (f (i + 1)) with hb'
  have hP'bb' : P'.adj b b' := P'.rotInv_adj hP'bi
  have hrotb : P'.rot b b' = f (i + 1) := P'.rot_rotInv hP'bi
  have hnadj : ¬ P'.adj a b := fun h => ((hP'adj a b).1 h).2 (Or.inl ⟨rfl, rfl⟩)
  have hab : a ≠ b := fun e => hne e.symm
  have hab' : a ≠ b' := by
    intro e; rw [← e] at hP'bb'; exact hnadj (P'.adj_symm hP'bb')
  have hface : P'.DartOnFace a' a b' b := by
    have h1 : P'.DartOnFace b' b a' a := by
      refine ⟨1 + (t - 1 - i), ?_⟩
      rw [P'.dartSeq_add]
      show P'.dartSeq b (P'.rot b b') (t - 1 - i) = (a', a)
      rw [hrotb, hF3 (t - 1 - i) (by omega)]
      show (f (i + (t - 1 - i)), f (i + (t - 1 - i) + 1)) = (f (t - 1), f t)
      rw [show i + (t - 1 - i) = t - 1 by omega, show t - 1 + 1 = t by omega]
    exact P'.dartOnFace_symm (P'.adj_symm hP'bb') h1
  refine ⟨P'.oz2Ins a b a' b' hab hnadj hP'aa' hP'bb' hface, rfl, ?_, ?_⟩
  · intro u v
    show P'.insAdj a b u v ↔ _
    unfold insAdj
    rw [hP'adj]
    constructor
    · rintro (⟨h, -⟩ | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro h
      by_cases hE : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rcases hE with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · rcases h with h | h | h
        · exact Or.inl ⟨h, hE⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  · intro r hr
    induction r with
    | zero =>
      show (b, P'.insRot a b a' b' b a) = P.dartSeq u0 v0 (i + 0)
      rw [insRot_b_a hab hab', hrotb]
      rfl
    | succ r ih =>
      rw [dartSeq_succ, ih (by omega)]
      show (f (i + r + 1), P'.insRot a b a' b' (f (i + r + 1)) (f (i + r))) =
        P.dartSeq u0 v0 (i + (r + 1))
      have hr1 : ¬ (f (i + r) = a' ∧ f (i + r + 1) = a) := by
        rintro ⟨e1, e2⟩
        have e : P.dartSeq u0 v0 (i + r) = P.dartSeq u0 v0 (t - 1) := by
          show (f (i + r), f (i + r + 1)) = (f (t - 1), f (t - 1 + 1))
          rw [e1, e2, show t - 1 + 1 = t by omega]
        have := hdinj _ _ (by omega) (by omega) (by omega) (by omega) e
        omega
      have hr2 : ¬ (f (i + r) = b' ∧ f (i + r + 1) = b) := by
        rintro ⟨e1, e2⟩
        have h3 := hF2 (i + r) (by omega) (by omega)
        rw [e1, e2, hrotb] at h3
        have e : P.dartSeq u0 v0 (i + r + 1) = P.dartSeq u0 v0 i := by
          show (f (i + r + 1), f (i + r + 1 + 1)) = (f i, f (i + 1))
          rw [e2, show i + r + 1 + 1 = i + r + 2 by omega, ← h3]
        have := hdinj _ _ (by omega) (by omega) le_rfl hit e
        omega
      rw [insRot_old hab hnadj (hF1 (i + r) (by omega) (by omega)) hr1 hr2,
        hF2 (i + r) (by omega) (by omega)]
      rfl
theorem oz2_core (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {G : PGraph V} (hv : G.verts = P.verts) {z e τ : V}
    (hadj : ∀ u v, G.adj u v ↔ P.adj u v ∨ (u = z ∧ v = e) ∨ (u = e ∧ v = z))
    {c₀ c₁ : V} (hc : G.adj c₀ c₁)
    (hze : G.DartOnFace c₀ c₁ z e ∨ G.DartOnFace c₀ c₁ e z)
    {X : Set V} (hX : ∀ w ∈ X, G.OnFace c₀ c₁ w) (hτf : G.OnFace c₀ c₁ τ) (hzτ : z ≠ τ)
    {l₀ : List V} (hl₀ : G.IsPathFT l₀ z τ) (hl₀e : UsesEdge l₀ z e) :
    ∃ L, P.IsPathFT L e τ ∧ z ∉ L ∧ P.IsTutte (insert z L.toFinset) ∧
      P.Controls (insert z L.toFinset) X := by
  have hzf : G.OnFace c₀ c₁ z := by
    rcases hze with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, congrArg Prod.fst hn⟩
    · exact ⟨n + 1, congrArg Prod.snd hn⟩
  have hτ : τ ∈ G.verts := hl₀.last_mem_verts
  have hab : ∃ a b, G.DartOnFace c₀ c₁ a b ∧ UsesEdge l₀ a b ∧
      ∀ l : List V, UsesEdge l a b → UsesEdge l z e := by
    rcases hze with h | h
    · exact ⟨z, e, h, hl₀e, fun _ h => h⟩
    · exact ⟨e, z, h, hl₀e.symm, fun _ h => h.symm⟩
  obtain ⟨a, b, hdab, hlab, hconv⟩ := hab
  have hcard : G.verts.card ≤ P.verts.card := by rw [hv]
  obtain ⟨T, hT, hTab, hTt, hTc⟩ := hI G hcard hc hzf hτ hτf hzτ hdab ⟨l₀, hl₀, hlab⟩
  obtain ⟨L, rfl⟩ : ∃ L, T = z :: L := List.head?_eq_some_iff.1 hT.2.1
  have hnd := hT.1.nodup
  have hzL : z ∉ L := (List.nodup_cons.1 hnd).1
  have hLe : L.head? = some e := oz2_second hnd (hconv _ hTab)
  have hLne : L ≠ [] := by rintro rfl; simp at hLe
  have hLG : G.IsPathFT L e τ := by
    refine ⟨hT.1.subseg (List.suffix_cons z L).isInfix hLne, hLe, ?_⟩
    have := hT.2.2
    obtain ⟨c, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
    rw [List.getLast?_cons_cons] at this
    exact this
  have hLP : P.IsPathFT L e τ := by
    refine ⟨⟨hLG.1.1, oz2_isChain_of hLG.1.2.1 ?_, hLG.1.2.2.1,
      fun w hw => hv ▸ hLG.1.2.2.2 w hw⟩, hLG.2.1, hLG.2.2⟩
    intro u v hu hv' huv
    rcases (hadj u v).1 huv with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (h ▸ hu) hzL
    · exact absurd (h ▸ hv') hzL
  rw [List.toFinset_cons] at hTt hTc
  have hadjS : ∀ u v, u ∉ insert z L.toFinset → (P.adj u v ↔ G.adj u v) := by
    intro u v hu
    rw [hadj]
    have huz : u ≠ z := fun h => hu (h ▸ Finset.mem_insert_self _ _)
    have hue : u ≠ e := fun h =>
      hu (Finset.mem_insert_of_mem (List.mem_toFinset.2 (h ▸ hLG.first_mem)))
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h huz
      · exact absurd h hue
  exact ⟨L, hLP, hzL, oz2_tutte_congr hv hadjS hTt,
    oz2_controls_congr hv hadjS (hTc.mono fun w hw => hX w hw)⟩
theorem oz2_IIa (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  have hinj : ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → f s = f t → s = t := hseg
  obtain ⟨G, hGv, hGadj, hGd⟩ := P.oz2_insert_seg h0 (i := i) (t := j) (by omega)
    (fun e => by have := hinj i j le_rfl (by omega) (by omega) le_rfl e; omega)
    (fun r₁ r₂ h1 h2 h3 h4 e => hinj r₁ r₂ h1 (by omega) h3 (by omega) (congrArg Prod.fst e))
    (fun r h1 h2 => by
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · have := hinj r j h1 (by omega) (by omega) le_rfl e1; omega
      · have := hinj r i h1 (by omega) le_rfl (by omega) e1
        have := hinj (r + 1) j (by omega) (by omega) (by omega) le_rfl e2
        omega)
  have hGadj' : ∀ u v, G.adj u v ↔ P.adj u v ∨ (u = f i ∧ v = f j) ∨ (u = f j ∧ v = f i) :=
    fun u v => (hGadj u v).trans (by tauto)
  have hc : G.adj (f j) (f i) := (hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hX : ∀ w ∈ P.faceSeg u0 v0 i j, G.OnFace (f j) (f i) w := by
    rintro w ⟨r, h1, h2, rfl⟩
    rcases Nat.lt_or_ge r j with hr | hr
    · refine ⟨r - i + 1, ?_⟩
      show (G.dartSeq (f j) (f i) (r - i + 1)).1 = f r
      rw [hGd (r - i) (by omega), show i + (r - i) = r by omega]
      rfl
    · exact ⟨0, by rw [show r = j by omega]; rfl⟩
  have hsegP : P.IsPathFT (oz2Seg f k (j - k)) (f k) (f j) := by
    have := oz2Seg_isPathFT (Q := P) f k (j - k) (fun r _ _ => P.adj_faceSeq h0 r)
      (fun s t h1 h2 h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e)
      (P.adj_mem (P.adj_faceSeq h0 k))
    rwa [show k + (j - k) = j by omega] at this
  have hrev := (oz2_isPathFT_mono (fun u v h => (hGadj u v).2 (Or.inl h))
    (by rw [hGv]) hsegP).reverse
  have hnot : f i ∉ (oz2Seg f k (j - k)).reverse := by
    rw [List.mem_reverse, oz2Seg_mem]
    rintro ⟨r, h1, h2, e⟩
    have := hinj r i (by omega) (by omega) le_rfl (by omega) e
    omega
  have hl₀ := hrev.cons ((hGadj _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnot
  have hl₀e : UsesEdge (f i :: (oz2Seg f k (j - k)).reverse) (f i) (f j) :=
    usesEdge_append_of_getLast_head (l₁ := [f i]) rfl hrev.2.1
  have hzτ : f i ≠ f k := fun e => by
    have := hinj i k le_rfl (by omega) (by omega) (by omega) e; omega
  obtain ⟨L, hL, hzL, hLt, hLc⟩ := P.oz2_core hI hGv hGadj' hc (Or.inr ⟨0, rfl⟩) hX
    (hX _ ⟨k, hik.le, hkj.le, rfl⟩) hzτ hl₀ hl₀e
  refine ⟨L.reverse, hL.reverse, by simpa using hzL, ?_, ?_⟩
  · rwa [List.toFinset_reverse]
  · rwa [List.toFinset_reverse]
variable {P}
theorem oz2_noCross {u0 v0 : V} (h0 : P.adj u0 v0) {a b k o : ℕ} (hak : a < k) (hkb : k < b)
    (hseg : P.SegInj u0 v0 a b)
    (hso : ∀ t, a ≤ t → t ≤ b → P.faceSeq u0 v0 t ≠ P.faceSeq u0 v0 o)
    {p q : List V} (hp : P.IsPathFT p (P.faceSeq u0 v0 o) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 b)) : ∃ z, z ∈ p ∧ z ∈ q := by
  classical
  by_contra hdisj
  push_neg at hdisj
  set c := P.faceSeq u0 v0 with hcdef
  have hinj : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → c x = c y → x = y := hseg
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq h0
  obtain ⟨Wq, hWq, hWqs⟩ := P.exists_walk_of_isPathFT hq
  obtain ⟨Wp, -, hWps⟩ := P.exists_walk_of_isPathFT hp
  have hjl : a + (b - a) = b := by omega
  let WA : P.toSG.Walk (c a) (c b) := (P.seqWalk c hcadj a (b - a)).copy rfl (congrArg c hjl)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj a (b - a) (fun x y hx hy e => by
      have := hinj (a + x) (a + y) (by omega) (by omega) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, a ≤ t ∧ t < b ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ Wq.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ Wq.edges
      · exact Wq.adj_of_mem_edges hA
      · exact WA.adj_of_mem_edges (by tauto))
    (fun v => by convert P.even_xor Wq WA hWq.isTrail hWA.isTrail v)
  set σ := s u0 v0 with hσdef
  have hσ : ∀ m, s (c m) (c (m + 1)) = σ := fun m => side_dartSeq hface h0 m
  have hfree : ∀ x, x ∉ q → x ∉ WA.support → ∀ y, ¬ E x y := by
    intro x hxq hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ Wq.edges
    · exact hxq (hWqs ▸ Wq.fst_mem_support_of_mem_edges hA)
    · exact hxA (WA.fst_mem_support_of_mem_edges (show s(x, y) ∈ WA.edges by tauto))
  have hcjq : c a ∈ q := hWqs ▸ Wq.start_mem_support
  have hclq : c b ∈ q := hWqs ▸ Wq.end_mem_support
  have hmid : ∀ t, a < t → t < b → c t ∉ q → ∀ y,
      (E (c t) y ↔ y = c (t - 1) ∨ y = c (t + 1)) := by
    intro t h1 h2 hq' y
    have hnq : s(c t, y) ∉ Wq.edges := fun hm => hq' (hWqs ▸ Wq.fst_mem_support_of_mem_edges hm)
    simp only [E, hnq, false_iff, not_not, edgeA]
    constructor
    · rintro ⟨m, hm1, hm2, hm⟩
      rcases Sym2.eq_iff.1 hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := hinj t m (by omega) (by omega) (by omega) (by omega) e1
        subst this; exact Or.inr e2
      · have := hinj t (m + 1) (by omega) (by omega) (by omega) (by omega) e1
        subst this; exact Or.inl (by rw [e2]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨t - 1, by omega, by omega, by
          rw [show t - 1 + 1 = t by omega, Sym2.eq_swap]⟩
      · exact ⟨t, by omega, by omega, rfl⟩
  have claim : ∀ (L : List V) (x : V), (x :: L).IsChain P.adj → (∀ z ∈ x :: L, z ∉ q) →
      x ∉ WA.support → (∀ y, P.adj x y → s x y = σ) →
      (∃ z ∈ x :: L, ∃ t, a < t ∧ t < b ∧ z = c t) → False := by
    intro L
    induction L with
    | nil =>
      intro x _ _ hxA _ hz
      obtain ⟨z, hz, t, h1, h2, rfl⟩ := hz
      rw [List.mem_singleton] at hz
      subst hz
      exact hxA ((memA _).2 ⟨t, by omega, by omega, rfl⟩)
    | cons y L ih =>
      intro x hch hnq hxA hxs hz
      have hxy : P.adj x y := (List.isChain_cons_cons.1 hch).1
      have hyx : s y x = σ := by
        rw [side_symm_of_not hflip hxy (hfree x (hnq x (by simp)) hxA y)]; exact hxs y hxy
      have hyq : y ∉ q := hnq y (by simp)
      by_cases hyo : ∃ t, a < t ∧ t < b ∧ y = c t
      · obtain ⟨t, h1, h2, rfl⟩ := hyo
        have ht1 : P.adj (c t) (c (t - 1)) := by
          have := hcadj (t - 1); rw [show t - 1 + 1 = t by omega] at this; exact P.adj_symm this
        have hrot : P.rot (c t) (c (t - 1)) = c (t + 1) := by
          have := P.rot_faceSeq u0 v0 (t - 1)
          rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at this
          exact this
        have hxne : x ≠ c (t + 1) := by
          rintro rfl; exact hxA ((memA _).2 ⟨t + 1, by omega, by omega, rfl⟩)
        have := side_two hface hflip ht1 (P.adj_symm hxy)
          (fun w _ => hmid t h1 h2 hyq w) hrot hxne
        rw [hyx, hσ t] at this
        cases σ <;> simp at this
      · have hyA : y ∉ WA.support := by
          intro hyA
          obtain ⟨t, h1, h2, rfl⟩ := (memA _).1 hyA
          rcases Nat.lt_or_ge a t with h1' | h1'
          · rcases Nat.lt_or_ge t b with h2' | h2'
            · exact hyo ⟨t, h1', h2', rfl⟩
            · exact hyq (by rw [show t = b by omega]; exact hclq)
          · exact hyq (by rw [show t = a by omega]; exact hcjq)
        refine ih y (List.isChain_cons_cons.1 hch).2 (fun z hz => hnq z (by simp [hz])) hyA
          (fun z hz => by
            rw [side_const hface hflip (P.adj_symm hxy) hz (fun w _ => hfree y hyq hyA w)]
            exact hyx) ?_
        obtain ⟨z, hz, hzo⟩ := hz
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨t, h1, h2, rfl⟩ := hzo
          exact absurd ((memA _).2 ⟨t, by omega, by omega, rfl⟩) hxA
        · exact ⟨z, hz, hzo⟩
  obtain ⟨⟨hne, hch, -, -⟩, hh, -⟩ := hp
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  have hxq : ∀ z ∈ x :: L, z ∉ q := fun z hz hzq => hdisj z hz hzq
  have hxA : x ∉ WA.support := by
    intro hm
    obtain ⟨t, h1, h2, e⟩ := (memA _).1 hm
    rw [hh] at e
    exact hso t h1 h2 e.symm
  have hxs : ∀ y, P.adj x y → s x y = σ := by
    intro y hy
    rw [hh] at hy ⊢
    rw [side_const hface hflip (hcadj o) hy
      (fun w _ => hfree _ (hh ▸ hxq _ (by simp)) (hh ▸ hxA) w)]
    exact hσ o
  refine claim L x hch hxq hxA hxs ⟨c k, ?_, k, hak, hkb, rfl⟩
  rw [← hWps]; exact Wp.end_mem_support
lemma oz2_merged_around (D : P.SubData) {u0 v0 w z : V} (h0 : P.adj u0 v0)
    (hw : P.Merged D u0 v0 w z) (hz : ∀ m, ¬ D.K z m) {n : V} (hn : P.adj z n) :
    P.Merged D u0 v0 z n := by
  have hwz := P.merged_adj D h0 hw
  have key : ∀ m, P.Merged D u0 v0 z ((P.rot z)^[m] (P.rot z w)) := by
    intro m
    induction m with
    | zero => exact Merged.step hw
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Merged.step (Merged.cross ih (hz _))
  obtain ⟨m, hm⟩ := P.rot_orbit (P.rot_adj (P.adj_symm hwz)) hn
  rw [← hm]; exact key m
lemma oz2_merged_of_dartOnFace (D : P.SubData) {u0 v0 a b : V} (h : P.DartOnFace u0 v0 a b) :
    P.Merged D u0 v0 a b := by
  obtain ⟨n, hn⟩ := h
  have := P.merged_dartSeq D u0 v0 n
  rw [hn] at this; exact this
lemma oz2_reach_on_path {l : List V} {x y w : V} (h : P.IsPathFT l x y) (hw : w ∈ l)
    {A : Set V} (hA : ∀ z ∈ l, z ∈ A) : P.ReachIn A x w := by
  obtain ⟨l₁, l₂, rfl, h1, -⟩ := h.exists_split hw
  exact h1.reachIn (fun z hz => hA z (by
    rcases List.mem_append.1 hz with hz | hz
    · exact List.mem_append_left _ hz
    · rw [List.mem_singleton.1 hz]; simp))
variable (P)
lemma oz2_plus {u0 v0 : V} (h0 : P.adj u0 v0) {p : ℕ}
    (hpinj : ∀ r₁ r₂, r₁ < r₂ → r₂ < r₁ + p → P.dartSeq u0 v0 r₁ ≠ P.dartSeq u0 v0 r₂)
    {i t : ℕ} (hit : i < t) (htp : t < i + p) (hne : P.faceSeq u0 v0 i ≠ P.faceSeq u0 v0 t)
    (hmin : ∀ r, i ≤ r → r < t → P.faceSeq u0 v0 r ≠ P.faceSeq u0 v0 t) :
    ∃ G : PGraph V, ∃ c₀ c₁ : V, G.verts = P.verts ∧
      (∀ u v, G.adj u v ↔ P.adj u v ∨ (u = P.faceSeq u0 v0 t ∧ v = P.faceSeq u0 v0 i) ∨
        (u = P.faceSeq u0 v0 i ∧ v = P.faceSeq u0 v0 t)) ∧ G.adj c₀ c₁ ∧
      (G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 i) ∨
        G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 t)) ∧
      ∀ r, i ≤ r → r < t → G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 r) (P.faceSeq u0 v0 (r + 1)) := by
  set f := P.faceSeq u0 v0 with hf
  by_cases hlast : f (t - 1) = f i
  · have hit' : P.adj (f i) (f t) := by
      have := P.adj_faceSeq h0 (t - 1)
      rw [show t - 1 + 1 = t by omega] at this
      rw [← hlast]; exact this
    refine ⟨P, u0, v0, rfl, fun u v => ⟨Or.inl, ?_⟩, h0, Or.inr ⟨t - 1, ?_⟩,
      fun r _ _ => ⟨r, rfl⟩⟩
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact P.adj_symm hit'
      · exact hit'
    · show (f (t - 1), f (t - 1 + 1)) = (f i, f t)
      rw [hlast, show t - 1 + 1 = t by omega]
  · obtain ⟨G, hGv, hGadj, hGd⟩ := P.oz2_insert_seg h0 (i := i) (t := t) hit hne
      (fun r₁ r₂ h1 h2 h3 h4 e => by
        by_contra hne'
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · exact hpinj r₁ r₂ h (by omega) e
        · exact hpinj r₂ r₁ h (by omega) e.symm)
      (fun r h1 h2 => by
        rintro (⟨e1, -⟩ | ⟨e1, e2⟩)
        · exact hmin r h1 h2 e1
        · rcases Nat.lt_or_ge (r + 1) t with h3 | h3
          · exact hmin (r + 1) (by omega) h3 e2
          · exact hlast (by rw [show t - 1 = r by omega]; exact e1))
    refine ⟨G, f t, f i, hGv, hGadj, (hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      Or.inl ⟨0, rfl⟩, fun r h1 h2 => ⟨r - i + 1, ?_⟩⟩
    rw [hGd (r - i) (by omega), show i + (r - i) = r by omega]
    rfl
theorem oz2_IIb_eq (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz : P.OnFace u0 v0 z) (hzQ : z ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z ∉ l ∧
      P.IsTutte (insert z l.toFinset) ∧
      P.Controls (insert z l.toFinset) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  have hinj : ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → f s = f t → s = t := hseg
  obtain ⟨p, hp0, hper, hpinj⟩ := oz2_period h0
  obtain ⟨t, hit, htp, hzt, hmin⟩ := oz2_first_occ hp0 hper i (Z := fun w => w = z) hz
  have hzt' : f t = z := hzt
  have hjt : j < t := by
    by_contra h; exact hzQ ⟨t, hit, by omega, hzt'⟩
  have hzi : f i ≠ z := fun e => hzQ ⟨i, le_rfl, hij.le, e⟩
  obtain ⟨G, c₀, c₁, hGv, hGadj, hc, hze, hd⟩ := P.oz2_plus h0 hpinj (i := i) (t := t)
    (by omega) htp (fun e => hzi (e.trans hzt')) (fun r h1 h2 e => hmin r h1 h2 (e.trans hzt'))
  rw [← hf] at hGadj hze hd
  rw [hzt'] at hGadj hze
  have hsegP : P.IsPathFT (oz2Seg f i (j - i)) (f i) (f j) := by
    have := oz2Seg_isPathFT (Q := P) f i (j - i) (fun r _ _ => P.adj_faceSeq h0 r)
      (fun s t h1 h2 h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e)
      (P.adj_mem (P.adj_faceSeq h0 i))
    rwa [show i + (j - i) = j by omega] at this
  have hsegG := oz2_isPathFT_mono (fun u v h => (hGadj u v).2 (Or.inl h)) (by rw [hGv]) hsegP
  have hnot : z ∉ oz2Seg f i (j - i) := by
    rw [oz2Seg_mem]
    rintro ⟨r, h1, h2, e⟩
    exact hzQ ⟨r, h1, by omega, e⟩
  have hl₀ := hsegG.cons ((hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnot
  have hl₀e : UsesEdge (z :: oz2Seg f i (j - i)) z (f i) :=
    usesEdge_append_of_getLast_head (l₁ := [z]) rfl (oz2Seg_head f i (j - i))
  have hX : ∀ w ∈ P.faceSeg u0 v0 i j, G.OnFace c₀ c₁ w := by
    rintro w ⟨r, h1, h2, rfl⟩
    obtain ⟨n, hn⟩ := hd r h1 (by omega)
    exact ⟨n, congrArg Prod.fst hn⟩
  have hzj : z ≠ f j := fun e => hzQ ⟨j, hij.le, le_rfl, e.symm⟩
  exact P.oz2_core hI hGv hGadj hc hze hX (hX _ ⟨j, hij.le, le_rfl, rfl⟩) hzj hl₀ hl₀e
lemma oz2_nbr_of_reach {Q : PGraph V} {A : Set V} {x n : V} (h : Q.ReachIn A x n) (hne : x ≠ n) :
    ∃ w, Q.adj n w := by
  unfold ReachIn at h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, -, hc⟩
  · exact absurd rfl hne
  · exact ⟨c, Q.adj_symm hc.1⟩
theorem oz2_IIb_core (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j o : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (ho : P.faceSeq u0 v0 o = z₂) (hne : z₁ ≠ z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j)
    {G : PGraph V} {c₀ c₁ : V} (hGv : G.verts = P.verts)
    (hGadj : ∀ u v, G.adj u v ↔ P.adj u v ∨ (u = z₁ ∧ v = P.faceSeq u0 v0 i) ∨
      (u = P.faceSeq u0 v0 i ∧ v = z₁))
    (hc : G.adj c₀ c₁)
    (hze : G.DartOnFace c₀ c₁ z₁ (P.faceSeq u0 v0 i) ∨
      G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 i) z₁)
    (hQd : ∀ r, i ≤ r → r < j →
      G.DartOnFace c₀ c₁ (P.faceSeq u0 v0 r) (P.faceSeq u0 v0 (r + 1)))
    (hz₂d : ∃ w, G.DartOnFace c₀ c₁ w z₂) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  have hinj : ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → f s = f t → s = t := hseg
  have hQz₁ : ∀ r, i ≤ r → r ≤ j → f r ≠ z₁ := fun r h1 h2 e => hz₁Q ⟨r, h1, h2, e⟩
  have hQz₂ : ∀ r, i ≤ r → r ≤ j → f r ≠ z₂ := fun r h1 h2 e => hz₂Q ⟨r, h1, h2, e⟩
  let D : G.SubData :=
    { W := G.verts \ {z₂}
      K := fun u v => G.adj u v ∧ u ≠ z₂ ∧ v ≠ z₂
      K_symm := fun ⟨h, hu, hv⟩ => ⟨G.adj_symm h, hv, hu⟩
      K_adj := fun h => h.1
      K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨G.adj_mem h, by simpa using hu⟩
      W_sub := Finset.sdiff_subset }
  set G' := G.restrict D with hG'
  have hG'adj : ∀ u v, G'.adj u v ↔ G.adj u v ∧ u ≠ z₂ ∧ v ≠ z₂ := fun _ _ => Iff.rfl
  have hG'v : G'.verts = P.verts \ {z₂} := by rw [← hGv]; rfl
  have hPG : ∀ u v, P.adj u v → G.adj u v := fun u v h => (hGadj u v).2 (Or.inl h)
  have hmemW : ∀ w, w ∈ P.verts → w ≠ z₂ → w ∈ D.W := fun w h1 h2 => by
    show w ∈ G.verts \ {z₂}
    rw [hGv]; simp [h1, h2]
  have hQadj : ∀ r, i ≤ r → r < j → G'.adj (f r) (f (r + 1)) := fun r h1 h2 =>
    ⟨hPG _ _ (P.adj_faceSeq h0 r), hQz₂ r h1 (by omega), hQz₂ (r + 1) (by omega) (by omega)⟩
  have hfiW : f i ∈ D.W := hmemW _ (P.adj_mem (P.adj_faceSeq h0 i)) (hQz₂ i le_rfl hij.le)
  have hQpath : ∀ r, i ≤ r → r ≤ j → G'.IsPathFT (oz2Seg f i (r - i)) (f i) (f r) := by
    intro r h1 h2
    have := oz2Seg_isPathFT (Q := G') f i (r - i) (fun m hm1 hm2 => hQadj m hm1 (by omega))
      (fun s t h1' h2' h3 h4 e => hinj s t (by omega) (by omega) (by omega) (by omega) e) hfiW
    rwa [show i + (r - i) = r by omega] at this
  have hK0 : D.K (f i) (f (i + 1)) := hQadj i le_rfl hij
  have hM0 : G.Merged D c₀ c₁ (f i) (f (i + 1)) := oz2_merged_of_dartOnFace D (hQd i le_rfl hij)
  have hGz₁ : G.adj z₁ (f i) := (hGadj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hz₁W : z₁ ∈ D.W := Finset.mem_sdiff.2 ⟨G.adj_mem hGz₁, by simpa using hne⟩
  have hKz : G'.adj z₁ (f i) := ⟨hGz₁, hne, hQz₂ i le_rfl hij.le⟩
  obtain ⟨a, b, hdab, hKab, hab_conv, hreach_a, hz₁ab⟩ : ∃ a b, G.DartOnFace c₀ c₁ a b ∧
      D.K a b ∧ (∀ l : List V, UsesEdge l a b ↔ UsesEdge l z₁ (f i)) ∧
      G'.ReachIn ↑D.W (f i) a ∧ (a = z₁ ∨ b = z₁) := by
    rcases hze with h | h
    · exact ⟨z₁, f i, h, hKz, fun _ => Iff.rfl,
        G'.reachIn_of_adj (G'.adj_symm hKz) hfiW hz₁W, Or.inl rfl⟩
    · exact ⟨f i, z₁, h, G'.adj_symm hKz, fun _ => usesEdge_comm, G'.reachIn_refl _ _,
        Or.inr rfl⟩
  have hdab' : G'.DartOnFace (f i) (f (i + 1)) a b :=
    G.merged_sameFace D hc hK0 hKab hM0 (oz2_merged_of_dartOnFace D hdab) hreach_a
  have hz₁on : G'.OnFace (f i) (f (i + 1)) z₁ := by
    obtain ⟨n, hn⟩ := hdab'
    rcases hz₁ab with rfl | rfl
    · exact ⟨n, congrArg Prod.fst hn⟩
    · exact ⟨n + 1, congrArg Prod.snd hn⟩
  have hnot : z₁ ∉ oz2Seg f i (j - i) := by
    rw [oz2Seg_mem]; rintro ⟨r, h1, h2, e⟩; exact hQz₁ r h1 (by omega) e
  have hl₀ : G'.IsPathFT (z₁ :: oz2Seg f i (j - i)) z₁ (f j) :=
    (hQpath j hij.le le_rfl).cons hKz hnot
  have hl₀e : UsesEdge (z₁ :: oz2Seg f i (j - i)) z₁ (f i) :=
    usesEdge_append_of_getLast_head (l₁ := [z₁]) rfl (oz2Seg_head f i (j - i))
  have hcard : G'.verts.card ≤ P.verts.card := by
    rw [hG'v]; exact Finset.card_le_card Finset.sdiff_subset
  have hz₁j : z₁ ≠ f j := fun e => hQz₁ j hij.le le_rfl e.symm
  have hfjon : G'.OnFace (f i) (f (i + 1)) (f j) := by
    have hj1 : i ≤ j - 1 := by omega
    have hKj : D.K (f (j - 1)) (f j) := by
      have := hQadj (j - 1) hj1 (by omega); rwa [show j - 1 + 1 = j by omega] at this
    have hdj := hQd (j - 1) hj1 (by omega)
    rw [show j - 1 + 1 = j by omega] at hdj
    have hrj : G'.ReachIn ↑D.W (f i) (f (j - 1)) :=
      (hQpath (j - 1) hj1 (by omega)).reachIn (fun w hw => (hQpath (j - 1) hj1 (by omega)).1.2.2.2 w hw)
    obtain ⟨n, hn⟩ := G.merged_sameFace D hc hK0 hKj hM0 (oz2_merged_of_dartOnFace D hdj) hrj
    exact ⟨n + 1, congrArg Prod.snd hn⟩
  obtain ⟨T, hT, hTab, hTt, hTc⟩ := hI G' hcard hK0 hz₁on hl₀.last_mem_verts hfjon hz₁j hdab'
    ⟨_, hl₀, (hab_conv _).2 hl₀e⟩
  obtain ⟨L, rfl⟩ : ∃ L, T = z₁ :: L := List.head?_eq_some_iff.1 hT.2.1
  have hnd := hT.1.nodup
  have hz₁L : z₁ ∉ L := (List.nodup_cons.1 hnd).1
  have hLe : L.head? = some (f i) := oz2_second hnd ((hab_conv _).1 hTab)
  have hLne : L ≠ [] := by rintro rfl; simp at hLe
  have hLG : G'.IsPathFT L (f i) (f j) := by
    refine ⟨hT.1.subseg (List.suffix_cons z₁ L).isInfix hLne, hLe, ?_⟩
    have := hT.2.2
    obtain ⟨c, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
    rw [List.getLast?_cons_cons] at this
    exact this
  have hz₂L : z₂ ∉ L := fun h => by
    have := hLG.mem_verts h
    rw [hG'v] at this
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_singleton_self _)
  have hLP : P.IsPathFT L (f i) (f j) := by
    refine ⟨⟨hLG.1.1, oz2_isChain_of hLG.1.2.1 ?_, hLG.1.2.2.1, fun w hw => ?_⟩, hLG.2.1, hLG.2.2⟩
    · intro u v hu hv huv
      rcases (hGadj u v).1 huv.1 with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (h ▸ hu) hz₁L
      · exact absurd (h ▸ hv) hz₁L
    · have := hLG.1.2.2.2 w hw
      rw [hG'v] at this
      exact (Finset.mem_sdiff.1 this).1
  have hSeq : L.toFinset ∪ {z₁, z₂} = (z₁ :: L).toFinset ∪ {z₂} := by
    ext w
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset]
    tauto
  refine ⟨L, hLP, hz₁L, hz₂L, ?_⟩
  rw [hSeq]
  set S' := (z₁ :: L).toFinset with hS'
  have hfiS : f i ∈ S' := by
    rw [hS', List.toFinset_cons]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hLG.first_mem)
  have hfjS : f j ∈ S' := by
    rw [hS', List.toFinset_cons]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hLG.last_mem)
  have hLS : ∀ w ∈ L, w ∈ S' := fun w hw => by
    rw [hS', List.toFinset_cons]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hw)
  have hadjC : ∀ a b, a ∉ S' ∪ {z₂} → b ∉ ({z₂} : Finset V) → (P.adj a b ↔ G'.adj a b) := by
    intro a b ha hb
    have haz₁ : a ≠ z₁ := fun e => ha (Finset.mem_union_left _ (by
      rw [hS', List.toFinset_cons, e]; exact Finset.mem_insert_self _ _))
    have hafi : a ≠ f i := fun e => ha (Finset.mem_union_left _ (by rw [e]; exact hfiS))
    have haz₂ : a ≠ z₂ := fun e => ha (Finset.mem_union_right _ (by
      rw [e]; exact Finset.mem_singleton_self _))
    have hbz₂ : b ≠ z₂ := fun e => hb (by rw [e]; exact Finset.mem_singleton_self _)
    rw [hG'adj, hGadj]
    constructor
    · intro h; exact ⟨Or.inl h, haz₂, hbz₂⟩
    · rintro ⟨h | ⟨e, -⟩ | ⟨e, -⟩, -, -⟩
      · exact h
      · exact absurd e haz₁
      · exact absurd e hafi
  have hreachT : ∀ w ∈ z₁ :: L, G'.ReachIn ↑D.W (f i) w := by
    intro w hw
    have h1 := oz2_reach_on_path hT hw (A := ↑D.W) (fun z hz => hT.mem_verts hz)
    have h2 := oz2_reach_on_path hT (List.mem_cons_of_mem _ hLG.first_mem) (A := ↑D.W)
      (fun z hz => hT.mem_verts hz)
    exact G'.reachIn_trans (G'.reachIn_symm h2) h1
  have hMz₂ : ∀ n, G.adj z₂ n → G.Merged D c₀ c₁ z₂ n := by
    obtain ⟨w₂, hw₂⟩ := hz₂d
    intro n hn
    exact oz2_merged_around D hc (oz2_merged_of_dartOnFace D hw₂) (fun m hK => hK.2.1 rfl) hn
  have hon : ∀ u, ∀ n ∈ G'.comp S' u, (G'.att S' u).Nonempty → P.adj n z₂ →
      G'.OnFace (f i) (f (i + 1)) n := by
    intro u n hn hatt hnz
    obtain ⟨p, hp⟩ := hatt
    obtain ⟨hpS, w', hw', hw'p⟩ := G'.mem_att.1 hp
    have hsubW : ∀ x ∈ G'.comp S' u, x ∈ D.W := fun x hx =>
      (Finset.mem_sdiff.1 (G'.comp_subset S' u hx)).1
    have h1 : G'.ReachIn ↑D.W n w' :=
      G'.reachIn_mono (fun x hx => hsubW x hx) (G'.reachIn_of_mem_comp hn hw')
    have hpW : p ∈ D.W := hT.mem_verts (List.mem_toFinset.1 hpS)
    have h2 : G'.ReachIn ↑D.W n p := G'.reachIn_trans h1
      (G'.reachIn_of_adj hw'p (hsubW w' hw') hpW)
    have h3 : G'.ReachIn ↑D.W (f i) n :=
      G'.reachIn_trans (hreachT p (List.mem_toFinset.1 hpS)) (G'.reachIn_symm h2)
    have hnS : n ∉ S' := (Finset.mem_sdiff.1 (G'.comp_subset S' u hn)).2
    have hfin : f i ≠ n := fun e => hnS (e ▸ hfiS)
    exact G.merged_onFace D hc hK0 hM0 (hMz₂ n (G.adj_symm (hPG _ _ hnz))) (hsubW n hn)
      (oz2_nbr_of_reach h3 hfin) h3
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨hcomp, hatt⟩ := oz2_comp_att hG'v hadjC u
    have huG' : u ∈ G'.verts \ S' := by
      rw [hG'v]
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hu ⊢
      tauto
    have hsub : P.att (S' ∪ {z₂}) u ⊆ insert z₂ (G'.att S' u) := by
      intro p hp
      by_cases hpz : p = z₂
      · rw [hpz]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hatt p (by simpa using hpz)).1 hp)
    by_cases hz₂A : z₂ ∈ P.att (S' ∪ {z₂}) u
    · have h2 : (G'.att S' u).card ≤ 2 := by
        rcases Finset.eq_empty_or_nonempty (G'.att S' u) with he | hne'
        · rw [he]; simp
        · obtain ⟨-, n, hn, hnz⟩ := P.mem_att.1 hz₂A
          rw [hcomp] at hn
          exact hTc u huG' ⟨n, hn, hon u n hn hne' hnz⟩
      calc (P.att (S' ∪ {z₂}) u).card ≤ (insert z₂ (G'.att S' u)).card :=
            Finset.card_le_card hsub
        _ ≤ (G'.att S' u).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by omega
    · have hsub' : P.att (S' ∪ {z₂}) u ⊆ G'.att S' u := by
        intro p hp
        have hpz : p ≠ z₂ := fun e => hz₂A (e ▸ hp)
        exact (hatt p (by simpa using hpz)).1 hp
      exact (Finset.card_le_card hsub').trans (hTt u huG')
  · rintro u hu ⟨w, hwc, hwX⟩
    obtain ⟨hcomp, hatt⟩ := oz2_comp_att hG'v hadjC u
    have huG' : u ∈ G'.verts \ S' := by
      rw [hG'v]
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hu ⊢
      tauto
    obtain ⟨r, hr1, hr2, rfl⟩ := hwX
    have hwS : f r ∉ S' ∪ {z₂} := (Finset.mem_sdiff.1 (P.comp_subset _ u hwc)).2
    have hri : i < r := by
      rcases Nat.lt_or_ge i r with h | h
      · exact h
      · exfalso; apply hwS; rw [show r = i by omega]; exact Finset.mem_union_left _ hfiS
    have hrj : r < j := by
      rcases Nat.lt_or_ge r j with h | h
      · exact h
      · exfalso; apply hwS; rw [show r = j by omega]; exact Finset.mem_union_left _ hfjS
    have hwcG : f r ∈ G'.comp S' u := hcomp ▸ hwc
    have hwon : G'.OnFace (f i) (f (i + 1)) (f r) := by
      have hM : G.Merged D c₀ c₁ (f (r - 1)) (f r) := by
        have := oz2_merged_of_dartOnFace D (hQd (r - 1) (by omega) (by omega))
        rwa [show r - 1 + 1 = r by omega] at this
      exact G.merged_onFace D hc hK0 hM0 hM
        (hmemW _ (P.adj_mem (P.adj_faceSeq h0 r)) (hQz₂ r hr1 hr2))
        ⟨f (r + 1), hQadj r (by omega) hrj⟩
        ((hQpath r hr1 hr2).reachIn (fun z hz => (hQpath r hr1 hr2).mem_verts hz))
    have h2 := hTc u huG' ⟨f r, hwcG, hwon⟩
    by_cases hz₂A : z₂ ∈ P.att (S' ∪ {z₂}) u
    · exfalso
      obtain ⟨-, n, hn, hnz⟩ := P.mem_att.1 hz₂A
      have hnv : n ∈ P.verts := P.mem_verts_of_mem_comp hn
      obtain ⟨pth, hpth, hpthA⟩ :=
        P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hn hwc) hnv hn
      have hnotS : ∀ z ∈ pth, z ∉ S' ∪ {z₂} := fun z hz =>
        (Finset.mem_sdiff.1 (P.comp_subset _ u (hpthA z hz))).2
      have hz₂p : z₂ ∉ pth := fun h =>
        hnotS z₂ h (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have hp' := hpth.cons (P.adj_symm hnz) hz₂p
      obtain ⟨z, hz1, hz2⟩ := oz2_noCross (p := z₂ :: pth) h0 hri hrj hseg
        (fun t h1 h2 e => hQz₂ t h1 h2 (e.trans ho))
        (show P.IsPathFT (z₂ :: pth) (f o) (f r) by rw [ho]; exact hp') hLP
      rcases List.mem_cons.1 hz1 with rfl | hz1
      · exact hz₂L hz2
      · exact hnotS z hz1 (Finset.mem_union_left _ (hLS z hz2))
    · have hsub' : P.att (S' ∪ {z₂}) u ⊆ G'.att S' u := by
        intro p hp
        have hpz : p ≠ z₂ := fun e => hz₂A (e ▸ hp)
        exact (hatt p (by simpa using hpz)).1 hp
      exact (Finset.card_le_card hsub').trans h2
theorem oz2_IIb_ne (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) (hne : z₁ ≠ z₂)
    {o : ℕ} (hio : i ≤ o) (ho : P.faceSeq u0 v0 o = z₂)
    (hbefore : ∀ r, i ≤ r → r < o → P.faceSeq u0 v0 r ≠ z₁) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) := by
  set f := P.faceSeq u0 v0 with hf
  obtain ⟨p, hp0, hper, hpinj⟩ := oz2_period h0
  have hjo : j < o := by
    by_contra h; exact hz₂Q ⟨o, hio, by omega, ho⟩
  obtain ⟨t, hot, htp', hzt, hmin⟩ := oz2_first_occ hp0 hper (o + 1) (Z := fun w => w = z₁) hz₁
  obtain ⟨r₁, hir₁, hr₁p, hzr₁, -⟩ := oz2_first_occ hp0 hper i (Z := fun w => w = z₁) hz₁
  have hzt' : f t = z₁ := hzt
  have hzr₁' : f r₁ = z₁ := hzr₁
  have hor₁ : o < r₁ := by
    rcases Nat.lt_or_ge r₁ o with h | h
    · exact absurd hzr₁' (hbefore r₁ hir₁ h)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · exfalso; apply hne; rw [← hzr₁', ← h', ho]
      · exact h'
  have htr₁ : t ≤ r₁ := by
    by_contra h
    exact hmin r₁ (by omega) (by omega) hzr₁'
  have hmin' : ∀ r, i ≤ r → r < t → f r ≠ f t := by
    intro r h1 h2 e
    rw [hzt'] at e
    rcases Nat.lt_or_ge r o with h | h
    · exact hbefore r h1 h e
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · apply hne; rw [← e, ← h', ho]
      · exact hmin r (by omega) h2 e
  obtain ⟨G, c₀, c₁, hGv, hGadj, hc, hze, hd⟩ := P.oz2_plus h0 hpinj (i := i) (t := t)
    (by omega) (by omega) (fun e => hz₁Q ⟨i, le_rfl, hij.le, e.trans hzt'⟩) hmin'
  rw [← hf] at hGadj hze hd
  rw [hzt'] at hGadj hze
  exact P.oz2_IIb_core hI h0 hij hseg ho hne hz₁Q hz₂Q hGv hGadj hc hze
    (fun r h1 h2 => hd r h1 (by omega))
    ⟨f (o - 1), by
      have := hd (o - 1) (by omega) (by omega)
      rwa [show o - 1 + 1 = o by omega, ho] at this⟩
theorem oz2_IIb (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) := by
  by_cases hne : z₁ = z₂
  · subst hne
    obtain ⟨L, hL, hzL, ht, hc⟩ := P.oz2_IIb_eq hI h0 hij hseg hz₁ hz₁Q
    have e : L.toFinset ∪ {z₁, z₁} = insert z₁ L.toFinset := by
      ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨L, hL, hzL, hzL, e ▸ ht, e ▸ hc⟩
  · obtain ⟨p, hp0, hper, -⟩ := oz2_period h0
    obtain ⟨o, hio, -, hoZ, hmin⟩ := oz2_first_occ hp0 hper i
      (Z := fun w => w = z₁ ∨ w = z₂) (by obtain ⟨n, hn⟩ := hz₁; exact ⟨n, Or.inl hn⟩)
    rcases hoZ with h1 | h2
    · obtain ⟨l, hl, h₂, h₁, ht, hc⟩ := P.oz2_IIb_ne hI h0 hij hseg hz₂ hz₂Q hz₁Q
        (Ne.symm hne) hio h1 (fun r h1' h2' e => hmin r h1' h2' (Or.inr e))
      have e : l.toFinset ∪ {z₂, z₁} = l.toFinset ∪ {z₁, z₂} := by rw [Finset.pair_comm]
      exact ⟨l, hl, h₁, h₂, e ▸ ht, e ▸ hc⟩
    · exact P.oz2_IIb_ne hI h0 hij hseg hz₁ hz₁Q hz₂Q hne hio h2
        (fun r h1' h2' e => hmin r h1' h2' (Or.inl e))
theorem ozeki_IIa_of_I (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) :=
  P.oz2_IIa hI h0 hik hkj hseg
theorem ozeki_IIb_of_I (hI : ∀ Q : PGraph V, Q.verts.card ≤ P.verts.card → OzekiIProp Q)
    {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  P.oz2_IIb hI h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
end PGraph
end GNW
end

-- === MOD 14: GNW.PlanarThomasYuFacts ===
section
open Classical
namespace GNW
public def CycUses {V : Type*} (l : List V) (a b : V) : Prop :=
  UsesEdge l a b ∨ ∃ x y, l.head? = some x ∧ l.getLast? = some y ∧ s(x, y) = s(a, b)
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma dartSeq_add' (u v : V) (m k : ℕ) :
    P.dartSeq u v (m + k) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc]; show (_, _) = (_, _); rw [ih]
lemma adj_faceSeq' {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.faceSeq u v n) (P.faceSeq u v (n + 1)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)
section FaceCycle
variable {P} {u0 v0 : V} {n : ℕ}
lemma tyf_faceSeq_shift (a t : ℕ) :
    P.faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.faceSeq u0 v0 (a + t) := by
  unfold faceSeq
  rw [P.dartSeq_add' u0 v0 a t]
  rfl
lemma dartSeq_shift' (a t : ℕ) :
    P.dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.dartSeq u0 v0 (a + t) := by
  rw [P.dartSeq_add' u0 v0 a t]
  rfl
variable (hC : P.IsFaceCycle u0 v0 n)
include hC
lemma IsFaceCycle.adj_seq (t : ℕ) : P.adj (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
  P.adj_faceSeq' hC.1 t
lemma IsFaceCycle.three_le : 3 ≤ n := hC.2.1
lemma IsFaceCycle.dartSeq_n_add (t : ℕ) : P.dartSeq u0 v0 (n + t) = P.dartSeq u0 v0 t := by
  rw [P.dartSeq_add', hC.2.2.1]
lemma IsFaceCycle.seq_add_n (t : ℕ) : P.faceSeq u0 v0 (t + n) = P.faceSeq u0 v0 t := by
  unfold faceSeq; rw [Nat.add_comm, hC.dartSeq_n_add]
lemma IsFaceCycle.seq_n : P.faceSeq u0 v0 n = P.faceSeq u0 v0 0 := by
  simpa using hC.seq_add_n 0
lemma IsFaceCycle.seq_mod (t : ℕ) : P.faceSeq u0 v0 (t % n) = P.faceSeq u0 v0 t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hC.seq_add_n, ih]
lemma IsFaceCycle.seq_inj {s t : ℕ} (hs : s < n) (ht : t < n)
    (h : P.faceSeq u0 v0 s = P.faceSeq u0 v0 t) : s = t :=
  hC.2.2.2 s t hs ht h
lemma IsFaceCycle.seq_mem (t : ℕ) : P.faceSeq u0 v0 t ∈ P.verts :=
  P.adj_mem (hC.adj_seq t)
lemma IsFaceCycle.seq_ne {s t : ℕ} (hs : s < n) (ht : t < n) (hst : s ≠ t) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 t := fun h => hst (hC.seq_inj hs ht h)
lemma IsFaceCycle.seq_ne_zero {s : ℕ} (hs0 : 0 < s) (hs : s < n) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 0 := hC.seq_ne hs (by omega) (by omega)
lemma IsFaceCycle.onFace_iff (z : V) : P.OnFace u0 v0 z ↔ ∃ t, t < n ∧ P.faceSeq u0 v0 t = z := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t % n, Nat.mod_lt _ (by have := hC.three_le; omega), hC.seq_mod t⟩
  · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
lemma IsFaceCycle.shift (a : ℕ) :
    P.IsFaceCycle (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n := by
  refine ⟨hC.adj_seq a, hC.three_le, ?_, ?_⟩
  · rw [dartSeq_shift', Nat.add_comm, P.dartSeq_add', hC.2.2.1]
    rfl
  · intro s t hs ht h
    rw [tyf_faceSeq_shift, tyf_faceSeq_shift] at h
    rw [← hC.seq_mod (a + s), ← hC.seq_mod (a + t)] at h
    have hn : 0 < n := by have := hC.three_le; omega
    have := hC.seq_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
    have h1 : (a + s) % n = (a + t) % n := this
    have h2 : s % n = t % n := by
      have := Nat.ModEq.add_left_cancel' a h1
      exact this
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
lemma IsFaceCycle.seq_ne_of_lt_add {s t : ℕ} (hst : s < t) (hts : t < s + n) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 t := by
  intro h
  have hn : 0 < n := by have := hC.three_le; omega
  rw [← hC.seq_mod s, ← hC.seq_mod t] at h
  have h1 := hC.seq_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  have h2 : n ∣ t - s := (Nat.modEq_iff_dvd' hst.le).1 h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega
end FaceCycle
public def segList (u0 v0 : V) (a b : ℕ) : List V :=
  (List.range (b + 1 - a)).map (fun t => P.faceSeq u0 v0 (a + t))
lemma mem_segList {u0 v0 : V} {a b : ℕ} {z : V} :
    z ∈ P.segList u0 v0 a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ P.faceSeq u0 v0 t = z := by
  unfold segList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
lemma segList_cons {u0 v0 : V} {a b : ℕ} (hab : a ≤ b) :
    P.segList u0 v0 a b = P.faceSeq u0 v0 a :: P.segList u0 v0 (a + 1) b := by
  unfold segList
  rw [show b + 1 - a = (b + 1 - (a + 1)) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  congr 1; omega
lemma segList_self {u0 v0 : V} (a : ℕ) : P.segList u0 v0 a a = [P.faceSeq u0 v0 a] := by
  unfold segList; simp
lemma segList_length {u0 v0 : V} (a b : ℕ) : (P.segList u0 v0 a b).length = b + 1 - a := by
  unfold segList; simp
section SegPath
variable {P} {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
include hC
lemma segList_isPathFT {a b : ℕ} (hab : a ≤ b) (hb : b < a + n) :
    P.IsPathFT (P.segList u0 v0 a b) (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 b) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero, P.segList_self]
    exact isPathFT_singleton (hC.seq_mem a)
  | succ k ih =>
    have h := ih (a := a + 1) (by omega)
    rw [show a + 1 + k = a + (k + 1) by omega] at h
    rw [P.segList_cons (show a ≤ a + (k + 1) by omega)]
    refine h.cons (hC.adj_seq a) ?_
    intro hmem
    obtain ⟨t, h1, h2, ht⟩ := P.mem_segList.1 hmem
    exact hC.seq_ne_of_lt_add (s := a) (t := t) (by omega) (by omega) ht.symm
lemma segList_usesEdge {a b m : ℕ} (ham : a ≤ m) (hmb : m < b) :
    UsesEdge (P.segList u0 v0 a b) (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = a + k := ⟨m - a, by omega⟩
  clear ham
  induction k generalizing a with
  | zero =>
    simp only [Nat.add_zero] at hmb ⊢
    rw [P.segList_cons (show a ≤ b by omega), P.segList_cons (show a + 1 ≤ b by omega)]
    left
    exact ⟨[], P.segList u0 v0 (a + 1 + 1) b, rfl⟩
  | succ k ih =>
    have h := ih (a := a + 1) (by omega)
    rw [show a + 1 + k = a + (k + 1) by omega] at h
    rw [P.segList_cons (show a ≤ b by omega)]
    exact h.mono (List.suffix_cons _ _).isInfix
end SegPath
lemma dartSeq_succ_tyf (u v : V) (k : ℕ) :
    P.dartSeq u v (k + 1) = ((P.dartSeq u v k).2, P.rot (P.dartSeq u v k).2 (P.dartSeq u v k).1) :=
  rfl
lemma subRot_eq_rot_tyf (K : V → V → Prop) {x y : V} (h : K x (P.rot x y)) :
    P.subRot K x y = P.rot x y := by
  have hex : ∃ k, 0 < k ∧ K x ((P.rot x)^[k] y) := ⟨1, Nat.one_pos, h⟩
  have h1 : Nat.find hex = 1 := by
    have hle : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨Nat.one_pos, h⟩
    have hpos := (Nat.find_spec hex).1
    omega
  unfold subRot
  rw [dif_pos hex, h1]
  rfl
lemma tyf_restrict_dartSeq_seg (D : P.SubData) (u v : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u v m) (P.faceSeq u v (m + 1))) :
    ∀ t, a + t < b → (P.restrict D).dartSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) t =
      (P.faceSeq u v (a + t), P.faceSeq u v (a + t + 1)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [dartSeq_succ_tyf, ih (by omega)]
    have hk : D.K (P.faceSeq u v (a + t + 1))
        (P.rot (P.faceSeq u v (a + t + 1)) (P.faceSeq u v (a + t))) :=
      hK (a + t + 1) (by omega) (by omega)
    show (P.faceSeq u v (a + t + 1),
      P.subRot D.K (P.faceSeq u v (a + t + 1)) (P.faceSeq u v (a + t))) = _
    rw [P.subRot_eq_rot_tyf D.K hk]
    rfl
lemma tyf_restrict_faceSeq_seg (D : P.SubData) (u v : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u v m) (P.faceSeq u v (m + 1))) :
    ∀ t, a + t ≤ b → (P.restrict D).faceSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) t =
      P.faceSeq u v (a + t) := by
  intro t ht
  cases t with
  | zero => rfl
  | succ s =>
    show ((P.restrict D).dartSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) s).2 = _
    rw [P.tyf_restrict_dartSeq_seg D u v hK s (by omega)]
    rfl
lemma tyf_merged_around (D : P.SubData) {u0 v0 a w z : V} (hm : P.Merged D u0 v0 a w)
    (hw : w ∉ D.W) (h0 : P.adj u0 v0) (hz : P.adj w z) : P.Merged D u0 v0 w z := by
  have haw : P.adj w a := P.adj_symm (P.merged_adj D h0 hm)
  have key : ∀ k, P.Merged D u0 v0 w ((P.rot w)^[k + 1] a) := by
    intro k
    induction k with
    | zero => exact Merged.step hm
    | succ k ih =>
      have hnK : ¬ D.K w ((P.rot w)^[k + 1] a) := fun hK => hw (D.K_mem hK)
      rw [Function.iterate_succ_apply']
      exact Merged.step (Merged.cross ih hnK)
  obtain ⟨m, hm'⟩ := P.rot_orbit haw hz
  obtain ⟨p, hp, hpa⟩ := P.rot_period haw
  have := key (m + p - 1)
  rwa [show m + p - 1 + 1 = m + p by omega, Function.iterate_add_apply, hpa, hm'] at this
lemma tyf_merged_along (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) :
    ∀ (L : List V) (a x : V), P.Merged D u0 v0 a x → (x :: L).IsChain P.adj →
      (∀ z ∈ (x :: L).dropLast, z ∉ D.W) → ∀ y, (x :: L).getLast? = some y →
        ∃ b, P.Merged D u0 v0 b y := by
  intro L
  induction L with
  | nil =>
    intro a x hm _ _ y hy
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy
    exact ⟨a, hm⟩
  | cons c L ih =>
    intro a x hm hc hW y hy
    rw [List.isChain_cons_cons] at hc
    have hxW : x ∉ D.W := hW x (by rw [List.dropLast_cons₂]; exact List.mem_cons.2 (Or.inl rfl))
    have hm' := P.tyf_merged_around D hm hxW h0 hc.1
    refine ih x c hm' hc.2 ?_ y ?_
    · intro z hz
      apply hW z
      rw [List.dropLast_cons₂]
      exact List.mem_cons_of_mem _ hz
    · rw [List.getLast?_cons_cons] at hy; exact hy
lemma tyf_deleteVerts_comp (Z S : Finset V) (u : V) :
    (P.deleteVerts Z).comp S u = P.comp (Z ∪ S) u := by
  have hv : (P.deleteVerts Z).verts \ S = P.verts \ (Z ∪ S) := by
    ext x; simp only [deleteVerts_verts, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA : (↑((P.deleteVerts Z).verts \ S) : Set V) \ ↑Z = ↑(P.verts \ (Z ∪ S)) := by
    rw [hv]; ext x
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union]; tauto
  ext w
  rw [mem_comp, mem_comp, deleteVerts_reachIn, hA, hv]
lemma tyf_deleteVerts_att (Z S : Finset V) (u : V) :
    (P.deleteVerts Z).att S u = P.att (Z ∪ S) u \ Z := by
  ext p
  simp only [mem_att, Finset.mem_sdiff, tyf_deleteVerts_comp, deleteVerts_adj, Finset.mem_union]
  constructor
  · rintro ⟨hpS, w, hw, hwp, hwZ, hpZ⟩
    exact ⟨⟨Or.inr hpS, w, hw, hwp⟩, hpZ⟩
  · rintro ⟨⟨hpZS, w, hw, hwp⟩, hpZ⟩
    have hwZ : w ∉ Z := fun h => P.not_mem_of_mem_comp hw (Finset.mem_union_left _ h)
    exact ⟨hpZS.resolve_left hpZ, w, hw, hwp, hwZ, hpZ⟩
lemma tyf_comp_att_eq_of_att_subset {S S' : Finset V} {u : V} (hu : u ∈ P.verts \ S)
    (hatt : P.att S u ⊆ S') (hdisj : ∀ z ∈ S', z ∉ P.comp S u) :
    P.comp S' u = P.comp S u ∧ P.att S' u = P.att S u := by
  have hcomp : P.comp S' u = P.comp S u := by
    apply Finset.Subset.antisymm
    · intro w hw
      have hsub : (↑(P.verts \ S') : Set V) ⊆ ↑(P.verts \ P.att S u) := by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_sdiff] at hz ⊢
        exact ⟨hz.1, fun h => hz.2 (hatt h)⟩
      exact P.mem_comp_of_reachIn_compl_att hu (P.reachIn_mono hsub (P.mem_comp.1 hw).2)
    · intro w hw
      have hsub : (↑(P.comp S u) : Set V) ⊆ ↑(P.verts \ S') := by
        intro z hz
        exact Finset.mem_sdiff.2 ⟨P.mem_verts_of_mem_comp hz, fun h => hdisj z h hz⟩
      exact P.mem_comp.2 ⟨hsub hw, P.reachIn_mono hsub (P.reachIn_comp (P.mem_comp.1 hw).2)⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, hcomp]
  constructor
  · rintro ⟨hpS', w, hw, hwp⟩
    rcases P.mem_comp_or_att_of_adj hw hwp with h | h
    · exact absurd h (hdisj p hpS')
    · exact P.mem_att.1 h
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨hatt (P.mem_att.2 ⟨hpS, w, hw, hwp⟩), w, hw, hwp⟩
lemma tyf_exists_path_att_att {S : Finset V} {w a b : V} (ha : a ∈ P.att S w) (hb : b ∈ P.att S w)
    (hab : a ≠ b) :
    ∃ q, P.IsPathFT q a b ∧ ∀ z ∈ q, z = a ∨ z = b ∨ z ∈ P.comp S w := by
  obtain ⟨haS, x, hx, hxa⟩ := P.mem_att.1 ha
  obtain ⟨hbS, y, hy, hyb⟩ := P.mem_att.1 hb
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx hy)
    (P.mem_verts_of_mem_comp hx) hx
  have hal : a ∉ l := fun h => P.not_mem_comp_of_mem haS (hlA a h)
  have hbl : b ∉ a :: l := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hab h.symm
    · exact P.not_mem_comp_of_mem hbS (hlA b h)
  refine ⟨(a :: l) ++ [b], (hl.cons (P.adj_symm hxa) hal).concat hyb hbl, ?_⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hlA z hz))
  · rw [List.mem_singleton.1 hz]; exact Or.inr (Or.inl rfl)
lemma tyf_exists_path_att_mem {S : Finset V} {w a x : V} (ha : a ∈ P.att S w)
    (hx : x ∈ P.comp S w) :
    ∃ q, P.IsPathFT q a x ∧ ∀ z ∈ q, z = a ∨ z ∈ P.comp S w := by
  obtain ⟨haS, y, hy, hya⟩ := P.mem_att.1 ha
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hy hx)
    (P.mem_verts_of_mem_comp hy) hy
  have hal : a ∉ l := fun h => P.not_mem_comp_of_mem haS (hlA a h)
  refine ⟨a :: l, hl.cons (P.adj_symm hya) hal, ?_⟩
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact Or.inl rfl
  · exact Or.inr (hlA z hz)
lemma IsFaceCycle.sep {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {l m r m' : ℕ}
    (hlm : l < m) (hmr : m < r) (hr : r < n) (hm' : m' < n) (hout : m' < l ∨ r < m')
    {p q : List V} (hp : P.IsPathFT p (P.faceSeq u0 v0 l) (P.faceSeq u0 v0 r))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 m')) : ∃ z, z ∈ p ∧ z ∈ q := by
  rcases hout with h | h
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC h hlm hmr hr hq.reverse hp
    exact ⟨z, hz2, List.mem_reverse.1 hz1⟩
  · exact P.faceCycle_noCross hC hlm hmr h hm' hp hq
lemma tyf_isPathFT_append_edge {l₁ l₂ : List V} {x a b y : V} (h₁ : P.IsPathFT l₁ x a)
    (h₂ : P.IsPathFT l₂ b y) (hab : P.adj a b) (hdisj : ∀ z, z ∈ l₁ → z ∉ l₂) :
    P.IsPathFT (l₁ ++ l₂) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  have hb : b ∉ l₁ := fun h => hdisj b h (List.mem_cons.2 (Or.inl rfl))
  have h₁' := h₁.concat hab hb
  have hd : ∀ z, z ∈ l₁ ++ [b] → z ∈ b :: t → z = b := by
    intro z hz1 hz2
    rcases List.mem_append.1 hz1 with hz | hz
    · exact absurd hz2 (hdisj z hz)
    · exact List.mem_singleton.1 hz
  have := P.isPathFT_append h₁' h₂ hd
  rw [List.tail_cons, List.append_assoc, List.singleton_append] at this
  exact this
end PGraph
end GNW
end

-- === MOD 15: GNW.PlanarTYSetup ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
public def TYIIbProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 z₁ z₂ : V⦄ ⦃i j : ℕ⦄, Q.adj u0 v0 → i < j → Q.SegInj u0 v0 i j →
    Q.OnFace u0 v0 z₁ → Q.OnFace u0 v0 z₂ → z₁ ∉ Q.faceSeg u0 v0 i j → z₂ ∉ Q.faceSeg u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 i) (Q.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      Q.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      Q.Controls (l.toFinset ∪ {z₁, z₂}) (Q.faceSeg u0 v0 i j)
public def TYIIaProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 : V⦄ ⦃i k j : ℕ⦄, Q.adj u0 v0 → i < k → k < j → Q.SegInj u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 k) (Q.faceSeq u0 v0 j) ∧ Q.faceSeq u0 v0 i ∉ l ∧
      Q.IsTutte (insert (Q.faceSeq u0 v0 i) l.toFinset) ∧
      Q.Controls (insert (Q.faceSeq u0 v0 i) l.toFinset) (Q.faceSeg u0 v0 i j)
public def TYI0Prop (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y : V⦄, Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts → Q.OnFace u0 v0 y → x ≠ y →
    Q.ReachIn ↑Q.verts x y →
    ∃ l, Q.IsPathFT l x y ∧ Q.IsTutte l.toFinset ∧ Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}
public structure TYSet where
  u0 : V
  v0 : V
  n : ℕ
  i : ℕ
  j : ℕ
  T : List V
  hC : P.IsFaceCycle u0 v0 n
  hi : 0 < i
  hij : i ≤ j
  hjn : j + 1 < n
  hT : P.IsPathFT T (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 (j + 1))
  hTS : ∀ z ∈ T, z ∉ (P.segList u0 v0 i j).toFinset
  hT1 : ∀ w ∈ P.verts \ ((P.segList u0 v0 i j).toFinset ∪ T.toFinset),
    (P.att ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w \
      (P.segList u0 v0 i j).toFinset).card ≤ 3
  hT2 : ∀ w ∈ P.verts \ ((P.segList u0 v0 i j).toFinset ∪ T.toFinset),
    (∃ z ∈ P.comp ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w,
      (∃ s ∈ (P.segList u0 v0 i j).toFinset, P.adj z s) ∨
      (∃ t, j + 1 < t ∧ t < n ∧ z = P.faceSeq u0 v0 t)) →
    (P.att ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w \
      (P.segList u0 v0 i j).toFinset).card ≤ 2
  Ex : Set V
namespace TYSet
variable {P} (X : P.TYSet)
public def c (t : ℕ) : V := P.faceSeq X.u0 X.v0 t
public noncomputable def arc (a b : ℕ) : Finset V := (P.segList X.u0 X.v0 a b).toFinset
public noncomputable def S : Finset V := X.arc X.i X.j
public noncomputable def R : Finset V := X.S ∪ X.T.toFinset
public noncomputable def SAtt (w : V) : Finset ℕ := (Finset.Icc X.i X.j).filter (fun m => X.c m ∈ P.att X.R w)
public noncomputable def TAtt (w : V) : Finset V := P.att X.R w \ X.S
public def IsCut (m : ℕ) : Prop :=
  X.i ≤ m ∧ m ≤ X.j ∧ ∀ w ∈ P.verts \ X.R, ∀ p ∈ X.SAtt w, ∀ q ∈ X.SAtt w, ¬ (p < m ∧ m < q)
public noncomputable def grp (m : ℕ) : Finset ℕ :=
  (Finset.Ico X.i m).filter (fun a => ∃ w ∈ P.verts \ X.R, a ∈ X.SAtt w ∧ m ∈ X.SAtt w)
public noncomputable def nxt (m : ℕ) : ℕ := if h : (X.grp m).Nonempty then (X.grp m).min' h else m - 1
public noncomputable def GComp (a m : ℕ) : Finset V :=
  (P.verts \ X.R).filter (fun w => X.SAtt w ⊆ Finset.Icc a m ∧ (X.SAtt w).Nonempty ∧
    X.SAtt w ≠ {a} ∧ X.SAtt w ≠ {m})
public noncomputable def U (a m : ℕ) : Finset V := (X.GComp a m).biUnion X.TAtt
public noncomputable def Wg (a m : ℕ) : Finset V := X.arc a m ∪ X.GComp a m ∪ X.U a m
public def ArcSet (a m : ℕ) : Set V := {z | ∃ t, a ≤ t ∧ t ≤ m ∧ X.c t = z}
lemma c_mem_verts (t : ℕ) : X.c t ∈ P.verts := X.hC.seq_mem t
lemma c_inj {s t : ℕ} (hs : s < X.n) (ht : t < X.n) (h : X.c s = X.c t) : s = t :=
  X.hC.seq_inj hs ht h
lemma c_adj (t : ℕ) : P.adj (X.c t) (X.c (t + 1)) := X.hC.adj_seq t
lemma c_n : X.c X.n = X.c 0 := X.hC.seq_n
lemma mem_arc {a b : ℕ} {z : V} : z ∈ X.arc a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ X.c t = z := by
  unfold arc c; rw [List.mem_toFinset, mem_segList]
lemma c_mem_arc {a b t : ℕ} (h1 : a ≤ t) (h2 : t ≤ b) : X.c t ∈ X.arc a b :=
  X.mem_arc.2 ⟨t, h1, h2, rfl⟩
lemma mem_S {z : V} : z ∈ X.S ↔ ∃ t, X.i ≤ t ∧ t ≤ X.j ∧ X.c t = z := X.mem_arc
lemma c_mem_S {t : ℕ} (h1 : X.i ≤ t) (h2 : t ≤ X.j) : X.c t ∈ X.S := X.c_mem_arc h1 h2
lemma j_lt_n : X.j < X.n := by have := X.hjn; omega
lemma c_eq_iff {s t : ℕ} (hs : s ≤ X.j) (ht : t ≤ X.j) : X.c s = X.c t ↔ s = t :=
  ⟨fun h => X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h,
    fun h => h ▸ rfl⟩
lemma T_not_S {z : V} (hz : z ∈ X.T) : z ∉ X.S := X.hTS z hz
lemma mem_R {z : V} : z ∈ X.R ↔ z ∈ X.S ∨ z ∈ X.T := by
  unfold R; rw [Finset.mem_union, List.mem_toFinset]
lemma S_sub_verts : X.S ⊆ P.verts := by
  intro z hz; obtain ⟨t, -, -, rfl⟩ := X.mem_S.1 hz; exact X.c_mem_verts t
lemma R_sub_verts : X.R ⊆ P.verts := by
  intro z hz
  rcases X.mem_R.1 hz with h | h
  · exact X.S_sub_verts h
  · exact X.hT.mem_verts h
lemma c_zero_not_S : X.c 0 ∉ X.S := by
  intro h; obtain ⟨t, h1, h2, ht⟩ := X.mem_S.1 h
  have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) ht
  have := X.hi; omega
lemma mem_SAtt {w : V} {m : ℕ} :
    m ∈ X.SAtt w ↔ X.i ≤ m ∧ m ≤ X.j ∧ X.c m ∈ P.att X.R w := by
  unfold SAtt; rw [Finset.mem_filter, Finset.mem_Icc]; tauto
lemma mem_TAtt {w p : V} : p ∈ X.TAtt w ↔ p ∈ P.att X.R w ∧ p ∉ X.S := by
  unfold TAtt; rw [Finset.mem_sdiff]
lemma TAtt_mem_T {w p : V} (h : p ∈ X.TAtt w) : p ∈ X.T := by
  obtain ⟨h1, h2⟩ := X.mem_TAtt.1 h
  rcases X.mem_R.1 (P.att_subset _ _ h1) with h3 | h3
  · exact absurd h3 h2
  · exact h3
lemma SAtt_eq_of_mem_comp {w z : V} (hz : z ∈ P.comp X.R w) : X.SAtt z = X.SAtt w := by
  unfold SAtt; rw [P.att_eq_of_mem hz]
lemma TAtt_eq_of_mem_comp {w z : V} (hz : z ∈ P.comp X.R w) : X.TAtt z = X.TAtt w := by
  unfold TAtt; rw [P.att_eq_of_mem hz]
lemma att_cases {w p : V} (hp : p ∈ P.att X.R w) :
    (∃ y ∈ X.SAtt w, p = X.c y) ∨ p ∈ X.TAtt w := by
  by_cases hS : p ∈ X.S
  · obtain ⟨t, h1, h2, rfl⟩ := X.mem_S.1 hS
    exact Or.inl ⟨t, X.mem_SAtt.2 ⟨h1, h2, hp⟩, rfl⟩
  · exact Or.inr (X.mem_TAtt.2 ⟨hp, hS⟩)
lemma mem_grp {m a : ℕ} :
    a ∈ X.grp m ↔ X.i ≤ a ∧ a < m ∧ ∃ w ∈ P.verts \ X.R, a ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  unfold grp; rw [Finset.mem_filter, Finset.mem_Ico]; tauto
lemma nxt_lt {m : ℕ} (h : 0 < m) : X.nxt m < m := by
  unfold nxt
  split_ifs with hg
  · exact (X.mem_grp.1 ((X.grp m).min'_mem hg)).2.1
  · omega
lemma nxt_eq_min {m : ℕ} (hg : (X.grp m).Nonempty) : X.nxt m = (X.grp m).min' hg := by
  unfold nxt; rw [dif_pos hg]
lemma nxt_eq_pred {m : ℕ} (hg : ¬ (X.grp m).Nonempty) : X.nxt m = m - 1 := by
  unfold nxt; rw [dif_neg hg]
lemma mem_GComp {a m : ℕ} {w : V} :
    w ∈ X.GComp a m ↔ w ∈ P.verts \ X.R ∧ X.SAtt w ⊆ Finset.Icc a m ∧ (X.SAtt w).Nonempty ∧
      X.SAtt w ≠ {a} ∧ X.SAtt w ≠ {m} := by
  unfold GComp; rw [Finset.mem_filter]
lemma mem_U {a m : ℕ} {z : V} : z ∈ X.U a m ↔ ∃ w ∈ X.GComp a m, z ∈ X.TAtt w := by
  unfold U; rw [Finset.mem_biUnion]
lemma U_sub_T {a m : ℕ} {z : V} (h : z ∈ X.U a m) : z ∈ X.T := by
  obtain ⟨w, -, hz⟩ := X.mem_U.1 h; exact X.TAtt_mem_T hz
lemma mem_Wg {a m : ℕ} {z : V} : z ∈ X.Wg a m ↔ z ∈ X.arc a m ∨ z ∈ X.GComp a m ∨ z ∈ X.U a m := by
  unfold Wg; rw [Finset.mem_union, Finset.mem_union]; tauto
lemma Wg_sub_verts (a m : ℕ) : X.Wg a m ⊆ P.verts := by
  intro z hz
  rcases X.mem_Wg.1 hz with h | h | h
  · obtain ⟨t, -, -, rfl⟩ := X.mem_arc.1 h; exact X.c_mem_verts t
  · exact (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).1
  · exact X.hT.mem_verts (X.U_sub_T h)
public noncomputable def Jd (a m : ℕ) : P.SubData where
  W := X.Wg a m
  K := fun x y => P.adj x y ∧ x ∈ X.Wg a m ∧ y ∈ X.Wg a m
  K_symm := fun ⟨h, hx, hy⟩ => ⟨P.adj_symm h, hy, hx⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := X.Wg_sub_verts a m
public noncomputable def J (a m : ℕ) : PGraph V := P.restrict (X.Jd a m)
public def Ctl (a m : ℕ) : Set V := X.ArcSet a m ∪ X.Ex
public def GrpPathSpec (a m : ℕ) (l : List V) : Prop :=
  (X.J a m).IsPathFT l (X.c a) (X.c m) ∧ (∀ z ∈ X.U a m, z ∉ l) ∧
    (X.J a m).IsTutte (l.toFinset ∪ X.U a m) ∧
    (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.Ctl a m)
public def GrpOK : Prop :=
  ∀ m, X.IsCut m → X.i < m → (X.grp m).Nonempty → ∃ l, X.GrpPathSpec (X.nxt m) m l
end TYSet
end PGraph
end GNW
end

-- === MOD 16: GNW.PlanarTYGeom ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} {P : PGraph V}
namespace TYSet
variable (X : P.TYSet)
lemma cross_end {p m q : ℕ} (hpm : p < m) (hmq : m < q) (hq : q ≤ X.j) {l₁ l₂ : List V}
    (h₁ : P.IsPathFT l₁ (X.c p) (X.c q)) (h₂ : P.IsPathFT l₂ (X.c m) (X.c (X.j + 1))) :
    ∃ z, z ∈ l₁ ∧ z ∈ l₂ :=
  IsFaceCycle.sep P X.hC hpm hmq (by have := X.j_lt_n; omega) X.hjn (Or.inr (by omega)) h₁ h₂
lemma cross_start {p m q : ℕ} (hp : 0 < p) (hpm : p < m) (hmq : m < q) (hq : q ≤ X.j)
    {l₁ l₂ : List V} (h₁ : P.IsPathFT l₁ (X.c p) (X.c q))
    (h₂ : P.IsPathFT l₂ (X.c m) (X.c 0)) : ∃ z, z ∈ l₁ ∧ z ∈ l₂ :=
  IsFaceCycle.sep P X.hC hpm hmq (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega)
    (Or.inl hp) h₁ h₂
lemma cut_i : X.IsCut X.i := by
  refine ⟨le_rfl, X.hij, ?_⟩
  intro w _ p hp q _ h
  have := (X.mem_SAtt.1 hp).1; omega
lemma cut_j : X.IsCut X.j := by
  refine ⟨X.hij, le_rfl, ?_⟩
  intro w _ p _ q hq h
  have := (X.mem_SAtt.1 hq).2.1; omega
lemma spanning {m : ℕ} (hg : (X.grp m).Nonempty) :
    ∃ w ∈ P.verts \ X.R, X.nxt m ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  have h := X.mem_grp.1 ((X.grp m).min'_mem hg)
  rw [X.nxt_eq_min hg]
  exact h.2.2
lemma nxt_mem_grp {m : ℕ} (hg : (X.grp m).Nonempty) : X.nxt m ∈ X.grp m := by
  rw [X.nxt_eq_min hg]; exact (X.grp m).min'_mem hg
lemma nxt_le_of_mem_grp {m a : ℕ} (ha : a ∈ X.grp m) : X.nxt m ≤ a := by
  rw [X.nxt_eq_min ⟨a, ha⟩]; exact (X.grp m).min'_le a ha
lemma SAtt_sub_of_between {a m : ℕ} (ha : X.IsCut a) (hm : X.IsCut m) {w : V}
    (hw : w ∈ P.verts \ X.R) {y : ℕ} (hy : y ∈ X.SAtt w) (hay : a < y) (hym : y < m) :
    X.SAtt w ⊆ Finset.Icc a m := by
  intro q hq
  rw [Finset.mem_Icc]
  constructor
  · by_contra h
    exact ha.2.2 w hw q hq y hy ⟨by omega, hay⟩
  · by_contra h
    exact hm.2.2 w hw y hy q hq ⟨hym, by omega⟩
lemma not_cut_inside {m : ℕ} (hg : (X.grp m).Nonempty) {y : ℕ} (h1 : X.nxt m < y)
    (h2 : y < m) : ¬ X.IsCut y := by
  intro hy
  obtain ⟨w, hw, ha, hm⟩ := X.spanning hg
  exact hy.2.2 w hw _ ha _ hm ⟨h1, h2⟩
lemma cut_le_nxt {m1 m2 : ℕ} (h1 : X.IsCut m1) (hg : (X.grp m2).Nonempty) (h12 : m1 < m2) :
    m1 ≤ X.nxt m2 := by
  by_contra h
  exact X.not_cut_inside hg (by omega) h12 h1
lemma geo_sep {l m r m' : ℕ} (hlm : l < m) (hmr : m < r) (hr : r < X.n) (hm' : m' < X.n)
    (hout : m' < l ∨ r < m') {A B : Set V} (hA : P.ReachIn A (X.c l) (X.c r)) (hlA : X.c l ∈ A)
    (hB : P.ReachIn B (X.c m) (X.c m')) (hmB : X.c m ∈ B) : ∃ z, z ∈ A ∧ z ∈ B := by
  obtain ⟨p, hp, hpA⟩ := P.exists_isPathFT_of_reachIn hA (X.c_mem_verts l) hlA
  obtain ⟨q, hq, hqB⟩ := P.exists_isPathFT_of_reachIn hB (X.c_mem_verts m) hmB
  obtain ⟨z, hz1, hz2⟩ := IsFaceCycle.sep P X.hC hlm hmr hr hm' hout hp hq
  exact ⟨z, hpA z hz1, hqB z hz2⟩
lemma geo_reach_att {w p q : V} (hp : p ∈ P.att X.R w) (hq : q ∈ P.att X.R w) :
    P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} p q := by
  obtain ⟨-, z1, hz1, hz1p⟩ := P.mem_att.1 hp
  obtain ⟨-, z2, hz2, hz2q⟩ := P.mem_att.1 hq
  have h1 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} p z1 :=
    P.reachIn_of_adj (P.adj_symm hz1p) (Or.inr (Or.inl rfl)) (Or.inl hz1)
  have h2 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} z1 z2 :=
    P.reachIn_mono (fun z hz => Or.inl hz) (P.reachIn_of_mem_comp hz1 hz2)
  have h3 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} z2 q :=
    P.reachIn_of_adj hz2q (Or.inl hz2) (Or.inr (Or.inr rfl))
  exact P.reachIn_trans (P.reachIn_trans h1 h2) h3
lemma geo_reach_T_end {t : V} (ht : t ∈ X.T) : P.ReachIn {z | z ∈ X.T} t (X.c (X.j + 1)) := by
  obtain ⟨l₁, l₂, hl, -, h₂⟩ := X.hT.exists_split ht
  exact h₂.reachIn (fun z hz => by
    rw [Set.mem_setOf_eq, hl]; exact List.mem_append_right _ hz)
lemma geo_path_two_split {l : List V} {x y a b : V} (h : P.IsPathFT l x y) (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) :
    (∃ L₁ L₂, P.IsPathFT L₁ x a ∧ P.IsPathFT L₂ b y ∧ (∀ z ∈ L₁, z ∈ l) ∧ (∀ z ∈ L₂, z ∈ l) ∧
      ∀ z ∈ L₁, z ∉ L₂) ∨
    (∃ L₁ L₂, P.IsPathFT L₁ x b ∧ P.IsPathFT L₂ a y ∧ (∀ z ∈ L₁, z ∈ l) ∧ (∀ z ∈ L₂, z ∈ l) ∧
      ∀ z ∈ L₁, z ∉ L₂) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h.exists_split ha
  rcases List.mem_append.1 hb with hb1 | hb2
  ·
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb1
    have h' : P.IsPathFT (m₁ ++ b :: (m₂ ++ a :: l₂)) x y := by
      have := h; rwa [List.append_assoc, List.cons_append] at this
    have hnd : ((m₁ ++ [b]) ++ (m₂ ++ a :: l₂)).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact h'.1.nodup
    right
    refine ⟨m₁ ++ [b], a :: l₂, h'.split.1, h₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz1 hz2
      exact (List.nodup_append.1 hnd).2.2 z hz1 z (List.mem_append_right _ hz2) rfl
  · rcases List.mem_cons.1 hb2 with hba | hb2
    · exact absurd hba.symm hab
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb2
    have h₂' : P.IsPathFT ((a :: m₁) ++ b :: m₂) a y := h₂
    have hnd : ((l₁ ++ [a]) ++ (m₁ ++ b :: m₂)).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact h.1.nodup
    left
    refine ⟨l₁ ++ [a], b :: m₂, h₁, h₂'.split.2, ?_, ?_, ?_⟩
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz1 hz2
      exact (List.nodup_append.1 hnd).2.2 z hz1 z (List.mem_append_right _ hz2) rfl
lemma S_not_comp {z w : V} (hz : z ∈ X.S) : z ∉ P.comp X.R w :=
  P.not_mem_comp_of_mem (X.mem_R.2 (Or.inl hz))
lemma T_not_comp {z w : V} (hz : z ∈ X.T) : z ∉ P.comp X.R w :=
  P.not_mem_comp_of_mem (X.mem_R.2 (Or.inr hz))
lemma comp_ne_c {w z : V} {s : ℕ} (hz : z ∈ P.comp X.R w) (hs1 : X.i ≤ s) (hs2 : s ≤ X.j) :
    z ≠ X.c s := by
  rintro rfl; exact X.S_not_comp (X.c_mem_S hs1 hs2) hz
lemma c_not_T {s : ℕ} (hs1 : X.i ≤ s) (hs2 : s ≤ X.j) : X.c s ∉ X.T :=
  fun h => X.T_not_S h (X.c_mem_S hs1 hs2)
lemma comp_eq_of_interleave {w₁ w₂ : V} {x₁ y₁ x₂ y₂ : ℕ} (h1 : x₁ < y₁) (h2 : y₁ < x₂)
    (h3 : x₂ < y₂) (hx₁ : x₁ ∈ X.SAtt w₁) (hx₂ : x₂ ∈ X.SAtt w₁) (hy₁ : y₁ ∈ X.SAtt w₂)
    (hy₂ : y₂ ∈ X.SAtt w₂) : P.comp X.R w₁ = P.comp X.R w₂ := by
  rcases P.comp_eq_or_disjoint X.R w₁ w₂ with h | hd
  · exact h
  exfalso
  have hx₁' := X.mem_SAtt.1 hx₁
  have hx₂' := X.mem_SAtt.1 hx₂
  have hy₁' := X.mem_SAtt.1 hy₁
  have hy₂' := X.mem_SAtt.1 hy₂
  have hjn := X.j_lt_n
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep h1 h2 (by omega) (by omega) (Or.inr h3)
    (X.geo_reach_att hx₁'.2.2 hx₂'.2.2) (Or.inr (Or.inl rfl))
    (X.geo_reach_att hy₁'.2.2 hy₂'.2.2) (Or.inr (Or.inl rfl))
  simp only [Set.mem_setOf_eq] at hzA hzB
  rcases hzA with hz | rfl | rfl
  · rcases hzB with hz' | rfl | rfl
    · exact Finset.disjoint_left.1 hd hz hz'
    · exact X.comp_ne_c hz hy₁'.1 hy₁'.2.1 rfl
    · exact X.comp_ne_c hz hy₂'.1 hy₂'.2.1 rfl
  · rcases hzB with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hx₁'.1 hx₁'.2.1 rfl
    · have := (X.c_eq_iff hx₁'.2.1 hy₁'.2.1).1 hz'; omega
    · have := (X.c_eq_iff hx₁'.2.1 hy₂'.2.1).1 hz'; omega
  · rcases hzB with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hx₂'.1 hx₂'.2.1 rfl
    · have := (X.c_eq_iff hx₂'.2.1 hy₁'.2.1).1 hz'; omega
    · have := (X.c_eq_iff hx₂'.2.1 hy₂'.2.1).1 hz'; omega
theorem nxt_cut {m : ℕ} (hm : X.IsCut m) (him : X.i < m) :
    X.IsCut (X.nxt m) ∧ X.i ≤ X.nxt m := by
  have hmj := hm.2.1
  by_cases hg : (X.grp m).Nonempty
  · have ha := X.mem_grp.1 (X.nxt_mem_grp hg)
    refine ⟨⟨ha.1, by omega, ?_⟩, ha.1⟩
    intro w hw p hp q hq hpq
    obtain ⟨hpa, haq⟩ := hpq
    rcases lt_trichotomy q m with hqm | hqm | hqm
    · obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
      have hc := X.comp_eq_of_interleave hpa haq hqm hp hq ha0 hm0
      have hS : X.SAtt w = X.SAtt w0 := by
        apply X.SAtt_eq_of_mem_comp; rw [← hc]; exact P.mem_comp_self hw
      have hmw : m ∈ X.SAtt w := by rw [hS]; exact hm0
      have hp' : p ∈ X.grp m := X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hmw⟩
      have := X.nxt_le_of_mem_grp hp'; omega
    · subst hqm
      have hp' : p ∈ X.grp q := X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hq⟩
      have := X.nxt_le_of_mem_grp hp'; omega
    · exact hm.2.2 w hw p hp q hq ⟨by omega, hqm⟩
  · rw [X.nxt_eq_pred hg]
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    intro w hw p hp q hq hpq
    obtain ⟨hpa, haq⟩ := hpq
    rcases Nat.lt_or_ge m q with hqm | hqm
    · exact hm.2.2 w hw p hp q hq ⟨by omega, hqm⟩
    · have hqm' : q = m := by omega
      subst hqm'
      exact hg ⟨p, X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hq⟩⟩
theorem far_not_mem {w : V} (hw : w ∈ P.verts \ X.R) (hS : (X.SAtt w).Nonempty) {t : ℕ}
    (ht1 : X.j + 1 < t) (ht2 : t < X.n) : X.c t ∉ P.comp X.R w := by
  intro hct
  obtain ⟨y, hy⟩ := hS
  have hy' := X.mem_SAtt.1 hy
  obtain ⟨-, z0, hz0, hz0y⟩ := P.mem_att.1 hy'.2.2
  have hB : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = X.c y} (X.c y) (X.c t) :=
    P.reachIn_trans (P.reachIn_of_adj (P.adj_symm hz0y) (Or.inr rfl) (Or.inl hz0))
      (P.reachIn_mono (fun z hz => Or.inl hz) (P.reachIn_of_mem_comp hz0 hct))
  have hA : P.ReachIn {z | z ∈ X.T} (X.c 0) (X.c (X.j + 1)) := X.hT.reachIn (fun z hz => hz)
  have hi := X.hi
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep (l := 0) (m := y) (r := X.j + 1) (m' := t)
    (by omega) (by omega) X.hjn ht2 (Or.inr ht1) hA X.hT.first_mem hB (Or.inr rfl)
  simp only [Set.mem_setOf_eq] at hzA hzB
  rcases hzB with hz | rfl
  · exact X.T_not_comp hzA hz
  · exact X.c_not_T hy'.1 hy'.2.1 hzA
lemma att_both {m : ℕ} (hg : (X.grp m).Nonempty) {w : V}
    (hw : w ∈ X.GComp (X.nxt m) m) {t : V} (ht : t ∈ X.TAtt w) :
    X.nxt m ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  obtain ⟨hwR, hsub, hne, hna, hnm⟩ := X.mem_GComp.1 hw
  obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
  rcases P.comp_eq_or_disjoint X.R w w0 with hc | hd
  · have hS : X.SAtt w = X.SAtt w0 := by
      apply X.SAtt_eq_of_mem_comp; rw [← hc]; exact P.mem_comp_self hwR
    rw [hS]; exact ⟨ha0, hm0⟩
  have key : ∀ y ∈ X.SAtt w, y = X.nxt m ∨ y = m := by
    intro y hy
    have hy1 := Finset.mem_Icc.1 (hsub hy)
    by_contra hyy
    have hay : X.nxt m < y := lt_of_le_of_ne hy1.1 (fun h => hyy (Or.inl h.symm))
    have hym : y < m := lt_of_le_of_ne hy1.2 (fun h => hyy (Or.inr h))
    have hy' := X.mem_SAtt.1 hy
    have ha0' := X.mem_SAtt.1 ha0
    have hm0' := X.mem_SAtt.1 hm0
    have ht' := X.mem_TAtt.1 ht
    have htT := X.TAtt_mem_T ht
    have hjn := X.hjn
    have hB : P.ReachIn {z | (z ∈ P.comp X.R w ∨ z = X.c y ∨ z = t) ∨ z ∈ X.T}
        (X.c y) (X.c (X.j + 1)) :=
      P.reachIn_trans (P.reachIn_mono (fun z hz => Or.inl hz) (X.geo_reach_att hy'.2.2 ht'.1))
        (P.reachIn_mono (fun z hz => Or.inr hz) (X.geo_reach_T_end htT))
    obtain ⟨z, hzA, hzB⟩ := X.geo_sep hay hym (by omega) hjn (Or.inr (by omega))
      (X.geo_reach_att ha0'.2.2 hm0'.2.2) (Or.inr (Or.inl rfl)) hB
      (Or.inl (Or.inr (Or.inl rfl)))
    simp only [Set.mem_setOf_eq] at hzA hzB
    have hzB' : z ∈ P.comp X.R w ∨ z = X.c y ∨ z ∈ X.T := by
      rcases hzB with (h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [h]; exact htT))
      · exact Or.inr (Or.inr h)
    rcases hzA with hz | rfl | rfl
    · rcases hzB' with hz' | rfl | hz'
      · exact Finset.disjoint_left.1 hd hz' hz
      · exact X.comp_ne_c hz hy'.1 hy'.2.1 rfl
      · exact X.T_not_comp hz' hz
    · rcases hzB' with hz' | hz' | hz'
      · exact X.comp_ne_c hz' ha0'.1 ha0'.2.1 rfl
      · have := (X.c_eq_iff ha0'.2.1 hy'.2.1).1 hz'; omega
      · exact X.c_not_T ha0'.1 ha0'.2.1 hz'
    · rcases hzB' with hz' | hz' | hz'
      · exact X.comp_ne_c hz' hm0'.1 hm0'.2.1 rfl
      · have := (X.c_eq_iff hm0'.2.1 hy'.2.1).1 hz'; omega
      · exact X.c_not_T hm0'.1 hm0'.2.1 hz'
  constructor
  · by_contra ha
    refine hnm ((hne.subset_singleton_iff).1 fun y hy => ?_)
    rcases key y hy with h | h
    · exact absurd (h ▸ hy) ha
    · rw [h]; exact Finset.mem_singleton_self _
  · by_contra hm'
    refine hna ((hne.subset_singleton_iff).1 fun y hy => ?_)
    rcases key y hy with h | h
    · rw [h]; exact Finset.mem_singleton_self _
    · exact absurd (h ▸ hy) hm'
lemma no_cross_T {w w' : V} (hd : Disjoint (P.comp X.R w) (P.comp X.R w')) {a m : ℕ}
    (ha : a ∈ X.SAtt w') (hm : m ∈ X.SAtt w) (ham : a < m)
    {t t' : V} (ht : t ∈ P.att X.R w) (ht' : t' ∈ P.att X.R w')
    {L₁ L₂ : List V} (h₁ : P.IsPathFT L₁ (X.c 0) t) (h₂ : P.IsPathFT L₂ t' (X.c (X.j + 1)))
    (hL₁ : ∀ z ∈ L₁, z ∈ X.T) (hL₂ : ∀ z ∈ L₂, z ∈ X.T) (hL : ∀ z ∈ L₁, z ∉ L₂) : False := by
  have ha' := X.mem_SAtt.1 ha
  have hm' := X.mem_SAtt.1 hm
  have hi := X.hi
  have hjn := X.hjn
  have hA : P.ReachIn {z | z ∈ L₁ ∨ (z ∈ P.comp X.R w ∨ z = t ∨ z = X.c m)} (X.c 0) (X.c m) :=
    P.reachIn_trans (h₁.reachIn (fun z hz => Or.inl hz))
      (P.reachIn_mono (fun z hz => Or.inr hz) (X.geo_reach_att ht hm'.2.2))
  have hB : P.ReachIn {z | (z ∈ P.comp X.R w' ∨ z = X.c a ∨ z = t') ∨ z ∈ L₂}
      (X.c a) (X.c (X.j + 1)) :=
    P.reachIn_trans (P.reachIn_mono (fun z hz => Or.inl hz) (X.geo_reach_att ha'.2.2 ht'))
      (h₂.reachIn (fun z hz => Or.inr hz))
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep (l := 0) (m := a) (r := m) (m' := X.j + 1)
    (by omega) ham (by omega) hjn (Or.inr (by omega)) hA (Or.inl h₁.first_mem) hB
    (Or.inl (Or.inr (Or.inl rfl)))
  simp only [Set.mem_setOf_eq] at hzA hzB
  have hzA' : z ∈ L₁ ∨ z ∈ P.comp X.R w ∨ z = X.c m := by
    rcases hzA with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (by rw [h]; exact h₁.last_mem)
    · exact Or.inr (Or.inr h)
  have hzB' : z ∈ P.comp X.R w' ∨ z = X.c a ∨ z ∈ L₂ := by
    rcases hzB with (h | h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [h]; exact h₂.first_mem))
    · exact Or.inr (Or.inr h)
  rcases hzA' with hz | hz | rfl
  · rcases hzB' with hz' | rfl | hz'
    · exact X.T_not_comp (hL₁ z hz) hz'
    · exact X.c_not_T ha'.1 ha'.2.1 (hL₁ _ hz)
    · exact hL z hz hz'
  · rcases hzB' with hz' | rfl | hz'
    · exact Finset.disjoint_left.1 hd hz hz'
    · exact X.comp_ne_c hz ha'.1 ha'.2.1 rfl
    · exact X.T_not_comp (hL₂ z hz') hz
  · rcases hzB' with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hm'.1 hm'.2.1 rfl
    · have := (X.c_eq_iff hm'.2.1 ha'.2.1).1 hz'; omega
    · exact X.c_not_T hm'.1 hm'.2.1 (hL₂ _ hz')
lemma TAtt_eq_or_comp_eq {m : ℕ} (hg : (X.grp m).Nonempty)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ X.GComp (X.nxt m) m) (hw₂ : w₂ ∈ X.GComp (X.nxt m) m)
    {t₁ t₂ : V} (ht₁ : t₁ ∈ X.TAtt w₁) (ht₂ : t₂ ∈ X.TAtt w₂) :
    t₁ = t₂ ∨ P.comp X.R w₁ = P.comp X.R w₂ := by
  by_cases h12 : t₁ = t₂
  · exact Or.inl h12
  right
  rcases P.comp_eq_or_disjoint X.R w₁ w₂ with hc | hd
  · exact hc
  exfalso
  obtain ⟨ha₁, hm₁⟩ := X.att_both hg hw₁ ht₁
  obtain ⟨ha₂, hm₂⟩ := X.att_both hg hw₂ ht₂
  have ham : X.nxt m < m := (X.mem_grp.1 (X.nxt_mem_grp hg)).2.1
  rcases geo_path_two_split X.hT (X.TAtt_mem_T ht₁) (X.TAtt_mem_T ht₂) h12 with
    ⟨L₁, L₂, h₁, h₂, hL₁, hL₂, hL⟩ | ⟨L₁, L₂, h₁, h₂, hL₁, hL₂, hL⟩
  · exact X.no_cross_T hd ha₂ hm₁ ham (X.mem_TAtt.1 ht₁).1 (X.mem_TAtt.1 ht₂).1 h₁ h₂
      hL₁ hL₂ hL
  · exact X.no_cross_T hd.symm ha₁ hm₂ ham (X.mem_TAtt.1 ht₂).1 (X.mem_TAtt.1 ht₁).1 h₁ h₂
      hL₁ hL₂ hL
theorem U_card {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty) :
    (X.U (X.nxt m) m).card ≤ 2 := by
  rcases (X.U (X.nxt m) m).eq_empty_or_nonempty with h | ⟨t₁, ht₁⟩
  · rw [h]; simp
  obtain ⟨w₁, hw₁, ht₁'⟩ := X.mem_U.1 ht₁
  have hsub : X.U (X.nxt m) m ⊆ X.TAtt w₁ := by
    intro z hz
    obtain ⟨w₂, hw₂, hz'⟩ := X.mem_U.1 hz
    rcases X.TAtt_eq_or_comp_eq hg hw₁ hw₂ ht₁' hz' with h | h
    · rw [← h]; exact ht₁'
    · have : X.TAtt w₂ = X.TAtt w₁ := by
        apply X.TAtt_eq_of_mem_comp; rw [h]; exact P.mem_comp_self (X.mem_GComp.1 hw₂).1
      rw [← this]; exact hz'
  refine (Finset.card_le_card hsub).trans ?_
  obtain ⟨hw₁R, -, ⟨y, hy⟩, -, -⟩ := X.mem_GComp.1 hw₁
  have hy' := X.mem_SAtt.1 hy
  obtain ⟨-, z, hz, hzy⟩ := P.mem_att.1 hy'.2.2
  exact X.hT2 w₁ hw₁R ⟨z, hz, Or.inl ⟨X.c y, X.c_mem_S hy'.1 hy'.2.1, hzy⟩⟩
theorem Wg_closed {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {x : V} (hx : x ∈ X.Wg (X.nxt m) m)
    (hxX : x ∉ insert (X.c (X.nxt m)) (insert (X.c m) (X.U (X.nxt m) m))) {y : V}
    (hxy : P.adj x y) : y ∈ X.Wg (X.nxt m) m := by
  have hxa : x ≠ X.c (X.nxt m) := fun h => hxX (by rw [h]; simp)
  have hxm : x ≠ X.c m := fun h => hxX (by rw [h]; simp)
  have hxU : x ∉ X.U (X.nxt m) m := fun h => hxX (by simp [h])
  obtain ⟨hacut, hia⟩ := X.nxt_cut hm him
  have ham : X.nxt m < m := (X.mem_grp.1 (X.nxt_mem_grp hg)).2.1
  have hmj := hm.2.1
  have hjn := X.hjn
  rcases X.mem_Wg.1 hx with hxarc | hxG | hxU'
  ·
    obtain ⟨z, hz1, hz2, rfl⟩ := X.mem_arc.1 hxarc
    have hza : X.nxt m < z := lt_of_le_of_ne hz1 (fun h => hxa (by rw [h]))
    have hzm : z < m := lt_of_le_of_ne hz2 (fun h => hxm (by rw [h]))
    obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
    have ha0' := X.mem_SAtt.1 ha0
    have hm0' := X.mem_SAtt.1 hm0
    have hA := X.geo_reach_att ha0'.2.2 hm0'.2.2
    by_cases hyR : y ∈ X.R
    · rcases X.mem_R.1 hyR with hyS | hyT
      · obtain ⟨q, hq1, hq2, rfl⟩ := X.mem_S.1 hyS
        have chord : q < X.nxt m ∨ m < q → False := by
          intro hout
          have hB : P.ReachIn {v | v = X.c z ∨ v = X.c q} (X.c z) (X.c q) :=
            P.reachIn_of_adj hxy (Or.inl rfl) (Or.inr rfl)
          obtain ⟨v, hvA, hvB⟩ := X.geo_sep hza hzm (by omega) (by omega) hout hA
            (Or.inr (Or.inl rfl)) hB (Or.inl rfl)
          simp only [Set.mem_setOf_eq] at hvA hvB
          rcases hvB with rfl | rfl
          · rcases hvA with hv | hv | hv
            · exact X.comp_ne_c hv (by omega) (by omega) rfl
            · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
            · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
          · rcases hvA with hv | hv | hv
            · exact X.comp_ne_c hv hq1 hq2 rfl
            · have := (X.c_eq_iff hq2 (by omega)).1 hv; omega
            · have := (X.c_eq_iff hq2 (by omega)).1 hv; omega
        rcases Nat.lt_or_ge q (X.nxt m) with hqa | hqa
        · exact absurd (Or.inl hqa) chord
        rcases Nat.lt_or_ge m q with hqm | hqm
        · exact absurd (Or.inr hqm) chord
        exact X.mem_Wg.2 (Or.inl (X.c_mem_arc hqa hqm))
      ·
        exfalso
        have hB : P.ReachIn {v | v = X.c z ∨ v ∈ X.T} (X.c z) (X.c (X.j + 1)) :=
          P.reachIn_trans (P.reachIn_of_adj hxy (Or.inl rfl) (Or.inr hyT))
            (P.reachIn_mono (fun v hv => Or.inr hv) (X.geo_reach_T_end hyT))
        obtain ⟨v, hvA, hvB⟩ := X.geo_sep hza hzm (by omega) hjn (Or.inr (by omega)) hA
          (Or.inr (Or.inl rfl)) hB (Or.inl rfl)
        simp only [Set.mem_setOf_eq] at hvA hvB
        rcases hvB with rfl | hvT
        · rcases hvA with hv | hv | hv
          · exact X.comp_ne_c hv (by omega) (by omega) rfl
          · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
          · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
        · rcases hvA with hv | rfl | rfl
          · exact X.T_not_comp hvT hv
          · exact X.c_not_T (by omega) (by omega) hvT
          · exact X.c_not_T (by omega) (by omega) hvT
    ·
      have hyV : y ∈ P.verts \ X.R := Finset.mem_sdiff.2 ⟨P.adj_mem' hxy, hyR⟩
      have hzS : z ∈ X.SAtt y := X.mem_SAtt.2 ⟨by omega, by omega,
        P.mem_att_of_adj (P.mem_comp_self hyV) (P.adj_symm hxy)
          (X.mem_R.2 (Or.inl (X.c_mem_S (by omega) (by omega))))⟩
      have hsub := X.SAtt_sub_of_between hacut hm hyV hzS hza hzm
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨hyV, hsub, ⟨z, hzS⟩, ?_, ?_⟩)))
      · intro h; rw [h] at hzS; have := Finset.mem_singleton.1 hzS; omega
      · intro h; rw [h] at hzS; have := Finset.mem_singleton.1 hzS; omega
  · obtain ⟨hxV, hsub, hne, hna, hnm⟩ := X.mem_GComp.1 hxG
    by_cases hyR : y ∈ X.R
    · rcases X.mem_R.1 hyR with hyS | hyT
      · obtain ⟨q, hq1, hq2, rfl⟩ := X.mem_S.1 hyS
        have hq : q ∈ X.SAtt x :=
          X.mem_SAtt.2 ⟨hq1, hq2, P.mem_att_of_adj (P.mem_comp_self hxV) hxy hyR⟩
        have := Finset.mem_Icc.1 (hsub hq)
        exact X.mem_Wg.2 (Or.inl (X.c_mem_arc this.1 this.2))
      · have hyS : y ∉ X.S := X.T_not_S hyT
        have : y ∈ X.TAtt x :=
          X.mem_TAtt.2 ⟨P.mem_att_of_adj (P.mem_comp_self hxV) hxy hyR, hyS⟩
        exact X.mem_Wg.2 (Or.inr (Or.inr (X.mem_U.2 ⟨x, hxG, this⟩)))
    · have hyc : y ∈ P.comp X.R x := P.mem_comp_of_adj (P.mem_comp_self hxV) hxy hyR
      have hS := X.SAtt_eq_of_mem_comp hyc
      have hyV : y ∈ P.verts \ X.R := P.comp_subset _ _ hyc
      refine X.mem_Wg.2 (Or.inr (Or.inl ?_))
      rw [X.mem_GComp, hS]
      exact ⟨hyV, hsub, hne, hna, hnm⟩
  · exact absurd hxU' hxU
end TYSet
end PGraph
end GNW
end

-- === MOD 17: GNW.PlanarTYGroup ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} {P : PGraph V}
namespace TYSet
variable (X : P.TYSet)
lemma arc_sub_S {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V} (hz : z ∈ X.arc a m) :
    z ∈ X.S := by
  obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 hz
  exact X.c_mem_S (by omega) (by omega)
lemma GComp_not_T {a m : ℕ} {z : V} (hz : z ∈ X.GComp a m) : z ∉ X.T := fun hT =>
  (Finset.mem_sdiff.1 (X.mem_GComp.1 hz).1).2 (X.mem_R.2 (Or.inr hT))
lemma mem_U_of_T_Wg {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V} (hT : z ∈ X.T)
    (hW : z ∈ X.Wg a m) : z ∈ X.U a m := by
  rcases X.mem_Wg.1 hW with h | h | h
  · exact absurd (X.arc_sub_S ha hm h) (X.T_not_S hT)
  · exact absurd hT (X.GComp_not_T h)
  · exact h
lemma c_mem_Wg {a m t : ℕ} (h1 : a ≤ t) (h2 : t ≤ m) : X.c t ∈ X.Wg a m :=
  X.mem_Wg.2 (Or.inl (X.c_mem_arc h1 h2))
lemma Jd_K_iff {a m : ℕ} {x y : V} :
    (X.Jd a m).K x y ↔ P.adj x y ∧ x ∈ X.Wg a m ∧ y ∈ X.Wg a m := Iff.rfl
lemma Jd_K_c {a m t : ℕ} (h1 : a ≤ t) (h2 : t < m) : (X.Jd a m).K (X.c t) (X.c (t + 1)) :=
  X.Jd_K_iff.2 ⟨X.c_adj t, X.c_mem_Wg h1 h2.le, X.c_mem_Wg (by omega) h2⟩
lemma mem_GComp_of_mem_comp {a m : ℕ} {w x : V} (hw : w ∈ X.GComp a m)
    (hx : x ∈ P.comp X.R w) : x ∈ X.GComp a m := by
  have h := X.mem_GComp.1 hw
  rw [X.mem_GComp, X.SAtt_eq_of_mem_comp hx]
  exact ⟨P.comp_subset _ _ hx, h.2⟩
lemma mem_Wg_of_mem_comp {a m : ℕ} {w x : V} (hw : w ∈ X.GComp a m)
    (hx : x ∈ P.comp X.R w) : x ∈ X.Wg a m :=
  X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp_of_mem_comp hw hx)))
lemma J_faceSeq {a m t : ℕ} (ht : a + t ≤ m) :
    (X.J a m).faceSeq (X.c a) (X.c (a + 1)) t = X.c (a + t) :=
  P.tyf_restrict_faceSeq_seg (X.Jd a m) X.u0 X.v0 (fun _ h1 h2 => X.Jd_K_c h1 h2) t ht
lemma J_reachIn_of {a m : ℕ} {x y : V} (h : P.ReachIn ↑(X.Wg a m) x y) :
    (X.J a m).ReachIn ↑(X.Wg a m) x y := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail ⟨X.Jd_K_iff.2 ⟨hbc.1, hbc.2.1, hbc.2.2⟩, hbc.2.1, hbc.2.2⟩
lemma reach_arc {a m t : ℕ} (h1 : a ≤ t) (h2 : t ≤ m) :
    P.ReachIn ↑(X.Wg a m) (X.c a) (X.c t) := by
  induction t with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact P.reachIn_refl _ _
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]; exact P.reachIn_refl _ _
    · exact P.reachIn_trans (ih (by omega) (by omega))
        (P.reachIn_of_adj (X.c_adj t) (X.c_mem_Wg (by omega) (by omega)) (X.c_mem_Wg (by omega) h2))
lemma reach_U {a m : ℕ} {z : V} (hz : z ∈ X.U a m) :
    P.ReachIn ↑(X.Wg a m) (X.c a) z := by
  obtain ⟨w, hw, hzw⟩ := X.mem_U.1 hz
  obtain ⟨-, w', hw', hw'z⟩ := P.mem_att.1 (X.mem_TAtt.1 hzw).1
  have hG := X.mem_GComp.1 hw
  obtain ⟨y, hy⟩ := hG.2.2.1
  have hyI := Finset.mem_Icc.1 (hG.2.1 hy)
  obtain ⟨-, w'', hw'', hw''y⟩ := P.mem_att.1 (X.mem_SAtt.1 hy).2.2
  have hzW : z ∈ X.Wg a m := X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hsub : (↑(P.comp X.R w) : Set V) ⊆ ↑(X.Wg a m) := fun x hx => X.mem_Wg_of_mem_comp hw hx
  refine P.reachIn_trans (X.reach_arc hyI.1 hyI.2) ?_
  refine P.reachIn_trans (P.reachIn_of_adj (P.adj_symm hw''y) (X.c_mem_Wg hyI.1 hyI.2)
    (X.mem_Wg_of_mem_comp hw hw'')) ?_
  refine P.reachIn_trans (P.reachIn_mono hsub (P.reachIn_of_mem_comp hw'' hw')) ?_
  exact P.reachIn_of_adj hw'z (X.mem_Wg_of_mem_comp hw hw') hzW
lemma merged_c_succ (D : P.SubData) (t : ℕ) : ∃ b, P.Merged D X.u0 X.v0 b (X.c (t + 1)) :=
  ⟨_, P.merged_dartSeq D X.u0 X.v0 t⟩
lemma merged_c_zero (D : P.SubData) : ∃ b, P.Merged D X.u0 X.v0 b (X.c 0) := by
  obtain ⟨b, hb⟩ := X.merged_c_succ D (X.n - 1)
  have hn : X.n - 1 + 1 = X.n := by have := X.hC.three_le; omega
  rw [hn, X.c_n] at hb
  exact ⟨b, hb⟩
lemma merged_of_path (D : P.SubData) {l : List V} {x y : V} (hp : P.IsPathFT l x y)
    (hx : ∃ b, P.Merged D X.u0 X.v0 b x) (hdrop : ∀ z ∈ l.dropLast, z ∉ D.W) :
    ∃ b, P.Merged D X.u0 X.v0 b y := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.1 hp.2.1
  exact P.tyf_merged_along D X.hC.1 L b x hb hp.1.isChain hdrop y hp.2.2
lemma merged_U {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) (hU : (X.U a m).card ≤ 2)
    {z : V} (hz : z ∈ X.U a m) : ∃ u, P.Merged (X.Jd a m) X.u0 X.v0 u z := by
  have hzT : z ∈ X.T := X.U_sub_T hz
  obtain ⟨T1, T2, hTeq, hp1, hp2⟩ := X.hT.exists_split hzT
  have hnd : (T1 ++ z :: T2).Nodup := hTeq ▸ X.hT.1.nodup
  obtain ⟨-, hnd2, hdisj⟩ := List.nodup_append.1 hnd
  have hzT2 : z ∉ T2 := (List.nodup_cons.1 hnd2).1
  have hnotW : ∀ y ∈ X.T, y ∉ X.U a m → y ∉ (X.Jd a m).W := fun y hy hyU hyW =>
    hyU (X.mem_U_of_T_Wg ha hm hy hyW)
  by_cases h1 : ∃ y ∈ T1, y ∈ X.U a m
  ·
    obtain ⟨y0, hy0T1, hy0U⟩ := h1
    refine X.merged_of_path (X.Jd a m) hp2.reverse (X.merged_c_succ (X.Jd a m) X.j) ?_
    intro y hy
    rw [List.reverse_cons, List.dropLast_concat, List.mem_reverse] at hy
    refine hnotW y (by rw [hTeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)) ?_
    intro hyU
    have hzy0 : z ≠ y0 := fun h => hdisj y0 hy0T1 z (List.mem_cons_self) h.symm
    have hzy : z ≠ y := fun h => hzT2 (h ▸ hy)
    have hy0y : y0 ≠ y := hdisj y0 hy0T1 y (List.mem_cons_of_mem _ hy)
    have h3 : ({z, y0, y} : Finset V) ⊆ X.U a m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({z, y0, y} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨z, y0, y, hzy0, hzy, hy0y, rfl⟩
    have := Finset.card_le_card h3
    omega
  ·
    refine X.merged_of_path (X.Jd a m) hp1 (X.merged_c_zero (X.Jd a m)) ?_
    intro y hy
    rw [List.dropLast_concat] at hy
    exact hnotW y (by rw [hTeq]; exact List.mem_append_left _ hy) (fun hyU => h1 ⟨y, hy, hyU⟩)
lemma U_onFace {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) {z : V} (hz : z ∈ X.U a m) :
    (X.J a m).OnFace (X.c a) (X.c (a + 1)) z := by
  obtain ⟨u, hu⟩ := X.merged_U ha hm hU hz
  obtain ⟨w, hw, hzw⟩ := X.mem_U.1 hz
  obtain ⟨-, w', hw', hw'z⟩ := P.mem_att.1 (X.mem_TAtt.1 hzw).1
  have hzW : z ∈ X.Wg a m := X.mem_Wg.2 (Or.inr (Or.inr hz))
  exact P.merged_onFace (X.Jd a m) X.hC.1 (X.Jd_K_c le_rfl ham)
    (P.merged_dartSeq (X.Jd a m) X.u0 X.v0 a) hu hzW
    ⟨w', X.Jd_K_iff.2 ⟨P.adj_symm hw'z, hzW, X.mem_Wg_of_mem_comp hw hw'⟩⟩
    (X.J_reachIn_of (X.reach_U hz))
lemma J_segInj {a m : ℕ} (ham : a ≤ m) (hm : m ≤ X.j) :
    (X.J a m).SegInj (X.c a) (X.c (a + 1)) 0 (m - a) := by
  intro s t _ hs _ ht h
  rw [X.J_faceSeq (t := s) (by omega), X.J_faceSeq (t := t) (by omega)] at h
  have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h
  omega
lemma arcSet_sub_faceSeg {a m : ℕ} (ham : a ≤ m) :
    X.ArcSet a m ⊆ (X.J a m).faceSeg (X.c a) (X.c (a + 1)) 0 (m - a) := by
  rintro z ⟨t, h1, h2, rfl⟩
  refine ⟨t - a, Nat.zero_le _, by omega, ?_⟩
  rw [X.J_faceSeq (t := t - a) (by omega)]
  congr 1; omega
lemma arcSet_sub_onFace {a m : ℕ} :
    X.ArcSet a m ⊆ {z | (X.J a m).OnFace (X.c a) (X.c (a + 1)) z} := by
  rintro z ⟨t, h1, h2, rfl⟩
  refine ⟨t - a, ?_⟩
  rw [X.J_faceSeq (t := t - a) (by omega)]
  congr 1; omega
lemma T_not_faceSeg {a m : ℕ} (ham : a ≤ m) (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V}
    (hz : z ∈ X.T) : z ∉ (X.J a m).faceSeg (X.c a) (X.c (a + 1)) 0 (m - a) := by
  rintro ⟨t, -, ht, rfl⟩
  rw [X.J_faceSeq (t := t) (by omega)] at hz
  exact X.T_not_S hz (X.c_mem_S (by omega) (by omega))
lemma U_eq_pair {a m : ℕ} (hU : (X.U a m).card ≤ 2) (hne : (X.U a m).Nonempty) :
    ∃ z₁ z₂, X.U a m = {z₁, z₂} := by
  obtain ⟨z₁, hz₁⟩ := hne
  by_cases h : ∃ z₂ ∈ X.U a m, z₂ ≠ z₁
  · obtain ⟨z₂, hz₂, hne⟩ := h
    refine ⟨z₁, z₂, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair_eq_two_iff.2 (Ne.symm hne)]; exact hU
  · refine ⟨z₁, z₁, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
    constructor
    · intro hx; by_contra hx'; exact h ⟨x, hx, hx'⟩
    · rintro rfl; exact hz₁
theorem grp_path_exists_aux0 {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) (hJ : TYIIbProp (X.J a m) ∧ TYI0Prop (X.J a m)) :
    ∃ l, (X.J a m).IsPathFT l (X.c a) (X.c m) ∧ (∀ z ∈ X.U a m, z ∉ l) ∧
      (X.J a m).IsTutte (l.toFinset ∪ X.U a m) ∧
      (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.ArcSet a m) := by
  have h0 : (X.J a m).adj (X.c a) (X.c (a + 1)) := X.Jd_K_c le_rfl ham
  have hend : (X.J a m).faceSeq (X.c a) (X.c (a + 1)) (m - a) = X.c m := by
    rw [X.J_faceSeq (t := m - a) (by omega)]; congr 1; omega
  rcases (X.U a m).eq_empty_or_nonempty with hE | hne
  ·
    have hxy : X.c a ≠ X.c m := fun h => by
      have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h
      omega
    obtain ⟨l, hl, hT, hC⟩ := hJ.2 h0 ⟨0, rfl⟩ (X.c_mem_Wg ham.le le_rfl) ⟨m - a, hend⟩ hxy
      (X.J_reachIn_of (X.reach_arc ham.le le_rfl))
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · intro z hz; rw [hE] at hz; simp at hz
    · rw [hE, Finset.union_empty]; exact hT
    · rw [hE, Finset.union_empty]; exact hC.mono X.arcSet_sub_onFace
  ·
    obtain ⟨z₁, z₂, hpair⟩ := X.U_eq_pair hU hne
    have hz₁ : z₁ ∈ X.U a m := by rw [hpair]; simp
    have hz₂ : z₂ ∈ X.U a m := by rw [hpair]; simp
    obtain ⟨l, hl, hl₁, hl₂, hT, hC⟩ := hJ.1 h0 (show (0 : ℕ) < m - a by omega)
      (X.J_segInj ham.le hm) (X.U_onFace ham ha hm hU hz₁)
      (X.U_onFace ham ha hm hU hz₂) (X.T_not_faceSeg ham.le ha hm (X.U_sub_T hz₁))
      (X.T_not_faceSeg ham.le ha hm (X.U_sub_T hz₂))
    rw [hend] at hl
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · intro z hz
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [hpair]; exact hT
    · rw [hpair]; exact hC.mono (X.arcSet_sub_faceSeg ham.le)
lemma controls_Ctl {a m : ℕ} {l : List V}
    (hEx : ∀ z ∈ X.Wg a m, z ∈ X.Ex → z ∈ X.U a m)
    (h : (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.ArcSet a m)) :
    (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.Ctl a m) := by
  unfold Ctl
  rw [controls_union]
  refine ⟨h, (X.J a m).controls_of_disjoint ?_⟩
  intro z hz hzJ
  have hzW : z ∈ X.Wg a m := (Finset.mem_sdiff.1 hzJ).1
  exact (Finset.mem_sdiff.1 hzJ).2 (Finset.mem_union_right _ (hEx z hzW hz))
theorem grp_path_exists_aux {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) (hJ : TYIIbProp (X.J a m) ∧ TYI0Prop (X.J a m))
    (hEx : ∀ z ∈ X.Wg a m, z ∈ X.Ex → z ∈ X.U a m) : ∃ l, X.GrpPathSpec a m l := by
  obtain ⟨l, h1, h2, h3, h4⟩ := X.grp_path_exists_aux0 ham ha hm hU hJ
  exact ⟨l, h1, h2, h3, X.controls_Ctl hEx h4⟩
theorem grp_path_exists {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hJ : TYIIbProp (X.J (X.nxt m) m) ∧ TYI0Prop (X.J (X.nxt m) m))
    (hEx : ∀ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex → z ∈ X.U (X.nxt m) m) :
    ∃ l, X.GrpPathSpec (X.nxt m) m l := by
  have hga := X.mem_grp.1 (X.nxt_mem_grp hg)
  exact X.grp_path_exists_aux hga.2.1 hga.1 hm.2.1 (X.U_card hm him hg) hJ hEx
end TYSet
end PGraph
end GNW
end

-- === MOD 18: GNW.PlanarTYTile ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} {P : PGraph V}
namespace TYSet
variable (X : P.TYSet)
public noncomputable def pathOf (m : ℕ) : List V :=
  if h : X.IsCut m ∧ X.i < m ∧ (X.grp m).Nonempty ∧ X.GrpOK then
    Classical.choose (h.2.2.2 m h.1 h.2.1 h.2.2.1)
  else [X.c m]
lemma pathOf_spec {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hJ : X.GrpOK) : X.GrpPathSpec (X.nxt m) m (X.pathOf m) := by
  unfold pathOf
  rw [dif_pos ⟨hm, him, hg, hJ⟩]
  exact Classical.choose_spec (hJ m hm him hg)
public noncomputable def tile (m : ℕ) : List V :=
  if h : X.i < m then
    (if (X.grp m).Nonempty then (X.pathOf m).reverse.dropLast else [X.c m]) ++ tile (X.nxt m)
  else [X.c X.i]
termination_by m
decreasing_by exact X.nxt_lt (by omega)
lemma tile_dropLast_append {α : Type*} {l₁ l₂ : List α} {v : α} (h₁ : l₁.getLast? = some v)
    (h₂ : l₂.head? = some v) : l₁.dropLast ++ l₂ = l₁ ++ l₂.tail := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂
  simp
lemma tile_lt {m : ℕ} (h : X.i < m) :
    X.tile m = (if (X.grp m).Nonempty then (X.pathOf m).reverse.dropLast else [X.c m]) ++
      X.tile (X.nxt m) := by
  rw [tile, dif_pos h]
lemma tile_not_lt {m : ℕ} (h : ¬ X.i < m) : X.tile m = [X.c X.i] := by
  rw [tile, dif_neg h]
lemma tile_pathOf_mem (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {z : V} (hz : z ∈ X.pathOf m) :
    (∃ t, X.nxt m ≤ t ∧ t ≤ m ∧ X.c t = z) ∨ z ∈ X.GComp (X.nxt m) m := by
  have hs := X.pathOf_spec hm him hg hJ
  have hW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
  rcases X.mem_Wg.1 hW with h | h | h
  · exact Or.inl (X.mem_arc.1 h)
  · exact Or.inr h
  · exact absurd hz (hs.2.1 z h)
lemma tile_below_cases (hJ : X.GrpOK) {a : ℕ} {x : V}
    (h : (∃ y, X.IsCut y ∧ y ≤ a ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ a ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m')) :
    (∃ t, X.i ≤ t ∧ t ≤ a ∧ X.c t = x) ∨ (∃ m', m' ≤ a ∧ x ∈ X.GComp (X.nxt m') m') := by
  rcases h with ⟨y, hy, hya, rfl⟩ | ⟨m', hm', him', hm'a, hg, hx⟩
  · exact Or.inl ⟨y, hy.1, hya, rfl⟩
  · rcases X.tile_pathOf_mem hJ hm' him' hg hx with ⟨t, h1, h2, h3⟩ | h
    · exact Or.inl ⟨t, le_trans (X.nxt_cut hm' him').2 h1, le_trans h2 hm'a, h3⟩
    · exact Or.inr ⟨m', hm'a, h⟩
lemma tile_c_not_GComp {t a m : ℕ} (h1 : X.i ≤ t) (h2 : t ≤ X.j) : X.c t ∉ X.GComp a m := by
  intro h
  have hR : X.c t ∈ X.R := X.mem_R.2 (Or.inl (X.c_mem_S h1 h2))
  exact (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).2 hR
lemma tile_GComp_disj {a m a' m' : ℕ} (h : m' ≤ a) {z : V} (hz : z ∈ X.GComp a m)
    (hz' : z ∈ X.GComp a' m') : False := by
  obtain ⟨-, hsub, hne, hna, -⟩ := X.mem_GComp.1 hz
  obtain ⟨-, hsub', -, -, -⟩ := X.mem_GComp.1 hz'
  have hs : X.SAtt z ⊆ {a} := by
    intro p hp
    have h1 := Finset.mem_Icc.1 (hsub hp)
    have h2 := Finset.mem_Icc.1 (hsub' hp)
    rw [Finset.mem_singleton]; omega
  rcases Finset.subset_singleton_iff.1 hs with h0 | h0
  · exact hne.ne_empty h0
  · exact hna h0
theorem tile_spec (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) :
    P.IsPathFT (X.tile m) (X.c m) (X.c X.i) ∧
    (∀ x ∈ X.tile m, (∃ y, X.IsCut y ∧ y ≤ m ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m')) ∧
    (∀ y, X.i ≤ y → y ≤ m →
      (X.IsCut y ∧ X.c y ∈ X.tile m ∧
        (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile m)) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ X.nxt m' < y ∧ y < m' ∧
        ∀ z ∈ X.pathOf m', z ∈ X.tile m)) := by
  revert hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases him : X.i < m
  swap
  ·
    have hmi : m = X.i := le_antisymm (not_lt.1 him) hm.1
    subst hmi
    rw [X.tile_not_lt him]
    refine ⟨isPathFT_singleton (X.c_mem_verts _), ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact Or.inl ⟨X.i, hm, le_rfl, hx⟩
    · intro y h1 h2
      have hy : y = X.i := le_antisymm h2 h1
      subst hy
      exact Or.inl ⟨hm, List.mem_singleton_self _, fun h => absurd h (lt_irrefl _)⟩
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) him
  obtain ⟨ha, hia⟩ := X.nxt_cut hm him
  have ham : X.nxt m < m := X.nxt_lt hm0
  have hmj : m ≤ X.j := hm.2.1
  obtain ⟨P1, P2, P3⟩ := ih (X.nxt m) ham ha
  have hsuf : ∀ z ∈ X.tile (X.nxt m), z ∈ X.tile m := fun z hz => by
    rw [X.tile_lt him]; exact List.mem_append_right _ hz
  have lift2 : ∀ x ∈ X.tile (X.nxt m), (∃ y, X.IsCut y ∧ y ≤ m ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m') := by
    intro x hx
    rcases P2 x hx with ⟨y, h1, h2, h3⟩ | ⟨m', h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨y, h1, by omega, h3⟩
    · exact Or.inr ⟨m', h1, h2, by omega, h4, h5⟩
  have lift3 : ∀ y, X.i ≤ y → y ≤ X.nxt m →
      (X.IsCut y ∧ X.c y ∈ X.tile m ∧
        (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile m)) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ X.nxt m' < y ∧ y < m' ∧
        ∀ z ∈ X.pathOf m', z ∈ X.tile m) := by
    intro y hy1 hya
    rcases P3 y hy1 hya with ⟨h1, h2, h3⟩ | ⟨m', h1, h2, h3, h4, h5, h6, h7⟩
    · exact Or.inl ⟨h1, hsuf _ h2, fun h h' z hz => hsuf _ (h3 h h' z hz)⟩
    · exact Or.inr ⟨m', h1, h2, by omega, h4, h5, h6, fun z hz => hsuf _ (h7 z hz)⟩
  by_cases hg : (X.grp m).Nonempty
  ·
    have hs := X.pathOf_spec hm him hg hJ
    have hp : P.IsPathFT (X.pathOf m) (X.c (X.nxt m)) (X.c m) := IsPathFT.of_restrict hs.1
    have htm : X.tile m = (X.pathOf m).reverse.dropLast ++ X.tile (X.nxt m) := by
      rw [X.tile_lt him, if_pos hg]
    have hdisj : ∀ z, z ∈ (X.pathOf m).reverse → z ∈ X.tile (X.nxt m) → z = X.c (X.nxt m) := by
      intro z hz1 hz2
      rw [List.mem_reverse] at hz1
      rcases X.tile_below_cases hJ (P2 z hz2) with ⟨t, ht1, ht2, rfl⟩ | ⟨m', hm'a, hz'⟩
      · rcases X.tile_pathOf_mem hJ hm him hg hz1 with ⟨s, hs1, hs2, hst⟩ | hG
        · have hst' := (X.c_eq_iff (by omega) (by omega)).1 hst
          have htn : t = X.nxt m := by omega
          rw [htn]
        · exact absurd hG (X.tile_c_not_GComp ht1 (by omega))
      · rcases X.tile_pathOf_mem hJ hm him hg hz1 with ⟨s, hs1, hs2, rfl⟩ | hG
        · exact absurd hz' (X.tile_c_not_GComp (by omega) (by omega))
        · exact (X.tile_GComp_disj hm'a hG hz').elim
    have hpath : P.IsPathFT (X.tile m) (X.c m) (X.c X.i) := by
      rw [htm, tile_dropLast_append hp.reverse.getLast? P1.head?]
      exact P.isPathFT_append hp.reverse P1 hdisj
    have hpsub : ∀ z ∈ X.pathOf m, z ∈ X.tile m := by
      intro z hz
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hp.reverse.getLast?
      have hz' : z ∈ ys ++ [X.c (X.nxt m)] := by rw [← hys]; exact List.mem_reverse.2 hz
      rcases List.mem_append.1 hz' with h | h
      · rw [htm, hys, List.dropLast_concat]; exact List.mem_append_left _ h
      · rw [List.mem_singleton] at h; rw [h]; exact hsuf _ P1.first_mem
    refine ⟨hpath, ?_, ?_⟩
    · intro x hx
      rw [htm] at hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inr ⟨m, hm, him, le_rfl, hg,
          List.mem_reverse.1 ((List.dropLast_sublist _).subset h)⟩
      · exact lift2 x h
    · intro y hy1 hy2
      by_cases hya : y ≤ X.nxt m
      · exact lift3 y hy1 hya
      · by_cases hym : y < m
        · exact Or.inr ⟨m, hm, him, le_rfl, hg, by omega, hym, hpsub⟩
        · have hy : y = m := by omega
          rw [hy]
          exact Or.inl ⟨hm, hpath.first_mem, fun _ _ => hpsub⟩
  ·
    have hnm : X.nxt m = m - 1 := X.nxt_eq_pred hg
    have htm : X.tile m = X.c m :: X.tile (X.nxt m) := by
      rw [X.tile_lt him, if_neg hg, List.singleton_append]
    have hnot : X.c m ∉ X.tile (X.nxt m) := by
      intro h
      rcases X.tile_below_cases hJ (P2 _ h) with ⟨t, ht1, ht2, ht⟩ | ⟨m', hm'a, hz'⟩
      · have := (X.c_eq_iff (by omega) hmj).1 ht
        omega
      · exact X.tile_c_not_GComp hm.1 hmj hz'
    have hadj : P.adj (X.c m) (X.c (X.nxt m)) := by
      have h := X.c_adj (X.nxt m)
      rw [show X.nxt m + 1 = m by omega] at h
      exact P.adj_symm h
    have hpath : P.IsPathFT (X.tile m) (X.c m) (X.c X.i) := by
      rw [htm]; exact P1.cons hadj hnot
    refine ⟨hpath, ?_, ?_⟩
    · intro x hx
      rw [htm, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl ⟨m, hm, le_rfl, rfl⟩
      · exact lift2 x h
    · intro y hy1 hy2
      by_cases hya : y ≤ X.nxt m
      · exact lift3 y hy1 hya
      · have hy : y = m := by omega
        rw [hy]
        exact Or.inl ⟨hm, hpath.first_mem, fun _ h => absurd h hg⟩
end TYSet
end PGraph
end GNW
end

-- === MOD 19: GNW.PlanarTYFinal ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} {P : PGraph V}
namespace TYSet
variable (X : P.TYSet)
lemma fin_arc_sub {m : ℕ} (hm : X.IsCut m) (him : X.i < m) {z : V}
    (hz : z ∈ X.arc (X.nxt m) m) : z ∈ X.S := by
  obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 hz
  have := (X.nxt_cut hm him).2
  exact X.c_mem_S (by omega) (by have := hm.2.1; omega)
lemma fin_pathOf_mem (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {z : V} (hz : z ∈ X.pathOf m) : z ∈ X.arc (X.nxt m) m ∨ z ∈ X.GComp (X.nxt m) m := by
  have hs := X.pathOf_spec hm him hg hJ
  have hW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
  have hU : z ∉ X.U (X.nxt m) m := fun h => hs.2.1 z h hz
  rcases X.mem_Wg.1 hW with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hU
lemma GComp_not_R {a m : ℕ} {z : V} (h : z ∈ X.GComp a m) : z ∉ X.R :=
  (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).2
public noncomputable def L : List V := X.T ++ X.tile X.j
lemma mem_L {z : V} : z ∈ X.L ↔ z ∈ X.T ∨ z ∈ X.tile X.j := by
  unfold L; exact List.mem_append
lemma mem_L_toFinset {z : V} : z ∈ X.L.toFinset ↔ z ∈ X.T ∨ z ∈ X.tile X.j := by
  rw [List.mem_toFinset]; exact X.mem_L
lemma tile_not_T (hJ : X.GrpOK) {z : V} (hz : z ∈ X.tile X.j) : z ∉ X.T := by
  intro hT
  have hS := X.T_not_S hT
  rcases (X.tile_spec hJ X.cut_j).2.1 z hz with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
  · exact hS (X.c_mem_S hy.1 hy.2.1)
  · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
    · exact hS (X.fin_arc_sub hm' him' h)
    · exact X.GComp_not_R h (X.mem_R.2 (Or.inr hT))
theorem L_path (hJ : X.GrpOK) : P.IsPathFT X.L (X.c 0) (X.c X.i) :=
  P.tyf_isPathFT_append_edge X.hT (X.tile_spec hJ X.cut_j).1 (P.adj_symm (X.c_adj X.j))
    (fun _ hz hz' => X.tile_not_T hJ hz' hz)
theorem L_usesEdge (hJ : X.GrpOK) : UsesEdge X.L (X.c X.j) (X.c (X.j + 1)) := by
  have h := usesEdge_append_of_getLast_head X.hT.getLast? (X.tile_spec hJ X.cut_j).1.head?
  exact h.symm
public def OnTile (m : ℕ) : Prop :=
  X.IsCut m ∧ X.i < m ∧ (X.grp m).Nonempty ∧ ∀ z ∈ X.pathOf m, z ∈ X.tile X.j
lemma onTile_of_cut (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty) :
    X.OnTile m := by
  refine ⟨hm, him, hg, ?_⟩
  rcases (X.tile_spec hJ X.cut_j).2.2 m hm.1 hm.2.1 with ⟨-, -, hh⟩ | ⟨m'', -, -, -, hg'', h1, h2, -⟩
  · exact hh him hg
  · exact absurd hm (X.not_cut_inside hg'' h1 h2)
lemma fin_inter (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) :
    X.L.toFinset ∩ X.Wg (X.nxt m) m = (X.pathOf m).toFinset ∪ X.U (X.nxt m) m := by
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  have tspec := X.tile_spec hJ X.cut_j
  have hnm := X.nxt_lt (show 0 < m by omega)
  ext z
  rw [Finset.mem_inter, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  constructor
  · rintro ⟨hzL, hzW⟩
    rcases X.mem_L.1 hzL with hzT | hzt
    · right
      rcases X.mem_Wg.1 hzW with h | h | h
      · exact absurd (X.fin_arc_sub hcut him h) (X.T_not_S hzT)
      · exact absurd (X.mem_R.2 (Or.inr hzT)) (X.GComp_not_R h)
      · exact h
    · left
      rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · have hyS : X.c y ∈ X.S := X.c_mem_S hy.1 hy.2.1
        rcases X.mem_Wg.1 hzW with h | h | h
        · obtain ⟨t, ht1, ht2, ht⟩ := X.mem_arc.1 h
          have hty : t = y := (X.c_eq_iff (by have := hcut.2.1; omega) hy.2.1).1 ht
          subst hty
          rcases Nat.lt_or_ge (X.nxt m) t with h1 | h1
          · rcases Nat.lt_or_ge t m with h2 | h2
            · exact absurd hy (X.not_cut_inside hg h1 h2)
            · have : t = m := by omega
              subst this; exact hs.1.last_mem
          · have : t = X.nxt m := by omega
            rw [this]; exact hs.1.first_mem
        · exact absurd (X.mem_R.2 (Or.inl hyS)) (X.GComp_not_R h)
        · exact absurd hyS (X.T_not_S (X.U_sub_T h))
      · by_cases hmm : m' = m
        · subst hmm; exact hz'
        · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with hA | hG
          · rcases X.mem_Wg.1 hzW with hA2 | hG2 | hU2
            · obtain ⟨t, ht1, ht2, rfl⟩ := X.mem_arc.1 hA
              obtain ⟨s, hs1, hs2, hst⟩ := X.mem_arc.1 hA2
              have hm'j := hm'.2.1
              have hmj := hcut.2.1
              have hts : s = t := (X.c_eq_iff (by omega) (by omega)).1 hst
              subst hts
              rcases Nat.lt_or_gt_of_ne hmm with hlt | hgt
              · have := X.cut_le_nxt hm' hg hlt
                have : s = X.nxt m := by omega
                rw [this]; exact hs.1.first_mem
              · have := X.cut_le_nxt hcut hg' hgt
                have : s = m := by omega
                rw [this]; exact hs.1.last_mem
            · exact absurd (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' hA))) (X.GComp_not_R hG2)
            · exact absurd (X.fin_arc_sub hm' him' hA) (X.T_not_S (X.U_sub_T hU2))
          · exfalso
            rcases X.mem_Wg.1 hzW with hA2 | hG2 | hU2
            · exact X.GComp_not_R hG (X.mem_R.2 (Or.inl (X.fin_arc_sub hcut him hA2)))
            · obtain ⟨-, h1, ⟨y0, hy0⟩, -, -⟩ := X.mem_GComp.1 hG
              obtain ⟨-, h1', -, h3', h4'⟩ := X.mem_GComp.1 hG2
              rcases Nat.lt_or_gt_of_ne hmm with hlt | hgt
              · have hle := X.cut_le_nxt hm' hg hlt
                apply h3'
                rw [Finset.eq_singleton_iff_unique_mem]
                have key : ∀ y ∈ X.SAtt z, y = X.nxt m := by
                  intro y hy
                  have a1 := Finset.mem_Icc.1 (h1 hy)
                  have a2 := Finset.mem_Icc.1 (h1' hy)
                  omega
                exact ⟨key y0 hy0 ▸ hy0, key⟩
              · have hle := X.cut_le_nxt hcut hg' hgt
                apply h4'
                rw [Finset.eq_singleton_iff_unique_mem]
                have key : ∀ y ∈ X.SAtt z, y = m := by
                  intro y hy
                  have a1 := Finset.mem_Icc.1 (h1 hy)
                  have a2 := Finset.mem_Icc.1 (h1' hy)
                  omega
                exact ⟨key y0 hy0 ▸ hy0, key⟩
            · exact X.GComp_not_R hG (X.mem_R.2 (Or.inr (X.U_sub_T hU2)))
  · rintro (hz | hz)
    · have hzW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
      exact ⟨X.mem_L.2 (Or.inr (hsub z hz)), hzW⟩
    · exact ⟨X.mem_L.2 (Or.inl (X.U_sub_T hz)), X.mem_Wg.2 (Or.inr (Or.inr hz))⟩
lemma fin_face_cases {w : V} (hw : w ∈ P.faceSeg X.u0 X.v0 X.i X.n) (hwR : w ∉ X.R) :
    ∃ t, X.j + 1 < t ∧ t < X.n ∧ w = X.c t := by
  obtain ⟨t, h1, h2, rfl⟩ := hw
  refine ⟨t, ?_, ?_, rfl⟩
  · by_contra h
    rcases Nat.lt_or_ge t (X.j + 1) with h3 | h3
    · exact hwR (X.mem_R.2 (Or.inl (X.c_mem_S h1 (by omega))))
    · have : t = X.j + 1 := by omega
      subst this
      exact hwR (X.mem_R.2 (Or.inr X.hT.last_mem))
  · by_contra h
    have : t = X.n := by omega
    subst this
    have h0 : X.c X.n ∈ X.T := by rw [X.c_n]; exact X.hT.first_mem
    exact hwR (X.mem_R.2 (Or.inr h0))
lemma fin_caseA (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) {u : V} (huW : u ∈ X.Wg (X.nxt m) m)
    (huL : u ∉ X.L.toFinset) :
    (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
  have hm' := hm
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  set a := X.nxt m with ha
  set Xb : Finset V := insert (X.c a) (insert (X.c m) (X.U a m)) with hXb
  have hXW : Xb ⊆ X.Wg a m := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc le_rfl (X.nxt_lt (by omega)).le))
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc (X.nxt_lt (by omega)).le le_rfl))
    · exact X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hbd : ∀ {x y : V}, P.adj x y → x ∈ (X.Jd a m).W → x ∉ Xb → (X.Jd a m).K x y :=
    fun hxy hx hxX => ⟨hxy, hx, X.Wg_closed hcut him hg hx hxX hxy⟩
  have hXL : Xb ⊆ X.L.toFinset := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.first_mem))
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.last_mem))
    · exact X.mem_L_toFinset.2 (Or.inl (X.U_sub_T hz))
  obtain ⟨hc, hatt⟩ := P.comp_att_restrict (X.Jd a m) Xb hXW hbd hXL
    (u := u) (Finset.mem_sdiff.2 ⟨huW, huL⟩)
  have e : X.L.toFinset ∩ (X.Jd a m).W = (X.pathOf m).toFinset ∪ X.U a m := X.fin_inter hJ hm'
  rw [e] at hc hatt
  have huS' : u ∈ (X.J a m).verts \ ((X.pathOf m).toFinset ∪ X.U a m) := by
    refine Finset.mem_sdiff.2 ⟨huW, fun h => huL ?_⟩
    have : u ∈ X.L.toFinset ∩ X.Wg a m := by rw [X.fin_inter hJ hm']; exact h
    exact (Finset.mem_inter.1 this).1
  refine ⟨?_, ?_⟩
  · rw [hatt]; exact hs.2.2.1 u huS'
  · rintro ⟨w, hw, hwF⟩
    rw [hatt]
    apply hs.2.2.2 u huS'
    have hwJ : w ∈ (X.J a m).comp ((X.pathOf m).toFinset ∪ X.U a m) u := by
      rw [hc] at hw; exact hw
    refine ⟨w, hwJ, ?_⟩
    have hwW : w ∈ X.Wg a m := (Finset.mem_sdiff.1 ((X.J a m).comp_subset _ _ hwJ)).1
    have hwL : w ∉ X.L.toFinset := P.not_mem_of_mem_comp hw
    rcases X.mem_Wg.1 hwW with h | h | h
    · obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 h
      exact Or.inl ⟨t, h1, h2, rfl⟩
    · exfalso
      have hwR := X.GComp_not_R h
      obtain ⟨t, ht1, ht2, rfl⟩ := X.fin_face_cases hwF hwR
      obtain ⟨hwv, -, hne, -, -⟩ := X.mem_GComp.1 h
      exact X.far_not_mem hwv hne ht1 ht2 (P.mem_comp_self hwv)
    · exact absurd (X.mem_L_toFinset.2 (Or.inl (X.U_sub_T h))) hwL
lemma fin_caseB (hJ : X.GrpOK) {u : V} (huv : u ∈ P.verts) (huL : u ∉ X.L.toFinset)
    (hno : ∀ m, X.OnTile m → u ∉ X.Wg (X.nxt m) m) :
    (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
  have tspec := X.tile_spec hJ X.cut_j
  have cov := tspec.2.2
  have huT : u ∉ X.T := fun h => huL (X.mem_L_toFinset.2 (Or.inl h))
  have hutile : u ∉ X.tile X.j := fun h => huL (X.mem_L_toFinset.2 (Or.inr h))
  have huS : u ∉ X.S := by
    intro hS
    obtain ⟨y, hy1, hy2, rfl⟩ := X.mem_S.1 hS
    rcases cov y hy1 hy2 with ⟨-, hin, -⟩ | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact hutile hin
    · exact hno m' ⟨hm', him', hg', hsub⟩ (X.mem_Wg.2 (Or.inl (X.c_mem_arc h1.le h2.le)))
  have huR : u ∈ P.verts \ X.R :=
    Finset.mem_sdiff.2 ⟨huv, fun h => (X.mem_R.1 h).elim huS huT⟩
  have hSA : ∀ y ∈ X.SAtt u, X.IsCut y ∧ X.c y ∈ X.tile X.j ∧
      (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile X.j) := by
    intro y hy
    obtain ⟨hy1, hy2, -⟩ := X.mem_SAtt.1 hy
    rcases cov y hy1 hy2 with h | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact h
    · exfalso
      have hcut' := (X.nxt_cut hm' him').1
      have hsubI := X.SAtt_sub_of_between hcut' hm' huR hy h1 h2
      apply hno m' ⟨hm', him', hg', hsub⟩
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hsubI, ⟨y, hy⟩, ?_, ?_⟩)))
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
  have hlt : ∀ p ∈ X.SAtt u, ∀ q ∈ X.SAtt u, p < q → False := by
    intro p hp q hq hpq
    obtain ⟨hcq, -, hgrpq⟩ := hSA q hq
    have hpi := (X.mem_SAtt.1 hp).1
    have hpg : p ∈ X.grp q := X.mem_grp.2 ⟨hpi, hpq, u, huR, hp, hq⟩
    have hg : (X.grp q).Nonempty := ⟨p, hpg⟩
    have hiq : X.i < q := by omega
    have hsub := hgrpq hiq hg
    have hnp : X.nxt q ≤ p := X.nxt_le_of_mem_grp hpg
    have hnq := X.nxt_lt (show 0 < q by omega)
    have hcutn := (X.nxt_cut hcq hiq).1
    have hS : X.SAtt u ⊆ Finset.Icc (X.nxt q) q := by
      intro y hy
      rw [Finset.mem_Icc]
      constructor
      · by_contra h
        exact hcutn.2.2 u huR y hy q hq ⟨by omega, hnq⟩
      · by_contra h
        exact hcq.2.2 u huR p hp y hy ⟨hpq, by omega⟩
    apply hno q ⟨hcq, hiq, hg, hsub⟩
    refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hS, ⟨q, hq⟩, ?_, ?_⟩)))
    · intro h; rw [h, Finset.mem_singleton] at hq; omega
    · intro h; rw [h, Finset.mem_singleton] at hp; omega
  have hcard1 : (X.SAtt u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rcases lt_trichotomy p q with h | h | h
    · exact (hlt p hp q hq h).elim
    · exact h
    · exact (hlt q hq p hp h).elim
  have hattL : P.att X.R u ⊆ X.L.toFinset := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact X.mem_L_toFinset.2 (Or.inr (hSA y hy).2.1)
    · exact X.mem_L_toFinset.2 (Or.inl (X.TAtt_mem_T hpT))
  have hdisj : ∀ z ∈ X.L.toFinset, z ∉ P.comp X.R u := by
    intro z hz hzc
    have hzR : z ∉ X.R := P.not_mem_of_mem_comp hzc
    rcases X.mem_L_toFinset.1 hz with hzT | hzt
    · exact hzR (X.mem_R.2 (Or.inr hzT))
    · rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · exact hzR (X.mem_R.2 (Or.inl (X.c_mem_S hy.1 hy.2.1)))
      · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
        · exact hzR (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' h)))
        · apply hno m' (X.onTile_of_cut hJ hm' him' hg')
          have hSAz := X.SAtt_eq_of_mem_comp hzc
          obtain ⟨-, h1, h2, h3, h4⟩ := X.mem_GComp.1 h
          rw [hSAz] at h1 h2 h3 h4
          exact X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, h1, h2, h3, h4⟩)))
  obtain ⟨hcompeq, hatteq⟩ := P.tyf_comp_att_eq_of_att_subset huR hattL hdisj
  have hsplit : P.att X.R u ⊆ (X.SAtt u).image X.c ∪ X.TAtt u := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
    · exact Finset.mem_union_right _ hpT
  have hcard : (P.att X.R u).card ≤ (X.SAtt u).card + (X.TAtt u).card :=
    (Finset.card_le_card hsplit).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  have hT1 : (X.TAtt u).card ≤ 3 := X.hT1 u huR
  rw [hatteq, hcompeq]
  refine ⟨?_, ?_⟩
  · rcases (X.SAtt u).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h, Finset.card_empty] at hcard; omega
    · have hT2 : (X.TAtt u).card ≤ 2 := by
        apply X.hT2 u huR
        obtain ⟨-, -, hpatt⟩ := X.mem_SAtt.1 hp
        obtain ⟨-, w, hw, hwp⟩ := P.mem_att.1 hpatt
        exact ⟨w, hw, Or.inl ⟨X.c p, X.c_mem_S (X.mem_SAtt.1 hp).1 (X.mem_SAtt.1 hp).2.1, hwp⟩⟩
      omega
  · rintro ⟨w, hw, hwF⟩
    obtain ⟨t, ht1, ht2, rfl⟩ := X.fin_face_cases hwF (P.not_mem_of_mem_comp hw)
    have hempty : X.SAtt u = ∅ := by
      by_contra hne
      exact X.far_not_mem huR (Finset.nonempty_iff_ne_empty.2 hne) ht1 ht2 hw
    have hT2 : (X.TAtt u).card ≤ 2 := X.hT2 u huR ⟨X.c t, hw, Or.inr ⟨t, ht1, ht2, rfl⟩⟩
    rw [hempty, Finset.card_empty] at hcard
    omega
theorem fin_tutte_controls (hJ : X.GrpOK) :
    P.IsTutte X.L.toFinset ∧ P.Controls X.L.toFinset (P.faceSeg X.u0 X.v0 X.i X.n) := by
  have key : ∀ u ∈ P.verts \ X.L.toFinset, (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
    intro u hu
    obtain ⟨huv, huL⟩ := Finset.mem_sdiff.1 hu
    by_cases h : ∃ m, X.OnTile m ∧ u ∈ X.Wg (X.nxt m) m
    · obtain ⟨m, hm, huW⟩ := h
      exact X.fin_caseA hJ hm huW huL
    · push_neg at h
      exact X.fin_caseB hJ huv huL h
  exact ⟨fun u hu => (key u hu).1, fun u hu hw => (key u hu).2 hw⟩
end TYSet
public noncomputable def tyDelD (P : PGraph V) (Z : Finset V) : P.SubData where
  W := P.verts \ Z
  K := fun u v => P.adj u v ∧ u ∉ Z ∧ v ∉ Z
  K_symm := fun ⟨h, hu, hv⟩ => ⟨P.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨P.adj_mem h, hu⟩
  W_sub := Finset.sdiff_subset
lemma deleteVerts_eq_tyDelD (P : PGraph V) (Z : Finset V) :
    P.deleteVerts Z = P.restrict (P.tyDelD Z) := rfl
end PGraph
end GNW
end

-- === MOD 20: GNW.PlanarOzekiSplit ===
section
open Classical
namespace GNW
public inductive OzReq (V : Type*)
  | none
  | edge (a b : V)
  | vert (w : V)
namespace OzReq
variable {V : Type*}
public def holds : OzReq V → List V → Prop
  | none, _ => True
  | edge a b, l => UsesEdge l a b
  | vert w, l => w ∈ l
lemma holds.mono {r : OzReq V} {l m : List V} (h : r.holds l) (hlm : l <:+: m) : r.holds m := by
  cases r with
  | none => trivial
  | edge a b => exact UsesEdge.mono h hlm
  | vert w => exact hlm.subset h
end OzReq
lemma pair_infix_split {V : Type*} {a b v : V} {l₂ : List V} :
    ∀ {l₁ : List V}, [a, b] <:+: l₁ ++ v :: l₂ → [a, b] <:+: l₁ ++ [v] ∨ [a, b] <:+: v :: l₂ := by
  intro l₁ h
  induction l₁ with
  | nil => exact Or.inr (by simpa using h)
  | cons c l₁ ih =>
    rw [List.cons_append, List.infix_cons_iff] at h
    rcases h with h | h
    · left
      rw [List.cons_prefix_cons] at h
      obtain ⟨rfl, h⟩ := h
      apply List.IsPrefix.isInfix
      rw [List.cons_append, List.cons_prefix_cons]
      refine ⟨rfl, ?_⟩
      cases l₁ with
      | nil => simp at h ⊢; exact h
      | cons d l₁ => simp at h ⊢; exact h
    · rcases ih h with h' | h'
      · exact Or.inl (h'.trans (List.suffix_cons _ _).isInfix)
      · exact Or.inr h'
lemma OzReq.holds_split {V : Type*} {r : OzReq V} {l₁ l₂ : List V} {v : V}
    (h : r.holds (l₁ ++ v :: l₂)) : r.holds (l₁ ++ [v]) ∨ r.holds (v :: l₂) := by
  cases r with
  | none => exact Or.inl trivial
  | edge a b =>
    rcases h with h | h
    · rcases pair_infix_split h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases pair_infix_split h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | vert w =>
    have h' : w ∈ l₁ ++ v :: l₂ := h
    rcases List.mem_append.1 h' with h' | h'
    · exact Or.inl (List.mem_append_left _ h' : w ∈ l₁ ++ [v])
    · exact Or.inr h'
lemma suffix_append_tail {V : Type*} {T1 T2 : List V} {v : V} (h1 : T1.getLast? = some v)
    (h2 : T2.head? = some v) : T2 <:+ T1 ++ T2.tail := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h2
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h1
  simp only [List.tail_cons, List.append_assoc, List.singleton_append]
  exact List.suffix_append _ _
lemma list_exists_first {V : Type*} (p : V → Prop) :
    ∀ l : List V, (∃ z ∈ l, p z) → ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ p s ∧ ∀ z ∈ l₁, ¬ p z
  | [], ⟨_, hz, _⟩ => absurd hz (List.not_mem_nil)
  | a :: t, ⟨z, hz, hpz⟩ => by
    by_cases ha : p a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have hz' : z ∈ t := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hpz ha
        · exact hz
      obtain ⟨l₁, s, l₂, rfl, hs, hl₁⟩ := list_exists_first p t ⟨z, hz', hpz⟩
      refine ⟨a :: l₁, s, l₂, rfl, hs, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ha
      · exact hl₁ w hw
public def seqArc {V : Type*} (f : ℕ → V) (p : ℕ) : ℕ → List V
  | 0 => [f p]
  | k + 1 => f p :: seqArc f (p + 1) k
section seqArc
variable {V : Type*} (f : ℕ → V)
lemma seqArc_succ (p k : ℕ) : seqArc f p (k + 1) = f p :: seqArc f (p + 1) k := rfl
lemma seqArc_ne_nil (p k : ℕ) : seqArc f p k ≠ [] := by
  cases k <;> simp [seqArc]
lemma seqArc_head? (p k : ℕ) : (seqArc f p k).head? = some (f p) := by
  cases k <;> rfl
lemma seqArc_eq_cons (p k : ℕ) : ∃ t, seqArc f p k = f p :: t := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, rfl⟩
lemma seqArc_getLast? (p k : ℕ) : (seqArc f p k).getLast? = some (f (p + k)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := seqArc_eq_cons f (p + 1) k
    rw [seqArc_succ, ht, List.getLast?_cons_cons, ← ht, ih, show p + 1 + k = p + (k + 1) by omega]
lemma mem_seqArc {p k : ℕ} {z : V} : z ∈ seqArc f p k ↔ ∃ t, p ≤ t ∧ t ≤ p + k ∧ f t = z := by
  induction k generalizing p with
  | zero =>
    simp only [seqArc, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; exact ⟨p, le_rfl, le_rfl, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; rw [show t = p by omega]
  | succ k ih =>
    rw [seqArc_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, h1, h2, rfl⟩)
      · exact ⟨p, le_rfl, by omega, rfl⟩
      · exact ⟨t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      by_cases htp : t = p
      · left; rw [htp]
      · right; exact ⟨t, by omega, by omega, rfl⟩
lemma seqArc_isChain {R : V → V → Prop} (hR : ∀ m, R (f m) (f (m + 1))) (p k : ℕ) :
    (seqArc f p k).IsChain R := by
  induction k generalizing p with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    obtain ⟨t, ht⟩ := seqArc_eq_cons f (p + 1) k
    rw [seqArc_succ, ht, List.isChain_cons_cons]
    exact ⟨hR p, ht ▸ ih (p + 1)⟩
lemma seqArc_nodup {p k : ℕ}
    (hinj : ∀ s t, p ≤ s → s ≤ p + k → p ≤ t → t ≤ p + k → f s = f t → s = t) :
    (seqArc f p k).Nodup := by
  induction k generalizing p with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    rw [seqArc_succ, List.nodup_cons]
    refine ⟨?_, ih (fun s t h1 h2 h3 h4 he => hinj s t (by omega) (by omega) (by omega) (by omega) he)⟩
    rw [mem_seqArc]
    rintro ⟨t, h1, h2, he⟩
    have := hinj t p (by omega) (by omega) le_rfl (by omega) he
    omega
lemma seqArc_usesEdge {p k m : ℕ} (hpm : p ≤ m) (hmk : m < p + k) :
    UsesEdge (seqArc f p k) (f m) (f (m + 1)) := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [seqArc_succ]
    by_cases hm : m = p
    · subst hm
      obtain ⟨t, ht⟩ := seqArc_eq_cons f (m + 1) k
      rw [ht]
      exact Or.inl (List.prefix_append [f m, f (m + 1)] t).isInfix
    · exact (ih (p := p + 1) (by omega) (by omega)).mono (List.suffix_cons _ _).isInfix
end seqArc
namespace PGraph
variable {V : Type*} (P : PGraph V)
public def ReqOn (u0 v0 : V) : OzReq V → Prop
  | .none => True
  | .edge a b => P.DartOnFace u0 v0 a b
  | .vert w => P.OnFace u0 v0 w
public def OzekiGProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y : V⦄ (r : OzReq V), Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts →
    Q.OnFace u0 v0 y → x ≠ y → Q.ReqOn u0 v0 r → (∃ l, Q.IsPathFT l x y ∧ r.holds l) →
    ∃ l, Q.IsPathFT l x y ∧ r.holds l ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}
public noncomputable def indData (W : Finset V) (hW : W ⊆ P.verts) : P.SubData where
  W := W
  K := fun a b => P.adj a b ∧ a ∈ W ∧ b ∈ W
  K_symm := fun ⟨h, ha, hb⟩ => ⟨P.adj_symm h, hb, ha⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := hW
@[simp] lemma indData_W (W : Finset V) (hW : W ⊆ P.verts) : (P.indData W hW).W = W := rfl
public def Bdry (W : Finset V) (v : V) : Prop := ∀ ⦃p q : V⦄, P.adj p q → p ∈ W → q ∉ W → p = v
lemma ind_reachIn (W : Finset V) (hW : W ⊆ P.verts) {A : Set V} (hA : A ⊆ ↑W) :
    (P.restrict (P.indData W hW)).ReachIn A = P.ReachIn A := by
  unfold ReachIn
  congr 1
  ext a b
  unfold adjIn
  constructor
  · rintro ⟨h, ha, hb⟩; exact ⟨h.1, ha, hb⟩
  · rintro ⟨h, ha, hb⟩; exact ⟨⟨h, hA ha, hA hb⟩, ha, hb⟩
lemma ind_isPathFT_iff (W : Finset V) (hW : W ⊆ P.verts) {l : List V} {x y : V} :
    (P.restrict (P.indData W hW)).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ∀ z ∈ l, z ∈ W := by
  unfold IsPathFT
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨⟨hp, hW', -⟩, h1, h2⟩; exact ⟨⟨hp, h1, h2⟩, hW'⟩
  · rintro ⟨⟨hp, h1, h2⟩, hW'⟩
    refine ⟨⟨hp, hW', fun a b hab => ⟨?_, hW' a (hab.subset (by simp)),
      hW' b (hab.subset (by simp))⟩⟩, h1, h2⟩
    exact List.isChain_pair.1 (hp.isChain.subseg hab)
lemma comp_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (u : V) :
    P.comp S u = P.comp S' u := by
  have e : P.verts \ S = P.verts \ S' := by
    ext z; simp only [Finset.mem_sdiff]; constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h z hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h z hz).1 h')⟩
  unfold comp; rw [e]
lemma att_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (u : V) :
    P.att S u = P.att S' u := by
  ext p
  rw [mem_att, mem_att, P.comp_congr h u]
  constructor
  · rintro ⟨hp, w, hw, hwp⟩; exact ⟨(h p (P.adj_mem' hwp)).1 hp, w, hw, hwp⟩
  · rintro ⟨hp, w, hw, hwp⟩; exact ⟨(h p (P.adj_mem' hwp)).2 hp, w, hw, hwp⟩
lemma isTutte_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') :
    P.IsTutte S ↔ P.IsTutte S' := by
  have e : ∀ u, u ∈ P.verts \ S ↔ u ∈ P.verts \ S' := by
    intro u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).1 h')⟩
  unfold IsTutte
  constructor
  · intro hT u hu; rw [← P.att_congr h u]; exact hT u ((e u).2 hu)
  · intro hT u hu; rw [P.att_congr h u]; exact hT u ((e u).1 hu)
lemma controls_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (X : Set V) :
    P.Controls S X ↔ P.Controls S' X := by
  have e : ∀ u, u ∈ P.verts \ S ↔ u ∈ P.verts \ S' := by
    intro u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).1 h')⟩
  unfold Controls
  constructor
  · intro hT u hu hX
    rw [← P.att_congr h u]; rw [← P.comp_congr h u] at hX; exact hT u ((e u).2 hu) hX
  · intro hT u hu hX
    rw [P.att_congr h u]; rw [P.comp_congr h u] at hX; exact hT u ((e u).1 hu) hX
lemma tutte_controls_of_verts_subset {S : Finset V} (h : P.verts ⊆ S) (X : Set V) :
    P.IsTutte S ∧ P.Controls S X := by
  have hn : ∀ u, u ∉ P.verts \ S := fun u hu =>
    (Finset.mem_sdiff.1 hu).2 (h (Finset.mem_sdiff.1 hu).1)
  exact ⟨fun u hu => absurd hu (hn u), fun u hu => absurd hu (hn u)⟩
lemma tutte_controls_of_forall {S : Finset V} {X : Set V}
    (h : ∀ u ∈ P.verts \ S, (P.att S u).card ≤ 3 ∧
      ((∃ w ∈ P.comp S u, w ∈ X) → (P.att S u).card ≤ 2)) :
    P.IsTutte S ∧ P.Controls S X :=
  ⟨fun u hu => (h u hu).1, fun u hu hX => (h u hu).2 hX⟩
section Bdry
variable {P}
lemma sep_reach {W : Finset V} {v : V} (hbd : P.Bdry W v) {S : Finset V} {u w : V}
    (hu : u ∈ W) (h : P.ReachIn ↑(P.verts \ S) u w) :
    (w ∈ W ∧ P.ReachIn ↑(W \ S) u w) ∨ (w ∉ W ∧ v ∈ W ∧ v ∉ S ∧ P.ReachIn ↑(W \ S) u v) := by
  unfold ReachIn at h
  induction h with
  | refl => exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
    have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
    rcases ih with ⟨hb, hr⟩ | ⟨hb, hv, hvS, hr⟩
    · by_cases hc : c ∈ W
      · exact Or.inl ⟨hc, hr.tail ⟨hbc.1, Finset.mem_sdiff.2 ⟨hb, hbS⟩,
          Finset.mem_sdiff.2 ⟨hc, hcS⟩⟩⟩
      · have hbv := hbd hbc.1 hb hc
        subst hbv
        exact Or.inr ⟨hc, hb, hbS, hr⟩
    · by_cases hc : c ∈ W
      · have hcv := hbd (P.adj_symm hbc.1) hc hb
        subst hcv
        exact Or.inl ⟨hc, hr⟩
      · exact Or.inr ⟨hc, hv, hvS, hr⟩
lemma sep_comp {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V}
    {u w : V} (hu : u ∈ W \ S) (hw : w ∈ P.comp S u) :
    w ∈ (P.restrict (P.indData W hW)).comp S u ∨
      (w ∉ W ∧ v ∈ (P.restrict (P.indData W hW)).comp S u) := by
  obtain ⟨huW, huS⟩ := Finset.mem_sdiff.1 hu
  have hsub : (↑(W \ S) : Set V) ⊆ ↑W := Finset.coe_subset.2 Finset.sdiff_subset
  rcases sep_reach hbd huW (P.mem_comp.1 hw).2 with ⟨hwW, hr⟩ | ⟨hwW, hv, hvS, hr⟩
  · left
    rw [mem_comp, restrict_verts, indData_W, P.ind_reachIn W hW hsub]
    exact ⟨Finset.mem_sdiff.2 ⟨hwW, P.not_mem_of_mem_comp hw⟩, hr⟩
  · right
    refine ⟨hwW, ?_⟩
    rw [mem_comp, restrict_verts, indData_W, P.ind_reachIn W hW hsub]
    exact ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, hr⟩
lemma sep_att {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V} {u : V}
    (hu : u ∈ W \ S) (hvS : v ∈ S ∨ S ⊆ W) :
    P.att S u = (P.restrict (P.indData W hW)).att S u := by
  ext p
  rw [mem_att, mem_att]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨hpS, ?_⟩
    rcases sep_comp hW hbd hu hw with hw' | ⟨hwW, hv⟩
    · have hwW : w ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hw')).1
      have hpW : p ∈ W := by
        by_contra hpW
        have hwv := hbd hwp hwW hpW
        subst hwv
        rcases hvS with h | h
        · exact ((P.restrict _).not_mem_of_mem_comp hw') h
        · exact hpW (h hpS)
      exact ⟨w, hw', hwp, hwW, hpW⟩
    · exfalso
      have hvS' : v ∉ S := (P.restrict _).not_mem_of_mem_comp hv
      rcases hvS with h | h
      · exact hvS' h
      · have hpv := hbd (P.adj_symm hwp) (h hpS) hwW
        subst hpv; exact hvS' hpS
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨hpS, w, ?_, hwp.1⟩
    rw [mem_comp] at hw ⊢
    obtain ⟨hw1, hw2⟩ := hw
    have hsub : (↑((P.restrict (P.indData W hW)).verts \ S) : Set V) ⊆ ↑(P.verts \ S) :=
      Finset.coe_subset.2 (Finset.sdiff_subset_sdiff hW (subset_refl _))
    exact ⟨hsub hw1, P.reachIn_mono hsub (P.reachIn_of_restrict _ hw2)⟩
lemma outside_att {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V}
    (hS : S ⊆ W) {u : V} (huW : u ∉ W) :
    (v ∈ W \ S ∧ v ∈ P.comp S u) ∨ P.att S u ⊆ {v} := by
  by_cases h : ∃ w ∈ P.comp S u, w ∈ W
  · obtain ⟨w, hw, hwW⟩ := h
    have hwS : w ∉ S := P.not_mem_of_mem_comp hw
    have hr : P.ReachIn ↑(P.verts \ S) w u := P.reachIn_symm (P.mem_comp.1 hw).2
    rcases sep_reach hbd hwW hr with ⟨h, -⟩ | ⟨-, hv, hvS, hr'⟩
    · exact absurd h huW
    · left
      refine ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, ?_⟩
      have hsub : (↑(W \ S) : Set V) ⊆ ↑(P.verts \ S) :=
        Finset.coe_subset.2 (Finset.sdiff_subset_sdiff hW (subset_refl _))
      have hvw : v ∈ P.comp S w :=
        P.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hW hv, hvS⟩, P.reachIn_mono hsub hr'⟩
      rw [← P.comp_eq_of_mem hw]; exact hvw
  · right
    push_neg at h
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := P.mem_att.1 hp
    have := hbd (P.adj_symm hwp) (hS hpS) (h w hw)
    rw [this]; exact Finset.mem_singleton_self v
lemma chain_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) (L : List V) :
    ∀ x, (x :: L).IsChain P.adj → x ∈ W → (∀ z ∈ (x :: L).dropLast, z ≠ v) →
      ∀ z ∈ x :: L, z ∈ W := by
  induction L with
  | nil => intro x _ hx _ z hz; rw [List.mem_singleton.1 hz]; exact hx
  | cons b L ih =>
    intro x hc hx hv z hz
    rw [List.isChain_cons_cons] at hc
    have hxv : x ≠ v := hv x (by simp)
    have hb : b ∈ W := by
      by_contra hb; exact hxv (hbd hc.1 hx hb)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact ih b hc.2 hb (fun z hz => hv z (by
        rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz)) z hz
lemma pathFT_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) {l : List V} {x y : V}
    (hl : P.IsPathFT l x y) (hx : x ∈ W) (hv : ∀ z ∈ l.dropLast, z ≠ v) : ∀ z ∈ l, z ∈ W := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  exact chain_mem_W hbd t x hl.1.isChain hx hv
lemma mem_of_mem_dropLast' {l : List V} {z : V} (h : z ∈ l.dropLast) : z ∈ l :=
  (List.dropLast_prefix l).subset h
lemma path_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) {l : List V} {x y : V}
    (hl : P.IsPathFT l x y) (hx : x ∈ W) (hy : y ∈ W) : ∀ z ∈ l, z ∈ W := by
  by_cases hvl : v ∈ l
  · obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hl.exists_split hvl
    have hnd := hl.isPath.nodup
    have hv1 : v ∉ l₁ := by
      intro h
      have := List.disjoint_of_nodup_append hnd h (List.mem_cons_self)
      exact this
    have hv2 : v ∉ l₂ := (List.nodup_cons.1 (hnd.sublist (List.sublist_append_right _ _))).1
    have hA := pathFT_mem_W hbd h1 hx (by
      rw [List.dropLast_concat]; intro z hz hzv; exact hv1 (hzv ▸ hz))
    have hB := pathFT_mem_W hbd h2.reverse hy (by
      rw [List.reverse_cons, List.dropLast_concat]
      intro z hz hzv; exact hv2 (hzv ▸ List.mem_reverse.1 hz))
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hA z (List.mem_append_left _ hz)
    · exact hB z (List.mem_reverse.2 hz)
  · exact pathFT_mem_W hbd hl hx (fun z hz hzv => hvl (hzv ▸ mem_of_mem_dropLast' hz))
end Bdry
lemma merged_around' (D : P.SubData) {u0 v0 a w z : V} (h0 : P.adj u0 v0)
    (hm : P.Merged D u0 v0 a w) (hw : w ∉ D.W) (hz : P.adj w z) : P.Merged D u0 v0 w z := by
  have haw : P.adj a w := P.merged_adj D h0 hm
  have key : ∀ n, P.Merged D u0 v0 w ((P.rot w)^[n + 1] a) := by
    intro n
    induction n with
    | zero => simpa using Merged.step hm
    | succ n ih =>
      have hnK : ¬ D.K w ((P.rot w)^[n + 1] a) := fun h => hw (D.K_mem h)
      have := Merged.step (Merged.cross ih hnK)
      rw [Function.iterate_succ_apply' (P.rot w) (n + 1) a]
      exact this
  obtain ⟨m, hm'⟩ := P.rot_orbit (P.adj_symm haw) hz
  obtain ⟨p, hp, hpa⟩ := P.rot_period (P.adj_symm haw)
  have e : (P.rot w)^[m + p - 1 + 1] a = z := by
    rw [Nat.sub_add_cancel (by omega), Function.iterate_add_apply, hpa, hm']
  rw [← e]; exact key _
lemma merged_exit (D : P.SubData) {u0 v0 v : V} (h0 : P.adj u0 v0)
    (hbd : P.Bdry D.W v) {A : Set V} {w u : V} (hr : P.ReachIn A w u) (hu : u ∈ D.W) :
    ∀ a, P.Merged D u0 v0 a w → w ∉ D.W → ∃ b, P.Merged D u0 v0 b v := by
  unfold ReachIn at hr
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => intro a _ hw; exact absurd hu hw
  | @head w c hwc _ ih =>
    intro a ha hw
    have hm := P.merged_around' D h0 ha hw hwc.1
    by_cases hc : c ∈ D.W
    · have hcv := hbd (P.adj_symm hwc.1) hc hw
      subst hcv; exact ⟨w, hm⟩
    · exact ih w hm hc
lemma exists_kept_merged (D : P.SubData) {u0 v0 u x : V} (h0 : P.adj u0 v0)
    (hx : P.Merged D u0 v0 u x) (hdeg : ∃ w, D.K x w) :
    ∃ x', D.K x x' ∧ P.Merged D u0 v0 x x' := by
  have hux : P.adj u x := P.merged_adj D h0 hx
  obtain ⟨w, hw⟩ := hdeg
  have hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u) := by
    obtain ⟨n, hn⟩ := P.rot_orbit (P.adj_symm hux) (D.K_adj hw)
    obtain ⟨p, hp, hpu⟩ := P.rot_period (P.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hw
  exact ⟨_, (Nat.find_spec hex).2, P.merged_subRot D hx hex⟩
section Side
variable {P}
lemma side_setup {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {u0 v0 z0 t : V}
    (h0 : P.adj u0 v0) (hz0 : z0 ∈ W) (ht : t ∈ W) (hzt : z0 ≠ t)
    (hreach : ∀ z ∈ W, P.ReachIn ↑P.verts z0 z)
    (hM : ∃ p, P.Merged (P.indData W hW) u0 v0 p z0) :
    ∃ z1, (P.indData W hW).K z0 z1 ∧ P.Merged (P.indData W hW) u0 v0 z0 z1 ∧
      (∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z) ∧
      (∀ z ∈ W, ∃ w, (P.indData W hW).K z w) := by
  have hconn : ∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z := by
    intro z hz
    have hr : P.ReachIn ↑(P.verts \ ∅) z0 z := by simpa using hreach z hz
    rcases sep_reach hbd hz0 hr with ⟨-, h⟩ | ⟨h, -⟩
    · rw [P.ind_reachIn W hW subset_rfl]; simpa using h
    · exact absurd hz h
  have hnbr : ∀ z ∈ W, ∃ w, (P.indData W hW).K z w := by
    intro z hz
    have : ∃ t', z ≠ t' ∧ (P.restrict (P.indData W hW)).ReachIn ↑W z t' := by
      by_cases hzz : z = z0
      · subst hzz; exact ⟨t, hzt, hconn t ht⟩
      · exact ⟨z0, hzz, (P.restrict _).reachIn_symm (hconn z hz)⟩
    obtain ⟨t', hne, hr⟩ := this
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc.1⟩
  obtain ⟨p, hp⟩ := hM
  obtain ⟨z1, hK, hM'⟩ := P.exists_kept_merged (P.indData W hW) h0 hp (hnbr z0 hz0)
  exact ⟨z1, hK, hM', hconn, hnbr⟩
variable {W : Finset V} (hW : W ⊆ P.verts) {u0 v0 z0 z1 : V} (h0 : P.adj u0 v0)
  (hK : (P.indData W hW).K z0 z1) (hM : P.Merged (P.indData W hW) u0 v0 z0 z1)
  (hconn : ∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z)
  (hnbr : ∀ z ∈ W, ∃ w, (P.indData W hW).K z w)
include hW h0 hK hM hconn hnbr
lemma side_onFace {z : V} (hz : z ∈ W) (hMz : ∃ p, P.Merged (P.indData W hW) u0 v0 p z) :
    (P.restrict (P.indData W hW)).OnFace z0 z1 z := by
  obtain ⟨p, hp⟩ := hMz
  exact P.merged_onFace (P.indData W hW) h0 hK hM hp hz (hnbr z hz) (hconn z hz)
lemma side_req {r : OzReq V} {l : List V} (hr : P.ReqOn u0 v0 r) (hl : P.IsPath l)
    (hlW : ∀ z ∈ l, z ∈ W) (hrl : r.holds l) : (P.restrict (P.indData W hW)).ReqOn z0 z1 r := by
  cases r with
  | none => trivial
  | edge a b =>
    have hrl' : UsesEdge l a b := hrl
    have hab : P.adj a b := hl.adj_of_usesEdge hrl'
    have hKab : (P.indData W hW).K a b := ⟨hab, hlW a hrl'.mem_left, hlW b hrl'.mem_right⟩
    have hr' : P.DartOnFace u0 v0 a b := hr
    obtain ⟨n, hn⟩ := hr'
    have hMab : P.Merged (P.indData W hW) u0 v0 a b := by
      have := P.merged_dartSeq (P.indData W hW) u0 v0 n
      rw [hn] at this; exact this
    exact P.merged_sameFace (P.indData W hW) h0 hK hKab hM hMab (hconn a (hlW a hrl'.mem_left))
  | vert w =>
    have hrl' : w ∈ l := hrl
    have hr' : P.OnFace u0 v0 w := hr
    exact side_onFace hW h0 hK hM hconn hnbr (hlW w hrl') (P.onFace_merged _ h0 hr')
lemma lift_side {v : V} (hbd : P.Bdry W v) {S : Finset V} (hvS : v ∈ S ∨ S ⊆ W)
    (hT : (P.restrict (P.indData W hW)).IsTutte S)
    (hC : (P.restrict (P.indData W hW)).Controls S
      {z | (P.restrict (P.indData W hW)).OnFace z0 z1 z})
    {u : V} (hu : u ∈ W \ S) :
    (P.att S u).card ≤ 3 ∧ ((∃ w ∈ P.comp S u, P.OnFace u0 v0 w) → (P.att S u).card ≤ 2) := by
  rw [sep_att hW hbd hu hvS]
  refine ⟨hT u hu, ?_⟩
  rintro ⟨w, hw, hwC⟩
  rcases sep_comp hW hbd hu hw with hw' | ⟨hwW, hv⟩
  · have hwW : w ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hw')).1
    exact hC u hu ⟨w, hw', side_onFace hW h0 hK hM hconn hnbr hwW (P.onFace_merged _ h0 hwC)⟩
  · have hvW : v ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hv)).1
    obtain ⟨p, hp⟩ := P.onFace_merged (P.indData W hW) h0 hwC
    have hr : P.ReachIn ↑(P.verts \ S) w u := P.reachIn_symm (P.mem_comp.1 hw).2
    obtain ⟨b, hb⟩ := P.merged_exit (P.indData W hW) h0 hbd hr (Finset.mem_sdiff.1 hu).1 p hp hwW
    exact hC u hu ⟨v, hv, side_onFace hW h0 hK hM hconn hnbr hvW ⟨b, hb⟩⟩
lemma lift_case1 {v : V} (hbd : P.Bdry W v) {S : Finset V} (hS : S ⊆ W)
    (hT : (P.restrict (P.indData W hW)).IsTutte S)
    (hC : (P.restrict (P.indData W hW)).Controls S
      {z | (P.restrict (P.indData W hW)).OnFace z0 z1 z}) :
    P.IsTutte S ∧ P.Controls S {z | P.OnFace u0 v0 z} := by
  apply P.tutte_controls_of_forall
  intro u hu
  by_cases huW : u ∈ W
  · exact lift_side hW h0 hK hM hconn hnbr hbd (Or.inr hS) hT hC
      (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
  · rcases outside_att hW hbd hS huW with ⟨hv, hvc⟩ | hsub
    · have h := lift_side hW h0 hK hM hconn hnbr hbd (Or.inr hS) hT hC hv
      rw [← P.att_eq_of_mem hvc]
      refine ⟨h.1, fun ⟨w, hw, hwC⟩ => h.2 ⟨w, ?_, hwC⟩⟩
      rw [P.comp_eq_of_mem hvc]; exact hw
    · have : (P.att S u).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      exact ⟨by omega, fun _ => by omega⟩
end Side
lemma exists_split {x y : V} (hnot : ¬ P.TwoConnected) (h3 : 3 ≤ P.verts.card)
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hxy : x ≠ y) (hr : P.ReachIn ↑P.verts x y) :
    ∃ W v, W ⊆ P.verts ∧ x ∈ W ∧ v ∈ W ∧ W.card < P.verts.card ∧ P.Bdry W v ∧
      (∀ z ∈ W, P.ReachIn ↑P.verts x z) ∧ (y ∈ W ∨ (x ≠ v ∧ y ∉ W ∧ P.Connected)) := by
  by_cases hc : P.Connected
  · have hcut : ∃ z ∈ P.verts, ¬ (P.deleteVerts {z}).Connected := by
      by_contra h; push_neg at h; exact hnot ⟨h3, hc, h⟩
    obtain ⟨z, hz, hzc⟩ := hcut
    rw [deleteVerts_connected_iff] at hzc
    push_neg at hzc
    obtain ⟨p, hp, q, hq, hpq⟩ := hzc
    obtain ⟨t, ht, htz, hxt⟩ : ∃ t ∈ P.verts, t ≠ z ∧ (x = t ∨ (x = z ∧ y = t)) := by
      by_cases hxz : x = z
      · exact ⟨y, hy, fun h => hxy (hxz.trans h.symm), Or.inr ⟨hxz, rfl⟩⟩
      · exact ⟨x, hx, hxz, Or.inl rfl⟩
    have htv : t ∈ P.verts \ {z} := Finset.mem_sdiff.2 ⟨ht, by simpa using htz⟩
    have hWsub : insert z (P.comp {z} t) ⊆ P.verts :=
      Finset.insert_subset hz (fun w hw => P.mem_verts_of_mem_comp hw)
    have hbd : P.Bdry (insert z (P.comp {z} t)) z := by
      intro a b hab ha hb
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · exfalso; apply hb
        apply Finset.mem_insert_of_mem
        refine P.mem_comp_of_adj ha hab ?_
        rw [Finset.mem_singleton]; rintro rfl; exact hb (Finset.mem_insert_self _ _)
    have htW : t ∈ insert z (P.comp {z} t) := Finset.mem_insert_of_mem (P.mem_comp_self htv)
    have hxW : x ∈ insert z (P.comp {z} t) := by
      rcases hxt with rfl | ⟨rfl, -⟩
      · exact htW
      · exact Finset.mem_insert_self _ _
    refine ⟨insert z (P.comp {z} t), z, hWsub, hxW, Finset.mem_insert_self _ _, ?_, hbd,
      fun w hw => hc x hx w (hWsub hw), ?_⟩
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hWsub]
      by_contra hall
      push_neg at hall
      have hpz : p ≠ z := by simpa using (Finset.mem_sdiff.1 hp).2
      have hqz : q ≠ z := by simpa using (Finset.mem_sdiff.1 hq).2
      have hpc : p ∈ P.comp {z} t := by
        rcases Finset.mem_insert.1 (hall p (Finset.mem_sdiff.1 hp).1) with h | h
        · exact absurd h hpz
        · exact h
      have hqc : q ∈ P.comp {z} t := by
        rcases Finset.mem_insert.1 (hall q (Finset.mem_sdiff.1 hq).1) with h | h
        · exact absurd h hqz
        · exact h
      exact hpq (P.reachIn_trans (P.reachIn_symm (P.mem_comp.1 hpc).2) (P.mem_comp.1 hqc).2)
    · rcases hxt with rfl | ⟨rfl, rfl⟩
      · by_cases hyW : y ∈ insert z (P.comp {z} x)
        · exact Or.inl hyW
        · exact Or.inr ⟨htz, hyW, hc⟩
      · exact Or.inl htW
  · have hWsub : P.verts.filter (P.ReachIn ↑P.verts x) ⊆ P.verts := Finset.filter_subset _ _
    have hxW : x ∈ P.verts.filter (P.ReachIn ↑P.verts x) :=
      Finset.mem_filter.2 ⟨hx, P.reachIn_refl _ x⟩
    refine ⟨P.verts.filter (P.ReachIn ↑P.verts x), x, hWsub, hxW, hxW, ?_, ?_,
      fun w hw => (Finset.mem_filter.1 hw).2, Or.inl (Finset.mem_filter.2 ⟨hy, hr⟩)⟩
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hWsub]
      by_contra hall
      push_neg at hall
      apply hc
      intro a ha b hb
      exact P.reachIn_trans (P.reachIn_symm (Finset.mem_filter.1 (hall a ha)).2)
        (Finset.mem_filter.1 (hall b hb)).2
    · intro a b hab ha hb
      exfalso; apply hb
      exact Finset.mem_filter.2 ⟨P.adj_mem' hab,
        P.reachIn_trans (Finset.mem_filter.1 ha).2 (P.reachIn_of_adj hab (P.adj_mem hab) (P.adj_mem' hab))⟩
section FaceCycle
variable {P}
lemma faceCycle_period {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (m : ℕ) :
    P.faceSeq u0 v0 (n + m) = P.faceSeq u0 v0 m := by
  unfold faceSeq
  rw [P.dartSeq_shift, hC.2.2.1]
lemma faceCycle_mod {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (m : ℕ) :
    P.faceSeq u0 v0 m = P.faceSeq u0 v0 (m % n) := by
  have key : ∀ q r, P.faceSeq u0 v0 (n * q + r) = P.faceSeq u0 v0 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm n, ← Nat.add_assoc,
        Nat.add_comm (n * q + r) n, faceCycle_period hC, ih]
  conv_lhs => rw [← Nat.div_add_mod m n]
  exact key _ _
lemma faceCycle_idx {u0 v0 z : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hz : P.OnFace u0 v0 z) : ∃ j, j < n ∧ P.faceSeq u0 v0 j = z := by
  obtain ⟨m, hm⟩ := hz
  exact ⟨m % n, Nat.mod_lt _ (by have := hC.2.1; omega), by rw [← faceCycle_mod hC]; exact hm⟩
lemma faceCycle_win {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {s t : ℕ} (hst : s ≤ t)
    (htn : t < s + n) (he : P.faceSeq u0 v0 s = P.faceSeq u0 v0 t) : s = t := by
  have hn : 0 < n := by have := hC.2.1; omega
  rw [faceCycle_mod hC s, faceCycle_mod hC t] at he
  have hmod := hC.2.2.2 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) he
  have hdvd : n ∣ t - s := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm |> Nat.dvd_of_mod_eq_zero
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega
lemma faceCycle_arc_path {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {p k : ℕ}
    (hk : k < n) : P.IsPathFT (seqArc (P.faceSeq u0 v0) p k) (P.faceSeq u0 v0 p)
      (P.faceSeq u0 v0 (p + k)) := by
  have hadj : ∀ m, P.adj (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) := P.adj_faceSeq hC.1
  refine ⟨⟨seqArc_ne_nil _ _ _, seqArc_isChain _ hadj p k, ?_, ?_⟩, seqArc_head? _ _ _, seqArc_getLast? _ _ _⟩
  · apply seqArc_nodup
    intro s t h1 h2 h3 h4 he
    rcases le_total s t with hst | hts
    · exact faceCycle_win hC hst (by omega) he
    · exact (faceCycle_win hC hts (by omega) he.symm).symm
  · intro z hz
    obtain ⟨t, -, -, rfl⟩ := (mem_seqArc _).1 hz
    exact P.adj_mem (hadj t)
lemma onFace_faceSeq (u0 v0 : V) (m : ℕ) : P.OnFace u0 v0 (P.faceSeq u0 v0 m) := ⟨m, rfl⟩
lemma faceCycle_arc_through {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k : ℕ} (hi : i < n)
    (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ A, P.IsPathFT A (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k) ∧ (∀ z ∈ A, P.OnFace u0 v0 z) ∧
      ∃ m, UsesEdge A (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) ∧
        (P.faceSeq u0 v0 m = P.faceSeq u0 v0 j ∨ P.faceSeq u0 v0 (m + 1) = P.faceSeq u0 v0 j) := by
  obtain ⟨j', hj1, hj2, hcj⟩ : ∃ j', i < j' ∧ j' < i + n ∧ P.faceSeq u0 v0 j' = P.faceSeq u0 v0 j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨n + j, by omega, by omega, faceCycle_period hC j⟩
  obtain ⟨k', hk1, hk2, hck⟩ : ∃ k', i < k' ∧ k' < i + n ∧ P.faceSeq u0 v0 k' = P.faceSeq u0 v0 k := by
    by_cases h : i < k
    · exact ⟨k, h, by omega, rfl⟩
    · exact ⟨n + k, by omega, by omega, faceCycle_period hC k⟩
  have hAC : ∀ p q, ∀ z ∈ seqArc (P.faceSeq u0 v0) p q, P.OnFace u0 v0 z := by
    intro p q z hz
    obtain ⟨t, -, -, rfl⟩ := (mem_seqArc _).1 hz
    exact onFace_faceSeq u0 v0 t
  by_cases hjk : j' ≤ k'
  · have hA := faceCycle_arc_path hC (p := i) (k := k' - i) (by omega)
    rw [show i + (k' - i) = k' by omega, hck] at hA
    refine ⟨_, hA, hAC _ _, j' - 1, seqArc_usesEdge _ (by omega) (by omega), Or.inr ?_⟩
    rw [show j' - 1 + 1 = j' by omega, hcj]
  · have hA := faceCycle_arc_path hC (p := k') (k := i + n - k') (by omega)
    rw [show k' + (i + n - k') = n + i by omega, faceCycle_period hC, hck] at hA
    refine ⟨_, hA.reverse, fun z hz => hAC _ _ z (List.mem_reverse.1 hz), j',
      (seqArc_usesEdge _ (by omega) (by omega)).reverse, Or.inl hcj⟩
end FaceCycle
lemma twoConn_none_edge (h2 : P.TwoConnected) {u0 v0 x y : V} (h0 : P.adj u0 v0)
    (hx : P.OnFace u0 v0 x) (hy : y ∈ P.verts) (hxy : x ≠ y) :
    ∃ a b, P.DartOnFace u0 v0 a b ∧ ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b := by
  obtain ⟨i, rfl⟩ := hx
  have hab : P.adj (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) := P.adj_faceSeq h0 i
  refine ⟨P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1), ⟨i, (P.dartSeq_eq u0 v0 i)⟩, ?_⟩
  have hxv : P.faceSeq u0 v0 i ∈ P.verts := P.adj_mem hab
  by_cases hby : P.faceSeq u0 v0 (i + 1) = y
  · rw [← hby]
    refine ⟨[P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1)], ?_, Or.inl (List.infix_refl _)⟩
    exact (P.isPathFT_singleton (P.adj_mem' hab)).cons hab (by simpa using P.adj_ne hab)
  · have hconn := (P.deleteVerts_connected_iff {P.faceSeq u0 v0 i}).1 (h2.2.2 _ hxv)
    have hb' : P.faceSeq u0 v0 (i + 1) ∈ P.verts \ {P.faceSeq u0 v0 i} :=
      Finset.mem_sdiff.2 ⟨P.adj_mem' hab, by simpa using (P.adj_ne hab).symm⟩
    have hy' : y ∈ P.verts \ {P.faceSeq u0 v0 i} :=
      Finset.mem_sdiff.2 ⟨hy, by simpa using (Ne.symm hxy)⟩
    obtain ⟨R, hR, hRx⟩ := P.exists_isPathFT_of_reachIn (hconn _ hb' y hy') (P.adj_mem' hab) hb'
    have hxR : P.faceSeq u0 v0 i ∉ R := fun h => by simpa using (Finset.mem_sdiff.1 (hRx _ h)).2
    refine ⟨_, hR.cons hab hxR, ?_⟩
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hR.2.1
    rw [ht]
    exact Or.inl (List.prefix_append [P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1)] t).isInfix
lemma twoConn_vert_edge (h2 : P.TwoConnected) {u0 v0 x y w : V} (h0 : P.adj u0 v0)
    (hx : P.OnFace u0 v0 x) (hy : y ∈ P.verts) (hxy : x ≠ y) (hw : P.OnFace u0 v0 w)
    (hwx : w ≠ x) :
    ∃ a b, P.DartOnFace u0 v0 a b ∧ (a = w ∨ b = w) ∧ ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b := by
  obtain ⟨n, hC⟩ := P.twoConnected_faceCycle h2 h0
  have hCv : ∀ z, P.OnFace u0 v0 z → z ∈ P.verts := by
    rintro z ⟨m, rfl⟩; exact P.adj_mem (P.adj_faceSeq h0 m)
  obtain ⟨s, Y, hsC, hsx, hY, hYC⟩ : ∃ s Y, P.OnFace u0 v0 s ∧ s ≠ x ∧ P.IsPathFT Y s y ∧
      ∀ z ∈ Y, P.OnFace u0 v0 z → z = s := by
    by_cases hyC : P.OnFace u0 v0 y
    · refine ⟨y, [y], hyC, Ne.symm hxy, P.isPathFT_singleton hy, ?_⟩
      intro z hz _; simpa using hz
    · have hconn := (P.deleteVerts_connected_iff {x}).1 (h2.2.2 x (hCv x hx))
      have hy' : y ∈ P.verts \ {x} := Finset.mem_sdiff.2 ⟨hy, by simpa using (Ne.symm hxy)⟩
      have hw' : w ∈ P.verts \ {x} := Finset.mem_sdiff.2 ⟨hCv w hw, by simpa using hwx⟩
      obtain ⟨R, hR, hRx⟩ := P.exists_isPathFT_of_reachIn (hconn y hy' w hw') hy hy'
      obtain ⟨l₁, s, l₂, hRe, hs, hl₁⟩ :=
        list_exists_first (P.OnFace u0 v0) R ⟨w, hR.last_mem, hw⟩
      have hsR : s ∈ R := by rw [hRe]; simp
      rw [hRe] at hR
      refine ⟨s, (l₁ ++ [s]).reverse, hs, ?_, hR.split.1.reverse, ?_⟩
      · intro h; subst h; simpa using (Finset.mem_sdiff.1 (hRx s hsR)).2
      · intro z hz hzC
        rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | hz
        · exact absurd hzC (hl₁ z hz)
        · exact hz
  obtain ⟨i, hi, rfl⟩ := faceCycle_idx hC hx
  obtain ⟨j, hj, rfl⟩ := faceCycle_idx hC hw
  obtain ⟨k, hk, rfl⟩ := faceCycle_idx hC hsC
  have hij : i ≠ j := fun h => hwx (by rw [h])
  have hik : i ≠ k := fun h => hsx (by rw [h])
  obtain ⟨A, hA, hAC, m, hAm, hm⟩ := faceCycle_arc_through hC hi hj hk hij hik
  refine ⟨P.faceSeq u0 v0 m, P.faceSeq u0 v0 (m + 1), ⟨m, P.dartSeq_eq u0 v0 m⟩, hm,
    A ++ Y.tail, ?_, hAm.append_right _⟩
  refine P.isPathFT_append hA hY ?_
  intro z hz1 hz2
  exact hYC z hz2 (hAC z hz1)
end PGraph
end GNW
end

-- === MOD 21: GNW.PlanarOzekiExpose ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma comp_subset_verts (Z : Finset V) (u : V) : P.comp Z u ⊆ P.verts :=
  fun _ hw => P.mem_verts_of_mem_comp hw
public noncomputable def outerSeg (u0 v0 : V) (k : ℕ) : Finset V :=
  (Finset.range (k + 1)).image (P.faceSeq u0 v0)
lemma mem_outerSeg {u0 v0 : V} {k : ℕ} {z : V} :
    z ∈ P.outerSeg u0 v0 k ↔ ∃ i, i ≤ k ∧ P.faceSeq u0 v0 i = z := by
  unfold outerSeg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
lemma outerSeg_onFace {u0 v0 : V} {k : ℕ} : ∀ p ∈ P.outerSeg u0 v0 k, P.OnFace u0 v0 p := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := P.mem_outerSeg.1 hp
  exact ⟨i, rfl⟩
lemma mem_comp_of_reach {Z : Finset V} {u w x : V} (hw : w ∈ P.comp Z u)
    (h : P.ReachIn ↑(P.verts \ Z) w x) : x ∈ P.comp Z u := by
  rw [← P.comp_eq_of_mem hw]
  exact P.mem_comp.2 ⟨P.reachIn_mem_of_mem h (P.comp_subset Z u hw), h⟩
lemma comp_exists_adj (hc : P.Connected) {Z : Finset V} {u p0 : V} (hu : u ∈ P.verts \ Z)
    (hp0 : p0 ∈ Z) (hp0v : p0 ∈ P.verts) : ∃ z ∈ P.comp Z u, ∃ p ∈ Z, P.adj z p := by
  have key : ∀ w, P.ReachIn ↑P.verts u w →
      w ∈ P.comp Z u ∨ ∃ z ∈ P.comp Z u, ∃ p ∈ Z, P.adj z p := by
    intro w h
    unfold ReachIn at h
    induction h with
    | refl => exact Or.inl (P.mem_comp_self hu)
    | @tail b c _ hbc ih =>
      rcases ih with hb | h
      · by_cases hcZ : c ∈ Z
        · exact Or.inr ⟨b, hb, c, hcZ, hbc.1⟩
        · exact Or.inl (P.mem_comp_of_adj hb hbc.1 hcZ)
      · exact Or.inr h
  rcases key p0 (hc u (Finset.mem_sdiff.1 hu).1 p0 hp0v) with h | h
  · exact absurd h (P.not_mem_comp_of_mem hp0)
  · exact h
lemma subRot_eq_rot {K : V → V → Prop} {v w : V} (h : K v (P.rot v w)) :
    P.subRot K v w = P.rot v w := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] w) := ⟨1, one_pos, by simpa using h⟩
  unfold subRot
  rw [dif_pos hex]
  have e : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex ⟨one_pos, by simpa using h⟩) (Nat.find_spec hex).1
  rw [e]; rfl
lemma restrict_dartSeq_seg' (D : P.SubData) (u0 v0 : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1))) :
    ∀ t, a + t < b → (P.restrict D).dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t =
      (P.faceSeq u0 v0 (a + t), P.faceSeq u0 v0 (a + t + 1)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [(P.restrict D).dartSeq_succ, ih (by omega), restrict_rot]
    have hk := hK (a + t + 1) (by omega) (by omega)
    have e : P.rot (P.faceSeq u0 v0 (a + t + 1)) (P.faceSeq u0 v0 (a + t)) =
        P.faceSeq u0 v0 (a + t + 1 + 1) := P.rot_faceSeq u0 v0 (a + t)
    dsimp only
    rw [P.subRot_eq_rot (by rw [e]; exact hk), e, show a + (t + 1) = a + t + 1 by omega]
lemma restrict_faceSeq_seg' (D : P.SubData) (u0 v0 : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1))) :
    ∀ t, a + t ≤ b → (P.restrict D).faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t =
      P.faceSeq u0 v0 (a + t) := by
  intro t ht
  cases t with
  | zero => rfl
  | succ t =>
    rw [(P.restrict D).faceSeq_succ, P.restrict_dartSeq_seg' D u0 v0 hK t (by omega)]
    rfl
section CompFace
variable {P} {Z : Finset V} {u : V}
lemma compGraph_reachIn {a z : V} (ha : a ∈ P.comp Z u) (hz : z ∈ P.comp Z u) :
    (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).ReachIn ↑(P.comp Z u) a z := by
  rw [P.ind_reachIn _ _ subset_rfl]
  exact P.reachIn_of_mem_comp ha hz
lemma compGraph_nbr (hcard : 2 ≤ (P.comp Z u).card) {z : V} (hz : z ∈ P.comp Z u) :
    ∃ w, (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K z w := by
  obtain ⟨z', hz', hne⟩ : ∃ z' ∈ P.comp Z u, z' ≠ z :=
    Finset.exists_mem_ne (by omega) z
  rcases Relation.ReflTransGen.cases_head (compGraph_reachIn hz hz') with h | ⟨c, hc, -⟩
  · exact absurd h.symm hne
  · exact ⟨c, hc.1⟩
lemma compGraph_merged_of_onFace {u0 v0 : V} (h0 : P.adj u0 v0) {z : V} (hz : P.OnFace u0 v0 z) :
    ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z :=
  P.onFace_merged _ h0 hz
lemma compGraph_merged_of_adjZ {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    {z p : V} (hp : p ∈ Z) (hzp : P.adj z p) :
    ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
  obtain ⟨q, hq⟩ :=
    P.onFace_merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) h0 (hZ p hp)
  exact ⟨p, P.merged_around' _ h0 hq (P.not_mem_comp_of_mem hp) (P.adj_symm hzp)⟩
theorem compGraph_face {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b) :
    (∀ z ∈ P.comp Z u, (P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z) ∧
    (∀ c d, P.DartOnFace u0 v0 c d → c ∈ P.comp Z u → d ∈ P.comp Z u →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b c d) := by
  have ha : a ∈ P.comp Z u := hab.2.1
  refine ⟨?_, ?_⟩
  · intro z hz hzC
    obtain ⟨q, hq⟩ : ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
      rcases hzC with h | ⟨p, hp, hzp⟩
      · exact compGraph_merged_of_onFace h0 h
      · exact compGraph_merged_of_adjZ h0 hZ hp hzp
    exact P.merged_onFace _ h0 hab hM hq hz (compGraph_nbr hcard hz) (compGraph_reachIn ha hz)
  · intro c d hcd hc hd
    obtain ⟨m, hm⟩ := hcd
    have hMcd := P.merged_dartSeq (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 m
    have hadj := P.dartSeq_adj h0 m
    rw [hm] at hMcd hadj
    have hKcd : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K c d := ⟨hadj, hc, hd⟩
    exact P.merged_sameFace _ h0 hab hKcd hM hMcd (compGraph_reachIn ha hc)
lemma compGraph_base {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card)
    (hex : ∃ z ∈ P.comp Z u, P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) :
    ∃ a b, (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b ∧
      P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b := by
  obtain ⟨z, hz, hzC⟩ := hex
  obtain ⟨q, hq⟩ : ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
    rcases hzC with h | ⟨p, hp, hzp⟩
    · exact compGraph_merged_of_onFace h0 h
    · exact compGraph_merged_of_adjZ h0 hZ hp hzp
  obtain ⟨z', hK, hM⟩ := P.exists_kept_merged _ h0 hq (compGraph_nbr hcard hz)
  exact ⟨z, z', hK, hM⟩
theorem compGraph_outerFace {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card)
    (hex : ∃ z ∈ P.comp Z u, P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) :
    ∃ a b, (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).adj a b ∧
      (∀ z ∈ P.comp Z u, (P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) →
        (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z) ∧
      (∀ c d, P.DartOnFace u0 v0 c d → c ∈ P.comp Z u → d ∈ P.comp Z u →
        (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b c d) := by
  obtain ⟨a, b, hab, hM⟩ := compGraph_base h0 hZ hcard hex
  exact ⟨a, b, hab, compGraph_face h0 hZ hcard hab hM⟩
lemma compGraph_outerDart {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b) {t : ℕ}
    (ht : P.faceSeq u0 v0 t ∈ P.comp Z u) (ht1 : P.faceSeq u0 v0 (t + 1) ∈ P.comp Z u) :
    (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b
      (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
  (compGraph_face h0 hZ hcard hab hM).2 _ _ ⟨t, P.dartSeq_eq u0 v0 t⟩ ht ht1
lemma compGraph_faceSeq_seg {u0 v0 : V} (h0 : P.adj u0 v0) {t s : ℕ}
    (hseg : ∀ m, t ≤ m → m ≤ s → P.faceSeq u0 v0 m ∈ P.comp Z u) :
    ∀ r, t + r ≤ s →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).faceSeq
        (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) r = P.faceSeq u0 v0 (t + r) := by
  intro r hr
  refine P.restrict_faceSeq_seg' _ u0 v0 (b := s) ?_ r hr
  intro m h1 h2
  exact ⟨P.adj_faceSeq h0 m, hseg m h1 (by omega), hseg (m + 1) (by omega) (by omega)⟩
end CompFace
section Bridges
variable {P} {Z : Finset V} {u : V}
lemma comp_union_eq {T : Finset V} {w : V} (hw : w ∈ P.comp Z u) (hwT : w ∉ T) :
    P.comp (Z ∪ T) w =
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w := by
  have hsub : (↑(P.comp Z u \ T) : Set V) ⊆ ↑(P.comp Z u) :=
    Finset.coe_subset.2 Finset.sdiff_subset
  have hsub2 : (↑(P.comp Z u \ T) : Set V) ⊆ ↑(P.verts \ (Z ∪ T)) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_sdiff] at hz ⊢
    refine ⟨P.mem_verts_of_mem_comp hz.1, ?_⟩
    rw [Finset.mem_union, not_or]
    exact ⟨P.not_mem_of_mem_comp hz.1, hz.2⟩
  ext x
  rw [mem_comp, mem_comp, restrict_verts, indData_W, P.ind_reachIn _ _ hsub]
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ y, P.ReachIn ↑(P.verts \ (Z ∪ T)) w y →
        y ∈ P.comp Z u \ T ∧ P.ReachIn ↑(P.comp Z u \ T) w y := by
      intro y hy
      unfold ReachIn at hy
      induction hy with
      | refl => exact ⟨Finset.mem_sdiff.2 ⟨hw, hwT⟩, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hr⟩ := ih
        have hc := Finset.mem_sdiff.1 hbc.2.2
        rw [Finset.mem_union, not_or] at hc
        have hcK : c ∈ P.comp Z u := P.mem_comp_of_adj (Finset.mem_sdiff.1 hb).1 hbc.1 hc.2.1
        have hc' : c ∈ P.comp Z u \ T := Finset.mem_sdiff.2 ⟨hcK, hc.2.2⟩
        exact ⟨hc', hr.tail ⟨hbc.1, hb, hc'⟩⟩
    exact key x h
  · rintro ⟨hx, h⟩
    exact ⟨hsub2 hx, P.reachIn_mono hsub2 h⟩
lemma att_union_iff {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V} (hw : w ∈ P.comp Z u)
    (hwT : w ∉ T) {p : V} :
    p ∈ P.att (Z ∪ T) w ↔
      (p ∈ Z ∧ ∃ x ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w,
        P.adj x p) ∨
      p ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w := by
  rw [mem_att, mem_att, comp_union_eq hw hwT, Finset.mem_union]
  constructor
  · rintro ⟨hpZ | hpT, x, hx, hxp⟩
    · exact Or.inl ⟨hpZ, x, hx, hxp⟩
    · refine Or.inr ⟨hpT, x, hx, hxp, ?_, hT hpT⟩
      exact (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T w hx)).1
  · rintro (⟨hpZ, x, hx, hxp⟩ | ⟨hpT, x, hx, hxp⟩)
    · exact ⟨Or.inl hpZ, x, hx, hxp⟩
    · exact ⟨Or.inr hpT, x, hx, hxp.1⟩
lemma att_union_subset_of_not_mem {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V}
    (hwK : w ∉ P.comp Z u) : P.att (Z ∪ T) w ⊆ Z := by
  intro p hp
  obtain ⟨hpZT, x, hx, hxp⟩ := P.mem_att.1 hp
  rcases Finset.mem_union.1 hpZT with h | hpT
  · exact h
  · exfalso
    have hxZT := P.not_mem_of_mem_comp hx
    rw [Finset.mem_union, not_or] at hxZT
    have hxK : x ∈ P.comp Z u := P.mem_comp_of_adj (hT hpT) (P.adj_symm hxp) hxZT.1
    have hwx : w ∈ P.comp (Z ∪ T) x := P.mem_comp_symm hx
    rw [comp_union_eq hxK hxZT.2] at hwx
    exact hwK (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T x hwx)).1
theorem claim3_first {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b)
    {T : Finset V} (hT : T ⊆ P.comp Z u)
    (hTc : (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).Controls T
      {z | (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z})
    {w : V} (hw : w ∈ P.comp Z u) (hwT : w ∉ T)
    (hB : (∃ p ∈ Z, p ∈ P.att (Z ∪ T) w) ∨ ∃ x ∈ P.comp (Z ∪ T) w, P.OnFace u0 v0 x) :
    ((P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w).card ≤ 2 := by
  have hface := (compGraph_face h0 hZ hcard hab hM).1
  have hwH : w ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).verts \ T :=
    Finset.mem_sdiff.2 ⟨hw, hwT⟩
  have hxK : ∀ x ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w,
      x ∈ P.comp Z u := fun x hx => (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T w hx)).1
  rcases hB with ⟨p, hpZ, hp⟩ | ⟨x, hx, hxC⟩
  · rcases (att_union_iff hT hw hwT).1 hp with ⟨-, x, hx, hxp⟩ | hp'
    · exact hTc w hwH ⟨x, hx, hface x (hxK x hx) (Or.inr ⟨p, hpZ, hxp⟩)⟩
    · exfalso
      exact P.not_mem_comp_of_mem hpZ (hT ((P.restrict _).att_subset T w hp'))
  · rw [comp_union_eq hw hwT] at hx
    exact hTc w hwH ⟨x, hx, hface x (hxK x hx) (Or.inl hxC)⟩
end Bridges
end PGraph
end GNW
end

-- === MOD 22: GNW.PlanarOzekiGen ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma OzekiGProp.apply {Q : PGraph V} (h : OzekiGProp Q) {u0 v0 x y : V} (r : OzReq V)
    (h0 : Q.adj u0 v0) (hx : Q.OnFace u0 v0 x) (hy : y ∈ Q.verts) (hyf : Q.OnFace u0 v0 y)
    (hxy : x ≠ y) (hr : Q.ReqOn u0 v0 r) (hp : ∃ l, Q.IsPathFT l x y ∧ r.holds l) :
    ∃ l, Q.IsPathFT l x y ∧ r.holds l ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z} :=
  h r h0 hx hy hyf hxy hr hp
lemma ozekiI_of_G {Q : PGraph V} (h : OzekiGProp Q) : OzekiIProp Q := by
  intro u0 v0 x y a b h0 hx hy hyf hxy hab hpath
  exact h.apply (OzReq.edge a b) h0 hx hy hyf hxy hab hpath
theorem ozekiG_step' (Q : PGraph V) (hI2 : Q.TwoConnected → OzekiIProp Q)
    (hsmall : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card → OzekiGProp Q') :
    OzekiGProp Q := by
  intro u0 v0 x y r h0 hx hy hyf hxy hrOn hpath
  obtain ⟨l0, hl0, hl0r⟩ := hpath
  have hxv : x ∈ Q.verts := hl0.first_mem_verts
  by_cases h3 : Q.verts.card < 3
  ·
    refine ⟨l0, hl0, hl0r, Q.tutte_controls_of_verts_subset ?_ _⟩
    have hsub : ({x, y} : Finset V) ⊆ Q.verts := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hxv
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have hcard2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    have heq : ({x, y} : Finset V) = Q.verts := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq]
    intro z hz
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hl0.first_mem
    · rw [Finset.mem_singleton.1 hz]; exact hl0.last_mem
  by_cases h2 : Q.TwoConnected
  ·
    cases r with
    | none =>
      obtain ⟨a, b, hab, hp⟩ := Q.twoConn_none_edge h2 h0 hx hy hxy
      obtain ⟨T, hT, -, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
      exact ⟨T, hT, trivial, hTt, hTc⟩
    | edge a b =>
      have hab : Q.DartOnFace u0 v0 a b := hrOn
      have hl0r' : UsesEdge l0 a b := hl0r
      exact hI2 h2 h0 hx hy hyf hxy hab ⟨l0, hl0, hl0r'⟩
    | vert w =>
      have hw : Q.OnFace u0 v0 w := hrOn
      by_cases hwx : w = x
      · obtain ⟨a, b, hab, hp⟩ := Q.twoConn_none_edge h2 h0 hx hy hxy
        obtain ⟨T, hT, -, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
        refine ⟨T, hT, ?_, hTt, hTc⟩
        show w ∈ T
        rw [hwx]; exact hT.first_mem
      · obtain ⟨a, b, hab, hwab, hp⟩ := Q.twoConn_vert_edge h2 h0 hx hy hxy hw hwx
        obtain ⟨T, hT, hTe, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
        refine ⟨T, hT, ?_, hTt, hTc⟩
        show w ∈ T
        rcases hwab with rfl | rfl
        · exact hTe.mem_left
        · exact hTe.mem_right
  ·
    obtain ⟨W, v, hW, hxW, hvW, hcard, hbd, hreach, hcase⟩ :=
      Q.exists_split h2 (by omega) hxv hy hxy (hl0.reachIn fun z hz => hl0.mem_verts hz)
    have hMx := Q.onFace_merged (Q.indData W hW) h0 hx
    rcases hcase with hyW | ⟨hxv', hyW, hconnQ⟩
    ·
      have hl0W := path_mem_W hbd hl0 hxW hyW
      obtain ⟨x1, hK, hM, hconn, hnbr⟩ := side_setup hW hbd h0 hxW hyW hxy hreach hMx
      obtain ⟨T, hT, hTr, hTt, hTc⟩ :=
        (hsmall (Q.restrict (Q.indData W hW)) hcard).apply (u0 := x) (v0 := x1) (x := x) (y := y)
          r hK ⟨0, rfl⟩ hyW (side_onFace hW h0 hK hM hconn hnbr hyW (Q.onFace_merged _ h0 hyf))
          hxy (side_req hW h0 hK hM hconn hnbr hrOn hl0.isPath hl0W hl0r)
          ⟨l0, (Q.ind_isPathFT_iff W hW).2 ⟨hl0, hl0W⟩, hl0r⟩
      obtain ⟨hT', hTW⟩ := (Q.ind_isPathFT_iff W hW).1 hT
      have hS : T.toFinset ⊆ W := fun z hz => hTW z (List.mem_toFinset.1 hz)
      exact ⟨T, hT', hTr, lift_case1 hW h0 hK hM hconn hnbr hbd hS hTt hTc⟩
    ·
      have hW2 : insert v (Q.verts \ W) ⊆ Q.verts :=
        Finset.insert_subset (hW hvW) Finset.sdiff_subset
      have hbd2 : Q.Bdry (insert v (Q.verts \ W)) v := by
        intro p q hpq hp hq
        by_contra hpv
        have hpW : p ∉ W := by
          rcases Finset.mem_insert.1 hp with h | h
          · exact absurd h hpv
          · exact (Finset.mem_sdiff.1 h).2
        have hqW : q ∈ W := by
          by_contra hqW
          exact hq (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Q.adj_mem' hpq, hqW⟩))
        have hqv : q ≠ v := fun h => hq (h ▸ Finset.mem_insert_self _ _)
        exact hqv (hbd (Q.adj_symm hpq) hqW hpW)
      have hW12 : ∀ z, z ∈ W → z ∈ insert v (Q.verts \ W) → z = v := by
        intro z hz hz2
        rcases Finset.mem_insert.1 hz2 with h | h
        · exact h
        · exact absurd hz (Finset.mem_sdiff.1 h).2
      have hy2 : y ∈ insert v (Q.verts \ W) :=
        Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hy, hyW⟩)
      have hcard2 : (insert v (Q.verts \ W)).card < Q.verts.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hW2]
        exact ⟨x, hxv, fun h => hxv' (hW12 x hxW h)⟩
      have hvy : v ≠ y := fun h => hyW (h ▸ hvW)
      have hvl0 : v ∈ l0 := by
        by_contra hvl
        exact hyW (pathFT_mem_W hbd hl0 hxW
          (fun z hz hzv => hvl (hzv ▸ mem_of_mem_dropLast' hz)) y hl0.last_mem)
      obtain ⟨l₁, l₂, hl0e, hP1, hP2⟩ := hl0.exists_split hvl0
      have hnd := hl0.isPath.nodup
      rw [hl0e] at hnd
      have hv1 : v ∉ l₁ := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
      have hv2 : v ∉ l₂ := (List.nodup_cons.1 (hnd.sublist (List.sublist_append_right _ _))).1
      have hP1W : ∀ z ∈ l₁ ++ [v], z ∈ W := pathFT_mem_W hbd hP1 hxW (by
        rw [List.dropLast_concat]; intro z hz hzv; exact hv1 (hzv ▸ hz))
      have hP2W : ∀ z ∈ v :: l₂, z ∈ insert v (Q.verts \ W) := by
        have h := pathFT_mem_W hbd2 hP2.reverse hy2 (by
          rw [List.reverse_cons, List.dropLast_concat]
          intro z hz hzv; exact hv2 (hzv ▸ List.mem_reverse.1 hz))
        intro z hz; exact h z (List.mem_reverse.2 hz)
      rw [hl0e] at hl0r
      obtain ⟨r1, r2, hr1, hr2, hrOn1, hrOn2, hrr⟩ : ∃ r1 r2 : OzReq V,
          r1.holds (l₁ ++ [v]) ∧ r2.holds (v :: l₂) ∧ Q.ReqOn u0 v0 r1 ∧ Q.ReqOn u0 v0 r2 ∧
          (r1 = r ∨ r2 = r) := by
        rcases OzReq.holds_split hl0r with h | h
        · exact ⟨r, .none, h, trivial, hrOn, trivial, Or.inl rfl⟩
        · exact ⟨.none, r, trivial, h, trivial, hrOn, Or.inr rfl⟩
      obtain ⟨x1, hK1, hM1, hconn1, hnbr1⟩ := side_setup hW hbd h0 hxW hvW hxv' hreach hMx
      have hMv1 : ∃ p, Q.Merged (Q.indData W hW) u0 v0 p v := by
        obtain ⟨p, hp⟩ := Q.onFace_merged (Q.indData W hW) h0 hyf
        exact Q.merged_exit (Q.indData W hW) h0 hbd
          (hl0.reverse.reachIn (A := ↑Q.verts) fun z hz => hl0.mem_verts (List.mem_reverse.1 hz))
          hxW p hp hyW
      have hMv : ∃ p, Q.Merged (Q.indData (insert v (Q.verts \ W)) hW2) u0 v0 p v := by
        obtain ⟨p, hp⟩ := Q.onFace_merged (Q.indData (insert v (Q.verts \ W)) hW2) h0 hx
        exact Q.merged_exit (Q.indData (insert v (Q.verts \ W)) hW2) h0 hbd2
          (hl0.reachIn (A := ↑Q.verts) fun z hz => hl0.mem_verts hz) hy2 p hp
          (fun h => hxv' (hW12 x hxW h))
      obtain ⟨v1, hK2, hM2, hconn2, hnbr2⟩ := side_setup hW2 hbd2 h0 (Finset.mem_insert_self _ _)
        hy2 hvy (fun z hz => hconnQ v (hW hvW) z (hW2 hz)) hMv
      obtain ⟨T1, hT1, hT1r, hT1t, hT1c⟩ :=
        (hsmall (Q.restrict (Q.indData W hW)) hcard).apply (u0 := x) (v0 := x1) (x := x) (y := v)
          r1 hK1 ⟨0, rfl⟩ hvW (side_onFace hW h0 hK1 hM1 hconn1 hnbr1 hvW hMv1)
          hxv' (side_req hW h0 hK1 hM1 hconn1 hnbr1 hrOn1 hP1.isPath hP1W hr1)
          ⟨_, (Q.ind_isPathFT_iff W hW).2 ⟨hP1, hP1W⟩, hr1⟩
      obtain ⟨T2, hT2, hT2r, hT2t, hT2c⟩ :=
        (hsmall (Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)) hcard2).apply
          (u0 := v) (v0 := v1) (x := v) (y := y)
          r2 hK2 ⟨0, rfl⟩ hy2 (side_onFace hW2 h0 hK2 hM2 hconn2 hnbr2 hy2 (Q.onFace_merged _ h0 hyf))
          hvy (side_req hW2 h0 hK2 hM2 hconn2 hnbr2 hrOn2 hP2.isPath hP2W hr2)
          ⟨_, (Q.ind_isPathFT_iff (insert v (Q.verts \ W)) hW2).2 ⟨hP2, hP2W⟩, hr2⟩
      obtain ⟨hT1', hT1W⟩ := (Q.ind_isPathFT_iff W hW).1 hT1
      obtain ⟨hT2', hT2W⟩ := (Q.ind_isPathFT_iff (insert v (Q.verts \ W)) hW2).1 hT2
      have hT := Q.isPathFT_append hT1' hT2' (fun z h1 h2 => hW12 z (hT1W z h1) (hT2W z h2))
      refine ⟨T1 ++ T2.tail, hT, ?_, ?_⟩
      · rcases hrr with rfl | rfl
        · exact hT1r.mono (List.prefix_append _ _).isInfix
        · exact hT2r.mono (suffix_append_tail hT1'.2.2 hT2'.2.1).isInfix
      · have hvT : v ∈ (T1 ++ T2.tail).toFinset :=
          List.mem_toFinset.2 (List.mem_append_left _ hT1'.last_mem)
        obtain ⟨t2, ht2⟩ := List.head?_eq_some_iff.1 hT2'.2.1
        have hvt : v ∉ t2 := by
          have h := hT2'.isPath.nodup; rw [ht2] at h; exact (List.nodup_cons.1 h).1
        have hc1 : ∀ z ∈ (Q.restrict (Q.indData W hW)).verts,
            z ∈ T1.toFinset ↔ z ∈ (T1 ++ T2.tail).toFinset := by
          intro z hz
          rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, ht2, List.tail_cons]
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · exfalso
              have hz2 := hT2W z (by rw [ht2]; exact List.mem_cons_of_mem _ h)
              have hzv := hW12 z hz hz2
              rw [hzv] at h; exact hvt h
        have hc2 : ∀ z ∈ (Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).verts,
            z ∈ T2.toFinset ↔ z ∈ (T1 ++ T2.tail).toFinset := by
          intro z hz
          rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, ht2, List.tail_cons,
            List.mem_cons]
          constructor
          · rintro (h | h)
            · rw [h]; exact Or.inl hT1'.last_mem
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (hW12 z (hT1W z h) hz)
            · exact Or.inr h
        rw [(Q.restrict (Q.indData W hW)).isTutte_congr hc1] at hT1t
        rw [(Q.restrict (Q.indData W hW)).controls_congr hc1] at hT1c
        rw [(Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).isTutte_congr hc2] at hT2t
        rw [(Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).controls_congr hc2] at hT2c
        apply Q.tutte_controls_of_forall
        intro u hu
        have huS := (Finset.mem_sdiff.1 hu).2
        by_cases huW : u ∈ W
        · exact lift_side hW h0 hK1 hM1 hconn1 hnbr1 hbd (Or.inl hvT) hT1t hT1c
            (Finset.mem_sdiff.2 ⟨huW, huS⟩)
        · have huW2 : u ∈ insert v (Q.verts \ W) :=
            Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hu).1, huW⟩)
          exact lift_side hW2 h0 hK2 hM2 hconn2 hnbr2 hbd2 (Or.inl hvT) hT2t hT2c
            (Finset.mem_sdiff.2 ⟨huW2, huS⟩)
theorem ozekiG_of_I_lt (n : ℕ) (h : ∀ Q : PGraph V, Q.verts.card < n → OzekiIProp Q) :
    ∀ Q : PGraph V, Q.verts.card < n → OzekiGProp Q := by
  suffices key : ∀ m, ∀ Q : PGraph V, Q.verts.card = m → m < n → OzekiGProp Q from
    fun Q hQ => key _ Q rfl hQ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Q hQ hmn
    exact ozekiG_step' Q (fun _ => h Q (by omega))
      (fun Q' hQ' => ih _ (by omega) Q' rfl (by omega))
theorem ozekiG_of_IH {P : PGraph V} {R : PGraph V → Prop}
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiIProp Q ∧ R Q) :
    ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q :=
  ozekiG_of_I_lt _ fun Q hQ => (hIH Q hQ).1
end PGraph
end GNW
end

-- === MOD 23: GNW.PlanarOzekiStep1 ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma splice {T M : List V} {a b p q : V} (hT : P.IsPathFT T a b) (hp : p ∈ T) (hq : q ∈ T)
    (hpq : p ≠ q) (hM : P.IsPathFT M p q) (hMT : ∀ v ∈ M, v ∈ T → v = p ∨ v = q) :
    ∃ T', P.IsPathFT T' a b ∧ (∀ v ∈ M, v ∈ T') ∧ ∀ v ∈ T', v ∈ T ∨ v ∈ M := by
  have key : ∀ {T : List V} {a b : V} (A B : List V), P.IsPathFT T a b → T = A ++ p :: B →
      q ∈ B → (∀ v ∈ M, v ∈ T → v = p ∨ v = q) →
      ∃ T', P.IsPathFT T' a b ∧ (∀ v ∈ M, v ∈ T') ∧ ∀ v ∈ T', v ∈ T ∨ v ∈ M := by
    intro T a b A B hT hTe hqB hMT
    obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hqB
    subst hTe
    have h1 : P.IsPathFT (A ++ [p]) a p := hT.split.1
    have hT2 := hT.split.2
    have h3 : P.IsPathFT (q :: B2) q b := by
      have e : p :: (B1 ++ q :: B2) = (p :: B1) ++ q :: B2 := rfl
      rw [e] at hT2; exact hT2.split.2
    have hnd := hT.isPath.nodup
    have hd1 := List.disjoint_of_nodup_append hnd
    have hnd2 := (List.nodup_append.1 hnd).2.1
    have hpB : p ∉ B1 ++ q :: B2 := (List.nodup_cons.1 hnd2).1
    have hqA : q ∉ A := fun h => hd1 h (List.mem_cons_of_mem _ hqB)
    have hAM := P.isPathFT_append h1 hM (by
      intro v hv1 hv2
      rcases hMT v hv2 (by
        rcases List.mem_append.1 hv1 with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self) with h | h
      · exact h
      · exfalso; subst h
        rcases List.mem_append.1 hv1 with h | h
        · exact hqA h
        · exact hpq (List.mem_singleton.1 h).symm)
    have hfin := P.isPathFT_append hAM h3 (by
      intro v hv1 hv2
      have hvT : v ∈ A ++ p :: (B1 ++ q :: B2) := by
        rcases List.mem_cons.1 hv2 with h | h
        · rw [h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hqB)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      rcases List.mem_append.1 hv1 with h | h
      · exfalso
        rcases List.mem_append.1 h with h | h
        · exact hd1 h (by
            rcases List.mem_cons.1 hv2 with h' | h'
            · rw [h']; exact List.mem_cons_of_mem _ hqB
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h')))
        · rw [List.mem_singleton.1 h] at hv2
          exact hpB (List.mem_append_right _ hv2)
      · rcases hMT v (List.mem_of_mem_tail h) hvT with h' | h'
        · exfalso; rw [h'] at hv2; exact hpB (List.mem_append_right _ hv2)
        · exact h')
    refine ⟨_, hfin, ?_, ?_⟩
    · intro v hv
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hM.2.1
      rw [ht] at hv
      rcases List.mem_cons.1 hv with h | h
      · rw [h]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton_self _)))
      · rw [ht]; exact List.mem_append_left _ (List.mem_append_right _ h)
    · intro v hv
      rcases List.mem_append.1 hv with h | h
      · rcases List.mem_append.1 h with h | h
        · left
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append_left _ h
          · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
        · right; exact List.mem_of_mem_tail h
      · left
        exact List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  obtain ⟨A, B, hTe⟩ := List.append_of_mem hp
  have hqAB : q ∈ A ∨ q ∈ B := by
    rw [hTe] at hq
    rcases List.mem_append.1 hq with h | h
    · exact Or.inl h
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hpq
      · exact Or.inr h
  rcases hqAB with hqA | hqB
  · have hTr : T.reverse = B.reverse ++ p :: A.reverse := by rw [hTe]; simp
    obtain ⟨T', hT', hM', hT'T⟩ := key B.reverse A.reverse hT.reverse hTr
      (List.mem_reverse.2 hqA) (fun v hv hvT => hMT v hv (List.mem_reverse.1 hvT))
    refine ⟨T'.reverse, hT'.reverse, fun v hv => List.mem_reverse.2 (hM' v hv), ?_⟩
    intro v hv
    rcases hT'T v (List.mem_reverse.1 hv) with h | h
    · exact Or.inl (List.mem_reverse.1 h)
    · exact Or.inr h
  · exact key A B hT hTe hqB hMT
section Arc
variable {P} {u0 v0 : V} {n : ℕ}
lemma faceSeq_not_mem_outerSeg (hC : P.IsFaceCycle u0 v0 n) {j t : ℕ} (hjt : j < t)
    (htn : t < n) : P.faceSeq u0 v0 t ∉ P.outerSeg u0 v0 j := by
  intro h
  obtain ⟨i, hi, he⟩ := P.mem_outerSeg.1 h
  have := faceCycle_win hC (s := i) (t := t) (by omega) (by omega) he
  omega
lemma faceSeq_mem_verts (hC : P.IsFaceCycle u0 v0 n) (t : ℕ) : P.faceSeq u0 v0 t ∈ P.verts :=
  P.adj_mem (P.adj_faceSeq hC.1 t)
lemma faceSeq_mem_compSeg (hC : P.IsFaceCycle u0 v0 n) {j t : ℕ} (hjt : j < t) (htn : t < n) :
    P.faceSeq u0 v0 t ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : t = j
    · subst ht
      exact P.mem_comp_self (Finset.mem_sdiff.2 ⟨faceSeq_mem_verts hC _,
        faceSeq_not_mem_outerSeg hC (by omega) htn⟩)
    · exact P.mem_comp_of_adj (ih (by omega) (by omega)) (P.adj_faceSeq hC.1 t)
        (faceSeq_not_mem_outerSeg hC (by omega) htn)
end Arc
public structure OzStep1 where
  u0 : V
  v0 : V
  n : ℕ
  j : ℕ
  tw : ℕ
  y : V
  T : List V
  hC : P.IsFaceCycle u0 v0 n
  hjn : j + 1 < n
  hT : P.IsPathFT T (P.faceSeq u0 v0 (j + 1)) y
  hTK : ∀ z ∈ T, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))
  hw : P.faceSeq u0 v0 tw ∈ T
  htw1 : j + 1 ≤ tw
  htwn : tw < n
  hmax : ∀ t', tw < t' → t' < n → ¬ ∃ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y ∧
    (∀ z ∈ l, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))) ∧ P.faceSeq u0 v0 t' ∈ l
  hT1 : ∀ w ∈ P.verts \ (P.outerSeg u0 v0 j ∪ T.toFinset),
    (P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w \ P.outerSeg u0 v0 j).card ≤ 3
  hT2 : ∀ w ∈ P.verts \ (P.outerSeg u0 v0 j ∪ T.toFinset),
    ((∃ p ∈ P.outerSeg u0 v0 j, p ∈ P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w) ∨
      ∃ z ∈ P.comp (P.outerSeg u0 v0 j ∪ T.toFinset) w, P.OnFace u0 v0 z) →
    (P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w \ P.outerSeg u0 v0 j).card ≤ 2
  hlen : 3 ≤ T.length ∨ (T = [P.faceSeq u0 v0 (j + 1), y] ∧
    ∀ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y →
      (∀ z ∈ l, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))) →
      UsesEdge l (P.faceSeq u0 v0 (j + 1)) y)
  hyu : y ≠ P.faceSeq u0 v0 (j + 1)
  ty : ℕ
  hty : j + 1 < ty ∧ ty < n
  hyc : P.faceSeq u0 v0 ty = y
public noncomputable def delEdgeData (a b : V) : P.SubData where
  W := P.verts
  K := fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  K_symm := fun ⟨h, hn⟩ => ⟨P.adj_symm h, fun h' => hn (by tauto)⟩
  K_adj := fun h => h.1
  K_mem := fun h => P.adj_mem h.1
  W_sub := subset_rfl
lemma delEdgeData_eq (a b : V) : P.restrict (P.delEdgeData a b) = P.deleteEdge a b := rfl
lemma delEdge_comp_att {a b : V} (hab : P.adj a b) {S : Finset V} (ha : a ∈ S) (hb : b ∈ S)
    {u : V} (hu : u ∈ P.verts \ S) :
    P.comp S u = (P.restrict (P.delEdgeData a b)).comp S u ∧
      P.att S u = (P.restrict (P.delEdgeData a b)).att S u := by
  have hX : ({a, b} : Finset V) ⊆ (P.delEdgeData a b).W := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact P.adj_mem hab
    · rw [Finset.mem_singleton.1 hz]; exact P.adj_mem' hab
  have hbd : ∀ {a' b'}, P.adj a' b' → a' ∈ (P.delEdgeData a b).W → a' ∉ ({a, b} : Finset V) →
      (P.delEdgeData a b).K a' b' := by
    intro a' b' h _ ha'
    refine ⟨h, ?_⟩
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact ha' (Finset.mem_insert_self _ _)
    · exact ha' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hXS : ({a, b} : Finset V) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.1 hz]; exact hb
  obtain ⟨h1, h2⟩ := P.comp_att_restrict (P.delEdgeData a b) {a, b} hX hbd hXS hu
  have hc : ∀ z ∈ (P.restrict (P.delEdgeData a b)).verts, z ∈ S ∩ (P.delEdgeData a b).W ↔ z ∈ S := by
    intro z hz; rw [Finset.mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  rw [(P.restrict _).comp_congr hc] at h1
  rw [(P.restrict _).att_congr hc] at h2
  exact ⟨h1, h2⟩
theorem tutte_avoid_edge {a0 b0 p q : V} (hab0 : P.adj a0 b0)
    (hconn : ∀ z ∈ P.verts, P.ReachIn ↑P.verts p z) (hp : P.OnFace a0 b0 p) (hq : q ∈ P.verts)
    (hqf : P.OnFace a0 b0 q)
    (hpq : P.adj p q) {l : List V} (hl : P.IsPathFT l p q) (hlu : ¬ UsesEdge l p q)
    (hG : OzekiGProp (P.restrict (P.delEdgeData p q))) :
    ∃ T, P.IsPathFT T p q ∧ 3 ≤ T.length ∧ P.IsTutte T.toFinset ∧
      P.Controls T.toFinset {z | P.OnFace a0 b0 z} := by
  have hl' : (P.restrict (P.delEdgeData p q)).IsPathFT l p q := by
    rw [delEdgeData_eq, deleteEdge_isPathFT_iff]; exact ⟨hl, hlu⟩
  have hrpq : (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts p q :=
    hl'.reachIn (fun z hz => hl.mem_verts hz)
  have hconn' : ∀ z ∈ P.verts, (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts p z := by
    intro z hz
    have h := hconn z hz
    unfold ReachIn at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpb hbc ih =>
      have ih' := ih (P.reachIn_mem_of_mem hpb (hl.first_mem_verts))
      by_cases hK : (P.delEdgeData p q).K b c
      · exact Relation.ReflTransGen.tail ih' ⟨hK, hbc.2.1, hbc.2.2⟩
      · have hbc' : (b = p ∧ c = q) ∨ (b = q ∧ c = p) := by
          by_contra hn; exact hK ⟨hbc.1, hn⟩
        rcases hbc' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hrpq
        · exact Relation.ReflTransGen.refl
  have hpv : p ∈ P.verts := P.adj_mem hpq
  have hnbr : ∀ z ∈ P.verts, ∃ w, (P.delEdgeData p q).K z w := by
    intro z hz
    have : ∃ t, z ≠ t ∧ (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts z t := by
      by_cases hzp : z = p
      · subst hzp; exact ⟨q, P.adj_ne hpq, hrpq⟩
      · exact ⟨p, hzp, (P.restrict _).reachIn_symm (hconn' z hz)⟩
    obtain ⟨t, hne, hr⟩ := this
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc.1⟩
  obtain ⟨u, hu⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hp
  obtain ⟨p1, hK, hM⟩ := P.exists_kept_merged _ hab0 hu (hnbr p hpv)
  obtain ⟨T, hT, -, hTt, hTc⟩ := hG.apply OzReq.none (u0 := p) (v0 := p1) (x := p) (y := q) hK
    ⟨0, rfl⟩ hq (by
      obtain ⟨u', hu'⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hqf
      exact P.merged_onFace _ hab0 hK hM hu' hq (hnbr q hq) (hconn' q hq))
    (P.adj_ne hpq) trivial ⟨l, hl', trivial⟩
  have hT' : P.IsPathFT T p q ∧ ¬ UsesEdge T p q := by
    rw [delEdgeData_eq, deleteEdge_isPathFT_iff] at hT; exact hT
  have hpT : p ∈ T.toFinset := List.mem_toFinset.2 hT'.1.first_mem
  have hqT : q ∈ T.toFinset := List.mem_toFinset.2 hT'.1.last_mem
  refine ⟨T, hT'.1, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hT'.1.2.1
    rcases t with _ | ⟨b, t⟩
    · exfalso; have := hT'.1.2.2; rw [ht] at this; simp at this; exact P.adj_ne hpq this
    · rcases t with _ | ⟨c, t⟩
      · exfalso
        have hb := hT'.1.2.2; rw [ht] at hb; simp at hb
        apply hT'.2; rw [ht, hb]; exact Or.inl (List.infix_refl _)
      · rw [ht]; simp
  · intro u hu
    rw [(P.delEdge_comp_att hpq hpT hqT hu).2]
    exact hTt u hu
  · intro u hu ⟨w, hw, hwC⟩
    obtain ⟨hc, ha⟩ := P.delEdge_comp_att hpq hpT hqT hu
    rw [ha]
    rw [hc] at hw
    have hwv : w ∈ P.verts := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset _ u hw)).1
    obtain ⟨u', hu'⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hwC
    exact hTc u hu ⟨w, hw, P.merged_onFace _ hab0 hK hM hu' hwv (hnbr w hwv) (hconn' w hwv)⟩
theorem tutte_three_or_cut {a0 b0 p q w : V} (hab0 : P.adj a0 b0)
    (hconn : ∀ z ∈ P.verts, P.ReachIn ↑P.verts p z) (hp : P.OnFace a0 b0 p)
    (hqf : P.OnFace a0 b0 q)
    (hG : OzekiGProp (P.restrict (P.delEdgeData p q))) {T0 : List V}
    (hT0 : P.IsPathFT T0 p q) (hpq : p ≠ q) (hw : w ∈ T0) (hT0t : P.IsTutte T0.toFinset)
    (hT0c : P.Controls T0.toFinset {z | P.OnFace a0 b0 z}) :
    ∃ T, P.IsPathFT T p q ∧ w ∈ T ∧ P.IsTutte T.toFinset ∧
      P.Controls T.toFinset {z | P.OnFace a0 b0 z} ∧
      (3 ≤ T.length ∨ (T = [p, q] ∧ ∀ l, P.IsPathFT l p q → UsesEdge l p q)) := by
  by_cases h3 : 3 ≤ T0.length
  · exact ⟨T0, hT0, hw, hT0t, hT0c, Or.inl h3⟩
  have hT0e : T0 = [p, q] := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hT0.2.1
    rcases t with _ | ⟨b, t⟩
    · exfalso; have := hT0.2.2; rw [ht] at this; simp at this; exact hpq this
    · rcases t with _ | ⟨c, t⟩
      · have hb := hT0.2.2; rw [ht] at hb; simp at hb; rw [ht, hb]
      · exfalso; rw [ht] at h3; simp at h3
  by_cases hcut : ∀ l, P.IsPathFT l p q → UsesEdge l p q
  · exact ⟨T0, hT0, hw, hT0t, hT0c, Or.inr ⟨hT0e, hcut⟩⟩
  push_neg at hcut
  obtain ⟨l, hl, hlu⟩ := hcut
  have hpq' : P.adj p q := by
    have := hT0.1.isChain; rw [hT0e] at this; exact List.isChain_pair.1 this
  obtain ⟨T, hT, hT3, hTt, hTc⟩ := P.tutte_avoid_edge hab0 hconn hp (P.adj_mem' hpq') hqf hpq' hl hlu hG
  refine ⟨T, hT, ?_, hTt, hTc, Or.inl hT3⟩
  rw [hT0e] at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact hT.first_mem
  · rw [List.mem_singleton.1 hw]; exact hT.last_mem
section Sdiff
variable {P} {Z : Finset V} {u : V}
lemma att_union_sdiff {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V} (hw : w ∈ P.comp Z u)
    (hwT : w ∉ T) :
    P.att (Z ∪ T) w \ Z =
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w := by
  ext p
  rw [Finset.mem_sdiff, att_union_iff hT hw hwT]
  constructor
  · rintro ⟨h | h, hpZ⟩
    · exact absurd h.1 hpZ
    · exact h
  · intro h
    refine ⟨Or.inr h, fun hpZ => ?_⟩
    exact P.not_mem_comp_of_mem hpZ (hT ((P.restrict _).att_subset T w h))
end Sdiff
theorem ozeki_step1 (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {j : ℕ} (hjn : j + 1 < n) {y : V}
    (hy : y ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
    (hyu : y ≠ P.faceSeq u0 v0 (j + 1)) (hyf : P.OnFace u0 v0 y) :
    ∃ X : P.OzStep1, X.u0 = u0 ∧ X.v0 = v0 ∧ X.n = n ∧ X.j = j ∧ X.y = y := by
  have h0 : P.adj u0 v0 := hC.1
  have hu2K : P.faceSeq u0 v0 (j + 1) ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) :=
    faceSeq_mem_compSeg hC (by omega) hjn
  have hZ : ∀ p ∈ P.outerSeg u0 v0 j, P.OnFace u0 v0 p := P.outerSeg_onFace
  have hcard : 2 ≤ (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))).card := by
    have hsub : ({P.faceSeq u0 v0 (j + 1), y} : Finset V) ⊆
        P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hu2K
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hyu)] at this
    exact this
  have hcardH : (P.restrict (P.indData (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
      (P.comp_subset_verts _ _))).verts.card < P.verts.card := by
    show (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))).card < P.verts.card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (P.comp_subset_verts _ _)]
    refine ⟨P.faceSeq u0 v0 0, faceSeq_mem_verts hC 0, ?_⟩
    exact P.not_mem_comp_of_mem (P.mem_outerSeg.2 ⟨0, Nat.zero_le _, rfl⟩)
  obtain ⟨a, b, hab, hM⟩ := compGraph_base h0 hZ hcard
    ⟨_, hu2K, Or.inl ⟨j + 1, rfl⟩⟩
  have hface := compGraph_face h0 hZ hcard hab hM
  set K := P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) with hKdef
  let Good : ℕ → Prop := fun t => ∃ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y ∧
    (∀ z ∈ l, z ∈ K) ∧ P.faceSeq u0 v0 t ∈ l
  have hgood0 : Good (j + 1) := by
    obtain ⟨l, hl, hlK⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hu2K hy)
      (P.mem_verts_of_mem_comp hu2K) hu2K
    exact ⟨l, hl, hlK, hl.first_mem⟩
  have hFne : ((Finset.Ico (j + 1) n).filter Good).Nonempty :=
    ⟨j + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hjn⟩, hgood0⟩⟩
  set tw := ((Finset.Ico (j + 1) n).filter Good).max' hFne with htwdef
  have htwF := Finset.max'_mem _ hFne
  rw [← htwdef, Finset.mem_filter, Finset.mem_Ico] at htwF
  obtain ⟨⟨htw1, htwn⟩, l0, hl0, hl0K, hwl0⟩ := htwF
  have hmax : ∀ t', tw < t' → t' < n → ¬ Good t' := by
    intro t' h1 h2 hg
    have : t' ≤ tw := Finset.le_max' _ t' (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h2⟩, hg⟩)
    omega
  have hwK : P.faceSeq u0 v0 tw ∈ K := hl0K _ hwl0
  obtain ⟨T0, hT0H, hT0w, hT0t, hT0c⟩ := (hG _ hcardH).apply (OzReq.vert (P.faceSeq u0 v0 tw))
    (u0 := a) (v0 := b) (x := P.faceSeq u0 v0 (j + 1)) (y := y) hab
    (hface.1 _ hu2K (Or.inl ⟨j + 1, rfl⟩)) hy (hface.1 _ hy (Or.inl hyf)) (Ne.symm hyu)
    (hface.1 _ hwK (Or.inl ⟨tw, rfl⟩))
    ⟨l0, (P.ind_isPathFT_iff _ _).2 ⟨hl0, hl0K⟩, hwl0⟩
  obtain ⟨T, hTH, hTw, hTt, hTc, hlenH⟩ :=
    (P.restrict (P.indData (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
      (P.comp_subset_verts _ _))).tutte_three_or_cut hab
      (fun z hz => compGraph_reachIn hu2K hz) (hface.1 _ hu2K (Or.inl ⟨j + 1, rfl⟩))
      (hface.1 _ hy (Or.inl hyf)) (hG _ hcardH) hT0H (Ne.symm hyu) hT0w hT0t hT0c
  obtain ⟨hT, hTK⟩ := (P.ind_isPathFT_iff _ _).1 hTH
  have hTK' : T.toFinset ⊆ K := fun z hz => hTK z (List.mem_toFinset.1 hz)
  obtain ⟨ty, hty, hyc⟩ := faceCycle_idx hC hyf
  refine ⟨⟨u0, v0, n, j, tw, y, T, hC, hjn, hT, hTK, hTw, htw1, htwn, hmax, ?_, ?_, ?_, hyu,
    ty, ⟨?_, hty⟩, hyc⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro w hw
    have hwS := (Finset.mem_sdiff.1 hw).2
    rw [Finset.mem_union, not_or] at hwS
    by_cases hwK' : w ∈ K
    · rw [att_union_sdiff hTK' hwK' hwS.2]
      exact hTt w (Finset.mem_sdiff.2 ⟨hwK', hwS.2⟩)
    · have := att_union_subset_of_not_mem hTK' hwK'
      rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
  · intro w hw hB
    have hwS := (Finset.mem_sdiff.1 hw).2
    rw [Finset.mem_union, not_or] at hwS
    by_cases hwK' : w ∈ K
    · rw [att_union_sdiff hTK' hwK' hwS.2]
      exact claim3_first h0 hZ hcard hab hM hTK' hTc hwK' hwS.2 hB
    · have := att_union_subset_of_not_mem hTK' hwK'
      rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
  · rcases hlenH with h | ⟨he, hcut⟩
    · exact Or.inl h
    · exact Or.inr ⟨he, fun l hl hlK => hcut l ((P.ind_isPathFT_iff _ _).2 ⟨hl, hlK⟩)⟩
  · rcases Nat.lt_or_ge (j + 1) ty with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact P.not_mem_of_mem_comp hy (P.mem_outerSeg.2 ⟨ty, by omega, hyc⟩)
      · exact hyu (by rw [← hyc, h])
lemma path_mem_comp {l : List V} {a b : V} {Z : Finset V} (hl : P.IsPathFT l a b)
    (hZ : ∀ z ∈ l, z ∉ Z) : ∀ z ∈ l, z ∈ P.comp Z a := by
  intro z hz
  obtain ⟨l₁, l₂, rfl, h1, -⟩ := hl.exists_split hz
  refine P.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hl.mem_verts hz, hZ z hz⟩, h1.reachIn ?_⟩
  intro v hv
  have hv' : v ∈ l₁ ++ z :: l₂ := by
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hl.mem_verts hv', hZ v hv'⟩)
lemma eq_pair_of_usesEdge {l : List V} {a b : V} (hl : P.IsPathFT l a b) (hab : a ≠ b)
    (hu : UsesEdge l a b) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  have hnd := List.nodup_cons.1 hl.isPath.nodup
  rcases hu with ⟨s, r, h⟩ | ⟨s, r, h⟩
  · rcases s with _ | ⟨c, s⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rcases r with _ | ⟨d, r⟩
      · rfl
      · exfalso
        have hl2 := hl.2.2
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl2
        have hb : b ∈ d :: r := List.mem_of_getLast? hl2
        exact (List.nodup_cons.1 hnd.2).1 hb
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hnd.1 (by simp)
  · rcases s with _ | ⟨c, s⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm hab
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hnd.1 (by simp)
namespace OzStep1
variable {P} (X : P.OzStep1)
public def c (t : ℕ) : V := P.faceSeq X.u0 X.v0 t
public noncomputable def S : Finset V := P.outerSeg X.u0 X.v0 X.j
public noncomputable def K : Finset V := P.comp X.S (X.c (X.j + 1))
public noncomputable def R : Finset V := X.S ∪ X.T.toFinset
lemma T_sub_K : X.T.toFinset ⊆ X.K := fun z hz => X.hTK z (List.mem_toFinset.1 hz)
lemma c_mem_K {t : ℕ} (h1 : X.j < t) (h2 : t < X.n) : X.c t ∈ X.K :=
  faceSeq_mem_compSeg X.hC h1 h2
lemma not_mem_S_of_mem_K {z : V} (hz : z ∈ X.K) : z ∉ X.S := P.not_mem_of_mem_comp hz
lemma comp_sub_K {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T) {z : V} (hz : z ∈ P.comp X.R w) :
    z ∈ X.K ∧ z ∉ X.T := by
  have hwT' : w ∉ X.T.toFinset := by rwa [List.mem_toFinset]
  unfold R at hz
  rw [comp_union_eq (u := X.c (X.j + 1)) (Z := X.S) hwK hwT'] at hz
  have := (P.restrict _).comp_subset _ w hz
  rw [restrict_verts, indData_W, Finset.mem_sdiff, List.mem_toFinset] at this
  exact this
lemma hTS : ∀ z ∈ X.T, z ∉ P.outerSeg X.u0 X.v0 X.j :=
  fun z hz => P.not_mem_of_mem_comp (X.hTK z hz)
lemma htw : X.j + 1 ≤ X.tw ∧ X.tw < X.n := ⟨X.htw1, X.htwn⟩
lemma hwT : P.faceSeq X.u0 X.v0 X.tw ∈ X.T := X.hw
lemma hyf : P.OnFace X.u0 X.v0 X.y := ⟨X.ty, X.hyc⟩
lemma hT2G : ∀ w ∈ P.verts \ (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset),
    (∃ z ∈ P.comp (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset) w,
      (∃ s ∈ P.outerSeg X.u0 X.v0 X.j, P.adj z s) ∨
      (∃ t, X.j + 1 < t ∧ t < X.n ∧ z = P.faceSeq X.u0 X.v0 t)) →
    (P.att (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset) w \ P.outerSeg X.u0 X.v0 X.j).card ≤ 2 := by
  rintro w hw ⟨z, hz, h⟩
  apply X.hT2 w hw
  rcases h with ⟨s, hs, hzs⟩ | ⟨t, -, -, rfl⟩
  · exact Or.inl ⟨s, hs, P.mem_att.2 ⟨Finset.mem_union_left _ hs, z, hz, hzs⟩⟩
  · exact Or.inr ⟨_, hz, ⟨t, rfl⟩⟩
lemma hT3 : ∀ t, X.tw < t → t < X.n → ∀ l, P.IsPathFT l (P.faceSeq X.u0 X.v0 (X.j + 1)) X.y →
    (∀ z ∈ l, z ∉ P.outerSeg X.u0 X.v0 X.j) → P.faceSeq X.u0 X.v0 t ∉ l := by
  intro t h1 h2 l hl hlS hct
  exact X.hmax t h1 h2 ⟨l, hl, P.path_mem_comp hl hlS, hct⟩
lemma hlenG : 3 ≤ X.T.length ∨ ∀ l, P.IsPathFT l (P.faceSeq X.u0 X.v0 (X.j + 1)) X.y →
    (∀ z ∈ l, z ∉ P.outerSeg X.u0 X.v0 X.j) → l = [P.faceSeq X.u0 X.v0 (X.j + 1), X.y] := by
  rcases X.hlen with h | ⟨-, hcut⟩
  · exact Or.inl h
  · right
    intro l hl hlS
    exact P.eq_pair_of_usesEdge hl (Ne.symm X.hyu) (hcut l hl (P.path_mem_comp hl hlS))
theorem claim3_far {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T) {t' : ℕ} (ht1 : X.tw < t')
    (ht2 : t' < X.n) (hct : X.c t' ∈ P.comp X.R w) : (P.att X.R w \ X.S).card ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.1 hlt
  have hattT : ∀ z ∈ P.att X.R w \ X.S, z ∈ X.T ∧ ∃ d ∈ P.comp X.R w, P.adj d z := by
    intro z hz
    obtain ⟨hzR, hzS⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨hzR', d, hd, hdz⟩ := P.mem_att.1 hzR
    unfold R at hzR'
    rcases Finset.mem_union.1 hzR' with h | h
    · exact absurd h hzS
    · exact ⟨List.mem_toFinset.1 h, d, hd, hdz⟩
  have hFne : ((Finset.Icc X.tw t').filter (fun s => X.c s ∈ X.T)).Nonempty :=
    ⟨X.tw, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ht1.le⟩, X.hw⟩⟩
  set s1 := ((Finset.Icc X.tw t').filter (fun s => X.c s ∈ X.T)).max' hFne with hs1def
  have hs1F := Finset.max'_mem _ hFne
  rw [← hs1def, Finset.mem_filter, Finset.mem_Icc] at hs1F
  obtain ⟨⟨hs1a, hs1b⟩, hs1T⟩ := hs1F
  have hs1max : ∀ s, s1 < s → s ≤ t' → X.c s ∉ X.T := by
    intro s h1 h2 hs
    have : s ≤ s1 := Finset.le_max' _ s (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, hs⟩)
    omega
  have hctT : X.c t' ∉ X.T := (X.comp_sub_K hwK hwT hct).2
  have hs1t : s1 < t' := by
    rcases Nat.lt_or_eq_of_le hs1b with h | h
    · exact h
    · exfalso; rw [h] at hs1T; exact hctT hs1T
  have hE : ∀ r, s1 < r → r ≤ t' → X.c r ∈ P.comp X.R w := by
    intro r h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, r = t' - d := ⟨t' - r, by omega⟩
    induction d with
    | zero => simpa using hct
    | succ d ih =>
      have hd' : X.c (t' - d) ∈ P.comp X.R w := ih (by omega) (by omega)
      have hrS : X.c (t' - (d + 1)) ∉ X.S :=
        faceSeq_not_mem_outerSeg X.hC (by have := X.htw1; omega) (by omega)
      have hrT : X.c (t' - (d + 1)) ∉ X.T := hs1max _ h1 h2
      have hadj : P.adj (X.c (t' - d)) (X.c (t' - (d + 1))) := by
        have := P.adj_faceSeq X.hC.1 (t' - (d + 1))
        rw [show t' - (d + 1) + 1 = t' - d by omega] at this
        exact P.adj_symm this
      refine P.mem_comp_of_adj hd' hadj ?_
      unfold R; rw [Finset.mem_union, not_or, List.mem_toFinset]; exact ⟨hrS, hrT⟩
  obtain ⟨z, hz, hzs⟩ : ∃ z ∈ P.att X.R w \ X.S, z ≠ X.c s1 := by
    by_cases h : z1 = X.c s1
    · exact ⟨z2, hz2, fun h' => hz12 (h.trans h'.symm)⟩
    · exact ⟨z1, hz1, h⟩
  obtain ⟨hzT, d, hd, hdz⟩ := hattT z hz
  obtain ⟨L, hL, hLD⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hd hct)
    (P.mem_verts_of_mem_comp hd) hd
  obtain ⟨L₁, v, L₂, hLe, ⟨r, hr1, hr2, hrv⟩, hL₁⟩ := list_exists_first
    (fun v => ∃ r, s1 < r ∧ r ≤ t' ∧ X.c r = v) L ⟨_, hL.last_mem, t', hs1t, le_rfl, rfl⟩
  rw [hLe] at hL
  have hQ := hL.split.1.reverse
  rw [← hrv] at hQ
  have hA := faceCycle_arc_path X.hC (p := s1) (k := r - s1) (by have := X.htwn; omega)
  rw [show s1 + (r - s1) = r by omega] at hA
  have hAQ := P.isPathFT_append hA hQ (by
    intro v hv1 hv2
    obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 hv1
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hv2
    rcases hv2 with hv2 | hv2
    · exfalso
      by_cases hq : q = s1
      · subst hq
        have := (X.comp_sub_K hwK hwT (hLD _ (by rw [hLe]; exact List.mem_append_left _ hv2))).2
        exact this hs1T
      · exact hL₁ _ hv2 ⟨q, by omega, by omega, rfl⟩
    · exact hv2)
  have hzM : z ∉ seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail := by
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 h
      by_cases hq : q = s1
      · subst hq; exact hzs rfl
      · exact hs1max q (by omega) (by omega) hzT
    · have h' := List.mem_reverse.1 (List.mem_of_mem_tail h)
      have hzD : z ∈ P.comp X.R w := by
        rcases List.mem_append.1 h' with h' | h'
        · exact hLD _ (by rw [hLe]; exact List.mem_append_left _ h')
        · rw [List.mem_singleton.1 h']; exact hE r hr1 hr2
      exact (X.comp_sub_K hwK hwT hzD).2 hzT
  have hdl : (seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail).getLast? = some d := hAQ.2.2
  have hM := hAQ.concat hdz hzM
  have hMT : ∀ v ∈ seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail ++ [z],
      (v ∈ X.T → v = X.c s1 ∨ v = z) ∧ v ∈ X.K := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 h
        by_cases hq : q = s1
        · subst hq; exact ⟨fun _ => Or.inl rfl, X.hTK _ hs1T⟩
        · have hqD := hE q (by omega) (by omega)
          exact ⟨fun hT => absurd hT (X.comp_sub_K hwK hwT hqD).2, (X.comp_sub_K hwK hwT hqD).1⟩
      · have h' := List.mem_reverse.1 (List.mem_of_mem_tail h)
        have hvD : v ∈ P.comp X.R w := by
          rcases List.mem_append.1 h' with h' | h'
          · exact hLD _ (by rw [hLe]; exact List.mem_append_left _ h')
          · rw [List.mem_singleton.1 h']; exact hE r hr1 hr2
        exact ⟨fun hT => absurd hT (X.comp_sub_K hwK hwT hvD).2, (X.comp_sub_K hwK hwT hvD).1⟩
    · rw [List.mem_singleton.1 h]; exact ⟨fun _ => Or.inr rfl, X.hTK _ hzT⟩
  obtain ⟨T', hT', hMT', hT'T⟩ := P.splice X.hT hs1T hzT (Ne.symm hzs) hM
    (fun v hv _ => (hMT v hv).1 ‹_›)
  apply X.hmax r (by omega) (by have := X.htwn; omega)
  refine ⟨T', hT', ?_, hMT' _ ?_⟩
  · intro v hv
    rcases hT'T v hv with h | h
    · exact X.hTK v h
    · exact (hMT v h).2
  · apply List.mem_append_left
    apply List.mem_append_left
    exact (mem_seqArc _).2 ⟨r, by omega, by omega, rfl⟩
theorem claim3_near {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T)
    (hS : ∃ p ∈ X.S, p ∈ P.att X.R w) {t' : ℕ} (ht1 : X.j + 1 < t') (ht2 : t' < X.tw) :
    X.c t' ∉ P.comp X.R w := by
  intro hct
  obtain ⟨p, hpS, hp⟩ := hS
  obtain ⟨-, d, hd, hdp⟩ := P.mem_att.1 hp
  obtain ⟨s, hs, rfl⟩ := P.mem_outerSeg.1 hpS
  obtain ⟨L, hL, hLD⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hd hct)
    (P.mem_verts_of_mem_comp hd) hd
  have hpL : P.faceSeq X.u0 X.v0 s ∉ L := fun h =>
    X.not_mem_S_of_mem_K (X.comp_sub_K hwK hwT (hLD _ h)).1 hpS
  have hq := hL.cons (P.adj_symm hdp) hpL
  obtain ⟨A, B, hTe, hpre, -⟩ := X.hT.exists_split X.hw
  obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross X.hC (i := s) (j := X.j + 1) (k := t') (l := X.tw)
    (by omega) ht1 ht2 X.htwn hq hpre
  have hzT : z ∈ X.T := by
    rw [hTe]
    rcases List.mem_append.1 hz2 with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  rcases List.mem_cons.1 hz1 with h | h
  · rw [h] at hzT
    exact X.not_mem_S_of_mem_K (X.hTK _ hzT) hpS
  · exact (X.comp_sub_K hwK hwT (hLD _ h)).2 hzT
theorem claim3 {w : V} (hw : w ∈ P.verts \ X.R)
    (hS : ∃ p ∈ X.S, p ∈ P.att X.R w) {t' : ℕ} (ht1 : X.j + 1 ≤ t') (ht2 : t' < X.n)
    (hct : X.c t' ∈ P.comp X.R w) : (P.att X.R w \ X.S).card ≤ 1 := by
  have hwR := (Finset.mem_sdiff.1 hw).2
  unfold R at hwR
  rw [Finset.mem_union, not_or, List.mem_toFinset] at hwR
  by_cases hwK : w ∈ X.K
  · by_cases h : X.tw < t'
    · exact X.claim3_far hwK hwR.2 h ht2 hct
    · exfalso
      have hctT := (X.comp_sub_K hwK hwR.2 hct).2
      rcases Nat.lt_or_eq_of_le ht1 with h1 | h1
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h2 | h2
        · exact X.claim3_near hwK hwR.2 hS h1 h2 hct
        · rw [h2] at hctT; exact hctT X.hw
      · rw [← h1] at hctT
        exact hctT X.hT.first_mem
  · have := att_union_subset_of_not_mem (Z := X.S) (u := X.c (X.j + 1)) X.T_sub_K hwK
    unfold R
    rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
end OzStep1
end PGraph
end GNW
end

-- === MOD 24: GNW.PlanarBridgeCross ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma comp_disjoint_of_not_mem {S : Finset V} {u w : V} (hw : w ∉ P.comp S u) :
    Disjoint (P.comp S u) (P.comp S w) := by
  rcases P.comp_eq_or_disjoint S u w with h | h
  · by_cases hwS : w ∈ P.verts \ S
    · exact absurd (by rw [h]; exact P.mem_comp_self hwS) hw
    · rw [P.comp_eq_empty hwS]; exact Finset.disjoint_empty_right _
  · exact h
lemma exists_adj_of_mem_comp_union_att {S : Finset V} {u x : V}
    (hx : x ∈ P.comp S u ∪ P.att S u) : ∃ x' ∈ P.comp S u, x' = x ∨ P.adj x' x := by
  rcases Finset.mem_union.1 hx with h | h
  · exact ⟨x, h, Or.inl rfl⟩
  · obtain ⟨-, w, hw, hwx⟩ := P.mem_att.1 h
    exact ⟨w, hw, Or.inr hwx⟩
lemma mem_verts_of_mem_comp_union_att {S : Finset V} {u x : V}
    (hx : x ∈ P.comp S u ∪ P.att S u) : x ∈ P.verts := by
  obtain ⟨x', hx', h⟩ := P.exists_adj_of_mem_comp_union_att hx
  rcases h with rfl | h
  · exact P.mem_verts_of_mem_comp hx'
  · exact P.adj_mem' h
private lemma not_touch_of_mem_comp {S : Finset V} {a b x : V}
    (ht : x ∈ P.comp S a ∪ P.att S a) (hx : x ∈ P.comp S b)
    (hd : Disjoint (P.comp S a) (P.comp S b)) : False := by
  rcases Finset.mem_union.1 ht with h | h
  · exact Finset.disjoint_left.1 hd h hx
  · exact P.not_mem_of_mem_comp hx (P.att_subset S a h)
theorem exists_path_via_comp {S : Finset V} {u x y : V} (hx : x ∈ P.comp S u ∪ P.att S u)
    (hy : y ∈ P.comp S u ∪ P.att S u) :
    ∃ l, P.IsPathFT l x y ∧ ∀ z ∈ l, z = x ∨ z = y ∨ z ∈ P.comp S u := by
  set A : Set V := ↑(P.comp S u) ∪ {x, y} with hA
  have hxA : x ∈ A := by simp [hA]
  have hyA : y ∈ A := by simp [hA]
  have hcA : ∀ z ∈ P.comp S u, z ∈ A := fun z hz => by simp [hA, hz]
  obtain ⟨x', hx', hxx'⟩ := P.exists_adj_of_mem_comp_union_att hx
  obtain ⟨y', hy', hyy'⟩ := P.exists_adj_of_mem_comp_union_att hy
  have h1 : P.ReachIn A x x' := by
    rcases hxx' with rfl | h
    · exact P.reachIn_refl A _
    · exact P.reachIn_of_adj (P.adj_symm h) hxA (hcA _ hx')
  have h2 : P.ReachIn A x' y' :=
    P.reachIn_mono (fun z hz => hcA z hz) (P.reachIn_of_mem_comp hx' hy')
  have h3 : P.ReachIn A y' y := by
    rcases hyy' with rfl | h
    · exact P.reachIn_refl A _
    · exact P.reachIn_of_adj h (hcA _ hy') hyA
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn
    (P.reachIn_trans (P.reachIn_trans h1 h2) h3) (P.mem_verts_of_mem_comp_union_att hx) hxA
  refine ⟨l, hl, fun z hz => ?_⟩
  have := hlA z hz
  simp only [hA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at this
  tauto
lemma faceCycle_bridge_noCross_of_disjoint {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hd : Disjoint (P.comp S u) (P.comp S w)) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hi : P.faceSeq u0 v0 i ∈ P.comp S u ∪ P.att S u)
    (hk : P.faceSeq u0 v0 k ∈ P.comp S u ∪ P.att S u)
    (hj : P.faceSeq u0 v0 j ∈ P.comp S w ∪ P.att S w)
    (hl' : P.faceSeq u0 v0 l ∈ P.comp S w ∪ P.att S w) : False := by
  have hinj := hC.2.2.2
  obtain ⟨p, hp, hpz⟩ := P.exists_path_via_comp hi hk
  obtain ⟨q, hq, hqz⟩ := P.exists_path_via_comp hj hl'
  obtain ⟨z, hzp, hzq⟩ := P.faceCycle_noCross hC hij hjk hkl hl hp hq
  rcases hpz z hzp with rfl | rfl | hz1 <;> rcases hqz _ hzq with h2 | h2 | h2
  · have := hinj i j (by omega) (by omega) h2; omega
  · have := hinj i l (by omega) (by omega) h2; omega
  · exact P.not_touch_of_mem_comp hi h2 hd
  · have := hinj k j (by omega) (by omega) h2; omega
  · have := hinj k l (by omega) (by omega) h2; omega
  · exact P.not_touch_of_mem_comp hk h2 hd
  · exact P.not_touch_of_mem_comp hj (h2 ▸ hz1) hd.symm
  · exact P.not_touch_of_mem_comp hl' (h2 ▸ hz1) hd.symm
  · exact Finset.disjoint_left.1 hd hz1 h2
theorem faceCycle_bridge_noCross {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hi : P.faceSeq u0 v0 i ∈ P.comp S u ∪ P.att S u)
    (hk : P.faceSeq u0 v0 k ∈ P.comp S u ∪ P.att S u)
    (hj : P.faceSeq u0 v0 j ∈ P.comp S w ∪ P.att S w)
    (hl' : P.faceSeq u0 v0 l ∈ P.comp S w ∪ P.att S w) : False :=
  P.faceCycle_bridge_noCross_of_disjoint hC S (P.comp_disjoint_of_not_mem hw) hij hjk hkl hl
    hi hk hj hl'
theorem faceCycle_bridge_nested {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b a' b' : ℕ}
    (hbn : b < n) (hb'n : b' < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (ha' : P.faceSeq u0 v0 a' ∈ P.comp S w ∪ P.att S w)
    (hb' : P.faceSeq u0 v0 b' ∈ P.comp S w ∪ P.att S w) :
    (a ≤ a' ∧ b' ≤ b) ∨ (a' ≤ a ∧ b ≤ b') ∨ b ≤ a' ∨ b' ≤ a := by
  have hd := P.comp_disjoint_of_not_mem hw
  by_contra hcon
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd h1 (by omega) (by omega) hb'n
      ha hb ha' hb'
  · omega
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd.symm h1 (by omega) (by omega) hbn
      ha' hb' ha hb
public def _milestoneProp_1 : Prop := ∀ {V : Type} (P : PGraph V) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b m t : ℕ}
    (ham : a < m) (hmb : m < b) (hbn : b < n) (htn : t < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (hm : P.faceSeq u0 v0 m ∈ P.comp S w ∪ P.att S w)
    (ht : P.faceSeq u0 v0 t ∈ P.comp S w ∪ P.att S w), a ≤ t ∧ t ≤ b
theorem faceCycle_bridge_enclosed {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u : V} {a m b o : ℕ} (ham : a < m) (hmb : m < b) (hbn : b < n)
    (ho : o < a ∨ (b < o ∧ o < n))
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    {q : List V} (hq : P.IsPathFT q (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 o))
    (hqB : ∀ z ∈ q, z ∉ P.comp S u) (hqa : P.faceSeq u0 v0 a ∉ q)
    (hqb : P.faceSeq u0 v0 b ∉ q) : False := by
  obtain ⟨p, hp, hpz⟩ := P.exists_path_via_comp ha hb
  have hdisj : ∀ z, z ∈ p → z ∈ q → False := by
    intro z hzp hzq
    rcases hpz z hzp with rfl | rfl | h
    · exact hqa hzq
    · exact hqb hzq
    · exact hqB z hzq h
  rcases ho with ho | ⟨ho, hon⟩
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC ho ham hmb hbn hq.reverse hp
    exact hdisj z hz2 (List.mem_reverse.1 hz1)
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC ham hmb ho hon hp hq
    exact hdisj z hz1 hz2
public noncomputable def segTouch (u0 v0 : V) (S : Finset V) (u : V) (s e : ℕ) : Finset ℕ :=
  (Finset.Icc s e).filter (fun t => P.faceSeq u0 v0 t ∈ P.comp S u ∪ P.att S u)
lemma mem_segTouch {u0 v0 : V} {S : Finset V} {u : V} {s e t : ℕ} :
    t ∈ P.segTouch u0 v0 S u s e ↔
      s ≤ t ∧ t ≤ e ∧ P.faceSeq u0 v0 t ∈ P.comp S u ∪ P.att S u := by
  unfold segTouch
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc]
theorem segTouch_nested {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {s e : ℕ} (he : e < n)
    (hB : (P.segTouch u0 v0 S u s e).Nonempty) (hD : (P.segTouch u0 v0 S w s e).Nonempty) :
    ((P.segTouch u0 v0 S u s e).min' hB ≤ (P.segTouch u0 v0 S w s e).min' hD ∧
        (P.segTouch u0 v0 S w s e).max' hD ≤ (P.segTouch u0 v0 S u s e).max' hB) ∨
      ((P.segTouch u0 v0 S w s e).min' hD ≤ (P.segTouch u0 v0 S u s e).min' hB ∧
        (P.segTouch u0 v0 S u s e).max' hB ≤ (P.segTouch u0 v0 S w s e).max' hD) ∨
      (P.segTouch u0 v0 S u s e).max' hB ≤ (P.segTouch u0 v0 S w s e).min' hD ∨
      (P.segTouch u0 v0 S w s e).max' hD ≤ (P.segTouch u0 v0 S u s e).min' hB := by
  have m1 := P.mem_segTouch.1 (Finset.min'_mem _ hB)
  have m2 := P.mem_segTouch.1 (Finset.max'_mem _ hB)
  have m3 := P.mem_segTouch.1 (Finset.min'_mem _ hD)
  have m4 := P.mem_segTouch.1 (Finset.max'_mem _ hD)
  exact P.faceCycle_bridge_nested hC S hw (by omega) (by omega) m1.2.2 m2.2.2 m3.2.2 m4.2.2
end PGraph
end GNW
end

-- === MOD 25: GNW.PlanarParallel ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
private lemma bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all
private lemma bool_ne_not_m25 (x : Bool) : x ≠ !x := by
  cases x <;> decide
lemma reachIn_of_mem_isChain {A : Set V} :
    ∀ (l : List V) (x : V), (x :: l).IsChain P.adj → (∀ z ∈ x :: l, z ∈ A) →
      ∀ z ∈ x :: l, P.ReachIn A x z
  | [], x, _, _, z, hz => by rw [List.mem_singleton.1 hz]; exact P.reachIn_refl A x
  | b :: t, x, hc, hA, z, hz => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hz with rfl | hz
    · exact P.reachIn_refl A _
    · exact Relation.ReflTransGen.head ⟨hc.1, hA x (by simp), hA b (by simp)⟩
        (reachIn_of_mem_isChain t b hc.2 (fun w hw => hA w (List.mem_cons_of_mem _ hw)) z hz)
private lemma theta_half {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {a b : ℕ}
    (hab : a < b) (hbn : b < n) {v1 v2 : V} {L1 : List V}
    (h1 : P.IsPath (P.faceSeq u0 v0 a :: v1 :: (L1 ++ [P.faceSeq u0 v0 b])))
    (h1A : ∀ z ∈ v1 :: L1, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (hv2n : v2 ∉ v1 :: L1) (hv2arc : ∀ t, a ≤ t → t ≤ b → v2 ≠ P.faceSeq u0 v0 t)
    (hadj2 : P.adj (P.faceSeq u0 v0 a) v2) {o : ℕ}
    (hq : P.ReachIn {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} v2
      (P.faceSeq u0 v0 o))
    (hex1 : ∃ m, (P.rot (P.faceSeq u0 v0 a))^[m] (P.faceSeq u0 v0 (a + 1)) = v1)
    (hex2 : ∃ m, (P.rot (P.faceSeq u0 v0 a))^[m] (P.faceSeq u0 v0 (a + 1)) = v2) :
    ¬ Nat.find hex2 < Nat.find hex1 := by
  classical
  intro hlt
  obtain ⟨hadj0, -, -, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq hadj0
  have hch1 := h1.2.1
  have hnd1 := h1.2.2.1
  have hv1 : P.adj (c a) v1 := (List.isChain_cons_cons.1 hch1).1
  have hch1' : (v1 :: (L1 ++ [c b])).IsChain P.adj := (List.isChain_cons_cons.1 hch1).2
  have hlast : (v1 :: (L1 ++ [c b])).getLast (List.cons_ne_nil _ _) = c b := by simp
  let W1 : P.toSG.Walk (c a) (c b) := SimpleGraph.Walk.cons (P.toSG_adj hv1)
    ((P.listWalk v1 (L1 ++ [c b]) hch1').copy rfl hlast)
  have hW1supp : W1.support = c a :: v1 :: (L1 ++ [c b]) := by
    simp only [W1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      P.support_listWalk]
  have hW1 : W1.IsPath := by rw [SimpleGraph.Walk.isPath_def, hW1supp]; exact hnd1
  have hW1e : ∀ y, s(c a, y) ∈ W1.edges ↔ y = v1 := by
    intro y
    simp only [W1, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Sym2.congr_right.1 h
      · exfalso
        have := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h
        rw [P.support_listWalk] at this
        exact (List.nodup_cons.1 hnd1).1 this
    · rintro rfl; exact Or.inl rfl
  have hba : a + (b - a) = b := by omega
  let WA : P.toSG.Walk (c a) (c b) := (P.seqWalk c hcadj a (b - a)).copy rfl (congrArg c hba)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj a (b - a) (fun s t hs ht e => by
      have := hinj (a + s) (a + t) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, a ≤ t ∧ t < b ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ W1.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ W1.edges
      · exact W1.adj_of_mem_edges hA
      · have hB : s(x, y) ∈ WA.edges := by
          by_contra hB; exact h (iff_of_false hA hB)
        exact WA.adj_of_mem_edges hB)
    (fun v => by convert P.even_xor W1 WA hW1.isTrail hWA.isTrail v)
  have hσ : ∀ m, s (c m) (c (m + 1)) = s u0 v0 := fun m => side_dartSeq hface hadj0 m
  have hfree : ∀ x, x ∉ v1 :: L1 → (∀ t, a ≤ t → t ≤ b → x ≠ c t) → ∀ y, ¬ E x y := by
    intro x hx1 hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ W1.edges
    · have := W1.fst_mem_support_of_mem_edges hA
      rw [hW1supp] at this
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h
      · exact hxA a le_rfl hab.le h
      · exact hx1 (by rw [h]; exact List.mem_cons_self)
      · exact hx1 (List.mem_cons_of_mem _ h)
      · exact hxA b hab.le le_rfl h
    · have hB : s(x, y) ∈ WA.edges := by
        by_contra hB; exact hE (iff_of_false hA hB)
      obtain ⟨t, h1', h2', e⟩ := (memA x).1 (WA.fst_mem_support_of_mem_edges hB)
      exact hxA t h1' h2' e
  have hy1 : P.adj (c a) (c (a + 1)) := hcadj a
  have hv1y1 : v1 ≠ c (a + 1) := h1A v1 List.mem_cons_self (a + 1) (by omega) (by omega)
  have hEa : ∀ y, E (c a) y ↔ y = c (a + 1) ∨ y = v1 := by
    intro y
    have hAy : s(c a, y) ∈ WA.edges ↔ y = c (a + 1) := by
      rw [edgeA]
      constructor
      · rintro ⟨t, ht1, ht2, e⟩
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have := hinj a t (by omega) (by omega) e1; subst this; exact e2
        · have := hinj a (t + 1) (by omega) (by omega) e1; omega
      · rintro rfl; exact ⟨a, le_rfl, hab, rfl⟩
    simp only [E, hW1e, hAy]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      exact h ⟨fun h' => absurd h' hc.2, fun h' => absurd h' hc.1⟩
    · rintro (rfl | rfl)
      · intro h; exact hv1y1 (h.2 rfl).symm
      · intro h; exact hv1y1 (h.1 rfl)
  have hm1spec : (P.rot (c a))^[Nat.find hex1] (c (a + 1)) = v1 := Nat.find_spec hex1
  have hm2spec : (P.rot (c a))^[Nat.find hex2] (c (a + 1)) = v2 := Nat.find_spec hex2
  have hmid : ∀ m', 0 < m' → m' < Nat.find hex1 →
      ¬ E (c a) ((P.rot (c a))^[m'] (c (a + 1))) := by
    intro m' hpos hlt' hE
    rcases (hEa _).1 hE with h | h
    · have e1 := hm1spec
      rw [show Nat.find hex1 = (Nat.find hex1 - m') + m' by omega, Function.iterate_add_apply,
        h] at e1
      exact Nat.find_min hex1 (show Nat.find hex1 - m' < Nat.find hex1 by omega) e1
    · exact Nat.find_min hex1 hlt' h
  have hv2y1 : v2 ≠ c (a + 1) := hv2arc (a + 1) (by omega) (by omega)
  obtain ⟨m2', hm2'⟩ : ∃ k, Nat.find hex2 = k + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex2) with h | h
    · rw [h] at hm2spec; exact absurd hm2spec.symm hv2y1
    · exact ⟨Nat.find hex2 - 1, by omega⟩
  have hsv2 : s (c a) v2 = !(s u0 v0) := by
    have hy1' : P.adj (c a) (P.rot (c a) (c (a + 1))) := P.rot_adj hy1
    have harc := side_arc hface hflip hy1' m2' (fun m' hm' => by
      have := hmid (m' + 1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : (P.rot (c a))^[m2'] (P.rot (c a) (c (a + 1))) = v2 := by
      rw [← hm2spec, hm2', Function.iterate_succ_apply]
    rw [e] at harc
    rw [harc, hface (P.adj_symm hy1)]
    have hf := (hflip hy1).2 ((hEa _).2 (Or.inl rfl))
    rw [hσ a] at hf
    exact bool_eq_not_of_ne (Ne.symm hf)
  have hv2A : v2 ∈ {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ c t} := ⟨hv2n, hv2arc⟩
  have hoA := P.reachIn_mem_of_mem hq hv2A
  have hgood : ∀ x, P.ReachIn {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ c t} (c o) x →
      ∀ w, P.adj x w → s x w = s u0 v0 := by
    intro x hx
    unfold ReachIn at hx
    induction hx with
    | refl =>
      intro w hw
      rw [side_const hface hflip (hcadj o) hw (fun w' _ => hfree _ hoA.1 hoA.2 w')]
      exact hσ o
    | @tail x' x'' _ hst ih =>
      intro w hw
      obtain ⟨hxy, hx'A, hx''A⟩ := hst
      have e1 : s x'' x' = s u0 v0 := by
        rw [side_symm_of_not hflip hxy (hfree _ hx'A.1 hx'A.2 _)]; exact ih x'' hxy
      rw [side_const hface hflip (P.adj_symm hxy) hw (fun w' _ => hfree _ hx''A.1 hx''A.2 w')]
      exact e1
  have e1 : s v2 (c a) = s u0 v0 := hgood v2 (P.reachIn_symm hq) (c a) (P.adj_symm hadj2)
  have e2 : s (c a) v2 = s v2 (c a) :=
    side_symm_of_not hflip (P.adj_symm hadj2) (hfree _ hv2A.1 hv2A.2 _)
  rw [e2, e1] at hsv2
  exact bool_ne_not_m25 _ hsv2
theorem faceCycle_theta {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {a b : ℕ}
    (hab : a < b) (hbn : b < n) {v1 v2 : V} {L1 L2 : List V}
    (h1 : P.IsPath (P.faceSeq u0 v0 a :: v1 :: (L1 ++ [P.faceSeq u0 v0 b])))
    (h2 : P.IsPath (P.faceSeq u0 v0 a :: v2 :: (L2 ++ [P.faceSeq u0 v0 b])))
    (h1A : ∀ z ∈ v1 :: L1, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (h2A : ∀ z ∈ v2 :: L2, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (h12 : ∀ z ∈ v1 :: L1, z ∉ v2 :: L2) {o1 o2 : ℕ}
    (hq1 : ∃ z ∈ v1 :: L1, P.ReachIn
      {z | z ∉ v2 :: L2 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o1))
    (hq2 : ∃ z ∈ v2 :: L2, P.ReachIn
      {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o2)) :
    False := by
  have hy1 : P.adj (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) := P.adj_faceSeq hC.1 a
  have hv1 : P.adj (P.faceSeq u0 v0 a) v1 := (List.isChain_cons_cons.1 h1.2.1).1
  have hv2 : P.adj (P.faceSeq u0 v0 a) v2 := (List.isChain_cons_cons.1 h2.2.1).1
  have hex1 := P.rot_orbit hy1 hv1
  have hex2 := P.rot_orbit hy1 hv2
  have hreach : ∀ {v : V} {L L' : List V},
      P.IsPath (P.faceSeq u0 v0 a :: v :: (L ++ [P.faceSeq u0 v0 b])) →
      (∀ z ∈ v :: L, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t) → (∀ z ∈ v :: L, z ∉ L') →
      ∀ {o : ℕ}, (∃ z ∈ v :: L, P.ReachIn
        {z | z ∉ L' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o)) →
      P.ReachIn {z | z ∉ L' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} v
        (P.faceSeq u0 v0 o) := by
    intro v L L' hp hA hdisj o ⟨z, hz, hr⟩
    have hch : (v :: L).IsChain P.adj := by
      have := (List.isChain_cons_cons.1 hp.2.1).2
      exact this.subseg ⟨[], [P.faceSeq u0 v0 b], by simp⟩
    refine P.reachIn_trans (P.reachIn_of_mem_isChain L v hch ?_ z hz) hr
    intro w hw
    exact ⟨hdisj w hw, hA w hw⟩
  have hv2n : v2 ∉ v1 :: L1 := fun h => h12 v2 h List.mem_cons_self
  have hv1n : v1 ∉ v2 :: L2 := h12 v1 List.mem_cons_self
  have r1 := P.theta_half hC hab hbn h1 h1A hv2n (h2A v2 List.mem_cons_self) hv2
    (hreach h2 h2A (fun z hz h => h12 z h hz) hq2) hex1 hex2
  have r2 := P.theta_half hC hab hbn h2 h2A hv1n (h1A v1 List.mem_cons_self) hv1
    (hreach h1 h1A h12 hq1) hex2 hex1
  have hne : Nat.find hex1 ≠ Nat.find hex2 := by
    intro e
    have h' := Nat.find_spec hex1
    rw [e, Nat.find_spec hex2] at h'
    exact hv1n (by rw [← h']; exact List.mem_cons_self)
  omega
theorem faceCycle_parallel_bridges {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b : ℕ} (hab : a < b) (hbn : b < n)
    (harc : ∀ t, a ≤ t → t ≤ b → P.faceSeq u0 v0 t ∈ S)
    (hua : P.faceSeq u0 v0 a ∈ P.att S u) (hub : P.faceSeq u0 v0 b ∈ P.att S u)
    (hwa : P.faceSeq u0 v0 a ∈ P.att S w) (hwb : P.faceSeq u0 v0 b ∈ P.att S w)
    {du dw : V} (hdu : du ∈ P.comp S u) (hdw : dw ∈ P.comp S w) {o1 o2 : ℕ}
    (hq1 : P.ReachIn {z | z ∉ P.comp S w ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} du
      (P.faceSeq u0 v0 o1))
    (hq2 : P.ReachIn {z | z ∉ P.comp S u ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} dw
      (P.faceSeq u0 v0 o2)) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hinj := hC.2.2.2
  have hcab : P.faceSeq u0 v0 a ≠ P.faceSeq u0 v0 b := fun e => by
    have := hinj a b (by omega) hbn e; omega
  have arch : ∀ {r : V}, P.faceSeq u0 v0 a ∈ P.att S r → P.faceSeq u0 v0 b ∈ P.att S r →
      ∃ v L, P.IsPath (P.faceSeq u0 v0 a :: v :: (L ++ [P.faceSeq u0 v0 b])) ∧
        ∀ z ∈ v :: L, z ∈ P.comp S r := by
    intro r hra hrb
    obtain ⟨-, x, hx, hxa⟩ := P.mem_att.1 hra
    obtain ⟨-, y, hy, hyb⟩ := P.mem_att.1 hrb
    obtain ⟨L, hL, hLc⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx hy)
      (P.mem_verts_of_mem_comp hx) hx
    have hbL : P.faceSeq u0 v0 b ∉ L := fun h =>
      P.not_mem_of_mem_comp (hLc _ h) (harc b hab.le le_rfl)
    have haL : P.faceSeq u0 v0 a ∉ L ++ [P.faceSeq u0 v0 b] := by
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => P.not_mem_of_mem_comp (hLc _ h) (harc a le_rfl hab.le), hcab⟩
    have hp := (hL.concat hyb hbL).cons (P.adj_symm hxa) haL
    obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 hL.2.1
    exact ⟨x, L', hp.1, hLc⟩
  have hnotarc : ∀ {r z : V}, z ∈ P.comp S r → ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t := by
    intro r z hz t h1 h2 e
    exact P.not_mem_of_mem_comp hz (by rw [e]; exact harc t h1 h2)
  obtain ⟨v1, L1, hp1, hc1⟩ := arch hua hub
  obtain ⟨v2, L2, hp2, hc2⟩ := arch hwa hwb
  refine P.faceCycle_theta (o1 := o1) (o2 := o2) hC hab hbn hp1 hp2 (fun z hz => hnotarc (hc1 z hz))
    (fun z hz => hnotarc (hc2 z hz))
    (fun z hz hz2 => Finset.disjoint_left.1 hd (hc1 z hz) (hc2 z hz2)) ?_ ?_
  · refine ⟨v1, List.mem_cons_self, P.reachIn_trans ?_ (P.reachIn_mono ?_ hq1)⟩
    · refine P.reachIn_mono ?_ (P.reachIn_of_mem_comp (hc1 v1 List.mem_cons_self) hdu)
      intro z hz
      exact ⟨fun h => Finset.disjoint_left.1 hd hz (hc2 z h), hnotarc hz⟩
    · intro z hz
      exact ⟨fun h => hz.1 (hc2 z h), hz.2⟩
  · refine ⟨v2, List.mem_cons_self, P.reachIn_trans ?_ (P.reachIn_mono ?_ hq2)⟩
    · refine P.reachIn_mono ?_ (P.reachIn_of_mem_comp (hc2 v2 List.mem_cons_self) hdw)
      intro z hz
      exact ⟨fun h => Finset.disjoint_left.1 hd (hc1 z h) hz, hnotarc hz⟩
    · intro z hz
      exact ⟨fun h => hz.1 (hc1 z h), hz.2⟩
end PGraph
end GNW
end


section GNWBridge
open SimpleGraph OMA.S_wp_grunbaum_nash_williams_conjecture

private lemma sameCycle_iff_exists_nat_pow {α : Type*} [Fintype α] (φ : Equiv.Perm α) (x y : α) :
    φ.SameCycle x y ↔ ∃ k : ℕ, (φ ^ k) x = y := by
  constructor
  · rintro ⟨n, rfl⟩
    have hpos : (0 : ℤ) < (orderOf φ : ℤ) := by exact_mod_cast orderOf_pos φ
    set m : ℤ := (orderOf φ : ℤ)
    set r : ℤ := n % m
    have hr0 : 0 ≤ r := Int.emod_nonneg n (ne_of_gt hpos)
    refine ⟨r.toNat, ?_⟩
    have hr : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hpow : φ ^ (r.toNat : ℕ) = φ ^ n := by
      rw [← zpow_natCast, hr]
      have hdiv : n = r + m * (n / m) := by
        have := Int.emod_add_mul_ediv n m
        omega
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, show (φ ^ m) = 1 from by
        change φ ^ (orderOf φ : ℤ) = 1
        rw [zpow_natCast, pow_orderOf_eq_one], one_zpow, mul_one]
    rw [hpow]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

private lemma orbit_eq_iff_sameCycle {α : Type*} [Fintype α] (φ : Equiv.Perm α) (x y : α) :
    (Set.range fun k : ℕ => (φ ^ k) x) = (Set.range fun k : ℕ => (φ ^ k) y) ↔ φ.SameCycle x y := by
  constructor
  · intro h
    have hy : y ∈ Set.range fun k : ℕ => (φ ^ k) x := by
      rw [h]; exact ⟨0, by simp⟩
    exact (sameCycle_iff_exists_nat_pow φ x y).2 hy
  · intro hxy
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      have hyz : φ.SameCycle y ((φ ^ k) x) :=
        hxy.symm.trans ((sameCycle_iff_exists_nat_pow φ x _).2 ⟨k, rfl⟩)
      exact (sameCycle_iff_exists_nat_pow φ y _).1 hyz
    · rintro ⟨k, rfl⟩
      have hxz : φ.SameCycle x ((φ ^ k) y) :=
        hxy.trans ((sameCycle_iff_exists_nat_pow φ y _).2 ⟨k, rfl⟩)
      exact (sameCycle_iff_exists_nat_pow φ x _).1 hxz

private lemma faceCount_eq_numFaces {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : G.RotationSystem) :
    faceCount G (facePerm G ρ.σ) = ρ.numFaces := by
  have hφ : ρ.toCMap.φ = facePerm G ρ.σ := Equiv.ext fun _ => rfl
  unfold faceCount SimpleGraph.RotationSystem.numFaces GNW.CMap.numF GNW.CMap.Face
  rw [show ρ.toCMap.faceSetoid = Equiv.Perm.SameCycle.setoid (facePerm G ρ.σ) by
    unfold GNW.CMap.faceSetoid; rw [hφ]]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (facePerm G ρ.σ)) → faceOrbits G (facePerm G ρ.σ) :=
    Quotient.lift (fun d => ⟨Set.range fun k : ℕ => (facePerm G ρ.σ ^ k) d, ⟨d, rfl⟩⟩)
      (fun a b hab => Subtype.ext ((orbit_eq_iff_sameCycle (facePerm G ρ.σ) a b).2 hab))
  have hf_inj : Function.Injective f := by
    intro q1 q2 hq
    refine Quotient.inductionOn₂ q1 q2 (fun a b h => ?_) hq
    exact Quotient.sound ((orbit_eq_iff_sameCycle (facePerm G ρ.σ) a b).1 (congrArg Subtype.val h))
  have hf_surj : Function.Surjective f := by
    rintro ⟨S, d, rfl⟩
    exact ⟨Quotient.mk _ d, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm

private theorem _gnw_bridge (hG : GNW.GrunbaumNashWilliams.{0}) :
    type_of% @OMA.S_wp_grunbaum_nash_williams_conjecture.main := by
  intro V G _ _ _ h4 hTor
  have hK4 : G.IsKVertexConnected 4 := by
    refine ⟨?_, ?_⟩
    · rw [ENat.card_eq_coe_fintype_card]
      have h5 := h4.1
      exact_mod_cast (by omega : 4 < Fintype.card V)
    · intro S hS
      classical
      have hcard : S.toFinset.card ≤ 3 := by
        rw [Set.encard_eq_coe_toFinset_card] at hS
        have : S.toFinset.card < 4 := by exact_mod_cast hS
        omega
      have hc := h4.2 S.toFinset hcard
      rwa [Set.coe_toFinset] at hc
  have hGTor : G.IsToroidal := by
    obtain ⟨σ, ⟨hfst, hcyc⟩, heuler⟩ := hTor
    let ρ : G.RotationSystem :=
      { σ := σ
        fst_σ := hfst
        sameCycle := fun d e hde => by
          obtain ⟨k, hk⟩ := hcyc d e hde.symm
          exact ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩ }
    refine ⟨G, le_rfl, (hK4.connected (by norm_num)).preconnected, ρ, ?_⟩
    unfold SimpleGraph.RotationSystem.euler
    rw [Nat.card_eq_fintype_card, ← faceCount_eq_numFaces G ρ]
    have hE : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rfl
    rw [hE]
    linarith
  exact hG V G hK4 hGTor

end GNWBridge

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2

def H1 : Prop := GNW.PGraph._milestoneProp_1

def H2 : Prop := GNW.PGraph._milestoneProp_1 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → type_of% @OMA.S_wp_grunbaum_nash_williams_conjecture.main := by
  intro h1 h2
  exact _gnw_bridge (h2 (@h1))

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2
