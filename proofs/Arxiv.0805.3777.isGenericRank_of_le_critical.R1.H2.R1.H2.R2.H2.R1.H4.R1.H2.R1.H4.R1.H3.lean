import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor.Growth

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

end CriticalTensor.Growth

namespace CriticalAugmented

/-- Coordinates for ordinary rank-one tensors and the pairs that define full coordinate fibers. -/
structure Factors (A B C R U V W K : Type) where
  x : R → A → K
  y : R → B → K
  z : R → C → K
  ay : U → B → K
  az : U → C → K
  bx : V → A → K
  bz : V → C → K
  cx : W → A → K
  cy : W → B → K

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ, Detect F

end CriticalAugmented

namespace CriticalAugmented

variable {A B C R U V W K L : Type}

def Factors.map (F : Factors A B C R U V W K) (p : K → L) : Factors A B C R U V W L :=
  ⟨fun t i => p (F.x t i), fun t j => p (F.y t j), fun t k => p (F.z t k),
   fun t j => p (F.ay t j), fun t k => p (F.az t k), fun t i => p (F.bx t i),
   fun t k => p (F.bz t k), fun t i => p (F.cx t i), fun t j => p (F.cy t j)⟩

abbrev Row (A B C R U V W : Type) := ((R ⊕ U) × A) ⊕ (((R ⊕ V) × B) ⊕ ((R ⊕ W) × C))

/-- Each row tests a single coordinate direction in an ordinary tangent or extra fiber. -/
def rows [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Matrix (Row A B C R U V W) (A × B × C) K :=
  fun row d => row.elim
    (fun q => if d.1=q.2 then q.1.elim F.y F.ay d.2.1 * q.1.elim F.z F.az d.2.2 else 0)
    (Sum.elim (fun q => if d.2.1=q.2 then q.1.elim F.x F.bx d.1 * q.1.elim F.z F.bz d.2.2 else 0)
      (fun q => if d.2.2=q.2 then q.1.elim F.x F.cx d.1 * q.1.elim F.y F.cy d.2.1 else 0))

theorem rows_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (F : Factors A B C R U V W K) (p : K →+* L) : (rows F).map p = rows (F.map p) := by
  ext q d
  rcases q with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩ <;> simp [Matrix.map_apply,rows,Factors.map,apply_ite] <;> split <;> simp_all

theorem injective_rows_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (F : Factors A B C R U V W K) : Function.Injective (rows F).mulVec ↔ Detect F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (rows F).mulVec (pack H) (.inl (t,i)) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inl (t,i)) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (rows F).mulVec (pack H) (.inr (.inl (t,j))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inl (t,j))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (rows F).mulVec (pack H) (.inr (.inr (t,k))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inr (t,k))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c'
    have zero : (rows F).mulVec (pack H)=0 := by
      funext row
      rcases row with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
    have vanish := inject (zero.trans (Matrix.mulVec_zero (rows F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (rows F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (rows F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_rows_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((rows (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect (names.map p) := by
  rw [rows_map, injective_rows_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

end CriticalAugmented

namespace CriticalAugmented

/-- Coordinates belonging to just one side of a first-axis splitting. -/
inductive SideCoord (a b c r β γ : ℕ) where
  | x (t : Fin r) (i : Fin a)
  | y (t : Fin r) (j : Fin b)
  | z (t : Fin r) (k : Fin c)
  | bx (t : Fin β) (i : Fin a)
  | bz (t : Fin β) (k : Fin c)
  | cx (t : Fin γ) (i : Fin a)
  | cy (t : Fin γ) (j : Fin b)

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

abbrev Scalars (a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ) :=
  SideCoord a₁ b c r₁ β₁ γ₁ ⊕ (SideCoord a₂ b c r₂ β₂ γ₂ ⊕ (Fin α × (Fin b ⊕ Fin c)))

/-- The additional A-fibers on the first side share their second and third
factors with exactly the ordinary points on the second side, including their labels. -/
def leftNames : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inl (.x t i), fun t j => .inl (.y t j), fun t k => .inl (.z t k),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inr (.inl (.y t j))),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inr (.inl (.z t k))),
   fun t i => .inl (.bx t i), fun t k => .inl (.bz t k),
   fun t i => .inl (.cx t i), fun t j => .inl (.cy t j)⟩

def rightNames : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inr (.inl (.x t i)), fun t j => .inr (.inl (.y t j)), fun t k => .inr (.inl (.z t k)),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inl (.y t j)),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inl (.z t k)),
   fun t i => .inr (.inl (.bx t i)), fun t k => .inr (.inl (.bz t k)),
   fun t i => .inr (.inl (.cx t i)), fun t j => .inr (.inl (.cy t j))⟩

def SideCoord.read {a b c r α β γ : ℕ} {K : Type}
    (F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) K) :
    SideCoord a b c r β γ → K
  | .x t i => F.x t i
  | .y t j => F.y t j
  | .z t k => F.z t k
  | .bx t i => F.bx t i
  | .bz t k => F.bz t k
  | .cx t i => F.cx t i
  | .cy t j => F.cy t j

def extendLeft (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inl q => SideCoord.read F q
  | .inr (.inl (.y t j)) => F.ay (Fin.natAdd α t) j
  | .inr (.inl (.z t k)) => F.az (Fin.natAdd α t) k
  | .inr (.inl _) => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₂ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₂ t) k

def extendRight (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inr (.inl q) => SideCoord.read F q
  | .inl (.y t j) => F.ay (Fin.natAdd α t) j
  | .inl (.z t k) => F.az (Fin.natAdd α t) k
  | .inl _ => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₁ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₁ t) k

theorem left_realizes
    (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    leftNames.map (extendLeft (a₂:=a₂) (β₂:=β₂) (γ₂:=γ₂) (α:=α) F) = F := by
  cases F
  unfold Factors.map leftNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendLeft]

theorem right_realizes
    (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    rightNames.map (extendRight (a₁:=a₁) (β₁:=β₁) (γ₁:=γ₁) (α:=α) F) = F := by
  cases F
  unfold Factors.map rightNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendRight]

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (leftNames.map p) ∧ Detect (rightNames.map p) := by
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_rows_iff L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_rows_iff R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (rows (L.map X)) (rows (R.map X)) hL hR
  exact ⟨p,(eval_rows_iff L p).mp l,(eval_rows_iff R p).mp r⟩

end CriticalAugmented

namespace CriticalAugmented

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

/-- Place each ordinary mark and each B- or C-fiber on its own summand of the first axis.
The A-fibers retain both first-axis summands. -/
def parentFactors (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) :
    Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂)) (Fin α) (Fin (β₁+β₂)) (Fin (γ₁+γ₂)) ℂ :=
  ⟨Fin.append (fun t => Fin.append (fun i => p (.inl (.x t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.x t i))))),
   Fin.append (fun t j => p (.inl (.y t j))) (fun t j => p (.inr (.inl (.y t j)))),
   Fin.append (fun t k => p (.inl (.z t k))) (fun t k => p (.inr (.inl (.z t k)))),
   (fun t j => p (.inr (.inr (t,.inl j)))), (fun t k => p (.inr (.inr (t,.inr k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.bx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.bx t i))))),
   Fin.append (fun t k => p (.inl (.bz t k))) (fun t k => p (.inr (.inl (.bz t k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.cx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.cx t i))))),
   Fin.append (fun t j => p (.inl (.cy t j))) (fun t j => p (.inr (.inl (.cy t j))))⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) (left : Detect (leftNames.map p)) (right : Detect (rightNames.map p)) :
    Detect (parentFactors p) := by
  intro H ha hb hc hα hβ hγ
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented



namespace CriticalAugmented

/-- The primal augmented tangent expression with unrestricted coefficients in every tangent direction. -/
def Full {A B C R U V W K : Type} [Fintype R] [Fintype U] [Fintype V] [Fintype W] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ T : A → B → C → K,
    ∃ u : R → A → K, ∃ v : R → B → K, ∃ w : R → C → K,
    ∃ a : U → A → K, ∃ b : V → B → K, ∃ c : W → C → K, ∀ i j k,
      T i j k = (∑ t, (u t i*(F.y t j*F.z t k) + F.x t i*(v t j*F.z t k) +
        F.x t i*(F.y t j*w t k))) + (∑ t,a t i*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(b t j*F.bz t k)) + (∑ t,F.cx t i*(F.cy t j*c t k))

/-- Finite-dimensional duality identifies the six annihilation tests with
the actual primal spans of ordinary tangents and of all three kinds of extra fibers. -/
theorem detect_iff_full {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype U] [Fintype V] [Fintype W] [Field K]
    (F : Factors A B C R U V W K) : Detect F ↔ Full F := by
  classical
  rw [← injective_rows_iff,← transpose_onto_iff]
  let E := Row A B C R U V W
  let pack (u : R → A → K) (v : R → B → K) (w : R → C → K)
      (a : U → A → K) (b : V → B → K) (c : W → C → K) (q : E) :=
    q.elim (fun p => p.1.elim u a p.2) (Sum.elim (fun p => p.1.elim v b p.2) (fun p => p.1.elim w c p.2))
  have action (f : E → K) (i : A) (j : B) (k : C) :
      (rows F).transpose.mulVec f (i,j,k) =
      (∑ t, (f (.inl (.inl t,i))*(F.y t j*F.z t k) + F.x t i*(f (.inr (.inl (.inl t,j)))*F.z t k) +
        F.x t i*(F.y t j*f (.inr (.inr (.inl t,k)))))) +
        (∑ t,f (.inl (.inr t,i))*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(f (.inr (.inl (.inr t,j)))*F.bz t k)) +
        (∑ t,F.cx t i*(F.cy t j*f (.inr (.inr (.inr t,k))))) := by
    change (∑ q : Row A B C R U V W,rows F q (i,j,k)*f q)=_
    simp only [Row,Fintype.sum_sum_type,Fintype.sum_prod_type,rows,Sum.elim_inl,Sum.elim_inr,ite_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_add_distrib]
    simp only [mul_left_comm,mul_comm]
    abel
  constructor
  · intro onto T
    obtain ⟨f,hf⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
    exact ⟨fun t i => f (.inl (.inl t,i)),fun t j => f (.inr (.inl (.inl t,j))),
      fun t k => f (.inr (.inr (.inl t,k))),fun t i => f (.inl (.inr t,i)),
      fun t j => f (.inr (.inl (.inr t,j))),fun t k => f (.inr (.inr (.inr t,k))),
      fun i j k => (congrFun hf (i,j,k)).symm.trans (action f i j k)⟩
  · intro full T
    obtain ⟨u,v,w,a,b,c,eq⟩ := full fun i j k => T (i,j,k)
    refine ⟨pack u v w a b c,?_⟩
    funext ⟨i,j,k⟩
    exact (action _ i j k).trans (eq i j k).symm

theorem zero_iff_spans {a b c r : ℕ} :
    Aug a b c r 0 0 0 ↔ CriticalTensor.Spans a b c r := by
  constructor
  · rintro ⟨F,detect⟩
    refine ⟨F.x,F.y,F.z,fun T => ?_⟩
    obtain ⟨u,v,w,_,_,_,eq⟩ := (detect_iff_full F).mp detect T
    exact ⟨u,v,w,fun i j k => by simpa using eq i j k⟩
  · rintro ⟨x,y,z,onto⟩
    let F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) ℂ :=
      ⟨x,y,z,0,0,0,0,0,0⟩
    refine ⟨F,(detect_iff_full F).mpr (fun T => ?_)⟩
    obtain ⟨u,v,w,eq⟩ := onto T
    exact ⟨u,v,w,0,0,0,fun i j k => by simpa [F] using eq i j k⟩

end CriticalAugmented

namespace CriticalAugmented

/-- Interchange the first and second axes, together with their partial tangent counts. -/
theorem swap_first_second {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug b a c r β α γ := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T j i k)
  refine ⟨v,u,w,m,l,n,fun j i k => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  abel

/-- Interchange the last two axes, together with their partial tangent counts. -/
theorem swap_last_two {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug a c b r α γ β := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T i k j)
  refine ⟨u,w,v,l,n,m,fun i k j => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm]
  abel

theorem split_second {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug a b₁ c r₁ α₁ (β+r₂) γ₁) (two : Aug a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug a b c₁ r₁ α₁ β₁ (γ+r₂)) (two : Aug a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented

namespace CriticalAugmented

/-- On a one-dimensional first factor, the ordinary points and the extra
row and column fibers cover the matrix outside one rectangle. One first-axis
fiber for each position of the remaining rectangle suffices. -/
theorem matrix_leaf {b c r α β γ : ℕ} (room : (b-r-γ)*(c-r-β)≤α) :
    Aug 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord t.val
      z := fun t => coord t.val
      ay := fun t => coord (r+γ+t.val/cols)
      az := fun t => coord (r+β+t.val%cols)
      bx := fun _ _ => 1
      bz := fun t => coord (r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0
  by_cases jr : j.val<r
  · exact (row j k).symm.trans (ordinaryRow ⟨j.val,jr⟩ k)
  by_cases jg : j.val<r+γ
  · let t : Fin γ := ⟨j.val-r,by omega⟩
    have index : r+t.val=j.val := by dsimp [t]; omega
    have h := extraRow t k
    change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (r+t.val) x*H i x k)=0 at h
    rwa [index,row] at h
  by_cases kr : k.val<r
  · exact (col j k).symm.trans (ordinaryCol ⟨k.val,kr⟩ j)
  by_cases kb : k.val<r+β
  · let t : Fin β := ⟨k.val-r,by omega⟩
    have index : r+t.val=k.val := by dsimp [t]; omega
    have h := extraCol t j
    change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (r+t.val) x*H i j x)=0 at h
    rwa [index,col] at h
  let y : Fin rows := ⟨j.val-(r+γ),by have := j.isLt; dsimp [rows]; omega⟩
  let z : Fin cols := ⟨k.val-(r+β),by have := k.isLt; dsimp [cols]; omega⟩
  let t : Fin α := ⟨(finProdFinEquiv (y,z)).val,(finProdFinEquiv (y,z)).isLt.trans_le room⟩
  have positive : 0<cols := Nat.zero_lt_of_lt z.isLt
  have ri : r+γ+t.val/cols=j.val := by
    change r+γ+(z.val+cols*y.val)/cols=j.val
    rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt z.isLt,Nat.zero_add]
    dsimp [y]
    omega
  have ci : r+β+t.val%cols=k.val := by
    change r+β+(z.val+cols*y.val)%cols=k.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]
    dsimp [z]
    omega
  have h := remaining t 0
  change (∑ x : Fin b,∑ q : Fin c,coord (r+γ+t.val/cols) x*coord (r+β+t.val%cols) q*H 0 x q)=0 at h
  rwa [ri,ci,cell] at h

end CriticalAugmented

namespace CriticalAugmented

/-- A small configuration whose six partials detect all twelve coordinates. -/
private def tiny : Factors (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0) ℂ where
  x i := i.elim0
  y i := i.elim0
  z i := i.elim0
  ay := ![![1,0], ![0,1], ![1,1]]
  az := ![![1,0,0], ![0,1,0], ![0,0,1]]
  bx := ![![1,0], ![0,1], ![1,1]]
  bz := ![![1,1,0], ![1,0,1], ![0,1,1]]
  cx i := i.elim0
  cy i := i.elim0

theorem two_two_three : Aug 2 2 3 0 3 3 0 := by
  refine ⟨tiny, ?_⟩
  intro H _ _ _ A B _
  have a00 := A 0 0
  have a01 := A 0 1
  have a10 := A 1 0
  have a11 := A 1 1
  have a20 := A 2 0
  have a21 := A 2 1
  have b00 := B 0 0
  have b01 := B 0 1
  have b10 := B 1 0
  have b11 := B 1 1
  have b20 := B 2 0
  have b21 := B 2 1
  simp [tiny, Fin.sum_univ_succ] at a00 a01 a10 a11 a20 a21 b00 b01 b10 b11 b20 b21
  simp only [a00, a01, a10, add_zero, zero_add] at b00 b01 b10
  simp only [b10, zero_add] at a21
  simp only [a21, a10, a11, add_zero, zero_add] at b11 b21
  simp only [b21, add_zero] at a20
  simp only [b00, a20, b10, add_zero, zero_add] at b20
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [a00, a01, a10, a11, a20, a21, b00, b01, b10, b11, b20, b21]

end CriticalAugmented

namespace CriticalAugmented.Masked

/-- Further prescribed zero entries of the normal, indexed from zero. -/
abbrev Mask := ℕ → ℕ → ℕ → Bool

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) →
    (∀ i j k, S i j k = true → H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (s : Mask) (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ,
    Detect (fun i j k => s i.val j.val k.val) F


theorem ordinary {s : Mask} {a b c r x y z : ℕ} (h : CriticalAugmented.Aug a b c r x y z) :
    Aug s a b c r x y z := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F, fun H u v w l m n _ => hF H u v w l m n⟩

variable {A B C R U V W K L : Type}

def entries [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) :
    Matrix (Row A B C R U V W ⊕ (A × B × C)) (A × B × C) K :=
  fun row d => row.elim (fun r => rows F r d)
    (fun t => if S t.1 t.2.1 t.2.2 then if d=t then 1 else 0 else 0)

theorem entries_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) (p : K →+* L) :
    (entries S F).map p = entries S (F.map p) := by
  ext (q|d) e
  · exact congrFun (congrFun (rows_map F p) q) e
  · by_cases hi : S d.1 d.2.1 d.2.2 = true <;> by_cases he : e=d <;> simp [Matrix.map_apply,entries,hi,he]

theorem injective_entries_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Function.Injective (entries S F).mulVec ↔ Detect S F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (entries S F).mulVec (pack H) (.inl (.inl (t,i))) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inl (t,i))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inl (t,j)))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inl (t,j)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inr (t,k)))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inr (t,k)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  have testD (H : A → B → C → K) (i : A) (j : B) (k : C) :
      (entries S F).mulVec (pack H) (.inr (i,j,k)) =
        if S i j k then H i j k else 0 := by
    change (∑ d : A × B × C, entries S F (.inr (i,j,k)) d * pack H d) = _
    simp [entries,pack,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c' m
    have zero : (entries S F).mulVec (pack H)=0 := by
      funext row
      rcases row with (⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩)|⟨i,j,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
      · rw [testD]
        split
        · exact m i j k (by assumption)
        · rfl
    have vanish := inject (zero.trans (Matrix.mulVec_zero (entries S F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (entries S F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (entries S F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
      (fun i j k e => by simpa only [e, if_true, Pi.zero_apply] using (testD H i j k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_entries_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (S : A → B → C → Bool) (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((entries S (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect S (names.map p) := by
  rw [entries_map, injective_entries_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect S (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children {s t : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug t a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (fun i j k => s i.val j.val k.val) (leftNames.map p) ∧ Detect (fun i j k => t i.val j.val k.val) (rightNames.map p) := by
  let S (i : Fin a₁) (j : Fin b) (k : Fin c) := s i.val j.val k.val
  let T (i : Fin a₂) (j : Fin b) (k : Fin c) := t i.val j.val k.val
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries S (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_entries_iff S L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries T (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_entries_iff T R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (entries S (L.map X)) (entries T (R.map X)) hL hR
  exact ⟨p,(eval_entries_iff S L p).mp l,(eval_entries_iff T R p).mp r⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent {s : Mask} (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ)
    (left : Detect (fun i j k => s i.val j.val k.val) (leftNames.map p))
    (right : Detect (fun i j k => s (a₁+i.val) j.val k.val) (rightNames.map p)) :
    Detect (fun i j k => s i.val j.val k.val) (parentFactors p) := by
  intro H ha hb hc hα hβ hγ mask
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
    · exact fun i j k => mask (Fin.castAdd a₂ i) j k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
    · exact fun i j k => mask (Fin.natAdd a₁ i) j k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first {s : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug (fun i j k => s (a₁+i) j k) a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug s (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

theorem swap_first_second {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s j i k) b a c r β α γ := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H j i k) = 0 := by
    refine detect _ hb ha ?_ hβ hα ?_ (fun i j k => mask j i k)
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hc t k
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hγ t k
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq j) i) k

theorem swap_last_two {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s i k j) a c b r α γ β := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H i k j) = 0 := by
    refine detect _ ?_ hc hb ?_ hγ hβ (fun i j k => mask i k j)
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using ha t i
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hα t i
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq i) k) j

theorem split_second {s : Mask} {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug s a b₁ c r₁ α₁ (β+r₂) γ₁)
    (two : Aug (fun i j k => s i (b₁+j) k) a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug s a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {s : Mask} {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug s a b c₁ r₁ α₁ β₁ (γ+r₂))
    (two : Aug (fun i j k => s i j (c₁+k)) a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug s a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- The row and column directions use the last basis vectors. Among the
remaining cells, only those outside the prescribed mask need first-axis fibers. -/
theorem matrix_leaf {s : Mask} {b c r α β γ : ℕ}
    (room : Fintype.card {p : Fin (b-r-γ) × Fin (c-r-β) // s 0 p.1.val p.2.val = false} ≤ α) :
    Aug s 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let U := {p : Fin rows × Fin cols // s 0 p.1.val p.2.val = false}
  let index (u : U) : Fin α := Fin.castLE room (Fintype.equivFin U u)
  have inject : Function.Injective index := by
    intro u v h
    exact (Fintype.equivFin U).injective (Fin.ext (congrArg (Fin.val (n := α)) h))
  let cellAt := Function.extend index (fun u : U => (u.val.1.val,u.val.2.val)) (fun _ => (0,0))
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord (rows+t.val)
      z := fun t => coord (cols+t.val)
      ay := fun t => coord (cellAt t).1
      az := fun t => coord (cellAt t).2
      bx := fun _ _ => 1
      bz := fun t => coord (cols+r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (rows+r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow prescribed
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0

  by_cases jr : rows ≤ j.val
  · by_cases jt : j.val < rows+r
    · let t : Fin r := ⟨j.val-rows, by omega⟩
      have index' : rows+t.val = j.val := by dsimp [t]; omega
      have h := ordinaryRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
    · let t : Fin γ := ⟨j.val-(rows+r), by dsimp [rows] at *; omega⟩
      have index' : rows+r+t.val=j.val := by dsimp [t]; omega
      have h := extraRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+r+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
  by_cases kr : cols ≤ k.val
  · by_cases kt : k.val < cols+r
    · let t : Fin r := ⟨k.val-cols, by omega⟩
      have index' : cols+t.val = k.val := by dsimp [t]; omega
      have h := ordinaryCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
    · let t : Fin β := ⟨k.val-(cols+r), by dsimp [cols] at *; omega⟩
      have index' : cols+r+t.val=k.val := by dsimp [t]; omega
      have h := extraCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+r+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
  cases hmask : s 0 j.val k.val with
  | true => exact prescribed 0 j k hmask
  | false =>
    let u : U := ⟨(⟨j.val,by omega⟩,⟨k.val,by omega⟩),hmask⟩
    have here : cellAt (index u)=(j.val,k.val) := inject.extend_apply _ _ _
    have h := remaining (index u) 0
    change (∑ x : Fin b,∑ y : Fin c,coord (cellAt (index u)).1 x *
      coord (cellAt (index u)).2 y*H 0 x y)=0 at h
    rw [here] at h
    exact (cell j k).symm.trans h

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- Left block at a fixed first-axis position. The diagonal fibers run
through the whole block. At position zero the first two rows and columns vanish. -/
def firstMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 || k < 2))

/-- On the right, the diagonal fibers and two additional cross entries vanish. -/
def secondMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 && k < 2))

private def unitVec {n : ℕ} (u i : Fin n) : ℂ := if i = u then 1 else 0

private theorem pick {m n : ℕ} (u : Fin m) (v : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, unitVec u i * unitVec v j * H i j) = H u v := by
  simp [unitVec,ite_mul,Finset.sum_ite_eq']

private theorem pick_add {m n : ℕ} (u v : Fin m) (w : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, (unitVec u + unitVec v) i * unitVec w j * H i j) = H u w + H v w := by
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,pick]

/-- Use two additional points (u, y₀, z₀) and (u+v, y₁, z₁), with u
and v in different summands. Their cross equations give two entries
on the right before the left normal has been determined. -/
theorem coupled {a₁ a₂ b c r₁ r₂ : ℕ} (size : 0 < a₁ ∧ 0 < a₂ ∧ 2 ≤ b ∧ 2 ≤ c)
    (one : Aug firstMask a₁ b c r₁ r₂ 0 0)
    (two : Aug secondMask a₂ b c r₂ r₁ 0 0) :
    CriticalAugmented.Aug (a₁+a₂) b c (r₁+r₂+2) 0 0 0 := by
  obtain ⟨ha₁,ha₂,hb,hc⟩ := size
  obtain ⟨p,left,right⟩ := common_children (s := firstMask) (t := secondMask)
    (a₁ := a₁) (a₂ := a₂) (b := b) (c := c) (r₁ := r₁) (r₂ := r₂)
    (α := 0) (β₁ := 0) (β₂ := 0) (γ₁ := 0) (γ₂ := 0)
    (by simpa using one) (by simpa using two)
  let G := parentFactors p
  let u : Fin (a₁+a₂) := Fin.castAdd a₂ ⟨0,ha₁⟩
  let v : Fin (a₁+a₂) := Fin.natAdd a₁ ⟨0,ha₂⟩
  let y₀ : Fin b := ⟨0,by omega⟩
  let y₁ : Fin b := ⟨1,by omega⟩
  let z₀ : Fin c := ⟨0,by omega⟩
  let z₁ : Fin c := ⟨1,by omega⟩
  let F : Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂+2)) (Fin 0) (Fin 0) (Fin 0) ℂ :=
    ⟨Fin.append G.x ![unitVec u, unitVec u + unitVec v],
     Fin.append G.y ![unitVec y₀, unitVec y₁],
     Fin.append G.z ![unitVec z₀, unitVec z₁], G.ay,G.az,G.bx,G.bz,G.cx,G.cy⟩
  refine ⟨F,?_⟩
  intro H a b' c' _ _ _
  have ha (t : Fin (r₁+r₂)) (i : Fin (a₁+a₂)) :
      ∑ j, ∑ k, G.y t j * G.z t k * H i j k = 0 := by
    simpa [F] using a (Fin.castAdd 2 t) i
  have hy (t : Fin (r₁+r₂)) (j : Fin b) :
      ∑ i, ∑ k, G.x t i * G.z t k * H i j k = 0 := by
    simpa [F] using b' (Fin.castAdd 2 t) j
  have hz (t : Fin (r₁+r₂)) (k : Fin c) :
      ∑ i, ∑ j, G.x t i * G.y t j * H i j k = 0 := by
    simpa [F] using c' (Fin.castAdd 2 t) k
  have d₀ (i) : H i y₀ z₀ = 0 := by
    rw [← pick y₀ z₀ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 0) i
  have d₁ (i) : H i y₁ z₁ = 0 := by
    rw [← pick y₁ z₁ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 1) i
  have col₀ (j) : H u j z₀ = 0 := by
    exact (pick u z₀ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 0) j)
  have row₀ (k) : H u y₀ k = 0 := by
    exact (pick u y₀ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 0) k)
  have col₁ (j) : H u j z₁ + H v j z₁ = 0 := by
    exact (pick_add u v z₁ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 1) j)
  have row₁ (k) : H u y₁ k + H v y₁ k = 0 := by
    exact (pick_add u v y₁ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 1) k)
  have e₀₁ : H v y₀ z₁ = 0 := by simpa only [row₀,zero_add] using col₁ y₀
  have e₁₀ : H v y₁ z₀ = 0 := by simpa only [col₀,zero_add] using row₁ z₀
  have diag (i : Fin (a₁+a₂)) (j : Fin b) (k : Fin c) (h : j.val < 2 ∧ j.val = k.val) :
      H i j k = 0 := by
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0|h1
    · have ej : j = y₀ := Fin.ext h0
      have ek : k = z₀ := Fin.ext (h.2.symm.trans h0)
      rw [ej,ek,d₀]
    · have ej : j = y₁ := Fin.ext h1
      have ek : k = z₁ := Fin.ext (h.2.symm.trans h1)
      rw [ej,ek,d₁]
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [G,parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hy (Fin.natAdd r₁ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hz (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,rightNames,Fin.append_left,Fin.append_right] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [secondMask] at h
      rcases h with h|⟨hi,hj,hk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₂⟩ := Fin.ext hi
      subst i
      have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
      have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
      rcases ys with rfl|rfl <;> rcases zs with rfl|rfl
      · exact d₀ _
      · exact e₀₁
      · exact e₁₀
      · exact d₁ _
  have hv (j k) : H v j k=0 := congrFun (congrFun (congrFun hr ⟨0,ha₂⟩) j) k
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [G,parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hy (Fin.castAdd r₂ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hz (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,leftNames,Fin.append_left,Fin.append_right] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [firstMask] at h
      rcases h with h|⟨hi,hjk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₁⟩ := Fin.ext hi
      subst i
      rcases hjk with hj|hk
      · have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
        rcases ys with rfl|rfl
        · exact row₀ k
        · simpa only [hv,add_zero] using row₁ k
      · have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
        rcases zs with rfl|rfl
        · exact col₀ j
        · simpa only [hv,add_zero] using col₁ j
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

end CriticalAugmented.Masked

namespace EightSeedTrees
open CriticalAugmented

private theorem ml (b c r x y z : ℕ) (room : (b-r-z)*(c-r-y) ≤ x := by decide) :
    Aug 1 b c r x y z := matrix_leaf room

private abbrev Via {P : Prop} (_ : P) (Q : Prop) := Q

private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := split_third f g

private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug b a c r y x z) :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug a c b r x z y) :=
  swap_last_two p

private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} {e x y z : ℕ} (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I (k r s : ℕ) {a d b c m n u v e x y z : ℕ}
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    Via g (M (a+d) b c (r+s) k (m+u) (n+v) e x y z) := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J (k r s : ℕ) {a d b c m n u v e x y z : ℕ}
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    Via g (M a (b+d) c (r+s) (m+u) k (n+v) e x y z) := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K (k r s : ℕ) {a d b c m n u v e x y z : ℕ}
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    Via g (M a b (c+d) (r+s) (m+u) (n+v) k e x y z) := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) = true) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf (of_decide_eq_true h)

private theorem Q {a c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) = true) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) (of_decide_eq_true h))

private theorem R {a b r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) = true) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) (of_decide_eq_true h)))

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

private lemma u1 : Aug 3 1 3 0 0 3 2 := U (ml 3 3 0 3 0 2)
private lemma u2 : Aug 3 2 1 0 1 0 3 := V (U (ml 3 2 0 3 1 0))
private lemma u3 : Aug 3 2 2 0 0 3 3 := U (V two_two_three)
private lemma u4 : Aug 3 2 3 0 1 3 3 := Z 3 0 0 u2 u3
private lemma u5 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 u1 u4
private lemma u6 : Aug 2 1 3 0 0 3 1 := U (ml 2 3 0 3 0 1)
private lemma u7 : Aug 2 2 1 0 0 1 2 := V (U (ml 2 2 0 2 0 1))
private lemma u8 : Aug 2 1 2 0 0 2 1 := U (ml 2 2 0 2 0 1)
private lemma u9 : Aug 2 1 2 1 0 1 0 := U (ml 2 2 1 1 0 0)
private lemma u10 : Aug 2 2 2 1 0 1 1 := Y 1 0 1 u8 u9
private lemma u11 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 u7 u10
private lemma u12 : Aug 2 3 3 1 0 2 2 := Y 2 0 1 u6 u11
private lemma u13 : Aug 3 3 1 0 0 2 3 := V (U (ml 3 3 0 3 0 2))
private lemma u14 : Aug 3 1 2 0 1 3 0 := U (ml 3 2 0 3 1 0)
private lemma u15 : Aug 3 3 2 0 1 3 3 := Y 3 0 0 u14 u3
private lemma u16 : Aug 3 3 3 0 1 5 3 := Z 3 0 0 u13 u15
private lemma u17 : Aug 5 3 3 1 0 7 5 := X 0 1 0 u12 u16
private lemma u18 : Aug 8 3 3 1 0 10 10 := X 0 0 1 u5 u17
private lemma u19 : Aug 2 2 1 0 1 0 2 := V (U (ml 2 2 0 2 1 0))
private lemma u20 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 u7 u19
private lemma u21 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 u7 u20
private lemma u22 : Aug 4 2 3 1 0 4 3 := X 0 0 1 u21 u11
private lemma u23 : Aug 4 4 1 0 0 2 8 := V (U (ml 4 4 0 8 0 2))
private lemma u24 : Aug 2 1 2 0 1 2 0 := U (ml 2 2 0 2 1 0)
private lemma u25 : Aug 2 2 2 0 1 2 1 := Y 2 0 0 u24 u8
private lemma u26 : Aug 4 2 2 0 1 3 3 := X 1 0 0 u20 u25
private lemma u27 : Aug 1 2 2 0 0 0 2 := ml 2 2 0 0 0 2
private lemma u28 : Aug 4 2 2 0 0 3 5 := X 0 0 0 u27 u3
private lemma u29 : Aug 4 4 2 0 1 3 8 := Y 3 0 0 u26 u28
private lemma u30 : Aug 4 4 3 0 1 5 8 := Z 8 0 0 u23 u29
private lemma u31 : Aug 4 6 3 1 1 4 11 := Y 4 1 0 u22 u30
private lemma u32 : Aug 1 2 2 0 0 2 0 := ml 2 2 0 0 2 0
private lemma u33 : Aug 2 2 2 0 0 2 2 := X 0 0 0 u27 u32
private lemma u34 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 u7 u33
private lemma u35 : Aug 2 3 3 0 0 3 3 := Y 3 0 0 u6 u34
private lemma u36 : Aug 4 3 3 0 0 6 6 := X 0 0 0 u35 u35
private lemma u37 : Aug 4 1 3 0 0 6 2 := U (ml 4 3 0 6 0 2)
private lemma u38 : Aug 2 2 1 0 0 2 0 := V (U (ml 2 2 0 0 0 2))
private lemma u39 : Aug 1 2 2 0 2 1 0 := ml 2 2 0 2 1 0
private lemma u40 : Aug 2 2 2 0 2 2 0 := X 2 0 0 u39 u39
private lemma u41 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 u38 u40
private lemma u42 : Aug 1 2 2 0 2 0 1 := ml 2 2 0 2 0 1
private lemma u43 : Aug 1 2 2 1 1 0 0 := ml 2 2 1 1 0 0
private lemma u44 : Aug 2 2 2 1 1 0 1 := X 1 0 1 u42 u43
private lemma u45 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 u7 u44
private lemma u46 : Aug 4 2 3 1 1 5 1 := X 1 0 1 u41 u45
private lemma u47 : Aug 4 3 3 1 1 5 3 := Y 5 0 1 u37 u46
private lemma u48 : Aug 4 6 3 1 1 5 9 := Y 5 0 1 u36 u47
private lemma u49 : Aug 8 6 3 2 0 9 20 := X 0 1 1 u31 u48
private lemma u50 : Aug 8 12 3 4 0 7 40 := Y 7 2 2 u49 u49
private lemma u51 : Aug 8 15 3 5 0 6 50 := Y 6 1 4 u18 u50
private lemma u52 : Aug 4 3 1 0 0 2 6 := V (U (ml 4 3 0 6 0 2))
private lemma u53 : Aug 2 1 2 0 0 0 2 := U (ml 2 2 0 0 0 2)
private lemma u54 : Aug 2 2 2 0 2 0 2 := X 2 0 0 u42 u42
private lemma u55 : Aug 2 3 2 0 2 0 4 := Y 0 0 0 u53 u54
private lemma u56 : Aug 2 3 2 1 1 1 1 := Y 1 0 1 u24 u10
private lemma u57 : Aug 4 3 2 1 1 1 5 := X 1 0 1 u55 u56
private lemma u58 : Aug 4 3 3 1 1 3 5 := Z 5 0 1 u52 u57
private lemma u59 : Aug 4 3 6 1 1 9 5 := Z 5 0 1 u36 u58
private lemma u60 : Aug 2 3 2 0 1 2 2 := Y 2 0 0 u8 u25
private lemma u61 : Aug 2 3 2 1 0 1 2 := Y 1 0 1 u8 u10
private lemma u62 : Aug 4 3 2 1 0 3 4 := X 0 0 1 u60 u61
private lemma u63 : Aug 4 1 4 0 0 8 2 := U (ml 4 4 0 8 0 2)
private lemma u64 : Aug 4 2 2 0 0 5 3 := X 0 0 0 u32 u3
private lemma u65 : Aug 4 2 4 0 1 8 3 := Z 3 0 0 u64 u26
private lemma u66 : Aug 4 3 4 0 1 8 5 := Y 8 0 0 u63 u65
private lemma u67 : Aug 4 3 6 1 1 11 4 := Z 4 1 0 u62 u66
private lemma u68 : Aug 8 3 6 2 0 20 9 := X 0 1 1 u59 u67
private lemma u69 : Aug 8 3 12 4 0 40 7 := Z 7 2 2 u68 u68
private lemma u70 : Aug 8 3 15 5 0 50 6 := Z 6 1 4 u18 u69
private lemma u71 : Aug 4 2 3 0 0 6 4 := X 0 0 0 u34 u34
private lemma u72 : Aug 4 2 6 1 0 10 3 := Z 3 0 1 u71 u22
private lemma u73 : Aug 2 4 2 0 1 2 3 := Y 2 0 0 u25 u33
private lemma u74 : Aug 2 4 2 1 0 1 3 := Y 1 0 1 u33 u10
private lemma u75 : Aug 4 4 2 1 0 3 6 := X 0 0 1 u73 u74
private lemma u76 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 u33 u20
private lemma u77 : Aug 2 4 4 0 2 3 4 := Y 3 0 0 u76 u76
private lemma u78 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 u25 u25
private lemma u79 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 u33 u33
private lemma u80 : Aug 2 4 4 0 2 4 3 := Y 4 0 0 u78 u79
private lemma u81 : Aug 4 4 4 0 2 7 7 := X 2 0 0 u77 u80
private lemma u82 : Aug 4 4 6 1 2 10 6 := Z 6 1 0 u75 u81
private lemma u83 : Aug 4 6 6 2 2 9 9 := Y 9 1 1 u72 u82
private lemma u84 : Aug 8 6 6 4 0 18 18 := X 0 2 2 u83 u83
private lemma u85 : Aug 8 6 12 8 0 36 14 := Z 14 4 4 u84 u84
private lemma u86 : Aug 8 12 12 16 0 28 28 := Y 28 8 8 u85 u85
private lemma u87 : Aug 8 12 15 20 0 35 24 := Z 24 4 16 u50 u86
private lemma u88 : Aug 8 15 15 25 0 30 30 := Y 30 5 20 u70 u87
private lemma u89 : Aug 8 15 30 50 0 60 5 := Z 5 25 25 u88 u88
private lemma u90 : Aug 8 15 33 55 0 66 0 := Z 0 5 50 u51 u89
private lemma u91 : Aug 4 2 4 0 0 8 4 := X 0 0 0 u79 u79
private lemma u92 : Aug 4 4 4 0 1 8 7 := Y 8 0 0 u65 u91
private lemma u93 : Aug 4 4 8 0 3 15 7 := Z 7 0 0 u92 u81
private lemma u94 : Aug 2 4 4 0 0 4 4 := Y 4 0 0 u79 u79
private lemma u95 : Aug 4 4 4 0 0 8 8 := X 0 0 0 u94 u94
private lemma u96 : Aug 2 4 2 0 0 2 4 := Y 2 0 0 u33 u33
private lemma u97 : Aug 4 4 2 0 0 4 8 := X 0 0 0 u96 u96
private lemma u98 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 u97 u29
private lemma u99 : Aug 4 4 8 0 1 15 8 := Z 8 0 0 u95 u98
private lemma u100 : Aug 4 8 8 0 4 15 15 := Y 15 0 0 u93 u99
private lemma u101 : Aug 4 4 8 0 0 16 8 := Z 8 0 0 u95 u95
private lemma u102 : Aug 2 2 4 1 0 3 1 := Z 1 0 1 u33 u10
private lemma u103 : Aug 2 4 4 2 0 2 2 := Y 2 1 1 u102 u102
private lemma u104 : Aug 4 4 4 2 0 6 5 := X 0 0 2 u80 u103
private lemma u105 : Aug 4 4 8 4 0 12 3 := Z 3 2 2 u104 u104
private lemma u106 : Aug 4 8 8 4 0 12 11 := Y 12 0 4 u101 u105
private lemma u107 : Aug 8 8 8 4 0 27 26 := X 0 0 4 u100 u106
private lemma u108 : Aug 2 2 4 1 1 2 1 := Z 1 0 1 u20 u10
private lemma u109 : Aug 2 4 4 1 2 2 3 := Y 2 0 1 u76 u108
private lemma u110 : Aug 2 4 4 1 2 3 2 := Y 3 0 1 u78 u102
private lemma u111 : Aug 4 4 4 2 1 5 5 := X 1 1 1 u109 u110
private lemma u112 : Aug 4 4 8 2 3 12 5 := Z 5 0 2 u81 u111
private lemma u113 : Aug 4 4 4 2 0 5 6 := X 0 0 2 u77 u103
private lemma u114 : Aug 4 4 8 2 1 12 6 := Z 6 0 2 u98 u113
private lemma u115 : Aug 4 8 8 4 4 10 11 := Y 10 2 2 u112 u114
private lemma u116 : Aug 8 8 8 8 0 20 22 := X 0 4 4 u115 u115
private lemma u117 : Aug 8 8 16 12 0 47 18 := Z 18 4 8 u107 u116
private lemma u118 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 u60 u60
private lemma u119 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 u61 u61
private lemma u120 : Aug 4 3 4 2 0 6 3 := X 0 0 2 u118 u119
private lemma u121 : Aug 4 5 4 2 0 6 7 := Y 6 0 2 u91 u120
private lemma u122 : Aug 4 2 4 0 1 6 4 := X 1 0 0 u76 u76
private lemma u123 : Aug 2 3 2 0 0 2 3 := Y 2 0 0 u8 u33
private lemma u124 : Aug 2 3 2 0 3 0 3 := V two_two_three
private lemma u125 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 u123 u124
private lemma u126 : Aug 2 3 4 1 2 3 1 := Z 1 0 1 u60 u56
private lemma u127 : Aug 4 3 4 1 2 5 4 := X 2 0 1 u125 u126
private lemma u128 : Aug 4 5 4 1 3 5 8 := Y 5 0 1 u122 u127
private lemma u129 : Aug 4 5 8 3 3 11 6 := Z 6 2 1 u121 u128
private lemma u130 : Aug 8 5 8 6 0 22 12 := X 0 3 3 u129 u129
private lemma u131 : Aug 8 10 8 12 0 16 24 := Y 16 6 6 u130 u130
private lemma u132 : Aug 4 4 8 0 2 16 7 := Z 7 0 0 u92 u92
private lemma u133 : Aug 4 4 8 2 0 13 6 := Z 6 0 2 u95 u113
private lemma u134 : Aug 8 4 8 2 0 29 13 := X 0 0 2 u132 u133
private lemma u135 : Aug 4 6 4 0 2 8 10 := Y 8 0 0 u66 u66
private lemma u136 : Aug 4 6 4 2 1 6 8 := Y 6 0 2 u66 u120
private lemma u137 : Aug 4 6 8 2 3 14 8 := Z 8 0 2 u135 u136
private lemma u138 : Aug 2 3 4 0 0 4 3 := Z 3 0 0 u123 u123
private lemma u139 : Aug 4 3 4 0 0 8 6 := X 0 0 0 u138 u138
private lemma u140 : Aug 4 6 4 2 0 6 9 := Y 6 0 2 u139 u120
private lemma u141 : Aug 4 2 4 1 0 6 3 := X 0 0 1 u76 u102
private lemma u142 : Aug 4 6 4 1 2 6 10 := Y 6 1 0 u141 u81
private lemma u143 : Aug 4 6 8 3 2 12 8 := Z 8 2 1 u140 u142
private lemma u144 : Aug 8 6 8 5 0 26 16 := X 0 2 3 u137 u143
private lemma u145 : Aug 8 10 8 7 0 24 29 := Y 24 2 5 u134 u144
private lemma u146 : Aug 8 10 16 19 0 40 17 := Z 17 12 7 u131 u145
private lemma u147 : Aug 8 18 16 31 0 28 35 := Y 28 12 19 u117 u146
private lemma u148 : Aug 4 2 8 0 1 14 4 := Z 4 0 0 u91 u122
private lemma u149 : Aug 4 2 8 1 0 14 3 := Z 3 0 1 u91 u141
private lemma u150 : Aug 8 2 8 1 0 28 7 := X 0 0 1 u148 u149
private lemma u151 : Aug 8 2 4 0 0 16 8 := X 0 0 0 u91 u91
private lemma u152 : Aug 4 2 2 0 0 4 4 := X 0 0 0 u33 u33
private lemma u153 : Aug 4 2 3 0 1 4 4 := X 1 0 0 u21 u21
private lemma u154 : Aug 4 2 5 0 1 8 4 := Z 4 0 0 u152 u153
private lemma u155 : Aug 4 2 5 1 0 8 3 := Z 3 0 1 u152 u22
private lemma u156 : Aug 8 2 5 1 0 16 7 := X 0 0 1 u154 u155
private lemma u157 : Aug 8 2 9 1 0 32 7 := Z 7 0 1 u151 u156
private lemma u158 : Aug 8 2 17 2 0 60 6 := Z 6 1 1 u150 u157
private lemma u159 : Aug 4 4 8 2 2 13 5 := Z 5 0 2 u92 u111
private lemma u160 : Aug 4 8 8 4 4 11 10 := Y 11 2 2 u159 u159
private lemma u161 : Aug 8 8 8 8 0 21 21 := X 0 4 4 u115 u160
private lemma u162 : Aug 8 16 8 16 0 13 42 := Y 13 8 8 u161 u161
private lemma u163 : Aug 4 8 4 2 2 5 13 := Y 5 0 2 u81 u113
private lemma u164 : Aug 8 8 4 4 0 10 26 := X 0 2 2 u163 u163
private lemma u165 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 u97 u30
private lemma u166 : Aug 2 4 3 0 2 2 4 := Y 2 0 0 u21 u21
private lemma u167 : Aug 2 4 3 2 0 1 2 := Y 1 1 1 u11 u11
private lemma u168 : Aug 4 4 3 2 0 3 6 := X 0 0 2 u166 u167
private lemma u169 : Aug 4 4 5 2 0 7 6 := Z 6 0 2 u97 u168
private lemma u170 : Aug 4 8 5 2 1 7 14 := Y 7 0 2 u165 u169
private lemma u171 : Aug 2 4 3 0 0 3 4 := Y 3 0 0 u34 u34
private lemma u172 : Aug 4 4 3 0 0 6 8 := X 0 0 0 u171 u171
private lemma u173 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 u97 u172
private lemma u174 : Aug 4 4 2 0 1 4 6 := X 1 0 0 u73 u73
private lemma u175 : Aug 4 4 3 1 1 5 5 := Y 5 0 1 u71 u46
private lemma u176 : Aug 4 4 5 1 2 9 5 := Z 5 0 1 u174 u175
private lemma u177 : Aug 4 8 5 1 2 9 13 := Y 9 0 1 u173 u176
private lemma u178 : Aug 8 8 5 3 0 16 27 := X 0 2 1 u170 u177
private lemma u179 : Aug 8 8 9 7 0 26 23 := Z 23 4 3 u164 u178
private lemma u180 : Aug 4 4 4 0 2 8 6 := X 2 0 0 u80 u80
private lemma u181 : Aug 4 8 4 2 2 6 11 := Y 6 0 2 u180 u104
private lemma u182 : Aug 8 8 4 4 0 11 24 := X 0 2 2 u163 u181
private lemma u183 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma u184 : Aug 2 4 3 0 3 3 2 := Y 3 0 0 u183 u34
private lemma u185 : Aug 2 4 3 1 2 1 3 := Y 1 0 1 u21 u45
private lemma u186 : Aug 4 4 3 1 2 4 5 := X 2 0 1 u184 u185
private lemma u187 : Aug 4 4 5 1 3 8 5 := Z 5 0 1 u174 u186
private lemma u188 : Aug 4 8 5 3 3 6 11 := Y 6 2 1 u169 u187
private lemma u189 : Aug 8 8 5 6 0 12 22 := X 0 3 3 u188 u188
private lemma u190 : Aug 8 8 9 10 0 23 18 := Z 18 4 6 u182 u189
private lemma u191 : Aug 8 16 9 17 0 16 41 := Y 16 7 10 u179 u190
private lemma u192 : Aug 8 16 17 33 0 29 25 := Z 25 16 17 u162 u191
private lemma u193 : Aug 8 18 17 35 0 27 31 := Y 27 2 33 u158 u192
private lemma u194 : Aug 8 18 33 66 0 55 0 := Z 0 31 35 u147 u193
private lemma u195 : Aug 8 33 33 121 0 0 0 := Y 0 55 66 u90 u194
private lemma m196 : M 1 4 17 0 30 0 0 1 0 0 0 := P (by decide +kernel)
private lemma m197 : M 1 2 1 0 0 0 1 1 1 0 0 := P (by decide +kernel)
private lemma m198 : M 1 2 1 0 0 0 1 1 1 0 1 := R (by decide +kernel)
private lemma m199 : M 1 2 2 0 0 0 1 1 1 0 0 := K 1 0 0 m197 m198
private lemma m200 : M 1 2 1 0 0 0 1 1 2 0 0 := P (by decide +kernel)
private lemma m201 : M 1 2 1 0 0 0 1 1 2 0 1 := R (by decide +kernel)
private lemma m202 : M 1 2 2 0 0 0 1 1 2 0 0 := K 1 0 0 m200 m201
private lemma m203 : M 1 2 1 0 0 0 1 1 3 0 0 := P (by decide +kernel)
private lemma m204 : M 1 2 1 0 0 0 1 1 3 0 1 := R (by decide +kernel)
private lemma m205 : M 1 2 2 0 0 0 1 1 3 0 0 := K 1 0 0 m203 m204
private lemma m206 : M 2 2 2 0 0 0 2 1 2 0 0 := I 0 0 0 m202 m205
private lemma m207 : M 3 2 2 0 0 0 3 1 1 0 0 := I 0 0 0 m199 m206
private lemma m208 : M 1 2 1 0 0 0 1 1 4 0 0 := P (by decide +kernel)
private lemma m209 : M 1 2 1 0 0 0 1 1 4 0 1 := R (by decide +kernel)
private lemma m210 : M 1 2 2 0 0 0 1 1 4 0 0 := K 1 0 0 m208 m209
private lemma m211 : M 1 2 1 0 0 0 1 1 5 0 0 := P (by decide +kernel)
private lemma m212 : M 1 2 1 0 0 0 1 1 5 0 1 := R (by decide +kernel)
private lemma m213 : M 1 2 2 0 0 0 1 1 5 0 0 := K 1 0 0 m211 m212
private lemma m214 : M 1 2 1 0 0 0 1 1 6 0 0 := P (by decide +kernel)
private lemma m215 : M 1 2 1 0 0 0 1 1 6 0 1 := R (by decide +kernel)
private lemma m216 : M 1 2 2 0 0 0 1 1 6 0 0 := K 1 0 0 m214 m215
private lemma m217 : M 2 2 2 0 0 0 2 1 5 0 0 := I 0 0 0 m213 m216
private lemma m218 : M 3 2 2 0 0 0 3 1 4 0 0 := I 0 0 0 m210 m217
private lemma m219 : M 6 2 2 0 0 0 6 1 1 0 0 := I 0 0 0 m207 m218
private lemma m220 : M 1 2 1 0 0 0 1 1 7 0 0 := P (by decide +kernel)
private lemma m221 : M 1 2 1 0 0 0 1 1 7 0 1 := R (by decide +kernel)
private lemma m222 : M 1 2 2 0 0 0 1 1 7 0 0 := K 1 0 0 m220 m221
private lemma m223 : M 1 2 1 0 0 0 1 1 8 0 0 := P (by decide +kernel)
private lemma m224 : M 1 2 1 0 0 0 1 1 8 0 1 := R (by decide +kernel)
private lemma m225 : M 1 2 2 0 0 0 1 1 8 0 0 := K 1 0 0 m223 m224
private lemma m226 : M 1 2 1 0 0 0 1 1 9 0 0 := P (by decide +kernel)
private lemma m227 : M 1 2 1 0 0 0 1 1 9 0 1 := R (by decide +kernel)
private lemma m228 : M 1 2 2 0 0 0 1 1 9 0 0 := K 1 0 0 m226 m227
private lemma m229 : M 2 2 2 0 0 0 2 1 8 0 0 := I 0 0 0 m225 m228
private lemma m230 : M 3 2 2 0 0 0 3 1 7 0 0 := I 0 0 0 m222 m229
private lemma m231 : M 1 2 1 0 0 0 1 1 10 0 0 := P (by decide +kernel)
private lemma m232 : M 1 2 1 0 0 0 1 1 10 0 1 := R (by decide +kernel)
private lemma m233 : M 1 2 2 0 0 0 1 1 10 0 0 := K 1 0 0 m231 m232
private lemma m234 : M 1 2 1 0 0 0 1 1 11 0 0 := P (by decide +kernel)
private lemma m235 : M 1 2 1 0 0 0 1 1 11 0 1 := R (by decide +kernel)
private lemma m236 : M 1 2 2 0 0 0 1 1 11 0 0 := K 1 0 0 m234 m235
private lemma m237 : M 2 2 2 0 0 0 2 1 10 0 0 := I 0 0 0 m233 m236
private lemma m238 : M 1 2 1 0 0 0 1 1 12 0 0 := P (by decide +kernel)
private lemma m239 : M 1 2 1 0 0 0 1 1 12 0 1 := R (by decide +kernel)
private lemma m240 : M 1 2 2 0 0 0 1 1 12 0 0 := K 1 0 0 m238 m239
private lemma m241 : M 1 1 2 0 0 1 0 1 13 0 0 := P (by decide +kernel)
private lemma m242 : M 1 1 2 0 0 1 0 1 13 1 0 := Q (by decide +kernel)
private lemma m243 : M 1 2 2 0 0 1 0 1 13 0 0 := J 1 0 0 m241 m242
private lemma m244 : M 2 2 2 0 0 1 1 1 12 0 0 := I 0 0 0 m240 m243
private lemma m245 : M 4 2 2 0 0 1 3 1 10 0 0 := I 0 0 0 m237 m244
private lemma m246 : M 7 2 2 0 0 1 6 1 7 0 0 := I 0 0 0 m230 m245
private lemma m247 : M 13 2 2 0 0 1 12 1 1 0 0 := I 0 0 0 m219 m246
private lemma m248 : M 1 2 1 0 0 0 1 1 14 0 0 := P (by decide +kernel)
private lemma m249 : M 1 2 1 0 0 0 1 1 14 0 1 := R (by decide +kernel)
private lemma m250 : M 1 2 2 0 0 0 1 1 14 0 0 := K 1 0 0 m248 m249
private lemma m251 : M 1 2 1 0 0 0 1 1 15 0 0 := P (by decide +kernel)
private lemma m252 : M 1 2 1 0 0 0 1 1 15 0 1 := R (by decide +kernel)
private lemma m253 : M 1 2 2 0 0 0 1 1 15 0 0 := K 1 0 0 m251 m252
private lemma m254 : M 1 2 1 0 0 0 1 1 16 0 0 := P (by decide +kernel)
private lemma m255 : M 1 2 1 0 0 0 1 1 16 0 1 := R (by decide +kernel)
private lemma m256 : M 1 2 2 0 0 0 1 1 16 0 0 := K 1 0 0 m254 m255
private lemma m257 : M 2 2 2 0 0 0 2 1 15 0 0 := I 0 0 0 m253 m256
private lemma m258 : M 3 2 2 0 0 0 3 1 14 0 0 := I 0 0 0 m250 m257
private lemma m259 : M 1 2 1 0 0 0 1 1 17 0 0 := P (by decide +kernel)
private lemma m260 : M 1 2 1 0 0 0 1 1 17 0 1 := R (by decide +kernel)
private lemma m261 : M 1 2 2 0 0 0 1 1 17 0 0 := K 1 0 0 m259 m260
private lemma m262 : M 1 2 1 0 0 0 1 1 18 0 0 := P (by decide +kernel)
private lemma m263 : M 1 2 1 0 0 0 1 1 18 0 1 := R (by decide +kernel)
private lemma m264 : M 1 2 2 0 0 0 1 1 18 0 0 := K 1 0 0 m262 m263
private lemma m265 : M 2 2 2 0 0 0 2 1 17 0 0 := I 0 0 0 m261 m264
private lemma m266 : M 1 2 1 0 0 0 1 1 19 0 0 := P (by decide +kernel)
private lemma m267 : M 1 2 1 0 0 0 1 1 19 0 1 := R (by decide +kernel)
private lemma m268 : M 1 2 2 0 0 0 1 1 19 0 0 := K 1 0 0 m266 m267
private lemma m269 : M 1 1 2 0 0 1 0 1 20 0 0 := P (by decide +kernel)
private lemma m270 : M 1 1 2 0 0 1 0 1 20 1 0 := Q (by decide +kernel)
private lemma m271 : M 1 2 2 0 0 1 0 1 20 0 0 := J 1 0 0 m269 m270
private lemma m272 : M 2 2 2 0 0 1 1 1 19 0 0 := I 0 0 0 m268 m271
private lemma m273 : M 4 2 2 0 0 1 3 1 17 0 0 := I 0 0 0 m265 m272
private lemma m274 : M 7 2 2 0 0 1 6 1 14 0 0 := I 0 0 0 m258 m273
private lemma m275 : M 1 2 1 0 0 0 1 1 21 0 0 := P (by decide +kernel)
private lemma m276 : M 1 2 1 0 0 0 1 1 21 0 1 := R (by decide +kernel)
private lemma m277 : M 1 2 2 0 0 0 1 1 21 0 0 := K 1 0 0 m275 m276
private lemma m278 : M 1 2 1 0 0 0 1 1 22 0 0 := P (by decide +kernel)
private lemma m279 : M 1 2 1 0 0 0 1 1 22 0 1 := R (by decide +kernel)
private lemma m280 : M 1 2 2 0 0 0 1 1 22 0 0 := K 1 0 0 m278 m279
private lemma m281 : M 1 2 1 0 0 0 1 1 23 0 0 := P (by decide +kernel)
private lemma m282 : M 1 2 1 0 0 0 1 1 23 0 1 := R (by decide +kernel)
private lemma m283 : M 1 2 2 0 0 0 1 1 23 0 0 := K 1 0 0 m281 m282
private lemma m284 : M 2 2 2 0 0 0 2 1 22 0 0 := I 0 0 0 m280 m283
private lemma m285 : M 3 2 2 0 0 0 3 1 21 0 0 := I 0 0 0 m277 m284
private lemma m286 : M 1 2 1 0 0 0 1 1 24 0 0 := P (by decide +kernel)
private lemma m287 : M 1 2 1 0 0 0 1 1 24 0 1 := R (by decide +kernel)
private lemma m288 : M 1 2 2 0 0 0 1 1 24 0 0 := K 1 0 0 m286 m287
private lemma m289 : M 1 2 1 0 0 0 1 1 25 0 0 := P (by decide +kernel)
private lemma m290 : M 1 2 1 0 0 0 1 1 25 0 1 := R (by decide +kernel)
private lemma m291 : M 1 2 2 0 0 0 1 1 25 0 0 := K 1 0 0 m289 m290
private lemma m292 : M 2 2 2 0 0 0 2 1 24 0 0 := I 0 0 0 m288 m291
private lemma m293 : M 1 2 1 0 0 0 1 1 26 0 0 := P (by decide +kernel)
private lemma m294 : M 1 2 1 0 0 0 1 1 26 0 1 := R (by decide +kernel)
private lemma m295 : M 1 2 2 0 0 0 1 1 26 0 0 := K 1 0 0 m293 m294
private lemma m296 : M 1 1 2 0 0 1 0 1 27 0 0 := P (by decide +kernel)
private lemma m297 : M 1 1 2 0 0 1 0 1 27 1 0 := Q (by decide +kernel)
private lemma m298 : M 1 2 2 0 0 1 0 1 27 0 0 := J 1 0 0 m296 m297
private lemma m299 : M 2 2 2 0 0 1 1 1 26 0 0 := I 0 0 0 m295 m298
private lemma m300 : M 4 2 2 0 0 1 3 1 24 0 0 := I 0 0 0 m292 m299
private lemma m301 : M 7 2 2 0 0 1 6 1 21 0 0 := I 0 0 0 m285 m300
private lemma m302 : M 14 2 2 0 0 2 12 1 14 0 0 := I 0 0 0 m274 m301
private lemma m303 : M 27 2 2 0 0 3 24 1 1 0 0 := I 0 0 0 m247 m302
private lemma u304 : Aug 2 2 3 0 2 1 2 := Z 2 0 0 u19 u20
private lemma u305 : Aug 4 2 3 0 2 2 4 := X 2 0 0 u304 u304
private lemma u306 : Aug 6 2 3 0 2 3 6 := X 2 0 0 u304 u305
private lemma u307 : Aug 3 2 2 0 2 0 3 := X 2 0 0 u42 u54
private lemma u308 : Aug 3 2 4 0 4 0 3 := Z 3 0 0 u307 u307
private lemma u309 : Aug 3 2 2 1 1 0 2 := X 1 0 1 u42 u44
private lemma u310 : Aug 3 2 4 1 3 0 2 := Z 2 0 1 u307 u309
private lemma u311 : Aug 6 2 4 1 3 0 5 := X 3 0 1 u308 u310
private lemma u312 : Aug 6 2 7 1 5 3 5 := Z 5 0 1 u306 u311
private lemma u313 : Aug 1 2 3 0 2 2 0 := ml 2 3 0 2 2 0
private lemma u314 : Aug 3 2 3 0 2 3 2 := X 2 0 0 u313 u304
private lemma u315 : Aug 2 2 2 0 2 1 1 := X 2 0 0 u42 u39
private lemma u316 : Aug 3 2 2 0 2 1 2 := X 2 0 0 u42 u315
private lemma u317 : Aug 2 2 2 1 1 1 0 := X 1 0 1 u39 u43
private lemma u318 : Aug 3 2 2 1 1 1 1 := X 1 0 1 u42 u317
private lemma u319 : Aug 3 2 4 1 3 2 1 := Z 1 0 1 u316 u318
private lemma u320 : Aug 3 2 7 1 5 5 1 := Z 1 0 1 u314 u319
private lemma u321 : Aug 2 2 4 0 4 0 2 := Z 2 0 0 u54 u54
private lemma u322 : Aug 2 2 4 1 3 0 1 := Z 1 0 1 u54 u44
private lemma u323 : Aug 4 2 4 1 3 0 3 := X 3 0 1 u321 u322
private lemma u324 : Aug 4 2 7 1 5 2 3 := Z 3 0 1 u305 u323
private lemma u325 : Aug 7 2 7 2 4 7 4 := X 4 1 1 u320 u324
private lemma u326 : Aug 13 2 7 3 3 10 9 := X 3 1 2 u312 u325
private lemma u327 : Aug 3 2 4 0 4 2 2 := Z 2 0 0 u316 u316
private lemma u328 : Aug 6 2 4 0 4 2 5 := X 4 0 0 u308 u327
private lemma u329 : Aug 6 2 4 1 3 2 4 := X 3 0 1 u327 u310
private lemma u330 : Aug 6 2 8 1 7 4 4 := Z 4 0 1 u328 u329
private lemma u331 : Aug 7 2 4 1 3 0 6 := X 3 0 1 u308 u323
private lemma u332 : Aug 7 2 8 2 6 0 5 := Z 5 1 1 u331 u331
private lemma u333 : Aug 13 2 8 3 5 4 9 := X 5 1 2 u330 u332
private lemma u334 : Aug 13 2 15 6 8 14 6 := Z 6 3 3 u326 u333
private lemma u335 : Aug 3 2 7 0 6 5 2 := Z 2 0 0 u314 u327
private lemma u336 : Aug 7 2 7 1 5 7 5 := X 5 0 1 u335 u324
private lemma u337 : Aug 14 2 7 3 3 14 9 := X 3 2 1 u325 u336
private lemma u338 : Aug 7 2 4 1 3 2 5 := X 3 0 1 u327 u323
private lemma u339 : Aug 7 2 8 2 6 4 4 := Z 4 1 1 u338 u338
private lemma u340 : Aug 14 2 8 4 4 8 8 := X 4 2 2 u339 u339
private lemma u341 : Aug 14 2 15 7 7 22 5 := Z 5 3 4 u337 u340
private lemma u342 : Aug 27 2 15 13 1 36 11 := X 1 6 7 u334 u341
private lemma m343 : M 27 2 15 13 1 36 11 1 1 0 2 := N u342
private lemma m344 : M 27 2 17 13 1 39 11 1 1 0 0 := K 11 0 13 m303 m343
private lemma u345 : Aug 2 2 4 0 3 1 2 := Z 2 0 0 u20 u54
private lemma u346 : Aug 4 2 4 0 3 2 4 := X 3 0 0 u345 u345
private lemma u347 : Aug 6 2 4 0 3 3 6 := X 3 0 0 u345 u346
private lemma u348 : Aug 1 2 3 0 3 0 1 := ml 2 3 0 3 0 1
private lemma u349 : Aug 2 2 3 0 3 0 2 := Z 2 0 0 u19 u54
private lemma u350 : Aug 3 2 3 0 3 0 3 := X 3 0 0 u348 u349
private lemma u351 : Aug 3 2 5 0 5 0 3 := Z 3 0 0 u307 u350
private lemma u352 : Aug 2 2 3 1 2 0 1 := Z 1 0 1 u19 u44
private lemma u353 : Aug 3 2 3 1 2 0 2 := X 2 0 1 u348 u352
private lemma u354 : Aug 3 2 5 1 4 0 2 := Z 2 0 1 u307 u353
private lemma u355 : Aug 6 2 5 1 4 0 5 := X 4 0 1 u351 u354
private lemma u356 : Aug 6 2 9 1 7 3 5 := Z 5 0 1 u347 u355
private lemma u357 : Aug 3 2 5 0 4 4 2 := Z 2 0 0 u316 u314
private lemma u358 : Aug 4 2 2 0 1 2 4 := X 1 0 0 u20 u20
private lemma u359 : Aug 4 2 3 1 2 0 3 := X 2 0 1 u349 u352
private lemma u360 : Aug 4 2 5 1 3 2 3 := Z 3 0 1 u358 u359
private lemma u361 : Aug 7 2 5 1 3 6 5 := X 3 0 1 u357 u360
private lemma u362 : Aug 7 2 9 2 6 8 4 := Z 4 1 1 u338 u361
private lemma u363 : Aug 13 2 9 3 5 11 9 := X 5 1 2 u356 u362
private lemma u364 : Aug 13 2 17 6 10 15 6 := Z 6 3 3 u333 u363
private lemma u365 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 u25 u315
private lemma u366 : Aug 4 2 4 0 3 4 3 := X 3 0 0 u345 u365
private lemma u367 : Aug 6 2 4 0 3 5 5 := X 3 0 0 u345 u366
private lemma u368 : Aug 6 2 8 1 6 7 4 := Z 4 0 1 u367 u329
private lemma u369 : Aug 4 2 8 1 6 2 3 := Z 3 0 1 u346 u323
private lemma u370 : Aug 2 2 4 0 4 2 1 := Z 1 0 0 u315 u315
private lemma u371 : Aug 4 2 4 1 3 2 2 := X 3 0 1 u370 u322
private lemma u372 : Aug 4 2 8 1 6 6 2 := Z 2 0 1 u366 u371
private lemma u373 : Aug 8 2 8 2 5 8 5 := X 5 1 1 u369 u372
private lemma u374 : Aug 14 2 8 3 4 15 9 := X 4 1 2 u368 u373
private lemma u375 : Aug 4 2 2 0 2 0 4 := X 2 0 0 u54 u54
private lemma u376 : Aug 4 2 5 1 4 0 3 := Z 3 0 1 u375 u359
private lemma u377 : Aug 7 2 5 1 4 0 6 := X 4 0 1 u351 u376
private lemma u378 : Aug 7 2 9 2 7 0 5 := Z 5 1 1 u331 u377
private lemma u379 : Aug 7 2 4 1 3 4 4 := X 3 0 1 u327 u371
private lemma u380 : Aug 4 2 2 0 2 2 2 := X 2 0 0 u315 u315
private lemma u381 : Aug 4 2 3 1 2 3 1 := X 2 0 1 u183 u352
private lemma u382 : Aug 4 2 5 1 4 5 1 := Z 1 0 1 u380 u381
private lemma u383 : Aug 7 2 5 1 4 5 4 := X 4 0 1 u351 u382
private lemma u384 : Aug 7 2 9 2 7 9 3 := Z 3 1 1 u379 u383
private lemma u385 : Aug 14 2 9 4 5 9 8 := X 5 2 2 u378 u384
private lemma u386 : Aug 14 2 17 7 9 24 5 := Z 5 3 4 u374 u385
private lemma u387 : Aug 27 2 17 13 3 39 11 := X 3 6 7 u364 u386
private lemma m388 : M 27 2 17 13 3 39 11 1 1 2 0 := N u387
private lemma m389 : M 27 4 17 26 4 26 22 1 1 0 0 := J 26 13 13 m344 m388
private lemma m390 : M 28 4 17 26 4 26 22 1 0 0 0 := I 4 0 26 m196 m389
private lemma m391 : M 1 4 2 0 0 0 0 1 0 4 0 := P (by decide +kernel)
private lemma u392 : Aug 3 4 2 0 0 3 6 := Y 3 0 0 u3 u3
private lemma u393 : Aug 6 4 2 0 0 6 12 := X 0 0 0 u392 u392
private lemma u394 : Aug 7 4 2 0 0 7 14 := X 0 0 0 u392 u97
private lemma u395 : Aug 13 4 2 0 0 13 26 := X 0 0 0 u393 u394
private lemma m396 : M 13 4 2 0 0 13 26 1 1 4 0 := N u395
private lemma m397 : M 14 4 2 0 0 13 26 1 0 4 0 := I 0 0 0 m391 m396
private lemma u398 : Aug 3 4 3 0 6 0 6 := Y 0 0 0 u350 u350
private lemma u399 : Aug 3 4 4 0 8 0 6 := Y 0 0 0 u308 u308
private lemma u400 : Aug 3 4 7 0 14 0 6 := Z 6 0 0 u398 u399
private lemma u401 : Aug 2 4 3 0 6 0 4 := Y 0 0 0 u349 u349
private lemma u402 : Aug 4 4 3 0 6 0 8 := X 6 0 0 u401 u401
private lemma u403 : Aug 2 4 4 0 8 0 4 := Y 0 0 0 u321 u321
private lemma u404 : Aug 4 4 4 0 8 0 8 := X 8 0 0 u403 u403
private lemma u405 : Aug 4 4 7 0 14 0 8 := Z 8 0 0 u402 u404
private lemma u406 : Aug 7 4 7 0 14 0 14 := X 14 0 0 u400 u405
private lemma u407 : Aug 2 2 1 0 2 0 0 := V (U (ml 2 2 0 0 2 0))
private lemma u408 : Aug 2 2 3 0 4 2 0 := Z 0 0 0 u407 u40
private lemma u409 : Aug 2 4 3 1 5 1 1 := Y 1 0 1 u408 u45
private lemma u410 : Aug 4 4 3 1 5 1 5 := X 5 0 1 u401 u409
private lemma u411 : Aug 2 2 4 2 2 0 0 := Z 0 1 1 u44 u44
private lemma u412 : Aug 2 4 4 2 6 0 1 := Y 0 0 2 u370 u411
private lemma u413 : Aug 4 4 4 4 4 0 2 := X 4 2 2 u412 u412
private lemma u414 : Aug 4 4 7 5 9 1 1 := Z 1 1 4 u410 u413
private lemma u415 : Aug 7 4 7 5 9 1 7 := X 9 0 5 u400 u414
private lemma u416 : Aug 14 4 7 5 9 1 21 := X 9 0 5 u406 u415
private lemma u417 : Aug 4 4 4 2 6 0 5 := X 6 0 2 u403 u412
private lemma u418 : Aug 7 4 4 2 6 0 11 := X 6 0 2 u399 u417
private lemma u419 : Aug 7 4 8 4 12 0 9 := Z 9 2 2 u418 u418
private lemma u420 : Aug 14 4 8 8 8 0 18 := X 8 4 4 u419 u419
private lemma u421 : Aug 14 4 15 13 17 1 13 := Z 13 5 8 u416 u420
private lemma m422 : M 14 4 15 13 17 1 13 1 0 4 2 := N u421
private lemma m423 : M 14 4 17 13 17 14 13 1 0 4 0 := K 13 0 13 m397 m422
private lemma u424 : Aug 3 4 2 0 4 0 6 := Y 0 0 0 u307 u307
private lemma u425 : Aug 3 2 2 0 0 2 4 := X 0 0 0 u27 u33
private lemma u426 : Aug 3 4 2 1 1 1 5 := Y 1 0 1 u425 u318
private lemma u427 : Aug 3 4 4 1 5 1 5 := Z 5 0 1 u424 u426
private lemma u428 : Aug 2 4 4 0 6 1 4 := Y 1 0 0 u345 u345
private lemma u429 : Aug 2 2 4 1 2 1 1 := Z 1 0 1 u20 u44
private lemma u430 : Aug 2 4 4 2 4 0 2 := Y 0 1 1 u429 u429
private lemma u431 : Aug 4 4 4 2 4 1 6 := X 4 0 2 u428 u430
private lemma u432 : Aug 7 4 4 3 3 2 11 := X 3 1 2 u427 u431
private lemma u433 : Aug 7 4 4 0 8 0 14 := X 8 0 0 u399 u404
private lemma u434 : Aug 7 4 8 3 11 2 11 := Z 11 3 0 u432 u433
private lemma u435 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 u20 u20
private lemma u436 : Aug 2 4 4 0 6 2 3 := Y 2 0 0 u370 u435
private lemma u437 : Aug 4 4 4 0 6 3 7 := X 6 0 0 u428 u436
private lemma u438 : Aug 7 4 4 1 5 4 12 := X 5 1 0 u427 u437
private lemma u439 : Aug 7 4 8 3 11 4 10 := Z 10 2 1 u418 u438
private lemma u440 : Aug 14 4 8 6 8 6 21 := X 8 3 3 u434 u439
private lemma u441 : Aug 3 1 4 0 0 1 3 := U (ml 3 4 0 1 0 3)
private lemma u442 : Aug 1 3 2 0 3 1 0 := ml 3 2 0 3 1 0
private lemma u443 : Aug 3 3 2 0 3 1 3 := X 3 0 0 u442 u124
private lemma u444 : Aug 1 3 2 0 4 0 1 := ml 3 2 0 4 0 1
private lemma u445 : Aug 2 1 2 0 2 0 0 := U (ml 2 2 0 0 2 0)
private lemma u446 : Aug 2 3 2 0 4 0 2 := Y 0 0 0 u445 u54
private lemma u447 : Aug 3 3 2 0 4 0 3 := X 4 0 0 u444 u446
private lemma u448 : Aug 3 3 4 0 7 1 3 := Z 3 0 0 u443 u447
private lemma u449 : Aug 3 4 4 0 7 1 6 := Y 1 0 0 u441 u448
private lemma u450 : Aug 2 4 4 1 6 0 3 := Y 0 0 1 u345 u322
private lemma u451 : Aug 2 4 4 1 6 1 2 := Y 1 0 1 u370 u429
private lemma u452 : Aug 4 4 4 2 5 1 5 := X 5 1 1 u450 u451
private lemma u453 : Aug 7 4 4 2 5 2 11 := X 5 0 2 u449 u452
private lemma u454 : Aug 3 1 5 0 4 3 0 := U (ml 3 5 0 3 4 0)
private lemma u455 : Aug 1 3 2 0 2 0 2 := ml 3 2 0 2 0 2
private lemma u456 : Aug 2 3 2 2 0 0 1 := Y 0 1 1 u9 u10
private lemma u457 : Aug 3 3 2 2 0 0 3 := X 0 0 2 u455 u456
private lemma u458 : Aug 1 3 3 0 3 0 2 := ml 3 3 0 3 0 2
private lemma u459 : Aug 2 3 1 0 0 1 3 := V (U (ml 2 3 0 3 0 1))
private lemma u460 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 u459 u124
private lemma u461 : Aug 3 3 3 0 3 1 5 := X 3 0 0 u458 u460
private lemma u462 : Aug 3 3 5 2 3 1 3 := Z 3 2 0 u457 u461
private lemma u463 : Aug 3 4 5 2 7 1 3 := Y 1 0 2 u454 u462
private lemma u464 : Aug 2 4 2 0 4 0 4 := Y 0 0 0 u54 u54
private lemma u465 : Aug 4 4 2 0 4 0 8 := X 4 0 0 u464 u464
private lemma u466 : Aug 4 4 1 0 2 0 8 := V (U (ml 4 4 0 8 2 0))
private lemma u467 : Aug 2 4 2 0 3 0 5 := Y 0 0 0 u53 u124
private lemma u468 : Aug 2 4 2 0 3 1 3 := Y 1 0 0 u315 u20
private lemma u469 : Aug 4 4 2 0 3 1 8 := X 3 0 0 u467 u468
private lemma u470 : Aug 4 4 3 0 5 1 8 := Z 8 0 0 u466 u469
private lemma u471 : Aug 4 4 5 0 9 1 8 := Z 8 0 0 u465 u470
private lemma u472 : Aug 7 4 5 2 7 2 11 := X 7 2 0 u463 u471
private lemma u473 : Aug 7 4 9 4 12 4 9 := Z 9 2 2 u453 u472
private lemma u474 : Aug 3 4 1 0 2 0 6 := V (U (ml 3 4 0 6 2 0))
private lemma u475 : Aug 3 4 3 1 3 1 5 := Z 5 0 1 u474 u426
private lemma u476 : Aug 3 4 5 1 7 1 5 := Z 5 0 1 u424 u475
private lemma u477 : Aug 2 4 3 1 4 0 3 := Y 0 0 1 u304 u352
private lemma u478 : Aug 4 4 3 2 3 0 6 := X 3 1 1 u477 u477
private lemma u479 : Aug 4 4 5 2 6 1 6 := Z 6 0 2 u469 u478
private lemma u480 : Aug 7 4 5 3 5 2 11 := X 5 1 2 u476 u479
private lemma u481 : Aug 7 4 9 3 13 2 11 := Z 11 0 3 u433 u480
private lemma u482 : Aug 14 4 9 7 9 6 20 := X 9 4 3 u473 u481
private lemma u483 : Aug 14 4 17 13 17 12 14 := Z 14 6 7 u440 u482
private lemma m484 : M 14 4 17 13 17 12 14 1 14 4 0 := N u483
private lemma m485 : M 28 4 17 26 4 26 27 1 0 4 0 := I 4 13 13 m423 m484
private lemma m486 : M 28 8 17 52 8 0 49 1 0 0 0 := J 0 26 26 m390 m485
private lemma m487 : M 1 4 8 0 16 0 0 1 0 0 17 := P (by decide +kernel)
private lemma u488 : Aug 1 4 4 0 8 0 2 := ml 4 4 0 8 0 2
private lemma u489 : Aug 2 4 2 0 5 0 3 := Y 0 0 0 u445 u124
private lemma u490 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 u468 u489
private lemma u491 : Aug 3 4 4 0 8 1 5 := X 8 0 0 u488 u490
private lemma u492 : Aug 6 4 4 0 8 2 10 := X 8 0 0 u491 u491
private lemma u493 : Aug 3 2 4 2 2 0 1 := Z 1 1 1 u309 u309
private lemma u494 : Aug 3 4 4 2 6 0 3 := Y 0 0 2 u327 u493
private lemma u495 : Aug 6 4 4 2 6 1 8 := X 6 0 2 u491 u494
private lemma u496 : Aug 6 4 8 2 14 3 8 := Z 8 0 2 u492 u495
private lemma m497 : M 6 4 8 2 14 3 8 1 1 0 17 := N u496
private lemma m498 : M 7 4 8 2 14 3 8 1 0 0 17 := I 14 0 2 m487 m497
private lemma m499 : M 7 4 8 3 11 2 11 1 0 4 17 := N u434
private lemma m500 : M 7 8 8 5 25 0 19 1 0 0 17 := J 0 2 3 m498 m499
private lemma u501 : Aug 4 4 4 0 8 1 7 := X 8 0 0 u403 u490
private lemma u502 : Aug 7 4 4 0 8 2 12 := X 8 0 0 u491 u501
private lemma u503 : Aug 7 4 4 2 6 1 10 := X 6 0 2 u491 u417
private lemma u504 : Aug 7 4 8 2 14 3 10 := Z 10 0 2 u502 u503
private lemma u505 : Aug 7 8 8 5 25 0 21 := Y 0 2 3 u504 u434
private lemma m506 : M 7 8 8 5 25 0 21 1 7 0 17 := N u505
private lemma m507 : M 14 8 8 10 20 0 40 1 0 0 17 := I 20 5 5 m500 m506
private lemma m508 : M 1 4 4 0 8 0 0 1 0 0 25 := P (by decide +kernel)
private lemma m509 : M 1 4 4 0 8 0 2 1 1 0 25 := N u488
private lemma m510 : M 2 4 4 0 8 0 2 1 0 0 25 := I 8 0 0 m508 m509
private lemma m511 : M 1 4 2 0 4 0 0 1 0 0 29 := P (by decide +kernel)
private lemma u512 : Aug 1 4 2 0 4 0 2 := ml 4 2 0 4 0 2
private lemma m513 : M 1 4 2 0 4 0 2 1 1 0 29 := N u512
private lemma m514 : M 2 4 2 0 4 0 2 1 0 0 29 := I 4 0 0 m511 m513
private lemma m515 : M 2 4 1 0 2 0 2 1 0 0 31 := R (by decide +kernel)
private lemma m516 : M 2 4 1 0 2 0 2 1 0 0 32 := R (by decide +kernel)
private lemma m517 : M 2 4 1 1 0 0 1 1 0 0 33 := R (by decide +kernel)
private lemma m518 : M 2 4 2 1 2 0 1 1 0 0 32 := K 1 0 1 m516 m517
private lemma m519 : M 2 4 3 1 4 0 1 1 0 0 31 := K 1 0 1 m515 m518
private lemma m520 : M 2 4 5 1 8 0 1 1 0 0 29 := K 1 0 1 m514 m519
private lemma m521 : M 2 4 9 1 16 0 1 1 0 0 25 := K 1 0 1 m510 m520
private lemma u522 : Aug 2 4 5 1 8 0 3 := Z 3 0 1 u464 u477
private lemma u523 : Aug 2 4 9 1 16 0 3 := Z 3 0 1 u403 u522
private lemma u524 : Aug 3 1 9 0 8 3 0 := U (ml 3 9 0 3 8 0)
private lemma u525 : Aug 3 3 6 0 6 2 5 := Z 5 0 0 u461 u461
private lemma u526 : Aug 3 3 9 0 9 3 5 := Z 5 0 0 u461 u525
private lemma u527 : Aug 3 4 9 0 17 3 5 := Y 3 0 0 u524 u526
private lemma u528 : Aug 5 4 9 1 16 3 8 := X 16 1 0 u523 u527
private lemma m529 : M 5 4 9 1 16 3 8 1 2 0 25 := N u528
private lemma m530 : M 7 4 9 2 15 3 9 1 0 0 25 := I 15 1 1 m521 m529
private lemma m531 : M 7 4 9 3 13 2 11 1 0 4 25 := N u481
private lemma m532 : M 7 8 9 5 28 0 20 1 0 0 25 := J 0 2 3 m530 m531
private lemma u533 : Aug 1 4 4 1 9 0 0 := ml 4 4 1 9 0 0
private lemma u534 : Aug 2 1 4 0 4 0 0 := U (ml 2 4 0 0 4 0)
private lemma u535 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 u124 u124
private lemma u536 : Aug 2 4 4 0 10 0 3 := Y 0 0 0 u534 u535
private lemma u537 : Aug 3 4 4 1 9 0 3 := X 9 1 0 u533 u536
private lemma u538 : Aug 2 4 2 0 4 1 2 := Y 1 0 0 u315 u315
private lemma u539 : Aug 1 2 2 0 4 0 0 := ml 2 2 0 4 0 0
private lemma u540 : Aug 2 2 2 0 4 0 0 := X 4 0 0 u539 u539
private lemma u541 : Aug 2 4 2 0 6 0 2 := Y 0 0 0 u540 u54
private lemma u542 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 u538 u541
private lemma u543 : Aug 4 4 4 0 10 1 5 := X 10 0 0 u536 u542
private lemma u544 : Aug 7 4 4 1 9 1 8 := X 9 1 0 u537 u543
private lemma u545 : Aug 2 1 4 0 0 0 2 := U (ml 2 4 0 0 0 2)
private lemma u546 : Aug 2 4 4 0 6 0 5 := Y 0 0 0 u545 u535
private lemma u547 : Aug 4 4 4 0 6 0 10 := X 6 0 0 u546 u546
private lemma u548 : Aug 7 4 4 1 5 1 15 := X 5 1 0 u427 u547
private lemma u549 : Aug 7 8 4 2 14 0 23 := Y 0 1 1 u544 u548
private lemma u550 : Aug 3 2 2 0 4 0 0 := X 4 0 0 u539 u540
private lemma u551 : Aug 3 4 2 0 6 0 3 := Y 0 0 0 u550 u307
private lemma u552 : Aug 3 2 3 0 3 3 1 := X 3 0 0 u348 u183
private lemma u553 : Aug 3 4 3 0 5 3 3 := Y 3 0 0 u552 u314
private lemma u554 : Aug 3 4 5 0 11 3 3 := Z 3 0 0 u551 u553
private lemma u555 : Aug 4 4 2 0 5 0 6 := X 5 0 0 u489 u489
private lemma u556 : Aug 1 4 3 0 6 0 2 := ml 4 3 0 6 0 2
private lemma u557 : Aug 1 2 3 1 2 0 0 := ml 2 3 1 2 0 0
private lemma u558 : Aug 2 2 1 1 0 0 1 := V (U (ml 2 2 1 1 0 0))
private lemma u559 : Aug 2 2 3 2 1 0 0 := Z 0 1 1 u558 u44
private lemma u560 : Aug 3 2 3 3 0 0 0 := X 0 1 2 u557 u559
private lemma u561 : Aug 3 4 3 3 3 0 1 := Y 0 3 0 u560 u552
private lemma u562 : Aug 4 4 3 3 3 0 3 := X 3 0 3 u556 u561
private lemma u563 : Aug 4 4 5 3 8 0 3 := Z 3 0 3 u555 u562
private lemma u564 : Aug 7 4 5 3 8 3 6 := X 8 0 3 u554 u563
private lemma u565 : Aug 3 4 3 0 2 3 6 := Y 3 0 0 u4 u4
private lemma u566 : Aug 3 4 5 0 6 3 6 := Z 6 0 0 u424 u565
private lemma u567 : Aug 4 4 2 0 3 0 10 := X 3 0 0 u467 u467
private lemma u568 : Aug 2 2 3 2 0 1 0 := Z 0 1 1 u558 u10
private lemma u569 : Aug 2 4 3 3 0 0 1 := Y 0 2 1 u568 u11
private lemma u570 : Aug 2 2 1 0 0 0 4 := V (U (ml 2 2 0 4 0 0))
private lemma u571 : Aug 2 2 2 0 0 0 4 := X 0 0 0 u27 u27
private lemma u572 : Aug 2 2 3 0 0 0 4 := Z 4 0 0 u570 u571
private lemma u573 : Aug 2 4 3 0 3 0 6 := Y 0 0 0 u349 u572
private lemma u574 : Aug 4 4 3 3 0 0 7 := X 0 3 0 u569 u573
private lemma u575 : Aug 4 4 5 3 3 0 7 := Z 7 0 3 u567 u574
private lemma u576 : Aug 7 4 5 3 3 3 13 := X 3 0 3 u566 u575
private lemma u577 : Aug 7 8 5 6 11 0 19 := Y 0 3 3 u564 u576
private lemma u578 : Aug 7 8 9 8 25 0 17 := Z 17 2 6 u549 u577
private lemma m579 : M 7 8 9 8 25 0 17 1 7 0 25 := N u578
private lemma m580 : M 14 8 9 13 20 0 37 1 0 0 25 := I 20 5 8 m532 m579
private lemma m581 : M 14 8 17 23 40 0 27 1 0 0 17 := K 27 10 13 m507 m580
private lemma u582 : Aug 6 4 4 2 6 0 9 := X 6 0 2 u399 u494
private lemma u583 : Aug 4 2 4 0 4 2 3 := X 4 0 0 u321 u370
private lemma u584 : Aug 4 4 4 0 7 2 7 := Y 2 0 0 u583 u346
private lemma u585 : Aug 6 4 4 1 6 2 10 := X 6 1 0 u450 u584
private lemma u586 : Aug 6 4 8 3 12 2 8 := Z 8 2 1 u582 u585
private lemma u587 : Aug 6 8 8 5 26 0 16 := Y 0 2 3 u496 u586
private lemma u588 : Aug 4 4 8 0 16 2 7 := Z 7 0 0 u501 u501
private lemma u589 : Aug 4 4 4 2 5 0 6 := X 5 1 1 u450 u450
private lemma u590 : Aug 4 4 8 2 13 0 6 := Z 6 0 2 u404 u589
private lemma u591 : Aug 4 8 8 2 29 0 13 := Y 0 0 2 u588 u590
private lemma u592 : Aug 8 8 8 4 27 0 26 := X 27 2 2 u591 u591
private lemma u593 : Aug 14 8 8 9 22 0 42 := X 22 5 4 u587 u592
private lemma u594 : Aug 3 4 3 1 5 1 3 := X 5 0 1 u556 u409
private lemma u595 : Aug 6 4 3 1 5 1 9 := X 5 0 1 u398 u594
private lemma u596 : Aug 6 4 3 1 4 1 11 := X 4 1 0 u477 u470
private lemma u597 : Aug 6 8 3 2 9 0 20 := Y 0 1 1 u595 u596
private lemma u598 : Aug 2 4 6 0 11 2 3 := Z 3 0 0 u468 u490
private lemma u599 : Aug 2 4 2 1 3 0 2 := Y 0 0 1 u315 u44
private lemma u600 : Aug 4 4 2 1 3 0 6 := X 3 0 1 u464 u599
private lemma u601 : Aug 4 4 6 1 10 2 6 := Z 6 1 0 u600 u584
private lemma u602 : Aug 6 4 6 1 10 4 9 := X 10 0 1 u598 u601
private lemma u603 : Aug 3 4 6 1 9 1 5 := Z 5 0 1 u398 u475
private lemma u604 : Aug 3 4 3 3 1 0 3 := Y 0 3 0 u560 u4
private lemma u605 : Aug 3 4 6 3 7 0 3 := Z 3 3 0 u604 u398
private lemma u606 : Aug 6 4 6 4 6 1 8 := X 6 1 3 u603 u605
private lemma u607 : Aug 6 8 6 5 16 0 17 := Y 0 1 4 u602 u606
private lemma u608 : Aug 6 8 9 7 25 0 15 := Z 15 2 5 u597 u607
private lemma u609 : Aug 4 8 4 0 16 0 16 := Y 0 0 0 u404 u404
private lemma u610 : Aug 4 4 4 0 8 2 6 := X 8 0 0 u490 u490
private lemma u611 : Aug 4 8 4 2 14 0 11 := Y 0 0 2 u610 u417
private lemma u612 : Aug 8 8 4 2 14 0 27 := X 14 0 2 u609 u611
private lemma u613 : Aug 2 2 1 0 2 0 1 := V (U (ml 2 2 0 1 2 0))
private lemma u614 : Aug 2 2 3 0 4 1 1 := Z 1 0 0 u613 u315
private lemma u615 : Aug 2 4 3 0 6 1 3 := Y 1 0 0 u614 u304
private lemma u616 : Aug 4 4 3 0 6 1 7 := X 6 0 0 u401 u615
private lemma u617 : Aug 4 4 5 1 9 1 6 := Z 6 1 0 u600 u616
private lemma u618 : Aug 2 4 2 0 2 0 6 := Y 0 0 0 u54 u571
private lemma u619 : Aug 2 4 2 0 2 1 4 := Y 1 0 0 u20 u20
private lemma u620 : Aug 4 4 2 0 2 1 10 := X 2 0 0 u618 u619
private lemma u621 : Aug 4 4 1 1 0 0 9 := V (U (ml 4 4 1 9 0 0))
private lemma u622 : Aug 4 4 3 1 3 0 9 := Z 9 1 0 u621 u567
private lemma u623 : Aug 4 4 5 1 5 1 9 := Z 9 0 1 u620 u622
private lemma u624 : Aug 4 8 5 2 14 0 15 := Y 0 1 1 u617 u623
private lemma u625 : Aug 2 4 2 0 2 2 2 := Y 2 0 0 u25 u25
private lemma u626 : Aug 4 4 2 0 2 3 6 := X 2 0 0 u619 u625
private lemma u627 : Aug 4 4 5 3 5 3 3 := Z 3 0 3 u626 u562
private lemma u628 : Aug 4 8 5 6 10 0 6 := Y 0 3 3 u627 u627
private lemma u629 : Aug 8 8 5 8 8 0 21 := X 8 2 6 u624 u628
private lemma u630 : Aug 8 8 9 10 22 0 19 := Z 19 2 8 u612 u629
private lemma u631 : Aug 14 8 9 17 15 0 34 := X 15 7 10 u608 u630
private lemma u632 : Aug 14 8 17 26 37 0 25 := Z 25 9 17 u593 u631
private lemma m633 : M 14 8 17 26 37 0 25 1 14 0 17 := N u632
private lemma m634 : M 28 8 17 49 14 0 52 1 0 0 17 := I 14 23 26 m581 m633
private lemma m635 : M 28 8 34 101 22 0 0 1 0 0 0 := K 0 52 49 m486 m634
private lemma m636 : M 1 4 8 0 12 0 2 0 0 0 0 := P (by decide +kernel)
private lemma m637 : M 1 2 1 0 0 0 1 0 1 0 0 := P (by decide +kernel)
private lemma m638 : M 1 2 1 0 0 0 1 0 1 0 1 := R (by decide +kernel)
private lemma m639 : M 1 2 2 0 0 0 1 0 1 0 0 := K 1 0 0 m637 m638
private lemma m640 : M 1 2 1 0 0 0 1 0 2 0 0 := P (by decide +kernel)
private lemma m641 : M 1 2 1 0 0 0 1 0 2 0 1 := R (by decide +kernel)
private lemma m642 : M 1 2 2 0 0 0 1 0 2 0 0 := K 1 0 0 m640 m641
private lemma m643 : M 2 2 2 0 0 0 2 0 1 0 0 := I 0 0 0 m639 m642
private lemma m644 : M 1 2 1 0 0 0 1 0 3 0 0 := P (by decide +kernel)
private lemma m645 : M 1 2 1 0 0 0 1 0 3 0 1 := R (by decide +kernel)
private lemma m646 : M 1 2 2 0 0 0 1 0 3 0 0 := K 1 0 0 m644 m645
private lemma m647 : M 1 2 1 0 0 0 1 0 4 0 0 := P (by decide +kernel)
private lemma m648 : M 1 2 1 0 0 0 1 0 4 0 1 := R (by decide +kernel)
private lemma m649 : M 1 2 2 0 0 0 1 0 4 0 0 := K 1 0 0 m647 m648
private lemma m650 : M 1 2 1 0 0 0 1 0 5 0 0 := P (by decide +kernel)
private lemma m651 : M 1 2 1 0 0 0 1 0 5 0 1 := R (by decide +kernel)
private lemma m652 : M 1 2 2 0 0 0 1 0 5 0 0 := K 1 0 0 m650 m651
private lemma m653 : M 2 2 2 0 0 0 2 0 4 0 0 := I 0 0 0 m649 m652
private lemma m654 : M 3 2 2 0 0 0 3 0 3 0 0 := I 0 0 0 m646 m653
private lemma m655 : M 5 2 2 0 0 0 5 0 1 0 0 := I 0 0 0 m643 m654
private lemma u656 : Aug 5 2 2 0 2 0 5 := X 2 0 0 u54 u307
private lemma m657 : M 5 2 2 0 2 0 5 0 1 2 0 := N u656
private lemma m658 : M 5 4 2 0 2 0 10 0 1 0 0 := J 0 0 0 m655 m657
private lemma u659 : Aug 5 4 3 0 6 0 10 := X 6 0 0 u401 u398
private lemma u660 : Aug 2 4 3 0 4 1 4 := Y 1 0 0 u304 u304
private lemma u661 : Aug 5 4 3 1 3 2 9 := X 3 0 1 u660 u475
private lemma u662 : Aug 5 4 6 1 9 2 9 := Z 9 0 1 u659 u661
private lemma m663 : M 5 4 6 1 9 2 9 0 1 0 2 := N u662
private lemma m664 : M 5 4 8 1 11 2 9 0 1 0 0 := K 9 0 1 m658 m663
private lemma m665 : M 6 4 8 1 11 2 11 0 0 0 0 := I 11 0 1 m636 m664
private lemma u666 : Aug 6 4 4 2 4 2 10 := X 4 1 1 u427 u427
private lemma u667 : Aug 6 4 5 2 6 2 10 := X 6 1 1 u476 u476
private lemma u668 : Aug 6 4 9 4 10 4 8 := Z 8 2 2 u666 u667
private lemma m669 : M 6 4 9 4 10 4 8 0 0 0 8 := N u668
private lemma m670 : M 6 4 17 5 21 6 7 0 0 0 0 := K 7 1 4 m665 m669
private lemma u671 : Aug 4 4 4 0 7 1 8 := Z 8 0 0 u469 u465
private lemma u672 : Aug 6 4 4 1 6 1 11 := X 6 1 0 u450 u671
private lemma u673 : Aug 6 4 8 3 10 3 9 := Z 9 2 1 u666 u672
private lemma u674 : Aug 4 4 5 2 7 0 6 := Z 6 0 2 u465 u478
private lemma u675 : Aug 6 4 5 3 6 0 9 := X 6 1 2 u522 u674
private lemma u676 : Aug 6 4 9 4 12 1 8 := Z 8 1 3 u672 u675
private lemma u677 : Aug 6 4 17 7 22 4 5 := Z 5 3 4 u673 u676
private lemma m678 : M 6 4 17 7 22 4 5 0 0 0 17 := N u677
private lemma m679 : M 6 4 34 12 43 10 0 0 0 0 0 := K 0 5 7 m670 m678
private lemma u680 : Aug 3 4 2 0 4 1 4 := Y 1 0 0 u316 u316
private lemma u681 : Aug 3 4 5 3 7 1 1 := Z 1 0 3 u680 u561
private lemma u682 : Aug 3 4 5 0 10 0 6 := Z 6 0 0 u424 u398
private lemma u683 : Aug 6 4 5 3 7 1 7 := X 7 3 0 u681 u682
private lemma u684 : Aug 6 4 9 3 15 3 7 := Z 7 0 3 u492 u683
private lemma u685 : Aug 6 4 17 5 29 6 5 := Z 5 2 3 u496 u684
private lemma u686 : Aug 6 4 34 10 58 12 0 := Z 0 5 5 u685 u685
private lemma m687 : M 6 4 34 10 58 12 0 0 0 4 0 := N u686
private lemma m688 : M 6 8 34 22 101 0 0 0 0 0 0 := J 0 12 10 m679 m687
private lemma c34 : Aug 8 34 34 125 0 0 0 := U (combine (by decide) m635 m688)

theorem span_8_33 : CriticalTensor.Spans 8 33 33 121 := CriticalAugmented.zero_iff_spans.mp u195
theorem span_8_34 : CriticalTensor.Spans 8 34 34 125 := CriticalAugmented.zero_iff_spans.mp c34

end EightSeedTrees

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H4_R1.H3 :=
  ⟨EightSeedTrees.span_8_33, EightSeedTrees.span_8_34⟩
