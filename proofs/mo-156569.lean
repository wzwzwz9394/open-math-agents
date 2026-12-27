import OMAStatements.S_mo_156569
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open OMA.S_mo_156569
open scoped TensorProduct
namespace OMA.Words
abbrev W := FreeMonoid Bool
abbrev M := W × W
abbrev R (k : Type) [Field k] := MonoidAlgebra k M
abbrev F (k : Type) [Field k] := MonoidAlgebra k W
abbrev ends : Fin 2 → Fin 1 := fun _ => 0
abbrev P (k : Type) [Field k] := Preproj k ends ends
abbrev E (k : Type) [Field k] := Env k ends ends

def L (b : Bool) : M := (FreeMonoid.of b, 1)
def D (b : Bool) : M := (1, FreeMonoid.of b)
def pureWord (n : ℕ) : M := (1, FreeMonoid.ofList (List.replicate n false))
def targetWord (n : ℕ) : M := (1, FreeMonoid.ofList (true :: List.replicate n false))
noncomputable abbrev basis {k : Type} [Field k] := MonoidAlgebra.of k M

lemma connected : IsConnectedQuiver ends ends := by
  constructor
  intro u v
  have : u = v := Subsingleton.elim _ _
  subst v
  rfl

lemma nondynkin : IsNonDynkin ends ends := by
  unfold IsNonDynkin
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have hh := congrFun h 0
    norm_num at hh
  · norm_num [Fin.sum_univ_succ]

-- The probe sums the coefficients of all pairs (y x^i, x^j) with i+j=n.
def good (n : ℕ) (w : M) : Prop :=
  match w.1.toList with
  | true :: l => l.all (! ·) = true ∧ w.2.toList.all (! ·) = true ∧ l.length + w.2.toList.length = n
  | _ => False

instance (n : ℕ) (w : M) : Decidable (good n w) := by
  unfold good
  split <;> infer_instance

lemma all_repl (l : List Bool) : l.all (! ·) = true → l = List.replicate l.length false := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b
    · intro h
      change l.all (! ·) = true at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (ih h)
    · simp

lemma good_move (n : ℕ) (w : M) : good n (w * L false) ↔ good n (w * D false) := by
  rcases w with ⟨u,v⟩
  simp only [good, L, D, Prod.mk_mul_mk, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of]
  cases u.toList with
  | nil => simp
  | cons b l => cases b <;> simp [List.all_append, Nat.add_assoc, Nat.add_comm]

lemma good_left (n : ℕ) (w : M) : good n (w * L true) ↔ w = pureWord n := by
  rcases w with ⟨u,v⟩
  simp only [good, L, pureWord, Prod.mk_mul_mk, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of, Prod.mk.injEq]
  cases hu : u.toList with
  | nil =>
    have h : u = 1 := by simpa using congrArg FreeMonoid.ofList hu
    subst u
    simp only [List.nil_append, List.all_nil, true_and, List.length_nil, Nat.zero_add]
    constructor
    · rintro ⟨hp, hl⟩
      simpa [hl] using congrArg FreeMonoid.ofList (all_repl v.toList hp)
    · rintro rfl
      simp
  | cons b l =>
    have h : u ≠ 1 := by intro e; subst u; simp at hu
    cases b <;> simp [h, List.all_append]

lemma good_right (n : ℕ) (w : M) : ¬ good n (w * D true) := by
  rcases w with ⟨u,v⟩
  simp only [good, D, Prod.mk_mul_mk, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of]
  cases u.toList with
  | nil => simp
  | cons b l => cases b <;> simp [List.all_append]

variable {k : Type} [Field k]
noncomputable def probe (n : ℕ) : R k →ₗ[k] k := by
  let f : R k →ₗ[k] (M →₀ k) :=
    { toFun := MonoidAlgebra.coeff
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by ext w; simp }
  exact (Finsupp.lsum k (fun w : M => if good n w then LinearMap.id else (0 : k →ₗ[k] k))).comp f

lemma probe_basis (n : ℕ) (w : M) : probe n (basis w : R k) = if good n w then 1 else 0 := by
  change Finsupp.lsum k (fun w : M => if good n w then LinearMap.id else (0 : k →ₗ[k] k)) (Finsupp.single w 1) = _
  rw [Finsupp.lsum_single]
  split <;> rfl

lemma probe_move (n : ℕ) (z : R k) : probe n (z * basis (L false)) = probe n (z * basis (D false)) := by
  induction z using MonoidAlgebra.induction_on with
  | of w =>
    rw [← map_mul, ← map_mul, probe_basis, probe_basis]
    exact if_congr (good_move n w) rfl rfl
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | smul c a ha => simp only [smul_mul_assoc, map_smul, ha]

lemma probe_left (n : ℕ) (z : R k) : probe n (z * basis (L true)) = z.coeff (pureWord n) := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of w =>
    rw [← map_mul, probe_basis]
    by_cases h : w = pureWord n
    · rw [if_pos ((good_left n w).mpr h)]
      simp [h, MonoidAlgebra.of]
    · simp [(good_left n w).not.mpr h, MonoidAlgebra.of, eq_comm, h]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  | smul c a ha => simp only [smul_mul_assoc, map_smul, ha, MonoidAlgebra.coeff_smul_apply]

lemma probe_right (n : ℕ) (z : R k) : probe n (z * basis (D true)) = 0 := by
  induction z using MonoidAlgebra.induction_on with
  | of w => rw [← map_mul, probe_basis, if_neg (good_right n w)]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]
  | smul c a ha => simp only [smul_mul_assoc, map_smul, ha, smul_zero]

lemma pure_zero (n : ℕ) (x y z : R k)
    (h : x * (basis (L false) - basis (D false)) + y * basis (L true) + z * basis (D true) = 0) :
    y.coeff (pureWord n) = 0 := by
  have h' := congrArg (probe (k := k) n) h
  simpa only [mul_sub, map_add, map_sub, map_zero, probe_move, probe_left, probe_right, sub_self, zero_add, add_zero] using h'

lemma suffix (n : ℕ) (u v : M) (hu : u ≠ 1) (h : u * v = targetWord n) : ∃ j, v = pureWord j := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  change (a*c,b*d) = (1, FreeMonoid.ofList (true :: List.replicate n false)) at h
  have hc := congrArg (fun w : M => w.1.toList) h
  have hd := congrArg (fun w : M => w.2.toList) h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, FreeMonoid.toList_ofList] at hc hd
  obtain ⟨ha,hc⟩ := List.append_eq_nil_iff.mp hc
  have ea : a = 1 := by simpa using congrArg FreeMonoid.ofList ha
  have ec : c = 1 := by simpa using congrArg FreeMonoid.ofList hc
  have hb : b.toList ≠ [] := by
    intro e
    have eb : b = 1 := by simpa using congrArg FreeMonoid.ofList e
    exact hu (by rw [ea, eb]; rfl)
  cases hbl : b.toList with
  | nil => exact (hb hbl).elim
  | cons f l =>
    rw [hbl] at hd
    have happ : l ++ d.toList = List.replicate n false := (List.cons.inj hd).2
    have hall := congrArg (fun r : List Bool => r.all (! ·)) happ
    have hrep : (List.replicate n false).all (! ·) = true := by simp
    rw [List.all_append, hrep, Bool.and_eq_true] at hall
    refine ⟨d.toList.length, ?_⟩
    have ed : d = FreeMonoid.ofList (List.replicate d.toList.length false) := by
      simpa using congrArg FreeMonoid.ofList (all_repl _ hall.2)
    rw [ec, pureWord, ← ed]

lemma coeff_mul_zero (n : ℕ) (r z : R k) (hp : ∀ j, z.coeff (pureWord j) = 0)
    (ht : z.coeff (targetWord n) = 0) : (r * z).coeff (targetWord n) = 0 := by
  induction r using MonoidAlgebra.induction_on with
  | of u =>
    by_cases hu : u = 1
    · rw [hu, map_one, one_mul]; exact ht
    · change (MonoidAlgebra.single u 1 * z).coeff (targetWord n) = 0
      by_cases he : ∃ v, u * v = targetWord n
      · obtain ⟨v, hv⟩ := he
        obtain ⟨j, rfl⟩ := suffix n u v hu hv
        rw [← hv, MonoidAlgebra.coeff_single_mul_mul, hp, mul_zero]
      · exact MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 z (fun v hv => he ⟨v,hv⟩)
  | add a b ha hb => simp [add_mul, ha, hb]
  | smul c a ha => simp [ha]

lemma pow_word (n : ℕ) : D false ^ n = pureWord n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ih]; rfl

lemma target_m (n : ℕ) : D true * D false ^ n = targetWord n := by
  rw [pow_word]
  rfl

-- Kill both reverse arrows and retain the two original loops.
noncomputable def pre (k : Type) [Field k] : FreeAlgebra k (Gen 1 2) →ₐ[k] F k :=
  FreeAlgebra.lift k (Sum.elim (fun _ => 1) (Sum.elim (fun a : Fin 2 => MonoidAlgebra.of k W (FreeMonoid.of (a == 1))) (fun _ => 0)))
@[simp] lemma pre_vert (k : Type) [Field k] (i : Fin 1) : pre k (vert k (m := 2) i) = 1 := by
  unfold vert pre
  simp
@[simp] lemma pre_arr (k : Type) [Field k] (i : Fin 2) : pre k (arr k (n := 1) i) = MonoidAlgebra.of k W (FreeMonoid.of (i == 1)) := by
  unfold arr pre
  simp
@[simp] lemma pre_star (k : Type) [Field k] (i : Fin 2) : pre k (arrStar k (n := 1) i) = 0 := by
  unfold arrStar pre
  simp
noncomputable def proj (k : Type) [Field k] : P k →ₐ[k] F k := by
  refine RingQuot.liftAlgHom k ⟨pre k, ?_⟩
  intro x y h
  change preprojRel k ends ends x y at h
  unfold preprojRel at h
  rcases h with ⟨i,j,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have : i = j := Subsingleton.elim _ _
    simp [this]
  all_goals simp
noncomputable def a (k : Type) [Field k] (i : Fin 2) : P k := RingQuot.mkAlgHom k (preprojRel k ends ends) (arr k i)
@[simp] lemma proj_a (k : Type) [Field k] (i : Fin 2) : proj k (a k i) = MonoidAlgebra.of k W (FreeMonoid.of (i == 1)) := by
  unfold proj a
  simp

def leftM : W →* M where
  toFun w := (w, 1)
  map_one' := rfl
  map_mul' _ _ := by simp

def rightM : W →* Mᵐᵒᵖ where
  toFun w := MulOpposite.op (1, FreeMonoid.ofList w.toList.reverse)
  map_one' := rfl
  map_mul' x y := by
    apply MulOpposite.unop_injective
    simp [FreeMonoid.toList_mul, List.reverse_append, FreeMonoid.ofList_append]

noncomputable def inclL (k : Type) [Field k] : F k →ₐ[k] R k := MonoidAlgebra.lift k _ _ (basis.comp leftM)
noncomputable def inclR (k : Type) [Field k] : F k →ₐ[k] (R k)ᵐᵒᵖ := MonoidAlgebra.lift k _ _ ((MonoidHom.op basis).comp rightM)

lemma incl_comm (k : Type) [Field k] (x y : F k) : Commute (inclL k x) (MulOpposite.unop (inclR k y)) := by
  induction x using MonoidAlgebra.induction_on with
  | of u =>
    induction y using MonoidAlgebra.induction_on with
    | of v =>
      simp only [inclL, inclR, MonoidAlgebra.lift_of, MonoidHom.comp_apply]
      change (basis (leftM u) : R k) * basis (MulOpposite.unop (rightM v)) = basis (MulOpposite.unop (rightM v)) * basis (leftM u)
      rw [← map_mul, ← map_mul]
      congr 1
      change (u, (1 : W)) * (1, FreeMonoid.ofList v.toList.reverse) = (1, FreeMonoid.ofList v.toList.reverse) * (u, 1)
      simp
    | add _ _ h₁ h₂ => simpa only [map_add, MulOpposite.unop_add] using h₁.add_right h₂
    | smul r z h => simpa only [map_smul, MulOpposite.unop_smul] using h.smul_right r
  | add _ _ h₁ h₂ => simpa only [map_add] using h₁.add_left h₂
  | smul r z h => simpa only [map_smul] using h.smul_left r

noncomputable def phi (k : Type) [Field k] : E k →ₐ[k] R k :=
  Algebra.TensorProduct.lift ((inclL k).comp (proj k)) (AlgHom.opComm ((inclR k).comp (proj k))) (fun x y => by
    simpa only [AlgHom.comp_apply, AlgHom.opComm_apply_apply] using incl_comm k (proj k x) (proj k (MulOpposite.unop y)))

noncomputable def ell (k : Type) [Field k] (i : Fin 2) : E k := a k i ⊗ₜ[k] 1
noncomputable def rho (k : Type) [Field k] (i : Fin 2) : E k := 1 ⊗ₜ[k] MulOpposite.op (a k i)
lemma cross (k : Type) [Field k] (i j : Fin 2) : Commute (ell k i) (rho k j) := by
  change ell k i * rho k j = rho k j * ell k i
  simp [ell, rho, Algebra.TensorProduct.tmul_mul_tmul]
@[simp] lemma phi_ell (k : Type) [Field k] (i : Fin 2) : phi k (ell k i) = basis (L (i == 1)) := by
  simp [phi, ell, inclL, leftM, L]
@[simp] lemma phi_rho (k : Type) [Field k] (i : Fin 2) : phi k (rho k i) = basis (D (i == 1)) := by
  simp [phi, rho, inclR, rightM, D]
  rfl

noncomputable def row (k : Type) [Field k] : (Fin 3 → E k) →ₗ[E k] (Fin 1 → E k) where
  toFun v _ := v 0 * (ell k 0 - rho k 0) + v 1 * ell k 1 + v 2 * rho k 1
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, add_mul]
    abel
  map_smul' r v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, mul_assoc]

lemma ker_pure (v : Fin 3 → E k) (hv : v ∈ (row k).ker) (n : ℕ) : (phi k (v 1)).coeff (pureWord n) = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp hv) 0
  change v 0 * (ell k 0 - rho k 0) + v 1 * ell k 1 + v 2 * rho k 1 = 0 at h
  have hh := congrArg (phi k) h
  apply pure_zero n (phi k (v 0)) _ (phi k (v 2))
  simpa only [map_add, map_mul, map_sub, map_zero, phi_ell, phi_rho, show ((0 : Fin 2) == 1) = false from rfl, beq_self_eq_true] using hh

noncomputable def witness (k : Type) [Field k] (n : ℕ) (i : Fin 3) : E k :=
  if i = 0 then (ell k 1 * rho k 1) * (∑ j ∈ Finset.range n, ell k 0 ^ j * rho k 0 ^ (n - 1 - j))
  else if i = 1 then rho k 1 * rho k 0 ^ n else -(ell k 1 * ell k 0 ^ n)

lemma row_identity (A : Type) [Ring A] (l r : Fin 2 → A) (h : ∀ i j, Commute (l i) (r j)) (n : ℕ) :
    (l 1 * r 1 * (∑ j ∈ Finset.range n, l 0 ^ j * r 0 ^ (n - 1 - j))) * (l 0 - r 0) +
      (r 1 * r 0 ^ n) * l 1 + -(l 1 * l 0 ^ n) * r 1 = 0 := by
  have hr : (r 1 * r 0 ^ n) * l 1 = (l 1 * r 1) * r 0 ^ n := by
    simpa only [mul_assoc] using ((h 1 1).mul_right ((h 1 0).pow_right n)).symm.eq
  have hl : (l 1 * l 0 ^ n) * r 1 = (l 1 * r 1) * l 0 ^ n := by
    rw [mul_assoc, ((h 0 1).pow_left n).eq, ← mul_assoc]
  have hg : (∑ j ∈ Finset.range n, l 0 ^ j * r 0 ^ (n - 1 - j)) * (l 0 - r 0) = l 0 ^ n - r 0 ^ n :=
    @Commute.geom_sum₂_mul A _ (l 0) (r 0) (h 0 0) n
  rw [mul_assoc (l 1 * r 1), hg, neg_mul, hr, hl, mul_sub]
  abel

lemma witness_ker (n : ℕ) : witness k n ∈ (row k).ker := by
  apply LinearMap.mem_ker.mpr
  funext i
  change witness k n 0 * (ell k 0 - rho k 0) + witness k n 1 * ell k 1 + witness k n 2 * rho k 1 = 0
  simp only [witness, if_true, show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide, if_false]
  exact row_identity (E k) (ell k) (rho k) (cross k) n

lemma witness_coeff (n : ℕ) : (phi k (witness k n 1)).coeff (targetWord n) = 1 := by
  have h : phi k (witness k n 1) = basis (D true * D false ^ n) := by
    simp only [witness, show (1 : Fin 3) ≠ 0 from by decide, if_false, if_true, map_mul, map_pow, phi_rho, beq_self_eq_true, show ((0 : Fin 2) == 1) = false from rfl]
  rw [h, target_m]
  simp [MonoidAlgebra.of]

-- A finite generating set would miss a target coefficient, and its span still misses it.
lemma not_fg : ¬ (row k).ker.FG := by
  classical
  rintro ⟨s, hs⟩
  let S : Finset M := s.biUnion (fun v => (phi k (v 1)).coeff.support)
  let n := S.sup (fun w => w.2.toList.length)
  have hbound : targetWord n ∉ S := by
    intro hm
    have hle := Finset.le_sup (f := fun w : M => w.2.toList.length) hm
    have hlen : (targetWord n).2.toList.length = n+1 := by simp [targetWord]
    rw [hlen] at hle
    exact Nat.not_succ_le_self n hle
  have hm : witness k n ∈ Submodule.span (E k) (s : Set (Fin 3 → E k)) := by
    rw [hs]
    exact witness_ker n
  have hz (v : Fin 3 → E k) (hv : v ∈ Submodule.span (E k) (s : Set (Fin 3 → E k))) :
      (phi k (v 1)).coeff (targetWord n) = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      apply Finsupp.notMem_support_iff.mp
      intro hh
      exact hbound (Finset.mem_biUnion.mpr ⟨v,hv,hh⟩)
    | zero => simp
    | add x y hx hy h₁ h₂ => simp [h₁,h₂]
    | smul r v hv ih =>
      change (phi k (r * v 1)).coeff (targetWord n) = 0
      rw [map_mul]
      apply coeff_mul_zero n _ _ (fun j => ker_pure v (hs ▸ hv) j) ih
  exact one_ne_zero ((witness_coeff n).symm.trans (hz _ hm))
end OMA.Words

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156569.main) := by
  intro h
  let k := AlgebraicClosure ℚ
  exact OMA.Words.not_fg (h k 1 2 OMA.Words.ends OMA.Words.ends OMA.Words.connected OMA.Words.nondynkin 3 1 (OMA.Words.row k))