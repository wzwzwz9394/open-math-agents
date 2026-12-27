import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.HalfTangentWitness

open Finset Matrix MvPolynomial

private abbrev Rows (a b c : ℕ) := Fin a × Fin b × Fin c
private abbrev Vars (a b c n : ℕ) := Fin n × (Fin a ⊕ (Fin b ⊕ Fin c))
private abbrev Mask (n : ℕ) := Fin n → Bool × Bool × Bool

variable {a b c n : ℕ}

private def x {K : Type*} (p : Vars a b c n → K) (t : Fin n) (i : Fin a) := p (t,.inl i)
private def y {K : Type*} (p : Vars a b c n → K) (t : Fin n) (j : Fin b) := p (t,.inr (.inl j))
private def z {K : Type*} (p : Vars a b c n → K) (t : Fin n) (k : Fin c) := p (t,.inr (.inr k))

private def pack {K : Type*} (X : Fin n → Fin a → K) (Y : Fin n → Fin b → K)
    (Z : Fin n → Fin c → K) : Vars a b c n → K :=
  fun (t,l) => l.elim (X t) (Sum.elim (Y t) (Z t))

private def mat {K : Type*} [Semiring K] (F : Mask n) (p : Vars a b c n → K) :
    Matrix (Rows a b c) (Vars a b c n) K :=
  fun (i,j,k) (t,l) => match l with
  | .inl l => if (F t).1 = true ∧ i = l then y p t j * z p t k else 0
  | .inr (.inl l) => if (F t).2.1 = true ∧ j = l then x p t i * z p t k else 0
  | .inr (.inr l) => if (F t).2.2 = true ∧ k = l then x p t i * y p t j else 0

private def action {K : Type*} [CommSemiring K] (F : Mask n)
    (p q : Vars a b c n → K) : Rows a b c → K :=
  fun (i,j,k) => ∑ t, (
    (if (F t).1 then x q t i * (y p t j * z p t k) else 0) +
    (if (F t).2.1 then y q t j * (x p t i * z p t k) else 0) +
    (if (F t).2.2 then z q t k * (x p t i * y p t j) else 0))

theorem mat_action {K : Type*} [CommSemiring K] (F : Mask n)
    (p q : Vars a b c n → K) : (mat F p).mulVec q = action F p q := by
  funext ⟨i,j,k⟩
  simp only [mulVec, dotProduct, action, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  generalize h : F t = f at *
  rcases f with ⟨fx,fy,fz⟩
  cases fx <;> cases fy <;> cases fz <;>
    simp [mat, h, x, y, z, mul_comm, mul_left_comm, mul_assoc, add_assoc]

private def Good (a b c : ℕ) (F : Mask n) : Prop :=
  ∃ p : Vars a b c n → ℂ, Function.Surjective (action F p)

private theorem map_mat {K L : Type*} [Semiring K] [Semiring L] (f : K →+* L)
    (F : Mask n) (p : Vars a b c n → K) : (mat F p).map f = mat F (f ∘ p) := by
  ext ⟨i,j,k⟩ ⟨t,l⟩
  rcases l with l | l | l <;> simp only [Matrix.map_apply, mat] <;>
    split <;> simp_all [x, y, z]

private theorem minor {V : Type*} (F : Mask n) (e : Vars a b c n → V)
    (p : V → ℂ) (h : Function.Surjective (action F (p ∘ e))) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ q,
      eval q Q ≠ 0 → Function.Surjective (action F (q ∘ e)) := by
  have he (u : V → ℂ) : (mat F (u ∘ e)).mulVec = action F (u ∘ e) :=
    _root_.funext (mat_action F (u ∘ e))
  rw [← he] at h
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let M := mat F (X ∘ e : Vars a b c n → MvPolynomial V ℂ)
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (q : V → ℂ) : eval q D.det = (mat F (q ∘ e) * B).det := by
    have hm : M.map (eval q) = mat F (q ∘ e) := by
      simpa only [M, Function.comp_def, eval_X] using map_mat (eval q) F (X ∘ e)
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval q) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hm, hb]
  have h1 : eval p D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at h1
    exact zero_ne_one h1
  · intro q hq
    rw [← he]
    rw [specialize] at hq
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
    intro T
    obtain ⟨v,hv⟩ := hs T
    exact ⟨B.mulVec v, (Matrix.mulVec_mulVec v _ _).trans hv⟩

private def sideMask (F : Mask n) (side : Fin n → Bool) (s : Bool) : Mask n :=
  fun t => ((F t).1, (F t).2.1 && (side t == s), (F t).2.2 && (side t == s))

private def liftX {d : ℕ} (e : Fin a → Fin d) : Vars a b c n → Vars d b c n :=
  fun (t,l) => (t, l.map e id)

theorem split {d : ℕ} (F : Mask n) (side : Fin n → Bool)
    (hl : Good a b c (sideMask F side false)) (hr : Good d b c (sideMask F side true)) :
    Good (a+d) b c F := by
  classical
  let el : Vars a b c n → Vars (a+d) b c n := liftX (Fin.castAdd d)
  let er : Vars d b c n → Vars (a+d) b c n := liftX (Fin.natAdd a)
  obtain ⟨pl,hpl⟩ := hl
  obtain ⟨pr,hpr⟩ := hr
  let merge (l : Vars a b c n → ℂ) (r : Vars d b c n → ℂ) : Vars (a+d) b c n → ℂ :=
    pack (fun t => Fin.addCases (x l t) (x r t)) (y l) (z l)
  let merge' (l : Vars a b c n → ℂ) (r : Vars d b c n → ℂ) : Vars (a+d) b c n → ℂ :=
    pack (fun t => Fin.addCases (x l t) (x r t)) (y r) (z r)
  have hleft : merge pl pr ∘ el = pl := by
    funext ⟨t,l⟩
    rcases l with l | l | l <;> simp [merge, el, liftX, pack, x, y, z]
  have hright : merge' pl pr ∘ er = pr := by
    funext ⟨t,l⟩
    rcases l with l | l | l <;> simp [merge', er, liftX, pack, x, y, z]
  obtain ⟨L,hL,hLe⟩ := minor (sideMask F side false) el (merge pl pr) (by rw [hleft]; exact hpl)
  obtain ⟨R,hR,hRe⟩ := minor (sideMask F side true) er (merge' pl pr) (by rw [hright]; exact hpr)
  obtain ⟨p,hp⟩ : ∃ p, eval p (L*R) ≠ 0 := by
    by_contra! he
    exact mul_ne_zero hL hR (MvPolynomial.funext (by simpa only [map_zero] using he))
  rw [map_mul, mul_ne_zero_iff] at hp
  let P : Vars (a+d) b c n → ℂ :=
    pack (fun t => Fin.addCases (fun i => if side t then 0 else x p t (Fin.castAdd d i))
      (fun i => if side t then x p t (Fin.natAdd a i) else 0)) (y p) (z p)
  refine ⟨P, ?_⟩
  intro T
  obtain ⟨l,hl⟩ := hLe p hp.1 (fun (i,j,k) => T (Fin.castAdd d i,j,k))
  obtain ⟨r,hr⟩ := hRe p hp.2 (fun (i,j,k) => T (Fin.natAdd a i,j,k))
  let Q : Vars (a+d) b c n → ℂ :=
    pack (fun t => Fin.addCases (x l t) (x r t))
      (fun t j => if side t then y r t j else y l t j)
      (fun t k => if side t then z r t k else z l t k)
  refine ⟨Q, ?_⟩
  funext ⟨i,j,k⟩
  refine Fin.addCases (motive := fun i => action F P Q (i,j,k) = T (i,j,k)) ?_ ?_ i
  · intro i
    have he : action (sideMask F side false) (p ∘ el) l (i,j,k) = T (Fin.castAdd d i,j,k) :=
      congrFun hl (i,j,k)
    rw [← he]
    simp only [action]
    apply sum_congr rfl
    intro t _
    cases h : side t <;> simp [h, sideMask, x, y, z, el, liftX, pack, P, Q]
  · intro i
    have he : action (sideMask F side true) (p ∘ er) r (i,j,k) = T (Fin.natAdd a i,j,k) :=
      congrFun hr (i,j,k)
    rw [← he]
    simp only [action]
    apply sum_congr rfl
    intro t _
    cases h : side t <;> simp [h, sideMask, x, y, z, er, liftX, pack, P, Q]

private def rot (F : Mask n) : Mask n := fun t => ((F t).2.1, (F t).2.2, (F t).1)

theorem unrotate (F : Mask n) (h : Good b c a (rot F)) : Good a b c F := by
  obtain ⟨p,hp⟩ := h
  refine ⟨pack (z p) (x p) (y p), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hp (fun (j,k,i) => T (i,j,k))
  refine ⟨pack (z q) (x q) (y q), ?_⟩
  funext ⟨i,j,k⟩
  have he : action (rot F) p q (j,k,i) = T (i,j,k) := congrFun hq (j,k,i)
  rw [← he]
  simp only [action]
  apply sum_congr rfl
  intro t _
  simp only [rot, x, y, z, pack, Sum.elim_inl, Sum.elim_inr]
  ac_rfl

end OMA.HalfTangentWitness
namespace OMA.HalfTangentWitness

open Finset Matrix
variable {a b c n : ℕ}

namespace Certificate

private def radix : ℕ := 2^32

private def rowIndex : Rows a b c ≃ Fin (a*(b*c)) :=
  (Equiv.prodCongr (Equiv.refl (Fin a)) (@finProdFinEquiv b c)).trans finProdFinEquiv

private def varIndex : Vars a b c n ≃ Fin (n*(a+(b+c))) :=
  (Equiv.prodCongr (Equiv.refl (Fin n))
    ((Equiv.sumCongr (Equiv.refl (Fin a)) (@finSumFinEquiv b c)).trans finSumFinEquiv)).trans
    finProdFinEquiv

private def rowVal (r : Rows a b c) : ℕ :=
  b*c*r.1.val+c*r.2.1.val+r.2.2.val

theorem rowIndex_val (r : Rows a b c) : (rowIndex r).val = rowVal r := by
  rcases r with ⟨i,j,k⟩
  change k.val + c*j.val + (b*c)*i.val = (b*c)*i.val + c*j.val + k.val
  omega

private def digit (base w i : ℕ) : ℕ := w / base^i % base

private def data (D : Array ℕ) (v : Vars a b c n) : ℕ :=
  digit 256 D[v.1.val]! (match v.2 with
    | .inl i => i.val
    | .inr (.inl j) => a+j.val
    | .inr (.inr k) => a+b+k.val)

private def pick [NeZero (n*(a+(b+c)))] (S : Array ℕ) (i : ℕ) : Vars a b c n :=
  varIndex.symm (Fin.ofNat _ S[i]!)

private def radixPack (base : ℕ) (digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digit 0 + base * radixPack base (fun i => digit (i+1)) n

theorem pack_sum (base : ℕ) (digit : ℕ → ℕ) (n : ℕ) :
    radixPack base digit n = ∑ i : Fin n, digit i.val * base^i.val := by
  induction n generalizing digit with
  | zero => simp [radixPack]
  | succ n ih =>
      rw [radixPack, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

theorem digit_read {base n i : ℕ} (hb : 0 < base) (digit : ℕ → ℕ)
    (bounded : ∀ j < n, digit j < base) (hi : i < n) :
    radixPack base digit n / base^i % base = digit i := by
  induction n generalizing digit i with
  | zero => omega
  | succ n ih =>
      have h₀ := bounded 0 (by omega)
      have ht : ∀ j < n, digit (j+1) < base := fun j hj => bounded _ (by omega)
      cases i with
      | zero =>
          simp [radixPack, Nat.add_mod, Nat.mod_eq_of_lt h₀]
      | succ i =>
          rw [radixPack, pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h₀, zero_add]
          exact ih _ ht (by omega)

private theorem complexLift {p : ℕ} [Fact (Nat.Prime p)] {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    (A : Matrix I V ℤ) (b : I → V → ZMod p)
    (hb : ∀ i j, (A.map (fun z : ℤ => (z : ZMod p))).mulVec (b i) j =
      if j = i then 1 else 0) :
    Function.Surjective (A.map (fun z : ℤ => (z : ℂ))).mulVec := by
  let B : Matrix V I ℤ := Matrix.of fun v i => ((b i v).val : ℤ)
  have hmod : (A * B).map (fun z : ℤ => (z : ZMod p)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, B,
      Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.one_apply]
    exact hb j i
  have hdet : ((A * B).det : ZMod p) = 1 := by
    rw [Int.cast_det, hmod, Matrix.det_one]
  have hInt : (A * B).det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact (by exact zero_ne_one : (0 : ZMod p) ≠ 1) hdet
  let AC := A.map fun z : ℤ => (z : ℂ)
  let BC := B.map fun z : ℤ => (z : ℂ)
  have hcast : ((A * B).det : ℂ) = (AC * BC).det := by
    rw [Int.cast_det]
    change ((A * B).map (Int.castRingHom ℂ)).det =
      (A.map (Int.castRingHom ℂ) * B.map (Int.castRingHom ℂ)).det
    rw [Matrix.map_mul]
  have hComplex : (AC * BC).det ≠ 0 := by
    rw [← hcast]
    exact Int.cast_ne_zero.mpr hInt
  have hUnit : IsUnit (AC*BC) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hComplex)
  intro T
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hUnit T
  exact ⟨BC.mulVec v, (Matrix.mulVec_mulVec v AC BC).trans hv⟩

theorem radixPack_congr (B m : ℕ) (f g : ℕ → ℕ) (h : ∀ i < m, f i = g i) :
    radixPack B f m = radixPack B g m := by
  rw [pack_sum, pack_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i.val i.isLt]

private def axisWord {d : ℕ} [NeZero d] (s : ℕ) (u : Fin d → ℕ) : ℕ :=
  radixPack (radix^s) (fun i => u (Fin.ofNat d i)) d

theorem axisWord_eq {d : ℕ} [NeZero d] (s : ℕ) (u : Fin d → ℕ) :
    axisWord s u = ∑ i : Fin d, u i * radix^(s*i.val) := by
  rw [axisWord, pack_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_mul, show Fin.ofNat d i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem axisUnit {d : ℕ} [NeZero d] (s : ℕ) (i : Fin d) :
    axisWord s (fun j => if j = i then 1 else 0) = radix^(s*i.val) := by
  rw [axisWord_eq]
  simp [ite_mul, Finset.sum_ite_eq']

private theorem distribute3 {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → ℕ) (g : J → ℕ) (h : K → ℕ) :
    (∑ i, f i) * (∑ j, g j) * (∑ k, h k) = ∑ i, ∑ j, ∑ k, f i * g j * h k := by
  have hf : (∑ i, f i) * (∑ j, g j) = ∑ i, f i * (∑ j, g j) :=
    Finset.sum_mul _ _ _
  rw [hf, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hh : f i * (∑ j, g j) = ∑ j, f i * g j :=
    Finset.mul_sum _ _ _
  rw [hh, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.mul_sum _ _ _

theorem separable [NeZero a] [NeZero b] [NeZero c] [NeZero (a*(b*c))]
    (X : Fin a → ℕ) (Y : Fin b → ℕ) (Z : Fin c → ℕ) :
    axisWord (b*c) X * axisWord c Y * axisWord 1 Z =
      radixPack radix (fun l =>
        let (i,j,k) := (rowIndex (a := a) (b := b) (c := c)).symm (Fin.ofNat _ l)
        X i * Y j * Z k) (a*(b*c)) := by
  rw [axisWord_eq, axisWord_eq, axisWord_eq, distribute3]
  simp only [one_mul]
  rw [pack_sum, ← Equiv.sum_comp (rowIndex (a := a) (b := b) (c := c))]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show Fin.ofNat (a*(b*c)) (rowIndex (i,j,k)).val = rowIndex (i,j,k) from
    Fin.ext (Nat.mod_eq_of_lt (rowIndex (i,j,k)).isLt), Equiv.symm_apply_apply,
    rowIndex_val]
  simp only [rowVal, pow_add]
  ac_rfl

private def colWord [NeZero a] [NeZero b] [NeZero c] (F : Mask n) (p : Vars a b c n → ℕ)
    (v : Vars a b c n) : ℕ :=
  let (t,l) := v
  match l with
  | .inl i =>
    if (F t).1 then radix^(b*c*i.val) * axisWord c (y p t) * axisWord 1 (z p t) else 0
  | .inr (.inl j) =>
    if (F t).2.1 then axisWord (b*c) (x p t) * radix^(c*j.val) * axisWord 1 (z p t) else 0
  | .inr (.inr k) =>
    if (F t).2.2 then axisWord (b*c) (x p t) * axisWord c (y p t) * radix^(1*k.val) else 0

private def raw {m l : ℕ} [NeZero m] [NeZero l]
    (A : Matrix (Fin m) (Fin l) ℕ) (i j : ℕ) : ℕ :=
  A (Fin.ofNat m i) (Fin.ofNat l j)

theorem colWord_eq [NeZero a] [NeZero b] [NeZero c] [NeZero (a*(b*c))]
    (F : Mask n) (p : Vars a b c n → ℕ) (v : Vars a b c n) :
    colWord F p v = radixPack radix
      (fun i => mat F p (rowIndex.symm (Fin.ofNat (a*(b*c)) i)) v) (a*(b*c)) := by
  rcases v with ⟨t,i|j|k⟩
  all_goals
    simp only [colWord]
    split
    · next h =>
        first
        | rw [← axisUnit (b*c) i, separable]
        | rw [← axisUnit c j, separable]
        | rw [← axisUnit 1 k, separable]
        apply radixPack_congr
        intro l _
        obtain ⟨u,v,w⟩ := rowIndex.symm (Fin.ofNat (a*(b*c)) l)
        simp [mat, h, ite_mul, mul_ite]
    · next h =>
        rw [pack_sum]
        simp [mat, h]

private def basisWeight (p base word j : ℕ) : ℕ := digit base word j % p

private def wideProduct (p base m s k : ℕ) (col : ℕ → ℕ) (W : Array ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => wideProduct p base m s k col W j +
      col j * radixPack (radix^m) (fun i => basisWeight p base W[j]! (s+i)) k

private def residueWord (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, w => (w % radix % p) + 256 * residueWord p i (w / radix)

theorem residueWord_eq (p m w : ℕ) :
    residueWord p m w = radixPack 256 (fun i => digit radix w i % p) m := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [residueWord, ih, radixPack]
    simp only [digit, pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']

private def residueTile (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => residueWord p m (w % radix^m) + 256^m * residueTile p m k (w / radix^m)

theorem residueTile_eq (p m k w : ℕ) :
    residueTile p m k w =
      radixPack (256^m) (fun i => residueWord p m (digit (radix^m) w i)) k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [residueTile, ih, radixPack]
    simp only [digit, pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']

private def checkTile (p base m : ℕ) (col : ℕ → ℕ) (W : Array ℕ) (s k : ℕ) : Prop :=
  residueTile p m k (wideProduct p base m s k col W m) =
    radixPack (256^m) (fun i => 256^(s+i)) k

private instance (p base m : ℕ) (col : ℕ → ℕ) (W : Array ℕ) (s k : ℕ) :
    Decidable (checkTile p base m col W s k) := by
  unfold checkTile
  infer_instance

theorem pack_lt {B m : ℕ} (_hB : 0 < B) (f : ℕ → ℕ) (h : ∀ i < m, f i < B) :
    radixPack B f m < B^m := by
  induction m generalizing f with
  | zero => simp [radixPack]
  | succ m ih =>
    have ht : radixPack B (fun i => f (i+1)) m + 1 ≤ B^m :=
      ih _ (fun i hi => h (i+1) (by omega))
    have ht' := Nat.mul_le_mul_left B ht
    rw [Nat.mul_add, Nat.mul_one] at ht'
    have hf := h 0 (Nat.zero_lt_succ _)
    rw [radixPack, pow_succ']
    omega

theorem pack_smul (B m d : ℕ) (f : ℕ → ℕ) :
    d * radixPack B f m = radixPack B (fun i => d*f i) m := by
  simp only [pack_sum, Finset.mul_sum, mul_assoc]

theorem pack_add (B m : ℕ) (f g : ℕ → ℕ) :
    radixPack B f m + radixPack B g m = radixPack B (fun i => f i+g i) m := by
  simp only [pack_sum, add_mul, Finset.sum_add_distrib]

theorem wide_sum (p base m s k : ℕ) (col : ℕ → ℕ) (W : Array ℕ) (n : ℕ) :
    wideProduct p base m s k col W n =
      radixPack (radix^m) (fun i => ∑ j ∈ range n, col j * basisWeight p base W[j]! (s+i)) k := by
  induction n with
  | zero => simp [wideProduct, pack_sum]
  | succ n ih => simp only [wideProduct, ih, pack_smul, pack_add, Finset.sum_range_succ]

theorem column_sum {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℕ) (col v : ℕ → ℕ)
    (hc : ∀ j : Fin m, col j.val = radixPack radix (fun i => raw A i j.val) m) :
    (∑ j ∈ range m, col j * v j) =
      radixPack radix (fun i => ∑ j : Fin m, raw A i j.val * v j.val) m := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => col j * v j) m]
  simp only [hc, pack_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem pack_unit {m : ℕ} (i : Fin m) :
    radixPack 256 (fun k => if k = i.val then 1 else 0) m = 256^i.val := by
  rw [pack_sum]
  simp [ite_mul, ← Fin.ext_iff, Finset.sum_ite_eq']

theorem tile_correct {m p : ℕ} [NeZero m] [Fact (Nat.Prime p)]
    (A : Matrix (Fin m) (Fin m) ℕ) (hm : m < 256) (hp : p < 256)
    (hA : ∀ i j, A i j ≤ 65025) (base : ℕ) (col : ℕ → ℕ) (W : Array ℕ)
    (hc : ∀ j : Fin m, col j.val = radixPack radix (fun i => raw A i j.val) m)
    (s k : ℕ) (he : s+k ≤ m) (ht : checkTile p base m col W s k)
    (r i : Fin m) (hs : s ≤ r.val) (hk : r.val < s+k) :
    (∑ j : Fin m, raw A i.val j.val * basisWeight p base W[j.val]! r.val) % p =
    if i.val = r.val then 1 else 0 := by
  let f (u v : ℕ) := ∑ j : Fin m, raw A v j.val * basisWeight p base W[j.val]! (s+u)
  have hf (u v : ℕ) (_ : v < m) : f u v < radix := by
    calc
      _ ≤ ∑ _ : Fin m, 65025 * 255 := by
        apply Finset.sum_le_sum
        intro j _
        have hz : basisWeight p base W[j.val]! (s+u) ≤ 255 :=
          Nat.le_of_lt_succ ((Nat.mod_lt _ (NeZero.pos p)).trans hp)
        exact Nat.mul_le_mul (hA _ _) hz
      _ < _ := by simp [radix]; omega
  have hwide : wideProduct p base m s k col W m =
      radixPack (radix^m) (fun u => radixPack radix (f u) m) k := by
    rw [wide_sum]
    apply radixPack_congr
    intro j _
    exact column_sum A col _ hc
  have hr : r.val - s < k := by omega
  have hsr : s+(r.val-s) = r.val := by omega
  have hA' (u : ℕ) (_ : u < k) :
      residueWord p m (digit (radix^m) (wideProduct p base m s k col W m) u) < 256^m := by
    rw [residueWord_eq]
    exact pack_lt (by decide) _ (fun i _ => (Nat.mod_lt _ (NeZero.pos p)).trans hp)
  have hB (u : ℕ) (hu : u < k) : 256^(s+u) < 256^m :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  unfold checkTile at ht
  rw [residueTile_eq] at ht
  have e := congrArg (fun w : ℕ => w / (256^m)^(r.val-s) % 256^m) ht
  rw [digit_read (pow_pos (by decide) _) _ hA' hr,
    digit_read (pow_pos (by decide) _) _ hB hr] at e
  rw [hwide, hsr] at e
  have hinner : ∀ u < k, radixPack radix (f u) m < radix^m :=
    fun u _ => pack_lt (by decide) _ (hf u)
  unfold digit at e
  rw [digit_read (pow_pos (by decide) _) _ hinner hr, residueWord_eq, ← pack_unit r] at e
  have e' := congrArg (fun w : ℕ => w / 256^i.val % 256) e
  have hC (v : ℕ) (_ : v < m) : digit radix (radixPack radix (f (r.val-s)) m) v % p < 256 :=
    (Nat.mod_lt _ (NeZero.pos p)).trans hp
  have hD (v : ℕ) (_ : v < m) : (if v = r.val then 1 else 0) < 256 := by
    split <;> decide
  change radixPack 256 (fun v => digit radix (radixPack radix (f (r.val-s)) m) v % p) m /
      256^i.val % 256 =
    radixPack 256 (fun v => if v = r.val then 1 else 0) m / 256^i.val % 256 at e'
  rw [digit_read (by decide) _ hC i.isLt, digit_read (by decide) _ hD i.isLt] at e'
  unfold digit at e'
  rw [digit_read (by decide) _ (hf (r.val-s)) i.isLt] at e'
  simpa only [f, hsr] using e'

theorem verify {m p : ℕ} [NeZero m] [Fact (Nat.Prime p)]
    (A : Matrix (Fin m) (Fin m) ℕ) (hm : m < 256) (hp : p < 256)
    (hA : ∀ i j, A i j ≤ 65025) (base : ℕ)
    (col : ℕ → ℕ) (W : Array ℕ)
    (hc : ∀ j : Fin m, col j.val = radixPack radix (fun i => raw A i j.val) m)
    (hb : ∀ r : Fin m, ∃ s k, s ≤ r.val ∧ r.val < s+k ∧ s+k ≤ m ∧
      checkTile p base m col W s k) :
    Function.Surjective (A.map (Nat.castRingHom ℂ)).mulVec := by
  let AI := A.map (Nat.castRingHom ℤ)
  have H (r i : Fin m) :
      (AI.map (fun z : ℤ => (z : ZMod p))).mulVec
          (fun j => (basisWeight p base W[j.val]! r.val : ZMod p)) i =
            if i = r then 1 else 0 := by
    obtain ⟨s,k,hs,hk,he,ht⟩ := hb r
    have eq := tile_correct A hm hp hA base col W hc s k he ht r i hs hk
    have hz := congrArg (fun v : ℕ => (v : ZMod p)) eq
    have hi (i : Fin m) : Fin.ofNat m i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [Matrix.mulVec, dotProduct, AI, Matrix.map_apply, Nat.coe_castRingHom,
      Int.cast_natCast, ZMod.natCast_mod, raw, hi, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Fin.ext_iff] using hz
  have H' := complexLift AI (fun r j => (basisWeight p base W[j.val]! r.val : ZMod p)) H
  have E : (AI.map (fun z : ℤ => (z : ℂ))) = A.map (Nat.castRingHom ℂ) := by
    ext i j
    simp [AI, Matrix.map_apply]
  rwa [E] at H'

private def getCol [NeZero a] [NeZero b] [NeZero c] [NeZero (n*(a+(b+c)))]
    (F : Mask n) (D S : Array ℕ) (j : ℕ) : ℕ :=
  colWord F (data D) (pick (a := a) (b := b) (c := c) S j)

theorem leaf [NeZero a] [NeZero b] [NeZero c] [NeZero (a*(b*c))]
    [NeZero (n*(a+(b+c)))] (F : Mask n) (D S W : Array ℕ)
    (p base : ℕ) [Fact (Nat.Prime p)] (hm : a*(b*c) < 256) (hp : p < 256)
    (h : ∀ i : Fin (a*(b*c)), ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ a*(b*c) ∧
      checkTile p base (a*(b*c)) (getCol (a := a) (b := b) (c := c) F D S) W s k) :
    Good a b c F := by
  classical
  let P : Vars a b c n → ℕ := data D
  let J (i : Fin (a*(b*c))) : Vars a b c n := pick S i.val
  let A : Matrix (Fin (a*(b*c))) (Fin (a*(b*c))) ℕ :=
    (mat F P).submatrix rowIndex.symm J
  have bound (v : Vars a b c n) : P v ≤ 255 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hA (i j) : A i j ≤ 65025 := by
    change mat F P (rowIndex.symm i) (J j) ≤ 65025
    rcases (rowIndex.symm i : Rows a b c) with ⟨u,v,w⟩
    rcases J j with ⟨t,l⟩
    rcases l with l|l|l
    all_goals
      simp only [mat]
      split
      · exact Nat.mul_le_mul (bound _) (bound _)
      · exact Nat.zero_le _
  let f := Nat.castRingHom ℂ
  have surj : Function.Surjective (A.map f).mulVec :=
    verify A hm hp hA base (getCol (a := a) (b := b) (c := c) F D S) W
      (fun j => by
        have hj : Fin.ofNat (a*(b*c)) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        simp only [getCol, colWord_eq, raw, A, Matrix.submatrix_apply, hj, J, P]) h
  refine ⟨f ∘ P, ?_⟩
  intro T
  obtain ⟨v,hv⟩ := surj (T ∘ rowIndex.symm)
  refine ⟨fun t => ∑ j, if J j = t then v j else 0, ?_⟩
  funext r
  rw [← mat_action, ← map_mat]
  have he : (A.map f).mulVec v (rowIndex r) = T r := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hv (rowIndex r)
  rw [← he]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero, A,
    Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finset.sum_ite_eq]

end Certificate

private def bitFlag {n : ℕ} (s : ℕ) (t : Fin n) : Bool := s.testBit t.val

private def bitMask {n : ℕ} (u v w : ℕ) : Mask n := fun t =>
  (bitFlag u t, bitFlag v t, bitFlag w t)

theorem maskEq90 {F G : Mask 90}
    (hl : ∀ i : Fin 45, F (Fin.castAdd 45 i) = G (Fin.castAdd 45 i))
    (hr : ∀ i : Fin 45, F (Fin.natAdd 45 i) = G (Fin.natAdd 45 i)) : F = G := by
  funext t
  exact Fin.addCases (m := 45) (n := 45) (motive := fun t => F t = G t) hl hr t

theorem rangeCheck {m : ℕ} {P : ℕ → Prop} (j : Fin m) {s k : ℕ}
    (h : ∀ i : Fin k, P (s+i.val)) (hs : s ≤ j.val) (hk : j.val < s+k) : P j.val := by
  have e : s+(j.val-s) = j.val := by omega
  simpa only [e] using h ⟨j.val-s, by omega⟩

end OMA.HalfTangentWitness
open private TangentGrid.Row TangentGrid.Col TangentGrid.Layout.row TangentGrid.Layout.col TangentGrid.Layout.restrict
  TangentGrid.Layout.block TangentGrid.Layout.BlockRow TangentGrid.Layout.BlockCol
  TangentGrid.tangent halfLayout
  from OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1

namespace OMA.HalfTangentWitness

open Finset Matrix

private def rootMask : Mask 90 := fun t => (decide (t.val < 45), true, decide (t.val < 45))

private def home : TangentGrid.Row 1 2 1 := (0,0,0)

private def trim (j : Fin 28) : Fin 14 := Fin.ofNat 14 j.val

private def trimVar (v : TangentGrid.Col 7 28 28 90) : Vars 7 14 28 90 :=
  (v.1, v.2.map id (Sum.map trim id))

private def band (j : Fin 28) : Fin 2 := if j.val < 14 then 0 else 1

private theorem yHome (j : Fin 28) : band j = 0 ↔ j.val < 14 := by
  change (if j.val < 14 then (0 : Fin 2) else 1) = 0 ↔ j.val < 14
  split <;> simp_all

private theorem trim_inverse (j : Fin 28) (hj : j.val < 14) :
    Fin.castAdd 14 (trim j) = j :=
  Fin.ext (Nat.mod_eq_of_lt hj)

private theorem row_of_small (r : Rows 7 14 28) :
    TangentGrid.Layout.row halfLayout (r.1, Fin.castAdd 14 r.2.1, r.2.2) = home := by
  have hj : band (Fin.castAdd 14 r.2.1) = 0 := (yHome _).2 r.2.1.isLt
  change (0, band (Fin.castAdd 14 r.2.1), 0) = (0,0,0)
  rw [hj]

private theorem colX (t : Fin 90) (i : Fin 7) :
    (TangentGrid.Layout.col halfLayout (t, .inl i) = home) ↔ t.val < 45 := by
  change (0, if t.val < 45 then (0 : Fin 2) else 1, 0) = (0,0,0) ↔ t.val < 45
  split <;> simp_all

private theorem colY (t : Fin 90) (j : Fin 28) :
    (TangentGrid.Layout.col halfLayout (t, .inr (.inl j)) = home) ↔ j.val < 14 := by
  change (0, band j, 0) = (0,0,0) ↔ j.val < 14
  simp [yHome]

private theorem colZ (t : Fin 90) (k : Fin 28) :
    (TangentGrid.Layout.col halfLayout (t, .inr (.inr k)) = home) ↔ t.val < 45 := by
  change (0, if t.val < 45 then (0 : Fin 2) else 1, 0) = (0,0,0) ↔ t.val < 45
  split <;> simp_all

private theorem keepX (p : TangentGrid.Col 7 28 28 90 → ℂ) (t : Fin 90) (i : Fin 7) :
    TangentGrid.Layout.restrict halfLayout p (t,.inl i) = p (t,.inl i) := by
  exact if_pos rfl

private theorem keepZ (p : TangentGrid.Col 7 28 28 90 → ℂ) (t : Fin 90) (k : Fin 28) :
    TangentGrid.Layout.restrict halfLayout p (t,.inr (.inr k)) = p (t,.inr (.inr k)) := by
  exact if_pos rfl

private theorem keepY (p : TangentGrid.Col 7 28 28 90 → ℂ) (t : Fin 90) (j : Fin 28)
    (ht : t.val < 45) (hj : j.val < 14) :
    TangentGrid.Layout.restrict halfLayout p (t,.inr (.inl j)) = p (t,.inr (.inl j)) := by
  apply if_pos
  change (0, band j, 0) = (0, if t.val < 45 then (0 : Fin 2) else 1, 0)
  rw [(yHome _).2 hj, if_pos ht]

theorem toGoal (h : Good 7 14 28 rootMask) : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H3 := by
  obtain ⟨p,hp⟩ := h
  let P : TangentGrid.Col 7 28 28 90 → ℂ := p ∘ trimVar
  change ∃ P, Function.Surjective (TangentGrid.Layout.block halfLayout home P).mulVec
  refine ⟨P,?_⟩
  intro T
  let U (r : Rows 7 14 28) := T ⟨(r.1, Fin.castAdd 14 r.2.1, r.2.2), row_of_small r⟩
  obtain ⟨q,hq⟩ := hp U
  refine ⟨fun v => q (trimVar v.val), ?_⟩
  funext ⟨⟨i,j,k⟩, hrow⟩
  have hj' : band j = 0 := congrArg (fun p : TangentGrid.Row 1 2 1 => p.2.1) hrow
  have hj := (yHome _).mp hj'
  have hcoord : action rootMask p q (i, trim j, k) = T ⟨(i,j,k),hrow⟩ := by
    simpa only [U, trim_inverse j hj] using congrFun hq (i, trim j, k)
  rw [← hcoord]
  let f (v : TangentGrid.Col 7 28 28 90) :=
    TangentGrid.tangent (TangentGrid.Layout.restrict halfLayout P) (i,j,k) v * q (trimVar v)
  change (∑ v : TangentGrid.Layout.BlockCol halfLayout home, f v.val) = _
  have hs : (∑ v : TangentGrid.Layout.BlockCol halfLayout home, f v.val) =
      ∑ v, if TangentGrid.Layout.col halfLayout v = home then f v else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) _).symm
  have hx (t : Fin 90) (l : Fin 7) :
      (if TangentGrid.Layout.col halfLayout (t,.inl l) = home then f (t,.inl l) else 0) =
      if i = l then (if t.val < 45 then x q t i * (y p t (trim j) * z p t k) else 0) else 0 := by
    by_cases ht : t.val < 45
    · by_cases hi : i = l
      · subst l
        simp [colX, ht, f, TangentGrid.tangent, P, trimVar, keepY _ _ _ ht hj, keepZ,
          x, y, z, mul_comm]
      · simp [hi, colX, ht, f, TangentGrid.tangent]
    · simp [colX, ht]
  have hz (t : Fin 90) (l : Fin 28) :
      (if TangentGrid.Layout.col halfLayout (t,.inr (.inr l)) = home then f (t,.inr (.inr l)) else 0) =
      if k = l then (if t.val < 45 then z q t k * (x p t i * y p t (trim j)) else 0) else 0 := by
    by_cases ht : t.val < 45
    · by_cases hk : k = l
      · subst l
        simp [colZ, ht, f, TangentGrid.tangent, P, trimVar, keepY _ _ _ ht hj, keepX,
          x, y, z, mul_comm]
      · simp [hk, colZ, ht, f, TangentGrid.tangent]
    · simp [colZ, ht]
  have hy (t : Fin 90) (l : Fin 28) :
      (if TangentGrid.Layout.col halfLayout (t,.inr (.inl l)) = home then f (t,.inr (.inl l)) else 0) =
      if j = l then y q t (trim j) * (x p t i * z p t k) else 0 := by
    by_cases he : j = l
    · subst l
      simp [colY, hj, f, TangentGrid.tangent, P, trimVar, keepX, keepZ, x, y, z, mul_comm]
    · simp [he, colY, f, TangentGrid.tangent]
  rw [hs]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, hx, hy, hz, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, action, rootMask, decide_eq_true_eq, add_assoc]

end OMA.HalfTangentWitness

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1
open OMA.HalfTangentWitness

def H1 : Prop := Good 3 14 14 (bitMask 0x1ffffe0007ff 0x2000000007ff 0x1ffffff : Mask 90)
def H2 : Prop := Good 3 14 14 (bitMask 0x1fff800 0xc00001fff800 0x1ffffff : Mask 90)
def H3 : Prop := Good 4 14 14 (bitMask 0x1ffffe0007ff 0x3ff1ffffe000000 0x1ffffe000000 : Mask 90)
def H4 : Prop := Good 4 14 14 (bitMask 0x1fff800 0x3fffffffc00000000000000 0x1ffffe000000 : Mask 90)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  have case3 : Good 3 14 14 (bitMask 0x1ffffe0007ff 0x2000000007ff 0x1ffffff : Mask 90) := h1
  have case18 : Good 3 14 14 (bitMask 0x1fff800 0xc00001fff800 0x1ffffff : Mask 90) := h2
  have case34 : Good 4 14 14 (bitMask 0x1ffffe0007ff 0x3ff1ffffe000000 0x1ffffe000000 : Mask 90) := h3
  have case55 : Good 4 14 14 (bitMask 0x1fff800 0x3fffffffc00000000000000 0x1ffffe000000 : Mask 90) := h4
  have case2 : Good 3 14 28 (bitMask 0x1fffffffffff 0xe00001ffffff 0x1ffffff : Mask 90) := by
    apply unrotate
    apply unrotate
    refine split (a := 14) (d := 14) (bitMask 0x1ffffff 0x1fffffffffff 0xe00001ffffff : Mask 90) (bitFlag 0x3ffffffffffc00001fff800) ?_ ?_
    · rw [show sideMask (bitMask 0x1ffffff 0x1fffffffffff 0xe00001ffffff : Mask 90) (bitFlag 0x3ffffffffffc00001fff800) false = bitMask 0x1ffffff 0x1ffffe0007ff 0x2000000007ff from
        maskEq90 (by decide +kernel) (by decide +kernel)]
      exact unrotate _ (case3)
    · rw [show sideMask (bitMask 0x1ffffff 0x1fffffffffff 0xe00001ffffff : Mask 90) (bitFlag 0x3ffffffffffc00001fff800) true = bitMask 0x1ffffff 0x1fff800 0xc00001fff800 from
        maskEq90 (by decide +kernel) (by decide +kernel)]
      exact unrotate _ (case18)
  have case33 : Good 4 14 28 (bitMask 0x1fffffffffff 0x3ffffffffff1ffffe000000 0x1ffffe000000 : Mask 90) := by
    apply unrotate
    apply unrotate
    refine split (a := 14) (d := 14) (bitMask 0x1ffffe000000 0x1fffffffffff 0x3ffffffffff1ffffe000000 : Mask 90) (bitFlag 0x3fffffffc00e00001fff800) ?_ ?_
    · rw [show sideMask (bitMask 0x1ffffe000000 0x1fffffffffff 0x3ffffffffff1ffffe000000 : Mask 90) (bitFlag 0x3fffffffc00e00001fff800) false = bitMask 0x1ffffe000000 0x1ffffe0007ff 0x3ff1ffffe000000 from
        maskEq90 (by decide +kernel) (by decide +kernel)]
      exact unrotate _ (case34)
    · rw [show sideMask (bitMask 0x1ffffe000000 0x1fffffffffff 0x3ffffffffff1ffffe000000 : Mask 90) (bitFlag 0x3fffffffc00e00001fff800) true = bitMask 0x1ffffe000000 0x1fff800 0x3fffffffc00000000000000 from
        maskEq90 (by decide +kernel) (by decide +kernel)]
      exact unrotate _ (case55)
  have case1 : Good 7 14 28 (bitMask 0x1fffffffffff 0x3ffffffffffffffffffffff 0x1fffffffffff : Mask 90) := by
    refine split (a := 3) (d := 4) (bitMask 0x1fffffffffff 0x3ffffffffffffffffffffff 0x1fffffffffff : Mask 90) (bitFlag 0x3ffffffffff1ffffe000000) ?_ ?_
    · rw [show sideMask (bitMask 0x1fffffffffff 0x3ffffffffffffffffffffff 0x1fffffffffff : Mask 90) (bitFlag 0x3ffffffffff1ffffe000000) false = bitMask 0x1fffffffffff 0xe00001ffffff 0x1ffffff from
        maskEq90 (by decide +kernel) (by decide +kernel)]
      exact case2
    · rw [show sideMask (bitMask 0x1fffffffffff 0x3ffffffffffffffffffffff 0x1fffffffffff : Mask 90) (bitFlag 0x3ffffffffff1ffffe000000) true = bitMask 0x1fffffffffff 0x3ffffffffff1ffffe000000 0x1ffffe000000 from
        maskEq90 (by decide +kernel) (by decide +kernel)]
      exact case33
  apply toGoal
  rw [show rootMask = (bitMask 0x1fffffffffff 0x3ffffffffffffffffffffff 0x1fffffffffff : Mask 90) from
    maskEq90 (by decide +kernel) (by decide +kernel)]
  exact case1
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1
