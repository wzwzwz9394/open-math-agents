import OMAStatements.S_mo_371360
import Mathlib

namespace OMA.P371360

open OMA.S_mo_371360 ContinuousMap unitInterval

section Basic

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma fu {ξ η : Bdl X} (a : BIso ξ η) (x : X) : η.e x * a.u x = a.u x := by
  rw [← a.uv, Matrix.mul_assoc, a.vu, a.ue]

lemma biso_ext {ξ η : Bdl X} {a b : BIso ξ η} (h : ∀ x, a.u x = b.u x) : a = b := by
  have : a.v = b.v := funext fun x => by
    rw [← a.ve, ← b.uv, ← h, ← Matrix.mul_assoc, a.vu, ← b.vu, Matrix.mul_assoc, b.uv, b.ve]
  cases a; cases b; cases funext h; cases this; rfl

def refl (ξ : Bdl X) : BIso ξ ξ := ⟨ξ.e, ξ.e, ξ.cont, ξ.cont, ξ.idem, ξ.idem, ξ.idem, ξ.idem⟩

def symm {ξ η : Bdl X} (a : BIso ξ η) : BIso η ξ := ⟨a.v, a.u, a.cv, a.cu, a.uv, a.vu, a.ve, a.ue⟩

lemma trans_assoc {ξ η ζ ω : Bdl X} (a : BIso ξ η) (b : BIso η ζ) (c : BIso ζ ω) :
    (a.trans b).trans c = a.trans (b.trans c) :=
  biso_ext fun x => (Matrix.mul_assoc _ _ _).symm

lemma trans_symm {ξ η : Bdl X} (a : BIso ξ η) : a.trans (symm a) = refl ξ := biso_ext a.vu
lemma symm_trans {ξ η : Bdl X} (a : BIso ξ η) : (symm a).trans a = refl η := biso_ext a.uv
lemma refl_trans {ξ η : Bdl X} (a : BIso ξ η) : (refl ξ).trans a = a := biso_ext a.ue
lemma trans_refl {ξ η : Bdl X} (a : BIso ξ η) : a.trans (refl η) = a := biso_ext (fu a)

lemma hsymm {ξ η : Bdl X} {a b : BIso ξ η} (h : a.Homotopic b) : b.Homotopic a := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  refine ⟨fun t => h (σ t), ?_, ?_, by simpa using h1, by simpa using h0⟩
  · exact c1.comp (f := fun q : I × X => (σ q.1, q.2)) (by fun_prop)
  · exact c2.comp (f := fun q : I × X => (σ q.1, q.2)) (by fun_prop)

/-- transitivity, through the pointwise product `h t ∘ b⁻¹ ∘ k t` of the two homotopies -/
lemma htrans {ξ η : Bdl X} {a b c : BIso ξ η} (h : a.Homotopic b) (h' : b.Homotopic c) :
    a.Homotopic c := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  obtain ⟨k, d1, d2, k0, k1⟩ := h'
  refine ⟨fun t => (h t).trans ((symm b).trans (k t)),
    (d1.matrix_mul (b.cv.comp continuous_snd)).matrix_mul c1,
    c2.matrix_mul ((b.cu.comp continuous_snd).matrix_mul d2), ?_, ?_⟩
  · simp only [h0, k0, symm_trans, trans_refl]
  · simp only [h1, k1, ← trans_assoc, trans_symm, refl_trans]

lemma hcomp {ξ η ζ ω : Bdl X} (a : BIso ξ η) {b b' : BIso η ζ} (h : b.Homotopic b') (c : BIso ζ ω) :
    ((a.trans b).trans c).Homotopic ((a.trans b').trans c) := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  refine ⟨fun t => (a.trans (h t)).trans c, ?_, ?_, by simp only [h0], by simp only [h1]⟩
  · exact (c.cu.comp continuous_snd).matrix_mul (c1.matrix_mul (a.cu.comp continuous_snd))
  · exact ((a.cv.comp continuous_snd).matrix_mul c2).matrix_mul (c.cv.comp continuous_snd)

lemma hpull {ξ η : Bdl Y} {a b : BIso ξ η} (h : a.Homotopic b) (f : C(X, Y)) :
    (a.pull f).Homotopic (b.pull f) := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  refine ⟨fun t => (h t).pull f, ?_, ?_, by simp only [h0], by simp only [h1]⟩
  · exact c1.comp (f := fun q : I × X => (q.1, f q.2)) (by fun_prop)
  · exact c2.comp (f := fun q : I × X => (q.1, f q.2)) (by fun_prop)

end Basic

section Homotopy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- homotopy invariance of bundles over a compact space: nearby idempotents are conjugate -/
lemma ends [CompactSpace X] {n : ℕ} (e : I × X → Matrix (Fin n) (Fin n) ℝ) (he : Continuous e)
    (hi : ∀ q, e q * e q = e q) (s t : I) : Nonempty (BIso (X := X)
      ⟨n, fun x => e (s, x), he.comp (by fun_prop), fun x => hi _⟩
      ⟨n, fun x => e (t, x), he.comp (by fun_prop), fun x => hi _⟩) := by
  refine PreconnectedSpace.induction₂' (fun s t : I => Nonempty (BIso (X := X)
      ⟨n, fun x => e (s, x), he.comp (by fun_prop), fun x => hi _⟩
      ⟨n, fun x => e (t, x), he.comp (by fun_prop), fun x => hi _⟩))
    (fun s => ?_) ⟨fun _ _ _ ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩ s t
  let w : I × X → Matrix (Fin n) (Fin n) ℝ := fun q =>
    e q * e (s, q.2) + (1 - e q) * (1 - e (s, q.2))
  have h1 : Continuous fun q : I × X => e (s, q.2) := he.comp (by fun_prop)
  have cw : Continuous w :=
    (he.matrix_mul h1).add ((continuous_const.sub he).matrix_mul (continuous_const.sub h1))
  have hw0 : ∀ x, w (s, x) = 1 := fun x => by
    simp only [w, sub_mul, mul_sub, hi, one_mul, mul_one]
    abel
  have hev : ∀ᶠ t in nhds s, ∀ x ∈ (Set.univ : Set X), (w (t, x)).det ≠ 0 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      cw.matrix_det.continuousAt.eventually_ne (by rw [hw0]; simp)
  filter_upwards [hev] with t ht
  have cwt : Continuous fun x => w (t, x) := cw.comp (by fun_prop)
  let J : X → Matrix (Fin n) (Fin n) ℝ := fun x => ((w (t, x)).det)⁻¹ • (w (t, x)).adjugate
  have cJ : Continuous J := (cwt.matrix_det.inv₀ fun x => ht x trivial).smul cwt.matrix_adjugate
  have wJ : ∀ x, w (t, x) * J x = 1 := fun x => by
    simp only [J, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (ht x trivial),
      one_smul]
  have Jw : ∀ x, J x * w (t, x) = 1 := fun x => by
    simp only [J, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (ht x trivial),
      one_smul]
  have comm : ∀ x, w (t, x) * e (s, x) = e (t, x) * w (t, x) := fun x => by
    simp only [w, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc, hi]
    simp only [← Matrix.mul_assoc, hi]
    abel
  refine ⟨⟨?a⟩, ⟨symm ?a⟩⟩
  refine ⟨fun x => w (t, x) * e (s, x), fun x => J x * e (t, x), cwt.matrix_mul (he.comp (by fun_prop)),
    cJ.matrix_mul (he.comp (by fun_prop)), fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    dsimp only
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e (t, x)), ← comm, Matrix.mul_assoc (w (t, x)), hi,
      ← Matrix.mul_assoc, Jw, one_mul]
  · rw [comm, Matrix.mul_assoc, ← Matrix.mul_assoc (w (t, x)), wJ, one_mul, hi]
  all_goals rw [Matrix.mul_assoc, hi]

/-- transport along a homotopy, with its naturality -/
lemma transport [CompactSpace X] {f g : C(X, Y)} (H : f.Homotopy g) (ξ : Bdl Y) :
    ∃ (u v : I × X → Matrix (Fin ξ.n) (Fin ξ.n) ℝ), Continuous u ∧ Continuous v ∧
      (∀ q, v q * u q = ξ.e (f q.2)) ∧ (∀ q, u q * v q = ξ.e (H q)) ∧
      (∀ q, u q * ξ.e (f q.2) = u q) ∧ (∀ q, v q * ξ.e (H q) = v q) ∧
      (∀ x, u (0, x) = ξ.e (f x)) := by
  let E : I × (I × X) → Matrix (Fin ξ.n) (Fin ξ.n) ℝ := fun q => ξ.e (H (q.1 * q.2.1, q.2.2))
  obtain ⟨Q⟩ := ends E (ξ.cont.comp (H.continuous.comp (by fun_prop))) (fun q => ξ.idem _) 0 1
  have e0 : ∀ q : I × X, E (0, q) = ξ.e (f q.2) := fun q => by simp only [E, zero_mul, H.apply_zero]
  have e1 : ∀ q : I × X, E (1, q) = ξ.e (H q) := fun q => by simp only [E, one_mul]
  have h1 : ∀ q, Q.v q * Q.u q = ξ.e (f q.2) := fun q => (Q.vu q).trans (e0 q)
  have h2 : ∀ q, Q.u q * Q.v q = ξ.e (H q) := fun q => (Q.uv q).trans (e1 q)
  have h4 : ∀ q, Q.v q * ξ.e (H q) = Q.v q := fun q => by rw [← e1 q]; exact Q.ve q
  have h5 : ∀ x, ξ.e (H (0, x)) = ξ.e (f x) := fun x => by rw [H.apply_zero]
  have h6 : ∀ q, ξ.e (f q.2) * Q.v q = Q.v q := fun q => by
    rw [← h1, Matrix.mul_assoc, h2, h4]
  refine ⟨fun q => Q.u q * Q.v (0, q.2), fun q => Q.u (0, q.2) * Q.v q,
    Q.cu.matrix_mul (Q.cv.comp (by fun_prop)), (Q.cu.comp (by fun_prop)).matrix_mul Q.cv,
    fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun x => ?_⟩ <;> dsimp only
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.v q), h1, h6 (0, q.2), h2, h5]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.v (0, q.2)), h1, h6 q, h2]
  · rw [Matrix.mul_assoc, ← h5, h4]
  · rw [Matrix.mul_assoc, h4]
  · rw [h2, h5]

lemma natural [CompactSpace X] {f : C(X, Y)} {g : C(Y, X)} (H : (g.comp f).Homotopic (.id X)) :
    ∃ T : ∀ ξ : Bdl X, BIso ((ξ.pull g).pull f) ξ, ∀ (ξ ξ' : Bdl X) (φ : BIso ξ ξ'),
      ((φ.pull g).pull f).Homotopic (((T ξ).trans φ).trans (symm (T ξ'))) := by
  obtain ⟨H⟩ := H
  choose u v cu cv vu uv ue ve u0 using fun ξ : Bdl X => transport H ξ
  have H1 : ∀ x, H (1, x) = x := H.apply_one
  have H0 : ∀ x, H (0, x) = (g.comp f) x := H.apply_zero
  have c1 : Continuous fun x : X => ((1 : I), x) := by fun_prop
  let T : ∀ ξ : Bdl X, BIso ((ξ.pull g).pull f) ξ := fun ξ =>
    ⟨fun x => u ξ (1, x), fun x => v ξ (1, x), (cu ξ).comp c1, (cv ξ).comp c1, fun x => vu ξ (1, x),
      fun x => (uv ξ (1, x)).trans (by rw [H1]), fun x => ue ξ (1, x),
      fun x => by have := ve ξ (1, x); rw [H1] at this; exact this⟩
  refine ⟨T, fun ξ ξ' φ => ?_⟩
  -- the bundle isomorphism over the level `t`
  let P : ∀ (ξ : Bdl X) (t : I), BIso ((ξ.pull g).pull f) (ξ.pull (H.toContinuousMap.comp
      ((ContinuousMap.const X t).prodMk (ContinuousMap.id X)))) := fun ξ t =>
    ⟨fun x => u ξ (t, x), fun x => v ξ (t, x), (cu ξ).comp (by fun_prop), (cv ξ).comp (by fun_prop),
      fun x => vu ξ (t, x), fun x => uv ξ (t, x), fun x => ue ξ (t, x), fun x => ve ξ (t, x)⟩
  refine ⟨fun t => ((P ξ t).trans (φ.pull _)).trans (symm (P ξ' t)),
    (cv ξ').matrix_mul ((φ.cu.comp H.continuous).matrix_mul (cu ξ)),
    ((cv ξ).matrix_mul (φ.cv.comp H.continuous)).matrix_mul (cu ξ'), biso_ext fun x => ?_,
    biso_ext fun x => congrArg (fun y => v ξ' (1, x) * (φ.u y * u ξ (1, x))) (H1 x)⟩
  change v ξ' (0, x) * (φ.u (H (0, x)) * u ξ (0, x)) = φ.u ((g.comp f) x)
  rw [show v ξ' (0, x) = ξ'.e ((g.comp f) x) by rw [← ve ξ' (0, x), H0, ← u0, vu, u0], u0, H0, φ.ue,
    fu]

/-- pulling back along a homotopy equivalence is full, up to homotopy -/
lemma full [CompactSpace X] [CompactSpace Y] {f : C(X, Y)} (hf : IsHEquiv f) (ξ ξ' : Bdl Y)
    (θ : BIso (ξ.pull f) (ξ'.pull f)) : ∃ φ : BIso ξ ξ', (φ.pull f).Homotopic θ := by
  obtain ⟨E, rfl⟩ := hf
  obtain ⟨A, hA⟩ := natural E.right_inv
  obtain ⟨B, hB⟩ := natural E.left_inv
  let φ : BIso ξ ξ' := ((symm (A ξ)).trans (θ.pull E.invFun)).trans (A ξ')
  have h1 := hA ξ ξ' φ
  rw [show ((A ξ).trans φ).trans (symm (A ξ')) = θ.pull E.invFun by
    simp only [φ]
    rw [trans_assoc, trans_assoc, trans_symm, trans_refl, ← trans_assoc, trans_symm, refl_trans]] at h1
  have h2 : ∀ ψ : BIso (ξ.pull E.toFun) (ξ'.pull E.toFun),
      ψ.Homotopic (((symm (B _)).trans ((ψ.pull E.invFun).pull E.toFun)).trans (B _)) := fun ψ => by
    have h := hcomp (symm (B _)) (hB _ _ ψ) (B _)
    rw [show ((symm (B _)).trans (((B _).trans ψ).trans (symm (B _)))).trans (B _) = ψ by
      rw [trans_assoc, trans_assoc, symm_trans, trans_refl, ← trans_assoc, symm_trans, refl_trans]] at h
    exact hsymm h
  exact ⟨φ, htrans (h2 _) (htrans (hcomp _ (hpull h1 _) _) (hsymm (h2 _)))⟩

lemma essSurj [CompactSpace X] {f : C(X, Y)} (hf : IsHEquiv f) (ν : Bdl X) :
    ∃ ξ : Bdl Y, Nonempty (BIso (ξ.pull f) ν) := by
  obtain ⟨E, rfl⟩ := hf
  exact ⟨ν.pull E.invFun, ⟨(natural E.left_inv).choose ν⟩⟩

lemma unique_data [CompactSpace X] [CompactSpace Y] {f : C(X, Y)} (hf : IsHEquiv f) {ν : Bdl X}
    (ξ ξ' : Bdl Y) (b : BIso (ξ.pull f) ν) (b' : BIso (ξ'.pull f) ν) :
    ∃ φ : BIso ξ ξ', BIso.Homotopic ((φ.pull f).trans b') b := by
  obtain ⟨φ, hφ⟩ := full hf ξ ξ' (b.trans (symm b'))
  exact ⟨φ, by simpa only [refl_trans, trans_assoc, symm_trans, trans_refl] using hcomp (refl _) hφ b'⟩

lemma two_of_three {Z : Type} [TopologicalSpace Z] {i : C(X, Z)} {p : C(Z, Y)} (hi : IsHEquiv i)
    (h : IsHEquiv (p.comp i)) : IsHEquiv p := by
  obtain ⟨E, rfl⟩ := hi
  obtain ⟨F, hF⟩ := h
  have r := F.right_inv
  have l := F.left_inv
  rw [hF] at r l
  refine ⟨⟨p, E.toFun.comp F.invFun, ?_, r⟩, rfl⟩
  exact (((Homotopic.refl ((E.toFun.comp F.invFun).comp p)).comp E.right_inv).symm.trans
    ((Homotopic.refl E.toFun).comp (l.comp (Homotopic.refl E.invFun)))).trans E.right_inv

lemma cyl_equiv (N : Mfd) : IsHEquiv (cylinder N).i ∧ IsHEquiv (cylinder N).i' := by
  have key : ∀ t : I, IsHEquiv ((ContinuousMap.id N.X).prodMk (ContinuousMap.const N.X t)) := by
    intro t
    refine ⟨⟨_, ContinuousMap.fst, ?_, ⟨⟨⟨fun q => (q.2.1, Set.Icc.convexComb t q.2.2 q.1), by fun_prop⟩,
      fun _ => by simp, fun _ => by simp⟩⟩⟩, rfl⟩
    exact Homotopic.refl _
  exact ⟨key 0, key 1⟩

/-- h-cobordant homotopy equivalences are normally cobordant, for all choices of bundle data -/
lemma hcob_ncob (𝒞 : ∀ N N' : Mfd, Cob N N' → Prop) (M : Type) [TopologicalSpace M] [CompactSpace M]
    {s s' : Str M} (h : HCob 𝒞 M s s') (ξ ξ' : Bdl M) (b : BIso (ξ.pull s.f) s.N.ν)
    (b' : BIso (ξ'.pull s'.f) s'.N.ν) : NCob 𝒞 M ⟨s.N, s.f, ξ, b⟩ ⟨s'.N, s'.f, ξ', b'⟩ := by
  obtain ⟨c, hc, hi, -, F, hF, hF'⟩ := h
  let p : C(c.W.X, M) := ContinuousMap.fst.comp F
  have hp : IsHEquiv p := two_of_three hi
    ((ContinuousMap.ext fun x => congrArg Prod.fst (hF x) : p.comp c.i = s.f) ▸ s.equiv)
  obtain ⟨ζ, ⟨B⟩⟩ := essSurj hp c.W.ν
  let Ξ : Bdl (M × I) := ζ.pull ContinuousMap.fst
  have key : ∀ (s : Str M) (i : C(s.N.X, c.W.X)) (res : BIso (c.W.ν.pull i) s.N.ν) (t : I)
      (hF : ∀ x, F (i x) = level M t (s.f x)) (ξ : Bdl M) (b : BIso (ξ.pull s.f) s.N.ν),
      ∃ φ : BIso ζ ξ, BIso.Homotopic (BIso.trans (BIso.pull (X := s.N.X) (ξ := Ξ.pull F) B i) res)
        (((BIso.ofEq Ξ (F.comp i) ((level M t).comp s.f) hF).trans
          (BIso.pull (ξ := Ξ.pull (level M t)) φ s.f)).trans b) := by
    intro s i res t hF ξ b
    let j : BIso ((ζ.pull p).pull i) (ζ.pull s.f) := BIso.ofEq Ξ (F.comp i) ((level M t).comp s.f) hF
    obtain ⟨φ, hφ⟩ := unique_data s.equiv ζ ξ ((symm j).trans ((B.pull i).trans res)) b
    have := hcomp j hφ (refl _)
    rw [trans_refl, trans_refl, ← trans_assoc, ← trans_assoc, trans_symm, refl_trans] at this
    exact ⟨φ, hsymm this⟩
  obtain ⟨φ, hφ⟩ := key s c.i c.res 0 hF ξ b
  obtain ⟨φ', hφ'⟩ := key s' c.i' c.res' 1 hF' ξ' b'
  exact ⟨c, hc, F, hF, hF', Ξ, B, φ, φ', hφ, hφ'⟩

end Homotopy

end OMA.P371360

open OMA.P371360 OMA.S_mo_371360 in
theorem OMA.solution : type_of% @OMA.S_mo_371360.main := by
  refine ⟨fun N M _ _ _ _ _ _ f ν hf => ⟨essSurj hf ν, unique_data hf⟩, fun 𝒞 h𝒞 M _ _ _ => ?_⟩
  choose ξ b using fun s : Str M => essSurj s.equiv s.N.ν
  exact ⟨Quot.lift (fun s => Quot.mk _ ⟨s.N, s.f, ξ s, (b s).some⟩) fun s s' h =>
      Quot.sound (hcob_ncob 𝒞 M h _ _ _ _),
    fun s _ _ => Quot.sound (hcob_ncob 𝒞 M ⟨cylinder s.N, h𝒞 _, (cyl_equiv s.N).1, (cyl_equiv s.N).2,
      s.f.prodMap (ContinuousMap.id _), fun _ => rfl, fun _ => rfl⟩ _ _ _ _),
    fun T hT => funext fun q => Quot.inductionOn q fun s => hT s _ _⟩
