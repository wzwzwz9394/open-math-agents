import OMAReductions.R_low_dimensional_grunewald_ohalloran_conjecture_R1

/- Credit: @bigdegenenergy -/

open OMA.S_low_dimensional_grunewald_ohalloran_conjecture
open Matrix
open scoped BigOperators

namespace QuadraticDegeneration

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev E (n : ℕ) := Module.End ℂ (V n)
private abbrev BL (n : ℕ) := V n →ₗ[ℂ] V n →ₗ[ℂ] V n
private noncomputable def b {n} (c : Law n) : BL n :=
  LinearMap.mk₂ ℂ (br c)
    (by
      intro u v w; funext k
      simp only [br, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro a u v; funext k
      simp only [br, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (by
      intro u v w; funext k
      simp only [br, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro a u v; funext k
      simp only [br, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring)

private abbrev e {n} (i : Fin n) : V n := Pi.single i 1
private def coords {n} (f : BL n) : Law n := fun i j k => f (e i) (e j) k

private theorem coords_b {n} (c : Law n) : coords (b c) = c := by
  classical
  funext i j k
  change br c (e i) (e j) k = _
  simp [br, e, Pi.single_apply, ite_mul, mul_ite]

private theorem b_coords {n} (f : BL n) : b (coords f) = f := by
  classical
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro i
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro j
  simp only [Pi.basisFun_apply]
  change coords (b (coords f)) i j = coords f i j
  rw [coords_b]

private theorem skew {n} (f : BL n) (h : ∀ u, f u u = 0) (u v : V n) :
    f u v = -f v u := by
  have hh := h (u + v)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at hh
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh)

private def proj {n} (x : V n) (l : V n →ₗ[ℂ] ℂ) : E n :=
  LinearMap.id - l.smulRight x

private theorem proj_apply {n} (x : V n) (l : V n →ₗ[ℂ] ℂ) (u : V n) :
    proj x l u = u - l u • x := rfl

private def splitBr {n} (f : BL n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (D : E n) : BL n :=
  LinearMap.mk₂ ℂ (fun u v => f (proj x l u) (proj x l v) + l u • D v - l v • D u)
    (by intros; simp only [map_add, LinearMap.add_apply, add_smul, smul_add]; abel)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sub]; module)
    (by intros; simp only [map_add, LinearMap.add_apply, add_smul, smul_add]; abel)
    (by intros; simp only [map_smul, smul_eq_mul, mul_smul, smul_add, smul_sub]; module)

private theorem split_apply {n} (f : BL n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (D : E n) (u v : V n) :
    splitBr f x l D u v = f (proj x l u) (proj x l v) + l u • D v - l v • D u := rfl

private theorem proj_mem {n} {x : V n} {l : V n →ₗ[ℂ] ℂ} (hx : l x = 1) (u : V n) :
    l (proj x l u) = 0 := by simp [proj_apply, hx]

private theorem proj_fix {n} {x : V n} {l : V n →ₗ[ℂ] ℂ} {u : V n} (hu : l u = 0) :
    proj x l u = u := by simp [proj_apply, hu]

private theorem split_lie {n} (f : BL n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (D : E n)
    (halt : ∀ u, f u u = 0)
    (hj : ∀ u v w, f u (f v w) + f v (f w u) + f w (f u v) = 0)
    (hx : l x = 1) (hf : ∀ u v, l (f u v) = 0)
    (hDx : D x = 0) (hDl : ∀ u, l (D u) = 0)
    (hD : ∀ u v, l u = 0 → l v = 0 → D (f u v) = f (D u) v + f u (D v)) :
    IsLieLaw (coords (splitBr f x l D)) := by
  change (∀ u, b (coords (splitBr f x l D)) u u = 0) ∧ _
  change _ ∧ (∀ u v w, let F := b (coords (splitBr f x l D)); F u (F v w) + F v (F w u) + F w (F u v) = 0)
  rw [b_coords]
  constructor
  · intro u; simp [split_apply, halt]
  · intro u v w
    dsimp only
    let p := proj x l
    have hpD (z : V n) : D (p z) = D z := by simp [p, proj_apply, hDx]
    have hl (a b : V n) : l (splitBr f x l D a b) = 0 := by
      simp [split_apply, hf, hDl]
    have hh (a b : V n) : D (f (p a) (p b)) = f (D a) (p b) + f (p a) (D b) := by
      rw [hD _ _ (proj_mem hx _) (proj_mem hx _), hpD, hpD]
    have he (a b c : V n) : splitBr f x l D a (splitBr f x l D b c) =
        f (p a) (splitBr f x l D b c) + l a • D (splitBr f x l D b c) := by
      rw [split_apply f x l D a, proj_fix (hl b c), hl, zero_smul, sub_zero]
    rw [he, he, he]
    simp only [p] at hh
    simp only [split_apply, map_add, map_sub, map_smul, hh]
    rw [skew f halt (D v) (proj x l w), skew f halt (D w) (proj x l u),
      skew f halt (D u) (proj x l v)]
    linear_combination (norm := module) hj (proj x l u) (proj x l v) (proj x l w)

private noncomputable def expB {n} (B : E n) (s : ℂ) : E n :=
  1 + s • B + (s ^ 2 / 2) • (B * B)

private theorem exp_apply {n} (B : E n) (s : ℂ) (u : V n) :
    expB B s u = u + s • B u + (s ^ 2 / 2) • B (B u) := rfl

private theorem exp_inv {n} (B : E n) (s : ℂ) (h3 : ∀ u, B (B (B u)) = 0) (u : V n) :
    expB B (-s) (expB B s u) = u := by
  simp only [exp_apply, map_add, map_smul, h3, map_zero, smul_zero, add_zero]
  module

private theorem exp_pres {n} (f : BL n) (l : V n →ₗ[ℂ] ℂ) (B : E n) (s : ℂ)
    (hBl : ∀ u, l (B u) = 0) (h3 : ∀ u, B (B (B u)) = 0)
    (hB : ∀ u v, l u = 0 → l v = 0 → B (f u v) = f (B u) v + f u (B v))
    (u v : V n) (hu : l u = 0) (hv : l v = 0) :
    expB B s (f u v) = f (expB B s u) (expB B s v) := by
  have h2 (a b : V n) (ha : l a = 0) (hb : l b = 0) :
      B (B (f a b)) = f (B (B a)) b + (2 : ℂ) • f (B a) (B b) + f a (B (B b)) := by
    rw [hB a b ha hb, map_add, hB _ _ (hBl _) hb, hB _ _ ha (hBl _)]
    module
  have ht : (3 : ℂ) • (f (B (B u)) (B v) + f (B u) (B (B v))) = 0 := by
    calc
      _ = B (B (B (f u v))) := by
        rw [h2 u v hu hv]
        simp only [map_add, map_smul]
        rw [hB _ _ (hBl _) hv, hB _ _ (hBl _) (hBl _), hB _ _ hu (hBl _)]
        simp only [h3, map_zero, LinearMap.zero_apply, zero_add, add_zero]
        module
      _ = 0 := h3 _
  have hmix := (smul_eq_zero.mp ht).resolve_left (by norm_num)
  have he : f (B (B u)) (B (B v)) = 0 := by
    have hh := congrArg (fun w => B w) hmix
    simp only [map_add, map_zero] at hh
    rw [hB _ _ (hBl _) (hBl _), hB _ _ (hBl _) (hBl _)] at hh
    simp only [h3, map_zero, LinearMap.zero_apply, zero_add, add_zero] at hh
    have hh' : (2 : ℂ) • f (B (B u)) (B (B v)) = 0 := by simpa [two_smul] using hh
    exact (smul_eq_zero.mp hh').resolve_left (by norm_num)
  have hm := eq_neg_of_add_eq_zero_left hmix
  simp only [exp_apply]
  rw [h2 u v hu hv, hB u v hu hv]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he, hm, smul_zero, add_zero]
  module

private theorem exp_comm {n} (D B A : E n) (s : ℂ)
    (h : ∀ u, D (B u) - B (D u) = A u)
    (h' : ∀ u, B (A u) = A (B u)) (h3 : ∀ u, B (B (B u)) = 0) (u : V n) :
    expB B s (D u) = D (expB B s u) - s • A (expB B s u) := by
  have hh (v : V n) : D (B v) = A v + B (D v) := by
    rw [← h v]; abel
  have hzero : A (B (B u)) = 0 := by
    have hh3 : (3 : ℂ) • A (B (B u)) = 0 := by
      calc
        _ = D (B (B (B u))) := by
          rw [hh (B (B u)), hh (B u), hh u]
          simp only [map_add, h', h3, add_zero]
          module
        _ = 0 := by rw [h3, map_zero]
    exact (smul_eq_zero.mp hh3).resolve_left (by norm_num)
  simp only [exp_apply, map_add, map_smul, hh, h', hzero, smul_zero, add_zero]
  module

private def transport {n} (g : V n ≃ₗ[ℂ] V n) (f : BL n) : BL n :=
  LinearMap.mk₂ ℂ (fun u v => g (f (g.symm u) (g.symm v)))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

private def linGL {n} (G : Matrix.GeneralLinearGroup (Fin n) ℂ) : V n ≃ₗ[ℂ] V n :=
  (Matrix.GeneralLinearGroup.toLin G).toLinearEquiv

private theorem act_transport {n} (G : Matrix.GeneralLinearGroup (Fin n) ℂ) (d : Law n) :
    act G d = coords (transport (linGL G) (b d)) := by
  have hi : (linGL G).symm = linGL G⁻¹ := by
    simp only [linGL, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
    rfl
  funext i j k
  change (G.val *ᵥ br d (G⁻¹.val *ᵥ e i) (G⁻¹.val *ᵥ e j)) k =
    linGL G (br d ((linGL G).symm (e i)) ((linGL G).symm (e j))) k
  rw [hi]
  rfl

private theorem iso_orbit {n} (f h : BL n) (g : V n ≃ₗ[ℂ] V n)
    (hg : ∀ u v, g (f u v) = h (g u) (g v)) : coords h ∈ orbit (coords f) := by
  let G := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
  have hG : linGL G = g := by simp [linGL, G]; rfl
  refine ⟨G, ?_⟩
  change act G (coords f) = coords h
  rw [act_transport, b_coords, hG]
  funext i j k
  change g (f (g.symm (e i)) (g.symm (e j))) k = h (e i) (e j) k
  rw [hg, g.apply_symm_apply, g.apply_symm_apply]

private theorem proper {n} (c : Law n) (hcn : IsCharNilpotent c) (f : BL n) (D : E n)
    (hDn : ¬ IsNilpotent D) (hD : ∀ u v, D (f u v) = f (D u) v + f u (D v)) :
    c ∉ orbit (coords f) := by
  rintro ⟨G, rfl⟩
  change IsCharNilpotent (act G (coords f)) at hcn
  rw [act_transport, b_coords] at hcn
  let g := linGL G
  let F := g.conjRingEquiv D
  let M := LinearMap.toMatrixAlgEquiv' F
  have hM : ∀ u, M *ᵥ u = g (D (g.symm u)) := by
    intro u
    change LinearMap.toMatrix' F *ᵥ u = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hd : IsDerivation (coords (transport g f)) M := by
    intro u v
    change M *ᵥ (b (coords (transport g f))) u v =
      b (coords (transport g f)) (M *ᵥ u) v + b (coords (transport g f)) u (M *ᵥ v)
    rw [b_coords]
    simp only [hM]
    change g (D (g.symm (g (f (g.symm u) (g.symm v))))) =
      g (f (g.symm (g (D (g.symm u)))) (g.symm v)) +
        g (f (g.symm u) (g.symm (g (D (g.symm v)))))
    simp only [g.symm_apply_apply, hD, map_add]
  exact hDn ((IsNilpotent.map_iff g.conjRingEquiv.injective).mp
    ((IsNilpotent.map_iff LinearMap.toMatrixAlgEquiv'.injective).mp (hcn M hd)))

private theorem continuous_eval_family {ι : Type*} (a : ι → ℂ → ℂ)
    (ha : ∀ i, Continuous (a i)) (p : MvPolynomial ι ℂ) :
    Continuous (fun t => MvPolynomial.eval (fun i => a i t) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : ℂ => r)
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hp.mul (ha i)

private noncomputable def move {n} (B : E n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (s r : ℂ) : E n :=
  expB B s * proj x l + r • l.smulRight x

private theorem move_apply {n} (B : E n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (s r : ℂ) (u : V n) :
    move B x l s r u = expB B s (proj x l u) + (r * l u) • x := by
  change _ = _
  exact congrArg (expB B s (proj x l u) + ·) (smul_smul r (l u) x)

private theorem move_l {n} (B : E n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (s r : ℂ)
    (hx : l x = 1) (hB : ∀ u, l (B u) = 0) (u : V n) :
    l (move B x l s r u) = r * l u := by
  simp [move_apply, exp_apply, proj_mem hx, hB, hx]

private theorem move_p {n} (B : E n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (s r : ℂ)
    (hx : l x = 1) (hB : ∀ u, l (B u) = 0) (u : V n) :
    proj x l (move B x l s r u) = expB B s (proj x l u) := by
  rw [proj_apply, move_l B x l s r hx hB, move_apply, add_sub_cancel_right]

private theorem move_inv {n} (B : E n) (x : V n) (l : V n →ₗ[ℂ] ℂ) (s r q : ℂ)
    (hx : l x = 1) (hB : ∀ u, l (B u) = 0) (h3 : ∀ u, B (B (B u)) = 0)
    (hr : q * r = 1) (u : V n) : move B x l (-s) q (move B x l s r u) = u := by
  rw [move_apply B x l (-s), move_p B x l s r hx hB, move_l B x l s r hx hB,
    exp_inv B s h3, ← mul_assoc, hr, one_mul, proj_apply, sub_add_cancel]

private theorem recover {n} (f : BL n) (x : V n) (l : V n →ₗ[ℂ] ℂ)
    (ha : ∀ u, f u u = 0) : splitBr f x l (f x) = f := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp only [split_apply, proj_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, ha, smul_zero, sub_zero]
  rw [skew f ha u x]
  module

end QuadraticDegeneration

open QuadraticDegeneration

theorem OMA.solution : OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1.H1 := by
  unfold OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1.H1
  intro n c hc hcn x l D B h
  rcases h with ⟨hx, hl, hF, hDn, hB3, hcomm⟩
  have hD := hF D (by simp)
  have hB := hF B (by simp)
  let f := b c
  let A := f x
  let S := splitBr f x l D
  change IsLieLaw (coords S) ∧ c ∈ zariskiClosure (orbit (coords S)) ∧ c ∉ orbit (coords S)
  refine ⟨split_lie f x l D hc.1 hc.2 hx hl hD.1 hD.2.1 hD.2.2, ?_, ?_⟩
  · have h3 (u : V n) : B (B (B u)) = 0 := by
      change (B ^ 3) u = 0
      rw [hB3]; rfl
    let fiber (t : ℂ) := splitBr f x l (A + t • D)
    have h0 : coords (fiber 0) = c := by
      simp only [fiber, zero_smul, add_zero, A, recover f x l hc.1, f, coords_b]
    have horb (t : ℂ) (ht : t ≠ 0) : coords (fiber t) ∈ orbit (coords S) := by
      let s := -t⁻¹
      let g : V n ≃ₗ[ℂ] V n :=
        { move B x l s t⁻¹ with
          invFun := move B x l (-s) t
          left_inv := move_inv B x l s t⁻¹ t hx hB.2.1 h3 (mul_inv_cancel₀ ht)
          right_inv := by
            intro u
            change move B x l s t⁻¹ (move B x l (-s) t u) = u
            simpa only [neg_neg] using move_inv B x l (-s) t t⁻¹ hx hB.2.1 h3 (inv_mul_cancel₀ ht) u }
      apply iso_orbit S (fiber t) g
      intro u v
      change move B x l s t⁻¹ (S u v) = fiber t (move B x l s t⁻¹ u) (move B x l s t⁻¹ v)
      have hfl (a b : V n) : l (f a b) = 0 := hl a b
      have hSl : l (S u v) = 0 := by simp [S, split_apply, hfl, hD.2.1]
      have hAx : A x = 0 := hc.1 x
      have ham (w : V n) :
          (A + t • D) (move B x l s t⁻¹ w) = t • expB B s (D w) := by
        have hdp : D (proj x l w) = D w := by simp [proj_apply, hD.1]
        have hcomm' := exp_comm D B A s (fun z => (hcomm z).1) (fun z => (hcomm z).2) h3 (proj x l w)
        rw [hdp] at hcomm'
        simp only [move_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          hAx, hD.1, smul_zero, add_zero, hcomm']
        have hs : t * s = -1 := by simp [s, ht]
        rw [smul_sub, smul_smul, hs, neg_smul, one_smul]
        abel
      rw [move_apply, proj_fix hSl, hSl, mul_zero, zero_smul, add_zero]
      simp only [S, fiber, split_apply, map_add, map_sub, map_smul,
        exp_pres f l B s hB.2.1 h3 hB.2.2 _ _ (proj_mem hx _) (proj_mem hx _),
        move_p B x l s t⁻¹ hx hB.2.1, move_l B x l s t⁻¹ hx hB.2.1, ham,
        smul_smul, mul_assoc, mul_comm (l u) t, mul_comm (l v) t, ← mul_assoc t⁻¹ t,
        inv_mul_cancel₀ ht, one_mul]
    intro p hp
    let ev (t : ℂ) := MvPolynomial.eval (fun a => coords (fiber t) a.1 a.2.1 a.2.2) p
    have hev : Continuous ev := by
      apply continuous_eval_family
      intro a
      simp only [coords, fiber, split_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hvan : Set.EqOn ev (fun _ => 0) ({0}ᶜ : Set ℂ) := fun t ht =>
      hp _ (horb t (Set.mem_compl_singleton_iff.mp ht))
    have hh := hvan.closure hev continuous_const (dense_compl_singleton (0 : ℂ) 0)
    simpa only [ev, h0] using hh
  · apply proper c hcn S D hDn
    intro u v
    have hpD (w : V n) : D (proj x l w) = D w := by simp [proj_apply, hD.1]
    simp only [S, split_apply, map_add, map_sub, map_smul, proj_fix (hD.2.1 _),
      hD.2.1, zero_smul, zero_add, sub_zero]
    have hd : D (f (proj x l u) (proj x l v)) =
        f (D (proj x l u)) (proj x l v) + f (proj x l u) (D (proj x l v)) :=
      hD.2.2 _ _ (proj_mem hx _) (proj_mem hx _)
    rw [hd, hpD, hpD]
    abel
