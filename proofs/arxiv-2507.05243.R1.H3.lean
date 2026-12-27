import OMAReductions.R_arxiv_2507_05243_R1
-- Credit: @nobody519

/-
We compute all moments, including those with k ≥ N. First average over H
and over its characters. This gives the same numbers as taking the
identity coefficient of the products of commutators. On each induced
representation Schur averaging gives a finite mixture of powers of 1/d².

For the norm estimate use the real Hilbert space of the kernel. Averaging
the translates by (g,g⁻¹) gives a symmetric contraction T whose odd
coefficients recover these moments. Iterating the cubic (3T - T³)/2
then recovers the weighted sum of dimensions.
-/

open OMA.S_arxiv_2507_05243
open Filter Topology Set
open scoped ENNReal Classical BigOperators
noncomputable section
namespace HThree

-- A mean is extended linearly to all functions for convenience.
-- Bounds and translation invariance are used only on bounded functions.
abbrev Av (X : Type) := (X → ℂ) →ₗ[ℂ] ℂ

namespace Av
variable {X Y : Type} (m : Av X)

lemma sum {ι : Type} (s : Finset ι) (f : ι → X → ℂ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  rw [← map_sum]
  congr 1
  ext x : 1
  simp

lemma mul (c : ℂ) (f : X → ℂ) :
    m (fun x => c * f x) = c * m f := map_smul m c f

lemma rmul (c : ℂ) (f : X → ℂ) :
    m (fun x => f x * c) = m f * c := by simp_rw [mul_comm _ c, mul]

lemma add (f g : X → ℂ) :
    m (fun x => f x + g x) = m f + m g := map_add m f g

def comp (n : X → Av Y) : Av Y where
  toFun f := m (fun x => n x f)
  map_add' f g := by simp only [map_add, add]
  map_smul' c f := by simp only [map_smul, smul_eq_mul, mul, RingHom.id_apply]

def push (g : X → Y) : Av Y where
  toFun f := m (fun x => f (g x))
  map_add' f h := map_add m (fun x => f (g x)) (fun x => h (g x))
  map_smul' c f := map_smul m c (fun x => f (g x))

structure Good : Prop where
  const : ∀ c, m (fun _ => c) = c
  bound : ∀ {f : X → ℂ} {C : ℝ}, (∀ x, ‖f x‖ ≤ C) → ‖m f‖ ≤ C

def Bd (f : X → ℂ) := ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

lemma Bd.comp {f : X → ℂ} (h : Bd f) (g : Y → X) : Bd (fun y => f (g y)) :=
  let ⟨C,hC⟩ := h
  ⟨C, fun y => hC (g y)⟩

lemma Good.comp {m : Av X} (hm : Good m) {n : X → Av Y} (hn : ∀ x, Good (n x)) :
    Good (comp m n) :=
  ⟨fun c => by change m _ = _; simp_rw [fun x => (hn x).const c, hm.const],
   fun h => hm.bound fun x => (hn x).bound h⟩

lemma Good.push {m : Av X} (hm : Good m) (g : X → Y) : Good (push m g) :=
  ⟨hm.const, fun h => hm.bound fun x => h (g x)⟩

def uniform (X : Type) [Fintype X] : Av X where
  toFun f := (Fintype.card X : ℂ)⁻¹ * ∑ x, f x
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [← Finset.mul_sum, mul_left_comm]

lemma uniform_good (X : Type) [Fintype X] [Nonempty X] : Good (uniform X) := by
  have hp : 0 < Fintype.card X := Fintype.card_pos
  constructor
  · intro c
    simp [uniform, hp.ne']
  · intro f C h
    change ‖(_ : ℂ)⁻¹ * ∑ x, f x‖ ≤ C
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans (by simp))

lemma cluster {I : Type} (F : Ultrafilter I) (u : I → Av X) (hu : ∀ i, Good (u i)) :
    ∃ l : Av X, Good l ∧ ∀ f, Bd f → Tendsto (fun i => u i f) F (𝓝 (l f)) := by
  let P : Submodule ℂ (X → ℂ) :=
    { carrier := {f | Bd f}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro f g ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a+b, fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
      smul_mem' := by
        rintro c f ⟨a,ha⟩
        exact ⟨‖c‖*a,fun x => by simpa using (norm_smul_le c (f x)).trans (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg c))⟩ }
  have hlim : ∀ f : P, ∃ z, Tendsto (fun i => u i f.val) F (𝓝 z) := by
    rintro ⟨f,C,hC⟩
    have hh : Metric.closedBall (0 : ℂ) C ∈ Ultrafilter.map (fun i => u i f) F := by
      apply Ultrafilter.mem_map.mpr
      exact mem_of_superset univ_mem fun i _ => Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact (hu i).bound hC)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hh
    exact ⟨z,hz⟩
  choose v hv using hlim
  let V : P →ₗ[ℂ] ℂ :=
    { toFun := v
      map_add' := fun f g => tendsto_nhds_unique_of_eventuallyEq (hv (f+g))
        ((hv f).add (hv g)) (Eventually.of_forall fun i => map_add (u i) f.val g.val)
      map_smul' := fun c f => tendsto_nhds_unique_of_eventuallyEq (hv (c • f))
        ((hv f).const_mul c) (Eventually.of_forall fun i => map_smul (u i) c f.val) }
  obtain ⟨l,hl⟩ := V.exists_extend
  have hl' : ∀ f, Bd f → Tendsto (fun i => u i f) F (𝓝 (l f)) := by
    intro f hf
    rw [show l f = v ⟨f,hf⟩ from DFunLike.congr_fun hl (⟨f,hf⟩ : P)]
    exact hv _
  refine ⟨l,⟨fun c => ?_,fun {f C} h => ?_⟩,hl'⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hl' _ ⟨‖c‖,fun _ => le_rfl⟩)
      tendsto_const_nhds (Eventually.of_forall fun i => (hu i).const c)
  · exact le_of_tendsto' (hl' f ⟨C,h⟩).norm fun i => (hu i).bound h

variable [Group X]

def Left (m : Av X) (a : X) := ∀ f, Bd f → m (fun x => f (a*x)) = m f

-- Impose invariance under a finite set by successive Cesàro averages,
-- then take a cluster point over all finite sets.
lemma invariant (X : Type) [CommGroup X] : ∃ m : Av X, Good m ∧ ∀ a, Left m a := by
  have step : ∀ s : Finset X, ∃ m : Av X, Good m ∧ ∀ a ∈ s, Left m a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨LinearMap.proj 1, ⟨fun _ => rfl, fun h => h 1⟩, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨m, hm, hi⟩ := ih
      let u (n : ℕ) := comp (uniform (Fin (n+1))) fun j => push m (fun x => a^j.val * x)
      let F := Ultrafilter.of (atTop : Filter ℕ)
      obtain ⟨l,hl,h⟩ := cluster F u fun n =>
        (uniform_good _).comp (fun j => hm.push _)
      have hu (n : ℕ) (f : X → ℂ) : u n f =
          ((n : ℂ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), m (fun x => f (a^i*x)) := by
        simp [u,comp,uniform,push]
        exact Or.inl (Fin.sum_univ_eq_sum_range (fun i => m (fun x => f (a^i*x))) _)
      refine ⟨l,hl,?_⟩
      intro b hb f hf
      have h1 := h _ (hf.comp (fun x => b*x))
      have h2 := h f hf
      rcases Finset.mem_insert.mp hb with rfl | hb
      · let d (i : ℕ) := m (fun x => f (b^i*x))
        obtain ⟨C,hC⟩ := hf
        have hd (i) : ‖d i‖ ≤ C := hm.bound fun x => hC _
        have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * (C+C)) F (𝓝 0) := by
          have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
          simpa using ((tendsto_inv_atTop_zero.comp hx).mul_const (C+C)).mono_left
            (Ultrafilter.of_le atTop)
        apply sub_eq_zero.mp
        refine tendsto_nhds_unique (h1.sub h2) (squeeze_zero_norm' ?_ ht)
        refine Eventually.of_forall fun n => ?_
        rw [hu, hu, ← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [← mul_assoc, ← pow_succ']
        rw [show (∑ i ∈ Finset.range (n+1), (d (i+1) - d i)) = _ from
          Finset.sum_range_sub d _, norm_mul, norm_inv, ← Complex.ofReal_natCast,
          ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hd _) (hd _)))
          (by positivity)
      · refine tendsto_nhds_unique_of_eventuallyEq h1 h2 (Eventually.of_forall fun n => ?_)
        dsimp only
        rw [hu,hu]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [mul_left_comm b]
        exact hi _ hb _ (hf.comp (fun x => a^i*x))
  choose m hm hi using step
  let F := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨l,hl,h⟩ := cluster F m hm
  refine ⟨l,hl,fun a f hf => tendsto_nhds_unique_of_eventuallyEq
    (h _ (hf.comp (fun x => a*x))) (h _ hf) ?_⟩
  filter_upwards [(eventually_ge_atTop ({a} : Finset X)).filter_mono (Ultrafilter.of_le atTop)]
    with s hs using hi s a (hs (Finset.mem_singleton_self _)) f hf

end Av

open Av
variable {G : Type} [Group G] {N : ℕ} {H : Subgroup G} {r : Fin N → G}

def frame (H : Subgroup G) (r : Fin N → G) := ∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H

lemma frame_equiv [H.Normal] (hr : frame H r) :
    Function.Bijective (fun i => QuotientGroup.mk' H (r i)) := by
  constructor
  · intro i j hij
    exact (hr (r j)).unique (QuotientGroup.eq.mp hij) (by simp)
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨i,hi,_⟩ := hr x
    exact ⟨i,QuotientGroup.eq.mpr hi⟩

def liftAv (r : Fin N → G) (m : Av H) : Av G :=
  Av.comp (uniform (Fin N)) fun i => push m (fun h => r i * (h : G))

lemma lift_eq (m : Av H) (r : Fin N → G) (f : G → ℂ) :
    liftAv r m f = (N : ℂ)⁻¹ * ∑ i, m (fun h => f (r i * (h : G))) := by
  simp [liftAv,Av.comp,uniform,push]

lemma frame_sum [H.Normal] (hr : frame H r) (m : Av H) (hi : ∀ a, Left m a)
    (s : Fin N → G) (hs : Function.Bijective fun i => QuotientGroup.mk' H (s i))
    (f : G → ℂ) (hf : Bd f) : liftAv s m f = liftAv r m f := by
  rw [lift_eq,lift_eq]
  congr 1
  let e := Equiv.ofBijective _ (frame_equiv hr)
  refine Fintype.sum_bijective _ (e.symm.bijective.comp hs) _ _ fun i => ?_
  let j := e.symm (QuotientGroup.mk' H (s i))
  have hj : (r j)⁻¹ * s i ∈ H := QuotientGroup.eq.mp (e.apply_symm_apply _)
  have h := hi ⟨_,hj⟩ _ (hf.comp (fun a : H => r j * (a : G)))
  simp only [Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h
  exact h

lemma lift_left [H.Normal] (hr : frame H r) (m : Av H) (hi : ∀ a, Left m a) :
    ∀ a, Left (liftAv r m) a := by
  intro a f hf
  have hs : Function.Bijective (fun i => QuotientGroup.mk' H (a*r i)) := by
    simp only [map_mul]
    exact (Equiv.mulLeft (QuotientGroup.mk' H a)).bijective.comp (frame_equiv hr)
  simpa only [lift_eq, mul_assoc] using frame_sum hr m hi _ hs f hf

structure Sym (m : Av G)  : Prop extends Good m where
  left : ∀ a, Left m a
  inv : ∀ f, Bd f → m (fun x => f x⁻¹) = m f

lemma Sym.right {m : Av G} (hm : Sym m) (a : G) (f : G → ℂ) (hf : Bd f) :
    m (fun x => f (x*a)) = m f := by
  rw [← hm.inv _ (hf.comp (fun x => x*a)), ← hm.inv f hf]
  simpa using hm.left a⁻¹ _ (hf.comp (fun x => x⁻¹))

lemma Sym.conj {m : Av G} (hm : Sym m) (a : G) (f : G → ℂ) (hf : Bd f) :
    m (fun x => f (a*x*a⁻¹)) = m f :=
  (hm.left a _ (hf.comp (fun x => x*a⁻¹))).trans (hm.right _ _ hf)

-- Average the mean on H over conjugations and inversion before
-- lifting it to G, so the resulting mean is symmetric.
lemma symmAv [H.Normal] (hN : 0 < N) (hc : ∀ x y : H, x*y=y*x) (hr : frame H r) :
    ∃ m : Av H, Good m ∧ (∀ a, Left m a) ∧ Sym (liftAv r m) := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨u,hu,hi⟩ := invariant H
  have gl : ∀ m : Av H, Good m → Good (liftAv r m) :=
    fun m hm => (uniform_good _).comp fun _ => hm.push _
  let v := liftAv r u
  have hv := lift_left hr u hi
  let c : G →* MulAut H := MulAut.conjNormal
  let w := Av.comp v fun g => push u (c g)
  have hw : Good w := (gl u hu).comp fun _ => hu.push _
  have wi : ∀ a, Left w a := by
    intro a f hf
    change v _ = v _
    congr 1
    funext g
    have h := hi ((c g).symm a) _ (hf.comp (c g))
    simpa only [map_mul, MulEquiv.apply_symm_apply] using! h
  have wc (a : G) (f : H → ℂ) (hf : Bd f) : w (fun x => f (c a x)) = w f := by
    obtain ⟨C,hC⟩ := hf
    have h := hv a (fun g => u (fun x => f (c g x))) ⟨C,fun g => hu.bound fun x => hC _⟩
    simpa only [map_mul, MulAut.mul_apply] using! h
  let m : Av H := (2 : ℂ)⁻¹ • (w + push w Inv.inv)
  have me (f : H → ℂ) : m f = 2⁻¹ * (w f + w (fun x => f x⁻¹)) := rfl
  have mg : Good m := by
    constructor
    · intro z
      rw [me,hw.const]
      ring
    · intro f C h
      rw [me,norm_mul,norm_inv, Complex.norm_ofNat]
      linarith [norm_add_le (w f) (w (fun x => f x⁻¹)), hw.bound h,
        hw.bound (f := fun x => f x⁻¹) (fun x => h x⁻¹)]
  have mi : ∀ a, Left m a := by
    intro a f hf
    rw [me,me,wi a f hf]
    have h := wi a⁻¹ _ (hf.comp Inv.inv)
    simp only [mul_inv_rev, inv_inv, mul_comm _ a] at h
    rw [h]
  have mc (a : G) (f : H → ℂ) (hf : Bd f) : m (fun x => f (c a x⁻¹)) = m f := by
    rw [me,me]
    simp only [inv_inv, wc a f hf]
    have h := wc a _ (hf.comp Inv.inv)
    simp only [map_inv] at h ⊢
    rw [h,add_comm]
  refine ⟨m,mg,mi,gl _ mg,lift_left hr m mi,?_⟩
  intro f hf
  have hs : Function.Bijective (fun i => QuotientGroup.mk' H (r i)⁻¹) := by
    simp only [map_inv]
    exact inv_involutive.bijective.comp (frame_equiv hr)
  rw [← frame_sum hr m mi _ hs f hf,lift_eq,lift_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := mc (r i) _ (hf.comp (fun x : H => (r i)⁻¹ * (x : G)))
  simpa only [c, MulAut.conjNormal_apply, Subgroup.coe_inv, ← mul_assoc, inv_mul_cancel,
    one_mul,mul_inv_rev] using! h

lemma separate {A : Type} [CommGroup A] {x : A} (hx : x ≠ 1) :
    ∃ χ : A →* Circle, χ x ≠ 1 := by
  obtain ⟨ψ,hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (show Additive.ofMul x ≠ (0 : Additive A) from hx)
  let e : ℚ →+ AddCircle (1 : ℝ) :=
    { toFun q := ↑(q : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp }
  let u : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) e (by
      intro z hz
      obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      change e _ = 0
      rw [map_zsmul]
      have he : e 1 = 0 := by
        change ((↑((1 : ℚ) : ℝ)) : AddCircle (1 : ℝ)) = 0
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨1,by simp⟩
      rw [he,smul_zero])
  have hu (z) (h : u z = 0) : z = 0 := by
    induction z using QuotientAddGroup.induction_on with
    | H q =>
      change ((↑(q : ℝ)) : AddCircle (1 : ℝ)) = 0 at h
      obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
      refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n,?_⟩
      simp only [zsmul_eq_mul,mul_one] at *
      exact_mod_cast hn
  refine ⟨{ toFun a := (u (ψ (Additive.ofMul a))).toCircle
            map_one' := by change (u (ψ 0)).toCircle = 1; simp
            map_mul' := by
              intro a b
              rw [show Additive.ofMul (a*b) = Additive.ofMul a + Additive.ofMul b from rfl,map_add,map_add,AddCircle.toCircle_add] },?_⟩
  intro h
  exact hψ (hu _ (AddCircle.injective_toCircle one_ne_zero
    (h.trans AddCircle.toCircle_zero.symm)))

abbrev Dual (H : Subgroup G) := H →* Circle

def phi (χ : Dual H) (x : G) : ℂ :=
  if h : x ∈ H then χ ⟨x,h⟩ else 0

lemma phi_in (χ : Dual H) (x : H) : phi χ x = χ x := by simp [phi,x.property]

lemma phi_mul (χ : Dual H) (x : H) (y : G) :
    phi χ (x * y) = (χ x : ℂ) * phi χ y := by
  by_cases hy : y ∈ H
  · have h := phi_in χ (x * ⟨y,hy⟩)
    rw [map_mul,Circle.coe_mul] at h
    simpa only [Subgroup.coe_mul,phi,dif_pos hy] using h
  · have h : (x : G) * y ∉ H := fun h => hy ((H.mul_mem_cancel_left x.property).mp h)
    simp [phi,h,hy]

lemma phi_norm (χ : Dual H) (x : G) : ‖phi χ x‖ ≤ 1 := by
  unfold phi
  split
  · exact (Circle.norm_coe _).le
  · simp

lemma orth (hc : ∀ x y : H, x*y=y*x) {D : Av (Dual H)} (hd : Good D)
    (hi : ∀ a, Left D a) (y z : H) :
    D (fun χ => (χ y : ℂ) * star (χ z : ℂ)) = if y=z then 1 else 0 := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  have h (χ : Dual H) : (χ y : ℂ) * star (χ z : ℂ) = χ (y*z⁻¹) := by
    rw [map_mul,map_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]; rfl
  simp_rw [h]
  split
  · next e => simp only [e,mul_inv_cancel,map_one,Circle.coe_one,hd.const]
  · next e =>
      obtain ⟨ψ,hψ⟩ := separate (show y*z⁻¹ ≠ 1 from fun h => e (mul_inv_eq_one.mp h))
      let f (χ : Dual H) := (χ (y*z⁻¹) : ℂ)
      have he := hi ψ f ⟨1, fun _ => (Circle.norm_coe _).le⟩
      simp only [f,MonoidHom.mul_apply,Circle.coe_mul,Av.mul] at he
      by_contra hn
      exact hψ (Subtype.ext ((mul_eq_right₀ hn).mp he))

lemma re_dom {X : Type} {m : Av X} (hm : Good m) (f : X → ℂ) (g : X → ℝ)
    (hg : ∀ x, ‖f x‖ ≤ g x) {C : ℝ} (hb : ∀ x, g x ≤ C) :
    (m f).re ≤ (m (fun x => (g x : ℂ))).re := by
  have h : ‖m (fun x => f x + ((C : ℂ) - (g x : ℂ)))‖ ≤ C := by
    apply hm.bound
    intro x
    refine (norm_add_le _ _).trans ?_
    rw [← Complex.ofReal_sub,Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hb _))]
    linarith [hg x]
  rw [Av.add,show (fun x => (C : ℂ) - (g x : ℂ)) =
    (fun _ : X => (C : ℂ)) - (fun x => (g x : ℂ)) from rfl,map_sub,hm.const] at h
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re] at hr
  linarith

variable {X : Type} [Group X]

def Aff (H : Subgroup G) (f : X → G) :=
  ∀ a : X, ∃ b : H, ∀ x, f (a*x) = (b : G)*f x

def prob (S : Set G) : ℂ := if 1 ∈ S then (S.ncard : ℂ)⁻¹ else 0

lemma vanishes {z : ℝ} (h : ∀ n : ℕ, (n : ℝ) * z ≤ 1) : z ≤ 0 := by
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_nat_gt (1/z)
  exact (h n).not_gt ((div_lt_iff₀ hp).mp hn)

lemma fiber {m : Av X} (hm : Good m) (hi : ∀ a, Left m a)
    {f : X → G} (ha : Aff H f) :
    m (fun x => if f x = 1 then 1 else 0) = prob (range f) := by
  let u (y : G) (x : X) : ℂ := if f x = y then 1 else 0
  change m (u 1) = _
  unfold prob
  split
  · next h =>
      obtain ⟨a,ha'⟩ := h
      have he (y) (hy : y ∈ range f) : m (u y) = m (u 1) := by
        obtain ⟨t,rfl⟩ := hy
        obtain ⟨b,hb⟩ := ha (t*a⁻¹)
        have ht : f t = b := by simpa [ha'] using hb a
        rw [← hi (t*a⁻¹) (u (f t)) ⟨1,by intro x; unfold u; split <;> simp⟩]
        simp only [u,hb,ht,mul_eq_left]
      have hs (s : Finset G) (h : (s : Set G) ⊆ range f) :
          m (fun x => if f x ∈ s then 1 else 0) = (s.card : ℂ) * m (u 1) := by
        have hh (x) : (if f x ∈ s then (1:ℂ) else 0) = ∑ y ∈ s, u y x := by simp [u]
        simp_rw [hh,Av.sum]
        rw [Finset.sum_congr rfl (fun y hy => he y (h hy))]
        simp
      rcases (range f).finite_or_infinite with hf | hf
      · have h := hs hf.toFinset (by simp)

        simp only [hf.mem_toFinset,mem_range_self,ite_true,hm.const] at h
        rw [Set.ncard_eq_toFinset_card _ hf]
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)
      · rw [hf.ncard,Nat.cast_zero,inv_zero]
        apply norm_le_zero_iff.mp
        apply vanishes
        intro n
        obtain ⟨s,hs',hcard⟩ := hf.exists_subset_card_eq n
        have h := hm.bound (f := fun x => if f x ∈ s then 1 else 0)
          (C := 1) (by intro x; split <;> simp)
        rwa [hs s hs', norm_mul, Complex.norm_natCast,hcard] at h
  · next h =>
      have hu : u 1 = fun _ => 0 := funext fun x => if_neg (fun e => h ⟨x,e⟩)
      rw [hu,hm.const]

lemma phi_orth (hc : ∀ x y : H, x*y=y*x) {D : Av (Dual H)} (hd : Good D)
    (hi : ∀ a, Left D a) {y z : G} (hy : y ∈ H) (hz : z ∈ H) :
    D (fun χ => phi χ y * star (phi χ z)) = if y=z then 1 else 0 := by
  have h := orth hc hd hi ⟨y,hy⟩ ⟨z,hz⟩
  simpa only [phi,dif_pos hy,dif_pos hz,Subtype.mk.injEq] using h

lemma phi_delta (hc : ∀ x y : H, x*y=y*x) {D : Av (Dual H)} (hd : Good D)
    (hi : ∀ a, Left D a) (x : G) :
    D (fun χ => phi χ x) = if x=1 then 1 else 0 := by
  by_cases hx : x ∈ H
  · have h := phi_orth hc hd hi hx H.one_mem
    have e (χ : Dual H) : phi χ 1 = 1 := by simpa using phi_in χ 1
    simpa only [e,star_one,mul_one] using h
  · simp only [phi,dif_neg hx,hd.const,if_neg (show x ≠ 1 from
      fun he => hx (he.symm ▸ H.one_mem))]

-- On a finite range interchange the two means by expanding in point
-- indicators. On an infinite range a nonzero average forces the character
-- to be constant on the whole range. Orthogonality on n distinct values
-- bounds the contribution of such characters by 1/n for every n.
lemma fourier_fiber (hc : ∀ x y : H, x*y=y*x) {D : Av (Dual H)} (hd : Good D)
    (hi : ∀ a, Left D a) {m : Av X} (hm : Good m) (mi : ∀ a, Left m a)
    {f : X → G} (ha : Aff H f) :
    (D (fun χ => m (fun x => phi χ (f x)))).re = (prob (range f)).re := by
  rcases (range f).finite_or_infinite with hf | hf
  · rw [← fiber hm mi ha]
    let s := hf.toFinset
    have swap (F : Dual H → G → ℂ) (χ : Dual H) :
        m (fun x => F χ (f x)) =
        ∑ y ∈ s, F χ y * m (fun x => if f x = y then 1 else 0) := by
      simp_rw [← Av.mul, ← Av.sum]
      congr 1
      funext x
      simp [s]
    simp_rw [swap phi,Av.sum,Av.rmul,phi_delta hc hd hi]
    by_cases h : 1 ∈ range f
    · simp [s,h]
    · have hh (x) : f x ≠ 1 := fun e => h ⟨x,e⟩
      simp [s,h,hh,hm.const]
  · simp only [prob,hf.ncard,Nat.cast_zero,inv_zero,ite_self, Complex.zero_re]
    let z (χ : Dual H) := m (fun x => phi χ (f x))
    have hz (χ) : ‖z χ‖ ≤ 1 := hm.bound fun x => phi_norm χ _
    by_cases hh : ∀ x, f x ∈ H
    case neg =>
      push Not at hh
      obtain ⟨t,ht⟩ := hh
      have hn (x) : f x ∉ H := by
        obtain ⟨b,hb⟩ := ha (t*x⁻¹)
        intro h
        have hv := H.mul_mem b.property h
        rw [← hb] at hv
        exact ht (by simpa using hv)
      simp only [phi,dif_neg (hn _),hm.const,hd.const,Complex.zero_re]
    have he (χ) (hχ : z χ ≠ 0) (y) (hy : y ∈ range f) : phi χ y = phi χ (f 1) := by
      obtain ⟨t,rfl⟩ := hy
      obtain ⟨b,hb⟩ := ha t
      have h := mi t (fun x => phi χ (f x)) ⟨1,fun _ => phi_norm _ _⟩
      simp only [hb,phi_mul,Av.mul] at h
      have e : (χ b : ℂ) = 1 := (mul_eq_right₀ hχ).mp h
      rw [show f t = (b : G)*f 1 by simpa using hb 1,phi_mul,e,one_mul]
    suffices ht : ∀ n : ℕ, (n : ℝ) * |(D z).re| ≤ 1 by
      exact le_antisymm ((le_abs_self _).trans (vanishes ht))
        (neg_nonpos.mp ((neg_le_abs _).trans (vanishes ht)))
    intro n
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨s,hs,hcard⟩ := hf.exists_subset_card_eq n
    let g (χ : Dual H) := ∑ y ∈ s, phi χ y
    have hg : D (fun χ => (↑(‖g χ‖ ^ 2) : ℂ)) = n := by
      have eq (χ) : (↑(‖g χ‖ ^ 2) : ℂ) =
          ∑ y ∈ s, ∑ t ∈ s, phi χ y * star (phi χ t) := by
        rw [Complex.sq_norm,← Complex.mul_conj]
        simp only [g,map_sum,Finset.sum_mul_sum,Complex.star_def]
      simp_rw [eq,Av.sum]
      have hm' (y) (hy : y ∈ s) : y ∈ H := by
        obtain ⟨x,rfl⟩ := hs hy
        exact hh x
      rw [show (n : ℂ) = ∑ _y ∈ s, (1 : ℂ) by simp [hcard]]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_congr rfl (fun t ht => phi_orth hc hd hi (hm' y hy) (hm' t ht))]
      simp [hy]
    have hp (χ) : ‖(n : ℂ)^2 * z χ‖ ≤ ‖g χ‖ ^ 2 := by
      by_cases h : z χ = 0
      · simp [h]
      have heq : g χ = (n : ℂ) * phi χ (f 1) := by
        unfold g
        rw [Finset.sum_congr rfl (fun y hy => he χ h y (hs hy))]
        simp [hcard]
      have hnorm : ‖phi χ (f 1)‖ = 1 := by
        rw [show phi χ (f 1) = (χ ⟨_,hh 1⟩ : ℂ) from dif_pos _,Circle.norm_coe]
      rw [heq,norm_mul,norm_mul,norm_pow,hnorm,mul_one]
      exact mul_le_of_le_one_right (by positivity) (hz _)
    have hbound (χ) : ‖g χ‖^2 ≤ (n:ℝ)^2 := by
      have h1 : ‖g χ‖ ≤ (n:ℝ) := (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun _ _ => phi_norm χ _).trans (by simp [hcard]))
      gcongr
    have h1 := re_dom hd _ _ hp hbound
    have h2 := re_dom hd (fun χ => -((n:ℂ)^2*z χ)) _
      (fun χ => by rw [norm_neg]; exact hp χ) hbound
    rw [show (fun χ => -((n:ℂ)^2*z χ)) = -(fun χ => (n:ℂ)^2*z χ) from rfl,map_neg] at h2
    simp only [hg,Av.mul,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.ofReal_re,Complex.neg_re] at h1 h2
    have hn' : (0:ℝ) < n := by positivity
    apply le_of_mul_le_mul_left _ hn'
    rw [← mul_assoc,← sq,mul_one,← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_mul]
    exact abs_le.mpr ⟨by linarith,h1⟩

lemma Aff.mul [H.Normal] {u v : X → G} (hu : Aff H u) (hv : Aff H v)
    (hc : ∀ x y : H, x*y=y*x) : Aff H (fun x => u x * v x) := by
  intro a
  obtain ⟨b,hb⟩ := hu a
  obtain ⟨c,hc'⟩ := hv a
  refine ⟨b * MulAut.conjNormal (u 1) c, fun x => ?_⟩
  obtain ⟨d,hd⟩ := hu x
  have h := congrArg Subtype.val (hc d (MulAut.conjNormal (u 1) c))
  simp only [Subgroup.coe_mul,MulAut.conjNormal_apply] at h
  have hx : u x = (d : G)*u 1 := by simpa using hd 1
  have he : u x * (c : G) = (u 1 * (c : G) * (u 1)⁻¹) * u x := by
    rw [hx,← mul_assoc _ (d : G),← h]
    group
  dsimp only
  rw [hb,hc',Subgroup.coe_mul,MulAut.conjNormal_apply,← mul_assoc,
    mul_assoc _ (u x),he]
  group

lemma Aff.inv [H.Normal] {u : X → G} (hu : Aff H u) (hc : ∀ x y : H, x*y=y*x) :
    Aff H (fun x => (u x)⁻¹) := by
  intro a
  obtain ⟨b,hb⟩ := hu a
  refine ⟨MulAut.conjNormal (u 1)⁻¹ b⁻¹, fun x => ?_⟩
  obtain ⟨d,hd⟩ := hu x
  have h := congrArg Subtype.val (hc d⁻¹ b⁻¹)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv] at h
  have hx : u x = (d : G)*u 1 := by simpa using hd 1
  dsimp only
  rw [hb,hx,MulAut.conjNormal_apply,Subgroup.coe_inv,mul_inv_rev,mul_inv_rev,
    mul_assoc,h]
  group

def cm (x y : G) := x*y*x⁻¹*y⁻¹

def word (r : Fin N → G) {k : ℕ} (a : Fin k → Fin N × Fin N) (z : Fin k → H × H) : G :=
  (List.ofFn fun j => cm (r (a j).1 * ((z j).1 : G)) (r (a j).2 * ((z j).2 : G))).prod

lemma word_aff [H.Normal] (hc : ∀ x y : H, x*y=y*x) {k : ℕ}
    (a : Fin k → Fin N × Fin N) : Aff H (word (H := H) r a) := by
  have aux (i) (j : Fin k) (p : H × H →* H) :
      Aff H (fun z : Fin k → H × H => r i * (p (z j) : G)) := by
    intro z
    refine ⟨MulAut.conjNormal (r i) (p (z j)),fun x => ?_⟩
    dsimp only
    rw [Pi.mul_apply,map_mul,Subgroup.coe_mul,MulAut.conjNormal_apply]
    group
  have h (j : Fin k) : Aff H (fun z : Fin k → H × H =>
      cm (r (a j).1 * ((z j).1 : G)) (r (a j).2 * ((z j).2 : G))) := by
    have u := aux (a j).1 j (MonoidHom.fst H H)
    have v := aux (a j).2 j (MonoidHom.snd H H)
    exact ((u.mul v hc).mul (u.inv hc) hc).mul (v.inv hc) hc
  have hh (l : List (Fin k)) : Aff H (fun z : Fin k → H × H =>
      (l.map fun j => cm (r (a j).1 * ((z j).1 : G)) (r (a j).2 * ((z j).2 : G))).prod) := by
    induction l with
    | nil => exact fun _ => ⟨1,by simp⟩
    | cons j l ih => exact (h j).mul ih hc
  simpa only [List.map_ofFn,Function.comp_def,id_eq,word] using! hh (List.ofFn id)

def pairAv (m : Av H) : Av (H × H) :=
  Av.comp m fun y => push m fun x => (x,y)

def many (m : Av X) : (k : ℕ) → Av (Fin k → X)
  | 0 => LinearMap.proj 1
  | k+1 => Av.comp m fun a => push (many m k) (fun t => Fin.cons a t)

lemma pair_ok {m : Av H} (hm : Good m) (hi : ∀ a, Left m a) :
    Good (pairAv m) ∧ ∀ a, Left (pairAv m) a := by
  refine ⟨hm.comp (fun _ => hm.push _),?_⟩
  intro a f hf
  change m (fun y => m (fun x => f (a.1*x,a.2*y))) = m (fun y => m (fun x => f (x,y)))
  simp_rw [fun y => hi a.1 _ (hf.comp (fun x => (x,a.2*y)))]
  obtain ⟨C,hC⟩ := hf
  exact hi a.2 (fun y => m (fun x => f (x,y))) ⟨C,fun y => hm.bound fun x => hC _⟩

lemma many_ok {m : Av X} (hm : Good m) (hi : ∀ a, Left m a) (k : ℕ) :
    Good (many m k) ∧ ∀ a, Left (many m k) a := by
  induction k with
  | zero =>
    refine ⟨⟨fun _ => rfl,fun h => h 1⟩,fun a f _ => congrArg f (Subsingleton.elim (a*1) 1)⟩
  | succ k ih =>
    refine ⟨hm.comp (fun _ => ih.1.push _),?_⟩
    intro a f hf
    change m (fun y => many m k (fun x => f (a * Fin.cons y x))) =
      m (fun y => many m k (fun x => f (Fin.cons y x)))
    have he (y) (x : Fin k → X) : a * Fin.cons y x =
        Fin.cons (a 0*y) ((fun j => a j.succ)*x) := by
      funext j
      cases j using Fin.cases <;> simp
    simp_rw [he,fun y => ih.2 (fun j => a j.succ) _ (hf.comp (fun x => Fin.cons (a 0*y) x))]
    obtain ⟨C,hC⟩ := hf
    exact hi _ _ ⟨C,fun y => ih.1.bound fun x => hC _⟩

def step (m : Av G) (f : G → ℂ) (g : G) :=
  m (fun y => m (fun x => f (g * cm x y)))

def iter (m : Av G) (k : ℕ) (f : G → ℂ) := (step m)^[k] f

lemma iter_succ (m : Av G) (k : ℕ) (f : G → ℂ) (g : G) :
    iter m (k+1) f g = m (fun y => m (fun x => iter m k f (g * cm x y))) := by
  rw [iter,Function.iterate_succ_apply']; rfl

lemma expand (m : Av H) (r : Fin N → G) (k : ℕ) (f : G → ℂ) (g : G) :
    iter (liftAv r m) k f g =
      ((N:ℂ)^(2*k))⁻¹ * ∑ a : Fin k → Fin N × Fin N,
        many (pairAv m) k (fun z => f (g * word r a z)) := by
  induction k generalizing g with
  | zero => simp [iter,many,word]
  | succ k ih =>
    let e : ((Fin N × Fin N) × (Fin k → Fin N × Fin N)) ≃
        (Fin (k+1) → Fin N × Fin N) := Fin.consEquiv (fun _ : Fin (k+1) => Fin N × Fin N)
    rw [iter_succ,← e.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
    have he (i j : Fin N) (a : Fin k → Fin N × Fin N) :
        many (pairAv m) (k+1) (fun z => f (g * word r (e ((i,j),a)) z)) =
        m (fun y => m (fun x => many (pairAv m) k (fun z =>
          f (g * cm (r i * (x : G)) (r j * (y : G)) * word r a z)))) := by
      change m (fun y => m (fun x => many (pairAv m) k (fun z =>
        f (g * word r (Fin.cons (i,j) a) (Fin.cons (x,y) z))))) = _
      simp only [word,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,mul_assoc]
    simp only [he,lift_eq,ih,Av.mul,Av.sum]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm (γ := Fin k → Fin N × Fin N)]
    simp_rw [Finset.sum_comm (γ := Fin k → Fin N × Fin N) (α := Fin N)]
    rw [Nat.mul_succ,pow_add,mul_inv, sq]
    ring

section rep
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
open Module LinearMap

def Nice (ρ : Representation ℂ G V) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g v, ‖ρ g v‖ ≤ C * ‖v‖

omit [Group G] in
lemma avg_vec {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (m : Av G) (f : G → W) :
    ∃ w, ∀ l : W →ₗ[ℂ] ℂ, l w = m (fun g => l (f g)) := by
  let a : Module.Dual ℂ (Module.Dual ℂ W) :=
    { toFun l := m (fun g => l (f g))
      map_add' := by intro l k; simp only [LinearMap.add_apply,Av.add]
      map_smul' := by intro c l; simp only [LinearMap.smul_apply,smul_eq_mul,Av.mul,RingHom.id_apply] }
  obtain ⟨w,hw⟩ := (Module.evalEquiv ℂ W).surjective a
  exact ⟨w, fun l => DFunLike.congr_fun hw l⟩

lemma op_bd (A : V →ₗ[ℂ] V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖A v‖ ≤ C * ‖v‖ :=
  ⟨‖A.toContinuousLinearMap‖,norm_nonneg _,fun v => A.toContinuousLinearMap.le_opNorm v⟩

variable {ρ : Representation ℂ G V} {m : Av G}

-- Average a conjugate in the finite-dimensional endomorphism space.
-- Its trace is unchanged and its commutant consists of scalars.
lemma schur [ρ.IsIrreducible] (hm : Sym m) (hρ : Nice ρ) (hp : 0 < finrank ℂ V)
    (A : Module.End ℂ V) (L : Module.End ℂ V →ₗ[ℂ] ℂ) :
    m (fun x => L (ρ x * A * ρ x⁻¹)) =
      (trace ℂ V A / (finrank ℂ V : ℂ)) * L 1 := by
  let F (x : G) := ρ x * A * ρ x⁻¹
  obtain ⟨B,hB⟩ := avg_vec m F
  have hh (g : G) : B ∘ₗ ρ g = ρ g ∘ₗ B := by
    ext v
    apply (Module.evalEquiv ℂ V).injective
    ext l
    let E (v : V) (l : V →ₗ[ℂ] ℂ) : Module.End ℂ V →ₗ[ℂ] ℂ := l.comp (applyₗ v)
    change E (ρ g v) l B = E v (l.comp (ρ g)) B
    rw [hB,hB]
    have hb : Bd (fun x => E (ρ g v) l (F x)) := by
      obtain ⟨C,hC,h⟩ := hρ
      obtain ⟨D,hD,h'⟩ := op_bd A
      refine ⟨‖l.toContinuousLinearMap‖ * (C * (D * (C * ‖ρ g v‖))),fun x => ?_⟩
      refine (l.toContinuousLinearMap.le_opNorm (ρ x (A (ρ x⁻¹ (ρ g v))))).trans ?_
      gcongr
      exact (h x _).trans (mul_le_mul_of_nonneg_left
        ((h' _).trans (mul_le_mul_of_nonneg_left (h _ _) hD)) hC)
    rw [← hm.left g _ hb]
    congr 1
    funext x
    change l (F (g*x) (ρ g v)) = l (ρ g (F x v))
    simp only [F,mul_inv_rev,map_mul,Module.End.mul_apply,ρ.inv_self_apply]
  let T : ρ.IntertwiningMap ρ := ⟨B,hh⟩
  obtain ⟨a,ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective T
  have he : B = a • (1 : Module.End ℂ V) := by
    rw [Representation.IntertwiningMap.algebraMap_apply] at ha
    exact congrArg Representation.IntertwiningMap.toLinearMap ha.symm
  have ht : trace ℂ V B = trace ℂ V A := by
    rw [hB]
    have h (x : G) : trace ℂ V (F x) = trace ℂ V A := by
      unfold F
      rw [trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,one_mul]
    simp only [h,hm.const]
  rw [← hB L,he,map_smul,smul_eq_mul]
  rw [he,map_smul,smul_eq_mul,trace_one] at ht
  rw [← ht,mul_div_cancel_right₀ a (Nat.cast_ne_zero.mpr hp.ne')]

omit [FiniteDimensional ℂ V] in
lemma trace_sum (A : Module.End ℂ V) (b : Module.Basis (Fin (finrank ℂ V)) ℂ V) :
    trace ℂ V A = ∑ i, b.coord i (A (b i)) := by
  simp only [trace_eq_matrix_trace ℂ b,Matrix.trace,Matrix.diag_apply,toMatrix_apply,
    Module.Basis.coord_apply]

lemma schur2 [ρ.IsIrreducible] (hm : Sym m) (hρ : Nice ρ) (hp : 0 < finrank ℂ V)
    (v : V) (l : V →ₗ[ℂ] ℂ) :
    m (fun y => trace ℂ V (ρ y) * l (ρ y⁻¹ v)) = l v / (finrank ℂ V : ℂ) := by
  let b := Module.finBasis ℂ V
  have h (i) :
      m (fun y => b.coord i (ρ y (b i)) * l (ρ y⁻¹ v)) =
      (l (b i) / (finrank ℂ V : ℂ)) * b.coord i v := by
    have hh := schur hm hρ hp (l.smulRight (b i)) ((b.coord i).comp (applyₗ v))
    rw [trace_smulRight] at hh
    change m (fun y => b.coord i (ρ y (l (ρ y⁻¹ v) • b i))) =
      (l (b i) / (finrank ℂ V : ℂ)) * b.coord i v at hh
    simp only [map_smul,smul_eq_mul] at hh
    simpa only [mul_comm (l _)] using hh
  simp_rw [fun y => trace_sum (ρ y) b, Finset.sum_mul,Av.sum,h]
  conv_rhs => rw [← b.sum_repr v,map_sum]
  simp only [map_smul,smul_eq_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.coord_apply]
  ring

lemma frob [ρ.IsIrreducible] (hm : Sym m) (hρ : Nice ρ) (hp : 0 < finrank ℂ V)
    (g : G) : step m ρ.character g = ρ.character g * (((finrank ℂ V : ℂ)^2)⁻¹) := by
  have h (y : G) :
      m (fun x => ρ.character (g * cm x y)) =
      (trace ℂ V (ρ y) / (finrank ℂ V : ℂ)) * trace ℂ V (ρ g * ρ y⁻¹) := by
    have he := schur hm hρ hp (ρ y)
      ((trace ℂ V).comp (LinearMap.mulLeftRight ℂ (ρ g,ρ y⁻¹)))
    change m (fun x => trace ℂ V (ρ g * (ρ x * ρ y * ρ x⁻¹) * ρ y⁻¹)) =
      _ * trace ℂ V (ρ g * 1 * ρ y⁻¹) at he
    simpa only [Representation.character,cm,map_mul,mul_one,mul_assoc] using he
  let b := Module.finBasis ℂ V
  unfold step
  simp_rw [h]
  have h' : m (fun y => trace ℂ V (ρ y) * trace ℂ V (ρ g * ρ y⁻¹)) =
      ρ.character g / (finrank ℂ V : ℂ) := by
    simp_rw [fun y => trace_sum (ρ g * ρ y⁻¹) b,Finset.mul_sum,Av.sum]
    rw [Representation.character,trace_sum (ρ g) b, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => schur2 hm hρ hp (b i) ((b.coord i).comp (ρ g))
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv,Av.rmul]
  rw [h']
  ring

def iterL (m : Av G) (k : ℕ) (g : G) : Av G where
  toFun f := iter m k f g
  map_add' f h := by
    induction k generalizing g with
    | zero => rfl
    | succ k ih => simp only [iter_succ,ih,Av.add]
  map_smul' c f := by
    induction k generalizing g with
    | zero => rfl
    | succ k ih => simp only [iter_succ,ih,RingHom.id_apply,smul_eq_mul,Av.mul]

-- The two diagonal blocks for an invariant subspace and any vector
-- space complement have characters adding up to the original one.
lemma blocks (hρ : Nice ρ) (S : Subrepresentation ρ)
    (Q : Submodule ℂ V) (h : IsCompl S.toSubmodule Q) :
    ∃ (σ : Representation ℂ G S.toSubmodule) (τ : Representation ℂ G Q),
      Nice σ ∧ Nice τ ∧ ρ.character = σ.character + τ.character := by
  let P := S.toSubmodule
  let p := P.projectionOnto Q h
  let q := Q.projectionOnto P h.symm
  have hs (v : V) : (p v : V) + (q v : V) = v :=
    Submodule.projection_add_projection_eq_self h v
  have hv (g : G) (v : V) : q (ρ g (q v)) = q (ρ g v) := by
    have he := congrArg (fun x => q (ρ g x)) (hs v)
    have hz : q (ρ g (p v)) = 0 := (Submodule.projectionOnto_apply_eq_zero_iff h.symm).mpr
      (S.apply_mem_toSubmodule g (p v).property)
    simpa only [map_add,hz,zero_add] using he
  let τ : Representation ℂ G Q :=
    { toFun g := q ∘ₗ ρ g ∘ₗ Q.subtype
      map_one' := by
        ext x : 1
        rw [map_one]
        exact Submodule.projectionOnto_apply_left h.symm x
      map_mul' := by
        intro g t
        ext x : 1
        rw [map_mul]
        exact (hv g (ρ t x)).symm }
  refine ⟨S.toRepresentation,τ,?_,?_,?_⟩
  · obtain ⟨C,hC,hb⟩ := hρ
    exact ⟨C,hC,fun g x => hb g x.val⟩
  · obtain ⟨C,hC,hb⟩ := hρ
    refine ⟨‖q.toContinuousLinearMap‖ * C, by positivity,fun g x => ?_⟩
    rw [mul_assoc]
    exact (q.toContinuousLinearMap.le_opNorm (ρ g x)).trans
      (mul_le_mul_of_nonneg_left (hb g _) (norm_nonneg _))
  · funext g
    have e : S.toRepresentation g = p ∘ₗ (ρ g ∘ₗ P.subtype) := by
      ext x : 1
      exact (Submodule.projectionOnto_apply_left h (S.toRepresentation g x)).symm
    change trace ℂ V (ρ g) = trace ℂ P (S.toRepresentation g) +
      trace ℂ Q (q ∘ₗ (ρ g ∘ₗ Q.subtype))
    rw [e,trace_comp_comm',trace_comp_comm' (g := q),← map_add]
    congr 1
    ext x
    exact (congrArg (ρ g) (hs x)).symm.trans (map_add _ _ _)

def rate (i : Fin N) : ℂ := (((i.val : ℂ)+1)^2)⁻¹

lemma decomp (hm : Sym m) (n : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W), Nice σ → finrank ℂ W = n → 0 < n → n ≤ N →
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = n ∧
      ∀ k : ℕ, iterL m k 1 σ.character = ∑ i, (w i : ℂ) * rate i ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ hσ hd hp hn
    by_cases hs : ∀ S : Subrepresentation σ, S = ⊥ ∨ S = ⊤
    · have nt : Nontrivial W := (Module.finrank_pos_iff (R := ℂ)).mp (hd ▸ hp)
      have : Nontrivial (Subrepresentation σ) := by
        refine ⟨⊥,⊤,fun h => ?_⟩
        exact bot_ne_top (α := Submodule ℂ W) (congrArg Subrepresentation.toSubmodule h)
      have : σ.IsIrreducible := ⟨hs⟩
      let j : Fin N := ⟨n-1,by omega⟩
      let w (i : Fin N) : ℝ := if j=i then n else 0
      refine ⟨w, fun i => by unfold w; split <;> simp,by simp [w],?_⟩
      have e : rate j = (((finrank ℂ W : ℂ)^2)⁻¹) := by
        unfold rate
        rw [← Nat.cast_add_one,show j.val+1 = finrank ℂ W by dsimp [j]; omega]
      have ht (k : ℕ) (g : G) : iter m k σ.character g = σ.character g * rate j ^ k := by
        induction k generalizing g with
        | zero => simp [iter]
        | succ k ih =>
          simp only [iter_succ,ih,Av.rmul]
          change step m σ.character g * _ = _
          rw [frob hm hσ (by omega),← e,pow_succ]
          ring
      intro k
      change iter m k σ.character 1 = _
      rw [ht,σ.char_one,hd]
      simp [w,apply_ite Complex.ofReal]
    push Not at hs
    obtain ⟨S,hs,ht⟩ := hs
    obtain ⟨Q,hQ⟩ := S.toSubmodule.exists_isCompl
    have h1 := Submodule.finrank_lt (s := S.toSubmodule) (fun h => ht
      (Subrepresentation.toSubmodule_injective h))
    have h2 := Submodule.finrank_add_eq_of_isCompl hQ
    have h3 : 0 < finrank ℂ S.toSubmodule := Nat.pos_of_ne_zero
      (fun h => hs (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h)))
    obtain ⟨α,β,ha,hb,he⟩ := blocks hσ S Q hQ
    obtain ⟨u,hu,us,ue⟩ := ih _ (show finrank ℂ S.toSubmodule < n by omega)
      α ha rfl h3 (by omega)
    obtain ⟨v,hv,vs,ve⟩ := ih _ (show finrank ℂ Q < n by omega)
      β hb rfl (by omega) (by omega)
    refine ⟨fun i => u i + v i,fun i => add_nonneg (hu _) (hv _),?_,?_⟩
    · rw [Finset.sum_add_distrib,us,vs,← Nat.cast_add,h2,hd]
    · intro k
      rw [he,map_add,ue,ve]
      simp only [Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

end rep

lemma phi_mul' (χ : Dual H) (x : G) (y : H) :
    phi χ (x * (y:G)) = phi χ x * (χ y : ℂ) := by
  by_cases hx : x ∈ H
  · have h := phi_in χ (⟨x,hx⟩ * y)
    rw [map_mul,Circle.coe_mul] at h
    simpa only [Subgroup.coe_mul,phi,dif_pos hx] using h
  · have h : x * (y : G) ∉ H := fun h => hx ((H.mul_mem_cancel_right y.property).mp h)
    simp [phi,h,hx]

lemma induced (hr : frame H r) (χ : Dual H) :
    ∃ ρ : Representation ℂ G (Fin N → ℂ), Nice ρ ∧
      ∀ g, ρ.character g = ∑ i, phi χ ((r i)⁻¹ * g * r i) := by
  let A (g : G) : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => phi χ ((r i)⁻¹*g*r j)
  have h1 : A 1 = 1 := by
    ext i j
    change phi χ (_ * 1 * _) = _
    rw [Matrix.one_apply,mul_one]
    split
    · next e => subst i; rw [inv_mul_cancel]; simpa using phi_in χ 1
    · next e =>
        exact dif_neg (fun h => e ((hr (r j)).unique h (by simp)))
  have h2 (g t : G) : A (g*t) = A g * A t := by
    ext i j
    obtain ⟨a,ha,hu⟩ := hr (t*r j)
    rw [Matrix.mul_apply,Finset.sum_eq_single a]
    · change phi χ _ = phi χ _ * phi χ _
      have h := phi_mul' χ ((r i)⁻¹*g*r a) ⟨_,ha⟩
      rw [← phi_in χ ⟨_,ha⟩] at h
      simpa only [← mul_assoc,mul_inv_cancel_right] using h
    · intro b _ hb
      have hn : (r b)⁻¹ * t * r j ∉ H := by rw [mul_assoc]; exact fun h => hb (hu b h)
      simp [A,phi,hn]
    · simp
  let ρ : Representation ℂ G (Fin N → ℂ) :=
    { toFun g := Matrix.toLin' (A g)
      map_one' := by rw [h1,Matrix.toLin'_one]; rfl
      map_mul' := by intro g t; rw [h2,Matrix.toLin'_mul]; rfl }
  refine ⟨ρ,⟨N,by positivity,?_⟩,?_⟩
  · intro g v
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)*‖v‖)).mpr
    intro i
    change ‖∑ j, A g i j * v j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖v‖) ?_).trans (by simp))
    intro j _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phi_norm χ _)).trans (norm_le_pi_norm v j)
  · intro g
    change LinearMap.trace ℂ _ (Matrix.toLin' (A g)) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin N))]
    change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' (A g))) = _
    rw [LinearMap.toMatrix'_toLin']
    rfl

variable {m : Av G}

lemma iter_good (hm : Good m) (k : ℕ) (g : G) : Good (iterL m k g) := by
  induction k generalizing g with
  | zero => exact ⟨fun c => rfl,fun h => h g⟩
  | succ k ih =>
    have h : iterL m (k+1) g = Av.comp m (fun y => Av.comp m
        fun x => iterL m k (g * cm x y)) := by
      ext f : 1
      exact iter_succ _ _ _ _
    rw [h]
    exact hm.comp fun _ => hm.comp fun _ => ih _

lemma iter_conj (hm : Sym m) (k : ℕ) (a g : G) (f : G → ℂ) (hf : Bd f) :
    iter m k (fun y => f (a*y*a⁻¹)) g = iter m k f (a*g*a⁻¹) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [iter_succ,ih]
    obtain ⟨C,hC⟩ := hf
    let t (x y : G) := iter m k f (a*g*a⁻¹ * cm x y)
    have hb (x y) : ‖t x y‖ ≤ C := (iter_good hm.toGood k _).bound hC
    have he (x y : G) : iter m k f (a*(g*cm x y)*a⁻¹) = t (a*x*a⁻¹) (a*y*a⁻¹) := by
      unfold t cm
      congr 1
      group
    simp_rw [he, fun y => hm.conj a (fun x => t x (a*y*a⁻¹)) ⟨C,fun _ => hb _ _⟩]
    exact hm.conj a (fun y => m (fun x => t x y)) ⟨C,fun _ => hm.bound fun _ => hb _ _⟩

lemma packet (hm : Sym m) (hN : 0 < N) (hr : frame H r) (χ : Dual H) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ∀ k, iterL m k 1 (phi χ) = ∑ i, (w i : ℂ) * rate i ^ k := by
  obtain ⟨ρ,hρ,he⟩ := induced hr χ
  obtain ⟨w,hw,hs,hh⟩ := decomp (N := N) hm N ρ hρ (by simp) hN le_rfl
  refine ⟨fun i => w i / N,fun i => ⟨by have := hw i; positivity,?_⟩,?_⟩
  · rw [div_le_one (by positivity),← hs]
    exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ _)
  intro k
  have ht (i : Fin N) :
      iterL m k 1 (fun g => phi χ ((r i)⁻¹*g*r i)) = iterL m k 1 (phi χ) := by
    simpa [iterL] using iter_conj hm k (r i)⁻¹ 1 (phi χ) ⟨1,phi_norm χ⟩
  have h := hh k
  rw [funext he, Av.sum] at h
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,← Finset.sum_div]
  rw [← h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

def delta (g : G) : ℂ := if g=1 then 1 else 0

lemma real_inv (n : ℕ) (z : ℂ) :
    (((n : ℂ)⁻¹) * z).re = (n : ℝ)⁻¹ * z.re := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
  simp

lemma moment (hN : 0 < N) [H.Normal] (hc : ∀ x y : H, x*y=y*x)
    (hr : frame H r) {u : Av H} (hu : Good u) (hi : ∀ a, Left u a)
    (hm : Sym (liftAv r u)) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k : ℕ,
      (∑ i, w i * ((((i.val : ℝ)+1)^2)⁻¹)^k) = (iter (liftAv r u) k delta 1).re ∧
      (iter (liftAv r u) k delta 1).re =
      (∑ a : Fin k → Fin N × Fin N,
        if (1:G) ∈ range (word (H := H) r a) then
          ((range (word (H := H) r a)).ncard : ℝ)⁻¹ else 0) / (N:ℝ)^(2*k) := by
  obtain ⟨D,hd,dhi⟩ := invariant (Dual H)
  choose w hw he using packet hm hN hr
  refine ⟨fun i => (D (fun χ => ↑(w χ i))).re,?_,?_⟩
  · intro i
    have h := re_dom hd (fun _ => 0) (fun χ => w χ i)
      (fun χ => by simpa using (hw χ i).1) (fun χ => (hw χ i).2)
    rwa [hd.const,Complex.zero_re] at h
  intro k
  let t := many (pairAv u) k
  have ht := many_ok (pair_ok hu hi).1 (pair_ok hu hi).2 k
  have hf (a : Fin k → Fin N × Fin N) :
      t (fun z => delta (word r a z)) = prob (range (word (H := H) r a)) :=
    fiber ht.1 ht.2 (word_aff hc a)
  constructor
  · have H1 (χ : Dual H) :
        iter (liftAv r u) k (phi χ) 1 = ∑ i, (w χ i : ℂ) * rate i ^ k := he χ k
    have H2 (i : Fin N) :
        rate i ^ k = Complex.ofReal (((((i.val:ℝ)+1)^2)⁻¹)^k) := by simp [rate]
    trans (D (fun χ => iter (liftAv r u) k (phi χ) 1)).re
    · simp only [H1,Av.sum,Av.rmul,H2,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
    simp only [expand,one_mul,Av.mul,Av.sum]
    rw [← Nat.cast_pow,real_inv,real_inv,Complex.re_sum,Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show many (pairAv u) k = t from rfl,hf]
    exact fourier_fiber hc hd dhi ht.1 ht.2 (word_aff hc a)
  · rw [expand,← Nat.cast_pow,real_inv,Complex.re_sum, Nat.cast_pow,div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [one_mul,show many (pairAv u) k = t from rfl,hf,prob]
    split <;> simp

lemma real_mean {X : Type} {m : Av X} (hm : Good m) (f : X → ℂ) (hf : Bd f) :
    (m (fun x => (f x).re)).re = (m f).re := by
  obtain ⟨C,hC⟩ := hf
  let u (x : X) : ℂ := (f x).im
  have hb (t : ℝ) : 2*t*(m u).im ≤ C^2 := by
    have hh : ‖m (fun x => u x + t * Complex.I)‖ ≤ Real.sqrt (C^2 + t^2) := by
      apply hm.bound
      intro x
      rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]
      apply Real.sqrt_le_sqrt
      simp only [u,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
      rw [Complex.sq_norm,Complex.normSq_apply] at h
      nlinarith [sq_nonneg (f x).re]
    have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [Real.sq_sqrt (by positivity),Av.add,hm.const,Complex.sq_norm,Complex.normSq_apply] at h
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] at h
    nlinarith [sq_nonneg (m u).re,sq_nonneg (m u).im]
  have h0 : (m u).im = 0 := by
    by_contra hn
    have h := hb ((C^2+1) / (2*(m u).im))
    rw [show 2 * ((C^2+1)/(2*(m u).im)) * (m u).im = C^2+1 by field_simp] at h
    linarith
  have hh : m (fun x => ((f x).re : ℂ)) + m u * Complex.I = m f := by
    rw [← Av.rmul,← Av.add]
    congr 1
    funext x
    exact Complex.re_add_im (f x)
  rw [← hh,Complex.add_re,Complex.mul_re,h0,Complex.I_re]
  ring

section gram
open UniformSpace
open scoped RealInnerProductSpace

variable {Y : Type} [Group Y] {K : (Y × Bool) → (Y × Bool) → ℂ}

abbrev Formal (Y : Type) := (Y × Bool) →₀ ℝ

def gram (K : (Y × Bool) → (Y × Bool) → ℂ) :
    Formal Y →ₗ[ℝ] Formal Y →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x =>
    Finsupp.linearCombination ℝ fun y => (K x y).re

omit [Group Y] in
lemma gram_eq (v w : Formal Y) : gram K v w =
    ∑ x ∈ v.support, ∑ y ∈ w.support, v x * w y * (K x y).re := by
  simp only [gram,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma gram_pos (hk : PositiveInvariantKernel K) (v : Formal Y) : 0 ≤ gram K v v := by
  let e := (Fintype.equivFin v.support).symm
  have he (f : Y × Bool → ℝ) :
      ∑ i, f (e i) = ∑ i ∈ v.support, f i :=
    (e.sum_comp (fun i => f i)).trans (Finset.sum_attach _ f)
  have h := hk.2.2 _ (fun i => e i) (fun i => v (e i))
  simp only [Complex.re_sum,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,mul_zero,zero_mul,add_zero,sub_zero] at h
  rw [gram_eq,← he]
  simp_rw [← he]
  exact h

def shift (a : Y) : Formal Y →ₗ[ℝ] Formal Y :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single (a*p.1,p.2) 1

lemma gram_shift (hk : PositiveInvariantKernel K) (a : Y) (x y : Formal Y) :
    gram K (shift a x) (shift a y) = gram K x y := by
  have he : (LinearMap.llcomp ℝ (Formal Y) (Formal Y) ℝ).flip (shift a) ∘ₗ
      ((gram K).comp (shift a)) = gram K := by
    ext i j
    change gram K (shift a (Finsupp.single i 1)) (shift a (Finsupp.single j 1)) =
      gram K (Finsupp.single i 1) (Finsupp.single j 1)
    simp only [shift,gram,Finsupp.linearCombination_single,one_smul,hk.2.1]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

lemma realize (hk : PositiveInvariantKernel K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (v : Y × Bool → E) (U : Y → E →L[ℝ] E),
      (∀ x y, ⟪v x,v y⟫ = (K x y).re) ∧
      (∀ a x, U a (v x) = v (a*x.1,x.2)) ∧
      (∀ a x, ‖U a x‖ = ‖x‖) ∧ (∀ a x y, ⟪U a x,y⟫ = ⟪x,U a⁻¹ y⟫) := by
  let c : PreInnerProductSpace.Core ℝ (Formal Y) := {
    inner x y := gram K x y
    conj_inner_symm x y := by
      change gram K y x = gram K x y
      rw [gram_eq,gram_eq,Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hk.1 j i,Complex.star_def,Complex.conj_re,mul_comm (y j)]
    re_inner_nonneg x := gram_pos hk x
    add_left x y z := by rw [map_add]; rfl
    smul_left x y r := by rw [map_smul]; rfl
  }
  let : SeminormedAddCommGroup (Formal Y) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (Formal Y) _ _ _ c
  let : InnerProductSpace ℝ (Formal Y) := InnerProductSpace.ofCore c
  let E := Completion (Formal Y)
  let J : Formal Y →L[ℝ] E := Completion.toComplL
  have he (x y : Formal Y) : ⟪J x,J y⟫ = gram K x y := Completion.inner_coe x y
  have hn (x : Formal Y) : ‖J x‖ = ‖x‖ := Completion.norm_coe x
  have hshift (a : Y) (x : Formal Y) : ‖J (shift a x)‖ = ‖x‖ := by
    rw [← hn x,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he,he,gram_shift hk]
  let u (a : Y) : Formal Y →L[ℝ] E := (J.toLinearMap.comp (shift a)).mkContinuous 1
    (fun x => by rw [one_mul]; exact (hshift a x).le)
  let U (a : Y) := (u a).extend J
  have hu (a : Y) (x : Formal Y) : U a (J x) = J (shift a x) :=
    (u a).extend_eq (e := J) Completion.denseRange_coe (Completion.isUniformInducing_coe _) x
  let v (p : Y × Bool) := J (Finsupp.single p 1)
  refine ⟨E,inferInstance,inferInstance,inferInstance,v,U,?_,?_,?_,?_⟩
  · intro x y
    simp only [v,he,gram,Finsupp.linearCombination_single,one_smul]
  · intro a x
    simp only [v,hu,shift,Finsupp.linearCombination_single,one_smul]
  · intro a x
    refine Completion.induction_on x (isClosed_eq (U a).continuous.norm continuous_norm)
      (fun z => ?_)
    change ‖U a (J z)‖ = ‖J z‖
    rw [hu,hshift,hn]
  · intro a x y
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
      (fun z w => ?_)
    change ⟪U a (J z),J w⟫ = ⟪J z,U a⁻¹ (J w)⟫
    have hi : shift a ∘ₗ shift a⁻¹ = LinearMap.id := by
      ext p
      simp [shift]
    rw [hu,hu,he,he,← gram_shift hk a z (shift a⁻¹ w)]
    rw [show shift a (shift a⁻¹ w) = w from DFunLike.congr_fun hi w]

end gram

open scoped RealInnerProductSpace
section op
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SC (T : E →ₗ[ℝ] E) :=
  (∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) ∧ (∀ v, ‖T v‖ ≤ ‖v‖)

def flipPair (x : G) := (x,x⁻¹)

lemma operator [CompleteSpace E] (hm : Sym m) (U : G × G → E →L[ℝ] E)
    (hn : ∀ a x, ‖U a x‖ = ‖x‖) (ha : ∀ a x y, ⟪U a x,y⟫ = ⟪x,U a⁻¹ y⟫) :
    ∃ T : E →ₗ[ℝ] E, SC T ∧
      ∀ x y, ⟪T x,y⟫ = (m (fun g => ↑⟪U (flipPair g) x,y⟫)).re := by
  let b (x y : E) := (m (fun g => ↑⟪U (flipPair g) x,y⟫)).re
  have hb (x y : E) : |b x y| ≤ ‖x‖ * ‖y‖ := by
    refine (Complex.abs_re_le_norm _).trans (hm.bound ?_)
    intro g
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hn])
  let f (x : E) : E →ₗ[ℝ] ℝ :=
    { toFun := b x
      map_add' := by intro y z; simp only [b,inner_add_right,Complex.ofReal_add,Av.add,Complex.add_re]
      map_smul' := by
        intro c y
        simp only [b,real_inner_smul_right,Complex.ofReal_mul,Av.mul,Complex.mul_re,
          Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,RingHom.id_apply,smul_eq_mul] }
  let F (x : E) := (f x).mkContinuous ‖x‖ (fun y => by rw [Real.norm_eq_abs]; exact hb x y)
  let t (x : E) := (InnerProductSpace.toDual ℝ E).symm (F x)
  have ht (x y : E) : ⟪t x,y⟫ = b x y := InnerProductSpace.toDual_symm_apply
  have hs (x y : E) : ⟪t x,y⟫ = ⟪x,t y⟫ := by
    rw [real_inner_comm (t y),ht,ht]
    have hb' : Bd (fun g => (↑⟪U (flipPair g) y,x⟫ : ℂ)) := by
      refine ⟨‖y‖*‖x‖,fun g => ?_⟩
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hn])
    unfold b
    rw [← hm.inv _ hb']
    congr 2
    funext g
    rw [ha,real_inner_comm]
    simp [flipPair]
  let T : E →ₗ[ℝ] E :=
    { toFun := t
      map_add' := by
        intro x y
        exact ext_inner_right ℝ fun w => by simp only [inner_add_left,hs]
      map_smul' := by
        intro c x
        exact ext_inner_right ℝ fun w => by simp only [real_inner_smul_left,hs,RingHom.id_apply] }
  refine ⟨T,⟨hs,?_⟩,ht⟩
  intro x
  have hh := (le_abs_self _).trans (hb x (t x))
  rw [← ht,real_inner_self_eq_norm_sq] at hh
  change ‖t x‖ ≤ ‖x‖
  nlinarith [norm_nonneg x]

lemma delta_bd (hm : Good m) (k : ℕ) : ∀ x, ‖iter m k delta x‖ ≤ 1 := by
  intro x
  exact (iter_good hm k x).bound (f := delta) (C := 1) (by intro y; unfold delta; split <;> simp)

lemma rotate (hm : Sym m) (k : ℕ) (a b : G) :
    iter m k delta (a*b) = iter m k delta (b*a) := by
  have h := iter_conj hm k a (b*a) delta ⟨1,by intro y; unfold delta; split <;> simp⟩
  have he : (fun y => delta (a*y*a⁻¹)) = delta := by
    funext y
    have hiff : a*y*a⁻¹ = 1 ↔ y=1 := by rw [mul_inv_eq_one,mul_eq_left]
    simp only [delta,hiff]
  rw [he, ← mul_assoc,mul_inv_cancel_right] at h
  exact h.symm

-- Two translations insert a commutator. After a cyclic rotation the
-- new variables are y⁻¹ b x y and a y, so no exchange of means is needed.
lemma pair_step (hm : Sym m) (k : ℕ) (a b : G) :
    m (fun y => m (fun x => iter m k delta ((x*(y*a)) * (x⁻¹*(y⁻¹*b))))) =
      iter m (k+1) delta (a*b) := by
  let f := iter m k delta
  have h (y x : G) :
      f (x*(y*a) * (x⁻¹*(y⁻¹*b))) = f (a*b * cm (y⁻¹*b*x*y) (a*y)) := by
    rw [show x*(y*a) * (x⁻¹*(y⁻¹*b)) = x*(y*a)*x⁻¹*(y⁻¹*b) by group]
    unfold f
    rw [rotate hm k _ (y⁻¹*b),rotate hm k (a*b)]
    unfold cm
    congr 1
    group
  let q (y x : G) := f (a*b * cm x y)
  have hq (y) : Bd (q y) := ⟨1,fun _ => delta_bd hm.toGood _ _⟩
  have he (y : G) : m (fun x => f (x*(y*a) * (x⁻¹*(y⁻¹*b)))) = m (q (a*y)) := by
    simp_rw [h]
    exact (hm.left (y⁻¹*b) _ ((hq (a*y)).comp (fun x => x*y))).trans
      (hm.right y _ (hq (a*y)))
  rw [iter_succ]
  change m (fun y => m (fun x => f (x*(y*a) * (x⁻¹*(y⁻¹*b))))) = _
  simp_rw [he]
  exact hm.left a (fun y => m (q y)) ⟨1,fun y => hm.bound fun x => delta_bd hm.toGood _ _⟩

lemma odd_coeff (hm : Sym m) {T : E →ₗ[ℝ] E} (v : G × G → E) (w : E)
    (hT : ∀ p z, ⟪T (v p),z⟫ = (m (fun g => ↑⟪v (flipPair g * p),z⟫)).re)
    (hS : SC T) (hv : ∀ a b, ⟪v (a,b),w⟫ = (delta (a*b)).re) (k : ℕ) :
    ⟪(T^(2*k+1)) (v 1),w⟫ = (iter m k delta 1).re := by
  have hs (n : ℕ) (x y) : ⟪(T^n) x,y⟫ = ⟪x,(T^n) y⟫ := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,hS.1,ih,← Module.End.mul_apply,← pow_succ,pow_succ']
  have ht (n : ℕ) (p) : ⟪(T^(n+1)) (v p),w⟫ =
      (m (fun g => ↑⟪(T^n) (v (flipPair g*p)),w⟫)).re := by
    rw [pow_succ,Module.End.mul_apply,hs,hT]
    simp_rw [hs]
  have he (n : ℕ) (a b : G) :
      ⟪(T^(2*n)) (v (a,b)),w⟫ = (iter m n delta (a*b)).re := by
    induction n generalizing a b with
    | zero => simpa only [Nat.mul_zero,pow_zero,Module.End.one_apply] using! hv a b
    | succ n ih =>
      rw [Nat.mul_succ,ht]
      simp only [flipPair,Prod.mk_mul_mk,ht,ih]
      have hr (y : G) := real_mean hm.toGood
        (fun x => iter m n delta (x*(y*a)*(x⁻¹*(y⁻¹*b)))) ⟨1,fun _ => delta_bd hm.toGood _ _⟩
      simp_rw [hr]
      rw [real_mean hm.toGood _ ⟨1,fun y => hm.bound fun x => delta_bd hm.toGood _ _⟩,pair_step hm]
  rw [ht]
  simp only [mul_one,flipPair,he,mul_inv_cancel,hm.const,Complex.ofReal_re]

def boost (t : ℝ) := 3/2*t - 1/2*t^3

lemma boost_limit (t : ℝ) (hp : 0 < t) (ht : t ≤ 1) :
    Tendsto (fun n : ℕ => boost^[n] t) atTop (𝓝 1) := by
  let f (n : ℕ) := boost^[n] t
  have step (n) : f (n+1) = boost (f n) := Function.iterate_succ_apply' boost n t
  have gain (y : ℝ) (hy : 0 < y) (h : y ≤ 1) : y ≤ boost y ∧ boost y ≤ 1 := by
    unfold boost
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y*(1+y) by positivity)]
    · nlinarith [mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 2+y by positivity)]
  have h (n : ℕ) : 0 < f n ∧ f n ≤ 1 := by
    induction n with
    | zero => exact ⟨hp,ht⟩
    | succ n ih =>
      rw [step]
      exact ⟨ih.1.trans_le (gain _ ih.1 ih.2).1,(gain _ ih.1 ih.2).2⟩
  have mono : Monotone f := monotone_nat_of_le_succ (fun n => by
    rw [step]; exact (gain _ (h n).1 (h n).2).1)
  let b := ⨆ n, f n
  have lim : Tendsto f atTop (𝓝 b) := tendsto_atTop_ciSup mono
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (h n).2⟩

  have hc : Continuous boost := by unfold boost; fun_prop
  have hb : b = boost b := tendsto_nhds_unique_of_eventuallyEq
    (lim.comp (tendsto_add_atTop_nat 1)) ((hc.tendsto _).comp lim) (Eventually.of_forall step)
  have hpos : 0 < b := (h 0).1.trans_le (mono.ge_of_tendsto lim 0)
  have h1 : b = 1 := by
    unfold boost at hb
    have h0 : b*(b+1)*(b-1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
  rwa [h1] at lim

def B (T : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  (3/2 : ℝ) • (1 : E →ₗ[ℝ] E) - (1/2 : ℝ) • (T*T)

lemma b_apply (T : E →ₗ[ℝ] E) (x : E) : B T x =
    (3/2 : ℝ) • x - (1/2 : ℝ) • T (T x) := rfl

-- For a symmetric contraction the defect of the cubic is controlled
-- by applying contractivity to x - T²x.
lemma boost_SC {T : E →ₗ[ℝ] E} (h : SC T) : SC (B T * T) := by
  constructor
  · intro x y
    simp only [Module.End.mul_apply,b_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,h.1]
  intro x
  have he (z : E) : ⟪z,T (T z)⟫ = ‖T z‖^2 := by rw [← h.1,real_inner_self_eq_norm_sq]
  let u := x - T (T x)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h.2 u) 2
  have h2 := sq_nonneg ‖u‖
  simp only [u,map_sub,norm_sub_sq_real,he] at h1 h2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Module.End.mul_apply,b_apply,norm_sub_sq_real,norm_smul,norm_smul,
    real_inner_smul_left,real_inner_smul_right,he,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 3/2),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

def DataOp (x y : E) (c t : Fin N → ℝ) (T : E →ₗ[ℝ] E) :=
  SC T ∧ ∀ k : ℕ, ⟪(T^(2*k+1)) x,y⟫ = ∑ i, c i * (t i)^(2*k+1)

lemma boost_data {x y : E} {c t : Fin N → ℝ} {T : E →ₗ[ℝ] E}
    (h : DataOp x y c t T) : DataOp x y c (fun i => boost (t i)) (B T * T) := by
  have comm : Commute (B T) T := by
    unfold Commute SemiconjBy
    ext v
    simp only [Module.End.mul_apply,b_apply,map_sub,map_smul]
  let d (i : Fin N) := (3/2 : ℝ) - (1/2 : ℝ) * (t i)^2
  have hh (n k : ℕ) :
      ⟪((B T)^n * T^(2*k+1)) x,y⟫ =
      ∑ i, c i * (t i)^(2*k+1) * (d i)^n := by
    induction n generalizing k with
    | zero => simpa using h.2 k
    | succ n ih =>
      have e : (B T)^(n+1) * T^(2*k+1) =
          (3/2 : ℝ) • ((B T)^n * T^(2*k+1)) -
          (1/2 : ℝ) • ((B T)^n * T^(2*(k+1)+1)) := by
        rw [pow_succ,mul_assoc,(show 2*(k+1)+1 = 2+(2*k+1) by omega),pow_add T 2,sq]
        conv_lhs => arg 2; arg 1; unfold B
        rw [sub_mul,smul_mul_assoc,one_mul,smul_mul_assoc,mul_sub,mul_smul_comm,mul_smul_comm]
      rw [e, LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,inner_sub_left,
        real_inner_smul_left,real_inner_smul_left,ih,ih,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ,show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add,pow_succ (d i)]
      unfold d
      ring
  refine ⟨boost_SC h.1,fun k => ?_⟩
  rw [comm.mul_pow,hh]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [show boost (t i) = t i * d i by unfold boost d; ring,mul_pow,mul_assoc]

lemma data_bound {x y : E} {c t : Fin N → ℝ} {T : E →ₗ[ℝ] E}
    (h : DataOp x y c t T) (ht : ∀ i, 0 < t i ∧ t i ≤ 1) :
    ∑ i, c i ≤ ‖x‖ * ‖y‖ := by
  have aux (n : ℕ) : ∃ S, DataOp x y c (fun i => boost^[n] (t i)) S := by
    induction n with
    | zero => exact ⟨T,h⟩
    | succ n ih =>
      obtain ⟨S,hS⟩ := ih
      simp only [Function.iterate_succ_apply']
      exact ⟨_,boost_data hS⟩
  have hl : Tendsto (fun n : ℕ => ∑ i, c i * boost^[n] (t i)) atTop (𝓝 (∑ i, c i)) := by
    apply tendsto_finsetSum
    intro i _
    simpa using (boost_limit (t i) (ht i).1 (ht i).2).const_mul (c i)
  apply le_of_tendsto' hl
  intro n
  obtain ⟨S,hS⟩ := aux n
  have e := hS.2 0
  simp only [Nat.mul_zero,zero_add,pow_one] at e
  rw [← e]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hS.1.2 _) (norm_nonneg _)))

end op

lemma lower_bound (hm : Sym m) (w : Fin N → ℝ)
    (hw : ∀ k : ℕ, (∑ i, w i * ((((i.val : ℝ)+1)^2)⁻¹)^k) = (iter m k delta 1).re) :
    ENNReal.ofReal (∑ i, w i * ((i.val : ℝ)+1)) ≤
      stieltjesNorm (antiDiagonalIndicator (G := G)) := by
  apply le_sInf
  rintro C ⟨hC,K,hk,hf,hv⟩
  obtain ⟨E,inst1,inst2,inst3,v,U,he,hu,hn,ha⟩ := realize hk
  obtain ⟨T,hS,hT⟩ := operator hm U hn ha
  let p (a : G × G) := v (a,true)
  let q := v (1,false)
  have hh (a b : G) : ⟪p (a,b),q⟫ = (delta (a*b)).re := by
    unfold p q
    rw [he,hk.1,Complex.star_def,Complex.conj_re,hf]
    have hiff : b = a⁻¹ ↔ a*b = 1 := by rw [mul_eq_one_iff_inv_eq,eq_comm]
    simp only [antiDiagonalIndicator,delta,hiff]
  have ht (a : G × G) (z : E) :
      ⟪T (p a),z⟫ = (m (fun g => ↑⟪p (flipPair g*a),z⟫)).re := by
    simp only [p,hT,hu]
  let t (i : Fin N) := ((i.val:ℝ)+1)⁻¹
  let c (i : Fin N) := w i * ((i.val:ℝ)+1)
  have hdata : DataOp (p 1) q c t T := by
    refine ⟨hS,fun k => ?_⟩
    rw [odd_coeff hm p q ht hS hh,← hw]
    apply Finset.sum_congr rfl
    intro i _
    unfold c t
    rw [pow_succ _ (2*k),pow_mul,inv_pow _ 2]
    field_simp
  have hle := data_bound hdata (fun i => by
    unfold t
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by simp)⟩)
  have hc (b : Bool) : ‖v (1,b)‖^2 ≤ C.toReal := by
    rw [← real_inner_self_eq_norm_sq,he]
    exact (ENNReal.ofReal_le_iff_le_toReal hC.ne).mp (hv b)
  apply (ENNReal.ofReal_le_iff_le_toReal hC.ne).mpr
  refine hle.trans ?_
  unfold p q
  nlinarith [hc true,hc false,sq_nonneg (‖v (1,false)‖ - ‖v (1,true)‖)]

end HThree

theorem OMA.solution : OMA.R_arxiv_2507_05243_R1.H3 := by
  intro G _ N H r hN hn hc hr
  obtain ⟨u,hu,hi,hm⟩ := HThree.symmAv hN hc hr
  obtain ⟨w,hw,he⟩ := HThree.moment hN hc hr hu hi hm
  exact ⟨w,hw,fun k => (he k.val).1.trans (he k.val).2,
    HThree.lower_bound hm w (fun k => (he k).1)⟩
