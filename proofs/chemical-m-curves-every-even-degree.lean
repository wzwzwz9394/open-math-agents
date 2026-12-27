import OMAStatements.S_chemical_m_curves_every_even_degree

/-!
# Chemical M-curves in every even degree from six onward

The construction answers the question of Plesa, Erban, Gasull and Craciun
(arXiv:2611.40065) in the affirmative. Start with a constant form in degree
zero or an ellipse in degree two. Given a degree-d form D and a conic C,
replace the doubled-conic product C²D by C²D + tCP + t²Q. The four-degree
step yields the two residue classes of even degrees.

On the conic, the discriminant P² − 4DQ has one distinguished nonnegative
interval and 2d+3 secondary intervals. The root and sign arguments are in
Samples.construct. A compact change of variable separates the old curve
from the two new branches. Cutting along the conic labels the contacts.
The compact sets on both sides of the cut persist under perturbation,
and rejoining them gives the component count.

Important intermediate results include Deform.increment for the new
components, Projective.small_step for global confinement, and
Projective.Ready.grow for the induction. Projective.Ready.witness checks
degree, coefficients, smoothness, the exact cardinality and positivity
in the original coordinates. All these namespaces lie inside Ovals.
-/

section ModuleCover
/-!
A finite collection of disjoint compact connected sets is exactly the
component decomposition of its union. An equivalent gluing criterion
allows each set to be presented by finitely many compact arcs.
-/
open Set
namespace Ovals
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {ι : Type*} [Finite ι] {Z : Set X}

structure Cover (Z : Set X) (ι : Type*) where
  part : ι → Set X
  compact : ∀ i, IsCompact (part i)
  connected : ∀ i, IsConnected (part i)
  separate : ∀ {i j x}, x ∈ part i → x ∈ part j → i = j
  cover : Z = ⋃ i, part i

namespace Cover
variable (H : Cover Z ι)

lemma inside (i : ι) : H.part i ⊆ Z := by
  intro x hx
  have hx' : x ∈ ⋃ j, H.part j := mem_iUnion.mpr ⟨i, hx⟩
  exact H.cover.symm ▸ hx'

lemma index {x : X} (hx : x ∈ Z) : ∃ i, x ∈ H.part i := by
  have hh : x ∈ ⋃ j, H.part j := H.cover ▸ hx
  exact mem_iUnion.mp hh

lemma injective : Function.Injective H.part := by
  intro i j e
  obtain ⟨x,hx⟩ := (H.connected i).nonempty
  exact H.separate hx (e ▸ hx)

theorem component {i : ι} {x : X} (hx : x ∈ H.part i) :
    connectedComponentIn Z x = H.part i := by
  classical
  have hz := H.inside i hx
  refine Subset.antisymm ?_ ((H.connected i).isPreconnected.subset_connectedComponentIn hx (H.inside i))
  let others := ⋃ j : {j // j ≠ i}, H.part j.val
  have hc : IsClosed others := isClosed_iUnion_of_finite fun j => (H.compact j.val).isClosed
  have total : Z ⊆ H.part i ∪ others := by
    intro y hy
    obtain ⟨j,hj⟩ := H.index hy
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  intro y hy
  by_contra ne
  have ho := (total (connectedComponentIn_subset Z x hy)).resolve_left ne
  obtain ⟨z, _, hi, hj⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_connectedComponentIn (F := Z) (x := x))
    _ _ (H.compact i).isClosed hc ((connectedComponentIn_subset Z x).trans total)
    ⟨x,mem_connectedComponentIn hz,hx⟩ ⟨y,hy,ho⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hj
  exact j.property (H.separate hj hi)

theorem all_components : {C | ∃ x ∈ Z, C = connectedComponentIn Z x} = range H.part := by
  ext C
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := H.index hx
    exact ⟨i,(H.component hi).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := (H.connected i).nonempty
    exact ⟨x,H.inside i hx,(H.component hx).symm⟩

theorem count : (range H.part).encard = ENat.card ι := by
  rw [← image_univ, H.injective.encard_image, encard_univ]

/-- A continuous injection on the union transports the entire decomposition. -/
def transport {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : ContinuousOn f Z) (hi : InjOn f Z) : Cover (f '' Z) ι where
  part i := f '' H.part i
  compact i := (H.compact i).image_of_continuousOn (hf.mono (H.inside i))
  connected i := (H.connected i).image f (hf.mono (H.inside i))
  separate := by
    rintro i j _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have he := hi (H.inside j hy) (H.inside i hx) e
    exact H.separate hx (he ▸ hy)
  cover := by
    have e := congrArg (Set.image f) H.cover
    rwa [image_iUnion] at e

end Cover

/-- Arcs joined along a connected incidence graph form one connected part.
The indexing types may have different sizes for different parts. -/
def glue {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, Nonempty (κ i)]
    (arc : ∀ i, κ i → Set X)
    (hc : ∀ i k, IsCompact (arc i k)) (hr : ∀ i k, IsConnected (arc i k))
    (paths : ∀ i k l, Relation.ReflTransGen
      (fun a b => (arc i a ∩ arc i b).Nonempty) k l)
    (sep : ∀ {i j k l x}, x ∈ arc i k → x ∈ arc j l → i = j)
    (cover : Z = ⋃ i, ⋃ k, arc i k) : Cover Z ι where
  part i := ⋃ k, arc i k
  compact i := isCompact_iUnion (hc i)
  connected i := IsConnected.iUnion_of_reflTransGen (hr i) (paths i)
  separate := by
    intro i j x hi hj
    obtain ⟨k,hk⟩ := mem_iUnion.mp hi
    obtain ⟨l,hl⟩ := mem_iUnion.mp hj
    exact sep hk hl
  cover := cover

end Ovals
end ModuleCover

section ModuleArc
/-!
A compact planar strip with exactly one zero in each vertical fibre has
connected zero locus. The proof uses the closed-set characterization of
connectedness to avoid choosing a root function or a system of local inverses.
-/
open Set
namespace Ovals

theorem connected_of_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} (hk : IsCompact K) {π : X → Y} (hf : ContinuousOn π K)
    (hi : InjOn π K) (h : IsConnected (π '' K)) : IsConnected K := by
  refine ⟨h.nonempty.of_image, isPreconnected_closed_iff.mpr ?_⟩
  intro S T hS hT sub h1 h2
  let A := π '' (K ∩ S)
  let B := π '' (K ∩ T)
  have hA : IsClosed A := ((hk.inter_right hS).image_of_continuousOn
      (hf.mono inter_subset_left)).isClosed
  have hB : IsClosed B := ((hk.inter_right hT).image_of_continuousOn
      (hf.mono inter_subset_left)).isClosed
  have hab : π '' K ⊆ A ∪ B := by
    rintro _ ⟨x,hx,rfl⟩
    rcases sub hx with hu | hv
    · exact Or.inl ⟨x,⟨hx,hu⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,hv⟩,rfl⟩
  obtain ⟨x,hx,xs⟩ := h1
  obtain ⟨y,hy,yt⟩ := h2
  obtain ⟨_,_,⟨p,⟨hp,ps⟩,ep⟩,⟨q,⟨hq,qt⟩,eq⟩⟩ :=
    isPreconnected_closed_iff.mp h.isPreconnected A B hA hB hab
      ⟨π x,mem_image_of_mem π hx,⟨x,⟨hx,xs⟩,rfl⟩⟩
      ⟨π y,mem_image_of_mem π hy,⟨y,⟨hy,yt⟩,rfl⟩⟩
  have e := hi hq hp (eq.trans ep.symm)
  exact ⟨p,hp,ps,e ▸ qt⟩

abbrev Plane := ℝ × ℝ

def strip (I : Set ℝ) (c d : ℝ) (F : Plane → ℝ) : Set Plane :=
  (I ×ˢ Icc c d) ∩ {p | F p = 0}

theorem compact_strip {I : Set ℝ} {c d : ℝ} {F : Plane → ℝ}
    (hI : IsCompact I) (hF : Continuous F) : IsCompact (strip I c d F) :=
  (hI.prod isCompact_Icc).inter_right (isClosed_eq hF continuous_const)

theorem arc {I : Set ℝ} {c d : ℝ} {F : Plane → ℝ}
    (hI : IsCompact I) (hc : IsConnected I)
    (hF : Continuous F) (hd : c ≤ d)
    (sign : ∀ x ∈ I, (F (x,c) ≤ 0 ∧ 0 ≤ F (x,d)) ∨ (F (x,d) ≤ 0 ∧ 0 ≤ F (x,c)))
    (unique : ∀ x ∈ I, ∀ y ∈ Icc c d, ∀ z ∈ Icc c d,
      F (x,y) = 0 → F (x,z) = 0 → y = z) :
    IsConnected (strip I c d F) ∧ Prod.fst '' strip I c d F = I := by
  have proj : Prod.fst '' strip I c d F = I := by
    ext x
    constructor
    · rintro ⟨p,⟨hp,_⟩,rfl⟩
      exact hp.1
    · intro hx
      have hcont : ContinuousOn (fun y => F (x,y)) (Icc c d) :=
        (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hz : 0 ∈ (fun y => F (x,y)) '' Icc c d := by
        rcases sign x hx with h | h
        · exact intermediate_value_Icc hd hcont h
        · exact intermediate_value_Icc' hd hcont h
      obtain ⟨y,hy,he⟩ := hz
      exact ⟨(x,y),⟨⟨hx,hy⟩,he⟩,rfl⟩
  refine ⟨connected_of_projection (compact_strip hI hF) continuous_fst.continuousOn
    ?_ (by rw [proj]; exact hc),proj⟩
  rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,h1⟩ ⟨z,w⟩ ⟨⟨_,hw⟩,h2⟩ e
  change x = z at e
  subst z
  exact Prod.ext rfl (unique x hx y hy w hw h1 h2)

/-- A strictly monotone fibre satisfies the uniqueness hypothesis for an arc. -/
theorem unique_fibre {I : Set ℝ} {c d : ℝ} {F : Plane → ℝ}
    (hmono : ∀ x ∈ I, StrictMonoOn (fun y => F (x,y)) (Icc c d) ∨
      StrictAntiOn (fun y => F (x,y)) (Icc c d)) :
    ∀ x ∈ I, ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, F (x,y) = 0 → F (x,z) = 0 → y = z := by
  intro x hx y hy z hz e f
  rcases hmono x hx with h | h
  · exact h.injOn hy hz (e.trans f.symm)
  · exact h.injOn hy hz (e.trans f.symm)

end Ovals
end ModuleArc

section ModuleStretch
/-!
Resolve a double conic in both half-planes simultaneously.

For t>0 the radial coordinate r≥0 is replaced by x=r+r/(r+t).
Its inverse R(t,x) and the bounded fraction Y(t,x) make sense at t=0.
This retains the large outer curve and the rescaled inner quadratic on a
single fixed domain. At their join x=1 no derivative in x is needed.
-/
noncomputable section
namespace Ovals.Stretch

def disc (t x : ℝ) := (1+t-x)^2 + 4*t*x
def Y (t x : ℝ) := (1+t+x - Real.sqrt (disc t x)) / 2
def R (t x : ℝ) := x - Y t x
def expand (t r : ℝ) := r + r/(r+t)

theorem continuous_Y : Continuous (fun p : Plane => Y p.1 p.2) := by
  unfold Y disc
  fun_prop

theorem continuous_R : Continuous (fun p : Plane => R p.1 p.2) :=
  continuous_snd.sub continuous_Y

theorem disc_nonneg {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ disc t x := by
  unfold disc
  positivity

theorem disc_pos {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0 < disc t x := by
  rcases eq_or_lt_of_le hx with rfl | h
  · unfold disc
    nlinarith
  · unfold disc
    positivity

theorem balance {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    t * Y t x = R t x * (1-Y t x) := by
  have h := Real.sq_sqrt (disc_nonneg ht hx)
  unfold R Y
  unfold disc at *
  nlinarith

theorem bounds {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ Y t x ∧ Y t x ≤ 1 ∧ 0 ≤ R t x := by
  have eq := Real.sq_sqrt (disc_nonneg ht hx)
  have hp := Real.sqrt_nonneg (disc t x)
  have lo : Real.sqrt (disc t x) ≤ 1+t+x := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by linarith : 0 < Real.sqrt (disc t x)+(1+t+x))
    unfold disc at *
    nlinarith
  have hi : x+t-1 ≤ Real.sqrt (disc t x) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by linarith : 0 < x+t-1 + Real.sqrt (disc t x))
    unfold disc at *
    nlinarith
  have u : 1+t-x ≤ Real.sqrt (disc t x) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (by linarith : 0 < 1+t-x + Real.sqrt (disc t x))
    unfold disc at *
    nlinarith [mul_nonneg ht hx]
  unfold R Y
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Y_lt {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : Y t x < 1 := by
  have hb := balance ht.le hx
  refine lt_of_le_of_ne (bounds ht.le hx).2.1 ?_
  intro h
  rw [h] at hb
  linarith

theorem fraction {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : R t x / (R t x + t) = Y t x := by
  apply (div_eq_iff (ne_of_gt (add_pos_of_nonneg_of_pos (bounds ht.le hx).2.2 ht))).mpr
  nlinarith [balance ht.le hx]

theorem from_inverse {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    expand t (R t x) = x := by
  rw [expand, fraction ht hx, R, sub_add_cancel]

theorem expand_pos {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) : 0 ≤ expand t r :=
  add_nonneg hr (div_nonneg hr (add_nonneg hr ht.le))

theorem expand_lt {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) : expand t r < r + 1 := by
  have hd := add_pos_of_nonneg_of_pos hr ht
  exact add_lt_add_right ((div_lt_one hd).mpr (lt_add_of_pos_right _ ht)) _

theorem expanding {t : ℝ} (ht : 0 < t) : StrictMonoOn (expand t) (Set.Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  apply add_lt_add_of_lt_of_le hab
  apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos ha ht) (add_pos_of_nonneg_of_pos hb ht)).mpr
  nlinarith [mul_pos (sub_pos.mpr hab) ht]

theorem to_inverse {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    R t (expand t r) = r := by
  have hx := expand_pos ht hr
  exact (expanding ht).injOn (bounds ht.le hx).2.2 hr (from_inverse ht hx)

theorem from_zero (x : ℝ) (hx : x ≤ 1) : Y 0 x = x ∧ R 0 x = 0 := by
  have h : Y 0 x = x := by
    simp only [Y, disc, add_zero, mul_zero, zero_mul, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx)]
    ring
  exact ⟨h,by rw [R, h, sub_self]⟩

theorem from_one (x : ℝ) (hx : 1 ≤ x) : Y 0 x = 1 ∧ R 0 x = x-1 := by
  have h : Y 0 x = 1 := by
    simp only [Y, disc, add_zero, mul_zero, zero_mul, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx)]
    ring
  exact ⟨h,by rw [R, h]⟩

theorem on_line (t : ℝ) (ht : 0 ≤ t) : Y t 0 = 0 ∧ R t 0 = 0 := by
  have h : Y t 0 = 0 := by
    simp only [Y, disc, sub_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1+t), sub_self, zero_div]
  exact ⟨h,by rw [R,h,sub_zero]⟩

end Ovals.Stretch
end
end ModuleStretch

section ModuleDeform
/-!
The normalization by (R+t)² separates the inner quadratic and the old
curve at t=0. At positive parameter it does not change any zero.
-/
open Set
noncomputable section
namespace Ovals
namespace Deform
open Stretch

def box : Set Plane := Icc (-1) 1 ×ˢ Icc 0 3
def cut (D : Plane → ℝ) (σ : ℝ) : Set Plane :=
  {z | 0 ≤ z.2 ∧ D (z.1,σ*z.2) = 0}
def next (D P Q : Plane → ℝ) (t : ℝ) (z : Plane) :=
  z.2^2*D z + t*z.2*P z + t^2*Q z
def inner (a p b σ y : ℝ) :=
  y^2*a + σ*y*(1-y)*p + (1-y)^2*b
def blend (D P Q : Plane → ℝ) (σ : ℝ) (z : Plane × ℝ) :=
  inner (D z.1) (P z.1) (Q z.1) σ z.2
def coords (σ : ℝ) (z : ℝ × Plane) : Plane × ℝ :=
  ((z.2.1,σ*R z.1 z.2.2),Y z.1 z.2.2)
def H (D P Q : Plane → ℝ) (σ : ℝ) : ℝ × Plane → ℝ :=
  blend D P Q σ ∘ coords σ
def shrink (t : ℝ) (p : Plane) : Plane := (p.1,R t p.2)

variable {D P Q : Plane → ℝ} {t q x σ : ℝ}

theorem cont_next (hd : Continuous D) (hp : Continuous P) (hq : Continuous Q) :
    Continuous (fun z : ℝ × Plane => next D P Q z.1 z.2) := by
  unfold next
  fun_prop

theorem cont_coords (σ : ℝ) : Continuous (coords σ) := by
  unfold coords R Y disc
  fun_prop

theorem cont_H (hd : Continuous D) (hp : Continuous P) (hq : Continuous Q) (σ : ℝ) :
    Continuous (H D P Q σ) := by
  apply Continuous.comp _ (cont_coords σ)
  unfold blend inner
  fun_prop

theorem zero_inner (D P Q : Plane → ℝ) (σ q x : ℝ) (hx : x ≤ 1) :
    H D P Q σ (0,q,x) = inner (D (q,0)) (P (q,0)) (Q (q,0)) σ x := by
  simp only [H,Function.comp_apply,coords,blend,(from_zero x hx).1,(from_zero x hx).2,mul_zero]

theorem zero_outer (D P Q : Plane → ℝ) (σ q x : ℝ) (hx : 1 ≤ x) :
    H D P Q σ (0,q,x) = D (q,σ*(x-1)) := by
  simp [H,coords,blend,inner,(from_one x hx).1,(from_one x hx).2]

theorem fixed (D P Q : Plane → ℝ) (σ q : ℝ) (ht : 0 ≤ t) :
    H D P Q σ (t,q,0) = Q (q,0) := by
  simp [H,coords,blend,inner,(on_line t ht).1,(on_line t ht).2]

theorem scale (D P Q : Plane → ℝ) (q : ℝ) (hs : σ^2 = 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    (R t x + t)^2 * H D P Q σ (t,q,x) = next D P Q t (q,σ*R t x) := by
  have ne := (add_pos_of_nonneg_of_pos (bounds ht.le hx).2.2 ht).ne'
  simp only [H,Function.comp_apply,coords,blend,inner,next,← fraction ht hx,mul_pow σ,hs]
  field_simp
  ring

theorem zero_iff (D P Q : Plane → ℝ) (q : ℝ) (hs : σ^2 = 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    H D P Q σ (t,q,x) = 0 ↔ next D P Q t (q,σ*R t x) = 0 := by
  have ne := (add_pos_of_nonneg_of_pos (bounds ht.le hx).2.2 ht).ne'
  rw [← scale D P Q q hs ht hx, mul_eq_zero, or_iff_right (pow_ne_zero 2 ne)]

theorem continuous_shrink (t : ℝ) : Continuous (shrink t) := by
  unfold shrink R Y disc
  fun_prop

theorem inj_shrink (ht : 0 < t) : InjOn (shrink t) box := by
  intro p hp q hq h
  have e := congrArg Prod.snd h
  change R t p.2 = R t q.2 at e
  have ef := congrArg Prod.fst h
  exact Prod.ext ef
    ((from_inverse ht hp.2.1).symm.trans ((congrArg (expand t) e).trans (from_inverse ht hq.2.1)))

theorem shrink_fixed (q : ℝ) (ht : 0 ≤ t) : shrink t (q,0) = (q,0) := by
  simp [shrink,(on_line t ht).2]

theorem range_shrink (D P Q : Plane → ℝ) (hs : σ^2 = 1) (ht : 0 < t)
    (loc : ∀ p ∈ cut (next D P Q t) σ, p.1 ∈ Ioo (-1) 1 ∧ p.2 < 2) :
    shrink t '' (box ∩ {p | H D P Q σ (t,p) = 0}) = cut (next D P Q t) σ := by
  ext p
  constructor
  · rintro ⟨⟨q,x⟩,⟨hb,h⟩,rfl⟩
    exact ⟨(bounds ht.le hb.2.1).2.2,(zero_iff D P Q q hs ht hb.2.1).mp h⟩
  · intro h
    obtain ⟨hq,hx⟩ := loc p h
    have he := expand_pos ht h.1
    have hr := to_inverse ht h.1
    refine ⟨(p.1,expand t p.2),⟨⟨Ioo_subset_Icc_self hq,he,?_⟩,?_⟩,Prod.ext rfl hr⟩
    · change expand t p.2 ≤ 3
      linarith [expand_lt ht h.1]
    · apply (zero_iff D P Q p.1 hs ht he).mpr
      rw [hr]
      exact h.2

end Deform
end Ovals
end
end ModuleDeform

section ModuleQuadratic
/-!
At a double turn of the inner quadratic, its horizontal derivative cannot
vanish. This uses the discriminant identity for the polynomial in the bounded
variable x, so there is no division by a coefficient or by 1-x.
-/
namespace Ovals.Deform
noncomputable section

def edge (D : Plane → ℝ) (q : ℝ) := D (q,0)
def delta (a p b : ℝ → ℝ) (q : ℝ) := p q ^ 2 - 4 * a q * b q
def simple (f : ℝ → ℝ) := ∀ x, f x = 0 → deriv f x ≠ 0

def velocity (a p b σ x : ℝ) :=
  2*x*a + σ*(1-2*x)*p - 2*(1-x)*b

theorem vertical_deriv (a p b σ x : ℝ) :
    HasDerivAt (inner a p b σ) (velocity a p b σ x) x := by
  have i := hasDerivAt_id' x
  have j := (hasDerivAt_const x (1:ℝ)).sub i
  have h := (((i.pow 2).mul_const a).add (((i.const_mul σ).mul j).mul_const p)).add
    ((j.pow 2).mul_const b)
  convert! h using 1 <;> first | rfl | (simp only [velocity, Pi.sub_apply]; ring)

theorem discriminant_id (a p b x : ℝ) {σ : ℝ} (hs : σ^2 = 1) :
    p^2-4*a*b =
      velocity a p b σ x ^ 2 - 4 * (a-σ*p+b) * inner a p b σ x := by
  unfold velocity inner
  linear_combination -p^2 * hs

theorem delta_nonneg {a p b x σ : ℝ} (hs : σ^2 = 1) (h : inner a p b σ x = 0) :
    0 ≤ p^2-4*a*b := by
  rw [discriminant_id a p b x hs,h,mul_zero,sub_zero]
  exact sq_nonneg _

theorem regular_turn {a p b : ℝ → ℝ} {σ x q : ℝ} (hs : σ^2 = 1)
    (ha : DifferentiableAt ℝ a q) (hp : DifferentiableAt ℝ p q)
    (hb : DifferentiableAt ℝ b q) (hd : simple (delta a p b))
    (hz : inner (a q) (p q) (b q) σ x = 0) (ht : velocity (a q) (p q) (b q) σ x = 0) :
    deriv (fun z => inner (a z) (p z) (b z) σ x) q ≠ 0 := by
  let V := fun z => velocity (a z) (p z) (b z) σ x
  let G := fun z => inner (a z) (p z) (b z) σ x
  let A := fun z => 4 * (a z - σ * p z + b z)
  have ve : V q = 0 := ht
  have ge : G q = 0 := hz
  have e : delta a p b = fun z => V z ^ 2 - A z * G z :=
    funext fun z => discriminant_id (a z) (p z) (b z) x hs
  have hV : DifferentiableAt ℝ V q := by unfold V velocity; fun_prop
  have hG : DifferentiableAt ℝ G q := by unfold G inner; fun_prop
  have hA : DifferentiableAt ℝ A q := by unfold A; fun_prop
  have he : delta a p b q = 0 := by rw [e]; simp [ve,ge]
  intro h
  change deriv G q = 0 at h
  apply hd q he
  rw [e]
  change deriv (V^2-A*G) q = 0
  rw [((hV.hasDerivAt.pow 2).sub (hA.hasDerivAt.mul hG.hasDerivAt)).deriv]
  simp [ve,ge,h]

end
end Ovals.Deform
end ModuleQuadratic

section ModuleStable
/-!
Persistence of a compact connected zero fibre from local graph data.

The proof uses one finite open cover of the limiting fibre. For nearby
parameters each of its pieces is captured by a connected subset of the new
fibre, and every edge in the incidence graph survives. No uniform
parametrization or differentiable isotopy is assumed.
-/
open Set Filter Topology
namespace Ovals
variable {X T : Type*} [TopologicalSpace X] {L : Filter T}
variable {S : Set X} {Z : T → Set X}

structure Stable (L : Filter T) (Z : T → Set X) (S : Set X) : Prop where
  upper : ∀ U : Set X, IsOpen U → S ⊆ U → ∀ᶠ t in L, Z t ⊆ U
  touch : ∀ U : Set X, IsOpen U → (S ∩ U).Nonempty → ∀ᶠ t in L, (Z t ∩ U).Nonempty
  patch : ∀ x ∈ S, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ t in L, ∃ A : Set X, IsConnected A ∧ Z t ∩ V ⊆ A ∧ A ⊆ Z t ∩ U

namespace Stable

theorem connected (D : Stable L Z S) (hK : IsCompact S) (hC : IsConnected S) :
    ∀ᶠ t in L, IsConnected (Z t) := by
  classical
  have local_data (x : S) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ᶠ t in L, ∃ A : Set X, IsConnected A ∧ Z t ∩ U ⊆ A ∧ A ⊆ Z t := by
    obtain ⟨U,ho,hx,h⟩ := D.patch x x.property univ isOpen_univ (mem_univ _)
    refine ⟨U,ho,hx,?_⟩
    filter_upwards [h] with t ht
    obtain ⟨A,ha,hs,hu⟩ := ht
    exact ⟨A,ha,hs,hu.trans inter_subset_left⟩
  choose U ho hx hA using local_data
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U ho (by
    intro x h
    exact mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  let V (i : F) := U i.val
  have cov : S ⊆ ⋃ i, V i := by
    intro x h
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hF h)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
  let P (i : F) : Set S := Subtype.val ⁻¹' V i
  have pcov : (⋃ i, P i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov x.property)
    exact mem_iUnion.mpr ⟨i,hi⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hC.isPreconnected
  have : Nonempty F := by
    obtain ⟨x,hs⟩ := hC.nonempty
    obtain ⟨i,_⟩ := mem_iUnion.mp (cov hs)
    exact ⟨i⟩
  have hp : IsPreconnected (⋃ i, P i) := by rw [pcov]; exact isPreconnected_univ
  have hpo (i : F) : IsOpen (P i) := (ho i.val).preimage continuous_subtype_val
  have hne (i : F) : (P i).Nonempty := ⟨i.val,hx i.val⟩
  have edges : ∀ᶠ t in L, ∀ i j : F, (P i ∩ P j).Nonempty →
      (Z t ∩ (V i ∩ V j)).Nonempty := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : (P i ∩ P j).Nonempty
    · obtain ⟨p,hi,hj⟩ := e
      filter_upwards [D.touch _ ((ho i.val).inter (ho j.val)) ⟨p,p.property,hi,hj⟩] with t h _
      exact h
    · exact Eventually.of_forall (fun _ h => (e h).elim)
  have assembled : ∀ᶠ t in L, ∀ i : F, ∃ A : Set X,
      IsConnected A ∧ Z t ∩ V i ⊆ A ∧ A ⊆ Z t :=
    eventually_all.mpr (fun i => hA i.val)
  filter_upwards [D.upper (⋃ i, V i) (isOpen_iUnion (fun i : F => ho i.val)) cov, assembled, edges] with t ht ha he
  choose A hc hs hu using ha
  have split : Z t = ⋃ i, A i := by
    refine Subset.antisymm ?_ (iUnion_subset hu)
    intro x h
    obtain ⟨i,hv⟩ := mem_iUnion.mp (ht h)
    exact mem_iUnion.mpr ⟨i,hs i ⟨h,hv⟩⟩
  rw [split]
  apply IsConnected.iUnion_of_reflTransGen hc
  intro i j
  refine Relation.ReflTransGen.mono (r := fun k l : F => (P k ∩ P l).Nonempty)
    (p := fun k l : F => (A k ∩ A l).Nonempty) ?_ i j
    (hp.transGen_of_iUnion hpo i j (hne i) (hne j)).to_reflTransGen
  intro k l hkl
  obtain ⟨x,hz,hk,hl⟩ := he k l hkl
  exact ⟨x,hs k ⟨hz,hk⟩,hs l ⟨hz,hl⟩⟩

theorem restricted (D : Stable L Z S) {W : Set X} (hw : IsClosed W)
    (hl : S ∩ W ⊆ interior W) : Stable L (fun t => Z t ∩ W) (S ∩ W) where
  upper U ho hu := by
    have cv : S ⊆ U ∪ Wᶜ := by
      intro x h
      by_cases hx : x ∈ W
      · exact Or.inl (hu ⟨h,hx⟩)
      · exact Or.inr hx
    filter_upwards [D.upper _ (ho.union hw.isOpen_compl) cv] with t h
    exact fun _ hx => (h hx.1).resolve_right (fun hn => hn hx.2)
  touch U ho hu := by
    obtain ⟨x,hx,h⟩ := hu
    filter_upwards [D.touch _ (ho.inter isOpen_interior) ⟨x,hx.1,h,hl hx⟩] with t ht
    obtain ⟨y,hy,hu,hi⟩ := ht
    exact ⟨y,⟨hy,interior_subset hi⟩,hu⟩
  patch x hx U ho hu := by
    obtain ⟨V,hv,hxv,h⟩ := D.patch x hx.1 _ (ho.inter isOpen_interior) ⟨hu,hl hx⟩
    refine ⟨V,hv,hxv,?_⟩
    filter_upwards [h] with t ht
    obtain ⟨A,ha,hb,hc⟩ := ht
    refine ⟨A,ha,fun _ hy => hb ⟨hy.1.1,hy.2⟩,?_⟩
    intro y hy
    obtain ⟨h1,h2,h3⟩ := hc hy
    exact ⟨⟨h1,interior_subset h3⟩,h2⟩

end Stable
end Ovals
end ModuleStable

section ModulePersistence
/-!
Local connected graph patches preserve a complete, finitely indexed cover.
Every point belonging to both the limiting and the new fibre retains its
index. This is the information needed for the fixed marks on the cut plane.
-/
open Set Filter Topology
namespace Ovals
variable {X T : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X]
variable {L : Filter T} {S : Set X} {Z : T → Set X} {ι : Type*} [Finite ι]

private theorem isolate (H : Cover S ι) (i : ι) :
    ∃ W : Set X, IsClosed W ∧ H.part i ⊆ interior W ∧ S ∩ W = H.part i := by
  let B := ⋃ j : {j // j ≠ i}, H.part j.val
  have hb : IsClosed B := isClosed_iUnion_of_finite fun j => (H.compact j.val).isClosed
  have hd : H.part i ⊆ Bᶜ := by
    intro x hx h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact j.property (H.separate hj hx)
  obtain ⟨V,ho,hv,hc⟩ := (H.compact i).exists_isOpen_closure_subset (hb.isOpen_compl.mem_nhdsSet.mpr hd)
  refine ⟨closure V, isClosed_closure, hv.trans (interior_maximal subset_closure ho), ?_⟩
  refine Subset.antisymm ?_ (subset_inter (H.inside i) (hv.trans subset_closure))
  intro x hx
  obtain ⟨j,hj⟩ := H.index hx.1
  by_cases e : j = i
  · exact e ▸ hj
  · exact (hc hx.2 (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)).elim

theorem Stable.persists (D : Stable L Z S) (H : Cover S ι) (hk : ∀ᶠ t in L, IsCompact (Z t)) :
    ∀ᶠ t in L, ∃ A : Cover (Z t) ι, ∀ i x, x ∈ H.part i → x ∈ Z t → x ∈ A.part i := by
  classical
  choose W closed withinW isolateW using isolate H
  have contained (i : ι) : H.part i ⊆ W i := (withinW i).trans interior_subset
  have connected : ∀ᶠ t in L, ∀ i, IsConnected (Z t ∩ W i) := by
    refine eventually_all.mpr fun i => ?_
    have h : S ∩ W i ⊆ interior (W i) := by rw [isolateW i]; exact withinW i
    have part := D.restricted (closed i) h
    rw [isolateW i] at part
    exact part.connected (H.compact i) (H.connected i)
  have sep : ∀ᶠ t in L, ∀ i j : ι, i ≠ j → Z t ⊆ (W i ∩ W j)ᶜ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have avoid : S ⊆ (W i ∩ W j)ᶜ := by
      intro x hx hx'
      have hi : x ∈ S ∩ W i := ⟨hx,hx'.1⟩
      have hj : x ∈ S ∩ W j := ⟨hx,hx'.2⟩
      rw [isolateW i] at hi
      rw [isolateW j] at hj
      exact e (H.separate hi hj)
    filter_upwards [D.upper _ ((closed i).inter (closed j)).isOpen_compl avoid] with t h _
    exact h
  have cov : S ⊆ ⋃ i, interior (W i) := by
    intro x hx
    obtain ⟨i,hi⟩ := H.index hx
    exact mem_iUnion.mpr ⟨i,withinW i hi⟩
  filter_upwards [hk, connected, sep, D.upper (⋃ i, interior (W i)) (isOpen_iUnion (fun i : ι => isOpen_interior)) cov]
    with t ht hc hs hcov
  have distinct : ∀ {i j x}, x ∈ Z t ∩ W i → x ∈ Z t ∩ W j → i = j := by
    intro i j x hx hy
    by_contra ne
    exact hs i j ne hx.1 ⟨hx.2,hy.2⟩
  have eq : Z t = ⋃ i, Z t ∩ W i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i,hx,interior_subset hi⟩
  exact ⟨⟨fun i => Z t ∩ W i, fun i => ht.inter_right (closed i), hc,
    fun hx hy => distinct hx hy, eq⟩,fun i _ hx hy => ⟨hy,contained i hx⟩⟩

end Ovals
end ModulePersistence

section ModuleZero
/-!
A local criterion for preservation of the number of components of a compact
zero fibre. The one-sided hypotheses at the edges of a rectangle will be
handled separately.
-/
open Set Filter Topology
namespace Ovals
variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
variable {t₀ : T} {K : Set X} {F : T × X → ℝ}

def zeros (K : Set X) (F : T × X → ℝ) (t : T) := K ∩ {x | F (t,x) = 0}

def Patch (Z : T → Set X) (t₀ : T) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∀ᶠ t in 𝓝 t₀, ∃ A : Set X, IsConnected A ∧ Z t ∩ V ⊆ A ∧ A ⊆ Z t ∩ U

theorem zeros_compact (hk : IsCompact K) (hf : Continuous F) (t : T) :
    IsCompact (zeros K F t) :=
  hk.inter_right (isClosed_eq (hf.comp (continuous_const.prodMk continuous_id)) continuous_const)

theorem zeros_near (hk : IsCompact K) (hf : Continuous F) (U : Set X)
    (ho : IsOpen U) (hs : zeros K F t₀ ⊆ U) :
    ∀ᶠ t in 𝓝 t₀, zeros K F t ⊆ U := by
  have h : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, F (t,x) ≠ 0 ∨ x ∈ U := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    by_cases e : F (t₀,x) = 0
    · have hmem := ho.mem_nhds (hs ⟨hx,e⟩)
      filter_upwards [continuous_snd.continuousAt (x := (t₀,x)) hmem] with p hp
      exact Or.inr hp
    · filter_upwards [hf.continuousAt.eventually_ne e] with p hp
      exact Or.inl hp
  filter_upwards [h] with t ht
  exact fun x hx => (ht x hx.1).resolve_left (not_not.mpr hx.2)

theorem zeros_stable (hk : IsCompact K) (hf : Continuous F)
    (hp : ∀ x ∈ zeros K F t₀, Patch (zeros K F) t₀ x) :
    Stable (𝓝 t₀) (zeros K F) (zeros K F t₀) where
  upper := zeros_near hk hf
  touch U ho h := by
    obtain ⟨x,hx,hux⟩ := h
    obtain ⟨V,_,_,hV⟩ := hp x hx U ho hux
    filter_upwards [hV] with t ht
    obtain ⟨A,hc,_,hs⟩ := ht
    exact hc.nonempty.mono hs
  patch := hp

theorem states_persist [T2Space X] [RegularSpace X] {ι : Type*} [Finite ι]
    (hk : IsCompact K) (hf : Continuous F)
    (H : Cover (zeros K F t₀) ι)
    (hp : ∀ x ∈ zeros K F t₀, Patch (zeros K F) t₀ x) :
    ∀ᶠ t in 𝓝 t₀, ∃ A : Cover (zeros K F t) ι,
      ∀ i x, x ∈ H.part i → x ∈ zeros K F t → x ∈ A.part i :=
  (zeros_stable hk hf hp).persists H (Eventually.of_forall (zeros_compact hk hf))

/-- Uniform transfer of an open condition at zeros on a compact domain. -/
theorem regular_near (hk : IsCompact K) (hf : Continuous F) (G : T → X → Prop)
    (h : ∀ x ∈ zeros K F t₀, ∀ᶠ z in 𝓝 (t₀,x), G z.1 z.2) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ zeros K F t, G t x := by
  have hv : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, F (t,x) ≠ 0 ∨ G t x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    by_cases e : F (t₀,x) = 0
    · exact (h x ⟨hx,e⟩).mono (fun _ hh => Or.inr hh)
    · exact (hf.continuousAt.eventually_ne e).mono (fun _ hh => Or.inl hh)
  filter_upwards [hv] with t ht x hx
  exact (ht x hx.1).resolve_left (not_not.mpr hx.2)

end Ovals
end ModuleZero

section ModulePatch
/-!
A monotone coordinate supplies a connected zero patch that persists under
small changes of the parameter. The other coordinate may be on the boundary
of its interval. This covers the two fixed cut boundaries.
-/
open Set Filter Topology
namespace Ovals
variable {T : Type*} [TopologicalSpace T] {F : T × Plane → ℝ}
variable {t₀ : T} {p : Plane} {a b c d : ℝ}

def Vertical (F : T × Plane → ℝ) (t₀ : T) (p : Plane) : Prop :=
  ∃ U ∈ 𝓝 (t₀,p.1), ∃ J ∈ 𝓝 p.2, ∀ u ∈ U,
    StrictMonoOn (fun y => F (u.1,u.2,y)) J ∨ StrictAntiOn (fun y => F (u.1,u.2,y)) J

private theorem inside_interval {x : ℝ} {J : Set ℝ} (h : J ∈ 𝓝 x) :
    ∃ v w, x ∈ Ioo v w ∧ Icc v w ⊆ J := by
  obtain ⟨v,w,_,hv,hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  exact ⟨v,w,by rwa [← interior_Icc, mem_interior_iff_mem_nhds],hs⟩

private theorem crossing {u : T × ℝ} {J : Set ℝ} {v w y : ℝ} (hf : Continuous F)
    (hy : y ∈ Ioo v w) (hj : Icc v w ⊆ J) (hz : F (u.1,u.2,y) = 0)
    (hm : StrictMonoOn (fun z => F (u.1,u.2,z)) J ∨ StrictAntiOn (fun z => F (u.1,u.2,z)) J) :
    ∀ᶠ r in 𝓝 u,
      (F (r.1,r.2,v) ≤ 0 ∧ 0 ≤ F (r.1,r.2,w)) ∨ (F (r.1,r.2,w) ≤ 0 ∧ 0 ≤ F (r.1,r.2,v)) := by
  have cv : Continuous (fun r : T × ℝ => F (r.1,r.2,v)) := by fun_prop
  have cw : Continuous (fun r : T × ℝ => F (r.1,r.2,w)) := by fun_prop
  have hv := hj (left_mem_Icc.mpr (hy.1.trans hy.2).le)
  have hw := hj (right_mem_Icc.mpr (hy.1.trans hy.2).le)
  have hyy := hj (Ioo_subset_Icc_self hy)
  rcases hm with hm | hm
  · have lv : F (u.1,u.2,v) < 0 := (hm hv hyy hy.1).trans_eq hz
    have gw : 0 < F (u.1,u.2,w) := hz ▸ (hm hyy hw hy.2)
    filter_upwards [cv.continuousAt.eventually (gt_mem_nhds lv),
      cw.continuousAt.eventually (lt_mem_nhds gw)] with z h g
    exact Or.inl ⟨le_of_lt h,le_of_lt g⟩
  · have gv : 0 < F (u.1,u.2,v) := hz ▸ (hm hv hyy hy.1)
    have lw : F (u.1,u.2,w) < 0 := (hm hyy hw hy.2).trans_eq hz
    filter_upwards [cv.continuousAt.eventually (lt_mem_nhds gv),
      cw.continuousAt.eventually (gt_mem_nhds lw)] with z h g
    exact Or.inr ⟨le_of_lt g,le_of_lt h⟩

theorem vertical_patch (hf : Continuous F) (hp : p ∈ zeros (Icc a b ×ˢ Icc c d) F t₀)
    (hy : p.2 ∈ Ioo c d) (hm : Vertical F t₀ p) :
    Patch (zeros (Icc a b ×ˢ Icc c d) F) t₀ p := by
  intro O ho hpo
  obtain ⟨A,hA,J,hJ,mono⟩ := hm
  obtain ⟨X,hX,Y,hY,hxy⟩ := mem_nhds_prod_iff.mp (show O ∈ 𝓝 (p.1,p.2) from ho.mem_nhds hpo)
  obtain ⟨v,w,hvw,hsmall⟩ := inside_interval
      (inter_mem hJ (inter_mem hY (isOpen_Ioo.mem_nhds hy)))
  have hj : Icc v w ⊆ J := fun _ h => (hsmall h).1
  have s := crossing (u := (t₀,p.1)) hf hvw hj hp.2 (mono _ (mem_of_mem_nhds hA))
  obtain ⟨D,hD,E,hE,hde⟩ := mem_nhds_prod_iff.mp (inter_mem hA s)
  obtain ⟨u,z,huz,hsmall'⟩ := inside_interval (inter_mem hE hX)
  let I := Icc a b ∩ Icc u z
  have hpi : p.1 ∈ I := ⟨hp.1.1, Ioo_subset_Icc_self huz⟩
  have hi : IsCompact I := isCompact_Icc.inter_right isClosed_Icc
  have ci : IsConnected I := by
    refine ⟨⟨p.1,hpi⟩,?_⟩
    dsimp only [I]
    rw [Icc_inter_Icc]
    exact isPreconnected_Icc
  refine ⟨Ioo u z ×ˢ Ioo v w,isOpen_Ioo.prod isOpen_Ioo,⟨huz,hvw⟩,?_⟩
  filter_upwards [hD] with t ht
  have m (x : ℝ) (hx : x ∈ I) : StrictMonoOn (fun y => F (t,x,y)) (Icc v w) ∨
      StrictAntiOn (fun y => F (t,x,y)) (Icc v w) := by
    rcases mono (t,x) (hde ⟨ht,(hsmall' hx.2).1⟩).1 with r | r
    · exact Or.inl (r.mono hj)
    · exact Or.inr (r.mono hj)
  have hcont : Continuous (fun p : Plane => F (t,p)) := by fun_prop
  have conn := (arc (c := v) (d := w) hi ci hcont (hvw.1.trans hvw.2).le
    (fun x hx => (hde (a := (t,x)) ⟨ht,(hsmall' hx.2).1⟩).2) (unique_fibre (I := I) (c := v) (d := w) (F := fun p => F (t,p)) m)).1
  refine ⟨_,conn,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨⟨⟨hx,_⟩,h0⟩,hx',hy'⟩
    exact ⟨⟨⟨hx,Ioo_subset_Icc_self hx'⟩,Ioo_subset_Icc_self hy'⟩,h0⟩
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,h0⟩
    exact ⟨⟨⟨hx.1,Ioo_subset_Icc_self (hsmall hy).2.2⟩,h0⟩,
      hxy ⟨(hsmall' hx.2).2,(hsmall hy).2.1⟩⟩

end Ovals
end ModulePatch

section ModuleDirection
/-!
A nonzero continuous partial derivative gives a patch, including a patch
through a boundary point when the chosen direction lies along the edge.
The other partial derivative need not even exist.
-/
open Set Filter Topology
namespace Ovals
noncomputable section
variable {T : Type*} [TopologicalSpace T] {F : T × Plane → ℝ}
variable {t₀ : T} {p : Plane} {a b c d : ℝ}

def turn (F : T × Plane → ℝ) : T × Plane → ℝ := fun z => F (z.1,z.2.swap)
def slope (F : T × Plane → ℝ) (z : T × Plane) :=
  deriv (fun y => F (z.1,z.2.1,y)) z.2.2

def Good (F : T × Plane → ℝ) (t : T) (p : Plane) :=
  ContinuousAt (slope F) (t,p) ∧ slope F (t,p) ≠ 0

theorem turn_continuous (hf : Continuous F) : Continuous (turn F) := by
  unfold turn
  fun_prop

theorem vertical_of_good (hf : Continuous F) (h : Good F t₀ p) : Vertical F t₀ p := by
  let rearrange : (T × ℝ) × ℝ → T × Plane := fun z => (z.1.1,z.1.2,z.2)
  have c : ContinuousAt (slope F ∘ rearrange) ((t₀,p.1),p.2) :=
    h.1.comp (f := rearrange) (x := ((t₀,p.1),p.2)) (show Continuous rearrange by unfold rearrange; fun_prop).continuousAt
  have e : ∀ᶠ z in 𝓝 ((t₀,p.1),p.2),
      0 < slope F (t₀,p) * slope F (rearrange z) :=
    (continuousAt_const.mul c).eventually (lt_mem_nhds (mul_self_pos.mpr h.2))
  obtain ⟨U,hu,J,hj,s⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨v,w,_,hv,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hj
  refine ⟨U,hu,Icc v w,hv,?_⟩
  intro u hU
  have cf : Continuous (fun y => F (u.1,u.2,y)) := by fun_prop
  have bound (y : ℝ) (hy : y ∈ interior (Icc v w)) :
      0 < slope F (t₀,p) * deriv (fun z => F (u.1,u.2,z)) y :=
    s (a := (u,y)) ⟨hU,hs (interior_subset hy)⟩
  rcases lt_or_gt_of_ne h.2 with hn|hp
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc v w) cf.continuousOn
    intro y hy
    exact ((mul_pos_iff.mp (bound y hy)).resolve_left (fun hc => not_lt_of_ge hn.le hc.1)).2
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc v w) cf.continuousOn
    intro y hy
    exact ((mul_pos_iff.mp (bound y hy)).resolve_right (fun hc => not_lt_of_ge hp.le hc.1)).2

theorem patch_flip
    (h : Patch (zeros (Icc c d ×ˢ Icc a b) (turn F)) t₀ p.swap) :
    Patch (zeros (Icc a b ×ˢ Icc c d) F) t₀ p := by
  intro U ho hp
  have cs : Continuous (Prod.swap : Plane → Plane) := by fun_prop
  obtain ⟨V,hv,hpv,s⟩ := h (Prod.swap ⁻¹' U) (ho.preimage cs) (show p.swap.swap ∈ U from hp)
  refine ⟨Prod.swap ⁻¹' V,hv.preimage cs,hpv,?_⟩
  filter_upwards [s] with t ht
  obtain ⟨A,ha,h1,h2⟩ := ht
  refine ⟨Prod.swap '' A,ha.image _ cs.continuousOn,?_,?_⟩
  · intro x hx
    exact ⟨x.swap,h1 ⟨⟨⟨hx.1.1.2,hx.1.1.1⟩,hx.1.2⟩,hx.2⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have e := h2 hx
    exact ⟨⟨⟨e.1.1.2,e.1.1.1⟩,e.1.2⟩,e.2⟩

def Transverse (F : T × Plane → ℝ) (t : T) (p : Plane) (a b c d : ℝ) :=
  (p.2 ∈ Ioo c d ∧ Good F t p) ∨ (p.1 ∈ Ioo a b ∧ Good (turn F) t p.swap)

theorem patch_transverse (hf : Continuous F) (hp : p ∈ zeros (Icc a b ×ˢ Icc c d) F t₀)
    (h : Transverse F t₀ p a b c d) : Patch (zeros (Icc a b ×ˢ Icc c d) F) t₀ p := by
  rcases h with ⟨hy,h⟩ | ⟨hx,h⟩
  · exact vertical_patch hf hp hy (vertical_of_good hf h)
  · have ht := turn_continuous hf
    exact patch_flip (vertical_patch ht ⟨⟨hp.1.2,hp.1.1⟩,hp.2⟩ hx (vertical_of_good ht h))

theorem regular_persistence {ι : Type*} [Finite ι] (hf : Continuous F)
    (H : Cover (zeros (Icc a b ×ˢ Icc c d) F t₀) ι)
    (hr : ∀ x ∈ zeros (Icc a b ×ˢ Icc c d) F t₀, Transverse F t₀ x a b c d) :
    ∀ᶠ t in 𝓝 t₀, ∃ A : Cover (zeros (Icc a b ×ˢ Icc c d) F t) ι,
      ∀ i x, x ∈ H.part i → x ∈ zeros (Icc a b ×ˢ Icc c d) F t → x ∈ A.part i :=
  states_persist (isCompact_Icc.prod isCompact_Icc) hf H
    (fun x hx => patch_transverse hf hx (hr x hx))

end
end Ovals
end ModuleDirection

section ModuleRegular
/-!
Continuity of the two relevant directions in the resolved family.
The horizontal derivative extends through the join even though R and Y
are not differentiable there.
-/
open Set Filter Topology
noncomputable section
namespace Ovals

theorem slope_fderiv {F : ℝ × Plane → ℝ} {z : ℝ × Plane} (hf : DifferentiableAt ℝ F z) :
    slope F z = fderiv ℝ F z (0,0,1) := by
  have g : HasDerivAt (fun y : ℝ => (z.1,z.2.1,y)) (0,0,1) z.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq _ g rfl).deriv

theorem slope_contAt {F : ℝ × Plane → ℝ} {z : ℝ × Plane} (hf : ContDiffAt ℝ 1 F z) :
    ContinuousAt (slope F) z := by
  have cont : ContinuousAt (fun w => fderiv ℝ F w (0,0,1)) z :=
    (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  apply cont.congr
  filter_upwards [hf.eventually (by simp)] with w hw
  exact (slope_fderiv (hw.differentiableAt one_ne_zero)).symm

namespace Deform
open Stretch
variable {D P Q : Plane → ℝ} {t q x σ : ℝ}

theorem smooth_next (hd : ContDiff ℝ 1 D) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (t : ℝ) : ContDiff ℝ 1 (Deform.next D P Q t) := by
  unfold Deform.next
  fun_prop

theorem smooth_blend (hd : ContDiff ℝ 1 D) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (σ : ℝ) : ContDiff ℝ 1 (blend D P Q σ) := by
  unfold blend inner
  fun_prop

theorem smooth_coords (σ q : ℝ) (hn : disc t x ≠ 0) :
    ContDiffAt ℝ 1 (coords σ) (t,q,x) := by
  unfold coords R Y
  have h : ContDiffAt ℝ 1 (fun z : ℝ × Plane => disc z.1 z.2.2) (t,q,x) := by
    unfold disc
    fun_prop
  have hs : ContDiffAt ℝ 1 (fun z : ℝ × Plane => Real.sqrt (disc z.1 z.2.2)) (t,q,x) :=
    h.sqrt hn
  fun_prop (disch := assumption)

theorem slope_x (hd : ContDiff ℝ 1 D) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (σ q : ℝ) (hn : disc t x ≠ 0) :
    ContinuousAt (slope (H D P Q σ)) (t,q,x) :=
  slope_contAt ((smooth_blend hd hp hq σ).contDiffAt.comp _ (smooth_coords σ q hn))

theorem slope_q (hd : ContDiff ℝ 1 D) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (σ : ℝ) : Continuous (slope (turn (H D P Q σ))) := by
  let g : ℝ × Plane → Plane × ℝ := fun z => coords σ (z.1,z.2.swap)
  have cg : Continuous g := (cont_coords σ).comp (by fun_prop : Continuous fun z : ℝ × Plane =>
    (z.1,z.2.swap))
  have e : slope (turn (H D P Q σ)) =
      fun z => fderiv ℝ (blend D P Q σ) (g z) ((1,0),0) := by
    funext z
    let r := σ*R z.1 z.2.1
    let v := Y z.1 z.2.1
    have h : HasDerivAt (fun y : ℝ => ((y,r),v)) ((1,0),0) z.2.2 :=
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
    have u := ((smooth_blend hd hp hq σ).differentiable one_ne_zero (g z)).hasFDerivAt
    exact (u.comp_hasDerivAt_of_eq _ h rfl).deriv
  rw [e]
  exact (((smooth_blend hd hp hq σ).continuous_fderiv one_ne_zero).comp cg).clm_apply
    continuous_const

theorem disc_at_zero (hn : x ≠ 1) : disc 0 x ≠ 0 := by
  simpa [disc] using pow_ne_zero 2 (sub_ne_zero.mpr hn.symm)

end Deform
end Ovals
end
end ModuleRegular

section ModuleFrame
/-!
The hypotheses on the conic restriction suffice for every limiting zero.
For the cut, the q direction is used on both the seam and the fixed line.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Deform
open Stretch
def localized (D : Plane → ℝ) :=
  ∀ z, D z = 0 → z.1 ∈ Ioo (-1) 1 ∧ |z.2| < 2

def nonsingular (D : Plane → ℝ) (z : Plane) :=
  deriv (fun q => D (q,z.2)) z.1 ≠ 0 ∨ deriv (fun x => D (z.1,x)) z.2 ≠ 0

structure Frame (D P Q : Plane → ℝ) : Prop where
  hd : ContDiff ℝ 1 D
  hp : ContDiff ℝ 1 P
  hq : ContDiff ℝ 1 Q
  small : localized D
  regular : ∀ z, D z = 0 → nonsingular D z
  old : simple (edge D)
  fresh : simple (edge Q)
  turns : simple (delta (edge D) (edge P) (edge Q))
  band : ∀ q, 0 ≤ delta (edge D) (edge P) (edge Q) q → q ∈ Ioo (-1) 1

variable {D P Q : Plane → ℝ} {x t σ q : ℝ}

theorem edge_diff (hd : ContDiff ℝ 1 D) (q : ℝ) : DifferentiableAt ℝ (edge D) q := by
  have h := hd.differentiable one_ne_zero
  unfold edge
  fun_prop

theorem abs_sign (hs : σ^2 = 1) : |σ| = 1 := by
  have h := congrArg Real.sqrt hs
  rwa [Real.sqrt_sq_eq_abs,Real.sqrt_one] at h

theorem loc_cut (hl : localized D) (hs : σ^2 = 1) :
    ∀ p ∈ cut D σ, p.1 ∈ Ioo (-1) 1 ∧ p.2 < 2 := by
  intro p h
  have e := hl (p.1,σ*p.2) h.2
  change p.1 ∈ Ioo (-1) 1 ∧ |σ*p.2| < 2 at e
  rw [abs_mul,abs_sign hs,one_mul,abs_of_nonneg h.1] at e
  exact e

namespace Frame
variable (B : Frame D P Q)
include B

theorem first (ql : q ∈ Ioo (-1) 1)
    (hn : deriv (fun u => H D P Q σ (0,u,x)) q ≠ 0) :
    Transverse (H D P Q σ) 0 (q,x) (-1) 1 0 3 :=
  Or.inr ⟨ql,(slope_q B.hd B.hp B.hq σ).continuousAt,hn⟩

theorem second (xl : x ∈ Ioo 0 3) (hx : x ≠ 1)
    (hn : deriv (fun u => H D P Q σ (0,q,u)) x ≠ 0) :
    Transverse (H D P Q σ) 0 (q,x) (-1) 1 0 3 :=
  Or.inl ⟨xl,slope_x B.hd B.hp B.hq σ q (disc_at_zero hx),hn⟩

theorem inner_regular (hs : σ^2 = 1) (hr : 0 ≤ x) (hx : x ≤ 1)
    (hz : H D P Q σ (0,q,x) = 0) :
    Transverse (H D P Q σ) 0 (q,x) (-1) 1 0 3 := by
  have h : inner (edge D q) (edge P q) (edge Q q) σ x = 0 :=
    (zero_inner D P Q σ q x hx).symm.trans hz
  have ql := B.band q (delta_nonneg hs h)
  rcases hr.eq_or_lt with rfl|h0
  · apply B.first ql
    have e : (fun u => H D P Q σ (0,u,0)) = edge Q :=
      funext fun u => fixed D P Q σ u le_rfl
    rw [e]
    exact B.fresh q ((fixed D P Q σ q le_rfl).symm.trans hz)
  rcases hx.eq_or_lt with rfl|h1
  · apply B.first ql
    have e : (fun u => H D P Q σ (0,u,1)) = edge D := by
      funext u
      simp [zero_outer D P Q σ u 1 le_rfl,edge]
    rw [e]
    exact B.old q (by simpa [inner] using h)
  by_cases ht : velocity (edge D q) (edge P q) (edge Q q) σ x = 0
  · apply B.first ql
    have e : (fun u => H D P Q σ (0,u,x)) =
        fun u => inner (edge D u) (edge P u) (edge Q u) σ x :=
      funext fun u => zero_inner D P Q σ u x hx
    rw [e]
    exact regular_turn hs (edge_diff B.hd q) (edge_diff B.hp q) (edge_diff B.hq q)
      B.turns h ht
  · apply B.second ⟨h0,by linarith⟩ h1.ne
    have e : (fun u => H D P Q σ (0,q,u)) =ᶠ[𝓝 x]
        inner (edge D q) (edge P q) (edge Q q) σ := by
      filter_upwards [gt_mem_nhds h1] with u hu
      exact zero_inner D P Q σ q u (le_of_lt hu)
    rw [e.deriv_eq,(vertical_deriv _ _ _ _ _).deriv]
    exact ht

theorem outer_regular (hs : σ^2 = 1) (hx : 1 < x) (hz : H D P Q σ (0,q,x) = 0) :
    Transverse (H D P Q σ) 0 (q,x) (-1) 1 0 3 := by
  have h : D (q,σ*(x-1)) = 0 := (zero_outer D P Q σ q x hx.le).symm.trans hz
  have loc := loc_cut B.small hs (q,x-1) ⟨(sub_pos.mpr hx).le,h⟩
  change q ∈ Ioo (-1) 1 ∧ x-1 < 2 at loc
  rcases B.regular _ h with hq | hr
  · apply B.first loc.1
    rw [show (fun u => H D P Q σ (0,u,x)) = fun u => D (u,σ*(x-1)) from
      funext fun u => zero_outer D P Q σ u x hx.le]
    exact hq
  · apply B.second ⟨by linarith,by linarith [loc.2]⟩ hx.ne'
    have e : (fun u => H D P Q σ (0,q,u)) =ᶠ[𝓝 x] fun u => D (q,σ*(u-1)) := by
      filter_upwards [lt_mem_nhds hx] with u hu
      exact zero_outer D P Q σ q u (le_of_lt hu)
    have hd := B.hd.differentiable one_ne_zero
    have dg : DifferentiableAt ℝ (fun u => D (q,u)) (σ*(x-1)) := by fun_prop
    have dh : HasDerivAt (fun u => σ*(u-1)) (σ*1) x :=
      ((hasDerivAt_id' x).sub_const 1).const_mul σ
    have c := dg.hasDerivAt.comp_of_eq _ dh rfl
    rw [e.deriv_eq]
    have nσ : σ ≠ 0 := by intro he; simp [he] at hs
    exact fun hh => mul_ne_zero hr (mul_ne_zero nσ one_ne_zero) (c.deriv.symm.trans hh)

theorem transverse (hs : σ^2 = 1) :
    ∀ z ∈ zeros box (H D P Q σ) 0, Transverse (H D P Q σ) 0 z (-1) 1 0 3 := by
  rintro ⟨q,x⟩ hz
  rcases le_or_gt x 1 with he | he
  · exact B.inner_regular hs hz.1.2.1 he hz.2
  · exact B.outer_regular hs he hz.2

end Frame
end Ovals.Deform
end
end ModuleFrame

section ModuleBranches
/-!
Explicit factorization of the inner quadratic on an interval with a fixed
nonzero sign of p. The same formulas describe both sides of the conic,
including the degenerate positions where a or b vanishes.
-/
open Set
noncomputable section
namespace Ovals.Deform
namespace Branch

def W (a p b η : ℝ) := η*p + Real.sqrt (p^2 - 4*a*b)
def ratio (w b : ℝ) := 2*|b| / (w + 2*|b|)
def line (w s b x : ℝ) := w*x + 2*(s*b)*(1-x)

variable {a p b w σ s η x : ℝ}

theorem W_pos (hp : 0 < η*p) : 0 < W a p b η :=
  add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)

theorem sum_id (he : η^2 = 1) (hd : 0 ≤ p^2 - 4*a*b) :
    W a p b η ^ 2 + 4*a*b = 2*(η*p)*W a p b η := by
  unfold W
  linear_combination Real.sq_sqrt hd - p^2*he

theorem difference_id (he : η^2 = 1) (hd : 0 ≤ p^2 - 4*a*b) :
    W a p b η ^ 2 - 4*a*b = 2 * W a p b η * Real.sqrt (p^2 - 4*a*b) := by
  unfold W
  linear_combination p^2*he - Real.sq_sqrt hd

theorem ratio_bounds (hw : 0 < w) (b : ℝ) : 0 ≤ ratio w b ∧ ratio w b < 1 := by
  have h : 0 < w + 2*|b| := by positivity
  exact ⟨by unfold ratio; positivity,(div_lt_one h).mpr (lt_add_of_pos_left _ hw)⟩

theorem ratio_zero (hw : 0 < w) : ratio w b = 0 ↔ b = 0 := by
  have h : 0 < w + 2*|b| := by positivity
  simp [ratio,div_eq_iff h.ne']

theorem line_zero (hw : 0 < w) (hs : s^2 = 1) (hx : x ∈ Icc (0:ℝ) 1) :
    line w s b x = 0 ↔ s*b ≤ 0 ∧ x = ratio w b := by
  have h : 0 < w + 2*|b| := by positivity
  have rat (h0 : s*b ≤ 0) : |b| = -(s*b) := by
    rw [← abs_of_nonpos h0,abs_mul,abs_sign hs,one_mul]
  rw [ratio,eq_div_iff h.ne']
  unfold line
  constructor
  · intro he
    have x1 : x < 1 := lt_of_le_of_ne hx.2 (by intro e; rw [e] at he; simp [hw.ne'] at he)
    have h0 : s*b ≤ 0 := by
      by_contra! h'
      exact (add_pos_of_nonneg_of_pos (mul_nonneg hw.le hx.1)
        (mul_pos (mul_pos (by norm_num) h') (sub_pos.mpr x1))).ne' he
    refine ⟨h0,?_⟩
    rw [rat h0]
    linear_combination he
  · rintro ⟨h0,hx⟩
    rw [rat h0] at hx
    linear_combination hx

theorem factor (hw : w^2+4*a*b = 2*p*w) (hs : s^2=1) :
    line w s b x * line w s a (1-x) = 2*w*s * inner a p b s x := by
  unfold line inner
  linear_combination x*(1-x)*hw + x*(1-x)*(4*a*b - 2*w*p)*hs

theorem inner_iff (he : η^2 = 1) (hp : 0 < η*p) (hd : 0 ≤ p^2 - 4*a*b)
    (hs : σ^2 = 1) (hx : x ∈ Icc (0:ℝ) 1) :
    inner a p b σ x = 0 ↔
      (σ*η*b ≤ 0 ∧ x = ratio (W a p b η) b) ∨
      (σ*η*a ≤ 0 ∧ x = 1 - ratio (W a p b η) a) := by
  let w := W a p b η
  have hw : 0 < w := W_pos hp
  have ht : (σ*η)^2 = 1 := by rw [mul_pow,hs,he,one_mul]
  have hne : 2*w*(σ*η) ≠ 0 := by
    apply mul_ne_zero (by positivity)
    intro ho
    simp [ho] at ht
  have comp : inner a (η*p) b (σ*η) x = inner a p b σ x := by
    unfold inner
    linear_combination σ*x*(1-x)*p*he
  have h1 : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have eq := factor (x := x) (sum_id he hd) ht
  rw [comp] at eq
  rw [← mul_eq_zero_iff_left hne,← eq,mul_eq_zero,line_zero hw ht hx,line_zero hw ht h1]
  have h2 : 1-x = ratio w a ↔ x = 1-ratio w a := by constructor <;> intro h <;> linarith
  rw [h2]

theorem determinant (w s a b x : ℝ) (hs : s^2 = 1) :
    w * line w s a (1-x) - 2*(s*a)*line w s b x = (w^2-4*a*b)*(1-x) := by
  unfold line
  linear_combination -4*a*b*(1-x)*hs

theorem meet_iff (he : η^2 = 1) (hp : 0 < η*p) (hd : 0 ≤ p^2-4*a*b)
    (hs : s^2 = 1) (hf : s*b ≤ 0) (hx : x = ratio (W a p b η) b) :
    (s*a ≤ 0 ∧ x = 1-ratio (W a p b η) a) ↔ p^2-4*a*b = 0 := by
  let w := W a p b η
  have hw : 0 < w := W_pos hp
  have hn : 0 ≤ x ∧ x < 1 := hx.symm ▸ ratio_bounds hw b
  have h : line w s b x = 0 := (line_zero hw hs ⟨hn.1,hn.2.le⟩).mpr ⟨hf,hx⟩
  have h1 : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hn.2.le,sub_le_self _ hn.1⟩
  have e := determinant w s a b x hs
  rw [h,mul_zero,sub_zero,difference_id he hd] at e
  have eq : x = 1-ratio w a ↔ 1-x = ratio w a := by constructor <;> intro h <;> linarith
  change (s*a ≤ 0 ∧ x = 1-ratio w a) ↔ _
  rw [eq,← line_zero hw hs h1,← mul_eq_zero_iff_left hw.ne',e]
  change 2*w*Real.sqrt (p^2-4*a*b)*(1-x) = 0 ↔ _
  rw [mul_eq_zero_iff_right (sub_pos.mpr hn.2).ne',mul_eq_zero_iff_left
    (show 2*w ≠ 0 by positivity),Real.sqrt_eq_zero hd]

end Branch
end Ovals.Deform
end
end ModuleBranches

section ModuleMove
/-!
Return the transverse resolved curve to its original coordinates. The
comparison of derivatives uses the scale identity only along a single
variable. The vertical comparison is needed only in the interior.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Deform
open Stretch

theorem transfer_nonzero {a f g u : ℝ → ℝ} {x : ℝ} (ha : DifferentiableAt ℝ a x)
    (ha0 : a x ≠ 0) (hf0 : f x = 0) (hne : deriv f x ≠ 0)
    (hg : DifferentiableAt ℝ g (u x)) (hu : DifferentiableAt ℝ u x)
    (he : a*f =ᶠ[𝓝 x] g ∘ u) : deriv g (u x) ≠ 0 := by
  have hf := differentiableAt_of_deriv_ne_zero hne
  have h1 := ha.hasDerivAt.mul hf.hasDerivAt
  have h2 := (hg.hasDerivAt.comp x hu.hasDerivAt).congr_of_eventuallyEq he
  intro eq
  have c := h1.unique h2
  rw [hf0,mul_zero,zero_add,eq,zero_mul] at c
  exact mul_ne_zero ha0 hne c

def transverse' (F : ℝ × Plane → ℝ) (t : ℝ) (p : Plane) :=
  (0 < p.2 ∧ slope F (t,p) ≠ 0) ∨ slope (turn F) (t,p.swap) ≠ 0

theorem near_transverse {F : ℝ × Plane → ℝ} {p : Plane}
    (h : Transverse F 0 p (-1) 1 0 3) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), transverse' F z.1 z.2 := by
  rcases h with ⟨hx,hc,hn⟩|⟨_,hc,hn⟩
  · have c : ContinuousAt (fun z : ℝ × Plane => z.2.2) (0,p) := by fun_prop
    filter_upwards [c.eventually (lt_mem_nhds hx.1),hc.eventually_ne hn] with z hz he
    exact Or.inl ⟨hz,he⟩
  · have c : ContinuousAt (fun z : ℝ × Plane => (z.1,z.2.swap)) (0,p) := by fun_prop
    have hh := hc.comp (f := fun z : ℝ × Plane => (z.1,z.2.swap)) (x := (0,p)) c
    filter_upwards [hh.eventually_ne hn] with z hz
    exact Or.inr hz

variable {D P Q : Plane → ℝ} {x t σ q : ℝ}

theorem R_diff (ht : 0 < t) (hx : 0 ≤ x) : DifferentiableAt ℝ (R t) x := by
  have hn : disc t x ≠ 0 := (disc_pos ht hx).ne'
  have d : DifferentiableAt ℝ (disc t) x := by unfold disc; fun_prop
  have hs := d.sqrt hn
  unfold R Y
  fun_prop (disch := assumption)

namespace Frame
variable (B : Frame D P Q)
include B

theorem transfer (ht : 0 < t) (hs : σ^2 = 1)
    (hx : 0 ≤ x) (hz : H D P Q σ (t,q,x) = 0)
    (h : transverse' (H D P Q σ) t (q,x)) :
    nonsingular (Deform.next D P Q t) (q,σ*R t x) := by
  have hd := (smooth_next B.hd B.hp B.hq t).differentiable one_ne_zero
  have ne := pow_ne_zero 2 (add_pos_of_nonneg_of_pos (bounds ht.le hx).2.2 ht).ne'
  rcases h with ⟨hx',h⟩|h
  · right
    have dr := R_diff ht hx
    refine transfer_nonzero (a := fun y => (R t y + t)^2)
      (f := fun y => H D P Q σ (t,q,y)) (u := fun y => σ*R t y)
      (g := fun r => Deform.next D P Q t (q,r)) (x := x)
      (by fun_prop) ne hz h (by fun_prop) (by fun_prop) ?_
    filter_upwards [lt_mem_nhds (show 0 < x from hx')] with y hy
    exact scale D P Q q hs ht (le_of_lt hy)
  · left
    refine transfer_nonzero (a := fun _ => (R t x+t)^2)
      (f := fun y => H D P Q σ (t,y,x)) (u := id)
      (g := fun y => Deform.next D P Q t (y,σ*R t x)) (x := q)
      (by fun_prop) ne hz h (by fun_prop) (by fun_prop) ?_
    exact Eventually.of_forall (fun y => scale D P Q y hs ht hx)

theorem cut_regular (hs : σ^2 = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      ∀ p ∈ cut (Deform.next D P Q t) σ, nonsingular (Deform.next D P Q t) (p.1,σ*p.2) := by
  have h := regular_near (K := box) (isCompact_Icc.prod isCompact_Icc)
    (cont_H B.hd.continuous B.hp.continuous B.hq.continuous σ)
    (transverse' (H D P Q σ)) (t₀ := 0) (fun z hz => near_transverse (B.transverse hs z hz))
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht h1 loc p hp
  have pos : 0 < t := ht
  rw [← range_shrink D P Q hs pos (loc_cut loc hs)] at hp
  obtain ⟨⟨q,x⟩,h2,rfl⟩ := hp
  exact B.transfer pos hs h2.1.2.1 h2.2 (h1 _ h2)

theorem new_regular : ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
    ∀ p, Deform.next D P Q t p = 0 → nonsingular (Deform.next D P Q t) p := by
  filter_upwards [B.cut_regular (σ := 1) (by norm_num),B.cut_regular (σ := -1) (by norm_num)]
    with t h1 h2 loc p hp
  rcases le_total 0 p.2 with h | h
  · simpa using h1 loc p ⟨h,by simpa using hp⟩
  · simpa using h2 loc (p.1,-p.2) ⟨neg_nonneg.mpr h,by simpa using hp⟩

theorem persists {ι : Type*} [Finite ι] (hs : σ^2 = 1)
    (A : Cover (zeros box (H D P Q σ) 0) ι) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      ∃ K : Cover (cut (Deform.next D P Q t) σ) ι,
        ∀ i q, (q,0) ∈ A.part i → (q,0) ∈ K.part i := by
  have h := regular_persistence (cont_H B.hd.continuous B.hp.continuous B.hq.continuous σ)
    (a := -1) (b := 1) (c := 0) (d := 3) A (B.transverse hs)
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht h1 loc
  have pos : 0 < t := ht
  obtain ⟨E,contact⟩ := h1
  rw [← range_shrink D P Q hs pos (loc_cut loc hs)]
  refine ⟨E.transport (shrink t) (continuous_shrink t).continuousOn
    ((inj_shrink pos).mono inter_subset_left),?_⟩
  intro i q hi
  have hz := A.inside i hi
  have he : Q (q,0) = 0 := (fixed D P Q σ q le_rfl).symm.trans hz.2
  refine ⟨(q,0),contact i _ hi ⟨hz.1,?_⟩,shrink_fixed q pos.le⟩
  exact (fixed D P Q σ q pos.le).trans he

end Frame
end Ovals.Deform
end
end ModuleMove

section ModuleSheets
/-!
The two copies of the conic are kept distinct while the zero set is moved.
A labelled cover of the resolved limit therefore gives a labelled cover of
the entire cut curve. Membership of all points along the cut is unchanged.
-/
open Set Filter Topology
noncomputable section
namespace Ovals
abbrev Sheet := Bool × Plane

def sgn (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem sgn_false : sgn false = -1 := rfl
@[simp] theorem sgn_true : sgn true = 1 := rfl
theorem sq_sgn (s : Bool) : sgn s ^ 2 = 1 := by cases s <;> norm_num

def uncut (z : Sheet) : Plane := (z.2.1,sgn z.1*z.2.2)
def cuts (D : Plane → ℝ) : Set Sheet := {z | 0 ≤ z.2.2 ∧ D (uncut z) = 0}

theorem sign_cont : Continuous sgn := continuous_of_discreteTopology

theorem uncut_cont : Continuous uncut := by
  have h := sign_cont
  unfold uncut
  fun_prop

theorem rejoin (D : Plane → ℝ) : uncut '' cuts D = {p | D p = 0} := by
  ext p
  constructor
  · rintro ⟨z,h,rfl⟩
    exact h.2
  · intro h
    rcases le_total 0 p.2 with hp|hp
    · exact ⟨(true,p),⟨hp,by simpa [uncut] using (show D p = 0 from h)⟩,by simp [uncut]⟩
    · exact ⟨(false,p.1,-p.2),⟨neg_nonneg.mpr hp,by simpa [uncut] using
        (show D p = 0 from h)⟩,by simp [uncut]⟩

theorem uncut_inj {D : Plane → ℝ} {z u : Sheet} (hz : z ∈ cuts D) (hu : u ∈ cuts D)
    (e : uncut z = uncut u) :
    z = u ∨ (z.2.2 = 0 ∧ u.2.2 = 0 ∧ z.2.1 = u.2.1) := by
  have eq := congrArg Prod.fst e
  change z.2.1 = u.2.1 at eq
  have ev : sgn z.1 * z.2.2 = sgn u.1 * u.2.2 := congrArg Prod.snd e
  have a := hz.1
  have b := hu.1
  by_cases h : z.1 = u.1
  · left
    rw [h] at ev
    exact Prod.ext h (Prod.ext eq (mul_left_cancel₀ (by cases e : u.1 <;> norm_num : sgn u.1 ≠ 0) ev))
  · right
    have r : sgn z.1 = -sgn u.1 := by
      cases e₁ : z.1 <;> cases e₂ : u.1 <;> simp_all
    rw [r,neg_mul,← mul_neg] at ev
    have er := mul_left_cancel₀ (by cases e : u.1 <;> norm_num : sgn u.1 ≠ 0) ev
    exact ⟨by linarith,by linarith,eq⟩

namespace Deform
def domain : Set Sheet := univ ×ˢ box
def both (D P Q : Plane → ℝ) (z : ℝ × Sheet) := H D P Q (sgn z.2.1) (z.1,z.2.2)
def limit (D P Q : Plane → ℝ) := zeros domain (both D P Q) 0
def collapse (t : ℝ) (z : Sheet) : Sheet := (z.1,shrink t z.2)

variable {D P Q : Plane → ℝ} {t : ℝ}
theorem domain_compact : IsCompact domain :=
  isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)

theorem cont_both (hd : Continuous D) (hp : Continuous P) (hq : Continuous Q) :
    Continuous (both D P Q) := by
  have h := sign_cont
  unfold both H coords blend inner Function.comp Stretch.R Stretch.Y Stretch.disc
  fun_prop

theorem slice_patch {s : Bool} {p : Plane}
    (h : Patch (zeros box (H D P Q (sgn s))) 0 p) :
    Patch (zeros domain (both D P Q)) 0 (s,p) := by
  intro U ho hu
  have c : Continuous (Prod.mk s : Plane → Sheet) := continuous_const.prodMk continuous_id
  obtain ⟨V,hv,hp,e⟩ := h (Prod.mk s ⁻¹' U) (ho.preimage c) hu
  refine ⟨{s} ×ˢ V,(isOpen_discrete _).prod hv,⟨rfl,hp⟩,?_⟩
  filter_upwards [e] with t ht
  obtain ⟨A,ha,g,k⟩ := ht
  refine ⟨Prod.mk s '' A,ha.image _ c.continuousOn,?_,?_⟩
  · rintro ⟨r,w⟩ ⟨⟨⟨_,hw⟩,he⟩,hr,hv⟩
    change r = s at hr
    subst r
    exact ⟨w,g ⟨⟨hw,he⟩,hv⟩,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    have f := k hw
    exact ⟨⟨⟨mem_univ _,f.1.1⟩,f.1.2⟩,f.2⟩

theorem cont_collapse (t : ℝ) : Continuous (collapse t) :=
  continuous_fst.prodMk ((continuous_shrink t).comp continuous_snd)

theorem inj_collapse (ht : 0 < t) : InjOn (collapse t) domain := by
  intro u hu v hv h
  have e := congrArg Prod.snd h
  have f := congrArg Prod.fst h
  exact Prod.ext f (inj_shrink ht hu.2 hv.2 e)

theorem image_collapse (ht : 0 < t) (hl : localized (Deform.next D P Q t)) :
    collapse t '' zeros domain (both D P Q) t = cuts (Deform.next D P Q t) := by
  have cover (s : Bool) := range_shrink D P Q (sq_sgn s) ht (loc_cut hl (sq_sgn s))
  ext z
  constructor
  · rintro ⟨⟨s,p⟩,⟨⟨_,h⟩,e⟩,rfl⟩
    change shrink t p ∈ cut (Deform.next D P Q t) (sgn s)
    rw [← cover s]
    exact ⟨p,⟨h,e⟩,rfl⟩
  · intro hz
    change z.2 ∈ cut (Deform.next D P Q t) (sgn z.1) at hz
    rw [← cover z.1] at hz
    obtain ⟨p,hp,he⟩ := hz
    exact ⟨(z.1,p),⟨⟨mem_univ _,hp.1⟩,hp.2⟩,Prod.ext rfl he⟩

theorem fixed_iff (ht : 0 ≤ t) (s : Bool) (q : ℝ) :
    (s,q,0) ∈ zeros domain (both D P Q) t ↔ (s,q,0) ∈ limit D P Q := by
  change (_ ∧ H D P Q (sgn s) (t,q,0) = 0) ↔ (_ ∧ H D P Q (sgn s) (0,q,0) = 0)
  rw [fixed D P Q _ q ht,fixed D P Q _ q le_rfl]

theorem Frame.both_persist (B : Frame D P Q) {ι : Type*} [Finite ι] (A : Cover (limit D P Q) ι) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      ∃ K : Cover (cuts (Deform.next D P Q t)) ι, ∀ i s q, (s,q,0) ∈ A.part i ↔
        (s,q,0) ∈ K.part i := by
  have hf := cont_both B.hd.continuous B.hp.continuous B.hq.continuous
  have h := states_persist domain_compact hf A (fun ⟨s,p⟩ hz =>
    slice_patch (patch_transverse (cont_H B.hd.continuous B.hp.continuous B.hq.continuous _)
      ⟨hz.1.2,hz.2⟩ (B.transverse (sq_sgn s) p ⟨hz.1.2,hz.2⟩)))
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht h1 loc
  have pos : 0 < t := ht
  obtain ⟨E,contact⟩ := h1
  rw [← image_collapse pos loc]
  let L := E.transport (collapse t) (cont_collapse t).continuousOn
    ((inj_collapse pos).mono inter_subset_left)
  have fixedPt (s : Bool) (q : ℝ) : collapse t (s,q,0) = (s,q,0) :=
    Prod.ext rfl (shrink_fixed q pos.le)
  have f (i : ι) (s : Bool) (q : ℝ) (hi : (s,q,0) ∈ A.part i) :
      (s,q,0) ∈ L.part i :=
    ⟨(s,q,0),contact i _ hi ((fixed_iff pos.le s q).mpr (A.inside i hi)),fixedPt s q⟩
  refine ⟨L,fun i s q => ⟨f i s q,?_⟩⟩
  intro he
  have mem := L.inside i he
  obtain ⟨z,hz,ez⟩ := mem
  have eq : z = (s,q,0) := by
    have v := congrArg Prod.fst ez
    have w := congrArg Prod.snd ez
    change shrink t z.2 = (q,0) at w
    have nq := congrArg Prod.fst w
    have nr := congrArg Prod.snd w
    change Stretch.R t z.2.2 = 0 at nr
    have k := Stretch.from_inverse pos hz.1.2.2.1
    rw [nr] at k
    have h0 : z.2.2 = 0 := by simpa [Stretch.expand] using k.symm
    exact Prod.ext v (Prod.ext nq h0)
  obtain ⟨j,hj⟩ := A.index ((fixed_iff pos.le s q).mp (eq ▸ hz))
  exact (L.separate (f j s q hj) he) ▸ hj

end Deform
end Ovals
end
end ModuleSheets

section ModuleBand
/-!
A closed interval on which the conic discriminant is nonnegative. Its
two endpoint turns are the only possible contacts between the front and
rear branches.
-/
open Set
noncomputable section
namespace Ovals.Deform
open Branch

def layer (a p b : ℝ → ℝ) : Set Sheet :=
  {z | z.2.2 ∈ Icc (0:ℝ) 1 ∧ inner (a z.2.1) (p z.2.1) (b z.2.1) (sgn z.1) z.2.2 = 0}

structure Band (a p b : ℝ → ℝ) where
  lo : ℝ
  hi : ℝ
  order : lo < hi
  η : ℝ
  unit : η^2 = 1
  sign : ∀ q ∈ Icc lo hi, 0 < η*p q
  left : delta a p b lo = 0
  right : delta a p b hi = 0
  positive : ∀ q ∈ Ioo lo hi, 0 < delta a p b q
  ca : Continuous a
  cp : Continuous p
  cb : Continuous b

namespace Band
variable {a p b : ℝ → ℝ} (B : Band a p b) {s : Bool} {q x : ℝ}

def I := Icc B.lo B.hi
def weight (q : ℝ) := W (a q) (p q) (b q) B.η
def front (q : ℝ) := ratio (B.weight q) (b q)
def rear (q : ℝ) := 1-ratio (B.weight q) (a q)
def low (s : Bool) (q x : ℝ) := sgn s*B.η*b q ≤ 0 ∧ x = B.front q
def high (s : Bool) (q x : ℝ) := sgn s*B.η*a q ≤ 0 ∧ x = B.rear q
def region : Set Sheet := {z | z.2.1 ∈ B.I ∧ z ∈ layer a p b}

theorem lo_mem : B.lo ∈ B.I := left_mem_Icc.mpr B.order.le
theorem hi_mem : B.hi ∈ B.I := right_mem_Icc.mpr B.order.le

theorem nonneg (h : q ∈ B.I) : 0 ≤ delta a p b q := by
  rcases h.1.eq_or_lt with h1|h1
  · exact h1 ▸ B.left.ge
  rcases h.2.eq_or_lt with h2|h2
  · exact h2.symm ▸ B.right.ge
  exact (B.positive q ⟨h1,h2⟩).le

theorem zero (h : q ∈ B.I) : delta a p b q = 0 ↔ q = B.lo ∨ q = B.hi := by
  constructor
  · intro he
    by_contra! hc
    exact (B.positive q ⟨lt_of_le_of_ne h.1 hc.1.symm,lt_of_le_of_ne h.2 hc.2⟩).ne' he
  · rintro (rfl|rfl)
    · exact B.left
    · exact B.right

theorem weight_pos (h : q ∈ B.I) : 0 < B.weight q := W_pos (B.sign q h)

theorem front_bounds (h : q ∈ B.I) : 0 ≤ B.front q ∧ B.front q < 1 :=
  ratio_bounds (B.weight_pos h) _
theorem rear_bounds (h : q ∈ B.I) : 0 < B.rear q ∧ B.rear q ≤ 1 := by
  have v := ratio_bounds (B.weight_pos h) (a q)
  exact ⟨sub_pos.mpr v.2,sub_le_self _ v.1⟩

theorem front_zero (h : q ∈ B.I) : B.front q = 0 ↔ b q = 0 := ratio_zero (B.weight_pos h)
theorem rear_one (h : q ∈ B.I) : B.rear q = 1 ↔ a q = 0 := by
  rw [rear, sub_eq_self, ratio_zero (B.weight_pos h)]

theorem weight_cont : Continuous B.weight := by
  have ha := B.ca
  have hp := B.cp
  have hb := B.cb
  unfold weight W
  fun_prop

theorem front_cont : ContinuousOn B.front B.I := by
  have hb := B.cb
  have hw := B.weight_cont
  unfold front ratio
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro q h
  exact (add_pos_of_pos_of_nonneg (B.weight_pos h) (by positivity)).ne'

theorem rear_cont : ContinuousOn B.rear B.I := by
  have ha := B.ca
  have hw := B.weight_cont
  unfold rear ratio
  apply continuousOn_const.sub
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro q h
  exact (add_pos_of_pos_of_nonneg (B.weight_pos h) (by positivity)).ne'

theorem classify (h : q ∈ B.I) : (s,q,x) ∈ layer a p b ↔ B.low s q x ∨ B.high s q x := by
  have eq := fun hx : x ∈ Icc (0:ℝ) 1 =>
    inner_iff B.unit (B.sign q h) (B.nonneg h) (sq_sgn s) hx
  constructor
  · intro e
    exact (eq e.1).mp e.2
  · intro e
    have hx : x ∈ Icc (0:ℝ) 1 := by
      rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact ⟨(B.front_bounds h).1,(B.front_bounds h).2.le⟩
      · exact ⟨(B.rear_bounds h).1.le,(B.rear_bounds h).2⟩
    exact ⟨hx,(eq hx).mpr e⟩

theorem meet (h : q ∈ B.I) (hf : B.low s q x) :
    B.high s q x ↔ q = B.lo ∨ q = B.hi := by
  have he : (sgn s * B.η)^2 = 1 := by rw [mul_pow,sq_sgn,B.unit,one_mul]
  exact (meet_iff B.unit (B.sign q h) (B.nonneg h) he hf.1 hf.2).trans (B.zero h)

theorem pos_classify (he : B.η = 1) (h : q ∈ B.I) :
    (s,q,x) ∈ layer a p b ↔
    (sgn s * b q ≤ 0 ∧ x = B.front q) ∨ (sgn s * a q ≤ 0 ∧ x = B.rear q) := by
  rw [B.classify h]
  simp only [low,high,he,mul_one]

theorem pos_meet (he : B.η = 1) (h : q ∈ B.I) (hl : sgn s*b q ≤ 0) (hf : x = B.front q) :
    (sgn s*a q ≤ 0 ∧ x = B.rear q) ↔ q = B.lo ∨ q = B.hi := by
  simpa only [high,he,mul_one] using B.meet h
    (show B.low s q x from ⟨by simpa only [he,mul_one] using hl,hf⟩)

end Band
end Ovals.Deform
end
end ModuleBand

section ModuleZone
/-!
Unmarked discriminant intervals produce individual compact connected
components. Each consists of two graphs meeting at the two endpoints,
and it stays strictly between the line and the seam.
-/
open Set
noncomputable section
namespace Ovals

def graph (s : Bool) (f : ℝ → ℝ) (I : Set ℝ) : Set Sheet :=
  {z | z.1 = s ∧ z.2.1 ∈ I ∧ z.2.2 = f z.2.1}

theorem graph_range (s : Bool) (f : ℝ → ℝ) (I : Set ℝ) :
    graph s f I = (fun q => (s,q,f q)) '' I := by
  ext z
  constructor
  · rintro ⟨e,h,r⟩
    exact ⟨z.2.1,h,Prod.ext e.symm (Prod.ext rfl r.symm)⟩
  · rintro ⟨q,h,rfl⟩
    exact ⟨rfl,h,rfl⟩

theorem graph_compact {f : ℝ → ℝ} {I : Set ℝ} (s : Bool) (hc : ContinuousOn f I)
    (hi : IsCompact I) : IsCompact (graph s f I) := by
  rw [graph_range]
  exact hi.image_of_continuousOn (continuousOn_const.prodMk (continuousOn_id.prodMk hc))

theorem graph_connected {f : ℝ → ℝ} {I : Set ℝ} (s : Bool) (hc : ContinuousOn f I)
    (hi : IsConnected I) : IsConnected (graph s f I) := by
  rw [graph_range]
  exact hi.image _ (continuousOn_const.prodMk (continuousOn_id.prodMk hc))

namespace Deform.Band
variable {a p b : ℝ → ℝ} (B : Band a p b)

def clear := ∀ q ∈ B.I, 0 < a q ∧ 0 < b q

theorem opp : ∃ s : Bool, sgn s = -B.η := by
  have h := B.unit
  rcases sq_eq_one_iff.mp h with e|e
  · exact ⟨false,by simp [e]⟩
  · exact ⟨true,by simp [e]⟩

theorem orient {s : Bool} (he : sgn s = -B.η) (u : Bool) {x : ℝ} (hx : 0 < x) :
    sgn u*B.η*x ≤ 0 ↔ u = s := by
  have hh : B.η = -sgn s := by linarith
  rw [hh]
  cases s <;> cases u <;> simp [hx.not_ge,hx.le]

theorem region_graphs (h : B.clear) {s : Bool} (he : sgn s = -B.η) :
    B.region = graph s B.front B.I ∪ graph s B.rear B.I := by
  ext z
  rcases z with ⟨u,q,x⟩
  change q ∈ B.I ∧ (u,q,x) ∈ layer a p b ↔
    (u = s ∧ q ∈ B.I ∧ x = B.front q) ∨ (u = s ∧ q ∈ B.I ∧ x = B.rear q)
  by_cases hh : q ∈ B.I
  · rw [B.classify hh]
    simp only [low,high,B.orient he u (h q hh).1,B.orient he u (h q hh).2,hh,true_and]
  · simp [hh]

theorem region_compact (h : B.clear) : IsCompact B.region := by
  obtain ⟨s,he⟩ := B.opp
  rw [B.region_graphs h he]
  exact (graph_compact s B.front_cont isCompact_Icc).union (graph_compact s B.rear_cont isCompact_Icc)

theorem region_connected (h : B.clear) : IsConnected B.region := by
  obtain ⟨s,he⟩ := B.opp
  have ci : IsConnected B.I := isConnected_Icc B.order.le
  have f : B.low s B.lo (B.front B.lo) :=
    ⟨(B.orient he s (h _ B.lo_mem).2).mpr rfl,rfl⟩
  have g := (B.meet B.lo_mem f).mpr (Or.inl rfl)
  rw [B.region_graphs h he]
  refine IsConnected.union ?_ (graph_connected s B.front_cont ci) (graph_connected s B.rear_cont ci)
  exact ⟨(s,B.lo,B.front B.lo),⟨rfl,B.lo_mem,rfl⟩,⟨rfl,B.lo_mem,g.2⟩⟩

theorem region_inside (h : B.clear) {z : Sheet} (hz : z ∈ B.region) :
    z.2.2 ∈ Ioo (0:ℝ) 1 := by
  rcases z with ⟨s,q,x⟩
  have hh : q ∈ B.I := hz.1
  change x ∈ Ioo (0:ℝ) 1
  rcases (B.classify hh).mp hz.2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨lt_of_le_of_ne (B.front_bounds hh).1
      (fun he => (h q hh).2.ne' ((B.front_zero hh).mp he.symm)), (B.front_bounds hh).2⟩
  · exact ⟨(B.rear_bounds hh).1,lt_of_le_of_ne (B.rear_bounds hh).2
      (fun he => (h q hh).1.ne' ((B.rear_one hh).mp he))⟩

end Deform.Band
namespace Deform

structure Zones (a p b : ℝ → ℝ) (n : ℕ) where
  main : Band a p b
  sign : main.η = 1
  rest : Fin n → Band a p b
  positive : ∀ i, (rest i).clear
  apart : ∀ i, Disjoint main.I (rest i).I
  separate : ∀ i j, i ≠ j → Disjoint (rest i).I (rest j).I
  fill : ∀ q, 0 ≤ delta a p b q → q ∈ main.I ∨ ∃ i, q ∈ (rest i).I

namespace Zones
variable {a p b : ℝ → ℝ} {n : ℕ} (Z : Zones a p b n)

theorem covers {z : Sheet} (h : z ∈ layer a p b) :
    z ∈ Z.main.region ∨ ∃ i, z ∈ (Z.rest i).region := by
  rcases Z.fill z.2.1 (delta_nonneg (sq_sgn z.1) h.2) with hq|⟨i,hq⟩
  · exact Or.inl ⟨hq,h⟩
  · exact Or.inr ⟨i,hq,h⟩

theorem index {z : Sheet} {i j : Fin n} (hi : z ∈ (Z.rest i).region)
    (hj : z ∈ (Z.rest j).region) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp (Z.separate i j h) hi.1 hj.1

end Zones
end Deform
end Ovals
end
end ModuleZone

section ModulePins
/-!
An ordered even family of simple roots. The m bounded intervals are
indexed by Fin m. The index none denotes the two exterior rays together.
The sheet of the first bounded gap is positive and the sheets alternate.
-/
open Set
noncomputable section
namespace Ovals

structure Pins (m : ℕ) where
  root : Fin (m+1) → ℝ
  strict : StrictMono root
  odd : m % 2 = 1

namespace Pins
variable {m : ℕ} (R : Pins m)

abbrev Gap (m : ℕ) := Option (Fin m)

def face : Gap m → Bool
  | none => false
  | some i => decide (i.val % 2 = 0)

def first := R.root 0
def last := R.root (Fin.last m)
def left (i : Fin m) := R.root i.castSucc
def right (i : Fin m) := R.root i.succ

def tip : Gap m → ℝ → Prop
  | none, q => q = R.first ∨ q = R.last
  | some i, q => q = R.left i ∨ q = R.right i

def span : Gap m → Set ℝ
  | none => Iic R.first ∪ Ici R.last
  | some i => Icc (R.left i) (R.right i)

def contact (j : Gap m) (s : Bool) (q : ℝ) := s = face j ∧ R.tip j q

structure Fits (a : ℝ → ℝ) : Prop where
  simple : Deform.simple a
  marks : ∀ i, a (R.root i) = 0
  outside : ∀ q, q < R.first ∨ R.last < q → 0 < a q
  gap : ∀ i : Fin m, ∀ q ∈ Ioo (R.left i) (R.right i), sgn (face (some i)) * a q < 0

include R in
theorem pos : 0 < m := by have := R.odd; omega

theorem distinct : R.first < R.last := R.strict (show (0 : Fin (m+1)) < Fin.last m from R.pos)
theorem left_right (i : Fin m) : R.left i < R.right i := R.strict Fin.castSucc_lt_succ
theorem bounds (i : Fin (m+1)) : R.first ≤ R.root i ∧ R.root i ≤ R.last :=
  ⟨R.strict.monotone (Fin.zero_le _),R.strict.monotone (Fin.le_last _)⟩

theorem right_left {i j : Fin m} (h : i < j) : R.right i ≤ R.left j :=
  R.strict.monotone (show i.succ ≤ j.castSucc from h)

theorem face_next {i j : Fin m} (h : j.val = i.val + 1) :
    face (some i) ≠ face (some j) := by
  simp only [face,ne_eq,decide_eq_decide]
  omega

theorem face_first {i : Fin m} (h : i.val = 0) : face (some i) = true := by simp [face,h]
include R in
theorem face_last {i : Fin m} (h : i.val + 1 = m) : face (some i) = true := by
  have := R.odd
  simp only [face,decide_eq_true_eq]
  omega

theorem gap_of_between {q : ℝ} (h : R.first ≤ q) (k : q ≤ R.last) :
    ∃ i : Fin m, q ∈ Icc (R.left i) (R.right i) := by
  classical
  let S := Finset.univ.filter fun i : Fin (m+1) => R.root i ≤ q
  have h0 : (0 : Fin (m+1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  let j := S.max' ⟨0,h0⟩
  have hj : j ∈ S := Finset.max'_mem S _
  have hjq := (Finset.mem_filter.mp hj).2
  by_cases e : j.val = m
  · let i : Fin m := ⟨m-1,by have := R.odd; omega⟩
    have hi : i.succ = Fin.last m := by ext; simp [i]; have := R.odd; omega
    have he : j = Fin.last m := Fin.ext e
    refine ⟨i,?_,?_⟩
    · exact (R.left_right i).le.trans (by rw [right,hi,← he];exact hjq)
    · rwa [right,hi]
  · let i : Fin m := ⟨j.val,by omega⟩
    have hi : i.castSucc = j := Fin.ext rfl
    refine ⟨i,by rw [left,hi];exact hjq,?_⟩
    by_contra! hq
    have hi' : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq.le⟩
    have hh : i.succ ≤ j := Finset.le_max' S _ hi'
    rw [← hi] at hh
    exact not_le.mpr (show i.castSucc < i.succ from Fin.castSucc_lt_succ) hh

end Pins
end Ovals
end
end ModulePins

section ModuleTiling
/-!
Each sheet is tiled by the closures of the gaps with the matching sign.
At an endpoint there is exactly one incident gap on either sheet.
-/
open Set
noncomputable section
namespace Ovals.Pins
variable {m : ℕ} {R : Pins m} {a : ℝ → ℝ} {q : ℝ} {i j : Gap m}

theorem tip_span (h : R.tip i q) : q ∈ R.span i := by
  cases i with
  | none =>
    rcases h with rfl|rfl
    · exact Or.inl (mem_Iic.mpr le_rfl)
    · exact Or.inr (mem_Ici.mpr le_rfl)
  | some k =>
    rcases h with rfl|rfl
    · exact left_mem_Icc.mpr (R.left_right k).le
    · exact right_mem_Icc.mpr (R.left_right k).le

theorem exists_span (R : Pins m) (q : ℝ) : ∃ i, q ∈ R.span i := by
  by_cases h : q ≤ R.first ∨ R.last ≤ q
  · exact ⟨none,h⟩
  push Not at h
  obtain ⟨i,hi⟩ := R.gap_of_between h.1.le h.2.le
  exact ⟨some i,hi⟩

private theorem meet_outer {k : Fin m} (ho : q ∈ R.span none)
    (hi : q ∈ R.span (some k)) : face (some k) = true := by
  change q ∈ Icc (R.left k) (R.right k) at hi
  rcases ho with h|h
  · have he : R.left k = R.first := (hi.1.trans h).antisymm (R.bounds k.castSucc).1
    have e : k.castSucc = 0 := R.strict.injective he
    exact face_first (congrArg Fin.val e)
  · have he : R.right k = R.last := (R.bounds k.succ).2.antisymm (h.trans hi.2)
    have e : k.succ = Fin.last m := R.strict.injective he
    exact R.face_last (congrArg Fin.val e)

private theorem meet_inner {k l : Fin m} (hk : q ∈ R.span (some k))
    (hl : q ∈ R.span (some l)) (h : k < l) : face (some k) ≠ face (some l) := by
  have he : R.right k = R.left l := (R.right_left h).antisymm (hl.1.trans hk.2)
  have e : k.succ = l.castSucc := R.strict.injective he
  exact face_next (congrArg Fin.val e.symm)

theorem unique_span (hi : q ∈ R.span i) (hj : q ∈ R.span j) (e : face i = face j) :
    i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some l => rw [meet_outer hi hj] at e; contradiction
  | some k =>
    cases j with
    | none => rw [meet_outer hj hi] at e; contradiction
    | some l =>
      rcases lt_trichotomy k l with h|h|h
      · exact (meet_inner hi hj h e).elim
      · rw [h]
      · exact (meet_inner hj hi h e.symm).elim

theorem unique_contact {s : Bool} (hi : R.contact i s q) (hj : R.contact j s q) : i = j :=
  unique_span (tip_span hi.2) (tip_span hj.2) (hi.1.symm.trans hj.1)

theorem double_tip {s : Bool} (h : R.tip i q) : ∃ j, R.contact j s q := by
  have at_root : ∃ k, R.root k = q := by
    cases i with
    | none =>
      rcases h with h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨Fin.last m,h.symm⟩
    | some l =>
      rcases h with h|h
      · exact ⟨l.castSucc,h.symm⟩
      · exact ⟨l.succ,h.symm⟩
  obtain ⟨k,rfl⟩ := at_root
  by_cases hz : k.val = 0
  · have he : k = 0 := Fin.ext hz
    let l : Fin m := ⟨0,R.pos⟩
    cases s
    · exact ⟨none,rfl,Or.inl (congrArg R.root he)⟩
    · exact ⟨some l,(face_first (i := l) rfl).symm,Or.inl (congrArg R.root he)⟩
  let l : Fin m := ⟨k.val-1,by omega⟩
  have el : k = l.succ := Fin.ext (by simp [l];omega)
  by_cases eq : s = face (some l)
  · exact ⟨some l,eq,Or.inr (congrArg R.root el)⟩
  by_cases ht : k.val = m
  · have hh : k = Fin.last m := Fin.ext ht
    have hl : face (some l) = true := R.face_last (by simp [l];omega)
    rw [hl] at eq
    exact ⟨none,by cases s <;> simp_all [face],Or.inr (congrArg R.root hh)⟩
  let v : Fin m := ⟨k.val,by omega⟩
  have ev : k = v.castSucc := Fin.ext rfl
  have ne : face (some l) ≠ face (some v) := face_next (by simp [l,v];omega)
  refine ⟨some v,?_,Or.inl (congrArg R.root ev)⟩
  cases e : face (some l) <;> cases e' : face (some v) <;> cases s <;> simp_all

namespace Fits
variable (F : R.Fits a)
include F

theorem at_tip (h : R.tip i q) : a q = 0 := by
  cases i with
  | none =>
    rcases h with rfl|rfl
    · exact F.marks 0
    · exact F.marks (Fin.last m)
  | some k =>
    rcases h with rfl|rfl
    · exact F.marks k.castSucc
    · exact F.marks k.succ

theorem strict_inside (h : q ∈ R.span i) (e : ¬R.tip i q) : sgn (face i) * a q < 0 := by
  cases i with
  | none =>
    change ¬(q = R.first ∨ q = R.last) at e
    have r : q < R.first ∨ R.last < q := by
      rcases h with h|h
      · exact Or.inl (lt_of_le_of_ne h (fun he => e (Or.inl he)))
      · exact Or.inr (lt_of_le_of_ne h (fun he => e (Or.inr he.symm)))
    simpa [face] using F.outside q r
  | some k =>
    change ¬(q = R.left k ∨ q = R.right k) at e
    exact F.gap k q ⟨lt_of_le_of_ne h.1 (fun he => e (Or.inl he.symm)),
      lt_of_le_of_ne h.2 (fun he => e (Or.inr he))⟩

theorem zero_iff (h : q ∈ R.span i) : a q = 0 ↔ R.tip i q := by
  refine ⟨fun hz => ?_,F.at_tip⟩
  by_contra he
  have hh := F.strict_inside h he
  simp [hz] at hh

theorem nonpos (h : q ∈ R.span i) : sgn (face i) * a q ≤ 0 := by
  by_cases e : R.tip i q
  · simp [F.at_tip e]
  exact (F.strict_inside h e).le

theorem cover {s : Bool} (h : sgn s * a q ≤ 0) : ∃ i, s = face i ∧ q ∈ R.span i := by
  obtain ⟨j,hj⟩ := exists_span R q
  by_cases e : R.tip j q
  · obtain ⟨k,hk⟩ := double_tip (s := s) e
    exact ⟨k,hk.1,tip_span hk.2⟩
  refine ⟨j,?_,hj⟩
  have u := F.strict_inside hj e
  cases e : face j <;> cases s <;> simp_all <;> linarith

theorem contact_of_zero (s : Bool) (h : a q = 0) : ∃ i, R.contact i s q := by
  obtain ⟨i,hi⟩ := exists_span R q
  exact double_tip ((F.zero_iff hi).mp h)

end Fits
end Ovals.Pins
end
end ModuleTiling

section ModuleJoin
/-!
Recover the compact components in the plane. Each bounded gap meets the
next at their common endpoint and the first meets the exterior. The two
sheets cannot identify any point of an unmarked component with another one.
-/
open Set
noncomputable section
namespace Ovals
open Pins

def Cover.relabel {X : Type*} [TopologicalSpace X] [T2Space X] {U V : Type*} [Finite U] [Finite V]
    {S : Set X} (A : Cover S U) (e : V ≃ U) : Cover S V where
  part i := A.part (e i)
  compact i := A.compact _
  connected i := A.connected _
  separate h g := e.injective (A.separate h g)
  cover := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := A.index h
      exact mem_iUnion.mpr ⟨e.symm i,by simpa using hi⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact A.inside _ hi

structure Marked {m : ℕ} (R : Pins m) (Z : Set Sheet) (U : Type) [Finite U] where
  A : Cover Z (U ⊕ Gap m)
  clean : ∀ i s q, (s,q,0) ∉ A.part (.inl i)
  ports : ∀ i s q, (s,q,0) ∈ A.part (.inr i) ↔ R.contact i s q

namespace Marked
variable {m : ℕ} {R : Pins m} {U : Type} [Finite U]
variable {D P Q : Plane → ℝ}
variable (K : Marked R (cuts D) U)

def forget : U ⊕ Gap m → Option U
  | .inl i => some i
  | .inr _ => none

def arc (i : Gap m) := uncut '' K.A.part (.inr i)
def joined : Option U → Set Plane
  | some i => uncut '' K.A.part (.inl i)
  | none => ⋃ i, K.arc i

theorem endpoint {i : Gap m} {q : ℝ} (h : R.tip i q) : (q,0) ∈ K.arc i :=
  ⟨(face i,q,0),(K.ports _ _ _).mpr ⟨rfl,h⟩,by simp [uncut]⟩

theorem connected : IsConnected (K.joined none) := by
  apply IsConnected.iUnion_of_reflTransGen (s := K.arc)
    (fun i => (K.A.connected (.inr i)).image uncut uncut_cont.continuousOn)
  let E := fun i j => (K.arc i ∩ K.arc j).Nonempty
  have path (n : ℕ) (h : n < m) :
      Relation.ReflTransGen E none (some ⟨n,h⟩) ∧
      Relation.ReflTransGen E (some ⟨n,h⟩) none := by
    induction n with
    | zero =>
      have hl := K.endpoint (i := none) (q := R.first) (Or.inl rfl)
      have hr := K.endpoint (i := some ⟨0,h⟩) (q := R.first) (Or.inl rfl)
      exact ⟨.single ⟨_,hl,hr⟩,.single ⟨_,hr,hl⟩⟩
    | succ n ih =>
      have hn : n < m := by omega
      obtain ⟨p,r⟩ := ih hn
      have hl := K.endpoint (i := some ⟨n,hn⟩) (q := R.right ⟨n,hn⟩) (Or.inr rfl)
      have hr := K.endpoint (i := some ⟨n+1,h⟩) (q := R.right ⟨n,hn⟩) (Or.inl rfl)
      exact ⟨p.tail ⟨_,hl,hr⟩,.head ⟨_,hr,hl⟩ r⟩
  have fromBase (i : Gap m) : Relation.ReflTransGen E none i ∧ Relation.ReflTransGen E i none := by
    cases i with
    | none => exact ⟨.refl,.refl⟩
    | some i => exact path i i.isLt
  exact fun i j => (fromBase i).2.trans (fromBase j).1

theorem member {x : Plane} {i : Option U} :
    x ∈ K.joined i ↔ ∃ j : U ⊕ Gap m, forget j = i ∧ x ∈ uncut '' K.A.part j := by
  constructor
  · cases i with
    | none =>
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact ⟨.inr j,rfl,hj⟩
    | some i => exact fun h => ⟨.inl i,rfl,h⟩
  · rintro ⟨j,rfl,h⟩
    cases j with
    | inl i => exact h
    | inr j => exact mem_iUnion.mpr ⟨j,h⟩

theorem at_line {j : U ⊕ Gap m} {z : Sheet} (hz : z ∈ K.A.part j) (he : z.2.2 = 0) :
    forget j = none := by
  cases j with
  | inr _ => rfl
  | inl i =>
    have e : z = (z.1,z.2.1,0) := Prod.ext rfl (Prod.ext rfl he)
    exact (K.clean i _ _ (e ▸ hz)).elim

def reassemble : Cover {p | D p = 0} (Option U) where
  part := K.joined
  compact i := by
    cases i with
    | none =>
      exact isCompact_iUnion (f := K.arc) (fun j => (K.A.compact (.inr j)).image uncut_cont)
    | some i => exact (K.A.compact (.inl i)).image uncut_cont
  connected i := by
    cases i with
    | none => exact K.connected
    | some i => exact (K.A.connected (.inl i)).image uncut uncut_cont.continuousOn
  separate := by
    intro i j x hx hy
    obtain ⟨k,rfl,z,hz,rfl⟩ := K.member.mp hx
    obtain ⟨l,rfl,u,hu,e⟩ := K.member.mp hy
    rcases uncut_inj (K.A.inside l hu) (K.A.inside k hz) e with rfl|h
    · exact congrArg forget (K.A.separate hz hu)
    · exact (K.at_line hz h.2.1).trans (K.at_line hu h.1).symm
  cover := by
    rw [← rejoin D]
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,hi⟩ := K.A.index hp
      exact mem_iUnion.mpr ⟨forget i,K.member.mpr ⟨i,rfl,p,hi,rfl⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨j,_,z,hz,rfl⟩ := K.member.mp hi
      exact mem_image_of_mem uncut (K.A.inside j hz)

open Filter Topology Deform
theorem persist (A : Marked R (limit D P Q) U) (B : Frame D P Q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      Nonempty (Marked R (cuts (Deform.next D P Q t)) U) := by
  filter_upwards [B.both_persist A.A] with t ht loc
  obtain ⟨L,hl⟩ := ht loc
  exact ⟨⟨L,fun i s q h => A.clean i s q ((hl _ _ _).mpr h),
    fun i s q => (hl _ _ _).symm.trans (A.ports i s q)⟩⟩

end Marked
end Ovals
end
end ModuleJoin

section ModuleTiles
/-! Finite compact families with unique labels, before connectivity is checked.
Relabelling can add empty pieces. Two families with compatible labels can
then be joined along their common points. -/
open Set
noncomputable section
namespace Ovals

structure Tiles (S : Set Sheet) (ι : Type) where
  part : ι → Set Sheet
  compact : ∀ i, IsCompact (part i)
  inside : ∀ i, part i ⊆ S
  index : ∀ ⦃x⦄, x ∈ S → ∃ i, x ∈ part i
  separate : ∀ ⦃i j x⦄, x ∈ part i → x ∈ part j → i = j

variable {ι κ : Type} {S T : Set Sheet}

def Cover.tiles [Finite ι] (A : Cover S ι) : Tiles S ι where
  part := A.part
  compact := A.compact
  inside := A.inside
  index := fun _ => A.index
  separate := by intro i j x hx hy;exact A.separate hx hy

namespace Tiles
variable (A : Tiles S ι)
def map [Finite ι] (e : ι → κ) : Tiles S κ where
  part j := {x | ∃ i, e i = j ∧ x ∈ A.part i}
  compact j := by
    have eq : {x | ∃ i, e i = j ∧ x ∈ A.part i} = ⋃ i : {i // e i = j}, A.part i.val := by
      ext x
      constructor
      · rintro ⟨i,h,hi⟩
        exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
      · intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact ⟨i.val,i.property,hi⟩
    rw [eq]
    exact isCompact_iUnion (fun i => A.compact i.val)
  inside := by
    rintro j _ ⟨i,_,hi⟩
    exact A.inside i hi
  index := by
    intro x hx
    obtain ⟨i,hi⟩ := A.index hx
    exact ⟨e i,i,rfl,hi⟩
  separate := by
    rintro i j x ⟨k,rfl,hk⟩ ⟨l,rfl,hl⟩
    exact congrArg e (A.separate hk hl)

theorem map_eq [Finite ι] {e : ι → κ} (he : Function.Injective e) (i : ι) :
    (A.map e).part (e i) = A.part i := by
  ext x
  constructor
  · rintro ⟨k,h,hk⟩
    exact he h ▸ hk
  · exact fun h => ⟨i,rfl,h⟩

theorem map_empty [Finite ι] {e : ι → κ} {j : κ} (he : ∀ i, e i ≠ j) :
    (A.map e).part j = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨i,h,_⟩
  exact he i h

def join (B : Tiles T ι)
    (compatible : ∀ ⦃i j x⦄, x ∈ A.part i → x ∈ B.part j → i = j)
    (connected : ∀ i, IsConnected (A.part i ∪ B.part i)) : Cover (S ∪ T) ι where
  part i := A.part i ∪ B.part i
  compact i := (A.compact i).union (B.compact i)
  connected := connected
  separate := by
    rintro i j x (h|h) (k|k)
    · exact A.separate h k
    · exact compatible h k
    · exact (compatible k h).symm
    · exact B.separate h k
  cover := by
    ext x
    constructor
    · rintro (h|h)
      · obtain ⟨i,hi⟩ := A.index h
        exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := B.index h
        exact mem_iUnion.mpr ⟨i,Or.inr hi⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hi.imp (fun hx => A.inside i hx) (fun hx => B.inside i hx)

end Tiles
end Ovals
end
end ModuleTiles

section ModuleRail
/-!
Cut a graph on a closed interval at the ordered roots of a coefficient.
Every bounded gap yields a compact connected arc. The two extreme arcs
are given one label and can be joined either through their outer ends
or through their contacts with the cut.
-/
open Set
noncomputable section
namespace Ovals
open Pins

def track (a f : ℝ → ℝ) (l h : ℝ) : Set Sheet :=
  {z | z.2.1 ∈ Icc l h ∧ sgn z.1 * a z.2.1 ≤ 0 ∧ z.2.2 = f z.2.1}

structure Rail {m : ℕ} (R : Pins m) (a f : ℝ → ℝ) (l h : ℝ) : Prop where
  fits : R.Fits a
  hleft : l < R.first
  hright : R.last < h
  cont : ContinuousOn f (Icc l h)

namespace Rail
variable {m : ℕ} {R : Pins m} {a f : ℝ → ℝ} {l h q : ℝ}
variable (T : Rail R a f l h)

include T
theorem range (i : Fin (m+1)) : R.root i ∈ Icc l h :=
  ⟨T.hleft.le.trans (R.bounds i).1,(R.bounds i).2.trans T.hright.le⟩

theorem at_tip {i : Gap m} (ht : R.tip i q) : q ∈ Icc l h := by
  cases i with
  | none =>
    rcases ht with rfl|rfl
    · exact T.range 0
    · exact T.range (Fin.last _)
  | some k =>
    rcases ht with rfl|rfl
    · exact T.range k.castSucc
    · exact T.range k.succ

omit T in
private theorem closed_span (R : Pins m) (i : Gap m) : IsClosed (R.span i) := by
  cases i
  · exact isClosed_Iic.union isClosed_Ici
  · exact isClosed_Icc

def pieces (T : Rail R a f l h) : Tiles (track a f l h) (Gap m) where
  part i := graph (face i) f (Icc l h ∩ R.span i)
  compact i := graph_compact _ (T.cont.mono inter_subset_left)
    (isCompact_Icc.inter_right (closed_span _ i))
  inside := by
    rintro i ⟨s,q,x⟩ ⟨hs,⟨hq,hp⟩,hx⟩
    change s = face i at hs
    subst s
    exact ⟨hq,T.fits.nonpos hp,hx⟩
  index := by
    rintro ⟨s,q,x⟩ ⟨hq,hg,hx⟩
    obtain ⟨i,hi,hn⟩ := T.fits.cover hg
    exact ⟨i,hi,⟨hq,hn⟩,hx⟩
  separate := by
    intro i j z hi hj
    exact unique_span hi.2.1.2 hj.2.1.2 (hi.1.symm.trans hj.1)

theorem contact {i : Gap m} {s : Bool} (hc : R.contact i s q) :
    (s,q,f q) ∈ T.pieces.part i :=
  ⟨hc.1,⟨T.at_tip hc.2,tip_span hc.2⟩,rfl⟩

theorem touch_iff (i : Gap m) (s : Bool) (q : ℝ) (v : ℝ)
    (hv : ∀ q ∈ Icc l h, f q = v ↔ a q = 0) :
    (s,q,v) ∈ T.pieces.part i ↔ R.contact i s q := by
  constructor
  · rintro ⟨e,⟨hq,g⟩,r⟩
    exact ⟨e,(T.fits.zero_iff g).mp ((hv q hq).mp r.symm)⟩
  · intro he
    have e := (hv q (T.at_tip he.2)).mpr (T.fits.at_tip he.2)
    exact e ▸ T.contact he

theorem inner_connected (i : Fin m) : IsConnected (T.pieces.part (some i)) := by
  have inside : Icc (R.left i) (R.right i) ⊆ Icc l h :=
    Icc_subset_Icc (T.range i.castSucc).1 (T.range i.succ).2
  change IsConnected (graph _ _ (Icc l h ∩ Icc (R.left i) (R.right i)))
  rw [inter_eq_self_of_subset_right inside]
  exact graph_connected _ (T.cont.mono inside) (isConnected_Icc (R.left_right i).le)

theorem split : T.pieces.part none =
    graph false f (Icc l R.first) ∪ graph false f (Icc R.last h) := by
  have h0 := T.hleft
  have h1 := T.hright
  have h2 := R.distinct
  ext z
  change (z.1 = false ∧ ((l ≤ z.2.1 ∧ z.2.1 ≤ h) ∧ (z.2.1 ≤ R.first ∨ R.last ≤ z.2.1)) ∧
    z.2.2 = f z.2.1) ↔
      (z.1 = false ∧ (l ≤ z.2.1 ∧ z.2.1 ≤ R.first) ∧ z.2.2 = f z.2.1) ∨
      (z.1 = false ∧ (R.last ≤ z.2.1 ∧ z.2.1 ≤ h) ∧ z.2.2 = f z.2.1)
  constructor
  · rintro ⟨e,⟨⟨g,k⟩,r|r⟩,t⟩
    · exact Or.inl ⟨e,⟨g,r⟩,t⟩
    · exact Or.inr ⟨e,⟨r,k⟩,t⟩
  · rintro (⟨e,⟨g,r⟩,t⟩|⟨e,⟨r,k⟩,t⟩)
    · exact ⟨e,⟨⟨g,by linarith⟩,Or.inl r⟩,t⟩
    · exact ⟨e,⟨⟨by linarith,k⟩,Or.inr r⟩,t⟩

theorem attach {S : Set Sheet} (hc : IsConnected S)
    (fl : (false,l,f l) ∈ S ∨ (false,R.first,f R.first) ∈ S)
    (fr : (false,h,f h) ∈ S ∨ (false,R.last,f R.last) ∈ S) :
    IsConnected (S ∪ T.pieces.part none) := by
  have hl := T.hleft.le
  have hr := T.hright.le
  have cl := graph_connected false
    (T.cont.mono (Icc_subset_Icc le_rfl (T.range 0).2)) (isConnected_Icc hl)
  have cr := graph_connected false
    (T.cont.mono (Icc_subset_Icc (T.range (Fin.last m)).1 le_rfl)) (isConnected_Icc hr)
  rw [T.split,← union_assoc]
  refine IsConnected.union ?_ (IsConnected.union ?_ hc cl) cr
  · rcases fr with u|u
    · exact ⟨_,Or.inl u,rfl,right_mem_Icc.mpr hr,rfl⟩
    · exact ⟨_,Or.inl u,rfl,left_mem_Icc.mpr hr,rfl⟩
  · rcases fl with u|u
    · exact ⟨_,u,rfl,left_mem_Icc.mpr hl,rfl⟩
    · exact ⟨_,u,rfl,right_mem_Icc.mpr hl,rfl⟩

end Rail
end Ovals
end
end ModuleRail

section ModuleOld
/-!
The old signed curve sits one unit higher in the resolved limit. The
inner layer and this translate account for the entire compact limit.
-/
open Set
noncomputable section
namespace Ovals

def raiseSheet (z : Sheet) : Sheet := (z.1,z.2.1,z.2.2+1)
def raised (D : Plane → ℝ) := raiseSheet '' cuts D

theorem raise_cont : Continuous raiseSheet := by unfold raiseSheet; fun_prop

theorem raise_inj : Function.Injective raiseSheet := by
  rintro ⟨s,q,x⟩ ⟨u,w,y⟩ e
  simpa [raiseSheet] using e

theorem raised_height {D : Plane → ℝ} {z : Sheet} (h : z ∈ raised D) : 1 ≤ z.2.2 := by
  obtain ⟨u,hu,rfl⟩ := h
  exact le_add_of_nonneg_left hu.1

namespace Marked
open Pins
variable {m : ℕ} {R : Pins m} {U : Type} [Finite U]
variable {D : Plane → ℝ} (K : Marked R (cuts D) U)

def rise : Cover (raised D) (U ⊕ Gap m) :=
  K.A.transport raiseSheet raise_cont.continuousOn raise_inj.injOn

theorem rise_iff {i : U ⊕ Gap m} {s : Bool} {q : ℝ} :
    (s,q,1) ∈ K.rise.part i ↔ (s,q,0) ∈ K.A.part i := by
  have e : raiseSheet (s,q,0) = (s,q,1) := by simp [raiseSheet]
  constructor
  · rintro ⟨z,hz,h⟩
    exact raise_inj (h.trans e.symm) ▸ hz
  · exact fun h => ⟨_,h,e⟩

theorem rise_free {i : U} {s : Bool} {q : ℝ} : (s,q,1) ∉ K.rise.part (.inl i) :=
  fun h => K.clean _ _ _ (K.rise_iff.mp h)

theorem rise_mark {i : Gap m} {s : Bool} {q : ℝ} :
    (s,q,1) ∈ K.rise.part (.inr i) ↔ R.contact i s q :=
  K.rise_iff.trans (K.ports _ _ _)

end Marked

namespace Deform
variable {D P Q : Plane → ℝ}

theorem Frame.limit_eq (B : Frame D P Q) :
    limit D P Q = raised D ∪ layer (edge D) (edge P) (edge Q) := by
  ext z
  constructor
  · rcases z with ⟨s,q,x⟩
    rintro ⟨⟨_,hq,hx⟩,hz⟩
    change H D P Q (sgn s) (0,q,x) = 0 at hz
    rcases le_total x 1 with le|ge
    · rw [zero_inner _ _ _ _ _ _ le] at hz
      exact Or.inr ⟨⟨hx.1,le⟩,hz⟩
    · rw [zero_outer _ _ _ _ _ _ ge] at hz
      exact Or.inl ⟨(s,q,x-1),⟨sub_nonneg.mpr ge,hz⟩,by simp [raiseSheet]⟩
  · rintro (⟨⟨s,q,x⟩,⟨hx,hd⟩,rfl⟩|h)
    · change 0 ≤ x at hx
      change D (q,sgn s*x) = 0 at hd
      have hl := loc_cut B.small (sq_sgn s) (q,x) ⟨hx,hd⟩
      change q ∈ Ioo (-1) 1 ∧ x < 2 at hl
      refine ⟨⟨mem_univ _,Ioo_subset_Icc_self hl.1,?_,?_⟩,?_⟩
      · change 0 ≤ x+1
        linarith
      · change x+1 ≤ 3
        linarith [hl.2]
      · change H D P Q (sgn s) (0,q,x+1) = 0
        rwa [zero_outer D P Q _ _ _ (by linarith),add_sub_cancel_right]
    · rcases z with ⟨s,q,x⟩
      have ht : x ∈ Icc (0:ℝ) 1 := h.1
      have hl := B.band q (delta_nonneg (sq_sgn s) h.2)
      refine ⟨⟨mem_univ _,Ioo_subset_Icc_self hl,ht.1,ht.2.trans (by norm_num)⟩,?_⟩
      change H D P Q (sgn s) (0,q,x) = 0
      rw [zero_inner D P Q _ _ _ ht.2]
      exact h.2

end Deform
end Ovals
end
end ModuleOld

section ModuleBack
/-!
Each old bounded gap is closed by its own rear graph. The two end
graphs attach to the old exterior arc, making one path with prescribed
free endpoints at the discriminant turns.
-/
open Set
noncomputable section
namespace Ovals.Deform
open Pins

def putAside {U : Type} {m : ℕ} : Option (U ⊕ Fin m) ≃ U ⊕ Gap m where
  toFun
    | none => .inr none
    | some (.inl i) => .inl i
    | some (.inr j) => .inr (some j)
  invFun
    | .inl i => some (.inl i)
    | .inr none => none
    | .inr (some j) => some (.inr j)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

variable {D P Q : Plane → ℝ} {m : ℕ} {R : Pins m} {U : Type} [Finite U]
variable (B : Band (edge D) (edge P) (edge Q))

def spine (D : Plane → ℝ) {p b : ℝ → ℝ} (B : Band (edge D) p b) :=
  raised D ∪ track (edge D) B.rear B.lo B.hi

structure Bridge (D : Plane → ℝ) {p b : ℝ → ℝ} (B : Band (edge D) p b) (V : Type) [Finite V] where
  A : Cover (spine D B) (Option V)
  ends : ∀ q, q = B.lo ∨ q = B.hi → (false,q,B.rear q) ∈ A.part none

namespace Bridge
variable {B}
variable (K : Marked R (cuts D) U) (T : Rail R (edge D) B.rear B.lo B.hi)

include K T in
theorem align {i : U ⊕ Gap m} {j : Gap m} {z : Sheet} (hi : z ∈ K.rise.part i)
    (hj : z ∈ T.pieces.part j) : i = Sum.inr j := by
  rcases z with ⟨s,q,x⟩
  have lo : 1 ≤ x := raised_height (K.rise.inside i hi)
  have h := T.pieces.inside _ hj
  have e : x = 1 := lo.antisymm' (h.2.2.trans_le (B.rear_bounds h.1).2)
  subst x
  have rt := (T.touch_iff j s q 1 (fun _ h => B.rear_one h)).mp hj
  cases i with
  | inl k => exact (K.rise_free hi).elim
  | inr k => exact congrArg Sum.inr (unique_contact (K.rise_mark.mp hi) rt)

theorem inner (j : Fin m) :
    IsConnected (K.rise.part (.inr (some j)) ∪ T.pieces.part (some j)) := by
  apply IsConnected.union _ (K.rise.connected _) (T.inner_connected j)
  have hc : R.contact (some j) (face (some j)) (R.left j) := ⟨rfl,Or.inl rfl⟩
  exact ⟨_,K.rise_mark.mpr hc,(T.touch_iff _ _ _ 1 (fun _ h => B.rear_one h)).mpr hc⟩

theorem outer :
    IsConnected (K.rise.part (.inr none) ∪ T.pieces.part none) := by
  apply T.attach (K.rise.connected _)
  · right
    rw [Pins.first,(B.rear_one (T.range 0)).mpr (T.fits.marks 0)]
    exact K.rise_mark.mpr ⟨rfl,Or.inl rfl⟩
  · right
    rw [Pins.last,(B.rear_one (T.range (Fin.last m))).mpr (T.fits.marks (Fin.last m))]
    exact K.rise_mark.mpr ⟨rfl,Or.inr rfl⟩

def combine (K : Marked R (cuts D) U) (T : Rail R (edge D) B.rear B.lo B.hi) : Cover (spine D B) (U ⊕ Gap m) := by
  refine K.rise.tiles.join (T.pieces.map Sum.inr) ?_ ?_
  · rintro i j z hi ⟨k,rfl,hk⟩
    exact align K T hi hk
  · rintro (i|j)
    · rw [T.pieces.map_empty (fun _ => Sum.inr_ne_inl),union_empty]
      exact K.rise.connected _
    · rw [T.pieces.map_eq Sum.inr_injective]
      cases j with
      | none => exact outer K T
      | some j => exact inner K T j

def add (K : Marked R (cuts D) U) (T : Rail R (edge D) B.rear B.lo B.hi) :
    Bridge D B (U ⊕ Fin m) where
  A := (combine K T).relabel putAside
  ends := by
    intro q h
    have hq : q ∈ B.I := h.elim (fun e => e.symm ▸ B.lo_mem) (fun e => e.symm ▸ B.hi_mem)
    have hq' : q ∈ R.span none := by
      rcases h with rfl|rfl
      · exact Or.inl T.hleft.le
      · exact Or.inr T.hright.le
    have u : (false,q,B.rear q) ∈ T.pieces.part none := ⟨rfl,⟨hq,hq'⟩,rfl⟩
    exact Or.inr ⟨none,rfl,u⟩

theorem bare_exists (ho : cuts D = ∅) (ha : ∀ q, 0 < edge D q)
    (B : Band (edge D) (edge P) (edge Q)) : Nonempty (Bridge D B Empty) := by
  have e : spine D B = graph false B.rear B.I := by
    rw [spine,raised,ho,image_empty,empty_union]
    ext z
    rcases z with ⟨s,q,x⟩
    have hp := ha q
    cases s <;> simp [track,graph,hp.not_ge,hp.le,Band.I,and_comm]
  have hc := graph_connected false B.rear_cont (isConnected_Icc B.order.le)
  have hk := graph_compact false B.rear_cont isCompact_Icc
  let A : Cover (spine D B) (Option Empty) :=
    { part := fun _ => graph false B.rear B.I
      connected := fun _ => hc
      compact := fun _ => hk
      separate := by intros; exact Subsingleton.elim _ _
      cover := by rw [e,iUnion_const] }
  refine ⟨A,?_⟩
  intro q h
  exact ⟨rfl,h.elim (fun h => h.symm ▸ B.lo_mem) (fun h => h.symm ▸ B.hi_mem),rfl⟩

end Bridge
end Ovals.Deform
end
end ModuleBack

section ModuleFront
/-!
The front graph supplies the new marks. Only its two extreme pieces meet
the rear construction, at the two endpoints of the main interval. These
contacts turn it into the new exterior arc.
-/
open Set
noncomputable section
namespace Ovals.Deform
open Pins

def flag {V : Type} {m : ℕ} : Option V → V ⊕ Gap m
  | none => Sum.inr none
  | some i => Sum.inl i

theorem flag_injective {V : Type} {m : ℕ} : Function.Injective (flag (V := V) (m := m)) := by
  rintro (_|_) (_|_) <;> simp [flag]

variable {D P Q : Plane → ℝ} {m : ℕ} {R : Pins m} {V : Type} [Finite V]
variable {B : Band (edge D) (edge P) (edge Q)}

theorem above {z : Sheet} (h : z ∈ spine D B) : 0 < z.2.2 := by
  rcases h with h|h
  · exact zero_lt_one.trans_le (raised_height h)
  · exact (B.rear_bounds h.1).1.trans_eq h.2.2.symm

theorem spine_plus (he : B.η = 1) :
    spine D B ∪ track (edge Q) B.front B.lo B.hi = raised D ∪ B.region := by
  rw [spine,union_assoc]
  congr 1
  ext z
  rcases z with ⟨s,q,x⟩
  change (q ∈ B.I ∧ sgn s * edge D q ≤ 0 ∧ x = B.rear q) ∨
    (q ∈ B.I ∧ sgn s * edge Q q ≤ 0 ∧ x = B.front q) ↔
    q ∈ B.I ∧ (s,q,x) ∈ layer (edge D) (edge P) (edge Q)
  by_cases h : q ∈ B.I
  · rw [B.pos_classify he h]
    simp only [h,true_and,or_comm]
  · simp [h]

namespace Bridge
variable (K : Bridge D B V) (T : Rail R (edge Q) B.front B.lo B.hi)

include T in
theorem join_at (he : B.η = 1) (q : ℝ) (h : q = B.lo ∨ q = B.hi) :
    B.front q = B.rear q := by
  have hq : q ∈ B.I := h.elim (fun g => g.symm ▸ B.lo_mem) (fun g => g.symm ▸ B.hi_mem)
  have hz : q < R.first ∨ R.last < q := by
    rcases h with rfl|rfl
    · exact Or.inl T.hleft
    · exact Or.inr T.hright
  have hf : sgn false * edge Q q ≤ 0 := by simpa using (T.fits.outside _ hz).le
  exact ((B.pos_meet he hq hf rfl).mpr h).2

theorem match_front (he : B.η = 1) {i : Option V} {j : Gap m} {z : Sheet}
    (hi : z ∈ K.A.part i) (hj : z ∈ T.pieces.part j) : i = none ∧ j = none := by
  rcases z with ⟨s,q,x⟩
  have hz := T.pieces.inside j hj
  change q ∈ B.I ∧ sgn s*edge Q q ≤ 0 ∧ x = B.front q at hz
  have hs : x < 1 := hz.2.2.trans_lt (B.front_bounds hz.1).2
  have h := K.A.inside i hi
  have ht : (s,q,x) ∈ track (edge D) B.rear B.lo B.hi :=
    Or.resolve_left h (fun hh => not_le_of_gt hs (raised_height hh))
  have endpt := (B.pos_meet he hz.1 hz.2.1 hz.2.2).mp ht.2
  have extq : q < R.first ∨ R.last < q := by
    rcases endpt with rfl|rfl
    · exact Or.inl T.hleft
    · exact Or.inr T.hright
  have ed := T.fits.outside _ extq
  have neg : s = false := by
    cases s
    · rfl
    · have hne := hz.2.1
      simp [ed.not_ge] at hne
  subst s
  have en : q ∈ R.span none := extq.imp le_of_lt le_of_lt
  refine ⟨?_,unique_span hj.2.1.2 en hj.1.symm⟩
  have u := K.ends q endpt
  have eq : x = B.rear q := ht.2.2
  rw [← eq] at u
  exact K.A.separate hi u

theorem link_none (he : B.η = 1) : IsConnected (K.A.part none ∪ T.pieces.part none) := by
  apply T.attach (K.A.connected none)
  · left
    rw [join_at T he _ (Or.inl rfl)]
    exact K.ends _ (Or.inl rfl)
  · left
    rw [join_at T he _ (Or.inr rfl)]
    exact K.ends _ (Or.inr rfl)

def merge (K : Bridge D B V) (T : Rail R (edge Q) B.front B.lo B.hi) (he : B.η = 1) :
    Cover (spine D B ∪ track (edge Q) B.front B.lo B.hi) (V ⊕ Gap m) := by
  refine (K.A.tiles.map flag).join (T.pieces.map Sum.inr) ?_ ?_
  · rintro _ _ z ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
    obtain ⟨rfl,rfl⟩ := match_front K T he hi hj
    rfl
  · rintro (i|(_|j))
    · rw [T.pieces.map_empty (fun _ => Sum.inr_ne_inl),union_empty]
      rw [show Sum.inl i = flag (m := m) (some i) from rfl, K.A.tiles.map_eq flag_injective]; exact
        K.A.connected (some i)
    · rw [T.pieces.map_eq Sum.inr_injective]
      change IsConnected ((K.A.tiles.map flag).part (flag (m := m) (none : Option V)) ∪
        T.pieces.part none)
      rw [K.A.tiles.map_eq flag_injective]
      exact link_none K T he
    · rw [T.pieces.map_eq Sum.inr_injective,
        K.A.tiles.map_empty (by rintro (_|_) <;> simp [flag]),empty_union]
      exact T.inner_connected j

include K T in
theorem attach_front (he : B.η = 1) :
    Nonempty (Marked R (raised D ∪ B.region) V) := by
  rw [← spine_plus he]
  refine ⟨⟨merge K T he,?_,?_⟩⟩
  · intro i s q h
    rcases h with h | ⟨j,e,_⟩
    · exact (lt_irrefl (0:ℝ)) (above ((K.A.tiles.map (flag (m := m))).inside _ h))
    · contradiction
  · intro i s q
    constructor
    · rintro (h | ⟨j,e,hj⟩)
      · exact (lt_irrefl (0:ℝ) (above ((K.A.tiles.map (flag (m := m))).inside _ h))).elim
      · have ej : j = i := Sum.inr.inj e
        subst j
        exact (T.touch_iff i s q 0 (fun _ h => B.front_zero h)).mp hj
    · intro hi
      exact Or.inr ⟨i,rfl,(T.touch_iff i s q 0 (fun _ h => B.front_zero h)).mpr hi⟩

end Bridge
end Ovals.Deform
end
end ModuleFront

section ModuleDisjoint
/-!
Disjoint components away from the conic are added without changing
any of the labelled contacts on the conic.
-/
open Set
noncomputable section
namespace Ovals
open Pins

def Cover.of_union {S T : Set Sheet} {U V : Type} [Finite U] [Finite V]
    (A : Cover S U) (B : Cover T V) (h : Disjoint S T) : Cover (S ∪ T) (U ⊕ V) where
  part := Sum.elim A.part B.part
  compact := by rintro (i|i); exact A.compact i; exact B.compact i
  connected := by rintro (i|i); exact A.connected i; exact B.connected i
  separate := by
    rintro (i|i) (j|j) z hi hj
    · exact congrArg Sum.inl (A.separate hi hj)
    · exact (Set.disjoint_left.mp h (A.inside i hi) (B.inside j hj)).elim
    · exact (Set.disjoint_left.mp h (A.inside j hj) (B.inside i hi)).elim
    · exact congrArg Sum.inr (B.separate hi hj)
  cover := by
    ext z
    constructor
    · rintro (hz|hz)
      · obtain ⟨i,hi⟩ := A.index hz
        exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
      · obtain ⟨i,hi⟩ := B.index hz
        exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      cases i with
      | inl i => exact Or.inl (A.inside i hi)
      | inr i => exact Or.inr (B.inside i hi)

def swapFree {U V : Type} {m : ℕ} : (U ⊕ V) ⊕ Gap m ≃ (U ⊕ Gap m) ⊕ V where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr j
    | .inr k => .inl (.inr k)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr k) => .inr k
    | .inr j => .inl (.inr j)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

def Marked.extra {m : ℕ} {R : Pins m} {S T : Set Sheet} {U V : Type} [Finite U] [Finite V]
    (A : Marked R S U) (B : Cover T V) (h : Disjoint S T)
    (pos : ∀ z ∈ T, 0 < z.2.2) : Marked R (S ∪ T) (U ⊕ V) where
  A := (A.A.of_union B h).relabel swapFree
  clean := by
    rintro (i|j) s q
    · exact A.clean i s q
    · exact fun hj => (lt_irrefl (0:ℝ)) (pos _ (B.inside j hj))
  ports := A.ports

namespace Deform.Zones
variable {a p b : ℝ → ℝ} {n : ℕ} (Z : Zones a p b n)

def extras : Set Sheet := ⋃ i, (Z.rest i).region

def extraCover : Cover Z.extras (Fin n) where
  part i := (Z.rest i).region
  compact i := (Z.rest i).region_compact (Z.positive i)
  connected i := (Z.rest i).region_connected (Z.positive i)
  separate := by intro i j z hi hj; exact Z.index hi hj
  cover := rfl

theorem extras_inside {z : Sheet} (h : z ∈ Z.extras) : z.2.2 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact (Z.rest i).region_inside (Z.positive i) hi

theorem disjoint (D : Plane → ℝ) : Disjoint (raised D ∪ Z.main.region) Z.extras := by
  apply Set.disjoint_left.mpr
  intro z hz he
  rcases hz with hz|hz
  · exact not_lt_of_ge (raised_height hz) (Z.extras_inside he).2
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact Set.disjoint_left.mp (Z.apart i) hz.1 hi.1

theorem all : layer a p b = Z.main.region ∪ Z.extras := by
  ext z
  constructor
  · intro h
    exact (Z.covers h).imp_right mem_iUnion.mpr
  · rintro (h|h)
    · exact h.2
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hi.2

theorem locate {q : ℝ} (h : a q = 0 ∨ b q = 0) : q ∈ Ioo Z.main.lo Z.main.hi := by
  have eq : delta a p b q = (p q)^2 := by rcases h with h|h <;> simp [delta,h]
  have hq : q ∈ Z.main.I := by
    rcases Z.fill q (eq.symm ▸ sq_nonneg (p q)) with u|⟨i,u⟩
    · exact u
    have k := Z.positive i q u
    exact (h.elim k.1.ne' k.2.ne').elim
  have hp := Z.main.sign q hq
  rw [Z.sign,one_mul] at hp
  have ne : delta a p b q ≠ 0 := ne_of_eq_of_ne eq (sq_pos_of_pos hp).ne'
  have nh := mt (Z.main.zero hq).mpr ne
  exact ⟨lt_of_le_of_ne hq.1 (fun e => nh (Or.inl e.symm)),
    lt_of_le_of_ne hq.2 (fun e => nh (Or.inr e))⟩

theorem rearRail {m : ℕ} {R : Pins m} (F : R.Fits a) :
    Rail R a Z.main.rear Z.main.lo Z.main.hi :=
  ⟨F,(Z.locate (Or.inl (F.marks 0))).1,(Z.locate (Or.inl (F.marks (Fin.last m)))).2,
    Z.main.rear_cont⟩

theorem frontRail {m : ℕ} {R : Pins m} (F : R.Fits b) :
    Rail R b Z.main.front Z.main.lo Z.main.hi :=
  ⟨F,(Z.locate (Or.inr (F.marks 0))).1,(Z.locate (Or.inr (F.marks (Fin.last m)))).2,
    Z.main.front_cont⟩

end Deform.Zones
end Ovals
end
end ModuleDisjoint

section ModuleAssembly
/-!
All pieces of the conic increment. The start from the constant form adds
the unmarked intervals. In positive degree every old unmarked component,
every bounded old gap and every noncentral interval contributes exactly
one new unmarked component.
-/
open Set Filter Topology
noncomputable section
namespace Ovals
open Deform

namespace Pins
variable {m : ℕ} {R : Pins m} {a : ℝ → ℝ}

theorem Fits.mul_pos {t : ℝ} (F : R.Fits a) (ht : 0 < t) :
    R.Fits (fun q => t * a q) where
  simple q h := by
    have e : a q = 0 := (mul_eq_zero.mp h).resolve_left ht.ne'
    have ne := F.simple q e
    have d := differentiableAt_of_deriv_ne_zero ne
    rw [(d.hasDerivAt.const_mul t).deriv]
    exact _root_.mul_ne_zero ht.ne' ne
  marks i := by rw [F.marks,mul_zero]
  outside q h := _root_.mul_pos ht (F.outside q h)
  gap i q h := by
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg ht (F.gap i q h)

end Pins

structure CutStage {m : ℕ} (D : Plane → ℝ) (R : Pins m) (U : Type) [Finite U] : Prop where
  hd : ContDiff ℝ 1 D
  loc : localized D
  reg : ∀ z, D z = 0 → nonsingular D z
  fit : R.Fits (edge D)
  pieces : Nonempty (Marked R (cuts D) U)

namespace Deform
variable {m k n : ℕ} {R : Pins m} {S : Pins k} {D P Q : Plane → ℝ} {U : Type} [Finite U]
variable (B : Frame D P Q) (Z : Zones (edge D) (edge P) (edge Q) n)

theorem edge_step (D P Q : Plane → ℝ) (t : ℝ) :
    edge (Deform.next D P Q t) = fun q => t^2 * edge Q q := by
  funext q
  simp [edge,Deform.next]

include B Z in
theorem together (A : Bridge D Z.main U) (F : S.Fits (edge Q)) :
    Nonempty (Marked S (limit D P Q) (U ⊕ Fin n)) := by
  obtain ⟨K⟩ := A.attach_front (Z.frontRail F) Z.sign
  rw [B.limit_eq,Z.all,← union_assoc]
  exact ⟨K.extra Z.extraCover (Z.disjoint D) (fun _ hz => (Z.extras_inside hz).1)⟩

include B in
theorem at_positive (F : S.Fits (edge Q)) (K : Marked S (limit D P Q) U) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      CutStage (Deform.next D P Q t) S U := by
  filter_upwards [self_mem_nhdsWithin,K.persist B,B.new_regular] with t ht hp hr loc
  refine ⟨smooth_next B.hd B.hp B.hq t,loc,hr loc,?_,hp loc⟩
  rw [edge_step]
  exact F.mul_pos (sq_pos_of_pos ht)

include B Z in
theorem increment (old : R.Fits (edge D)) (K : Marked R (cuts D) U)
    (F : S.Fits (edge Q)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      CutStage (Deform.next D P Q t) S ((U ⊕ Fin m) ⊕ Fin n) := by
  obtain ⟨A⟩ := together B Z (Bridge.add K (Z.rearRail old)) F
  exact at_positive B F A

include B Z in
theorem start (ho : cuts D = ∅) (ha : ∀ q, 0 < edge D q) (F : S.Fits (edge Q)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (Deform.next D P Q t) →
      CutStage (Deform.next D P Q t) S (Empty ⊕ Fin n) := by
  obtain ⟨J⟩ := Bridge.bare_exists ho ha Z.main
  obtain ⟨A⟩ := together B Z J F
  exact at_positive B F A

end Deform
end Ovals
end
end ModuleAssembly

section ModuleChart
/-!
Coordinate checks for the doubled conic. Normalizing the homogeneous
linear form U gives a chart. The inverse is well-defined whenever w ≠ 1.
-/
namespace Ovals.Chart
noncomputable section

abbrev Physical := Fin 2 → ℝ
def U (p : Physical) : ℝ := p 0 + p 1 + 1 / 10
def V (p : Physical) : ℝ := 6 * (p 0 - p 1)
def W (p : Physical) : ℝ := p 0 + p 1 - 19 / 10
def conic (p : Physical) : ℝ := V p ^ 2 - U p * W p
def norm (p : Physical) : Plane := (V p / U p, W p / U p)
def phys (z : Plane) : Physical :=
  fun i => if i = 0 then (57 + 3 * z.2 + 10 * z.1) / (60 * (1 - z.2))
                      else (57 + 3 * z.2 - 10 * z.1) / (60 * (1 - z.2))

def box : Set Plane := {z | -1 < z.1 ∧ z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1}

theorem gap (p : Physical) : U p - W p = 2 := by unfold U W; ring

theorem u_phys (z : Plane) (h : z.2 ≠ 1) : U (phys z) = 2 / (1-z.2) := by
  have hn : 1 - z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  simp [U, phys]
  field_simp
  <;> ring

theorem v_phys (z : Plane) (h : z.2 ≠ 1) : V (phys z) = 2*z.1 / (1-z.2) := by
  have hn : 1 - z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  simp [V, phys]
  field_simp
  <;> ring

theorem w_phys (z : Plane) (h : z.2 ≠ 1) : W (phys z) = 2*z.2 / (1-z.2) := by
  have hn : 1 - z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [show W (phys z) = U (phys z) - 2 by linarith [gap (phys z)], u_phys z h]
  field_simp
  <;> ring

theorem norm_phys (z : Plane) (h : z.2 ≠ 1) : norm (phys z) = z := by
  have hn : 1 - z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  apply Prod.ext
  · change V (phys z) / U (phys z) = z.1
    rw [u_phys z h, v_phys z h]
    field_simp
  · change W (phys z) / U (phys z) = z.2
    rw [u_phys z h, w_phys z h]
    field_simp

theorem phys_norm (p : Physical) (h : U p ≠ 0) : phys (norm p) = p := by
  have t : 1 - W p / U p = 2 / U p := by
    rw [← gap p, sub_div, div_self h]
  funext i
  fin_cases i
  · change (57 + 3 * (W p / U p) + 10 * (V p / U p)) / (60 * (1 - W p / U p)) = p 0
    rw [t]
    field_simp
    unfold U W V
    <;> ring
  · change (57 + 3 * (W p / U p) - 10 * (V p / U p)) / (60 * (1 - W p / U p)) = p 1
    rw [t]
    field_simp
    unfold U W V
    <;> ring

theorem conic_norm (p : Physical) (h : U p ≠ 0) :
    conic p / U p ^ 2 = (norm p).1 ^ 2 - (norm p).2 := by
  simp only [conic, norm]
  field_simp
  <;> ring

theorem positive (z : Plane) (h : z ∈ box) : 0 < phys z 0 ∧ 0 < phys z 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hd : 0 < 60*(1-z.2) := by linarith
  simp [phys]
  exact ⟨div_pos (by linarith) hd,div_pos (by linarith) hd⟩

theorem continuous_phys : ContinuousOn phys box := by
  apply continuousOn_pi.mpr
  intro i
  have den : ∀ z ∈ box, 60 * (1-z.2) ≠ 0 := by
    intro z hz
    exact ne_of_gt (by linarith [hz.2.2.2])
  by_cases hi : i = 0
  · simp only [phys, if_pos hi]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) den
  · simp only [phys, if_neg hi]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) den

theorem injective_phys : Set.InjOn phys box := by
  intro x hx y hy hxy
  have h := congrArg norm hxy
  rwa [norm_phys x hx.2.2.2.ne, norm_phys y hy.2.2.2.ne] at h

def send {I : Type} [Finite I] {S : Set Plane} (A : Cover S I) (hS : S ⊆ box) :
    Cover (phys '' S) I :=
  A.transport phys (continuous_phys.mono hS) (injective_phys.mono hS)

end
end Ovals.Chart
end ModuleChart

section ModuleHomogeneous
/-!
Projective chart for homogeneous forms. The coordinate w is replaced by the
signed conic coordinate r=q²-w. Normalization is invariant under any nonzero
rescaling.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Projective
open Deform
abbrev Tri := ℝ × ℝ × ℝ

def hom (d : ℕ) (D : Tri → ℝ) := ∀ (r : ℝ) (z : Tri), D (r • z) = r^d * D z
def C (z : Tri) := z.2.1^2 - z.1*z.2.2
def safe (z : Tri) := z.1 ≠ 0 ∧ (z.2.1/z.1,z.2.2/z.1) ∈ Chart.box
def small (D : Tri → ℝ) := ∀ z : Tri, z ≠ 0 → D z = 0 → safe z
def aff (z : Plane) : Tri := (1,z.1,z.1^2-z.2)
def view (D : Tri → ℝ) := D ∘ aff
def step (D P Q : Tri → ℝ) (t : ℝ) (z : Tri) := C z ^ 2 * D z + t * C z * P z + t^2*Q z
def Δ (D P Q : Tri → ℝ) (z : Tri) := P z ^ 2 - 4*D z*Q z
def top : Tri := (0,0,1)
def onCone (q : ℝ) : Tri := (1,q,q^2)

variable {D P Q : Tri → ℝ} {t : ℝ} {z : Tri} {d : ℕ}

theorem view_edge (D : Tri → ℝ) (q : ℝ) : edge (view D) q = D (onCone q) := by
  simp [edge,view,aff,onCone]

theorem aff_ne (p : Plane) : aff p ≠ 0 := by
  intro h
  have e := congrArg Prod.fst h
  exact one_ne_zero (α := ℝ) e

theorem C_hom : hom 2 C := by
  intro r u
  simp [C,smul_eq_mul]
  ring

theorem scale_step (hd : hom d D) (hp : hom (d+2) P) (hq : hom (d+4) Q) (t : ℝ) :
    hom (d+4) (step D P Q t) := by
  intro r z
  rw [step,hd,hp,hq,C_hom,step,pow_add,pow_add]
  ring

theorem scale_delta (hd : hom d D) (hp : hom (d+2) P) (hq : hom (d+4) Q)
    (r : ℝ) (z : Tri) : Δ D P Q (r • z) = (r^(d+2))^2 * Δ D P Q z := by
  rw [Δ,hp,hd,hq,Δ,pow_add,pow_add]
  ring

theorem apply_step (D P Q : Tri → ℝ) (t : ℝ) : view (step D P Q t) =
    Deform.next (view D) (view P) (view Q) t := by
  funext p
  have hc : C (aff p) = p.2 := by simp [C,aff]
  simp only [view,Function.comp_apply,step,hc,Deform.next]

theorem contDiff_view (hd : ContDiff ℝ 1 D) : ContDiff ℝ 1 (view D) := by
  unfold view aff
  fun_prop

theorem contDiff_step (hd : ContDiff ℝ 1 D) (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (t : ℝ) : ContDiff ℝ 1 (step D P Q t) := by
  unfold step C
  fun_prop

theorem in_box (hl : small D) (p : Plane) (h : view D p = 0) :
    (p.1,p.1^2-p.2) ∈ Chart.box := by
  have e := (hl (aff p) (aff_ne p) h).2
  simpa only [aff,div_one] using e

theorem view_localized (hl : small D) : localized (view D) := by
  intro p h
  obtain ⟨a,b,c,e⟩ := in_box hl p h
  change -1 < p.1 at a
  change p.1 < 1 at b
  change -1 < p.1^2-p.2 at c
  change p.1^2-p.2 < 1 at e
  refine ⟨⟨a,b⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · nlinarith [sq_nonneg p.1]
  · nlinarith

theorem safe_smul {r : ℝ} (hr : r ≠ 0) (z : Tri) : safe (r • z) ↔ safe z := by
  simp only [safe,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_ne_zero_iff,
    mul_div_mul_left _ _ hr]
  rw [and_iff_right hr]

theorem safe_open (h : safe z) : ∀ᶠ u in 𝓝 z, safe u := by
  have a : ContinuousAt (fun z : Tri => z.1) z := continuous_fst.continuousAt
  have b : ContinuousAt (fun z : Tri => z.2.1/z.1) z :=
    (by fun_prop : ContinuousAt (fun z : Tri => z.2.1) z).div a h.1
  have c : ContinuousAt (fun z : Tri => z.2.2/z.1) z :=
    (by fun_prop : ContinuousAt (fun z : Tri => z.2.2) z).div a h.1
  filter_upwards [a.eventually_ne h.1,b.eventually (lt_mem_nhds h.2.1),
    b.eventually (gt_mem_nhds h.2.2.1),c.eventually (lt_mem_nhds h.2.2.2.1),
    c.eventually (gt_mem_nhds h.2.2.2.2)] with u ne v w x y
  exact ⟨ne,v,w,x,y⟩

theorem normalize_C (hu : z.1 ≠ 0) (hc : C z = 0) :
    z.1⁻¹ • z = onCone (z.2.1/z.1) := by
  have he : z.2.1^2 = z.1*z.2.2 := sub_eq_zero.mp hc
  apply Prod.ext
  · exact inv_mul_cancel₀ hu
  apply Prod.ext
  · change z.1⁻¹*z.2.1 = z.2.1/z.1
    rw [div_eq_inv_mul]
  · change z.1⁻¹*z.2.2 = (z.2.1/z.1)^2
    rw [div_pow,he]
    field_simp

theorem normalize_top (hz : z ≠ 0) (hu : z.1 = 0) (hc : C z = 0) :
    z.2.2⁻¹ • z = top := by
  have hv : z.2.1 = 0 := by
    have he : z.2.1^2 = 0 := by simpa [C,hu] using hc
    exact sq_eq_zero_iff.mp he
  have hw : z.2.2 ≠ 0 := fun h => hz (Prod.ext hu (Prod.ext hv h))
  exact Prod.ext (by change z.2.2⁻¹*z.1 = 0; rw [hu,mul_zero])
    (Prod.ext (by change z.2.2⁻¹*z.2.1 = 0; rw [hv,mul_zero]) (inv_mul_cancel₀ hw))

theorem cone_safe (hd : hom d D) (hp : hom (d+2) P) (hq : hom (d+4) Q)
    (htop : Δ D P Q top < 0)
    (hb : ∀ q, 0 ≤ delta (edge (view D)) (edge (view P)) (edge (view Q)) q →
      q ∈ Ioo (-1) 1) (hz : z ≠ 0) (hc : C z = 0) (h : 0 ≤ Δ D P Q z) :
    safe z := by
  have hr (r : ℝ) : 0 ≤ Δ D P Q (r • z) := by
    rw [scale_delta hd hp hq]
    exact mul_nonneg (sq_nonneg _) h
  by_cases hu : z.1 = 0
  · have ht := hr z.2.2⁻¹
    rw [normalize_top hz hu hc] at ht
    exact (not_lt_of_ge ht htop).elim
  have hn := hr z.1⁻¹
  rw [normalize_C hu hc] at hn
  have hl := hb (z.2.1/z.1) (by simpa only [delta,view_edge,Δ] using hn)
  rw [← safe_smul (inv_ne_zero hu),normalize_C hu hc]
  simp only [safe,onCone,Chart.box,div_one]
  exact ⟨one_ne_zero,hl.1,hl.2,by nlinarith [sq_nonneg (z.2.1/z.1)],by nlinarith [hl.1,hl.2]⟩

end Ovals.Projective
end
end ModuleHomogeneous

section ModuleGlobal
/-!
At any positive-parameter zero the discriminant is nonnegative, everywhere
in homogeneous coordinates. Compactness on the unit sphere rules out all
possible extra real components at once.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Projective
open Deform
variable {D P Q : Tri → ℝ} {t : ℝ} {z : Tri} {d : ℕ}

theorem necessary (ht : t ≠ 0) (h : step D P Q t z = 0) : 0 ≤ Δ D P Q z := by
  have eq : t^2 * Δ D P Q z = (2*C z*D z+t*P z)^2 := by
    unfold step at h
    unfold Δ
    linear_combination -4 * D z * h
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ sq_nonneg (2*C z*D z+t*P z)) (sq_pos_of_ne_zero ht)

theorem global_compact (hd : Continuous D) (hp : Continuous P) (hq : Continuous Q)
    (hl : small D) (hc : ∀ z, z ≠ 0 → C z = 0 → 0 ≤ Δ D P Q z → safe z) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ Metric.sphere (0:Tri) 1, step D P Q t z ≠ 0 ∨
      Δ D P Q z < 0 ∨ safe z := by
  have cf : Continuous (fun y : ℝ × Tri => step D P Q y.1 y.2) := by
    unfold step C
    fun_prop
  have cg : Continuous (fun y : ℝ × Tri => Δ D P Q y.2) := by
    unfold Δ
    fun_prop
  apply (isCompact_sphere (0:Tri) 1).eventually_forall_of_forall_eventually
  intro z hz
  have hn : z ≠ 0 := by
    intro e
    simp [e,Metric.mem_sphere] at hz
  by_cases e : step D P Q 0 z = 0
  · rcases lt_or_ge (Δ D P Q z) 0 with neg | nn
    · filter_upwards [cg.continuousAt (x := (0,z)) (gt_mem_nhds neg)] with y hy
      exact Or.inr (Or.inl hy)
    have hs : safe z := by
      by_cases hh : C z = 0
      · exact hc z hn hh nn
      · apply hl z hn
        simpa [step,hh] using e
    filter_upwards [continuous_snd.continuousAt (x := (0,z)) (safe_open hs)] with y hy
    exact Or.inr (Or.inr hy)
  · filter_upwards [cf.continuousAt (x := (0,z)) |>.eventually_ne e] with y hy
    exact Or.inl hy

theorem small_of_unit (hd : hom d D) (h : ∀ z ∈ Metric.sphere (0:Tri) 1, D z = 0 → safe z) :
    small D := by
  intro z hz hf
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  apply (safe_smul (inv_ne_zero hn) z).mp
  apply h
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),inv_mul_cancel₀ hn]
  · rw [hd,hf,mul_zero]

theorem small_step (hd : hom d D) (hp : hom (d+2) P) (hq : hom (d+4) Q)
    (cd : Continuous D) (cp : Continuous P) (cq : Continuous Q)
    (hl : small D) (htop : Δ D P Q top < 0)
    (hb : ∀ q, 0 ≤ delta (edge (view D)) (edge (view P)) (edge (view Q)) q →
      q ∈ Ioo (-1) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), small (step D P Q t) := by
  have h := global_compact cd cp cq hl (fun _ => cone_safe hd hp hq htop hb)
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht he
  apply small_of_unit (scale_step hd hp hq t)
  intro z hz hf
  exact ((he z hz).resolve_left (not_not.mpr hf)).resolve_left
    (not_lt_of_ge (necessary (ne_of_gt ht) hf))

theorem new_top (D P Q : Tri → ℝ) (hq : 0 < Q top) (ht : 0 < t) : 0 < step D P Q t top := by
  have hc : C top = 0 := by norm_num [C,top]
  simpa only [step,hc,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add] using
    (show 0 < t^2 * Q top from mul_pos (sq_pos_of_pos ht) hq)

end Ovals.Projective
end
end ModuleGlobal

section ModuleDrawing
/-!
The real zero locus in the physical plane is exactly the image of the
entire resolved chart locus. In particular, there are no omitted zeros on
the line U=0 or off the positive quadrant.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Projective
open Chart

abbrev Poly2 := MvPolynomial (Fin 2) ℝ
def point (p : Physical) : Tri := (U p,V p,W p)
def Realizes (D : Tri → ℝ) (h : Poly2) := ∀ p, MvPolynomial.eval p h = D (point p)
def swapR (z : Plane) : Plane := (z.1,z.1^2-z.2)
def draw (z : Plane) := phys (swapR z)
def realZeros (h : Poly2) : Set Physical := {p | MvPolynomial.eval p h = 0}
def chartZeros (D : Tri → ℝ) : Set Plane := {z | view D z = 0}

variable {D : Tri → ℝ} {d : ℕ} {h : Poly2} {z : Plane}

theorem point_ne (p : Physical) : point p ≠ 0 := by
  intro hz
  have h1 : U p = 0 := congrArg Prod.fst hz
  have h2 : W p = 0 := congrArg (fun x : Tri => x.2.2) hz
  linarith [gap p]

theorem point_inv (p : Physical) (hu : U p ≠ 0) :
    (U p)⁻¹ • point p = aff (swapR (Chart.norm p)) := by
  simp [point,aff,swapR,Chart.norm,smul_eq_mul,hu,div_eq_inv_mul]

@[simp] theorem involution (z : Plane) : swapR (swapR z) = z := by simp [swapR]
theorem swap_cont : Continuous swapR := by unfold swapR; fun_prop

theorem point_draw (hn : (swapR z).2 ≠ 1) : point (draw z) = U (draw z) • aff z := by
  have hu : U (draw z) ≠ 0 := by
    rw [draw,u_phys _ hn]
    exact div_ne_zero (by norm_num) (sub_ne_zero.mpr hn.symm)
  have e := point_inv (draw z) hu
  rw [show Chart.norm (draw z) = swapR z from norm_phys _ hn,involution] at e
  rw [← e,smul_inv_smul₀ hu]

theorem evaluate (r : Realizes D h) (hd : hom d D) (hn : (swapR z).2 ≠ 1) :
    MvPolynomial.eval (draw z) h = U (draw z)^d * view D z := by
  rw [r,point_draw hn,hd]
  rfl

theorem zero_image (r : Realizes D h) (hd : hom d D) (hl : small D) :
    draw '' chartZeros D = realZeros h := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hb := in_box hl z hz
    change MvPolynomial.eval (draw z) h = 0
    rw [evaluate r hd hb.2.2.2.ne]
    exact mul_eq_zero_of_right _ hz
  · intro hp
    have he : D (point p) = 0 := (r p).symm.trans hp
    have hu : U p ≠ 0 := (hl _ (point_ne p) he).1
    refine ⟨swapR (Chart.norm p),?_,?_⟩
    · change D (aff _) = 0
      rw [← point_inv p hu,hd,he,mul_zero]
    · rw [draw,involution,phys_norm p hu]

theorem draw_cont (hl : small D) : ContinuousOn draw (chartZeros D) :=
  Chart.continuous_phys.comp swap_cont.continuousOn (fun z hz => in_box hl z hz)

theorem draw_inj (hl : small D) : InjOn draw (chartZeros D) := by
  intro z hz v hv e
  have h := Chart.injective_phys (in_box hl z hz) (in_box hl v hv) e
  have he : swapR z = swapR v := h
  simpa only [involution] using congrArg swapR he

theorem real_pos (r : Realizes D h) (hd : hom d D) (hl : small D) :
    ∀ p ∈ realZeros h, 0 < p 0 ∧ 0 < p 1 := by
  rw [← zero_image r hd hl]
  rintro _ ⟨z,hz,rfl⟩
  exact Chart.positive (swapR z) (in_box hl z hz)

def liftCover {I : Type} [Finite I] (r : Realizes D h) (hd : hom d D) (hl : small D)
    (A : Cover (chartZeros D) I) : Cover (realZeros h) I := by
  rw [← zero_image r hd hl]
  exact A.transport draw (draw_cont hl) (draw_inj hl)

end Ovals.Projective
end
end ModuleDrawing

section ModuleSmooth
/-!
The differential used on the chart implies the two formal partial derivatives
of the dehomogenized polynomial do not vanish together. Only one-variable
chain rules along the inverse chart are needed.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Projective
open Chart MvPolynomial

theorem path_derivative (g : ℝ → Physical) (v : Physical) (x : ℝ)
    (hg : ∀ i, HasDerivAt (fun t => g t i) (v i) x) (h : Poly2) :
    HasDerivAt (fun t => eval (g t) h)
      (eval (g x) (pderiv 0 h) * v 0 + eval (g x) (pderiv 1 h) * v 1) x := by
  induction h using MvPolynomial.induction_on with
  | C c => simpa only [pderiv_C,eval_C,map_zero,zero_mul,zero_add] using hasDerivAt_const x c
  | add p q hp hq =>
    convert! hp.add hq using 1
    · funext t
      rw [map_add,Pi.add_apply]
    · simp only [map_add]
      ring
  | mul_X p i hp =>
    convert! hp.mul (hg i) using 1
    · funext t
      rw [map_mul,eval_X,Pi.mul_apply]
    · fin_cases i <;> simp [pderiv_mul,pderiv_X,Pi.single_apply] <;> ring

variable {D : Tri → ℝ} {d : ℕ} {h : Poly2} {z : Plane}

theorem draw_diff (g : ℝ → Plane) {x : ℝ} (hg : DifferentiableAt ℝ g x)
    (hn : (swapR (g x)).2 ≠ 1) (i : Fin 2) :
    DifferentiableAt ℝ (fun t => draw (g t) i) x := by
  have ne : 60*(1-((g x).1^2-(g x).2)) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn.symm)
  by_cases hi : i = 0
  · simp only [draw,phys,swapR,if_pos hi]
    fun_prop (disch := assumption)
  · simp only [draw,phys,swapR,if_neg hi]
    fun_prop (disch := assumption)

def regular (h : Poly2) :=
  ∀ p, eval p h = 0 → eval p (pderiv 0 h) ≠ 0 ∨ eval p (pderiv 1 h) ≠ 0

theorem nonzero_of_path (r : Realizes D h) (hd : hom d D) (g : ℝ → Plane) (x : ℝ)
    (hg : DifferentiableAt ℝ g x) (hn : (swapR (g x)).2 ≠ 1) (hz : view D (g x) = 0)
    (hv : deriv (fun t => view D (g t)) x ≠ 0) :
    eval (draw (g x)) (pderiv 0 h) ≠ 0 ∨ eval (draw (g x)) (pderiv 1 h) ≠ 0 := by
  let y := fun t => draw (g t)
  let v : Physical := fun i => deriv (fun t => y t i) x
  let a := fun t => U (y t)^d
  let f := fun t => eval (y t) h
  have dy (i : Fin 2) : DifferentiableAt ℝ (fun t => y t i) x := draw_diff g hg hn i
  have he := path_derivative y v x (fun i => (dy i).hasDerivAt) h
  have da : DifferentiableAt ℝ a x := by
    exact (((dy 0).add (dy 1)).add_const _).pow _
  have ha : a x ≠ 0 := by
    change U (phys (swapR (g x)))^d ≠ 0
    rw [u_phys _ hn]
    exact pow_ne_zero _ (div_ne_zero (by norm_num) (sub_ne_zero.mpr hn.symm))
  have cc : ContinuousAt (fun t => (swapR (g t)).2) x :=
    (swap_cont.continuousAt.comp (f := g) hg.continuousAt).snd
  have eq : a * (fun t => view D (g t)) =ᶠ[𝓝 x] f ∘ id := by
    filter_upwards [cc.eventually_ne hn] with t ht
    exact (evaluate r hd ht).symm
  have non := Deform.transfer_nonzero (u := id) (g := f) da ha hz hv
    he.differentiableAt (differentiableAt_id) eq
  by_contra! e
  change eval (y x) (pderiv 0 h) = 0 ∧ eval (y x) (pderiv 1 h) = 0 at e
  apply non
  change deriv (fun t => eval (y t) h) x = 0
  rw [he.deriv,e.1,e.2,zero_mul,zero_mul,zero_add]

theorem physical_smooth (r : Realizes D h) (hd : hom d D) (hl : small D)
    (hreg : ∀ z, view D z = 0 → Deform.nonsingular (view D) z) : regular h := by
  intro p hp
  have hz : p ∈ draw '' chartZeros D := (zero_image r hd hl).symm ▸
    (show p ∈ realZeros h from hp)
  obtain ⟨⟨q,x⟩,hz,rfl⟩ := hz
  have hn : (swapR (q,x)).2 ≠ 1 := (in_box hl (q,x) hz).2.2.2.ne
  rcases hreg _ hz with h | h
  · exact nonzero_of_path r hd (fun v => (v,x)) q (by fun_prop) hn hz h
  · exact nonzero_of_path r hd (fun v => (q,v)) x (by fun_prop) hn hz h

end Ovals.Projective
end
end ModuleSmooth

section ModuleLift
open Finset
open Polynomial

namespace Ovals

/-! The homogeneous lift of a univariate polynomial to the conic coordinates.

The exponent `(i + 1) / 2` is natural-number division.  For `i = 2k` the
monomial is `W^k U^(d-k)`, and for `i = 2k+1` it is
`V W^k U^(d-k-1)`.
-/
noncomputable def conicLift (d : ℕ) (U V W : MvPolynomial (Fin 2) ℝ) (g : Polynomial ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ Finset.range (2 * d + 1),
    MvPolynomial.C (g.coeff i) * V ^ (i % 2) * W ^ (i / 2) *
      U ^ (d - (i + 1) / 2)

lemma conicLift_term_totalDegree_le (d i : ℕ) (a : ℝ)
    (U V W : MvPolynomial (Fin 2) ℝ)
    (hU : U.totalDegree ≤ 1) (hV : V.totalDegree ≤ 1)
    (hW : W.totalDegree ≤ 1) (hi : i ≤ 2 * d) :
    (MvPolynomial.C a * V ^ (i % 2) * W ^ (i / 2) *
      U ^ (d - (i + 1) / 2)).totalDegree ≤ d := by
  calc
    (MvPolynomial.C a * V ^ (i % 2) * W ^ (i / 2) *
        U ^ (d - (i + 1) / 2)).totalDegree ≤
        (MvPolynomial.C a).totalDegree +
          (V ^ (i % 2)).totalDegree + (W ^ (i / 2)).totalDegree +
          (U ^ (d - (i + 1) / 2)).totalDegree := by
      calc
        (MvPolynomial.C a * V ^ (i % 2) * W ^ (i / 2) *
            U ^ (d - (i + 1) / 2)).totalDegree ≤
            (MvPolynomial.C a * V ^ (i % 2) * W ^ (i / 2)).totalDegree +
              (U ^ (d - (i + 1) / 2)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ ((MvPolynomial.C a).totalDegree +
              (V ^ (i % 2)).totalDegree + (W ^ (i / 2)).totalDegree) +
              (U ^ (d - (i + 1) / 2)).totalDegree := by
          exact add_le_add_left
            ((MvPolynomial.totalDegree_mul
                (MvPolynomial.C a * V ^ (i % 2)) (W ^ (i / 2))).trans
              (add_le_add_left
                (MvPolynomial.totalDegree_mul (MvPolynomial.C a)
                  (V ^ (i % 2))) (W ^ (i / 2)).totalDegree))
            (U ^ (d - (i + 1) / 2)).totalDegree
    _ ≤ 0 + (i % 2) * 1 + (i / 2) * 1 +
          (d - (i + 1) / 2) * 1 := by
      simp only [MvPolynomial.totalDegree_C]
      exact add_le_add (add_le_add (add_le_add (le_rfl)
        (calc
          (V ^ (i % 2)).totalDegree ≤ (i % 2) * V.totalDegree :=
            MvPolynomial.totalDegree_pow V _
          _ ≤ (i % 2) * 1 := by gcongr))
        (calc
          (W ^ (i / 2)).totalDegree ≤ (i / 2) * W.totalDegree :=
            MvPolynomial.totalDegree_pow W _
          _ ≤ (i / 2) * 1 := by gcongr))
        (calc
          (U ^ (d - (i + 1) / 2)).totalDegree ≤
              (d - (i + 1) / 2) * U.totalDegree :=
            MvPolynomial.totalDegree_pow U _
          _ ≤ (d - (i + 1) / 2) * 1 := by gcongr)
    _ ≤ d := by omega

lemma conicLift_totalDegree_le (d : ℕ) (U V W : MvPolynomial (Fin 2) ℝ)
    (g : Polynomial ℝ) (hU : U.totalDegree ≤ 1) (hV : V.totalDegree ≤ 1)
    (hW : W.totalDegree ≤ 1) (_hg : g.natDegree ≤ 2 * d) :
    (conicLift d U V W g).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact conicLift_term_totalDegree_le d i (g.coeff i) U V W hU hV hW
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma conicLift_eval (d : ℕ) (U V W : MvPolynomial (Fin 2) ℝ)
    (g : Polynomial ℝ) (_hUdeg : U.totalDegree ≤ 1)
    (_hVdeg : V.totalDegree ≤ 1) (_hWdeg : W.totalDegree ≤ 1)
    (_hg : g.natDegree ≤ 2 * d)
    (p : Fin 2 → ℝ) (t : ℝ)
    (hV : MvPolynomial.eval p V = t * MvPolynomial.eval p U)
    (hW : MvPolynomial.eval p W = t ^ 2 * MvPolynomial.eval p U) :
    MvPolynomial.eval p (conicLift d U V W g) =
      (MvPolynomial.eval p U) ^ d * g.eval t := by
  let u : ℝ := MvPolynomial.eval p U
  have hhalf (i : ℕ) (hi : i ≤ 2 * d) : (i + 1) / 2 ≤ d := by omega
  have hparity (i : ℕ) : (i + 1) / 2 = i / 2 + i % 2 := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> omega
  have hterm (i : ℕ) (hi : i ≤ 2 * d) :
      MvPolynomial.eval p
          (MvPolynomial.C (g.coeff i) * V ^ (i % 2) * W ^ (i / 2) *
            U ^ (d - (i + 1) / 2)) =
        g.coeff i * u ^ d * t ^ i := by
    have hsum : i % 2 + i / 2 + (d - (i + 1) / 2) = d := by
      omega
    have hti : i % 2 + 2 * (i / 2) = i := Nat.mod_add_div i 2
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
      hV, hW, u]
    rw [mul_pow, mul_pow, ← pow_mul]
    calc
      g.coeff i * (t ^ (i % 2) * u ^ (i % 2)) *
          (t ^ (2 * (i / 2)) * u ^ (i / 2)) *
          u ^ (d - (i + 1) / 2) =
          g.coeff i * (t ^ (i % 2) * t ^ (2 * (i / 2))) *
            (u ^ (i % 2) * u ^ (i / 2) * u ^ (d - (i + 1) / 2)) := by ring
      _ = g.coeff i * t ^ (i % 2 + 2 * (i / 2)) *
            u ^ (i % 2 + i / 2 + (d - (i + 1) / 2)) := by
        rw [← pow_add t, ← pow_add u, ← pow_add u]
      _ = g.coeff i * u ^ d * t ^ i := by rw [hti, hsum]; ring
  rw [conicLift]
  simp only [map_sum]
  have hsum_eval :
      (∑ i ∈ Finset.range (2 * d + 1),
          MvPolynomial.eval p
            (MvPolynomial.C (g.coeff i) * V ^ (i % 2) * W ^ (i / 2) *
              U ^ (d - (i + 1) / 2))) =
        ∑ i ∈ Finset.range (2 * d + 1), g.coeff i * u ^ d * t ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [hsum_eval]
  have hglt : g.natDegree < 2 * d + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hglt]
  rw [Finset.mul_sum]
  simp only [u]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma conicLift_eval_UV_zero (d : ℕ) (U V W : MvPolynomial (Fin 2) ℝ)
    (g : Polynomial ℝ) (p : Fin 2 → ℝ)
    (hU : MvPolynomial.eval p U = 0) (hV : MvPolynomial.eval p V = 0) :
    MvPolynomial.eval p (conicLift d U V W g) =
      g.coeff (2 * d) * (MvPolynomial.eval p W) ^ d := by
  rw [conicLift]
  simp only [map_sum]
  calc
    (∑ x ∈ Finset.range (2 * d + 1),
        MvPolynomial.eval p
          (MvPolynomial.C (g.coeff x) * V ^ (x % 2) * W ^ (x / 2) *
            U ^ (d - (x + 1) / 2))) =
        MvPolynomial.eval p
          (MvPolynomial.C (g.coeff (2 * d)) * V ^ ((2 * d) % 2) *
            W ^ ((2 * d) / 2) * U ^ (d - (2 * d + 1) / 2)) := by
      apply Finset.sum_eq_single (2 * d)
      · intro i hi hne
        have hi_le : i ≤ 2 * d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rcases Nat.mod_two_eq_zero_or_one i with hi_even | hi_odd
        · have hpos : 0 < d - (i + 1) / 2 := by omega
          simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_pow, hU, hV, hi_even]
          simp [hpos.ne']
        · simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_pow, hU, hV, hi_odd]
          simp
      · simp
    _ = g.coeff (2 * d) * (MvPolynomial.eval p W) ^ d := by
      have hmod : (2 * d) % 2 = 0 := by omega
      have hdiv : (2 * d) / 2 = d := by omega
      have hsub : d - (2 * d + 1) / 2 = 0 := by omega
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_pow, hU, hV, hmod, hdiv, hsub]
      ring

end Ovals
end ModuleLift

section ModuleLiftValue
open Finset
open Polynomial

namespace Ovals

/-! The scalar form of `conicLift`, with the three conic coordinates evaluated
at a point of `ℝ × ℝ × ℝ`. -/
noncomputable def liftVal (d : ℕ) (g : Polynomial ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 * d + 1),
    g.coeff i * z.2.1 ^ (i % 2) * z.2.2 ^ (i / 2) *
      z.1 ^ (d - (i + 1) / 2)

lemma conicLift_eval_val (d : ℕ) (g : Polynomial ℝ)
    (z : ℝ × ℝ × ℝ) (p : Fin 2 → ℝ)
    (U V W : MvPolynomial (Fin 2) ℝ)
    (hU : MvPolynomial.eval p U = z.1)
    (hV : MvPolynomial.eval p V = z.2.1)
    (hW : MvPolynomial.eval p W = z.2.2) :
    MvPolynomial.eval p (conicLift d U V W g) = liftVal d g z := by
  rw [conicLift]
  simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_pow, hU, hV, hW]
  rfl

lemma liftVal_hom (d : ℕ) (g : Polynomial ℝ) (r : ℝ)
    (z : ℝ × ℝ × ℝ) :
    liftVal d g (r * z.1, (r * z.2.1, r * z.2.2)) =
      r ^ d * liftVal d g z := by
  unfold liftVal
  have hterm (i : ℕ) (hi : i ≤ 2 * d) :
      g.coeff i * (r * z.2.1) ^ (i % 2) *
          (r * z.2.2) ^ (i / 2) * (r * z.1) ^ (d - (i + 1) / 2) =
        r ^ d * (g.coeff i * z.2.1 ^ (i % 2) *
          z.2.2 ^ (i / 2) * z.1 ^ (d - (i + 1) / 2)) := by
    have hsum : i % 2 + i / 2 + (d - (i + 1) / 2) = d := by omega
    rw [mul_pow, mul_pow, mul_pow]
    calc
      g.coeff i * (r ^ (i % 2) * z.2.1 ^ (i % 2)) *
          (r ^ (i / 2) * z.2.2 ^ (i / 2)) *
          (r ^ (d - (i + 1) / 2) * z.1 ^ (d - (i + 1) / 2)) =
          (r ^ (i % 2) * r ^ (i / 2) * r ^ (d - (i + 1) / 2)) *
            (g.coeff i * z.2.1 ^ (i % 2) *
              z.2.2 ^ (i / 2) * z.1 ^ (d - (i + 1) / 2)) := by ring
      _ = r ^ d * (g.coeff i * z.2.1 ^ (i % 2) *
          z.2.2 ^ (i / 2) * z.1 ^ (d - (i + 1) / 2)) := by
        rw [← pow_add r, ← pow_add r, hsum]
  rw [Finset.sum_congr rfl]
  · rw [← Finset.mul_sum]
  · intro i hi
    exact hterm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma liftVal_on (d : ℕ) (g : Polynomial ℝ) (q : ℝ)
    (hg : g.natDegree ≤ 2 * d) :
    liftVal d g (1, (q, q ^ 2)) = g.eval q := by
  unfold liftVal
  have hterm (i : ℕ) (hi : i ≤ 2 * d) :
      g.coeff i * q ^ (i % 2) * (q ^ 2) ^ (i / 2) *
          (1 : ℝ) ^ (d - (i + 1) / 2) = g.coeff i * q ^ i := by
    have hti : i % 2 + 2 * (i / 2) = i := Nat.mod_add_div i 2
    rw [one_pow, ← pow_mul]
    calc
      g.coeff i * q ^ (i % 2) * q ^ (2 * (i / 2)) * 1 =
          g.coeff i * (q ^ (i % 2) * q ^ (2 * (i / 2))) := by ring
      _ = g.coeff i * q ^ (i % 2 + 2 * (i / 2)) := by rw [← pow_add]
      _ = g.coeff i * q ^ i := by rw [hti]
  rw [Finset.sum_congr rfl]
  · have hglt : g.natDegree < 2 * d + 1 := by omega
    rw [Polynomial.eval_eq_sum_range' hglt]
  · intro i hi
    exact hterm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma liftVal_uvzero (d : ℕ) (g : Polynomial ℝ) (w : ℝ) :
    liftVal d g (0, (0, w)) = g.coeff (2 * d) * w ^ d := by
  unfold liftVal
  calc
    (∑ i ∈ Finset.range (2 * d + 1),
        g.coeff i * (0 : ℝ) ^ (i % 2) * w ^ (i / 2) *
          (0 : ℝ) ^ (d - (i + 1) / 2)) =
      g.coeff (2 * d) * (0 : ℝ) ^ ((2 * d) % 2) *
        w ^ ((2 * d) / 2) * (0 : ℝ) ^ (d - (2 * d + 1) / 2) := by
      apply Finset.sum_eq_single (2 * d)
      · intro i hi hne
        have hi_le : i ≤ 2 * d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rcases Nat.mod_two_eq_zero_or_one i with hi_even | hi_odd
        · have hpos : 0 < d - (i + 1) / 2 := by omega
          simp [hi_even, hpos.ne']
        · simp [hi_odd]
      · simp
    _ = g.coeff (2 * d) * w ^ d := by
      have hmod : (2 * d) % 2 = 0 := by omega
      have hdiv : (2 * d) / 2 = d := by omega
      have hsub : d - (2 * d + 1) / 2 = 0 := by omega
      simp [hmod, hdiv, hsub]

lemma contDiff_liftVal (d : ℕ) (g : Polynomial ℝ) :
    ContDiff ℝ 1 (liftVal d g) := by
  unfold liftVal
  fun_prop

end Ovals
end ModuleLiftValue

section ModuleAxis
namespace Ovals

open scoped BigOperators
open scoped Topology
open MvPolynomial
open Filter

noncomputable section

abbrev Poly := MvPolynomial (Fin 2) ℝ

def Pure (v : Fin 2) (k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single v k

/-- Strict positivity of all pure `v`-axis coefficients through degree `n`. -/
def StrictAxis (h : Poly) (n : ℕ) : Prop :=
  ∀ k ≤ n, 0 < h.coeff (Pure 0 k) ∧ 0 < h.coeff (Pure 1 k)

def conic : Poly :=
  (6 * (X 0 - X 1)) ^ 2 -
    (X 0 + X 1 + C (1 / 10 : ℝ)) *
      (X 0 + X 1 - C (19 / 10 : ℝ))

def increment (C D P Q : Poly) (ε : ℝ) : Poly :=
  C ^ 2 * D + ε • (C * P) + ε ^ 2 • Q

lemma coeff_increment (C D P Q : Poly) (ε : ℝ) (m : Fin 2 →₀ ℕ) :
    (increment C D P Q ε).coeff m =
      (C ^ 2 * D).coeff m + ε * (C * P).coeff m +
        ε ^ 2 * Q.coeff m := by
  simp [increment, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]

lemma strictAxis_perturb (B P Q : Poly) (n : ℕ) (hB : StrictAxis B n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      StrictAxis (B + ε • P + ε ^ 2 • Q) n := by
  let f : Fin 2 → ℕ → ℝ → ℝ := fun v k ε =>
    (B + ε • P + ε ^ 2 • Q).coeff (Pure v k)
  have hf : ∀ v k, Continuous (f v k) := by
    intro v k
    have heq : f v k = fun ε : ℝ =>
        B.coeff (Pure v k) + ε * P.coeff (Pure v k) +
          ε ^ 2 * Q.coeff (Pure v k) := by
      funext ε
      simp [f, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    rw [heq]
    fun_prop
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      ∀ v : Fin 2, ∀ k ∈ Finset.range (n + 1), 0 < f v k ε := by
    rw [eventually_all]
    intro v
    rw [eventually_all_finset]
    intro k hk
    have hkn : k ≤ n := by
      apply Nat.le_of_lt_succ
      simpa [Nat.succ_eq_add_one] using (Finset.mem_range.mp hk)
    have hbase : 0 < f v k 0 := by
      fin_cases v
      · simpa [f] using (hB k hkn).1
      · simpa [f] using (hB k hkn).2
    have hm : {x : ℝ | 0 < x} ∈ 𝓝 (f v k 0) := Ioi_mem_nhds hbase
    exact (hf v k).continuousAt.preimage_mem_nhds hm
  change {ε : ℝ | ∀ v : Fin 2, ∀ k ∈ Finset.range (n + 1), 0 < f v k ε} ∈ 𝓝 (0 : ℝ) at hev
  rw [Metric.mem_nhds_iff] at hev
  obtain ⟨δ, hδ, hsub⟩ := hev
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ k hk
  have hd : ε ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεδ
  have hall := hsub hd
  refine ⟨hall 0 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    hall 1 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

lemma totalDegree_ge_of_pos_coeff {h : Poly} {v : Fin 2} {k : ℕ}
    (hk : 0 < h.coeff (Pure v k)) : k ≤ h.totalDegree := by
  have hs : Pure v k ∈ h.support := by
    rw [MvPolynomial.mem_support_iff]
    exact ne_of_gt hk
  have hd := MvPolynomial.le_totalDegree hs
  simpa [Pure, Finsupp.sum_single_index] using hd

lemma increment_strict_and_degree (d : ℕ) (D P Q : Poly) (ε : ℝ)
    (hbase : StrictAxis (conic ^ 2 * D) (d + 4))
    (hD : D.totalDegree ≤ d) (hP : P.totalDegree ≤ d + 2)
    (hQ : Q.totalDegree ≤ d + 4) (hconic : conic.totalDegree ≤ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      StrictAxis (increment conic D P Q ε) (d + 4) ∧
        (increment conic D P Q ε).totalDegree = d + 4 := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    strictAxis_perturb (conic ^ 2 * D) (conic * P) Q (d + 4) hbase
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ
  have hstrict : StrictAxis (increment conic D P Q ε) (d + 4) := by
    simpa [increment] using hsmall ε hε hεδ
  have hA : (conic ^ 2 * D).totalDegree ≤ d + 4 := by
    calc
      (conic ^ 2 * D).totalDegree ≤ (conic ^ 2).totalDegree + D.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 * conic.totalDegree + d :=
        Nat.add_le_add (MvPolynomial.totalDegree_pow conic 2) hD
      _ ≤ d + 4 := by omega
  have hCP : (conic * P).totalDegree ≤ d + 4 := by
    calc
      (conic * P).totalDegree ≤ conic.totalDegree + P.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + (d + 2) := Nat.add_le_add hconic hP
      _ ≤ d + 4 := by omega
  have hB : (ε • (conic * P)).totalDegree ≤ d + 4 :=
    (MvPolynomial.totalDegree_smul_le ε (conic * P)).trans hCP
  have hQ' : (ε ^ 2 • Q).totalDegree ≤ d + 4 :=
    (MvPolynomial.totalDegree_smul_le (ε ^ 2) Q).trans hQ
  have hupper : (increment conic D P Q ε).totalDegree ≤ d + 4 := by
    rw [increment]
    have hAB : ((conic ^ 2 * D) + ε • (conic * P)).totalDegree ≤ d + 4 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le hA hB)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hAB hQ')
  have hlower : d + 4 ≤ (increment conic D P Q ε).totalDegree :=
    totalDegree_ge_of_pos_coeff (hstrict (d + 4) le_rfl |>.1)
  exact ⟨hstrict, le_antisymm hupper hlower⟩

lemma conic_expanded : conic =
    C (35 : ℝ) * (X 0)^2 + C (35 : ℝ) * (X 1)^2 +
      C (-74 : ℝ) * X 0 * X 1 + C (9 / 5 : ℝ) * X 0 +
      C (9 / 5 : ℝ) * X 1 + C (19 / 100 : ℝ) := by
  have h35 : (35 : Poly) = C (35 : ℝ) := by
    simpa using (map_natCast (MvPolynomial.C : ℝ →+* Poly) 35).symm
  have h74 : (74 : Poly) = C (74 : ℝ) := by
    simpa using (map_natCast (MvPolynomial.C : ℝ →+* Poly) 74).symm
  have hC19 : (C (19 / 10 : ℝ) : Poly) = C (1 / 10 : ℝ) + C (9 / 5 : ℝ) := by
    rw [← map_add]
    norm_num
  dsimp [conic]
  ring_nf
  simp [mul_comm, mul_left_comm, mul_assoc, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.C_mul]
  simp only [← MvPolynomial.C_mul]
  norm_num
  rw [h35, h74, hC19]
  ring

lemma conic_sparse : conic =
    monomial (Pure 0 2) 35 + monomial (Pure 1 2) 35 +
      monomial (Pure 0 1 + Pure 1 1) (-74) +
      monomial (Pure 0 1) (9 / 5) + monomial (Pure 1 1) (9 / 5) +
      C (19 / 100 : ℝ) := by
  rw [conic_expanded]
  have h0 : C (35 : ℝ) * (X 0)^2 = monomial (Pure 0 2) 35 := by
    simpa [Pure] using (MvPolynomial.C_mul_X_pow_eq_monomial (s := (0 : Fin 2)) (a := (35 : ℝ)) (n := 2))
  have h1 : C (35 : ℝ) * (X 1)^2 = monomial (Pure 1 2) 35 := by
    simpa [Pure] using (MvPolynomial.C_mul_X_pow_eq_monomial (s := (1 : Fin 2)) (a := (35 : ℝ)) (n := 2))
  have hm : C (-74 : ℝ) * X 0 * X 1 =
      monomial (Pure 0 1 + Pure 1 1) (-74) := by
    calc
      C (-74 : ℝ) * X 0 * X 1 = (C (-74 : ℝ) * X 0) * X 1 := by ring
      _ = monomial (Pure 0 1) (-74) * X 1 := by
        have hh := (MvPolynomial.C_mul_X_pow_eq_monomial
          (s := (0 : Fin 2)) (a := (-74 : ℝ)) (n := 1))
        simpa [Pure, pow_one] using hh
      _ = monomial (Pure 0 1 + Pure 1 1) (-74) := by
        have hh := (MvPolynomial.monomial_add_single
          (s := Pure 0 1) (n := (1 : Fin 2)) (e := 1) (a := (-74 : ℝ)))
        simpa [Pure, pow_one] using hh.symm
  have h2 : C (9 / 5 : ℝ) * X 0 = monomial (Pure 0 1) (9 / 5) := by
    simpa [Pure] using (MvPolynomial.C_mul_X_pow_eq_monomial (s := (0 : Fin 2)) (a := (9 / 5 : ℝ)) (n := 1))
  have h3 : C (9 / 5 : ℝ) * X 1 = monomial (Pure 1 1) (9 / 5) := by
    simpa [Pure] using (MvPolynomial.C_mul_X_pow_eq_monomial (s := (1 : Fin 2)) (a := (9 / 5 : ℝ)) (n := 1))
  rw [h0, h1, hm, h2, h3]

lemma conic_strictAxis : StrictAxis conic 2 := by
  rw [conic_sparse]
  have hmix0 : Pure 0 1 + Pure 1 1 ≠ Pure 0 2 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    norm_num [Pure] at hh
  have hmix1 : Pure 0 1 + Pure 1 1 ≠ Pure 1 2 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    norm_num [Pure] at hh
  have hz0 : (0 : Fin 2 →₀ ℕ) ≠ Pure 0 1 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    norm_num [Pure] at hh
  have hz1 : (0 : Fin 2 →₀ ℕ) ≠ Pure 1 1 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    norm_num [Pure] at hh
  have hz0' : Pure 0 1 ≠ (0 : Fin 2 →₀ ℕ) := hz0.symm
  have hz1' : Pure 1 1 ≠ (0 : Fin 2 →₀ ℕ) := hz1.symm
  have hz0'' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
    simpa [Pure] using hz0
  have hz1'' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    simpa [Pure] using hz1
  have hz02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 2 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    norm_num [Finsupp.single_apply] at hh
  have hz12 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 2 := by
    intro h
    have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    norm_num [Finsupp.single_apply] at hh
  have hmix0' : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
      Finsupp.single (0 : Fin 2) 2 := by simpa [Pure] using hmix0
  have hmix1' : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
      Finsupp.single (1 : Fin 2) 2 := by simpa [Pure] using hmix1
  intro k hk
  interval_cases k <;>
    norm_num [StrictAxis, Pure, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_eq_single_iff, hmix0, hmix1,
      hmix0', hmix1', hz0, hz1, hz0', hz1', hz0'', hz1'', hz02, hz12]

end
end Ovals
end ModuleAxis

section ModuleModel
/-!
A homogeneous form and its dehomogenization in the original polynomial
ring. The conic lift and the degree-four perturbation operate on both
representations at the same time.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Projective
open MvPolynomial

structure Model (d : ℕ) where
  val : Tri → ℝ
  poly : Poly2
  homogeneous : hom d val
  smooth : ContDiff ℝ 1 val
  matchesPoly : Realizes val poly
  degree : poly.totalDegree ≤ d

def U₀ : Poly2 := X 0 + X 1 + MvPolynomial.C (1/10)
def V₀ : Poly2 := MvPolynomial.C 6 * (X 0 - X 1)
def W₀ : Poly2 := X 0 + X 1 - MvPolynomial.C (19/10)

theorem degreeU : U₀.totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_add _ _).trans (by simp)) (by simp)
theorem degreeV : V₀.totalDegree ≤ 1 := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_sub _ _).trans (by simp)
theorem degreeW : W₀.totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_add _ _).trans (by simp)) (by simp)

theorem V_def : V₀ = 6 * (X 0 - X 1) := by
  have e : (MvPolynomial.C (6:ℝ) : Poly2) = 6 := by
    simpa using (map_natCast (MvPolynomial.C : ℝ →+* Poly2) 6)
  rw [V₀,e]
theorem conic_eq : Ovals.conic = V₀^2 - U₀*W₀ := by rw [V_def];rfl

theorem conic_degree : Ovals.conic.totalDegree ≤ 2 := by
  rw [conic_eq]
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 degreeV))
    ((totalDegree_mul _ _).trans (Nat.add_le_add degreeU degreeW)))

theorem evalU (p : Chart.Physical) : eval p U₀ = Chart.U p := by simp [U₀,Chart.U]
theorem evalV (p : Chart.Physical) : eval p V₀ = Chart.V p := by simp [V₀,Chart.V]
theorem evalW (p : Chart.Physical) : eval p W₀ = Chart.W p := by simp [W₀,Chart.W]

theorem conic_realizes : Realizes C Ovals.conic := by
  intro p
  rw [conic_eq,map_sub,map_pow,map_mul,evalU,evalV,evalW]
  rfl

namespace Model
variable {d : ℕ}

def lift (d : ℕ) (g : Polynomial ℝ) : Model d where
  val := liftVal d g
  poly := conicLift d U₀ V₀ W₀ g
  homogeneous := fun r z => liftVal_hom d g r z
  smooth := contDiff_liftVal d g
  matchesPoly p := conicLift_eval_val d g (point p) p U₀ V₀ W₀ (evalU p) (evalV p) (evalW p)
  degree := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    exact conicLift_term_totalDegree_le d i (g.coeff i) U₀ V₀ W₀ degreeU degreeV degreeW
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem lift_edge (g : Polynomial ℝ) (h : g.natDegree ≤ 2*d) :
    Deform.edge (view (lift d g).val) = fun q => g.eval q := by
  funext q
  rw [view_edge]
  exact liftVal_on d g q h

theorem lift_top (d : ℕ) (g : Polynomial ℝ) : (lift d g).val top = g.coeff (2*d) := by
  change liftVal d g (0,0,1) = _
  rw [liftVal_uvzero,one_pow,mul_one]

variable (D : Model d) (P : Model (d+2)) (Q : Model (d+4))
def nextPoly (t : ℝ) := Ovals.increment Ovals.conic D.poly P.poly Q.poly t

theorem next_matches (t : ℝ) : Realizes (step D.val P.val Q.val t) (D.nextPoly P Q t) := by
  intro p
  simp only [nextPoly,Ovals.increment,smul_eq_C_mul,map_add,map_mul,map_pow,eval_C,
    conic_realizes p,D.matchesPoly p,P.matchesPoly p,Q.matchesPoly p,step]
  ring

theorem next_axis (h : StrictAxis (Ovals.conic^2 * D.poly) (d+4)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), StrictAxis (D.nextPoly P Q t) (d+4) ∧
        (D.nextPoly P Q t).totalDegree = d+4 := by
  obtain ⟨δ,hδ,hs⟩ := increment_strict_and_degree d D.poly P.poly Q.poly 0 h D.degree P.degree
    Q.degree conic_degree
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht ht'
  exact hs t ht ht'

def grow (t : ℝ) (hd : (D.nextPoly P Q t).totalDegree = d+4) : Model (d+4) where
  val := step D.val P.val Q.val t
  poly := D.nextPoly P Q t
  homogeneous := scale_step D.homogeneous P.homogeneous Q.homogeneous t
  smooth := contDiff_step D.smooth P.smooth Q.smooth t
  matchesPoly := D.next_matches P Q t
  degree := hd.le

end Model
end Ovals.Projective
end
end ModuleModel

section ModuleScheme
/-!
The invariant for growing a form. The initial constant has no zeros.
All later stages have a single marked component in addition to the
specified number of free components.
-/
open Set Filter Topology
noncomputable section
namespace Ovals

def free (d : ℕ) := (d-1)*(d-2)/2

theorem free_step {d m : ℕ} (hd : 2 ≤ d) (hm : m+1 = 2*d) :
    free d + m + (2*d+3) = free (d+4) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold free
  rw [show 2+k-1 = k+1 by omega, show 2+k-2=k by omega,show 2+k+4-1=k+5 by omega,
      show 2+k+4-2=k+4 by omega,show (k+5)*(k+4)=(k+1)*k+8*k+20 by ring]
  omega

def Marked.relabel {S : Set Sheet} {m : ℕ} {R : Pins m} {U V : Type} [Finite U] [Finite V]
    (A : Marked R S U) (e : V ≃ U) : Marked R S V where
  A := A.A.relabel (Equiv.sumCongr e (Equiv.refl _))
  clean i s q := A.clean (e i) s q
  ports := A.ports

def CutStage.relabel {D : Plane → ℝ} {m : ℕ} {R : Pins m} {U V : Type} [Finite U] [Finite V]
    (A : CutStage D R U) (e : V ≃ U) : CutStage D R V where
  hd := A.hd
  loc := A.loc
  reg := A.reg
  fit := A.fit
  pieces := A.pieces.map (fun K => K.relabel e)

namespace Projective
open Deform
variable {d m k : ℕ}

/-- The two initial degrees (0,2) require positive axes only after multiplication by the
square of the conic. Later forms have positive axis coefficients themselves. -/
structure Ready (D : Model d) : Prop where
  loc : small D.val
  top_pos : 0 < D.val top
  axis : if d < 4 then StrictAxis (Ovals.conic^2*D.poly) (d+4) else StrictAxis D.poly d
  form : (d = 0 ∧ cuts (view D.val) = ∅ ∧ ∀ q, 0 < edge (view D.val) q) ∨
    (2 ≤ d ∧ ∃ m : ℕ, ∃ R : Pins m, m+1 = 2*d ∧
      CutStage (view D.val) R (Fin (free d)))

variable {D : Model d}
namespace Ready
variable (L : Ready D)
include L
theorem edge_simple : simple (edge (view D.val)) := by
  rcases L.form with ⟨_,_,pos⟩ | ⟨_,_,_,_,K⟩
  · exact fun q h => ((pos q).ne' h).elim
  · exact K.fit.simple

theorem regular : ∀ z, view D.val z = 0 → nonsingular (view D.val) z := by
  rcases L.form with ⟨_,e,_⟩ | ⟨_,_,_,_,K⟩
  · intro z hz
    have h : z ∈ uncut '' cuts (view D.val) := by rw [rejoin];exact hz
    simp [e] at h
  · exact K.reg

theorem frame (P : Model (d+2)) (Q : Model (d+4))
    (hQ : simple (edge (view Q.val)))
    (ht : simple (delta (edge (view D.val)) (edge (view P.val)) (edge (view Q.val))))
    (hl : ∀ q, 0 ≤ delta (edge (view D.val)) (edge (view P.val)) (edge (view Q.val)) q →
        q ∈ Ioo (-1) 1) : Frame (view D.val) (view P.val) (view Q.val) :=
  ⟨contDiff_view D.smooth,contDiff_view P.smooth,contDiff_view Q.smooth,
   view_localized L.loc,L.regular,L.edge_simple,hQ,ht,hl⟩

theorem new_cuts (P : Model (d+2)) (Q : Model (d+4)) {S : Pins k}
    (B : Frame (view D.val) (view P.val) (view Q.val))
    (Z : Zones (edge (view D.val)) (edge (view P.val)) (edge (view Q.val)) (2*d+3))
    (F : S.Fits (edge (view Q.val))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), localized (view (step D.val P.val Q.val t)) →
      CutStage (view (step D.val P.val Q.val t)) S (Fin (free (d+4))) := by
  rcases L.form with ⟨e,ho,ha⟩ | ⟨hd,m,R,hm,K⟩
  · filter_upwards [Deform.start B Z ho ha F] with t ht
    rw [apply_step]
    intro h
    apply (ht h).relabel
    apply Fintype.equivOfCardEq
    simp [free,e]
  · obtain ⟨J⟩ := K.pieces
    filter_upwards [Deform.increment B Z K.fit J F] with t ht
    rw [apply_step]
    intro h
    apply (ht h).relabel
    apply Fintype.equivOfCardEq
    simp [free_step hd hm]

theorem grow (P : Model (d+2)) (Q : Model (d+4)) {S : Pins k}
    (B : Frame (view D.val) (view P.val) (view Q.val))
    (Z : Zones (edge (view D.val)) (edge (view P.val)) (edge (view Q.val)) (2*d+3))
    (F : S.Fits (edge (view Q.val))) (hk : k+1 = 2*(d+4))
    (hP : P.val top = 0) (hQ : 0 < Q.val top)
    (hA : StrictAxis (Ovals.conic^2*D.poly) (d+4)) :
    ∃ (E : Model (d+4)) (c : ℝ), 0 < c ∧ Ready E ∧
      edge (view E.val) = fun q => c * edge (view Q.val) q := by
  have hn : Δ D.val P.val Q.val top < 0 := by
    rw [Δ,hP,zero_pow (by decide : 2 ≠ 0),sub_neg]
    exact mul_pos (mul_pos (by norm_num) L.top_pos) hQ
  have h1 := small_step D.homogeneous P.homogeneous Q.homogeneous D.smooth.continuous
    P.smooth.continuous Q.smooth.continuous L.loc hn B.band
  have h2 := L.new_cuts P Q B Z F
  have h3 := D.next_axis P Q hA
  obtain ⟨t,ht,hl,hr,ha,he⟩ := (eventually_mem_nhdsWithin.and
    (h1.and (h2.and h3))).exists
  have pos : 0 < t := ht
  refine ⟨D.grow P Q t he,t^2,sq_pos_of_pos pos,⟨hl,new_top _ _ _ hQ pos,?_,?_⟩,?_⟩
  · rw [if_neg (by omega : ¬d+4 < 4)]
    exact ha
  · exact Or.inr ⟨by omega,k,S,hk,hr (view_localized hl)⟩
  · change edge (view (step D.val P.val Q.val t)) = _
    rw [apply_step,edge_step]

end Ready
end Projective
end Ovals
end
end ModuleScheme

section ModuleMultiply
/-!
Only pure terms can contribute to a pure coefficient of a product.
The degree bounds make every summand nonnegative and splitting the
exponent at the first degree supplies a strictly positive summand.
-/
noncomputable section
namespace Ovals
open MvPolynomial

theorem coeff_nonneg {h : Poly} {d : ℕ} (hd : h.totalDegree ≤ d) (v : Fin 2)
    (pos : ∀ k, k ≤ d → 0 < h.coeff (Pure v k)) (k : ℕ) : 0 ≤ h.coeff (Pure v k) := by
  by_cases hk : k ≤ d
  · exact (pos k hk).le
  have e : h.coeff (Pure v k) = 0 := by
    by_contra hn
    have hl : k ≤ h.totalDegree := by
      simpa [Pure,Finsupp.sum_single_index] using le_totalDegree (mem_support_iff.mpr hn)
    exact hk (hl.trans hd)
  exact e.ge

theorem product_coeff {f g : Poly} {d e : ℕ} (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ e)
    (v : Fin 2) (hf : ∀ k, k ≤ d → 0 < f.coeff (Pure v k))
    (hg : ∀ k, k ≤ e → 0 < g.coeff (Pure v k)) (k : ℕ) (hk : k ≤ d+e) :
    0 < (f*g).coeff (Pure v k) := by
  rw [Pure,coeff_mul,Finsupp.antidiagonal_single,Finset.sum_map]
  refine Finset.sum_pos' (fun x _ => mul_nonneg (coeff_nonneg df v hf x.1)
    (coeff_nonneg dg v hg x.2)) ?_
  refine ⟨(min k d,k-min k d),Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
    mul_pos (hf _ (min_le_right k d)) (hg _ (show k-min k d ≤ e by omega))⟩
  change min k d + (k-min k d) = k
  omega

theorem StrictAxis.product {f g : Poly} {d e : ℕ} (hf : StrictAxis f d)
    (hg : StrictAxis g e) (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ e) :
    StrictAxis (f*g) (d+e) := by
  intro k hk
  exact ⟨product_coeff df dg 0 (fun i h => (hf i h).1) (fun i h => (hg i h).1) k hk,
         product_coeff df dg 1 (fun i h => (hf i h).2) (fun i h => (hg i h).2) k hk⟩

theorem extend_axis (d : ℕ) (h : Poly) (hd : h.totalDegree ≤ d) (pos : StrictAxis h d) :
    StrictAxis (Ovals.conic^2*h) (d+4) := by
  have c := Projective.conic_degree
  have sq := conic_strictAxis.product conic_strictAxis c c
  have deg := (totalDegree_mul _ _).trans (Nat.add_le_add c c)
  rw [pow_two, Nat.add_comm d 4]
  exact sq.product pos deg hd

end Ovals
end
end ModuleMultiply

section ModuleComponents
/-!
Bridge from compact arc presentations to the precise component-counting
definition in the problem. The finite index type is arbitrary and need
not have a preferred enumeration.
-/
open Set OMA.S_chemical_m_curves_every_even_degree
namespace Ovals

abbrev Point := Fin 2 → ℝ
abbrev Form := MvPolynomial (Fin 2) ℝ

def Positive (Z : Set Point) : Prop := ∀ p ∈ Z, 0 < p 0 ∧ 0 < p 1

theorem bounded_eq {h : Form} {ι : Type} [Finite ι]
    (T : Cover (zeroSet h) ι) : boundedComponents h = range T.part := by
  ext C
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,_⟩
    obtain ⟨i,hi⟩ := T.index hx
    exact ⟨i,(T.component hi).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := (T.connected i).nonempty
    exact ⟨⟨x,T.inside i hx,(T.component hx).symm⟩,(T.compact i).isBounded⟩

theorem component_count {h : Form} {ι : Type} [Fintype ι]
    (T : Cover (zeroSet h) ι) :
    (boundedComponents h).encard = (Fintype.card ι : ℕ∞) := by
  rw [bounded_eq T, T.count]
  simp

theorem all_positive {h : Form} (hp : Positive (zeroSet h)) :
    ∀ C ∈ boundedComponents h, ∀ p ∈ C, 0 < p 0 ∧ 0 < p 1 := by
  rintro _ ⟨⟨x,_,rfl⟩,_⟩ p hpc
  exact hp p (connectedComponentIn_subset _ _ hpc)

/-- Target for one degree, retaining a compact decomposition for future use. -/
structure Witness (n : ℕ) where
  poly : Form
  degree : poly.totalDegree = n
  chemical : IsChemical poly
  smooth : IsSmooth poly
  positive : Positive (zeroSet poly)
  pieces : Cover (zeroSet poly) (Fin (M n))

theorem from_witnesses (family : ∀ n : ℕ, 6 ≤ n → Even n → Nonempty (Witness n)) :
    type_of% @OMA.S_chemical_m_curves_every_even_degree.main := by
  intro n hn he
  obtain ⟨w⟩ := family n hn he
  refine ⟨w.poly, w.degree, w.chemical, w.smooth, ?_, all_positive w.positive⟩
  simpa using component_count w.pieces

theorem gain {d : ℕ} (hd : 2 ≤ d) :
    M (d+4) = (M d - 1) + (2*d+4-1) + 2*d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [M]
  have s₁ : 2 + k + 4 - 1 = k + 5 := by omega
  have s₂ : 2 + k + 4 - 2 = k + 4 := by omega
  have s₃ : 2 + k - 1 = k + 1 := by omega
  have s₄ : 2 + k - 2 = k := by omega
  rw [s₁, s₂, s₃, s₄, show (k+5)*(k+4) = (k+1)*k + 8*k + 20 by ring]
  omega

/-- The induction invariant may contain any additional arc or sign data.
It is enough to construct the two starting forms and a four-degree step. -/
theorem two_families (Stage : ℕ → Prop)
    (four : Stage 4) (six : Stage 6)
    (step : ∀ d : ℕ, 4 ≤ d → Even d → Stage d → Stage (d+4))
    (forget : ∀ d : ℕ, 6 ≤ d → Even d → Stage d → Nonempty (Witness d)) :
    type_of% @OMA.S_chemical_m_curves_every_even_degree.main := by
  have build (n : ℕ) (hn : 4 ≤ n) (he : Even n) : Stage n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨k,hk⟩ := he
      by_cases h4 : n = 4
      · exact h4.symm ▸ four
      by_cases h6 : n = 6
      · exact h6.symm ▸ six
      have h8 : 8 ≤ n := by omega
      have ev : Even (n - 4) := ⟨k-2, by omega⟩
      have u := step (n - 4) (by omega) ev (ih (n - 4) (by omega) (by omega) ev)
      rwa [Nat.sub_add_cancel (by omega : 4 ≤ n)] at u
  exact from_witnesses (fun n hn he => forget n hn he (build n (by omega) he))

end Ovals
end ModuleComponents

section ModuleTarget
/-!
The invariant gives all five properties of the exact question, including
its count of bounded connected components as an extended cardinal.
-/
open Set OMA.S_chemical_m_curves_every_even_degree
noncomputable section
namespace Ovals.Projective
open MvPolynomial

theorem axis_chemical {d : ℕ} {h : Poly2} (hd : h.totalDegree ≤ d) (hs : StrictAxis h d) :
    IsChemical h := by
  exact ⟨coeff_nonneg hd 0 (fun i hi => (hs i hi).1),
    coeff_nonneg hd 1 (fun j hj => (hs j hj).2)⟩

theorem Ready.witness {d : ℕ} {D : Model d} (L : Ready D) (hd : 4 ≤ d) :
    Nonempty (Witness d) := by
  have h := L.axis
  rw [if_neg (not_lt.mpr hd)] at h
  have deg := D.degree.antisymm (totalDegree_ge_of_pos_coeff (h d le_rfl).1)
  rcases L.form with ⟨e,_⟩ | ⟨_,m,R,_,K⟩
  · omega
  obtain ⟨J⟩ := K.pieces
  have n : Fintype.card (Fin (M d)) = Fintype.card (Option (Fin (free d))) := by
    rw [Fintype.card_fin, Fintype.card_option, Fintype.card_fin]
    rfl
  refine ⟨D.poly,deg,axis_chemical D.degree h,?_,?_,?_⟩
  · exact physical_smooth D.matchesPoly D.homogeneous L.loc K.reg
  · exact real_pos D.matchesPoly D.homogeneous L.loc
  · exact (liftCover D.matchesPoly D.homogeneous L.loc J.reassemble).relabel
      (Fintype.equivOfCardEq n)

theorem of_models (models : ∀ d : ℕ, 6 ≤ d → Even d → ∃ D : Model d, Ready D) :
    type_of% @OMA.S_chemical_m_curves_every_even_degree.main := by
  apply from_witnesses
  intro d hd he
  obtain ⟨D,hD⟩ := models d hd he
  exact hD.witness (by omega)

end Ovals.Projective
end
end ModuleTarget

section ModuleScale
/-!
Transport a one-dimensional discriminant pattern into an arbitrarily
small neighbourhood of the origin. The opposite scalar factors on the
outer two polynomials cancel in the discriminant.
-/
open Set Filter Topology
noncomputable section
namespace Ovals
open Deform

def zoom (ρ c : ℝ) (f : ℝ → ℝ) (q : ℝ) := c*f (q/ρ)

variable {ρ c : ℝ} {a p b f : ℝ → ℝ} {m n : ℕ}

theorem zoom_simple (hr : 0 < ρ) (hc : 0 < c) (h : simple f) :
    simple (zoom ρ c f) := by
  intro x hx
  have hz := h (x/ρ) ((mul_eq_zero.mp hx).resolve_left hc.ne')
  have hd := (differentiableAt_of_deriv_ne_zero hz).hasDerivAt
  have hq : HasDerivAt (fun t : ℝ => t/ρ) (1/ρ) x := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_id' x).mul_const ρ⁻¹
  have hh : HasDerivAt (zoom ρ c f) (c*(deriv f (x/ρ)*(1/ρ))) x :=
    (hd.comp x hq).const_mul c
  rw [hh.deriv]
  exact mul_ne_zero hc.ne' (mul_ne_zero hz (div_ne_zero one_ne_zero hr.ne'))

def Pins.zoomed (R : Pins m) (hr : 0 < ρ) : Pins m where
  root i := ρ * R.root i
  strict := fun _ _ hij => mul_lt_mul_of_pos_left (R.strict hij) hr
  odd := R.odd

theorem Pins.Fits.zoomed {R : Pins m} (h : R.Fits f) (hr : 0 < ρ) (hc : 0 < c) :
    (R.zoomed hr).Fits (zoom ρ c f) where
  simple := zoom_simple hr hc h.simple
  marks i := by simp [zoom,Pins.zoomed,mul_div_cancel_left₀ _ hr.ne',h.marks]
  outside q hq := by
    apply _root_.mul_pos hc
    apply h.outside
    rcases hq with hl|hu
    · exact Or.inl ((div_lt_iff₀' hr).mpr hl)
    · exact Or.inr ((lt_div_iff₀' hr).mpr hu)
  gap i q hq := by
    have hh := h.gap i (q/ρ) ⟨(lt_div_iff₀' hr).mpr hq.1,(div_lt_iff₀' hr).mpr hq.2⟩
    rw [zoom,mul_left_comm]
    exact mul_neg_of_pos_of_neg hc hh

theorem zoom_delta (hc : 0 < c) :
    delta (zoom ρ c a) (zoom ρ 1 p) (zoom ρ c⁻¹ b) = zoom ρ 1 (delta a p b) := by
  funext q
  simp only [delta,zoom,one_mul]
  field_simp

theorem zoom_cont (h : Continuous f) : Continuous (zoom ρ c f) :=
  continuous_const.mul (h.comp (continuous_id.div_const ρ))

namespace Deform.Band
variable (B : Band a p b)
def zoomed (hr : 0 < ρ) (hc : 0 < c) :
    Band (zoom ρ c a) (zoom ρ 1 p) (zoom ρ c⁻¹ b) where
  lo := ρ*B.lo
  hi := ρ*B.hi
  order := mul_lt_mul_of_pos_left B.order hr
  η := B.η
  unit := B.unit
  sign q hq := by
    rw [zoom,one_mul]
    exact B.sign _ ⟨(le_div_iff₀' hr).mpr hq.1,(div_le_iff₀' hr).mpr hq.2⟩
  left := by rw [zoom_delta hc,zoom,one_mul,mul_div_cancel_left₀ _ hr.ne',B.left]
  right := by rw [zoom_delta hc,zoom,one_mul,mul_div_cancel_left₀ _ hr.ne',B.right]
  positive q hq := by
    rw [zoom_delta hc,zoom,one_mul]
    exact B.positive _ ⟨(lt_div_iff₀' hr).mpr hq.1,(div_lt_iff₀' hr).mpr hq.2⟩
  ca := zoom_cont B.ca
  cp := zoom_cont B.cp
  cb := zoom_cont B.cb

theorem zoom_mem (hr : 0 < ρ) (hc : 0 < c) (q : ℝ) :
    q ∈ (B.zoomed hr hc).I ↔ q/ρ ∈ B.I := by
  change ρ*B.lo ≤ q ∧ q ≤ ρ*B.hi ↔ B.lo ≤ q/ρ ∧ q/ρ ≤ B.hi
  rw [le_div_iff₀' hr,div_le_iff₀' hr]

theorem zoom_apart {D : Band a p b} (h : Disjoint B.I D.I) (hr : 0 < ρ) (hc : 0 < c) :
    Disjoint (B.zoomed hr hc).I (D.zoomed hr hc).I :=
  Set.disjoint_left.mpr fun q hB hD =>
    Set.disjoint_left.mp h ((B.zoom_mem hr hc q).mp hB) ((D.zoom_mem hr hc q).mp hD)

theorem scaled_bounds : ∀ᶠ r in 𝓝[>] (0 : ℝ), -1 < r*B.lo ∧ r*B.hi < 1 := by
  have l : ContinuousAt (fun r : ℝ => r*B.lo) 0 := by fun_prop
  have u : ContinuousAt (fun r : ℝ => r*B.hi) 0 := by fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact (l.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0*B.lo))).and
    (u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)*B.hi < 1)))
end Deform.Band

namespace Deform.Zones
variable (Z : Zones a p b n)

def zoomed (hr : 0 < ρ) (hc : 0 < c) :
    Zones (zoom ρ c a) (zoom ρ 1 p) (zoom ρ c⁻¹ b) n where
  main := Z.main.zoomed hr hc
  sign := Z.sign
  rest i := (Z.rest i).zoomed hr hc
  positive i q hq := by
    obtain ⟨h₁,h₂⟩ := Z.positive i _ (((Z.rest i).zoom_mem hr hc q).mp hq)
    exact ⟨mul_pos hc h₁,mul_pos (inv_pos.mpr hc) h₂⟩
  apart i := Z.main.zoom_apart (Z.apart i) hr hc
  separate i j hij := (Z.rest i).zoom_apart (Z.separate i j hij) hr hc
  fill q hq := by
    rw [zoom_delta hc,zoom,one_mul] at hq
    rcases Z.fill _ hq with h|⟨i,h⟩
    · exact Or.inl ((Z.main.zoom_mem hr hc q).mpr h)
    · exact Or.inr ⟨i,((Z.rest i).zoom_mem hr hc q).mpr h⟩

include Z in
theorem zoom_inside :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q, 0 ≤ zoom ρ 1 (delta a p b) q → q ∈ Ioo (-1) 1 := by
  have H : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, -1 < ρ*(Z.rest i).lo ∧ ρ*(Z.rest i).hi < 1 :=
    eventually_all.mpr fun i => (Z.rest i).scaled_bounds
  filter_upwards [self_mem_nhdsWithin,Z.main.scaled_bounds,H] with ρ hr hM hB
  have pos : 0 < ρ := hr
  intro q hq
  rw [zoom,one_mul] at hq
  have sub (B : Band a p b) (hb : -1 < ρ*B.lo ∧ ρ*B.hi < 1) (e : q/ρ ∈ B.I) :
      q ∈ Ioo (-1) 1 :=
    ⟨hb.1.trans_le ((le_div_iff₀' pos).mp e.1),lt_of_le_of_lt ((div_le_iff₀' pos).mp e.2) hb.2⟩
  rcases Z.fill _ hq with h|⟨i,h⟩
  · exact sub Z.main hM h
  · exact sub _ (hB i) h
end Deform.Zones
end Ovals
end
end ModuleScale

section ModulePattern
/-!
The one-variable input for one growth step. Only the old polynomial,
the degree and the positivity of the leading coefficient are prescribed.
The new mark positions do not depend on the eventual chart scale.
-/
open Set Filter Topology Polynomial
noncomputable section
namespace Ovals
open Deform

structure Pattern (d : ℕ) (a : Polynomial ℝ) where
  p : Polynomial ℝ
  b : Polynomial ℝ
  pdeg : p.natDegree < 2*(d+2)
  bdeg : b.natDegree = 2*(d+4)
  lead : 0 < b.leadingCoeff
  marks : Pins (2*d+7)
  fits : marks.Fits (fun q => b.eval q)
  turns : simple (delta (fun q => a.eval q) (fun q => p.eval q) (fun q => b.eval q))
  bands : Zones (fun q => a.eval q) (fun q => p.eval q) (fun q => b.eval q) (2*d+3)

def shift (ρ c : ℝ) (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C c * f.comp (Polynomial.C ρ⁻¹ * Polynomial.X)

theorem shift_eval (ρ c : ℝ) (f : Polynomial ℝ) :
    (fun q => (shift ρ c f).eval q) = zoom ρ c (fun q => f.eval q) := by
  funext q
  simp [shift,zoom,Polynomial.eval_comp,div_eq_inv_mul]

theorem shift_deg {ρ c : ℝ} (hr : 0 < ρ) (hc : 0 < c) (f : Polynomial ℝ) :
    (shift ρ c f).natDegree = f.natDegree := by
  rw [shift,natDegree_C_mul hc.ne',natDegree_comp,natDegree_C_mul (inv_ne_zero hr.ne'),
    natDegree_X,mul_one]

theorem shift_lead {ρ c : ℝ} {f : Polynomial ℝ} (hr : 0 < ρ) (hc : 0 < c)
    (hl : 0 < f.leadingCoeff) : 0 < (shift ρ c f).leadingCoeff := by
  have hX : (Polynomial.C ρ⁻¹ * Polynomial.X).natDegree ≠ 0 := by
    rw [natDegree_C_mul (inv_ne_zero hr.ne'),natDegree_X]
    exact one_ne_zero
  rw [shift,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp hX,leadingCoeff_mul,
    leadingCoeff_C,leadingCoeff_X,mul_one]
  exact mul_pos hc (mul_pos hl (pow_pos (inv_pos.mpr hr) _))

end Ovals
end
end ModulePattern

section ModuleGaps
/-!
The even gaps of the ordered roots of the negative discriminant
give exactly the required closed bands. On a secondary band both
outer coefficients are positive, hence the middle one cannot vanish.
-/
open Set
noncomputable section
namespace Ovals.Gaps
open Deform Pins

variable {n : ℕ}
def evenGap (i : Fin (n+1)) : Fin (2*n+1) := ⟨2*i.val,by omega⟩

theorem light (i : Fin (n+1)) : face (some (evenGap i)) = true := by
  simp [face,evenGap]

theorem interval_sign {p : ℝ → ℝ} {l r : ℝ} (cp : Continuous p)
    (nz : ∀ x ∈ Icc l r, p x ≠ 0) :
    ∀ q ∈ Icc l r, 0 < (if 0 < p l then (1:ℝ) else -1)*p q := by
  intro q hq
  split
  next h =>
    rw [one_mul]
    by_contra! hn
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hq.1 cp.continuousOn
      (show (0:ℝ) ∈ Icc (p q) (p l) from ⟨hn,h.le⟩)
    exact nz t ⟨ht.1,ht.2.trans hq.2⟩ he
  next h =>
    rw [neg_one_mul,neg_pos]
    by_contra! hn
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hq.1 cp.continuousOn
      (show (0:ℝ) ∈ Icc (p l) (p q) from ⟨le_of_not_gt h,hn⟩)
    exact nz t ⟨ht.1,ht.2.trans hq.2⟩ he

def bounds (R : Pins (2*n+1)) (i : Fin (n+1)) := Icc (R.left (evenGap i)) (R.right (evenGap i))

structure Data (R : Pins (2*n+1)) (a p b : ℝ → ℝ) : Prop where
  ca : Continuous a
  cp : Continuous p
  cb : Continuous b
  fits : R.Fits (fun q => -delta a p b q)
  main : ∀ q ∈ bounds R 0, 0 < p q
  clear : ∀ i : Fin n, ∀ q ∈ bounds R i.succ, 0 < a q ∧ 0 < b q

namespace Data
variable {R : Pins (2*n+1)} {a p b : ℝ → ℝ} (D : Data R a p b)
include D

theorem mid (i : Fin (n+1)) : ∀ q ∈ bounds R i, p q ≠ 0 := by
  intro q hq
  cases i using Fin.cases with
  | zero => exact (D.main q hq).ne'
  | succ i =>
    obtain ⟨ha,hb⟩ := D.clear i q hq
    have he := D.fits.nonpos (i := some (evenGap i.succ)) (q := q) hq
    rw [light,sgn_true,one_mul] at he
    intro e
    have pos := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) ha) hb
    simp [delta,e,pos.not_ge] at he

def band (i : Fin (n+1)) : Band a p b where
  lo := R.left (evenGap i)
  hi := R.right (evenGap i)
  order := R.left_right _
  η := if 0 < p (R.left (evenGap i)) then 1 else -1
  unit := by split <;> norm_num
  sign := interval_sign D.cp (D.mid i)
  left := neg_eq_zero.mp (D.fits.marks (evenGap i).castSucc)
  right := neg_eq_zero.mp (D.fits.marks (evenGap i).succ)
  positive q hq := by
    have e := D.fits.gap (evenGap i) q hq
    simpa only [light,sgn_true,one_mul,neg_neg_iff_pos] using e
  ca := D.ca
  cp := D.cp
  cb := D.cb

theorem disjoint {i j : Fin (n+1)} (h : i ≠ j) : Disjoint (D.band i).I (D.band j).I := by
  refine Set.disjoint_left.mpr fun q hi hj => ?_
  have e := unique_span (R := R) (q := q) (i := some (evenGap i))
    (j := some (evenGap j)) hi hj ((light i).trans (light j).symm)
  have eq := congrArg Fin.val (Option.some.inj e)
  simp only [evenGap] at eq
  exact h (Fin.ext (by omega))

theorem fill (q : ℝ) (h : 0 ≤ delta a p b q) :
    ∃ i : Fin (n+1), q ∈ (D.band i).I := by
  obtain ⟨j,hj,hq⟩ := D.fits.cover (q := q) (s := true) (by simp [h])
  cases j with
  | none => simp [face] at hj
  | some k =>
    have hk : k.val % 2 = 0 := by simpa [face] using hj.symm
    let i : Fin (n+1) := ⟨k.val / 2,by omega⟩
    have hi : k = evenGap i := Fin.ext (by simp only [evenGap,i]; omega)
    rw [hi] at hq
    exact ⟨i,hq⟩

def zones : Zones a p b n where
  main := D.band 0
  sign := if_pos (D.main _ (left_mem_Icc.mpr (R.left_right _).le))
  rest i := D.band i.succ
  positive := D.clear
  apart i := D.disjoint (Fin.succ_ne_zero i).symm
  separate _ _ h := D.disjoint (fun e => h (Fin.succ_injective _ e))
  fill q h := by
    obtain ⟨i,hi⟩ := D.fill q h
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j => exact Or.inr ⟨j,hi⟩

theorem simple_delta : simple (delta a p b) := by
  intro q hq
  have hd := D.fits.simple q (by simp [hq])
  have hv := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.neg
  have eq : HasDerivAt (delta a p b) (-deriv (fun t => -delta a p b t) q) q := by
    simpa only [Pi.neg_def,neg_neg] using hv
  rw [eq.deriv]
  exact neg_ne_zero.mpr hd

end Data
end Ovals.Gaps
end
end ModuleGaps

section ModuleSamples
/-!
Use consecutive integer offsets from M for the interior samples.
The even offsets are roots of the middle polynomial. Two further
positive samples come from the tails of the negative discriminant.
-/
open Polynomial Filter Set
noncomputable section
namespace Ovals.Samples
open Gaps

theorem positive_tail (a : Polynomial ℝ) (hl : 0 < a.leadingCoeff) :
    ∀ᶠ t in atTop, 0 < a.eval t := by
  by_cases h : a.degree ≤ 0
  · apply Eventually.of_forall
    intro x
    rwa [eq_C_of_degree_le_zero h,← natDegree_eq_zero_iff_degree_le_zero.mpr h,eval_C]
  exact (a.tendsto_atTop_of_leadingCoeff_nonneg (lt_of_not_ge h) hl.le).eventually_gt_atTop 0

def ridge (M : ℝ) (i : ℕ) := M + ((2*i+2 : ℕ) : ℝ)
def dip (M : ℝ) (i : ℕ) := M + ((2*i+1 : ℕ) : ℝ)

def point (n : ℕ) (M L H : ℝ) (i : Fin (2*n+1+2)) : ℝ :=
  if i.val = 0 then L else if i.val = 2*n+2 then H else M + (i.val:ℝ)

variable {n : ℕ} {M L H : ℝ}

theorem ascend (low : L < M) (high : M + ((2*n+2 : ℕ) : ℝ) < H) :
    StrictMono (point n M L H) := by
  intro i j h
  have hij : i.val < j.val := h
  have hi : i.val ≠ 2*n+2 := by omega
  have hj : j.val ≠ 0 := by omega
  simp only [point,if_neg hj,if_neg hi]
  have h₁ : M + (i.val:ℝ) < M + (j.val:ℝ) := by gcongr
  have h₂ : M + (i.val:ℝ) < H := by
    apply lt_trans _ high
    gcongr; omega
  have h₃ : L < M + (i.val:ℝ) := lt_of_lt_of_le low (le_add_of_nonneg_right (by positivity))
  split_ifs <;> solve | exact h₁ | exact h₂ | exact h₃.trans h₁ | exact h₃.trans h₂

structure Signs (g : ℝ → ℝ) (n : ℕ) (M L H : ℝ) : Prop where
  low : L < M
  high : M + ((2*n+2 : ℕ) : ℝ) < H
  left : 0 < g L
  right : 0 < g H
  peaks : ∀ i : Fin n, 0 < g (ridge M i.val)
  dips : ∀ i : Fin (n+1), g (dip M i.val) < 0

namespace Signs
variable {g : ℝ → ℝ} (s : Signs g n M L H)
include s

theorem at_even (i : Fin (2*n+1+2)) (e : i.val % 2 = 0) :
    0 < g (point n M L H i) := by
  unfold point
  split
  · exact s.left
  split
  · exact s.right
  let j : Fin n := ⟨i.val / 2 - 1,by omega⟩
  have he : i.val = 2*j.val+2 := by simp only [j]; omega
  rw [he]
  exact s.peaks j

theorem at_odd (i : Fin (2*n+1+2)) (e : i.val % 2 = 1) :
    g (point n M L H i) < 0 := by
  rw [point,if_neg (by omega : i.val ≠ 0),if_neg (by omega : i.val ≠ 2*n+2)]
  let j : Fin (n+1) := ⟨i.val / 2,by omega⟩
  have he : i.val = 2*j.val+1 := by simp only [j]; omega
  rw [he]
  exact s.dips j

theorem alternate (i : Fin (2*n+1+1)) :
    g (point n M L H i.castSucc) * g (point n M L H i.succ) < 0 := by
  by_cases h : i.val % 2 = 0
  · exact mul_neg_of_pos_of_neg (s.at_even _ h) (s.at_odd _ (by simp only [Fin.val_succ];omega))
  · exact mul_neg_of_neg_of_pos (s.at_odd _ (by simp only [Fin.val_castSucc];omega))
      (s.at_even _ (by simp only [Fin.val_succ];omega))
end Signs

theorem extremes (g : Polynomial ℝ) (hg : g.natDegree = 2*n+1+1) (hl : 0 < g.leadingCoeff)
    (peaks : ∀ i : Fin n, 0 < g.eval (ridge M i.val))
    (dips : ∀ i : Fin (n+1), g.eval (dip M i.val) < 0) :
    ∃ L H, Signs (fun q => g.eval q) n M L H := by
  have h : 0 < (g.comp (-X)).leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq,hg,show 2*n+1+1=2*(n+1) by omega,pow_mul]
    simpa using hl
  obtain ⟨x,hx,ex⟩ := ((eventually_gt_atTop (-M)).and (positive_tail _ h)).exists
  obtain ⟨y,hy,ey⟩ := ((eventually_gt_atTop (M + ((2*n+2 : ℕ) : ℝ))).and
    (positive_tail _ hl)).exists
  refine ⟨-x,y,by linarith,hy,?_,ey,peaks,dips⟩
  simpa [eval_comp] using ex

theorem first {R : Pins (2*n+1)} (hn : 0 < n)
    (between : ∀ i, R.root i ∈ Ioo (point n M L H i.castSucc) (point n M L H i.succ))
    {q : ℝ} (hq : q ∈ bounds R 0) : q < M+2 := by
  have he := (between (evenGap (0 : Fin (n+1))).succ).2
  apply lt_of_le_of_lt hq.2
  have hv : (evenGap (0 : Fin (n+1))).succ.succ.val = 2 := rfl
  rw [point,hv,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by omega : 2 ≠ 2*n+2),Nat.cast_ofNat] at he
  exact he

theorem later {R : Pins (2*n+1)}
    (between : ∀ i, R.root i ∈ Ioo (point n M L H i.castSucc) (point n M L H i.succ))
    (i : Fin n) {q : ℝ} (hq : q ∈ bounds R i.succ) : M < q := by
  let j := (evenGap i.succ).castSucc
  have h1 : j.castSucc.val ≠ 0 := by simp only [j,evenGap,Fin.val_castSucc,Fin.val_succ];omega
  have h2 : j.castSucc.val ≠ 2*n+2 := by simp only [j,evenGap,Fin.val_castSucc,Fin.val_succ];omega
  have hl := (between j).1
  rw [point,if_neg h1,if_neg h2] at hl
  have hp : 0 < (j.castSucc.val:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
  exact (lt_trans (lt_add_of_pos_right M hp) hl).trans_le hq.1

end Ovals.Samples
end
end ModuleSamples

section ModuleInterpolation
/-!
The middle polynomial has one root at each ridge and none at a dip.
Start the new outer polynomial with distinct roots strictly below M,
then multiply it by a small positive constant so that all dips of the
negative discriminant are strictly negative at the same time.
-/
open Set Filter Topology Polynomial
noncomputable section
namespace Ovals.Samples
open Deform
variable {n k : ℕ} {M : ℝ}

def middle (n : ℕ) (M : ℝ) : Polynomial ℝ :=
  ∏ i : Fin n, (C (ridge M i.val) - X)

theorem middle_deg (n : ℕ) (M : ℝ) : (middle n M).natDegree = n := by
  have hd (x : ℝ) : (C x - X).natDegree = 1 := by
    rw [← neg_sub X (C x),natDegree_neg,natDegree_X_sub_C]
  have hn (x : ℝ) : C x - X ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (C x-X).natDegree by rw [hd];decide)
  rw [middle,natDegree_prod _ _ (fun i _ => hn _)]
  simp [hd]

theorem middle_before (n : ℕ) {q : ℝ} (hq : q < M+2) : 0 < (middle n M).eval q := by
  rw [middle,eval_prod]
  apply Finset.prod_pos
  intro i _
  simp only [eval_sub,eval_C,eval_X,sub_pos,ridge]
  exact hq.trans_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val])

theorem middle_peak (M : ℝ) (i : Fin n) : (middle n M).eval (ridge M i.val) = 0 := by
  rw [middle,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem middle_dip (n : ℕ) (M : ℝ) (j : ℕ) : (middle n M).eval (dip M j) ≠ 0 := by
  rw [middle,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_sub,eval_C,eval_X,sub_ne_zero,ridge,dip]
  intro h
  have h' : 2*i.val+2 = 2*j+1 := by exact_mod_cast add_left_cancel h
  omega

def marks (k : ℕ) (hk : k%2 = 1) (M : ℝ) : Pins k where
  root i := M-((k+1:ℕ):ℝ)+(i.val:ℝ)
  strict := by
    intro i j h
    exact add_lt_add_right (Nat.cast_lt.mpr (show i.val < j.val from h)) _
  odd := hk

theorem last_mark (hk : k%2 = 1) (M : ℝ) : (marks k hk M).last < M := by
  simp only [Pins.last,marks,Fin.val_last,Nat.cast_add,Nat.cast_one]
  linarith

def raw (R : Pins k) := ∏ i : Fin (k+1), (X - C (R.root i))

theorem raw_deg (R : Pins k) : (raw R).natDegree = k+1 := by
  rw [raw,natDegree_finsetProd_X_sub_C_eq_card]
  simp

theorem raw_monic (R : Pins k) : (raw R).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem raw_zero (R : Pins k) (i : Fin (k+1)) : (raw R).eval (R.root i) = 0 := by
  rw [raw,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

def disc (a p b : Polynomial ℝ) := C (4:ℝ)*(a*b) - p^2

theorem value (a p b : Polynomial ℝ) (q : ℝ) :
    (disc a p b).eval q = -delta (fun x => a.eval x) (fun x => p.eval x)
      (fun x => b.eval x) q := by
  simp only [disc,delta,eval_sub,eval_mul,eval_C,eval_pow]
  ring

theorem disc_degree {a p b : Polynomial ℝ} (ha : 0 < a.leadingCoeff)
    (hb : 0 < b.leadingCoeff) (hd : 2*p.natDegree < a.natDegree+b.natDegree) :
    (disc a p b).natDegree = a.natDegree+b.natDegree ∧ 0 < (disc a p b).leadingCoeff := by
  have e : (C (4:ℝ)*(a*b)).natDegree = a.natDegree+b.natDegree := by
    rw [natDegree_C_mul (by norm_num : (4:ℝ) ≠ 0),natDegree_mul
      (leadingCoeff_ne_zero.mp ha.ne') (leadingCoeff_ne_zero.mp hb.ne')]
  have h : (p^2).natDegree < (C (4:ℝ)*(a*b)).natDegree := by
    rw [natDegree_pow,e]
    exact hd
  unfold disc
  rw [natDegree_sub_eq_left_of_natDegree_lt h,leadingCoeff_sub_of_degree_lt (degree_lt_degree h),
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul]
  exact ⟨e,mul_pos (by norm_num) (mul_pos ha hb)⟩

theorem small_dips (a b : Polynomial ℝ) (n : ℕ) (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin (n+1),
      (disc a (middle n M) (C t*b)).eval (dip M i.val) < 0 := by
  have even : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      (disc a (middle n M) (C t*b)).eval (dip M i.val) < 0 := by
    refine eventually_all.mpr fun i => ?_
    let x := dip M i.val
    have h : ContinuousAt (fun t : ℝ => (disc a (middle n M) (C t*b)).eval x) 0 := by
      simp only [disc,eval_sub,eval_mul,eval_C,eval_pow]
      fun_prop
    have h0 : (disc a (middle n M) (C 0*b)).eval x < 0 := by
      simpa [disc,x] using sq_pos_of_ne_zero (middle_dip n M i.val)
    exact (h.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and even).exists

theorem big_peaks {a b : Polynomial ℝ} (ha : ∀ x, M < x → 0 < a.eval x)
    (hb : ∀ x, M < x → 0 < b.eval x) (i : Fin n) :
    0 < (disc a (middle n M) b).eval (ridge M i.val) := by
  have h : M < ridge M i.val := by
    unfold ridge
    exact lt_add_of_pos_right _ (by positivity)
  simp only [disc,eval_sub,eval_mul,eval_C,eval_pow,middle_peak M i,zero_pow
    (by decide : (2:ℕ) ≠ 0),sub_zero]
  exact mul_pos (by norm_num) (mul_pos (ha _ h) (hb _ h))

end Ovals.Samples
end
end ModuleInterpolation

section ModuleRealRoots
open Set
open Polynomial
noncomputable section
namespace Ovals.Pins

variable {m : ℕ} (R : Pins m)

private lemma roots_card : (Finset.univ.image R.root).card = m + 1 := by
  rw [Finset.card_image_of_injective _ R.strict.injective]
  simp

private lemma roots_eq (g : Polynomial ℝ) (hz : ∀ i, g.eval (R.root i) = 0)
    (hg : g.natDegree = m+1) (hl : 0 < g.leadingCoeff) :
    g.roots = (Finset.univ.image R.root).val := by
  apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact hz i
  · rw [roots_card]
    exact le_of_eq hg
  · exact Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hl)

private lemma splits (g : Polynomial ℝ) (hz : ∀ i, g.eval (R.root i) = 0)
    (hg : g.natDegree = m+1) (hl : 0 < g.leadingCoeff) : g.Splits := by
  rw [Polynomial.splits_iff_card_roots]
  rw [roots_eq R g hz hg hl]
  simpa only [Finset.card_def, hg] using roots_card R

private lemma eval_prod (g : Polynomial ℝ) (hz : ∀ i, g.eval (R.root i) = 0)
    (hg : g.natDegree = m+1) (hl : 0 < g.leadingCoeff) (q : ℝ) :
    g.eval q = g.leadingCoeff * ∏ i : Fin (m+1), (q - R.root i) := by
  have hs := splits R g hz hg hl
  rw [hs.eval_eq_prod_roots q, roots_eq R g hz hg hl]
  have hp : (Multiset.map (fun x => q - x) (Finset.univ.image R.root).val).prod =
      (Multiset.map (fun i => q - R.root i) Finset.univ.val).prod := by
    change Finset.prod (Finset.univ.image R.root) (fun x => q - x) =
      Finset.prod Finset.univ (fun i => q - R.root i)
    rw [Finset.prod_image]
    exact R.strict.injective.injOn
  rw [hp, ← Finset.prod_eq_multiset_prod]

private lemma simple (g : Polynomial ℝ) (hz : ∀ i, g.eval (R.root i) = 0)
    (hg : g.natDegree = m+1) (hl : 0 < g.leadingCoeff) :
    Deform.simple (fun q => g.eval q) := by
  intro q hq
  have hg0 : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hl)
  let gm : Polynomial ℝ := g * Polynomial.C g.leadingCoeff⁻¹
  have hm : gm.Monic := by
    exact Polynomial.monic_mul_leadingCoeff_inv hg0
  have hs : g.Splits := splits R g hz hg hl
  have hsm : gm.Splits := by
    dsimp [gm]
    rw [mul_comm]
    exact hs.C_mul _
  have hgm_roots : gm.roots = g.roots := by
    dsimp [gm]
    rw [mul_comm, Polynomial.roots_C_mul _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))]
  have hxg : q ∈ g.roots := by
    rw [Polynomial.mem_roots hg0]
    exact hq
  have hxm : q ∈ gm.roots := by rw [hgm_roots]; exact hxg
  have hnodupm : gm.roots.Nodup := by
    rw [hgm_roots, roots_eq R g hz hg hl]
    exact (Finset.image R.root Finset.univ).nodup
  have hd_m : gm.derivative.eval q ≠ 0 := by
    rw [hsm.eval_root_derivative hm hxm]
    exact Multiset.prod_ne_zero (by
      intro hz
      rcases Multiset.mem_map.1 hz with ⟨a, ha, hza⟩
      have ha_ne : a ≠ q := (hnodupm.mem_erase_iff.mp ha).1
      exact ha_ne (sub_eq_zero.mp hza).symm)
  have hderiv : gm.derivative.eval q =
      g.leadingCoeff⁻¹ * g.derivative.eval q := by
    dsimp [gm]
    rw [mul_comm, Polynomial.derivative_C_mul]
    simp
  intro hd
  apply hd_m
  have hd' : g.derivative.eval q = 0 := by simpa using hd
  rw [hderiv, hd']
  simp

private lemma prod_pos_of_even_neg {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hnz : ∀ i ∈ s, f i ≠ 0)
    (heven : Even (s.filter (fun i => f i < 0)).card) : 0 < s.prod f := by
  let n := s.filter (fun i => f i < 0)
  let p := s.filter (fun i => ¬ f i < 0)
  have hn : 0 < n.prod (fun i => -f i) := by
    apply Finset.prod_pos
    intro i hi
    exact neg_pos.mpr (Finset.mem_filter.mp hi).2
  have hp : 0 < p.prod f := by
    apply Finset.prod_pos
    intro i hi
    have hfi := hnz i (Finset.mem_filter.mp hi).1
    exact lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hi).2) (Ne.symm hfi)
  have hneg : n.prod (fun i => -f i) = (-1 : ℝ) ^ n.card * n.prod f := by
    exact Finset.prod_neg f
  have hpow : (-1 : ℝ) ^ n.card = 1 := Even.neg_one_pow heven
  have hn' : 0 < n.prod f := by
    have hpos : 0 < (-1 : ℝ) ^ n.card * n.prod f := by
      rw [← hneg]
      exact hn
    simpa [hpow] using hpos
  have hpart : n.prod f * p.prod f = s.prod f := by
    dsimp [n, p]
    simpa using (Finset.prod_filter_mul_prod_filter_not s (fun i => f i < 0) f)
  rw [← hpart]
  exact mul_pos hn' hp

private lemma prod_neg_of_odd_neg {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hnz : ∀ i ∈ s, f i ≠ 0)
    (hodd : Odd (s.filter (fun i => f i < 0)).card) : s.prod f < 0 := by
  let n := s.filter (fun i => f i < 0)
  let p := s.filter (fun i => ¬ f i < 0)
  have hn : 0 < n.prod (fun i => -f i) := by
    apply Finset.prod_pos
    intro i hi
    exact neg_pos.mpr (Finset.mem_filter.mp hi).2
  have hp : 0 < p.prod f := by
    apply Finset.prod_pos
    intro i hi
    have hfi := hnz i (Finset.mem_filter.mp hi).1
    exact lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hi).2) (Ne.symm hfi)
  have hneg : n.prod (fun i => -f i) = (-1 : ℝ) ^ n.card * n.prod f := by
    exact Finset.prod_neg f
  have hpow : (-1 : ℝ) ^ n.card = -1 := Odd.neg_one_pow hodd
  have hn' : n.prod f < 0 := by
    have hpos : 0 < (-1 : ℝ) ^ n.card * n.prod f := by
      rw [← hneg]
      exact hn
    have : 0 < -n.prod f := by simpa [hpow] using hpos
    exact neg_pos.mp this
  have hpart : n.prod f * p.prod f = s.prod f := by
    dsimp [n, p]
    simpa using (Finset.prod_filter_mul_prod_filter_not s (fun i => f i < 0) f)
  rw [← hpart]
  exact mul_neg_of_neg_of_pos hn' hp

private lemma left_product {q : ℝ} (hq : q < R.first) :
    0 < ∏ i : Fin (m+1), (q - R.root i) := by
  apply prod_pos_of_even_neg
  · intro i hi
    have hroot : R.first ≤ R.root i := R.bounds i |>.1
    exact ne_of_lt (sub_neg.mpr (hq.trans_le hroot))
  · have heq : Finset.univ.filter (fun i : Fin (m+1) => q - R.root i < 0) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i hi
      exact sub_neg.mpr (hq.trans_le (R.bounds i).1)
    rw [heq]
    rw [Nat.even_iff]
    simp
    have hm := R.odd
    omega

private lemma right_product {q : ℝ} (hq : R.last < q) :
    0 < ∏ i : Fin (m+1), (q - R.root i) := by
  apply Finset.prod_pos
  intro i hi
  exact sub_pos.mpr ((R.bounds i).2.trans_lt hq)

private lemma gap_filter {i : Fin m} {q : ℝ} (hq : q ∈ Ioo (R.left i) (R.right i)) :
    (Finset.univ.filter (fun j : Fin (m+1) => q - R.root j < 0)) = Finset.Ici i.succ := by
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
  constructor
  · intro hj
    rcases Fin.succ_le_or_le_castSucc j i with hji | hji
    · exact hji
    · have hroot : R.root j ≤ R.root i.castSucc := R.strict.monotone hji
      have : 0 < q - R.root j := sub_pos.mpr (hroot.trans_lt hq.1)
      linarith
  · intro hji
    have hroot : R.root i.succ ≤ R.root j := R.strict.monotone hji
    exact sub_neg.mpr (hq.2.trans_le hroot)

private lemma gap_sign {i : Fin m} {q : ℝ} (hq : q ∈ Ioo (R.left i) (R.right i)) :
    (if i.val % 2 = 0 then (∏ j : Fin (m+1), (q - R.root j)) < 0
      else 0 < ∏ j : Fin (m+1), (q - R.root j)) := by
  have hfilt := gap_filter R hq
  have hnz : ∀ j : Fin (m+1), j ∈ Finset.univ → q - R.root j ≠ 0 := by
    intro j hj
    rcases Fin.succ_le_or_le_castSucc j i with hji | hji
    · exact ne_of_lt (sub_neg.mpr (hq.2.trans_le (R.strict.monotone hji)))
    · exact ne_of_gt (sub_pos.mpr ((R.strict.monotone hji).trans_lt hq.1))
  by_cases hi : i.val % 2 = 0
  · simp only [hi, ↓reduceIte]
    apply prod_neg_of_odd_neg
    · exact hnz
    · rw [hfilt, Fin.card_Ici, Nat.odd_iff]
      have hm := R.odd
      have hsuc : i.succ.val = i.val + 1 := rfl
      omega
  · simp only [hi, ↓reduceIte]
    apply prod_pos_of_even_neg
    · exact hnz
    · rw [hfilt, Fin.card_Ici, Nat.even_iff]
      have hm := R.odd
      have hsuc : i.succ.val = i.val + 1 := rfl
      omega

theorem fits_of_roots (R : Pins m) (g : Polynomial ℝ) (hg : g.natDegree = m+1)
    (hl : 0 < g.leadingCoeff) (hz : ∀ i, g.eval (R.root i) = 0) :
    R.Fits (fun q => g.eval q) := by
  refine { simple := simple R g hz hg hl, marks := hz, outside := ?_, gap := ?_ }
  · intro q hq
    have heval := eval_prod R g hz hg hl q
    rcases hq with hq | hq
    · have hp := left_product R hq
      rw [heval]
      exact mul_pos hl hp
    · have hp := right_product R hq
      rw [heval]
      exact mul_pos hl hp
  · intro i q hq
    have heval := eval_prod R g hz hg hl q
    by_cases hi : i.val % 2 = 0
    · have hp : (∏ j : Fin (m+1), (q - R.root j)) < 0 := by
        simpa [hi] using gap_sign R hq
      have hv : g.eval q < 0 := by
        rw [heval]
        exact mul_neg_of_pos_of_neg hl hp
      simpa [face, hi] using hv
    · have hp : 0 < ∏ j : Fin (m+1), (q - R.root j) := by
        simpa [hi] using gap_sign R hq
      have hv : 0 < g.eval q := by
        rw [heval]
        exact mul_pos hl hp
      simpa [face, hi] using (neg_lt_zero.mpr hv)

theorem alternating_roots {m : ℕ} (hm : m % 2 = 1) (g : Polynomial ℝ)
    (hg : g.natDegree = m+1) (hl : 0 < g.leadingCoeff)
    (T : Fin (m+2) → ℝ) (ord : StrictMono T)
    (v : ∀ i : Fin (m+1), g.eval (T i.castSucc) * g.eval (T i.succ) < 0) :
    ∃ R : Pins m, R.Fits (fun q => g.eval q) ∧
      ∀ i, R.root i ∈ Ioo (T i.castSucc) (T i.succ) := by
  have root_exists : ∀ i : Fin (m+1),
      ∃ q, q ∈ Ioo (T i.castSucc) (T i.succ) ∧ g.eval q = 0 := by
    intro i
    have hab : T i.castSucc ≤ T i.succ := (ord (Fin.castSucc_lt_succ : i.castSucc < i.succ)).le
    have ha0 : g.eval (T i.castSucc) ≠ 0 := by
      intro h
      have hv := v i
      rw [h] at hv
      simp at hv
    have hb0 : g.eval (T i.succ) ≠ 0 := by
      intro h
      have hv := v i
      rw [h] at hv
      simp at hv
    by_cases hval : g.eval (T i.castSucc) ≤ g.eval (T i.succ)
    · have him : Icc (g.eval (T i.castSucc)) (g.eval (T i.succ)) ⊆
          (fun q => g.eval q) '' Icc (T i.castSucc) (T i.succ) :=
        intermediate_value_Icc hab g.continuous.continuousOn
      have hzmem : (0 : ℝ) ∈ Icc (g.eval (T i.castSucc)) (g.eval (T i.succ)) := by
        constructor <;> nlinarith [v i]
      rcases him hzmem with ⟨q, hq, hzero⟩
      have hqa : q ≠ T i.castSucc := by
        intro he
        apply ha0
        simpa [he] using hzero
      have hqb : q ≠ T i.succ := by
        intro he
        apply hb0
        simpa [he] using hzero
      refine ⟨q, ?_, hzero⟩
      exact ⟨lt_of_le_of_ne hq.1 (Ne.symm hqa), lt_of_le_of_ne hq.2 hqb⟩
    · have him : Icc (g.eval (T i.succ)) (g.eval (T i.castSucc)) ⊆
          (fun q => g.eval q) '' Icc (T i.castSucc) (T i.succ) :=
        intermediate_value_Icc' hab g.continuous.continuousOn
      have hzmem : (0 : ℝ) ∈ Icc (g.eval (T i.succ)) (g.eval (T i.castSucc)) := by
        constructor <;> nlinarith [v i]
      rcases him hzmem with ⟨q, hq, hzero⟩
      have hqa : q ≠ T i.castSucc := by
        intro he
        apply ha0
        simpa [he] using hzero
      have hqb : q ≠ T i.succ := by
        intro he
        apply hb0
        simpa [he] using hzero
      refine ⟨q, ?_, hzero⟩
      exact ⟨lt_of_le_of_ne hq.1 (Ne.symm hqa), lt_of_le_of_ne hq.2 hqb⟩
  choose r hr using root_exists
  have hs : StrictMono r := by
    intro i j hij
    have ht : T i.succ ≤ T j.castSucc := by
      exact ord.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    exact (hr i).1.2.trans_le ht |>.trans (hr j).1.1
  let R : Pins m := ⟨r, hs, hm⟩
  refine ⟨R, ?_, ?_⟩
  · apply fits_of_roots R g hg hl
    intro i
    exact (hr i).2
  · intro i
    exact (hr i).1

end Ovals.Pins
end
end ModuleRealRoots

section ModuleMakePattern
/-!
The prescribed number of intervals is attained for any positive
leading coefficient. The degree bound makes every separating zero
simple and rules out all unlisted intervals.
-/
open Set Filter Polynomial
noncomputable section
namespace Ovals.Samples
open Deform

theorem construct (d : ℕ) (a : Polynomial ℝ) (ha : a.natDegree = 2*d)
    (hl : 0 < a.leadingCoeff) : Nonempty (Pattern d a) := by
  obtain ⟨M,hm⟩ := (positive_tail a hl).exists_forall_of_atTop
  have hA : ∀ x, M < x → 0 < a.eval x := fun x h => hm x h.le
  let n := 2*d+3
  let k := 2*d+7
  have hk : k%2 = 1 := by unfold k; omega
  let R := marks k hk M
  obtain ⟨t,ht,dips⟩ := small_dips a (raw R) n M
  let b := C t * raw R
  let p := middle n M
  have hd : b.natDegree = k+1 := by
    rw [show b = C t * raw R from rfl,natDegree_C_mul ht.ne',raw_deg]
  have hb : 0 < b.leadingCoeff := by
    unfold b
    rw [leadingCoeff_mul,leadingCoeff_C,(raw_monic R).leadingCoeff,mul_one]
    exact ht
  have F : R.Fits (fun q => b.eval q) := by
    apply R.fits_of_roots b hd hb
    intro i
    rw [show b = C t * raw R from rfl,eval_mul,raw_zero R i,mul_zero]
  have hB : ∀ x, M < x → 0 < b.eval x := by
    intro x h
    exact F.outside x (Or.inr ((last_mark hk M).trans h))
  have hp : p.natDegree = n := middle_deg n M
  have low : 2*p.natDegree < a.natDegree+b.natDegree := by rw [hp,ha,hd]; unfold n k;omega
  obtain ⟨hg,hpos⟩ := disc_degree hl hb low
  have hG : (disc a p b).natDegree = 2*n+1+1 := by rw [hg,ha,hd];unfold n k;omega
  obtain ⟨L,H,s⟩ := extremes _ hG hpos (big_peaks hA hB) dips
  obtain ⟨S,hS,between⟩ := Pins.alternating_roots (m := 2*n+1) (by omega)
    (disc a p b) hG hpos (point n M L H) (ascend s.low s.high) s.alternate
  simp_rw [value] at hS
  have data : Gaps.Data S (fun q => a.eval q) (fun q => p.eval q) (fun q => b.eval q) := by
    refine ⟨a.continuous,p.continuous,b.continuous,hS,?_,?_⟩
    · intro q hq
      exact middle_before n (first (by unfold n;omega) between hq)
    · intro i q hq
      have h := later between i hq
      exact ⟨hA _ h,hB _ h⟩
  exact ⟨p,b,by rw [hp];unfold n;omega,by rw [hd];unfold k;omega,hb,R,F,data.simple_delta,data.zones⟩

end Ovals.Samples
end
end ModuleMakePattern

section ModuleFamily
/-!
A family can put all of its marked points arbitrarily close to zero
by one common dilation. The next family inherits that freedom, even
though the perturbation parameter is chosen after the dilation.
-/
open Set Filter Topology
noncomputable section
namespace Ovals.Projective
open Deform

def AxisExtension : Prop :=
  ∀ (d : ℕ) (h : Poly2), h.totalDegree ≤ d → StrictAxis h d → StrictAxis (Ovals.conic^2*h) (d+4)

def Patterns : Prop :=
  ∀ (d : ℕ) (a : Polynomial ℝ), a.natDegree = 2*d → 0 < a.leadingCoeff →
    Nonempty (Pattern d a)

def Family (d : ℕ) : Prop :=
  ∃ a : Polynomial ℝ, a.natDegree = 2*d ∧ 0 < a.leadingCoeff ∧
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (D : Model d) (c : ℝ), 0 < c ∧ Ready D ∧
      edge (view D.val) = zoom ρ c (fun q => a.eval q)

variable {d : ℕ}

theorem Ready.next_axes {D : Model d} (L : Ready D) (ext : AxisExtension) :
    StrictAxis (Ovals.conic^2*D.poly) (d+4) := by
  have h := L.axis
  split at h
  · exact h
  · exact ext d _ D.degree h

theorem Family.next (F : Family d) (ext : AxisExtension) (gen : Patterns) :
    Family (d+4) := by
  obtain ⟨a,ha,hl,H⟩ := F
  obtain ⟨W⟩ := gen d a ha hl
  refine ⟨W.b,W.bdeg,W.lead,?_⟩
  filter_upwards [self_mem_nhdsWithin,H,W.bands.zoom_inside] with ρ hr hh hq
  have pos : 0 < ρ := hr
  obtain ⟨D,c,hc,L,he⟩ := hh
  have inv := inv_pos.mpr hc
  let P := Model.lift (d+2) (shift ρ 1 W.p)
  let Q := Model.lift (d+4) (shift ρ c⁻¹ W.b)
  have hp : (shift ρ 1 W.p).natDegree < 2*(d+2) := by
    rw [shift_deg pos one_pos]; exact W.pdeg
  have hb : (shift ρ c⁻¹ W.b).natDegree = 2*(d+4) := (shift_deg pos inv _).trans W.bdeg
  have pe : edge (view P.val) = zoom ρ 1 (fun q => W.p.eval q) :=
    (Model.lift_edge _ hp.le).trans (shift_eval _ _ _)
  have qe : edge (view Q.val) = zoom ρ c⁻¹ (fun q => W.b.eval q) :=
    (Model.lift_edge _ hb.le).trans (shift_eval _ _ _)
  have pt : P.val top = 0 := by
    unfold P
    rw [Model.lift_top,Polynomial.coeff_eq_zero_of_natDegree_lt hp]
  have qt : 0 < Q.val top := by
    unfold Q
    rw [Model.lift_top,← hb,Polynomial.coeff_natDegree]
    exact shift_lead pos inv W.lead
  have fit : (W.marks.zoomed pos).Fits (edge (view Q.val)) := by
    rw [qe]; exact W.fits.zoomed pos inv
  have frame : Frame (view D.val) (view P.val) (view Q.val) := by
    apply L.frame P Q fit.simple
    · rw [he,pe,qe,zoom_delta hc]
      exact zoom_simple pos one_pos W.turns
    · rw [he,pe,qe,zoom_delta hc]
      exact hq
  have zone : Zones (edge (view D.val)) (edge (view P.val)) (edge (view Q.val)) (2*d+3) := by
    rw [he,pe,qe]
    exact W.bands.zoomed pos hc
  obtain ⟨E,k,hk,LE,eq⟩ := L.grow P Q frame zone fit (by omega) pt qt (L.next_axes ext)
  refine ⟨E,k*c⁻¹,mul_pos hk inv,LE,?_⟩
  rw [eq,qe]
  funext q
  exact (mul_assoc _ _ _).symm

def constant : Model 0 where
  val _ := 1
  poly := 1
  homogeneous := by intro r z; simp
  smooth := contDiff_const
  matchesPoly := by intro p; exact map_one _
  degree := by simp

theorem initial (ext : AxisExtension) : Family 0 := by
  refine ⟨1,by simp,by simp,Eventually.of_forall fun ρ => ⟨constant,1,one_pos,?_,?_⟩⟩
  · refine ⟨fun z _ h => (one_ne_zero h).elim,one_pos,?_,Or.inl ⟨rfl,?_,fun _ => one_pos⟩⟩
    · rw [if_pos (by decide : 0 < (4:ℕ))]
      apply ext _ _ constant.degree
      intro k hk
      have he : k = 0 := by omega
      simp [he,constant,Pure]
    · ext z
      simp [cuts,constant,view]
  · funext q
    simp [zoom,constant,edge,view]

theorem Family.choose_model (F : Family d) : ∃ D : Model d, Ready D := by
  obtain ⟨_,_,_,H⟩ := F
  obtain ⟨_,D,_,_,L,_⟩ := H.exists
  exact ⟨D,L⟩

theorem families (ext : AxisExtension) (gen : Patterns) (base : Family 2)
    (d : ℕ) (hd : Even d) : Family d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨k,hk⟩ := hd
    by_cases hz : d = 0
    · rw [hz]; exact initial ext
    by_cases ht : d = 2
    · rw [ht]; exact base
    have hprev := ih (d-4) (by omega) ⟨k-2,by omega⟩
    simpa only [Nat.sub_add_cancel (show 4 ≤ d by omega)] using hprev.next ext gen

end Ovals.Projective
end
end ModuleFamily

section ModuleEllipseDef
/-!
Complete the square in the chart. Here a is the positive coefficient of
the vertical square, u is the height of the centre and r is the square
of the horizontal radius.
-/
noncomputable section
namespace Ovals.Ellipse
def curve (a u r : ℝ) (z : Plane) :=
  a*(z.1^2-z.2-u)^2 + 6*(z.1^2-r)

structure Admissible (a u r : ℝ) : Prop where
  pos : 0 < a
  radius : 0 < r
  below : r < u
  center : u < 1
  bottom : 6*r < a*u^2
  top : 6*r < a*(1-u)^2

end Ovals.Ellipse
end
end ModuleEllipseDef

section ModuleEllipseBox
/-!
The quadratic start in homogeneous coordinates. Its parameters keep
the entire real locus strictly inside the chart. The two partial
derivatives cannot both vanish on it.
-/
open Set
noncomputable section
namespace Ovals.Ellipse
open Projective Deform

def oval (a u r : ℝ) (z : Tri) : ℝ :=
  a*(z.2.2-u*z.1)^2 + 6*(z.2.1^2-r*z.1^2)

variable {a u r : ℝ}

theorem chart_eq (a u r : ℝ) : view (oval a u r) = curve a u r := by
  funext z
  simp [view,oval,curve,aff]

theorem oval_hom (a u r : ℝ) : hom 2 (oval a u r) := by
  intro t z
  simp [oval,smul_eq_mul]
  ring

theorem oval_smooth (a u r : ℝ) : ContDiff ℝ 1 (oval a u r) := by
  unfold oval
  fun_prop

theorem inside (h : Admissible a u r) (q w : ℝ) (he : a*(w-u)^2 + 6*(q^2-r) = 0) :
    (q,w) ∈ Chart.box := by
  have hu := h.radius.trans h.below
  have q2 : q^2 < 1 := by
    linarith [mul_nonneg h.pos.le (sq_nonneg (w-u)),h.below,h.center]
  have hsq : a*(w-u)^2 ≤ 6*r := by linarith [sq_nonneg q]
  have h1 := (mul_lt_mul_iff_right₀ h.pos).mp (hsq.trans_lt h.bottom)
  have h2 := (mul_lt_mul_iff_right₀ h.pos).mp (hsq.trans_lt h.top)
  change -1 < q ∧ q < 1 ∧ -1 < w ∧ w < 1
  refine ⟨by nlinarith,by nlinarith,?_,?_⟩
  · suffices 0 < w by linarith
    by_contra! hw
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hw hu.le]
  · by_contra! hw
    have hx := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h.center.le)
    nlinarith [sq_nonneg (w-1)]

theorem oval_small (h : Admissible a u r) : small (oval a u r) := by
  rintro ⟨x,q,w⟩ hn he
  change a*(w-u*x)^2 + 6*(q^2-r*x^2) = 0 at he
  have hx : x ≠ 0 := by
    intro hx
    subst x
    simp only [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    have hw : w = 0 := by
      by_contra hw
      linarith [mul_pos h.pos (sq_pos_of_ne_zero hw),sq_nonneg q]
    have hq : q = 0 := by
      subst w; nlinarith
    exact hn (by rw [hw,hq];rfl)
  refine ⟨hx,inside h (q/x) (w/x) ?_⟩
  field_simp
  nlinarith only [he]

theorem regular (h : Admissible a u r) (z : Plane) (he : curve a u r z = 0) :
    nonsingular (curve a u r) z := by
  rcases z with ⟨q,x⟩
  have dx : HasDerivAt (fun t => curve a u r (q,t)) (a*(2*(q^2-x-u)*(-1))) x := by
    have d := ((((hasDerivAt_const x (q^2)).sub (hasDerivAt_id' x)).sub_const u).pow 2).const_mul a
    simpa [curve] using d.add_const (6*(q^2-r))
  by_cases hn : q^2-x-u = 0
  · change a*(q^2-x-u)^2 + 6*(q^2-r) = 0 at he
    rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    have nq : q ≠ 0 := by intro e; rw [e] at he; nlinarith [h.radius]
    have d := (hasDerivAt_id' q).pow 2
    have dq := ((((d.sub_const x).sub_const u).pow 2).const_mul a).add ((d.sub_const r).const_mul 6)
    left
    change deriv (fun t => a*(t^2-x-u)^2 + 6*(t^2-r)) q ≠ 0
    apply ne_of_eq_of_ne dq.deriv
    norm_num [hn,nq]
  · right
    change deriv (fun t => curve a u r (q,t)) x ≠ 0
    rw [dx.deriv]
    exact mul_ne_zero h.pos.ne' (mul_ne_zero (mul_ne_zero (by norm_num) hn) (by norm_num))

end Ovals.Ellipse
end
end ModuleEllipseBox

section ModuleQuartic
/-!
Choose the two positive conic contacts at one quarter and one half
of the common scale. The other two are their negatives. At scale zero
the lower vertex touches the boundary. The positive constant term
separates it at every sufficiently small positive scale.
-/
open Set Filter Topology Polynomial
noncomputable section
namespace Ovals.Ellipse
open Deform

def A (s : ℝ) := 7 / ((1-(s/4)^2)*(1-(s/2)^2))
def B (s : ℝ) := -6 - A s*((s/4)^2+(s/2)^2)
def E (s : ℝ) := A s*(s/4)^2*(s/2)^2
def center (s : ℝ) := -B s/(2*A s)
def rad (s : ℝ) := (A s*(center s)^2-E s)/6

theorem parameters : ∀ᶠ s in 𝓝[>] (0:ℝ), Admissible (A s) (center s) (rad s) := by
  have ca : ContinuousAt A 0 :=
    continuousAt_const.div₀ (by fun_prop) (by norm_num)
  have cb : ContinuousAt B 0 := continuousAt_const.sub (ca.mul (by fun_prop))
  have ce : ContinuousAt E 0 := (ca.mul (by fun_prop)).mul (by fun_prop)
  have cu : ContinuousAt center 0 :=
    cb.neg.div₀ (continuousAt_const.mul ca) (by norm_num [A])
  have cr : ContinuousAt rad 0 := ((ca.mul (cu.pow 2)).sub ce).div_const _
  have c₁ := ca.eventually (lt_mem_nhds (by norm_num [A] : 0 < A 0))
  have c₂ := cr.eventually (lt_mem_nhds (by norm_num [rad,center,B,A,E] : 0 < rad 0))
  have c₃ := (cu.sub cr).eventually (lt_mem_nhds (by
    norm_num [rad,center,B,A,E] : 0 < center 0-rad 0))
  have c₄ := cu.eventually (gt_mem_nhds (by norm_num [center,B,A] : center 0 < 1))
  have c₅ : ContinuousAt (fun s => A s*(1-center s)^2-6*rad s) 0 :=
    (ca.mul ((continuousAt_const.sub cu).pow 2)).sub (continuousAt_const.mul cr)
  have c₆ := c₅.eventually (lt_mem_nhds (by
    norm_num [rad,center,B,A,E] : 0 < A 0*(1-center 0)^2-6*rad 0))
  have h := (c₁.and (c₂.and (c₃.and (c₄.and c₆)))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,h] with s hs hh
  obtain ⟨ha,hr,hb,hc,ht⟩ := hh
  refine ⟨ha,hr,sub_pos.mp hb,hc,?_,sub_pos.mp ht⟩
  have p : 0 < s := hs
  have hp : 0 < E s := mul_pos (mul_pos ha (sq_pos_of_pos (by positivity)))
    (sq_pos_of_pos (by positivity))
  unfold rad
  linarith

def quartic : Polynomial ℝ := (X^2-C (1/16))*(X^2-C (1/4))

theorem quartic_monic : quartic.Monic :=
  (monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0)).mul
    (monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0))

theorem quartic_deg : quartic.natDegree = 4 := by
  rw [quartic,natDegree_mul (monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0)).ne_zero
    (monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0)).ne_zero,
    natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]

def four : Pins 3 where
  root := ![-1/2,-1/4,1/4,1/2]
  strict := by
    intro i j h
    fin_cases i <;> fin_cases j <;> revert h <;> norm_num
  odd := rfl

theorem quartic_roots (i : Fin (3+1)) : quartic.eval (four.root i) = 0 := by
  fin_cases i <;> norm_num [quartic,four]

theorem expanded {s : ℝ} (ha : 0 < A s) (x y z : ℝ) :
    oval (A s) (center s) (rad s) (x,y,z) =
    A s*z^2 + B s*(x*z) + E s*x^2 + 6*y^2 := by
  have he : 2*A s*center s = -B s := by
    unfold center
    exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ha.ne')
  change A s*(z-center s*x)^2+6*(y^2-rad s*x^2) = _
  unfold rad
  linear_combination -x*z*he

theorem quartic_edge {s : ℝ} (hs : 0 < s) (ha : 0 < A s) :
    edge (curve (A s) (center s) (rad s)) =
      zoom s (A s*s^4) (fun q => quartic.eval q) := by
  rw [← chart_eq]
  funext q
  rw [Projective.view_edge]
  unfold Projective.onCone
  rw [expanded ha]
  simp only [B,E,zoom,quartic,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
  field_simp
  ring

end Ovals.Ellipse
end
end ModuleQuartic

section ModuleStart
/-!
Build the initial degree-two homogeneous model, with four prescribed
contacts. Its axis condition is imposed only after multiplication by
the square of the conic.
-/
open Filter Topology
noncomputable section
namespace Ovals.Ellipse
open Projective Deform MvPolynomial

def shadow (s : ℝ) : Poly2 :=
  MvPolynomial.C (A s) * W₀^2 + MvPolynomial.C (B s) * (U₀*W₀) +
    MvPolynomial.C (E s) * U₀^2 + MvPolynomial.C 6 * V₀^2

theorem shadow_degree (s : ℝ) : (shadow s).totalDegree ≤ 2 := by
  have c (r : ℝ) (p : Poly2) (h : p.totalDegree ≤ 2) :
      (MvPolynomial.C r*p).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact h)
  have sq (p : Poly2) (h : p.totalDegree ≤ 1) : (p^2).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 h)
  have uw := (totalDegree_mul _ _).trans (Nat.add_le_add degreeU degreeW)
  unfold shadow
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (c _ _ (sq _ degreeW)) (c _ _ uw)))
      (c _ _ (sq _ degreeU))))
    (c _ _ (sq _ degreeV)))

theorem shadow_matches {s : ℝ} (ha : 0 < A s) :
    Realizes (oval (A s) (center s) (rad s)) (shadow s) := by
  intro p
  simp only [shadow,map_add,map_mul,map_pow,MvPolynomial.eval_C,evalU,evalV,evalW,point]
  exact (expanded ha _ _ _).symm

def startModel (s : ℝ) (ha : 0 < A s) : Model 2 where
  val := oval (A s) (center s) (rad s)
  poly := shadow s
  homogeneous := oval_hom _ _ _
  smooth := oval_smooth _ _ _
  matchesPoly := shadow_matches ha
  degree := shadow_degree s

theorem base (axis : ∀ᶠ s in 𝓝[>] (0:ℝ), StrictAxis (Ovals.conic^2*shadow s) 6)
    (arcs : ∀ {m : ℕ} {R : Pins m} {a u r : ℝ}, Admissible a u r →
      R.Fits (edge (curve a u r)) → Nonempty (Marked R (cuts (curve a u r)) (Fin 0))) :
    Family 2 := by
  have hl : 0 < quartic.leadingCoeff := by rw [quartic_monic.leadingCoeff];exact one_pos
  have F := four.fits_of_roots quartic quartic_deg hl quartic_roots
  refine ⟨quartic,quartic_deg,hl,?_⟩
  filter_upwards [self_mem_nhdsWithin,axis,parameters] with s hp ax h
  have hs : 0 < s := hp
  have hc := mul_pos h.pos (pow_pos hs 4)
  let D := startModel s h.pos
  have eq : view D.val = curve (A s) (center s) (rad s) := chart_eq _ _ _
  have e := quartic_edge hs h.pos
  have fit : (four.zoomed hs).Fits (edge (curve (A s) (center s) (rad s))) := by
    rw [e]
    exact F.zoomed hs hc
  have loc : small D.val := oval_small h
  refine ⟨D,A s*s^4,hc,⟨loc,?_,?_,Or.inr ⟨le_rfl,3,four.zoomed hs,rfl,?_⟩⟩,?_⟩
  · change 0 < oval (A s) (center s) (rad s) top
    simpa [oval,top] using h.pos
  · rw [if_pos (by decide : (2:ℕ)<4)]
    exact ax
  · refine ⟨contDiff_view D.smooth,view_localized loc,?_,?_,?_⟩
    · rw [eq];exact regular h
    · rw [eq];exact fit
    · rw [eq];exact arcs h fit
  · rw [eq]; exact e

end Ovals.Ellipse
end
end ModuleStart

section ModuleAxisEllipse
namespace Ovals

open scoped BigOperators
open scoped Topology
open MvPolynomial
open Filter
open Polynomial

noncomputable section

def ellipseU : Poly := X 0 + X 1 + MvPolynomial.C (1 / 10 : ℝ)

def ellipseV : Poly := 6 * (X 0 - X 1)

def ellipseW : Poly := X 0 + X 1 - MvPolynomial.C (19 / 10 : ℝ)

def ellipsePoly (ρ : ℝ) : Poly :=
  let α : ℝ := ρ / 4
  let β : ℝ := ρ / 2
  let A : ℝ := 7 / ((1 - α ^ 2) * (1 - β ^ 2))
  let B : ℝ := -6 - A * (α ^ 2 + β ^ 2)
  let E : ℝ := A * α ^ 2 * β ^ 2
  MvPolynomial.C A * ellipseW ^ 2 + MvPolynomial.C B * ellipseU * ellipseW +
    MvPolynomial.C E * ellipseU ^ 2 + MvPolynomial.C 6 * ellipseV ^ 2

def axis (v : Fin 2) : Poly →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.C : ℝ →+* Polynomial ℝ)
    (fun i => if i = v then Polynomial.X else 0)

lemma axis_coeff_eq (h : Poly) (v : Fin 2) (k : ℕ) :
    (axis v h).coeff k = h.coeff (Pure v k) := by
  classical
  induction h using MvPolynomial.induction_on' with
  | monomial d a =>
      fin_cases v
      · by_cases hd : d 1 = 0
        · have hde : d = Pure 0 (d 0) := by
            ext i
            fin_cases i
            · simp [Pure]
            · simpa [Pure] using hd
          rw [hde]
          by_cases hzero : d 0 = 0
          · by_cases hk0 : k = 0
            · simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hzero, hk0]
            · have hsingle : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) k := by
                intro h
                have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
                have hval : (0 : ℕ) = k := by simpa using hh
                exact hk0 hval.symm
              simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hzero, hk0,
                hsingle, Polynomial.coeff_C]
          · have hsupp : (Finsupp.single (0 : Fin 2) (d 0)).support = {0} :=
              Finsupp.support_single _ hzero
            by_cases hkd : k = d 0
            · simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hsupp, hzero, hkd]
            · have hsingle : Finsupp.single (0 : Fin 2) (d 0) ≠
                  Finsupp.single (0 : Fin 2) k := by
                intro h
                have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
                have hval : d 0 = k := by simpa using hh
                exact hkd hval.symm
              simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hsupp, hzero, hkd,
                Ne.symm hkd, hsingle]
        · have hm : 1 ∈ d.support := by
            rw [Finsupp.mem_support_iff]
            exact hd
          rw [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul]
          have hz : d.prod (fun i k =>
              (if i = (0 : Fin 2) then Polynomial.X else
                (0 : Polynomial ℝ)) ^ k) = 0 := by
            rw [Finsupp.prod]
            apply Finset.prod_eq_zero hm
            simp [hd]
          change a * (d.prod (fun i k =>
            (if i = (0 : Fin 2) then (Polynomial.X : Polynomial ℝ) else 0) ^ k)).coeff k = _
          rw [hz]
          have hne : d ≠ Finsupp.single (0 : Fin 2) k := by
            intro hdk
            have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hdk
            have hval : d 1 = 0 := by simpa [Pure] using hh
            exact hd hval
          simp [Pure, hne]
      · by_cases hd : d 0 = 0
        · have hde : d = Pure 1 (d 1) := by
            ext i
            fin_cases i
            · simpa [Pure] using hd
            · simp [Pure]
          rw [hde]
          by_cases hzero : d 1 = 0
          · by_cases hk0 : k = 0
            · simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hzero, hk0]
            · have hsingle : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) k := by
                intro h
                have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
                have hval : (0 : ℕ) = k := by simpa using hh
                exact hk0 hval.symm
              simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hzero, hk0,
                hsingle, Polynomial.coeff_C]
          · have hsupp : (Finsupp.single (1 : Fin 2) (d 1)).support = {1} :=
              Finsupp.support_single _ hzero
            by_cases hkd : k = d 1
            · simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hsupp, hzero, hkd]
            · have hsingle : Finsupp.single (1 : Fin 2) (d 1) ≠
                  Finsupp.single (1 : Fin 2) k := by
                intro h
                have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
                have hval : d 1 = k := by simpa using hh
                exact hkd hval.symm
              simp [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Pure, Finsupp.prod, hsupp, hzero, hkd,
                Ne.symm hkd, hsingle]
        · have hm : 0 ∈ d.support := by
            rw [Finsupp.mem_support_iff]
            exact hd
          rw [axis, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul]
          have hz : d.prod (fun i k =>
              (if i = (1 : Fin 2) then Polynomial.X else
                (0 : Polynomial ℝ)) ^ k) = 0 := by
            rw [Finsupp.prod]
            apply Finset.prod_eq_zero hm
            simp [hd]
          change a * (d.prod (fun i k =>
            (if i = (1 : Fin 2) then (Polynomial.X : Polynomial ℝ) else 0) ^ k)).coeff k = _
          rw [hz]
          have hne : d ≠ Finsupp.single (1 : Fin 2) k := by
            intro hdk
            have hh := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hdk
            have hval : d 0 = 0 := by simpa [Pure] using hh
            exact hd hval
          simp [Pure, hne]
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

def ellipseA (ρ : ℝ) : ℝ :=
  7 / ((1 - (ρ / 4) ^ 2) * (1 - (ρ / 2) ^ 2))

def ellipseB (ρ : ℝ) : ℝ :=
  -6 - ellipseA ρ * ((ρ / 4) ^ 2 + (ρ / 2) ^ 2)

def ellipseE (ρ : ℝ) : ℝ :=
  ellipseA ρ * (ρ / 4) ^ 2 * (ρ / 2) ^ 2

lemma ellipsePoly_eq (ρ : ℝ) : ellipsePoly ρ =
    MvPolynomial.C (ellipseA ρ) * ellipseW ^ 2 +
      MvPolynomial.C (ellipseB ρ) * (ellipseU * ellipseW) +
      MvPolynomial.C (ellipseE ρ) * ellipseU ^ 2 +
      MvPolynomial.C 6 * ellipseV ^ 2 := by
  simp [ellipsePoly, ellipseA, ellipseB, ellipseE, mul_assoc]

lemma continuousAt_ellipseA : ContinuousAt ellipseA 0 := by
  unfold ellipseA
  have hg : ContinuousAt
      (fun ρ : ℝ => (1 - (ρ / 4) ^ 2) * (1 - (ρ / 2) ^ 2)) 0 := by
    fun_prop
  exact continuousAt_const.div₀ hg (by norm_num)

lemma continuousAt_ellipseB : ContinuousAt ellipseB 0 := by
  unfold ellipseB
  exact continuousAt_const.sub
    (continuousAt_ellipseA.mul (by fun_prop))

lemma continuousAt_ellipseE : ContinuousAt ellipseE 0 := by
  unfold ellipseE
  exact (continuousAt_ellipseA.mul (by fun_prop)).mul (by fun_prop)

lemma continuous_ellipse_coeff (m : Fin 2 →₀ ℕ) :
    ContinuousAt (fun ρ : ℝ => (ellipsePoly ρ).coeff m) 0 := by
  simp_rw [ellipsePoly_eq]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  exact (((continuousAt_ellipseA.mul continuousAt_const).add
      (continuousAt_ellipseB.mul continuousAt_const)).add
      (continuousAt_ellipseE.mul continuousAt_const)).add
      (continuousAt_const.mul continuousAt_const)

lemma continuous_conic_ellipse_coeff (m : Fin 2 →₀ ℕ) :
    ContinuousAt (fun ρ : ℝ => (conic ^ 2 * ellipsePoly ρ).coeff m) 0 := by
  simp_rw [MvPolynomial.coeff_mul]
  classical
  have aux (T : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))) :
      ContinuousAt (fun ρ : ℝ => ∑ x ∈ T, (conic ^ 2).coeff x.1 * (ellipsePoly ρ).coeff x.2) 0 := by
    induction T using Finset.induction_on with
    | empty => exact continuousAt_const
    | @insert x s hx ih =>
        simp only [Finset.sum_insert hx]
        exact (continuousAt_const.mul (continuous_ellipse_coeff x.2)).add ih
  exact aux _

lemma axis_conic (v : Fin 2) :
    axis v conic = Polynomial.C (35 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (9 / 5 : ℝ) * Polynomial.X +
      Polynomial.C (19 / 100 : ℝ) := by
  fin_cases v <;>
    apply Polynomial.funext <;>
    intro t <;>
    simp [axis, conic] <;>
    norm_num <;> ring

lemma axis_ellipseU (v : Fin 2) :
    axis v ellipseU = Polynomial.X + Polynomial.C (1 / 10 : ℝ) := by
  fin_cases v <;> simp [axis, ellipseU]

lemma axis_ellipseV (v : Fin 2) :
    axis v ellipseV = if v = 0 then 6 * Polynomial.X else -(6 * Polynomial.X) := by
  fin_cases v <;> simp [axis, ellipseV, sub_eq_add_neg, add_comm]

lemma axis_ellipseW (v : Fin 2) :
    axis v ellipseW = Polynomial.X - Polynomial.C (19 / 10 : ℝ) := by
  fin_cases v <;> simp [axis, ellipseW]

lemma axis_ellipse_zero (v : Fin 2) :
    axis v (ellipsePoly 0) =
      Polynomial.C (217 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (-79 / 5 : ℝ) * Polynomial.X +
        Polynomial.C (2641 / 100 : ℝ) := by
  rw [ellipsePoly_eq]
  fin_cases v <;>
    apply Polynomial.funext <;>
    intro t <;>
    simp [axis, ellipseA, ellipseB, ellipseE, ellipseU, ellipseV, ellipseW] <;>
    norm_num <;> ring

lemma axis_zero (v : Fin 2) :
    axis v (conic ^ 2 * ellipsePoly 0) =
      (Polynomial.C (35 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (9 / 5 : ℝ) * Polynomial.X +
          Polynomial.C (19 / 100 : ℝ)) ^ 2 *
        (Polynomial.C (217 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (-79 / 5 : ℝ) * Polynomial.X +
          Polynomial.C (2641 / 100 : ℝ)) := by
  simp only [map_mul, map_pow, axis_conic, axis_ellipse_zero]

lemma axis_zero_expanded (v : Fin 2) :
    axis v (conic ^ 2 * ellipsePoly 0) =
      Polynomial.C (953401 / 1000000 : ℝ) +
        Polynomial.C (874703 / 50000 : ℝ) * Polynomial.X +
        Polynomial.C (4338479 / 10000 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (803689 / 250 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (3395063 / 100 : ℝ) * Polynomial.X ^ 4 +
        Polynomial.C (7987 : ℝ) * Polynomial.X ^ 5 +
        Polynomial.C (265825 : ℝ) * Polynomial.X ^ 6 := by
  rw [axis_zero]
  apply Polynomial.funext
  intro t
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  norm_num
  ring

lemma zero_coeff_pos (v : Fin 2) {k : ℕ} (hk : k ≤ 6) :
    0 < (conic ^ 2 * ellipsePoly 0).coeff (Pure v k) := by
  rw [← axis_coeff_eq, axis_zero_expanded]
  interval_cases k <;>
    norm_num [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]

lemma zero_strictAxis : StrictAxis (conic ^ 2 * ellipsePoly 0) 6 := by
  intro k hk
  exact ⟨zero_coeff_pos 0 hk, zero_coeff_pos 1 hk⟩

theorem ellipse_strictAxis_eventually :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), StrictAxis (conic ^ 2 * ellipsePoly ρ) 6 := by
  let f : Fin 2 → ℕ → ℝ → ℝ := fun v k ρ =>
    (conic ^ 2 * ellipsePoly ρ).coeff (Pure v k)
  have hf : ∀ v k, ContinuousAt (f v k) 0 := by
    intro v k
    simpa [f] using continuous_conic_ellipse_coeff (Pure v k)
  have hev : ∀ᶠ ρ : ℝ in 𝓝 (0 : ℝ),
      ∀ v : Fin 2, ∀ k ∈ Finset.range 7, 0 < f v k ρ := by
    rw [eventually_all]
    intro v
    rw [eventually_all_finset]
    intro k hk
    have hkn : k ≤ 6 := by
      apply Nat.le_of_lt_succ
      simpa using (Finset.mem_range.mp hk)
    have hbase : 0 < f v k 0 := by
      fin_cases v
      · simpa [f] using (zero_strictAxis k hkn).1
      · simpa [f] using (zero_strictAxis k hkn).2
    have hm : {x : ℝ | 0 < x} ∈ 𝓝 (f v k 0) := Ioi_mem_nhds hbase
    exact (hf v k).preimage_mem_nhds hm
  have hev' : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ v : Fin 2, ∀ k ∈ Finset.range 7, 0 < f v k ρ :=
    hev.filter_mono nhdsWithin_le_nhds
  filter_upwards [hev'] with ρ hρ
  intro k hk
  exact ⟨hρ 0 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    hρ 1 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

end
end Ovals
end ModuleAxisEllipse

section ModuleStage
/-!
The initial model uses the same ellipse as the axis calculation.
Every positive even degree is reached from one of the two starts.
-/
open Filter Topology
namespace Ovals.Ellipse
open Projective

theorem match_axis (s : ℝ) : shadow s = ellipsePoly s := by
  rw [shadow,ellipsePoly_eq,V_def] <;> rfl

theorem start_two (arcs : ∀ {m : ℕ} {R : Pins m} {a u r : ℝ}, Admissible a u r →
    R.Fits (Deform.edge (curve a u r)) → Nonempty (Marked R (cuts (curve a u r)) (Fin 0))) :
    Family 2 := by
  refine base ?_ (@arcs)
  filter_upwards [ellipse_strictAxis_eventually] with s h
  rw [match_axis]
  exact h

end Ovals.Ellipse

theorem Ovals.all_degrees (base : Ovals.Projective.Family 2) :
    type_of% @OMA.S_chemical_m_curves_every_even_degree.main := by
  apply Ovals.Projective.of_models
  intro d _ he
  exact (Ovals.Projective.families Ovals.extend_axis Ovals.Samples.construct base d he).choose_model
end ModuleStage

section ModuleEllipseArcs2
open Set
open Filter Topology
noncomputable section
namespace Ovals
open Pins

namespace Ellipse

def rho (r : ℝ) : ℝ := Real.sqrt r
def I (r : ℝ) : Set ℝ := Icc (-rho r) (rho r)
def radicand (a r : ℝ) (q : ℝ) : ℝ := 6 * max (r - q^2) 0 / a
def w (a r : ℝ) (q : ℝ) : ℝ := Real.sqrt (radicand a r q)
def lo (a u r : ℝ) (q : ℝ) : ℝ := u - w a r q
def hi (a u r : ℝ) (q : ℝ) : ℝ := u + w a r q
def lower (a u r : ℝ) (q : ℝ) : ℝ := |q^2 - lo a u r q|
def upper (a u r : ℝ) (q : ℝ) : ℝ := hi a u r q - q^2

theorem cont_w {a r : ℝ} : Continuous (w a r) := by
  unfold w radicand
  fun_prop

theorem cont_lower {a u r : ℝ} : Continuous (lower a u r) := by
  unfold lower lo
  apply Continuous.abs
  exact (continuous_id.pow 2).sub (continuous_const.sub (cont_w (a := a) (r := r)))

theorem cont_upper {a u r : ℝ} : Continuous (upper a u r) := by
  unfold upper hi
  exact (continuous_const.add (cont_w (a := a) (r := r))).sub (continuous_id.pow 2)

theorem sq_le {r q : ℝ} (hr : 0 < r) (hq : q ∈ I r) : q^2 ≤ r := by
  have hs : (rho r)^2 = r := Real.sq_sqrt hr.le
  have hn : 0 ≤ rho r := Real.sqrt_nonneg r
  rcases hq with ⟨hq₁,hq₂⟩
  nlinarith [sq_nonneg (q - rho r), sq_nonneg (q + rho r)]

theorem radicand_eq {a r q : ℝ} (hr : 0 < r) (hq : q ∈ I r) :
    radicand a r q = 6 * (r-q^2) / a := by
  unfold radicand
  rw [max_eq_left (by linarith [sq_le hr hq])]

theorem w_sq {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : q ∈ I r) :
    w a r q ^ 2 = 6 * (r-q^2) / a := by
  unfold w
  rw [radicand_eq hr hq, Real.sq_sqrt]
  apply div_nonneg
  · nlinarith [sq_le hr hq]
  · exact ha.le

theorem w_mul_sq {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : q ∈ I r) :
    a * w a r q ^ 2 = 6 * (r-q^2) := by
  rw [w_sq ha hr hq]
  field_simp

theorem hi_gt {a u r q : ℝ} (h : Admissible a u r) (hq : q ∈ I r) :
    q^2 < hi a u r q := by
  have hq' := sq_le h.radius hq
  have hw : 0 ≤ w a r q := Real.sqrt_nonneg _
  unfold hi
  nlinarith [h.below]

theorem edge_factor {a u r q : ℝ} (h : Admissible a u r) (hq : q ∈ I r) :
    Deform.edge (curve a u r) q =
      a * (q^2 - lo a u r q) * (q^2 - hi a u r q) := by
  have hw := w_sq h.pos h.radius hq
  have hw' := hw
  field_simp [ne_of_gt h.pos] at hw'
  unfold Deform.edge curve lo hi
  simp only [Prod.fst, Prod.snd]
  nlinarith [hw']

theorem edge_zero_iff_lower_zero {a u r q : ℝ} (h : Admissible a u r)
    (hq : q ∈ I r) : lower a u r q = 0 ↔ Deform.edge (curve a u r) q = 0 := by
  simp only [lower, abs_eq_zero]
  constructor
  · intro hz
    rw [edge_factor h hq, hz]
    ring
  · intro hz
    have hf := edge_factor h hq
    have hhi := hi_gt h hq
    have ha : a ≠ 0 := ne_of_gt h.pos
    have hz' : a * (q^2 - lo a u r q) * (q^2 - hi a u r q) = 0 := by
      rw [← hf]
      exact hz
    rcases mul_eq_zero.mp hz' with hz'|hz'
    · rcases mul_eq_zero.mp hz' with hz'|hz'
      · exact (ha hz').elim
      · exact hz'
    · exfalso
      linarith

theorem lower_cont {a u r : ℝ} : ContinuousOn (lower a u r) (I r) :=
  cont_lower.continuousOn

theorem upper_cont {a u r : ℝ} : ContinuousOn (upper a u r) (I r) :=
  cont_upper.continuousOn

theorem edge_zero_mem_I {a u r q : ℝ} (h : Admissible a u r)
    (hz : Deform.edge (curve a u r) q = 0) : q ∈ I r := by
  have hq2 : q^2 ≤ r := by
    unfold Deform.edge curve at hz
    have hp : 0 ≤ a * (q^2-u)^2 := mul_nonneg h.pos.le (sq_nonneg _)
    nlinarith
  have hs : (rho r)^2 = r := Real.sq_sqrt h.radius.le
  have hn : 0 ≤ rho r := Real.sqrt_nonneg r
  constructor <;> nlinarith [sq_nonneg (q-rho r), sq_nonneg (q+rho r)]

theorem cut_decomp {a u r : ℝ} (h : Admissible a u r) :
    cuts (curve a u r) =
      track (Deform.edge (curve a u r)) (lower a u r) (-rho r) (rho r) ∪
        graph false (upper a u r) (I r) := by
  ext z
  rcases z with ⟨s,q,x⟩
  change (0 ≤ x ∧ curve a u r (q,sgn s*x) = 0) ↔
    ((q ∈ I r ∧ sgn s * Deform.edge (curve a u r) q ≤ 0 ∧
        x = lower a u r q) ∨
      (s = false ∧ q ∈ I r ∧ x = upper a u r q))
  constructor
  · intro hz
    dsimp [curve] at hz
    have hq2 : q^2 ≤ r := by
      have ha : 0 ≤ a * ((q^2 - sgn s*x - u)^2) :=
        mul_nonneg h.pos.le (sq_nonneg _)
      nlinarith [hz.2]
    have hs : (rho r)^2 = r := Real.sq_sqrt h.radius.le
    have hn : 0 ≤ rho r := Real.sqrt_nonneg r
    have hq : q ∈ I r := by
      constructor <;> nlinarith [sq_nonneg (q-rho r), sq_nonneg (q+rho r)]
    have hw : w a r q ^ 2 = 6*(r-q^2)/a := w_sq h.pos h.radius hq
    have hw' := hw
    field_simp [ne_of_gt h.pos] at hw'
    have hsq : (q^2 - sgn s*x-u)^2 = w a r q ^ 2 := by
      have hp : a * (q^2 - sgn s*x-u)^2 = a * w a r q ^ 2 := by
        nlinarith [hz.2,hw']
      exact mul_left_cancel₀ (ne_of_gt h.pos) hp
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with hsquare|hsquare
    · have hy : sgn s*x = q^2 - hi a u r q := by
        unfold hi
        linarith
      have hneg : q^2 - hi a u r q < 0 := by linarith [hi_gt h hq]
      have hs0 : s = false := by
        cases s with
        | false => rfl
        | true =>
          have hx' : 0 ≤ sgn true*x := by simp [sgn, hz.1]
          rw [hy] at hx'
          have hx'' : 0 ≤ q^2 - hi a u r q := hx'
          linarith
      right
      have hy' : -x = q^2 - hi a u r q := by simpa [hs0,sgn] using hy
      exact ⟨hs0,hq,by unfold upper; linarith⟩
    · have hy : sgn s*x = q^2 - lo a u r q := by
        unfold lo
        linarith
      have hneg : q^2 - hi a u r q < 0 := by linarith [hi_gt h hq]
      have hef := edge_factor h hq
      cases s with
      | false =>
          have hd : q^2 - lo a u r q ≤ 0 := by
            have : -x = q^2 - lo a u r q := by simpa [sgn] using hy
            linarith
          have ha1 : a * (q^2-lo a u r q) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h.pos.le hd
          have hp : 0 ≤ (a*(q^2-lo a u r q))*(q^2-hi a u r q) :=
            mul_nonneg_of_nonpos_of_nonpos ha1 hneg.le
          left
          refine ⟨hq,?_,?_⟩
          · have hedge : 0 ≤ Deform.edge (curve a u r) q := by
              rw [hef]
              exact hp
            simpa [sgn] using hedge
          · have hy' := hy
            simp [sgn] at hy'
            have hx' : x = -(q^2-lo a u r q) := by linarith [hy']
            change x = |q^2-lo a u r q|
            rw [hx',abs_of_nonpos hd]
      | true =>
          have hd : 0 ≤ q^2 - lo a u r q := by
            have : x = q^2 - lo a u r q := by simpa [sgn] using hy
            linarith
          have ha1 : 0 ≤ a * (q^2-lo a u r q) :=
            mul_nonneg h.pos.le hd
          have hp : (a*(q^2-lo a u r q))*(q^2-hi a u r q) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ha1 hneg.le
          left
          refine ⟨hq,?_,?_⟩
          · have hedge : Deform.edge (curve a u r) q ≤ 0 := by
              rw [hef]
              exact hp
            simpa [sgn] using hedge
          · have hx' : x = q^2-lo a u r q := by simpa [sgn] using hy
            change x = |q^2-lo a u r q|
            rw [hx',abs_of_nonneg hd]
  · intro hz
    rcases hz with hz|hz
    · rcases hz with ⟨hq,hsgn,hx⟩
      have hw := w_sq h.pos h.radius hq
      have hw' := hw
      field_simp [ne_of_gt h.pos] at hw'
      have hef := edge_factor h hq
      have d2 : q^2 - hi a u r q < 0 := by linarith [hi_gt h hq]
      have hxnon : 0 ≤ x := by rw [hx]; exact abs_nonneg _
      refine ⟨hxnon,?_⟩
      have hy : sgn s*x = q^2 - lo a u r q := by
        cases s with
        | false =>
            have hepos : 0 ≤ Deform.edge (curve a u r) q := by
              have : -1 * Deform.edge (curve a u r) q ≤ 0 := by simpa [sgn] using hsgn
              linarith
            have hd : q^2-lo a u r q ≤ 0 := by
              by_contra hn
              have hdpos : 0 < q^2-lo a u r q := lt_of_not_ge hn
              have ha1 : 0 < a*(q^2-lo a u r q) := mul_pos h.pos hdpos
              have hp : (a*(q^2-lo a u r q))*(q^2-hi a u r q) < 0 :=
                mul_neg_of_pos_of_neg ha1 d2
              have : Deform.edge (curve a u r) q < 0 := by rw [hef]; exact hp
              linarith
            have habs : lower a u r q = -(q^2-lo a u r q) := by
              exact abs_of_nonpos hd
            calc
              sgn false*x = sgn false*lower a u r q := by rw [hx]
              _ = q^2-lo a u r q := by rw [habs]; simp [sgn]
        | true =>
            have heneg : Deform.edge (curve a u r) q ≤ 0 := by simpa [sgn] using hsgn
            have hd : 0 ≤ q^2-lo a u r q := by
              by_contra hn
              have hdneg : q^2-lo a u r q < 0 := lt_of_not_ge hn
              have ha1 : a*(q^2-lo a u r q) < 0 := mul_neg_of_pos_of_neg h.pos hdneg
              have hp : 0 < (a*(q^2-lo a u r q))*(q^2-hi a u r q) :=
                mul_pos_of_neg_of_neg ha1 d2
              have : 0 < Deform.edge (curve a u r) q := by rw [hef]; exact hp
              linarith
            have habs : lower a u r q = q^2-lo a u r q := by
              exact abs_of_nonneg hd
            calc
              sgn true*x = sgn true*lower a u r q := by rw [hx]
              _ = q^2-lo a u r q := by rw [habs]; simp [sgn]
      have hy2 : q^2 - sgn s*x-u = -w a r q := by
        unfold lo at hy
        linarith
      dsimp [curve]
      rw [hy2]
      nlinarith [hw']

    · rcases hz with ⟨hs,hq,hx⟩
      have hxnon : 0 ≤ x := by rw [hx]; unfold upper; linarith [hi_gt h hq]
      refine ⟨hxnon,?_⟩
      subst s
      have hw := w_sq h.pos h.radius hq
      have hw' := hw
      field_simp [ne_of_gt h.pos] at hw'
      have hy : q^2 - sgn false*x-u = w a r q := by
        rw [hx]
        simp [sgn,upper,hi]
      simp [sgn] at hy
      dsimp [curve]
      have heq : q^2 - -1*x-u = q^2+x-u := by ring
      rw [heq,hy]
      nlinarith [hw']

theorem edge_at_sq_radius {a u r q : ℝ} (h : Admissible a u r)
    (hq : q^2 = r) : 0 < Deform.edge (curve a u r) q := by
  have he : Deform.edge (curve a u r) q = a*(r-u)^2 := by
    unfold Deform.edge curve
    simp only [Prod.fst, Prod.snd]
    rw [hq]
    ring
  rw [he]
  exact mul_pos h.pos (sq_pos_iff.mpr (sub_ne_zero.mpr (ne_of_lt h.below)))

theorem endpoint_w_zero {a u r q : ℝ} (h : Admissible a u r)
    (hq : q^2 = r) : w a r q = 0 := by
  have hs : (rho r)^2 = r := Real.sq_sqrt h.radius.le
  have hn : 0 ≤ rho r := Real.sqrt_nonneg r
  have hqI : q ∈ I r := by
    constructor <;> nlinarith [sq_nonneg (q-rho r), sq_nonneg (q+rho r)]
  have hw := w_sq h.pos h.radius hqI
  have hw0 : 0 ≤ w a r q := Real.sqrt_nonneg _
  have hw' := hw
  field_simp [ne_of_gt h.pos] at hw'
  have hwz : a * w a r q ^ 2 = 0 := by nlinarith [hw', hq]
  have hwsq : w a r q ^ 2 = 0 :=
    (mul_eq_zero.mp hwz).resolve_left (ne_of_gt h.pos)
  nlinarith

theorem endpoint_eq {a u r q : ℝ} (h : Admissible a u r)
    (hq : q^2 = r) : lower a u r q = upper a u r q := by
  have hw := endpoint_w_zero h hq
  have hn : r-u ≤ 0 := le_of_lt (by linarith [h.below])
  unfold lower upper lo hi
  rw [hw]
  simp only [sub_zero, add_zero]
  rw [abs_of_nonpos]
  · ring
  · nlinarith [hq]

theorem rail {m : ℕ} {R : Pins m} {a u r : ℝ}
    (h : Admissible a u r) (F : R.Fits (Deform.edge (curve a u r))) :
    Rail R (Deform.edge (curve a u r)) (lower a u r) (-rho r) (rho r) := by
  have h0 := edge_zero_mem_I h (F.marks 0)
  have hm := edge_zero_mem_I h (F.marks (Fin.last m))
  have hs : (rho r)^2 = r := Real.sq_sqrt h.radius.le
  have hp : -rho r < R.first := lt_of_le_of_ne h0.1 (by
    intro he
    have hz := F.marks 0
    have he' : R.first^2 = r := by rw [← he]; nlinarith [hs]
    have hp' := edge_at_sq_radius h he'
    have hz' : Deform.edge (curve a u r) R.first = 0 := by simpa [Pins.first] using hz
    exact (ne_of_gt hp') hz')
  have hq : R.last < rho r := lt_of_le_of_ne hm.2 (by
    intro he
    have hz := F.marks (Fin.last m)
    have he' : R.last^2 = r := by rw [he]; exact hs
    have hp' := edge_at_sq_radius h he'
    have hz' : Deform.edge (curve a u r) R.last = 0 := by simpa [Pins.last] using hz
    exact (ne_of_gt hp') hz')
  exact ⟨F, hp, hq, lower_cont⟩

theorem marked {m : ℕ} {R : Pins m} {a u r : ℝ}
    (h : Admissible a u r)
    (F : R.Fits (Deform.edge (curve a u r))) :
    Nonempty (Marked R (cuts (curve a u r)) (Fin 0)) := by
  let T : Rail R (Deform.edge (curve a u r)) (lower a u r) (-rho r) (rho r) :=
    rail h F
  let S : Set Sheet := graph false (upper a u r) (I r)
  have hsqrt : 0 ≤ rho r := by
    unfold rho
    exact Real.sqrt_nonneg r
  have hScompact : IsCompact S := by
    exact graph_compact false upper_cont isCompact_Icc
  have hSconnected : IsConnected S := by
    exact graph_connected false upper_cont (isConnected_Icc (by linarith))
  have hsquare : (rho r)^2 = r := Real.sq_sqrt h.radius.le
  have hleft_eq : lower a u r (-rho r) = upper a u r (-rho r) := by
    apply endpoint_eq h
    nlinarith
  have hright_eq : lower a u r (rho r) = upper a u r (rho r) := by
    apply endpoint_eq h
    nlinarith
  have hleftS : (false,-rho r,lower a u r (-rho r)) ∈ S := by
    change false = false ∧ -rho r ∈ I r ∧ lower a u r (-rho r) = upper a u r (-rho r)
    exact ⟨rfl,⟨le_rfl,by linarith⟩,hleft_eq⟩
  have hrightS : (false,rho r,lower a u r (rho r)) ∈ S := by
    change false = false ∧ rho r ∈ I r ∧ lower a u r (rho r) = upper a u r (rho r)
    exact ⟨rfl,⟨by linarith,le_rfl⟩,hright_eq⟩
  have hattach : IsConnected (S ∪ T.pieces.part none) := by
    exact T.attach hSconnected (Or.inl hleftS) (Or.inl hrightS)
  have htrack_union :
      track (Deform.edge (curve a u r)) (lower a u r) (-rho r) (rho r) =
        ⋃ i : Gap m, T.pieces.part i := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := T.pieces.index hz
      exact mem_iUnion.mpr ⟨i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact T.pieces.inside i hi
  let A : Cover (cuts (curve a u r)) (Gap m) :=
    { part := fun i => match i with
        | none => T.pieces.part none ∪ S
        | some k => T.pieces.part (some k)
      compact := by
        intro i
        cases i with
        | none => exact (T.pieces.compact none).union hScompact
        | some k => exact T.pieces.compact (some k)
      connected := by
        intro i
        cases i with
        | none => simpa [union_comm] using hattach
        | some k => exact T.inner_connected k
      separate := by
        intro i j z hi hj
        cases i with
        | none =>
          cases j with
          | none => exact rfl
          | some j =>
            rcases hi with hi|hi
            · cases T.pieces.separate hi hj
            · exfalso
              -- The upper sheet cannot meet an inner lower piece.
              rcases hi with ⟨hs,hiq,hix⟩
              have hjtrack := T.pieces.inside (some j) hj
              rcases hj with ⟨hsj,⟨hqj,hspan⟩,hjx⟩
              have hq : z.2.1 ∈ I r := hiq
              have hqinner : z.2.1^2 < r := by
                have hl := T.hleft
                have hr := T.hright
                change z.2.1 ∈ Icc (R.left j) (R.right j) at hspan
                have hfirst : R.first ≤ R.left j := (R.bounds j.castSucc).1
                have hlast : R.right j ≤ R.last := (R.bounds j.succ).2
                have hqlo : -rho r < z.2.1 := lt_of_lt_of_le (lt_of_lt_of_le hl hfirst) hspan.1
                have hqhi : z.2.1 < rho r := lt_of_le_of_lt hspan.2 (lt_of_le_of_lt hlast hr)
                nlinarith [hsquare,hsqrt,sq_nonneg (z.2.1-rho r),sq_nonneg (z.2.1+rho r)]
              have hwpos : 0 < w a r z.2.1 := by
                have hw := w_sq h.pos h.radius hq
                have hwp : 0 < 6*(r-z.2.1^2)/a := by
                  apply div_pos
                  · nlinarith
                  · exact h.pos
                have hwn : 0 ≤ w a r z.2.1 := Real.sqrt_nonneg _
                nlinarith [hw]
              have hsfalse : z.1 = false := by simpa using hs
              have hsgn : sgn z.1 * Deform.edge (curve a u r) z.2.1 ≤ 0 := by
                exact hjtrack.2.1
              have hfactor := edge_factor h hq
              have hd : z.2.1^2 - lo a u r z.2.1 ≤ 0 := by
                by_contra hn
                have hdpos : 0 < z.2.1^2-lo a u r z.2.1 := lt_of_not_ge hn
                have hapos : 0 < a*(z.2.1^2-lo a u r z.2.1) := mul_pos h.pos hdpos
                have hd2 : z.2.1^2-hi a u r z.2.1 < 0 := by linarith [hi_gt h hq]
                have hprod : a*(z.2.1^2-lo a u r z.2.1)*(z.2.1^2-hi a u r z.2.1) < 0 :=
                  mul_neg_of_pos_of_neg hapos hd2
                have he : Deform.edge (curve a u r) z.2.1 < 0 := by rw [hfactor]; exact hprod
                have : 0 ≤ Deform.edge (curve a u r) z.2.1 := by simpa [hsfalse,sgn] using hsgn
                linarith
              have hlow : z.2.2 = -(z.2.1^2-lo a u r z.2.1) := by
                rw [hjx,lower,abs_of_nonpos hd]
              have hupp : z.2.2 = upper a u r z.2.1 := hix
              have hwi : hi a u r z.2.1 = lo a u r z.2.1 := by
                unfold upper at hupp
                have : hi a u r z.2.1 - z.2.1^2 = -(z.2.1^2-lo a u r z.2.1) := by linarith [hupp,hlow]
                linarith
              unfold hi lo at hwi
              linarith
        | some i =>
          cases j with
          | none =>
            rcases hj with hj|hj
            · exact T.pieces.separate hi hj
            · exfalso
              -- symmetric instance of the preceding disjointness argument
              have hitrack := T.pieces.inside (some i) hi
              rcases hj with ⟨hs,hjq,hjx⟩
              rcases hi with ⟨hsi,⟨hqi,hspan⟩,hix⟩
              have hq : z.2.1 ∈ I r := hjq
              have hqinner : z.2.1^2 < r := by
                have hl := T.hleft
                have hr := T.hright
                change z.2.1 ∈ Icc (R.left i) (R.right i) at hspan
                have hfirst : R.first ≤ R.left i := (R.bounds i.castSucc).1
                have hlast : R.right i ≤ R.last := (R.bounds i.succ).2
                have hqlo : -rho r < z.2.1 := lt_of_lt_of_le (lt_of_lt_of_le hl hfirst) hspan.1
                have hqhi : z.2.1 < rho r := lt_of_le_of_lt hspan.2 (lt_of_le_of_lt hlast hr)
                nlinarith [hsquare,hsqrt,sq_nonneg (z.2.1-rho r),sq_nonneg (z.2.1+rho r)]
              have hwpos : 0 < w a r z.2.1 := by
                have hw := w_sq h.pos h.radius hq
                have hwp : 0 < 6*(r-z.2.1^2)/a := by
                  apply div_pos
                  · nlinarith
                  · exact h.pos
                have hwn : 0 ≤ w a r z.2.1 := Real.sqrt_nonneg _
                nlinarith [hw]
              have hsfalse : z.1 = false := by simpa using hs
              have hsgn : sgn z.1 * Deform.edge (curve a u r) z.2.1 ≤ 0 := by
                exact hitrack.2.1
              have hfactor := edge_factor h hq
              have hd : z.2.1^2 - lo a u r z.2.1 ≤ 0 := by
                by_contra hn
                have hdpos : 0 < z.2.1^2-lo a u r z.2.1 := lt_of_not_ge hn
                have hapos : 0 < a*(z.2.1^2-lo a u r z.2.1) := mul_pos h.pos hdpos
                have hd2 : z.2.1^2-hi a u r z.2.1 < 0 := by linarith [hi_gt h hq]
                have hprod : a*(z.2.1^2-lo a u r z.2.1)*(z.2.1^2-hi a u r z.2.1) < 0 :=
                  mul_neg_of_pos_of_neg hapos hd2
                have he : Deform.edge (curve a u r) z.2.1 < 0 := by rw [hfactor]; exact hprod
                have : 0 ≤ Deform.edge (curve a u r) z.2.1 := by simpa [hsfalse,sgn] using hsgn
                linarith
              have hlow : z.2.2 = -(z.2.1^2-lo a u r z.2.1) := by
                rw [hix,lower,abs_of_nonpos hd]
              have hupp : z.2.2 = upper a u r z.2.1 := hjx
              have hwi : hi a u r z.2.1 = lo a u r z.2.1 := by
                unfold upper at hupp
                have : hi a u r z.2.1 - z.2.1^2 = -(z.2.1^2-lo a u r z.2.1) := by linarith [hupp,hlow]
                linarith
              unfold hi lo at hwi
              linarith
          | some j => exact T.pieces.separate hi hj
      cover := by
        ext z
        constructor
        · intro hz
          rw [cut_decomp h] at hz
          rcases hz with hz|hz
          · obtain ⟨i,hi⟩ := T.pieces.index hz
            cases i with
            | none => exact mem_iUnion.mpr ⟨none,Or.inl hi⟩
            | some i => exact mem_iUnion.mpr ⟨some i,hi⟩
          · exact mem_iUnion.mpr ⟨none,Or.inr hz⟩
        · intro hz
          obtain ⟨i,hi⟩ := mem_iUnion.mp hz
          cases i with
          | none =>
            change z ∈ T.pieces.part none ∪ S at hi
            rcases hi with hi|hi
            · rw [cut_decomp h]
              exact Or.inl (T.pieces.inside none hi)
            · rw [cut_decomp h]
              exact Or.inr hi
          | some i =>
            change z ∈ T.pieces.part (some i) at hi
            rw [cut_decomp h]
            exact Or.inl (T.pieces.inside (some i) hi)
    }
  let A' : Cover (cuts (curve a u r)) (Fin 0 ⊕ Gap m) :=
    A.relabel (Equiv.emptySum (Fin 0) (Gap m))
  refine ⟨{ A := A', clean := ?_, ports := ?_ }⟩
  · intro i
    exact Fin.elim0 i
  · intro i s q
    change (s,q,0) ∈ A'.part (.inr i) ↔ R.contact i s q
    have hp : (s,q,0) ∈ T.pieces.part i ↔ R.contact i s q := by
      apply T.touch_iff i s q 0
      intro q hq
      exact edge_zero_iff_lower_zero h hq
    cases i with
    | none =>
      change ((s,q,0) ∈ T.pieces.part none ∪ S) ↔ R.contact none s q
      have hSzero : (s,q,0) ∉ S := by
        intro hz
        rcases hz with ⟨hs,hq,hx⟩
        unfold upper at hx
        linarith [hi_gt h hq]
      constructor
      · intro hz
        rcases hz with hz|hz
        · exact hp.mp hz
        · exact (hSzero hz).elim
      · intro hz
        exact Or.inl (hp.mpr hz)
    | some i => simpa [A', Cover.relabel, A, Equiv.emptySum] using hp

end Ellipse
end Ovals
end
end ModuleEllipseArcs2

section ModuleChemical
theorem OMA.solution : type_of% @OMA.S_chemical_m_curves_every_even_degree.main := by
  exact Ovals.all_degrees (Ovals.Ellipse.start_two (@Ovals.Ellipse.marked))
end ModuleChemical
