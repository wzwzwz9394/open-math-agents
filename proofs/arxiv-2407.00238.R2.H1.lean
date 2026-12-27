-- Credit: @longvvy
import OMAReductions.R_arxiv_2407_00238_R2

/-!
# A simultaneous reduction of the antiparallel twist regions

We realize the local circle reductions of Diao, Ernst and Hetyei
(arXiv:2407.00238, Section 6) on the specified polygonal carriers.

* In a strip with 2k antiparallel half twists, group the first 2(k-1)
  twists in pairs. In each pair displace one projected vertex to create
  a third crossing. After smoothing, the new block connects vertically
  and has at most one interior circle. The last two ordinary crossings
  need at most one more interior color and close the top and bottom ports.
* Three ambient shears realize all changes at once. The height changes
  agree at the double points of the old projection. Rescaling the strip
  heights handles different twist counts. The sign selects the side
  on which the shear acts.
* We orient the new edges using the original polygon, enumerate the
  transverse double points, and count classes of the smoothing quotient.
  At the boundary we need one representative per parallel strip.

The proof works for any polygonal subdivision of the given carrier.
-/

open Set Function Topology OMA.S_arxiv_2407_00238

noncomputable section

namespace Pretzel

section Lines

/-! Directed segments and orientation recovered from a polygonal carrier. -/

abbrev J := Icc (0 : ℝ) 1
abbrev K := Ioo (0 : ℝ) 1

def pt (a b : Space) (t : ℝ) : Space := (1-t) • a + t • b

@[simp] lemma pt_zero (a b : Space) : pt a b 0 = a := by simp [pt]
@[simp] lemma pt_one (a b : Space) : pt a b 1 = b := by simp [pt]

lemma pt_apply (a b : Space) (t : ℝ) (k : Fin 3) :
    pt a b t k = (1-t)*a k + t*b k := rfl

lemma pt_flip (a b : Space) (t : ℝ) : pt a b (1-t) = pt b a t := by
  simp [pt, add_comm]

lemma pt_inj {a b : Space} (h : a ≠ b) : Injective (pt a b) := by
  intro s t he
  apply smul_left_injective ℝ (sub_ne_zero.mpr h.symm)
  change s • (b-a) = t • (b-a)
  simp only [pt, sub_smul, one_smul] at he
  simp only [smul_sub]
  exact add_left_cancel (a := a) (by simpa only [sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm] using he)

lemma pt_cont (a b : Space) : Continuous (pt a b) :=
  ((continuous_const.sub continuous_id').smul continuous_const).add
    (continuous_id'.smul continuous_const)

lemma pt_nested (a b : Space) (s t u : ℝ) :
    pt (pt a b s) (pt a b t) u = pt a b ((1-u)*s + u*t) := by
  ext k
  simp only [pt_apply]
  ring

lemma seg (a b : Space) : segment ℝ a b = pt a b '' J := segment_eq_image ℝ a b

lemma seg_closed (a b : Space) : IsClosed (segment ℝ a b) := by
  rw [seg]
  exact (isCompact_Icc.image (pt_cont a b)).isClosed

lemma j0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
lemma j1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩

lemma between_pt {s t x : ℝ} (hs : s < x) (ht : x < t) :
    ∃ u ∈ K, (1-u)*s + u*t = x := by
  have h : 0 < t - s := sub_pos.mpr (hs.trans ht)
  refine ⟨(x-s)/(t-s), ⟨div_pos (sub_pos.mpr hs) h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
  field_simp
  ring

lemma finite_right {ι : Type} [Finite ι] {X : Type} [TopologicalSpace X]
    (S : ι → Set X) (hc : ∀ i, IsClosed (S i)) {f : ℝ → X} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioc a b, ∃ i, f t ∈ S i) :
    ∃ i, f a ∈ S i ∧ ∃ t ∈ Ioc a b, f t ∈ S i := by
  let T := {i | ∃ t ∈ Ioc a b, f t ∈ S i}
  have hs : Ioc a b ⊆ ⋃ i ∈ T, f ⁻¹' S i := by
    intro t ht
    obtain ⟨i,hi⟩ := h t ht
    exact mem_iUnion₂.mpr ⟨i, ⟨t,ht,hi⟩, hi⟩
  have hcl := closure_minimal hs (T.toFinite.isClosed_biUnion (fun i _ => (hc i).preimage hf))
  rw [closure_Ioc hab.ne] at hcl
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hcl ⟨le_rfl,hab.le⟩)
  exact ⟨i,he,hi⟩

variable {n : ℕ} {P : PolygonalLink n} {a b c : Space} {d : Bool} {s t u : ℝ}

lemma pzero (P : PolygonalLink n) (i : Fin n) : P.point i 0 = P.vertex i :=
  pt_zero _ _

lemma pone (P : PolygonalLink n) (i : Fin n) : P.point i 1 = P.vertex (P.next i) :=
  pt_one _ _

lemma pclosed (P : PolygonalLink n) (i : Fin n) :
    IsClosed (P.point i '' J) := (isCompact_Icc.image (pt_cont _ _)).isClosed

lemma pin_carrier (P : PolygonalLink n) (i : Fin n) (ht : t ∈ J) :
    P.point i t ∈ P.carrier := by
  rcases ht.2.eq_or_lt with rfl | h
  · exact ⟨(P.next i, ⟨0, le_rfl, zero_lt_one⟩), (pzero _ _).trans (pone _ _).symm⟩
  exact ⟨(i, ⟨t,ht.1,h⟩), rfl⟩

lemma puniq (emb : P.embedded) {i j : Fin n} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (he : P.point i s = P.point j t) : i = j ∧ s = t := by
  have h := emb.2 (a₁ := (i, ⟨s, hs⟩)) (a₂ := (j, ⟨t, ht⟩)) he
  exact ⟨congrArg Prod.fst h, congrArg (fun p : Position n => p.2.val) h⟩

lemma puniq_end (emb : P.embedded) {i j : Fin n} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (he : P.point i s = P.point j t) : i = j ∧ s = t := by
  rcases hs.2.eq_or_lt with rfl | h1 <;> rcases ht.2.eq_or_lt with rfl | h2
  · rw [pone,pone,← pzero,← pzero P (P.next j)] at he
    exact ⟨P.next.injective (puniq emb ⟨le_rfl,zero_lt_one⟩ ⟨le_rfl,zero_lt_one⟩ he).1,rfl⟩
  · rw [pone,← pzero] at he
    exact False.elim (ht.1.ne (puniq emb ⟨le_rfl,zero_lt_one⟩ ⟨ht.1.le,h2⟩ he).2)
  · rw [pone,← pzero] at he
    exact False.elim (hs.1.ne' (puniq emb ⟨hs.1.le,h1⟩ ⟨le_rfl,zero_lt_one⟩ he).2)
  exact puniq emb ⟨hs.1.le,h1⟩ ⟨ht.1.le,h2⟩ he

def Asc (d : Bool) (s t : ℝ) : Prop := if d then s < t else t < s

def Arc (P : PolygonalLink n) (d : Bool) (a b : Space) : Prop :=
  ∃ i s t, s ∈ J ∧ t ∈ J ∧ Asc d s t ∧ P.point i s = a ∧ P.point i t = b

lemma Arc.rev (h : Arc P d a b) : Arc P (!d) b a := by
  obtain ⟨i,s,t,hs,ht,hd,ha,hb⟩ := h
  exact ⟨i,t,s,ht,hs,by cases d <;> exact hd,hb,ha⟩

lemma Arc.of_points {i : Fin n} (hs : s ∈ J) (ht : t ∈ J) (hne : a ≠ b)
    (ha : P.point i s = a) (hb : P.point i t = b) : ∃ d, Arc P d a b := by
  have hst : s ≠ t := by rintro rfl; exact hne (ha.symm.trans hb)
  rcases lt_or_gt_of_ne hst with h|h
  · exact ⟨true,i,s,t,hs,ht,h,ha,hb⟩
  · exact ⟨false,i,s,t,hs,ht,h,ha,hb⟩

lemma strict_mix (hst : s < t) (hu : u ∈ K) :
    (1-u)*s+u*t ∈ Ioo s t := by
  constructor
  · linarith only [mul_pos hu.1 (sub_pos.mpr hst)]
  · linarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hst)]

lemma Arc.split (h : Arc P d a b) (hu : u ∈ K) :
    Arc P d a (pt a b u) ∧ Arc P d (pt a b u) b := by
  obtain ⟨i,s,t,hs,ht,hd,rfl,rfl⟩ := h
  have he : pt (P.point i s) (P.point i t) u = P.point i ((1-u)*s+u*t) := pt_nested _ _ _ _ _
  rw [he]
  have hall : (1-u)*s+u*t ∈ J ∧ Asc d s ((1-u)*s+u*t) ∧ Asc d ((1-u)*s+u*t) t := by
    cases d
    · have hw := strict_mix (s := t) (t := s) hd (u := 1-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sub_sub_cancel,add_comm] at hw
      exact ⟨⟨ht.1.trans hw.1.le,hw.2.le.trans hs.2⟩,hw.2,hw.1⟩
    · have hw := strict_mix (s := s) (t := t) hd hu
      exact ⟨⟨hs.1.trans hw.1.le,hw.2.le.trans ht.2⟩,hw.1,hw.2⟩
  exact ⟨⟨i,s,_,hs,hall.1,hall.2.1,rfl,rfl⟩,⟨i,_,t,hall.1,ht,hall.2.2,rfl,rfl⟩⟩

lemma Arc.cut (h : Arc P d (pt a b s) (pt a b t)) (hs : s < u) (ht : u < t) :
    Arc P d (pt a b s) (pt a b u) ∧ Arc P d (pt a b u) (pt a b t) := by
  obtain ⟨r,hr,he⟩ := between_pt hs ht
  have w := h.split hr
  rwa [pt_nested, he] at w

end Lines

section Orient

variable {n : ℕ} {P : PolygonalLink n} {a b c : Space} {d d' : Bool} {s t u : ℝ}

lemma Arc.unique (emb : P.embedded) (h : Arc P d a b) (g : Arc P d' a b) : d = d' := by
  obtain ⟨i,s,t,hs,ht,hd,ha,hb⟩ := h
  obtain ⟨j,v,w,hv,hw,hd',ha',hb'⟩ := g
  have mid : ∀ r ∈ K, (1-r)*s + r*t = (1-r)*v + r*w := by
    intro r hr
    have inside : ∀ {x y : ℝ}, x ∈ J → y ∈ J → x ≠ y → (1-r)*x+r*y ∈ Ico (0:ℝ) 1 := by
      intro x y hx hy ne
      rcases lt_or_gt_of_ne ne with h|h
      · have he := strict_mix h hr
        exact ⟨hx.1.trans he.1.le,he.2.trans_le hy.2⟩
      have he := strict_mix h (u := 1-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [sub_sub_cancel,add_comm] at he
      exact ⟨hy.1.trans he.1.le,he.2.trans_le hx.2⟩
    have he : pt (P.point i s) (P.point i t) r = pt (P.point j v) (P.point j w) r := by
      rw [ha,hb,ha',hb']
    exact (puniq emb (i := i) (j := j)
      (inside hs ht (by cases d; exact (show t < s from hd).ne'; exact (show s < t from hd).ne))
      (inside hv hw (by cases d'; exact (show w < v from hd').ne'; exact (show v < w from hd').ne))
      ((pt_nested _ _ s t r).symm.trans (he.trans (pt_nested _ _ v w r)))).2
  have x := mid (1/3) ⟨by norm_num,by norm_num⟩
  have y := mid (2/3) ⟨by norm_num,by norm_num⟩
  cases d <;> cases d' <;> simp_all only [Asc, Bool.false_eq_true, if_false, if_true] <;> linarith

lemma Arc.common (emb : P.embedded) (h : Arc P d a b) (g : Arc P d a c) :
    ∃ r ∈ K, ∃ q ∈ K, pt a b r = pt a c q := by
  obtain ⟨i,s,t,hs,ht,hd,ha,hb⟩ := h
  obtain ⟨j,v,w,hv,hw,hd',ha',hc⟩ := g
  have eq : i = j ∧ s = v := by
    cases d
    · exact puniq_end emb ⟨ht.1.trans_lt hd,hs.2⟩ ⟨hw.1.trans_lt hd',hv.2⟩ (ha.trans ha'.symm)
    · exact puniq emb ⟨hs.1,lt_of_lt_of_le hd ht.2⟩ ⟨hv.1,lt_of_lt_of_le hd' hw.2⟩ (ha.trans ha'.symm)
  obtain ⟨rfl,rfl⟩ := eq
  suffices ∃ r ∈ K, ∃ q ∈ K, (1-r)*s+r*t = (1-q)*s+q*w by
    obtain ⟨r,hr,q,hq,he⟩ := this
    refine ⟨r,hr,q,hq,?_⟩
    rw [← ha, ← hb, ← hc]
    exact (pt_nested _ _ _ _ _).trans (by rw [he]; exact (pt_nested _ _ _ _ _).symm)
  cases d
  · obtain ⟨x,hx,hxs⟩ := exists_between (max_lt (show t < s from hd) (show w < s from hd'))
    obtain ⟨r,hr,hr'⟩ := between_pt (lt_of_le_of_lt (le_max_left _ _) hx) hxs
    obtain ⟨q,hq,hq'⟩ := between_pt (lt_of_le_of_lt (le_max_right _ _) hx) hxs
    refine ⟨1-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,1-q,
      ⟨by linarith [hq.2],by linarith [hq.1]⟩,?_⟩
    rw [sub_sub_cancel,sub_sub_cancel,add_comm,hr',← hq',add_comm]
  · obtain ⟨x,hx,hxs⟩ := exists_between (lt_min (show s < t from hd) (show s < w from hd'))
    obtain ⟨r,hr,hr'⟩ := between_pt hx (lt_of_lt_of_le hxs (min_le_left _ _))
    obtain ⟨q,hq,hq'⟩ := between_pt hx (lt_of_lt_of_le hxs (min_le_right _ _))
    exact ⟨r,hr,q,hq,hr'.trans hq'.symm⟩

lemma Arc.next (emb : P.embedded) (h : Arc P d (pt a b s) (pt a b t))
    (g : Arc P d' (pt a b t) (pt a b u)) (hab : a ≠ b) (hs : s < t) (ht : t < u) :
    d = d' := by
  by_contra hn
  have he : (!d) = d' := by cases d <;> cases d' <;> simp_all
  rw [← he] at g
  obtain ⟨r,hr,q,hq,hp⟩ := Arc.common emb h.rev g
  rw [pt_nested, pt_nested] at hp
  have h1 := strict_mix hs (u := 1-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
  rw [sub_sub_cancel,add_comm,pt_inj hab hp] at h1
  exact (strict_mix ht hq).1.not_ge h1.2.le

lemma right_arc (h : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ t ∈ Ioc s 1, ∃ d, Arc P d (pt a b s) (pt a b t) := by
  obtain ⟨i,⟨v,hv,he⟩,t,ht,⟨w,hw,hf⟩⟩ := finite_right
    (fun i => P.point i '' J) (pclosed P) (pt_cont a b) hs.2 (by
      intro r hr
      rw [seg] at h
      obtain ⟨⟨i,u⟩,hu⟩ := h ⟨r, ⟨hs.1.trans hr.1.le,hr.2⟩, rfl⟩
      exact ⟨i, u, ⟨u.2.1,u.2.2.le⟩, hu⟩)
  exact ⟨t,ht,Arc.of_points hv hw ((pt_inj hab).ne ht.1.ne) he hf⟩

lemma left_arc (h : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ t ∈ Ico (0 : ℝ) s, ∃ d, Arc P d (pt a b t) (pt a b s) := by
  rw [segment_symm] at h
  obtain ⟨t,ht,d,hg⟩ := right_arc h hab.symm (s := 1-s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [pt_flip,← pt_flip a b t] at hg
  exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,!d,hg.rev⟩

def patch (P : PolygonalLink n) (a b : Space) (d : Bool) : Set ℝ :=
  {x | ∃ s t, s ∈ J ∧ t ∈ J ∧ s < x ∧ x < t ∧
      Arc P d (pt a b s) (pt a b x) ∧ Arc P d (pt a b x) (pt a b t)}

lemma patch_open (P : PolygonalLink n) (a b : Space) (d : Bool) :
    IsOpen (patch P a b d) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨s,t,hs,ht,hx,hy,h1,h2⟩
  have hx' : x ∈ J := ⟨hs.1.trans hx.le,hy.le.trans ht.2⟩
  refine ⟨Ioo s t,?_,isOpen_Ioo,hx,hy⟩
  rintro z ⟨hz,hw⟩
  rcases lt_trichotomy z x with h|rfl|h
  · exact ⟨s,x,hs,hx',hz,h,h1.cut hz h⟩
  · exact ⟨s,t,hs,ht,hx,hy,h1,h2⟩
  exact ⟨x,t,hx',ht,h,hw,h2.cut h hw⟩

lemma patch_unique (emb : P.embedded) {x : ℝ} (h : x ∈ patch P a b d)
    (g : x ∈ patch P a b d') : d = d' := by
  obtain ⟨_,t,_,_,_,ht,_,h1⟩ := h
  obtain ⟨_,u,_,_,_,hu,_,h2⟩ := g
  obtain ⟨r,hr,hb⟩ := exists_between (lt_min ht hu)
  exact Arc.unique emb (h1.cut hr (hb.trans_le (min_le_left _ _))).1
    (h2.cut hr (hb.trans_le (min_le_right _ _))).1

def Aligned (P : PolygonalLink n) (d : Bool) (a b : Space) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ∈ J → t ∈ J → s < t → ∀ {e : Bool},
    Arc P e (pt a b s) (pt a b t) → e = d

lemma aligned_exists (emb : P.embedded) (h : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b) :
    ∃ d, Aligned P d a b := by
  have cover : K ⊆ patch P a b true ∪ patch P a b false := by
    intro x hx
    obtain ⟨s,hs,d,h1⟩ := left_arc h hab ⟨hx.1,hx.2.le⟩
    obtain ⟨t,ht,e,h2⟩ := right_arc h hab ⟨hx.1.le,hx.2⟩
    have := Arc.next emb h1 h2 hab hs.2 ht.1
    subst e
    have hh : x ∈ patch P a b d :=
      ⟨s,t,⟨hs.1,(hs.2.trans hx.2).le⟩,⟨(hx.1.trans ht.1).le,ht.2⟩,hs.2,ht.1,h1,h2⟩
    cases d
    · exact Or.inr hh
    · exact Or.inl hh
  have dis : Disjoint (patch P a b true) (patch P a b false) :=
    disjoint_left.mpr fun _ hx hy => Bool.noConfusion (patch_unique emb hx hy)
  obtain ⟨d, hd⟩ : ∃ d, K ⊆ patch P a b d := by
    rcases isPreconnected_Ioo.subset_or_subset (patch_open P a b true)
        (patch_open P a b false) dis cover with hp|hp
    · exact ⟨true,hp⟩
    · exact ⟨false,hp⟩
  refine ⟨d,?_⟩
  intro s t hs ht hst e he
  obtain ⟨r,hr,hq⟩ := exists_between hst
  exact patch_unique emb (d := e) ⟨s,t,hs,ht,hr,hq,he.cut hr hq⟩
    (hd ⟨hs.1.trans_lt hr,hq.trans_le ht.2⟩)

lemma Aligned.rev (h : Aligned P d a b) : Aligned P (!d) b a := by
  intro s t hs ht hst e he
  have hf := he.rev
  rw [← pt_flip a b,← pt_flip a b s] at hf
  have w := h (s := 1-t) (t := 1-s)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith) hf
  rw [← w,Bool.not_not]

lemma Aligned.first (h : Aligned P d a b) (hc : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b) :
    ∃ t ∈ K, Arc P d a (pt a b t) := by
  obtain ⟨t,ht,e,he⟩ := right_arc hc hab ⟨le_rfl,zero_lt_one⟩
  obtain rfl := h j0 ⟨ht.1.le,ht.2⟩ ht.1 he
  obtain ⟨u,hu,hq⟩ := exists_between ht.1
  have hw := (he.cut hu hq).1
  rw [pt_zero] at hw
  exact ⟨u,⟨hu,hq.trans_le ht.2⟩,hw⟩

lemma Aligned.follows_iff (h : Aligned P d a b) (hc : segment ℝ a b ⊆ P.carrier)
    (hab : a ≠ b) : follows P a b ↔ d = true := by
  constructor
  · rintro ⟨i,s,t,u,v,hs,hst,ht,hu,huv,hv,he,hf⟩
    exact (h ⟨hu.le,(huv.trans hv).le⟩ ⟨(hu.trans huv).le,hv.le⟩ huv
      (e := true) ⟨i,s,t,⟨hs,hst.le.trans ht⟩,⟨hs.trans hst.le,ht⟩,hst,he,hf⟩).symm
  rintro rfl
  obtain ⟨t,ht,he⟩ := h.first hc hab
  obtain ⟨s,hs,hst⟩ := exists_between ht.1
  have he' : Arc P true (pt a b 0) (pt a b t) := by rw [pt_zero]; exact he
  obtain ⟨i,u,v,hu,hv,hlt,h1,h2⟩ := (he'.cut hs hst).2
  exact ⟨i,u,v,s,t,hu.1,hlt,hv.2,hs,hst,ht.2,h1,h2⟩

end Orient

section Wires

/-! A wire is one straight edge before and after the deformation.
A mark records a parameter and the height of the other strand at that double point. -/

structure Node where
  src : Space
  dst : Space

structure Wire where
  a : Node
  b : Node
  marks : Set (ℝ × ℝ)

def Wire.src (e : Wire) := pt e.a.src e.b.src
def Wire.dst (e : Wire) := pt e.a.dst e.b.dst
def Wire.vec (e : Wire) := e.b.dst - e.a.dst
def Wire.hit (e : Wire) (s : ℝ) := ∃ z, (s,z) ∈ e.marks
def Wire.trace (e : Wire) := segment ℝ e.a.src e.b.src
def traceSet (E : Set Wire) := ⋃ e ∈ E, e.trace

def EndPt (s : ℝ) : Prop := s = 0 ∨ s = 1
def Wire.stop (e : Wire) (s : ℝ) := EndPt s ∨ e.hit s

def Cross (e f : Wire) (s t : ℝ) : Prop :=
  (s,(f.dst t) 2) ∈ e.marks ∧ (t,(e.dst s) 2) ∈ f.marks ∧
  e.dst s 2 ≠ f.dst t 2 ∧ planarDet e.vec f.vec ≠ 0

def PairOk (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) →
    (e = f ∧ s = t) ∨
    (EndPt s ∧ EndPt t ∧ e.dst s = f.dst t) ∨ Cross e f s t

def SelfOk (e : Wire) : Prop :=
  (∀ s z, (s,z) ∈ e.marks → s ∈ K) ∧
  (∀ s z w, (s,z) ∈ e.marks → (s,w) ∈ e.marks → z = w) ∧
  (e.a.dst 0 ≠ e.b.dst 0 ∨ e.a.dst 1 ≠ e.b.dst 1)

def Marked (E : Set Wire) : Prop :=
  ∀ e ∈ E, ∀ t, e.hit t → ∃ f ∈ E, ∃ u ∈ J,
    projectsTogether (e.dst t) (f.dst u) ∧ e.dst t 2 ≠ f.dst u 2

structure Drawing (E : Set Wire) : Prop where
  fin : E.Finite
  one : ∀ e ∈ E, SelfOk e
  two : ∀ e ∈ E, ∀ f ∈ E, PairOk e f
  real : Marked E

def Lifts (H : Space ≃ₜ Space) (E : Set Wire) :=
  ∀ e ∈ E, ∀ t ∈ J, H (e.src t) = e.dst t

def Moves (H : unitInterval → (Space ≃ₜ Space)) : Prop :=
  Continuous (fun tx : unitInterval × Space => H tx.1 tx.2) ∧
  Continuous (fun tx : unitInterval × Space => (H tx.1).symm tx.2) ∧
  ∀ x, H 0 x = x

variable {n : ℕ} {P : PolygonalLink n} {e f : Wire} {E : Set Wire} {s t u : ℝ}
  {d d' : Bool} {H : Space ≃ₜ Space}

lemma Wire.trace_eq (e : Wire) : e.trace = e.src '' J := seg _ _
lemma Wire.zero_src (e : Wire) : e.src 0 = e.a.src := pt_zero _ _
lemma Wire.one_src (e : Wire) : e.src 1 = e.b.src := pt_one _ _
lemma Wire.zero_dst (e : Wire) : e.dst 0 = e.a.dst := pt_zero _ _
lemma Wire.one_dst (e : Wire) : e.dst 1 = e.b.dst := pt_one _ _

lemma rev_proj {a b : Space} (h : projectsTogether a b) : projectsTogether b a :=
  ⟨h.1.symm,h.2.symm⟩

lemma rev_det (a b : Space) : planarDet a b = -planarDet b a := by
  unfold planarDet
  ring

lemma PairOk.rev (h : PairOk e f) : PairOk f e := by
  intro s hs t ht hp
  rcases h t ht s hs (rev_proj hp) with ⟨rfl,rfl⟩|⟨ht',hs',he⟩|⟨a,b,c,k⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨hs',ht',he.symm⟩)
  exact Or.inr (Or.inr ⟨b,a,c.symm,by rw [rev_det]; exact neg_ne_zero.mpr k⟩)

lemma SelfOk.ne (h : SelfOk e) : e.a.dst ≠ e.b.dst := by
  intro he
  rcases h.2.2 with hn|hn <;> exact hn (by rw [he])

lemma SelfOk.hit (h : SelfOk e) (ht : e.hit t) : t ∈ K := by
  obtain ⟨z,hz⟩ := ht
  exact h.1 _ z hz

lemma SelfOk.stop (h : SelfOk e) (hs : e.stop t) : t ∈ J := by
  rcases hs with (rfl|rfl)|hm
  · exact j0
  · exact j1
  exact Ioo_subset_Icc_self (h.hit hm)

lemma PairOk.eq (h : PairOk e f) (hs : s ∈ J) (ht : t ∈ J) (he : e.dst s = f.dst t) :
    (e = f ∧ s = t) ∨ (EndPt s ∧ EndPt t) := by
  rcases h s hs t ht (by rw [he]; exact ⟨rfl,rfl⟩) with h1|h2|h3
  · exact Or.inl h1
  · exact Or.inr ⟨h2.1,h2.2.1⟩
  · exact False.elim (h3.2.2.1 (congrFun he 2))

lemma PairOk.cross (h : PairOk e f) (hs : s ∈ J) (ht : t ∈ J)
    (hp : projectsTogether (e.dst s) (f.dst t)) (hne : e.dst s ≠ f.dst t) :
    Cross e f s t := by
  rcases h s hs t ht hp with ⟨rfl,rfl⟩|h2|h3
  · exact False.elim (hne rfl)
  · exact False.elim (hne h2.2.2)
  · exact h3

lemma not_end (h : t ∈ K) : ¬ EndPt t := by
  rintro (rfl|rfl)
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

lemma Lifts.src_ne (Hok : Lifts H E) (hw : Drawing E) (he : e ∈ E) : e.a.src ≠ e.b.src := by
  intro hh
  apply (hw.one e he).ne
  rw [← e.zero_dst,← e.one_dst,← Hok e he 0 j0,← Hok e he 1 j1,e.zero_src,e.one_src,hh]

lemma Lifts.meet (Hok : Lifts H E) (hw : Drawing E) (he : e ∈ E) (hf : f ∈ E)
    (hs : s ∈ K) (ht : t ∈ J) (hp : e.src s = f.src t) : e = f ∧ s = t := by
  have hs' := Ioo_subset_Icc_self hs
  exact ((hw.two e he f hf).eq hs' ht (by rw [← Hok e he s hs',← Hok f hf t ht,hp])).resolve_right
    (fun hw' => not_end hs hw'.1)

lemma in_trace (he : e ∈ E) : e.trace ⊆ traceSet E :=
  subset_iUnion₂_of_subset e he (Subset.refl _)

lemma traceSet_iff {x : Space} :
    x ∈ traceSet E ↔ ∃ e ∈ E, ∃ s ∈ J, e.src s = x := by
  simp only [traceSet,mem_iUnion₂,Wire.trace_eq,mem_image,exists_prop]

def flipT (d : Bool) (t : ℝ) := if d then t else 1-t

@[simp] lemma flipT_true (t : ℝ) : flipT true t = t := rfl
@[simp] lemma flipT_false (t : ℝ) : flipT false t = 1-t := rfl
@[simp] lemma flipT_flip (d : Bool) (t : ℝ) : flipT d (flipT d t) = t := by
  cases d <;> simp
lemma flipT_J (d : Bool) (ht : t ∈ J) : flipT d t ∈ J := by
  cases d
  · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ht
lemma flipT_K (d : Bool) (ht : t ∈ K) : flipT d t ∈ K := by
  cases d
  · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  exact ht

def pick {α : Type} (x y : α) (d : Bool) : α := if d then x else y

def Wire.fromN (e : Wire) (d : Bool) := pick e.a e.b d
def Wire.toN (e : Wire) (d : Bool) := e.fromN (!d)

lemma Wire.pt_src (e : Wire) (d : Bool) (s : ℝ) :
    pt (e.fromN d).src (e.toN d).src s = e.src (flipT d s) := by
  cases d
  · exact (pt_flip _ _ _).symm
  rfl

lemma Wire.pt_dst (e : Wire) (d : Bool) (s : ℝ) :
    pt (e.fromN d).dst (e.toN d).dst s = e.dst (flipT d s) := by
  cases d
  · exact (pt_flip _ _ _).symm
  rfl

lemma Wire.start_trace (e : Wire) (d : Bool) : (e.fromN d).src ∈ e.trace := by
  cases d
  · exact right_mem_segment ℝ _ _
  exact left_mem_segment ℝ _ _

lemma Wire.rev_trace (e : Wire) (d : Bool) :
    segment ℝ (e.fromN d).src (e.toN d).src = e.trace := by
  cases d
  · exact segment_symm _ _ _
  rfl

lemma Wire.align (h : Aligned P d e.a.src e.b.src) :
    Aligned P true (e.fromN d).src (e.toN d).src := by
  cases d
  · exact h.rev
  exact h

lemma Wire.aligned_to (h : Aligned P d e.a.src e.b.src) :
    Aligned P false (e.fromN (!d)).src (e.toN (!d)).src := by
  cases d
  · exact h
  exact h.rev

lemma Wire.tip_ne (h : e.a.src ≠ e.b.src) (d : Bool) :
    (e.fromN d).src ≠ (e.toN d).src := by
  cases d
  · exact h.symm
  exact h

lemma Lifts.tip (Hok : Lifts H E) (he : e ∈ E) (d : Bool) :
    H (e.fromN d).src = (e.fromN d).dst := by
  have h := Hok e he _ (flipT_J d j0)
  rwa [← e.pt_src,← e.pt_dst,pt_zero,pt_zero] at h

end Wires

section Frames

/-! Enumerating directed edges. A polygon presenting the same set can have
additional vertices, even at points that become crossings after the move. -/

structure Frame {n : ℕ} (P : PolygonalLink n) (E : Set Wire) (H : Space ≃ₜ Space) where
  emb : P.embedded
  cover : P.carrier = traceSet E
  draw : Drawing E
  lift : Lifts H E
  dir : Wire → Bool
  aligned : ∀ e ∈ E, Aligned P (dir e) e.a.src e.b.src

variable {n : ℕ} {P : PolygonalLink n} {e f : Wire} {E : Set Wire}
  {H : Space ≃ₜ Space} {d d' : Bool} {s t : ℝ}

lemma frame_exists (emb : P.embedded) (cover : P.carrier = traceSet E)
    (draw : Drawing E) (lift : Lifts H E) : Nonempty (Frame P E H) := by
  classical
  have hex : ∀ e : Wire, ∃ d, e ∈ E → Aligned P d e.a.src e.b.src := by
    intro w
    by_cases hw : w ∈ E
    · obtain ⟨d,hd⟩ := aligned_exists emb (a := w.a.src) (b := w.b.src) (by rw [cover]; exact in_trace hw)
        (lift.src_ne draw hw)
      exact ⟨d,fun _ => hd⟩
    exact ⟨false,fun h => (hw h).elim⟩
  choose dir hd using hex
  exact ⟨emb,cover,draw,lift,dir,hd⟩

lemma Arc.ne (emb : P.embedded) {a b : Space} (h : Arc P true a b) : a ≠ b := by
  rintro rfl
  exact Bool.noConfusion (show true = false from Arc.unique emb h h.rev)

namespace Frame
variable (F : Frame P E H)

lemma sub (he : e ∈ E) (F : Frame P E H) : e.trace ⊆ P.carrier := by
  rw [F.cover]
  exact in_trace he

lemma tip_arc (he : e ∈ E) (d : Bool) :
    ∃ t ∈ K, Arc P (decide (F.dir e = d)) (e.fromN d).src (e.src (flipT d t)) := by
  have ha : Aligned P (decide (F.dir e = d)) (e.fromN d).src (e.toN d).src := by
    by_cases h : F.dir e = d
    · subst d
      rw [decide_eq_true_eq.mpr rfl]
      exact Wire.align (F.aligned e he)
    have heq : d = !(F.dir e) := by
      cases hd : F.dir e <;> cases d <;> simp_all
    rw [decide_eq_false h,heq]
    exact Wire.aligned_to (F.aligned e he)
  obtain ⟨t,ht,hArc⟩ := ha.first (by rw [Wire.rev_trace]; exact F.sub he)
    (Wire.tip_ne (F.lift.src_ne F.draw he) d)
  exact ⟨t,ht,by rwa [← Wire.pt_src]⟩

lemma diff_tips (he : e ∈ E) (hf : f ∈ E) (hh : (e.fromN d).src = (f.fromN d').src)
    (hd : decide (F.dir e = d) = decide (F.dir f = d')) : e = f := by
  obtain ⟨t,ht,ht'⟩ := F.tip_arc he d
  obtain ⟨u,hu,hu'⟩ := F.tip_arc hf d'
  rw [hd,hh] at ht'
  obtain ⟨r,hr,q,hq,heq⟩ := Arc.common F.emb ht' hu'
  rw [← hh,← e.pt_src] at heq
  have simple : ∀ (w : Wire) (b : Bool) (p v : ℝ),
      pt (w.fromN b).src (pt (w.fromN b).src (w.toN b).src p) v = w.src (flipT b (v*p)) := by
    intro w b p v
    have hp := pt_nested (w.fromN b).src (w.toN b).src 0 p v
    rwa [pt_zero,mul_zero,zero_add,w.pt_src b (v*p)] at hp
  rw [simple e d,hh,← f.pt_src,simple f d'] at heq
  have hk : ∀ {a b : ℝ}, a ∈ K → b ∈ K → a*b ∈ K :=
    fun h g => ⟨mul_pos h.1 g.1,mul_lt_one_of_nonneg_of_lt_one_left h.1.le h.2 g.2.le⟩
  exact (F.lift.meet F.draw he hf (flipT_K d (hk hr ht))
    (Ioo_subset_Icc_self (flipT_K d' (hk hq hu))) heq).1

lemma start_inj (F : Frame P E H) :
    Injective (fun w : E => (w.val.fromN (F.dir w.val)).src) := by
  intro e f hh
  exact Subtype.ext (F.diff_tips e.property f.property hh (by simp))

lemma end_inj (F : Frame P E H) :
    Injective (fun w : E => (w.val.toN (F.dir w.val)).src) := by
  intro e f hh
  exact Subtype.ext (F.diff_tips e.property f.property (d := !F.dir e) (d' := !F.dir f)
    hh (by simp))

lemma next_exists (F : Frame P E H) (w : E) :
    ∃ f : E, (w.val.toN (F.dir w)).src = (f.val.fromN (F.dir f)).src := by
  let x := (w.val.toN (F.dir w)).src
  obtain ⟨⟨i,v⟩,hv⟩ := F.sub w.property (w.val.start_trace (!F.dir w))
  change P.point i v = x at hv
  let : Finite E := F.draw.fin
  obtain ⟨f,hf,t,ht,ht'⟩ := finite_right (fun f : E => f.val.trace)
    (fun _ => seg_closed _ _) (f := P.point i) (pt_cont _ _) v.property.2 (by
      intro r hr
      have hc := pin_carrier P i (t := r) ⟨v.property.1.trans hr.1.le,hr.2⟩
      rw [F.cover,traceSet] at hc
      obtain ⟨g,hg,hw⟩ := mem_iUnion₂.mp hc
      exact ⟨⟨g,hg⟩,hw⟩)
  change P.point i v ∈ f.val.trace at hf
  change P.point i t ∈ f.val.trace at ht'
  rw [← Wire.rev_trace f.val (F.dir f),seg] at hf ht'
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨u,hu,hu'⟩ := ht'
  have hA : Arc P true (pt (f.val.fromN (F.dir f)).src (f.val.toN (F.dir f)).src s)
      (pt (f.val.fromN (F.dir f)).src (f.val.toN (F.dir f)).src u) :=
    ⟨i,v,t,⟨v.property.1,v.property.2.le⟩,⟨v.property.1.trans ht.1.le,ht.2⟩,ht.1,hs'.symm,hu'.symm⟩
  have hsu : s < u := by
    rcases lt_trichotomy s u with h|rfl|h
    · exact h
    · exact (Arc.ne F.emb hA rfl).elim
    exact False.elim (Bool.noConfusion ((Wire.align (F.aligned _ f.property)) hu hs h hA.rev))
  have hs0 : s = 0 := by
    by_contra hn
    have hw := w.val.pt_src (F.dir w) 1
    rw [pt_one] at hw
    rw [Wire.pt_src,hv] at hs'
    have hsame := F.lift.meet F.draw f.property w.property
      (flipT_K (F.dir f) ⟨lt_of_le_of_ne hs.1 (Ne.symm hn),hsu.trans_le hu.2⟩)
      (flipT_J (F.dir w) j1) (hs'.trans hw)
    have hm := flipT_K (F.dir f) (t := s) ⟨lt_of_le_of_ne hs.1 (Ne.symm hn),hsu.trans_le hu.2⟩
    rw [hsame.2] at hm
    exact not_end hm (by cases F.dir w <;> simp [EndPt])
  rw [hs0, pt_zero,hv] at hs'
  exact ⟨f,hs'.symm⟩

end Frame

end Frames

section Tour

variable {n v : ℕ} {P : PolygonalLink n} {E : Set Wire} {H : Space ≃ₜ Space} {F : Frame P E H}

structure Tour (F : Frame P E H) (v : ℕ) where
  idx : Fin v ≃ E
  succ : Equiv.Perm (Fin v)
  chain : ∀ i, (((idx i).val).toN (F.dir (idx i))).src =
    (((idx (succ i)).val).fromN (F.dir (idx (succ i)))).src

lemma tour_exists (F : Frame P E H) : ∃ v, Nonempty (Tour F v) := by
  classical
  let _ := F.draw.fin.fintype
  let v := Fintype.card E
  let A : Fin v ≃ E := (Fintype.equivFin E).symm
  choose g hg using F.next_exists
  have hi : Injective g := by
    intro u w h
    apply F.end_inj
    exact (hg u).trans (by rw [h]; exact (hg w).symm)
  let σ := Equiv.ofBijective g ⟨hi,hi.surjective_of_finite (Equiv.refl _)⟩
  refine ⟨v,⟨A,(A.trans σ).trans A.symm,?_⟩⟩
  intro i
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact hg (A i)

namespace Tour

variable (T : Tour F v)

def wire (i : Fin v) := (T.idx i).val
def sign (i : Fin v) := F.dir (T.wire i)

lemma mem (i : Fin v) : T.wire i ∈ E := (T.idx i).property

lemma inj : Injective T.wire := fun _ _ h => T.idx.injective (Subtype.ext h)

lemma onto {e : Wire} (h : e ∈ E) : ∃ i, T.wire i = e := by
  obtain ⟨i,hi⟩ := T.idx.surjective ⟨e,h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def link : PolygonalLink v where
  vertex i := ((T.wire i).fromN (T.sign i)).dst
  next := T.succ

lemma join (i : Fin v) : T.link.vertex (T.link.next i) =
    ((T.wire i).toN (T.sign i)).dst := by
  change ((T.wire (T.succ i)).fromN (T.sign (T.succ i))).dst = ((T.wire i).fromN (!T.sign i)).dst
  rw [← F.lift.tip (T.mem _),← F.lift.tip (T.mem i)]
  exact congrArg H (T.chain i).symm

lemma point (i : Fin v) (t : ℝ) :
    T.link.point i t = (T.wire i).dst (flipT (T.sign i) t) := by
  rw [← Wire.pt_dst,PolygonalLink.point,T.join]
  rfl

lemma image_pt (i : Fin v) {t : ℝ} (ht : t ∈ J) :
    H (pt ((T.wire i).fromN (T.sign i)).src ((T.wire i).toN (T.sign i)).src t) =
      T.link.point i t := by
  rw [T.point,Wire.pt_src,F.lift _ (T.mem i) _ (flipT_J _ ht)]

lemma carrier : H '' P.carrier = T.link.carrier := by
  rw [F.cover]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨i,rfl⟩ := T.onto he
    rw [← Wire.rev_trace _ (T.sign i),seg] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    rw [T.image_pt _ ht]
    exact pin_carrier _ i ht
  rintro ⟨⟨i,t⟩,rfl⟩
  have hj : t.val ∈ J := ⟨t.property.1,t.property.2.le⟩
  refine ⟨_,in_trace (T.mem i) ?_,T.image_pt i hj⟩
  rw [← Wire.rev_trace _ (T.sign i),seg]
  exact ⟨t,hj,rfl⟩

lemma vertex_inj : Injective T.link.vertex := by
  intro i j he
  change ((T.wire i).fromN (T.sign i)).dst = ((T.wire j).fromN (T.sign j)).dst at he
  rw [← F.lift.tip (T.mem i),← F.lift.tip (T.mem j)] at he
  exact T.idx.injective (F.start_inj (H.injective he))

lemma positive (T : Tour F v) : 0 < v := by
  let i : Fin n := ⟨0,F.emb.1⟩
  have hh := pin_carrier P i j0
  rw [F.cover,traceSet_iff] at hh
  obtain ⟨e,he,_⟩ := hh
  obtain ⟨j,_⟩ := T.onto he
  exact j.pos

lemma embedded : T.link.embedded := by
  refine ⟨T.positive,?_⟩
  rintro ⟨i,⟨s,hs⟩⟩ ⟨j,⟨t,ht⟩⟩ he
  change T.link.point i s = T.link.point j t at he
  have he' := he
  rw [T.point,T.point] at he'
  rcases (F.draw.two _ (T.mem i) _ (T.mem j)).eq
      (flipT_J _ ⟨hs.1,hs.2.le⟩) (flipT_J _ ⟨ht.1,ht.2.le⟩) he' with ⟨h,k⟩ | ⟨h,k⟩
  · obtain rfl := T.inj h
    have : s = t := by simpa using congrArg (flipT (T.sign i)) k
    subst t
    rfl
  have h0 : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → ∀ d, EndPt (flipT d r) → r = 0 := by
    rintro r hr d hd
    by_contra hn
    exact not_end (flipT_K d ⟨lt_of_le_of_ne hr.1 (Ne.symm hn),hr.2⟩) hd
  obtain rfl := h0 hs _ h
  obtain rfl := h0 ht _ k
  rw [pzero,pzero] at he
  obtain rfl := T.vertex_inj he
  rfl

lemma oriented (T : Tour F v) {G : unitInterval → (Space ≃ₜ Space)}
    (hg : Moves G) (hh : G 1 = H) : OrientedIsotopic P T.link := by
  refine ⟨G,hg.1,hg.2.1,hg.2.2,?_,?_⟩
  · rw [hh]
    exact T.carrier
  intro i j s t u w hs hst ht hu hw h1 h2 _
  rw [hh,← T.image_pt j hu] at h1
  rw [hh,← T.image_pt j hw] at h2
  have ha : Arc P true
      (pt ((T.wire j).fromN (T.sign j)).src ((T.wire j).toN (T.sign j)).src u)
      (pt ((T.wire j).fromN (T.sign j)).src ((T.wire j).toN (T.sign j)).src w) :=
    ⟨i,s,t,⟨hs,hst.le.trans ht⟩,⟨hs.trans hst.le,ht⟩,hst,H.injective h1,H.injective h2⟩
  rcases lt_trichotomy u w with h|rfl|h
  · exact h
  · exact (ha.ne F.emb rfl).elim
  · exact False.elim (Bool.noConfusion (Wire.align (F.aligned _ (T.mem j)) hw hu h ha.rev))

end Tour

end Tour

section Projection

/-! Turning a regular projection into a Diagram. -/

variable {v : ℕ} {Q : PolygonalLink v} {p q r : Position v}

lemma space_eq {x y : Space} (hp : projectsTogether x y) (hz : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact hp.1
  · exact hp.2
  · exact hz

def Double (Q : PolygonalLink v) (p q : Position v) : Prop :=
  p ≠ q ∧ projectsTogether (Q.atPosition p) (Q.atPosition q)

lemma Double.rev (h : Double Q p q) : Double Q q p := ⟨h.1.symm,rev_proj h.2⟩

structure Regular (Q : PolygonalLink v) : Prop where
  emb : Q.embedded
  inner : ∀ {p q}, Double Q p q → 0 < p.2.val
  det : ∀ {p q}, Double Q p q →
    planarDet (Q.edgeVector p.1) (Q.edgeVector q.1) ≠ 0
  uniq : ∀ {p q r}, Double Q p q → Double Q p r → q = r

lemma param_unique {p' q' : Position v} (reg : Regular Q)
    (h : Double Q p q) (h' : Double Q p' q')
    (hp : p.1 = p'.1) (hq : q.1 = q'.1) : p = p' := by
  obtain ⟨i,⟨s,hs⟩⟩ := p
  obtain ⟨j,⟨t,ht⟩⟩ := q
  obtain ⟨i',⟨u,hu⟩⟩ := p'
  obtain ⟨j',⟨w,hw⟩⟩ := q'
  change i = i' at hp
  change j = j' at hq
  subst i' j'
  have hdet := reg.det h
  have h0 := h.2.1
  have h1 := h.2.2
  have h0' := h'.2.1
  have h1' := h'.2.2
  suffices s = u by subst u; rfl
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-u)*planarDet (Q.edgeVector i) (Q.edgeVector j) = 0
    from ?_)).resolve_right hdet
  simp only [PolygonalLink.atPosition,PolygonalLink.point,PolygonalLink.edgeVector,
    planarDet,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h0 h1 h0' h1' ⊢
  linear_combination (Q.vertex (Q.next j) 1 - Q.vertex j 1) * (h0 - h0') -
    (Q.vertex (Q.next j) 0 - Q.vertex j 0) * (h1 - h1')

def Above (Q : PolygonalLink v) := {z : Position v × Position v |
  Double Q z.1 z.2 ∧ Q.atPosition z.2 2 < Q.atPosition z.1 2}

lemma above_finite (reg : Regular Q) : Finite (Above Q) := by
  apply Finite.of_injective (fun z : Above Q => (z.val.1.1,z.val.2.1))
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext (param_unique reg x.property.1 y.property.1 h1 h2)
    (param_unique reg x.property.1.rev y.property.1.rev h2 h1))

def br (z : Above Q) (b : Bool) : Position v := if b then z.val.1 else z.val.2

lemma br_double (z : Above Q) (b : Bool) : Double Q (br z b) (br z (!b)) := by
  cases b
  · exact z.property.1.rev
  exact z.property.1

lemma br_inj (reg : Regular Q) {x y : Above Q} {a b : Bool} (he : br x a = br y b) :
    x = y ∧ a = b := by
  have h := br_double x a
  rw [he] at h
  have ht := reg.uniq h (br_double y b)
  have hx := x.property.2
  have hy := y.property.2
  cases a <;> cases b
  · exact ⟨Subtype.ext (Prod.ext ht he),rfl⟩
  · change x.val.2 = y.val.1 at he
    change x.val.1 = y.val.2 at ht
    rw [he,ht] at hx
    exact False.elim (hy.not_ge hx.le)
  · change x.val.1 = y.val.2 at he
    change x.val.2 = y.val.1 at ht
    rw [he,ht] at hx
    exact False.elim (hy.not_ge hx.le)
  · exact ⟨Subtype.ext (Prod.ext he ht),rfl⟩

lemma diagram_exists (reg : Regular Q) : ∃ c, ∃ D : Diagram v c, D.link = Q := by
  classical
  let : Finite (Above Q) := above_finite reg
  let _ := Fintype.ofFinite (Above Q)
  let m := Fintype.card (Above Q)
  let A : Fin m ≃ Above Q := (Fintype.equivFin _).symm
  refine ⟨m,⟨Q,reg.emb,fun i b => br (A i) b,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hw := br_inj reg (x := A i) (y := A j) (a := a) (b := b) he
    exact Prod.ext (A.injective hw.1) hw.2
  · exact fun i b => reg.inner (br_double (A i) b)
  · exact fun i => reg.det (A i).property.1
  · exact fun i => (A i).property.1.2
  · exact fun i => (A i).property.2
  · intro p q hn hp
    have h : Double Q p q := ⟨hn,hp⟩
    have hz : Q.atPosition p 2 ≠ Q.atPosition q 2 :=
      fun he => hn (reg.emb.2 (space_eq hp he))
    rcases lt_or_gt_of_ne hz with hh|hh
    · obtain ⟨i,hi⟩ := A.surjective ⟨(q,p),h.rev,hh⟩
      exact ⟨i,false,by rw [hi]; rfl,by rw [hi]; rfl⟩
    obtain ⟨i,hi⟩ := A.surjective ⟨(p,q),h,hh⟩
    exact ⟨i,true,by rw [hi]; rfl,by rw [hi]; rfl⟩

namespace Tour
variable {n : ℕ} {P : PolygonalLink n} {E : Set Wire} {H : Space ≃ₜ Space}
    {F : Frame P E H} (T : Tour F v)

def coord (p : Position v) := flipT (T.sign p.1) p.2.val

lemma coord_J (p : Position v) : T.coord p ∈ J :=
  flipT_J _ ⟨p.2.property.1,p.2.property.2.le⟩

lemma at_coord (p : Position v) : T.link.atPosition p = (T.wire p.1).dst (T.coord p) :=
  T.point _ _

lemma cross (h : Double T.link p q) : Cross (T.wire p.1) (T.wire q.1) (T.coord p) (T.coord q) := by
  apply (F.draw.two _ (T.mem p.1) _ (T.mem q.1)).cross (T.coord_J p) (T.coord_J q)
  · rw [← T.at_coord,← T.at_coord]
    exact h.2
  rw [← T.at_coord,← T.at_coord]
  exact T.embedded.2.ne h.1

lemma vector (i : Fin v) : T.link.edgeVector i =
    if T.sign i then (T.wire i).vec else -(T.wire i).vec := by
  rw [PolygonalLink.edgeVector,T.join]
  change ((T.wire i).toN (T.sign i)).dst - ((T.wire i).fromN (T.sign i)).dst = _
  cases T.sign i
  · exact (neg_sub _ _).symm
  rfl

lemma regular : Regular T.link where
  emb := T.embedded
  inner := by
    intro p q h
    have hh := (F.draw.one _ (T.mem p.1)).hit ⟨_,(T.cross h).1⟩
    have hb := flipT_K (T.sign p.1) hh
    rw [coord, flipT_flip] at hb
    exact hb.1
  det := by
    intro p q h
    have hh := (T.cross h).2.2.2
    rw [T.vector,T.vector]
    split <;> split <;> simp only [planarDet,Pi.neg_apply] at hh ⊢ <;>
      intro he <;> apply hh <;> linarith only [he]
  uniq := by
    intro p q r h h'
    have hz := (F.draw.one _ (T.mem p.1)).2.1 _ _ _ (T.cross h).1 (T.cross h').1
    rw [← T.at_coord,← T.at_coord] at hz
    exact T.embedded.2 (space_eq ⟨h.2.1.symm.trans h'.2.1,h.2.2.symm.trans h'.2.2⟩ hz)

end Tour

end Projection

section Colors

/-! Quotient classes as colors on rays. -/

variable {v m : ℕ} {Q : PolygonalLink v} {C : Type}

def MeetAt (Q : PolygonalLink v) (x : Space) : Prop :=
  ∃ y ∈ Q.carrier, projectsTogether x y ∧ x ≠ y

def Qstop (Q : PolygonalLink v) (i : Fin v) (s : ℝ) :=
  EndPt s ∨ MeetAt Q (Q.point i s)

structure Painted (Q : PolygonalLink v) (k : Space → Bool → C) : Prop where
  vertex : ∀ i b, k (Q.vertex i) b = k (Q.vertex i) true
  turn : ∀ x ∈ Q.carrier, ∀ y ∈ Q.carrier, projectsTogether x y → x ≠ y →
    ∀ b, k x b = k y (!b)
  run : ∀ i s t, s ∈ J → t ∈ J → s < t → Qstop Q i s → Qstop Q i t →
    (∀ r ∈ Ioo s t, ¬ MeetAt Q (Q.point i r)) → k (Q.point i s) true = k (Q.point i t) false
  full : ∀ c, ∃ i t, t ∈ J ∧ Qstop Q i t ∧ ∃ b, k (Q.point i t) b = c

namespace Rays

variable (D : Diagram v m)

def key : StateVertex v m → Bool → Space × Bool
  | .inl i, b => (D.link.vertex i,b)
  | .inr (i,o,f), _ => (D.link.atPosition (D.branch i o),f)

lemma vertex_distinct (i : Fin v) (j : Fin m) (o : Bool) :
    D.link.vertex i ≠ D.link.atPosition (D.branch j o) := by
  intro h
  have he := D.embedded.2 (a₁ := (i,⟨0,le_rfl,zero_lt_one⟩)) (a₂ := D.branch j o)
    ((pzero _ _).trans h)
  exact (D.interiorBranch j o).ne (congrArg (fun x : Position v => x.2.val) he)

lemma key_unique {x y : StateVertex v m} {b d : Bool} (he : key D x b = key D y d) :
    x = y := by
  have hp := congrArg Prod.fst he
  have hf := congrArg Prod.snd he
  rcases x with i|⟨i,o,f⟩ <;> rcases y with j|⟨j,p,g⟩
  · have ht := D.embedded.2 (a₁ := (i,⟨0,le_rfl,zero_lt_one⟩))
      (a₂ := (j,⟨0,le_rfl,zero_lt_one⟩)) ((pzero _ _).trans (hp.trans (pzero _ _).symm))
    exact congrArg Sum.inl (congrArg Prod.fst ht)
  · exact (vertex_distinct D i j p hp).elim
  · exact (vertex_distinct D j i o hp.symm).elim
  have hh : (i,o) = (j,p) := D.distinctBranches
    (a₁ := (i,o)) (a₂ := (j,p)) (D.embedded.2 hp)
  change f = g at hf
  cases hh
  subst g
  rfl

def color (x : Space) (b : Bool) : Quot D.seifertAdj := by
  classical
  exact Quot.mk _ (if h : ∃ a, ∃ d, key D a d = (x,b) then h.choose
    else .inl ⟨0,D.embedded.1⟩)

lemma read_key (a : StateVertex v m) (b : Bool) :
    color D (key D a b).1 (key D a b).2 = Quot.mk D.seifertAdj a := by
  have h : ∃ z, ∃ d, key D z d = key D a b := ⟨a,b,rfl⟩
  unfold color
  rw [Prod.mk.eta, dif_pos h]
  obtain ⟨d,hd⟩ := h.choose_spec
  rw [key_unique D hd]

lemma vcol (i : Fin v) (b : Bool) :
    color D (D.link.vertex i) b = Quot.mk D.seifertAdj (.inl i) := read_key D (.inl i) b

lemma ccol (i : Fin m) (o b : Bool) : color D (D.link.atPosition (D.branch i o)) b =
    Quot.mk D.seifertAdj (.inr (i,o,b)) := read_key D (.inr (i,o,b)) true

lemma switch (x : Space) (hx : x ∈ D.link.carrier) (y : Space) (hy : y ∈ D.link.carrier)
    (hp : projectsTogether x y) (hne : x ≠ y) (b : Bool) :
    color D x b = color D y (!b) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  obtain ⟨i,o,rfl,rfl⟩ := D.allDoublePoints p q (ne_of_apply_ne D.link.atPosition hne) hp
  rw [ccol,ccol]
  cases o
  · symm
    exact Quot.sound (Or.inr ⟨i,!b,rfl,by simp⟩)
  exact Quot.sound (Or.inr ⟨i,b,rfl,rfl⟩)

lemma crossing (i : Fin m) (o : Bool) :
    MeetAt D.link (D.link.atPosition (D.branch i o)) := by
  refine ⟨_,⟨D.branch i (!o),rfl⟩,?_,?_⟩
  · cases o
    · exact rev_proj (D.doublePoint i)
    exact D.doublePoint i
  intro he
  have h : (i,o) = (i,!o) :=
    D.distinctBranches (a₁ := (i,o)) (a₂ := (i,!o)) (D.embedded.2 he)
  cases o <;> simp at h

lemma endpoint (i : Fin v) (t : ℝ) (b : Bool) (ht : t ∈ J)
    (h : Qstop D.link i t) (hb : if b then t < 1 else 0 < t) :
    ∃ z, D.isEndpoint i b t z ∧ color D (D.link.point i t) b = Quot.mk D.seifertAdj z := by
  rcases h with (rfl|rfl)|⟨y,⟨q,rfl⟩,hp,hne⟩
  · cases b
    · exact (lt_irrefl (0 : ℝ) hb).elim
    exact ⟨.inl i,⟨rfl,rfl⟩,by rw [pzero,vcol]⟩
  · cases b
    · exact ⟨.inl (D.link.next i),⟨rfl,rfl⟩,by rw [pone,vcol]⟩
    exact (lt_irrefl (1 : ℝ) hb).elim
  rcases ht.2.eq_or_lt with rfl|hlt
  · rw [pone] at hp hne
    let p : Position v := (D.link.next i,⟨0,le_rfl,zero_lt_one⟩)
    have he : D.link.atPosition p = D.link.vertex (D.link.next i) := pzero _ _
    rw [← he] at hp hne
    obtain ⟨j,o,hp',_⟩ := D.allDoublePoints p q (ne_of_apply_ne _ hne) hp
    exact ((D.interiorBranch j o).ne (congrArg (fun p : Position v => p.2.val) hp')).elim
  let p : Position v := (i,⟨t,ht.1,hlt⟩)
  obtain ⟨j,o,hp',_⟩ := D.allDoublePoints p q
    (ne_of_apply_ne D.link.atPosition (show D.link.atPosition p ≠ _ from hne)) hp
  refine ⟨.inr (j,o,b),⟨congrArg Prod.fst hp'.symm,congrArg (fun p : Position v => p.2.val) hp'.symm,rfl⟩,?_⟩
  change color D (D.link.atPosition p) b = _
  rw [hp',ccol]

lemma painted : Painted D.link (color D) where
  vertex i b := by rw [vcol,vcol]
  turn := switch D
  run := by
    intro i s t hs ht hst ha hb hgap
    obtain ⟨a,he,he'⟩ := endpoint D i s true hs ha (hst.trans_le ht.2)
    obtain ⟨b,hf,hf'⟩ := endpoint D i t false ht hb (hs.1.trans_lt hst)
    rw [he',hf']
    apply Quot.sound
    refine Or.inl ⟨i,s,t,hst,he,hf,?_⟩
    intro j o hij hw
    apply hgap _ hw
    rw [← hij]
    exact crossing D j o
  full := by
    intro c
    induction c using Quot.inductionOn with
    | _ a =>
      rcases a with i|⟨i,o,f⟩
      · exact ⟨i,0,j0,Or.inl (Or.inl rfl),true,by rw [pzero,vcol]⟩
      exact ⟨(D.branch i o).1,(D.branch i o).2,⟨(D.branch i o).2.property.1,
        (D.branch i o).2.property.2.le⟩,Or.inr (crossing D i o),f,ccol D i o f⟩

end Rays

end Colors

section Flow

variable {v n : ℕ} {P : PolygonalLink n} {E E' : Set Wire} {H : Space ≃ₜ Space}
  {F : Frame P E H} {C : Type} {e f : Wire} {s t : ℝ}

structure Ink (C : Type) where
  dir : Wire → Bool
  k : Space → Bool → C

def Ink.atN (A : Ink C) (x : Node) := A.k x.dst true

def Ink.seen (A : Ink C) (E : Set Wire) : Set C :=
  {c | ∃ e ∈ E, ∃ t, e.stop t ∧ ∃ b, A.k (e.dst t) b = c}

structure Flow (P : PolygonalLink n) (A : Ink C) (E : Set Wire) : Prop where
  along : ∀ e ∈ E, Aligned P (A.dir e) e.a.src e.b.src
  cord : ∀ e ∈ E, e.trace ⊆ P.carrier ∧ e.a.src ≠ e.b.src
  tip : ∀ e ∈ E, ∀ t, EndPt t → ∀ b, A.k (e.dst t) b = A.k (e.dst t) true
  turn : ∀ e ∈ E, ∀ f ∈ E, ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) →
    e.dst s 2 ≠ f.dst t 2 → ∀ b, A.k (e.dst s) b = A.k (f.dst t) (!b)
  run : ∀ e ∈ E, ∀ s t, e.stop s → e.stop t → s < t →
    (∀ r ∈ Ioo s t, ¬ e.hit r) → A.k (e.dst s) (A.dir e) = A.k (e.dst t) (!A.dir e)

lemma Flow.sub {A : Ink C} (h : Flow P A E) (hs : E' ⊆ E) : Flow P A E' where
  along e he := h.along e (hs he)
  cord e he := h.cord e (hs he)
  tip e he := h.tip e (hs he)
  turn e he f hf := h.turn e (hs he) f (hs hf)
  run e he := h.run e (hs he)

lemma flipEnd (d : Bool) (h : EndPt t) : EndPt (flipT d t) := by
  rcases h with rfl|rfl <;> cases d <;> simp [EndPt]

namespace Tour

variable (T : Tour F v)

lemma covers {x : Space} :
    x ∈ T.link.carrier ↔ ∃ e ∈ E, ∃ t ∈ J, e.dst t = x := by
  rw [← T.carrier,F.cover]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,t,ht,rfl⟩ := traceSet_iff.mp hy
    exact ⟨e,he,t,ht,(F.lift _ he _ ht).symm⟩
  rintro ⟨e,he,t,ht,rfl⟩
  exact ⟨_,traceSet_iff.mpr ⟨e,he,t,ht,rfl⟩,F.lift e he t ht⟩

lemma contains (he : e ∈ E) (hs : s ∈ J) (T : Tour F v) : e.dst s ∈ T.link.carrier :=
  T.covers.mpr ⟨e,he,s,hs,rfl⟩

lemma hit_iff (he : e ∈ E) (hs : s ∈ J) (T : Tour F v) :
    e.hit s ↔ MeetAt T.link (e.dst s) := by
  constructor
  · intro h
    obtain ⟨f,hf,t,ht,hp,hn⟩ := F.draw.real e he s h
    exact ⟨_,T.contains hf ht,hp,fun hh => hn (congrFun hh 2)⟩
  rintro ⟨x,hx,hp,hn⟩
  obtain ⟨f,hf,t,ht,rfl⟩ := T.covers.mp hx
  exact ⟨_,((F.draw.two e he f hf).cross hs ht hp hn).1⟩

lemma stop_iff (i : Fin v) (hs : s ∈ J) :
    Qstop T.link i s ↔ (T.wire i).stop (flipT (T.sign i) s) := by
  unfold Qstop Wire.stop
  rw [T.point,← T.hit_iff (T.mem i) (flipT_J (T.sign i) hs)]
  exact or_congr (Iff.intro (flipEnd _) fun h => by simpa using flipEnd (T.sign i) h) Iff.rfl

lemma flow {k : Space → Bool → C} (hp : Painted T.link k) : Flow P ⟨F.dir,k⟩ E where
  along := F.aligned
  cord e he := ⟨F.sub he,F.lift.src_ne F.draw he⟩
  tip := by
    intro e he t ht b
    obtain ⟨i,rfl⟩ := T.onto he
    let u := flipT (T.sign i) t
    have he' := T.point i u
    dsimp only [u] at he'
    rw [flipT_flip] at he'
    change k _ _ = k _ _
    rw [← he']
    rcases flipEnd (T.sign i) ht with h|h
    · rw [h,pzero]; exact hp.vertex _ _
    rw [h,pone]; exact hp.vertex _ _
  turn := by
    intro e he f hf s hs t ht h hn b
    exact hp.turn _ (T.contains he hs) _ (T.contains hf ht) h (fun heq => hn (congrFun heq 2)) b
  run := by
    intro e he s t hs ht hst hg
    obtain ⟨i,rfl⟩ := T.onto he
    have hj := (F.draw.one _ he).stop hs
    have hj' := (F.draw.one _ he).stop ht
    have aux : ∀ u w, u ∈ J → w ∈ J → u < w →
        (T.wire i).stop (flipT (T.sign i) u) → (T.wire i).stop (flipT (T.sign i) w) →
        (∀ r ∈ Ioo u w, ¬ (T.wire i).hit (flipT (T.sign i) r)) →
        k ((T.wire i).dst (flipT (T.sign i) u)) true =
        k ((T.wire i).dst (flipT (T.sign i) w)) false := by
      intro u w hu hw huw h1 h2 h3
      rw [← T.point,← T.point]
      apply hp.run i u w hu hw huw ((T.stop_iff _ hu).mpr h1) ((T.stop_iff _ hw).mpr h2)
      intro r hr
      rw [T.point,← T.hit_iff (T.mem i) (flipT_J _ ⟨hu.1.trans hr.1.le,hr.2.le.trans hw.2⟩)]
      exact h3 r hr
    change k _ (T.sign i) = k _ (!(T.sign i))
    cases hd : T.sign i
    · specialize aux (1-t) (1-s) (flipT_J false hj') (flipT_J false hj) (by linarith)
      simp only [hd,flipT_false,sub_sub_cancel] at aux
      exact (aux ht hs fun r hr => hg _ ⟨by linarith [hr.2],by linarith [hr.1]⟩).symm
    simp only [hd,flipT_true] at aux
    exact aux s t hj hj' hst hs ht hg

lemma all_seen {k : Space → Bool → C} (hp : Painted T.link k) :
    (Ink.mk F.dir k).seen E = univ := by
  apply eq_univ_of_forall
  intro c
  obtain ⟨i,t,ht,hs,b,hb⟩ := hp.full c
  rw [T.point] at hb
  exact ⟨T.wire i,T.mem i,_,(T.stop_iff i ht).mp hs,b,hb⟩

end Tour

theorem estimate (emb : P.embedded) (cover : P.carrier = traceSet E)
    (draw : Drawing E) {G : unitInterval → (Space ≃ₜ Space)}
    (mv : Moves G) (lift : Lifts (G 1) E) (b : ℕ)
    (bound : ∀ (C : Type) [Finite C] (A : Ink C), Flow P A E → A.seen E = univ →
      Nat.card C ≤ b) : braidIndex P ≤ b := by
  obtain ⟨F⟩ := frame_exists emb cover draw lift
  obtain ⟨v,⟨T⟩⟩ := tour_exists F
  obtain ⟨c,D,hd⟩ := diagram_exists T.regular
  have ho := T.oriented mv rfl
  rw [← hd] at ho
  apply le_trans (Nat.sInf_le (s := {k | ∃ (j l : ℕ) (M : Diagram j l),
    OrientedIsotopic P M.link ∧ M.seifertCircles = k})
      (m := D.seifertCircles) ⟨v,c,D,ho,rfl⟩)
  have hp := Rays.painted D
  rw [hd] at hp
  exact bound _ _ (T.flow hp) (T.all_seen hp)

end Flow

section Motion

/-! Simultaneous ambient motion. The first shear resets heights. The second
and third shears slide just the parts past height one on the chosen side. -/

/- An assignment on the projected segments descends to their compact
union if it agrees on each fiber. Tietze extension supplies a continuous
displacement on the whole coordinate plane. -/
lemma extend_fiber {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ × ℝ) (g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y, f x = f y → g x = g y) :
    ∃ k : C(ℝ × ℝ, ℝ), ∀ x, k (f x) = g x := by
  classical
  let F : X → range f := fun x => ⟨f x,mem_range_self x⟩
  have hc : Continuous F := hf.subtype_mk _
  have ho : Surjective F := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  have hQ := hc.isClosedMap.isQuotientMap hc ho
  choose j hj using ho
  have he : ∀ x, g (j (F x)) = g x := fun x => h _ _ (congrArg Subtype.val (hj (F x)))
  have hgj : Continuous (g ∘ j) := by
    rw [hQ.continuous_iff]
    have heq : (g ∘ j) ∘ F = g := funext he
    rwa [heq]
  obtain ⟨k,hk⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hf).isClosed ⟨_,hgj⟩
  refine ⟨k,fun x => ?_⟩
  exact (DFunLike.congr_fun hk (F x)).trans (he x)

variable {E : Set Wire}

def zPair (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.src s) (f.src t) →
    e.dst s 2 - e.src s 2 = f.dst t 2 - f.src t 2

def yPair (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, e.src s 0 = f.src t 0 → e.dst s 2 = f.dst t 2 →
    e.dst s 1 - e.src s 1 = f.dst t 1 - f.src t 1

def bump (z : ℝ) : ℝ := max 0 (z - 1)

def xOk (σ : ℝ) (e : Wire) := ∀ t ∈ J, e.dst t 0 = e.src t 0 + 6/5 * bump (σ * e.dst t 2)

structure Shearable (σ : ℝ) (E : Set Wire) : Prop where
  z : ∀ e ∈ E, ∀ f ∈ E, zPair e f
  y : ∀ e ∈ E, ∀ f ∈ E, yPair e f
  x : ∀ e ∈ E, xOk σ e

lemma cart_eta (x : Space) : cart (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

lemma cont_cart {X : Type} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous fun a => cart (x a) (y a) (z a) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

def liftZ (u : C(ℝ × ℝ, ℝ)) (t : ℝ) (x : Space) : Space :=
  cart (x 0) (x 1) (x 2 + t * u (x 0,x 1))
def liftY (v : C(ℝ × ℝ, ℝ)) (t : ℝ) (x : Space) : Space :=
  cart (x 0) (x 1 + t * v (x 0,x 2)) (x 2)
def liftX (σ t : ℝ) (x : Space) : Space :=
  cart (x 0 + t * (6/5 * bump (σ * x 2))) (x 1) (x 2)

lemma cart0 (x y z : ℝ) : cart x y z 0 = x := rfl
lemma cart1 (x y z : ℝ) : cart x y z 1 = y := rfl
lemma cart2 (x y z : ℝ) : cart x y z 2 = z := rfl

variable (u v : C(ℝ × ℝ, ℝ)) (σ : ℝ)

lemma liftZ_inv (t : ℝ) (x : Space) : liftZ u (-t) (liftZ u t x) = x := by
  simp only [liftZ,cart0,cart1,cart2,neg_mul,add_neg_cancel_right,cart_eta]

lemma liftY_inv (t : ℝ) (x : Space) : liftY v (-t) (liftY v t x) = x := by
  simp only [liftY,cart0,cart1,cart2,neg_mul,add_neg_cancel_right,cart_eta]

lemma liftX_inv (t : ℝ) (x : Space) : liftX σ (-t) (liftX σ t x) = x := by
  simp only [liftX,cart0,cart1,cart2,neg_mul,add_neg_cancel_right,cart_eta]

variable {X : Type} [TopologicalSpace X] {t : X → ℝ} {x : X → Space}

lemma liftZ_cont (ht : Continuous t) (hx : Continuous x) :
    Continuous fun i => liftZ u (t i) (x i) := by
  have h := continuous_pi_iff.mp hx
  exact cont_cart (h 0) (h 1)
    ((h 2).add (ht.mul (u.continuous.comp ((h 0).prodMk (h 1)))))

lemma liftY_cont (ht : Continuous t) (hx : Continuous x) :
    Continuous fun i => liftY v (t i) (x i) := by
  have h := continuous_pi_iff.mp hx
  exact cont_cart (h 0) ((h 1).add (ht.mul (v.continuous.comp ((h 0).prodMk (h 2))))) (h 2)

lemma liftX_cont (ht : Continuous t) (hx : Continuous x) :
    Continuous fun i => liftX σ (t i) (x i) := by
  have h := continuous_pi_iff.mp hx
  have hb : Continuous fun i => bump (σ * x i 2) :=
    continuous_const.max ((continuous_const.mul (h 2)).sub continuous_const)
  exact cont_cart ((h 0).add (ht.mul (continuous_const.mul hb))) (h 1) (h 2)

def motion (τ : unitInterval) : Space ≃ₜ Space where
  toFun p := liftX σ τ (liftY v τ (liftZ u τ p))
  invFun p := liftZ u (-τ.val) (liftY v (-τ.val) (liftX σ (-τ.val) p))
  left_inv p := by simp only [liftX_inv,liftY_inv,liftZ_inv]
  right_inv p := by
    have hz := liftZ_inv u (-τ.val)
    have hy := liftY_inv v (-τ.val)
    have hx := liftX_inv σ (-τ.val)
    simp only [neg_neg] at hx hy hz
    simp only [hz,hy,hx]
  continuous_toFun := liftX_cont σ continuous_const
    (liftY_cont v continuous_const (liftZ_cont u continuous_const continuous_id'))
  continuous_invFun := liftZ_cont u continuous_const
    (liftY_cont v continuous_const (liftX_cont σ continuous_const continuous_id'))

lemma motion_moves : Moves (motion u v σ) := by
  have ht : Continuous (fun x : unitInterval × Space => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨liftX_cont σ ht (liftY_cont v ht (liftZ_cont u ht continuous_snd)),
    liftZ_cont u ht.neg (liftY_cont v ht.neg (liftX_cont σ ht.neg continuous_snd)),?_⟩
  intro p
  change liftX σ 0 (liftY v 0 (liftZ u 0 p)) = p
  simp only [liftX,liftY,liftZ,zero_mul,add_zero,cart_eta]

lemma make_motion {σ : ℝ} (fin : E.Finite) (h : Shearable σ E) :
    ∃ G : unitInterval → (Space ≃ₜ Space), Moves G ∧ Lifts (G 1) E := by
  let : Finite E := fin
  let _ : TopologicalSpace E := ⊥
  let _ : DiscreteTopology E := ⟨rfl⟩
  let S : E × unitInterval → Space := fun p => p.1.val.src p.2
  let D : E × unitInterval → Space := fun p => p.1.val.dst p.2
  have hs : Continuous S := continuous_prod_of_discrete_left.mpr fun e =>
    (pt_cont e.val.a.src e.val.b.src).comp (continuous_subtype_val (p := fun x => x ∈ unitInterval))
  have hd : Continuous D := continuous_prod_of_discrete_left.mpr fun e =>
    (pt_cont e.val.a.dst e.val.b.dst).comp (continuous_subtype_val (p := fun x => x ∈ unitInterval))
  have a := continuous_pi_iff.mp hs
  have b := continuous_pi_iff.mp hd
  obtain ⟨z,hz⟩ := extend_fiber (fun p => (S p 0,S p 1)) (fun p => D p 2 - S p 2)
    ((a 0).prodMk (a 1)) ((b 2).sub (a 2)) (fun p q he =>
      h.z _ p.1.property _ q.1.property _ p.2.property _ q.2.property
        ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
  obtain ⟨y,hy⟩ := extend_fiber (fun p => (S p 0,D p 2)) (fun p => D p 1 - S p 1)
    ((a 0).prodMk (b 2)) ((b 1).sub (a 1)) (fun p q he =>
      h.y _ p.1.property _ q.1.property _ p.2.property _ q.2.property
        (congrArg Prod.fst he) (congrArg Prod.snd he))
  refine ⟨motion z y σ,motion_moves _ _ _,?_⟩
  intro e he r hr
  let p : E × unitInterval := (⟨e,he⟩,⟨r,hr⟩)
  change liftX σ 1 (liftY y 1 (liftZ z 1 (S p))) = D p
  have hx : D p 0 = S p 0 + 6/5*bump (σ * D p 2) := h.x _ he r hr
  simp only [liftZ,liftY,liftX,cart0,cart1,cart2,one_mul,hz,hy,add_sub_cancel,
    ← hx,cart_eta]

end Motion

section Pieces

/-! Assembly rules for finite pieces of a drawing. -/

variable {C : Type} {A : Ink C} {E B : Set Wire} {e f : Wire} {s t : ℝ}

def Match (e f : Wire) := PairOk e f ∧ zPair e f

structure Piece (E : Set Wire) : Prop where
  fin : E.Finite
  one : ∀ e ∈ E, SelfOk e
  both : ∀ e ∈ E, ∀ f ∈ E, Match e f
  real : Marked E

lemma Match.rev (h : Match e f) : Match f e :=
  ⟨h.1.rev, fun s hs t ht hp => (h.2 t ht s hs (rev_proj hp)).symm⟩

lemma Match.self (h : SelfOk e) (g : e.a.src 0 ≠ e.b.src 0 ∨ e.a.src 1 ≠ e.b.src 1) :
    Match e e := by
  have h0 : ∀ a b : Space, (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → ∀ x y,
      projectsTogether (pt a b x) (pt a b y) → x = y := by
    intro a b hn x y hp
    have aux : ∀ k : Fin 3, a k ≠ b k → pt a b x k = pt a b y k → x = y := by
      intro k hne he
      rw [pt_apply,pt_apply] at he
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (x-y)*(a k-b k) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hne)
    exact hn.elim (fun h1 => aux 0 h1 hp.1) (fun h1 => aux 1 h1 hp.2)
  refine ⟨fun x _ y _ hp => Or.inl ⟨rfl,h0 _ _ h.2.2 x y hp⟩,?_⟩
  intro x _ y _ hp
  rw [h0 _ _ g x y hp]

lemma Piece.draw (h : Piece E) : Drawing E :=
  ⟨h.fin,h.one,fun e he f hf => (h.both e he f hf).1,h.real⟩

lemma Piece.union (h : Piece E) (g : Piece B) (join : ∀ e ∈ E, ∀ f ∈ B, Match e f) :
    Piece (E ∪ B) where
  fin := h.fin.union g.fin
  one e he := he.elim (h.one e) (g.one e)
  both e he f hf := by
    rcases he with he|he <;> rcases hf with hf|hf
    · exact h.both e he f hf
    · exact join e he f hf
    · exact (join f hf e he).rev
    exact g.both e he f hf
  real := by
    rintro e (he|he) t ht
    · obtain ⟨f,hf,k⟩ := h.real e he t ht
      exact ⟨f,Or.inl hf,k⟩
    obtain ⟨f,hf,k⟩ := g.real e he t ht
    exact ⟨f,Or.inr hf,k⟩

lemma Piece.iUnion {ι : Type} [Finite ι] {S : ι → Set Wire}
    (h : ∀ i, Piece (S i)) (join : ∀ i j, i ≠ j → ∀ e ∈ S i, ∀ f ∈ S j, Match e f) :
    Piece (⋃ i, S i) where
  fin := finite_iUnion (fun i => (h i).fin)
  one e he := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact (h i).one e hi
  both e he f hf := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨j,hj⟩ := mem_iUnion.mp hf
    by_cases hh : i = j
    · subst j; exact (h i).both e hi f hj
    exact join i j hh e hi f hj
  real := by
    intro e he t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨f,hf,k⟩ := (h i).real e hi t ht
    exact ⟨f,mem_iUnion.mpr ⟨i,hf⟩,k⟩

lemma trace_union (E B : Set Wire) : traceSet (E ∪ B) = traceSet E ∪ traceSet B := by
  unfold traceSet
  exact biUnion_union _ _ _

lemma trace_iUnion {ι : Type} (S : ι → Set Wire) :
    traceSet (⋃ i, S i) = ⋃ i, traceSet (S i) := by
  ext x
  simp only [mem_iUnion,traceSet_iff]
  constructor
  · rintro ⟨e,⟨i,hi⟩,h⟩
    exact ⟨i,e,hi,h⟩
  rintro ⟨i,e,he,h⟩
  exact ⟨e,⟨i,he⟩,h⟩

structure Traffic (A : Ink C) (E : Set Wire) : Prop where
  step : ∀ e ∈ E, ∀ f ∈ E, e.b = f.a → A.dir e = A.dir f
  tip : ∀ e ∈ E, ∀ t, EndPt t → ∀ b, A.k (e.dst t) b = A.k (e.dst t) true
  turn : ∀ e ∈ E, ∀ f ∈ E, ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) →
    e.dst s 2 ≠ f.dst t 2 → ∀ b, A.k (e.dst s) b = A.k (f.dst t) (!b)
  run : ∀ e ∈ E, ∀ s t, e.stop s → e.stop t → s < t →
    (∀ r ∈ Ioo s t, ¬ e.hit r) → A.k (e.dst s) (A.dir e) = A.k (e.dst t) (!A.dir e)

lemma Traffic.sub (h : Traffic A E) (hs : B ⊆ E) : Traffic A B where
  step e he f hf := h.step e (hs he) f (hs hf)
  tip e he := h.tip e (hs he)
  turn e he f hf := h.turn e (hs he) f (hs hf)
  run e he := h.run e (hs he)

lemma Flow.traffic {n : ℕ} {P : PolygonalLink n} {H : Space ≃ₜ Space} (flow : Flow P A E)
    (emb : P.embedded) (cover : P.carrier = traceSet E) (draw : Drawing E) (lift : Lifts H E) :
    Traffic A E := by
  refine ⟨?_,flow.tip,flow.turn,flow.run⟩
  intro e he f hf heq
  let F : Frame P E H := ⟨emb,cover,draw,lift,A.dir,flow.along⟩
  by_contra hn
  have hh : decide (A.dir e = false) = decide (A.dir f = true) := by
    revert hn
    cases A.dir e <;> cases A.dir f <;> simp
  have := F.diff_tips he hf (d := false) (d' := true) (congrArg Node.src heq) hh
  exact hn (congrArg A.dir this)

lemma seen_union (A : Ink C) (E B : Set Wire) : A.seen (E ∪ B) = A.seen E ∪ A.seen B := by
  ext x
  constructor
  · rintro ⟨e,he,h⟩
    exact he.elim (fun h1 => Or.inl ⟨e,h1,h⟩) (fun h2 => Or.inr ⟨e,h2,h⟩)
  rintro (⟨e,he,h⟩|⟨e,he,h⟩)
  · exact ⟨e,Or.inl he,h⟩
  exact ⟨e,Or.inr he,h⟩

lemma seen_iUnion {ι : Type} (A : Ink C) (S : ι → Set Wire) :
    A.seen (⋃ i, S i) = ⋃ i, A.seen (S i) := by
  ext x
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i,e,hi,h⟩
  intro h
  obtain ⟨i,e,he,k⟩ := mem_iUnion.mp h
  exact ⟨e,mem_iUnion.mpr ⟨i,he⟩,k⟩

lemma Traffic.start (h : Traffic A E) (he : e ∈ E) (b : Bool) :
    A.k e.a.dst b = A.atN e.a := by
  simpa only [Wire.zero_dst,Ink.atN] using h.tip e he 0 (Or.inl rfl) b

lemma Traffic.finish (h : Traffic A E) (he : e ∈ E) (b : Bool) :
    A.k e.b.dst b = A.atN e.b := by
  simpa only [Wire.one_dst,Ink.atN] using h.tip e he 1 (Or.inr rfl) b

lemma Traffic.plain (h : Traffic A E) (he : e ∈ E) (hm : e.marks = ∅) :
    A.atN e.a = A.atN e.b := by
  have hh := h.run e he 0 1 (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) zero_lt_one
    (by simp [Wire.hit,hm])
  rwa [Wire.zero_dst,Wire.one_dst,h.start he,h.finish he] at hh

end Pieces

section Stretch

/-! Coordinates in a strip use downward integer levels. Affine changes of
coordinates transport marks, the projection test and the coloring rules. -/

structure Stretch where
  x : ℝ
  y : ℝ
  q : ℝ
  z : ℝ
  qne : q ≠ 0
  zne : z ≠ 0

namespace Stretch

variable (g : Stretch) {C : Type} {E : Set Wire} {e f : Wire} {s t : ℝ}

def place (p : Space) := cart (g.x + p 0) (g.y + g.q * p 1) (g.z * p 2)
def node (v : Node) : Node := ⟨g.place v.src,g.place v.dst⟩
def wire (e : Wire) : Wire := ⟨g.node e.a,g.node e.b,
  (fun p : ℝ × ℝ => (p.1,g.z*p.2)) '' e.marks⟩
def pack (E : Set Wire) := g.wire '' E
def pull (A : Ink C) : Ink C := ⟨A.dir ∘ g.wire,fun x => A.k (g.place x)⟩

lemma affine (a b : Space) (s : ℝ) :
    pt (g.place a) (g.place b) s = g.place (pt a b s) := by
  ext i
  fin_cases i <;> norm_num [pt_apply,place,cart] <;> ring

lemma src (e : Wire) (s : ℝ) : (g.wire e).src s = g.place (e.src s) := g.affine _ _ _
lemma dst (e : Wire) (s : ℝ) : (g.wire e).dst s = g.place (e.dst s) := g.affine _ _ _
lemma mem (he : e ∈ E) : g.wire e ∈ g.pack E := mem_image_of_mem _ he

lemma trace (E : Set Wire) : traceSet (g.pack E) = g.place '' traceSet E := by
  ext x
  rw [traceSet_iff]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,t,ht,rfl⟩
    exact ⟨_,traceSet_iff.mpr ⟨e,he,t,ht,rfl⟩,(g.src e t).symm⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨e,he,t,ht,rfl⟩ := traceSet_iff.mp hy
  exact ⟨_,g.mem he,t,ht,g.src e t⟩

lemma proj {p r : Space} :
    projectsTogether (g.place p) (g.place r) ↔ projectsTogether p r := by
  simp only [projectsTogether,place,cart0,cart1,add_right_inj,mul_right_inj' g.qne]

lemma mark {z : ℝ} (h : (s,z) ∈ e.marks) : (s,g.z*z) ∈ (g.wire e).marks :=
  ⟨(s,z),h,rfl⟩

lemma hit (e : Wire) (s : ℝ) : (g.wire e).hit s ↔ e.hit s := by
  constructor
  · rintro ⟨w,⟨⟨x,y⟩,h,he⟩⟩
    have e1 : x = s := congrArg Prod.fst he
    subst x
    exact ⟨y,h⟩
  rintro ⟨z,h⟩
  exact ⟨_,g.mark h⟩

lemma stop (e : Wire) (s : ℝ) : (g.wire e).stop s ↔ e.stop s :=
  or_congr Iff.rfl (g.hit e s)

lemma det (e f : Wire) : planarDet (g.wire e).vec (g.wire f).vec =
    g.q * planarDet e.vec f.vec := by
  simp only [planarDet,Wire.vec,wire,node,place,Pi.sub_apply,cart0,cart1]
  ring

lemma good (h : SelfOk e) : SelfOk (g.wire e) := by
  constructor
  · rintro s z ⟨⟨a,b⟩,ha,he⟩
    have : a = s := congrArg Prod.fst he
    subst s
    exact h.1 _ _ ha
  constructor
  · rintro s z w ⟨⟨a,b⟩,ha,he⟩ ⟨⟨c,d⟩,hc,hf⟩
    have : a = s := congrArg Prod.fst he
    have : c = s := congrArg Prod.fst hf
    subst a c
    have : b = d := h.2.1 _ _ _ ha hc
    subst d
    exact congrArg Prod.snd (he.symm.trans hf)
  change g.x + e.a.dst 0 ≠ g.x + e.b.dst 0 ∨
    g.y + g.q * e.a.dst 1 ≠ g.y + g.q * e.b.dst 1
  simpa only [ne_eq,add_right_inj,mul_right_inj' g.qne] using h.2.2

lemma pair (h : Match e f) : Match (g.wire e) (g.wire f) := by
  constructor
  · intro s hs t ht hp
    rw [g.dst,g.dst,g.proj] at hp
    rcases h.1 s hs t ht hp with ⟨rfl,rfl⟩|⟨a,b,c⟩|⟨a,b,c,d⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨a,b,by rw [g.dst,g.dst,c]⟩)
    refine Or.inr (Or.inr ?_)
    unfold Cross
    rw [g.dst,g.dst,g.det]
    exact ⟨g.mark a,g.mark b,fun he => c (mul_left_cancel₀ g.zne he),mul_ne_zero g.qne d⟩
  intro s hs t ht hp
  rw [g.src,g.src,g.proj] at hp
  simp only [g.src,g.dst,place,cart2,← mul_sub,h.2 _ hs _ ht hp]

lemma piece (h : Piece E) : Piece (g.pack E) where
  fin := h.fin.image _
  one := by
    rintro _ ⟨e,he,rfl⟩
    exact g.good (h.one e he)
  both := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact g.pair (h.both _ he _ hf)
  real := by
    rintro _ ⟨e,he,rfl⟩ s hs
    obtain ⟨f,hf,t,ht,hp,hn⟩ := h.real e he s ((g.hit e s).mp hs)
    refine ⟨_,g.mem hf,t,ht,?_⟩
    rw [g.dst,g.dst,g.proj]
    exact ⟨hp,fun hq => hn (mul_left_cancel₀ g.zne hq)⟩

lemma seen (A : Ink C) (E : Set Wire) : A.seen (g.pack E) = (g.pull A).seen E := by
  ext x
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,s,hs,b,hb⟩
    rw [g.dst] at hb
    exact ⟨e,he,s,(g.stop e s).mp hs,b,hb⟩
  rintro ⟨e,he,s,hs,b,hb⟩
  exact ⟨_,g.mem he,s,(g.stop e s).mpr hs,b,by rw [g.dst]; exact hb⟩

lemma atN (A : Ink C) (v : Node) : (g.pull A).atN v = A.atN (g.node v) := rfl

lemma traffic {A : Ink C} (h : Traffic A (g.pack E)) : Traffic (g.pull A) E where
  step e he f hf heq := h.step _ (g.mem he) _ (g.mem hf) (congrArg g.node heq)
  tip := by
    intro e he s hs b
    have hh := h.tip _ (g.mem he) s hs b
    rw [g.dst] at hh
    exact hh
  turn := by
    intro e he f hf s hs t ht hp hn b
    have hh := h.turn _ (g.mem he) _ (g.mem hf) s hs t ht
    rw [g.dst,g.dst,g.proj] at hh
    exact hh hp (fun hq => hn (mul_left_cancel₀ g.zne hq)) b
  run := by
    intro e he s t hs ht hst hg
    have hh := h.run _ (g.mem he) s t ((g.stop _ _).mpr hs) ((g.stop _ _).mpr ht) hst
      (fun r hr hhit => hg r hr ((g.hit _ _).mp hhit))
    rw [g.dst,g.dst] at hh
    exact hh

end Stretch

end Stretch

section Bands

/-! Separation at the ends of successive blocks. -/

def shift (k : ℝ) : Stretch := ⟨0,k,1,1,one_ne_zero,one_ne_zero⟩

lemma shift0 (k : ℝ) (p : Space) : (shift k).place p 0 = p 0 := zero_add _
lemma shift1 (k : ℝ) (p : Space) : (shift k).place p 1 = k + p 1 := by
  simp only [shift,Stretch.place,cart1,one_mul]
lemma shift2 (k : ℝ) (p : Space) : (shift k).place p 2 = p 2 := one_mul _

def Pin (a : ℝ) (p q : Space) : Prop := p = q ∧ p 2 = a*(2*p 0-1)

def Site (l r a b : ℝ) (p q : Space) : Prop :=
  p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc l r ∧
  (p 1 = l → Pin a p q) ∧ (p 1 = r → Pin b p q)

def Fence (l r a b : ℝ) (t : ℝ) (p q : Space) : Prop :=
  Site l r a b p q ∧ (p 1 = l ∨ p 1 = r → EndPt t)

def Band (l r a b : ℝ) (E : Set Wire) : Prop :=
  ∀ e ∈ E, ∀ t ∈ J,
    Fence l r a b t (e.src t) (e.dst t) ∧ Fence l r a b t (e.dst t) (e.src t)

def Bounded (L a b : ℝ) (e : Wire) : Prop :=
  (Site 0 L a b e.a.src e.a.dst ∧ Site 0 L a b e.a.dst e.a.src) ∧
  (Site 0 L a b e.b.src e.b.dst ∧ Site 0 L a b e.b.dst e.b.src) ∧
  e.a.src 1 ≠ e.b.src 1 ∧ e.a.dst 1 ≠ e.b.dst 1

variable {l r a b c t k x y L : ℝ} {p q u w : Space} {E B : Set Wire}

lemma mix_mem (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (ht : t ∈ J) :
    (1-t)*x + t*y ∈ Icc l r := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.2 ht.1]

lemma mix_inside (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hne : x ≠ y) (ht : t ∈ K) :
    (1-t)*x + t*y ∈ Ioo l r := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := strict_mix h ht
    exact ⟨hx.1.trans_lt hh.1,hh.2.trans_le hy.2⟩
  have hh := strict_mix h (u := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [sub_sub_cancel,add_comm] at hh
  exact ⟨hy.1.trans_lt hh.1,hh.2.trans_le hx.2⟩

lemma site_line (h : Site l r a b p q) (g : Site l r a b u w) (hn : p 1 ≠ u 1)
    (ht : t ∈ J) : Fence l r a b t (pt p u t) (pt q w t) := by
  rcases ht.1.eq_or_lt with he|h1
  · subst t
    rw [pt_zero,pt_zero]
    exact ⟨h, fun _ => Or.inl rfl⟩
  rcases ht.2.eq_or_lt with he|h2
  · subst t
    rw [pt_one,pt_one]
    exact ⟨g,fun _ => Or.inr rfl⟩
  have hi : pt p u t 1 ∈ Ioo l r := mix_inside h.2.1 g.2.1 hn ⟨h1,h2⟩
  exact ⟨⟨mix_mem h.1 g.1 ht,Ioo_subset_Icc_self hi,fun he => (hi.1.ne' he).elim,
    fun he => (hi.2.ne he).elim⟩,fun hx => (hx.elim hi.1.ne' hi.2.ne).elim⟩

lemma band_of (h : ∀ e ∈ E, Bounded L a b e) : Band 0 L a b E := by
  intro e he s hs
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,h1,h2⟩ := h e he
  exact ⟨site_line ha hc h1 hs,site_line hb hd h2 hs⟩

lemma Pin.slide (h : Pin a p q) (k : ℝ) : Pin a ((shift k).place p) ((shift k).place q) := by
  exact ⟨congrArg _ h.1,by rw [shift2,shift0,h.2]⟩

lemma Fence.slide (h : Fence 0 L a b t p q) (k : ℝ) :
    Fence k (k+L) a b t ((shift k).place p) ((shift k).place q) := by
  have hi : (shift k).place p 1 ∈ Icc k (k+L) := by
    rw [shift1]
    exact ⟨le_add_of_nonneg_right h.1.2.1.1,add_le_add_right h.1.2.1.2 _⟩
  have hl : (shift k).place p 1 = k → p 1 = 0 := by simp [shift1]
  have hr : (shift k).place p 1 = k+L → p 1 = L := by simp [shift1]
  exact ⟨⟨by rw [shift0]; exact h.1.1,hi,fun he => (h.1.2.2.1 (hl he)).slide k,
    fun he => (h.1.2.2.2 (hr he)).slide k⟩, fun he => h.2 (he.imp hl hr)⟩

lemma Band.slide (h : Band 0 L a b E) (k : ℝ) :
    Band k (k+L) a b ((shift k).pack E) := by
  rintro _ ⟨e,he,rfl⟩ t ht
  rw [Stretch.src,Stretch.dst]
  exact ⟨(h e he t ht).1.slide k,(h e he t ht).2.slide k⟩

lemma Fence.front (h : Fence 0 k a b t p q) (hL : 0 < L) (c : ℝ) :
    Fence 0 (k+L) a c t p q := by
  have hlt := lt_of_le_of_lt h.1.2.1.2 (lt_add_of_pos_right k hL)
  exact ⟨⟨h.1.1,⟨h.1.2.1.1,hlt.le⟩,h.1.2.2.1,fun he => (hlt.ne he).elim⟩,
    fun he => h.2 (Or.inl (he.resolve_right hlt.ne))⟩

lemma Fence.back (h : Fence k (k+L) b c t p q) (hk : 0 < k) (a : ℝ) :
    Fence 0 (k+L) a c t p q := by
  have hlt := hk.trans_le h.1.2.1.1
  exact ⟨⟨h.1.1,⟨hlt.le,h.1.2.1.2⟩,fun he => (hlt.ne' he).elim,h.1.2.2.2⟩,
    fun he => h.2 (Or.inr (he.resolve_left hlt.ne'))⟩

lemma Band.stack (h : Band 0 k a b E) (g : Band 0 L b c B) (hk : 0 < k) (hL : 0 < L) :
    Band 0 (k+L) a c (E ∪ (shift k).pack B) := by
  rintro e (he|he) t ht
  · exact ⟨(h _ he t ht).1.front hL c,(h _ he t ht).2.front hL c⟩
  exact ⟨(g.slide k _ he t ht).1.back hk a,(g.slide k _ he t ht).2.back hk a⟩

lemma Band.joint (h : Band 0 k a b E) (g : Band k r b c B) :
    ∀ e ∈ E, ∀ f ∈ B, Match e f := by
  intro e he f hf
  constructor
  · intro s hs t ht hp
    have he' := (h e he s hs).2
    have hf' := (g f hf t ht).2
    have h1 : e.dst s 1 = k := le_antisymm he'.1.2.1.2 (hp.2.symm ▸ hf'.1.2.1.1)
    have h2 := hp.2.symm.trans h1
    refine Or.inr (Or.inl ⟨he'.2 (Or.inr h1),hf'.2 (Or.inl h2),space_eq hp ?_⟩)
    rw [(he'.1.2.2.2 h1).2,(hf'.1.2.2.1 h2).2,hp.1]
  intro s hs t ht hp
  have he' := (h e he s hs).1
  have hf' := (g f hf t ht).1
  have h1 : e.src s 1 = k := le_antisymm he'.1.2.1.2 (hp.2.symm ▸ hf'.1.2.1.1)
  have h2 := hp.2.symm.trans h1
  rw [(he'.1.2.2.2 h1).1,(hf'.1.2.2.1 h2).1,sub_self,sub_self]

lemma Band.stack_piece (h : Band 0 k a b E) (g : Band 0 L b c B)
    (p1 : Piece E) (p2 : Piece B) : Piece (E ∪ (shift k).pack B) :=
  p1.union ((shift k).piece p2) (h.joint (g.slide k))

end Bands

section Travel

def Travel (e : Wire) : Prop := ∀ t ∈ J,
  e.dst t 0 = e.src t 0 + 6/5 * bump (e.dst t 2) ∧
  e.dst t 1 = e.src t 1 - 14/5 * bump (e.dst t 2)

def Still (e : Wire) : Prop := ∀ t ∈ J, e.src t = e.dst t ∧ e.dst t 2 ∈ Icc (-1 : ℝ) 1

def Moved (p : Node) : Prop :=
  p.dst 0 = p.src 0 + 6/5 * bump (p.dst 2) ∧
  p.dst 1 = p.src 1 - 14/5 * bump (p.dst 2)

def UniformLift (e : Wire) : Prop :=
  Moved e.a ∧ Moved e.b ∧ ((e.a.dst 2 ≤ 1 ∧ e.b.dst 2 ≤ 1) ∨ (1 ≤ e.a.dst 2 ∧ 1 ≤ e.b.dst 2))

variable {e : Wire} {x y t : ℝ} {E B : Set Wire}

lemma bump_low (h : x ≤ 1) : bump x = 0 := max_eq_left (sub_nonpos.mpr h)
lemma bump_high (h : 1 ≤ x) : bump x = x-1 := max_eq_right (sub_nonneg.mpr h)

lemma Still.travel (h : Still e) : Travel e := by
  intro r hr
  obtain ⟨hw,hz⟩ := h r hr
  rw [hw,bump_low hz.2]
  simp

lemma still_of (h1 : e.a.src = e.a.dst) (h2 : e.b.src = e.b.dst)
    (ha : e.a.dst 2 ∈ Icc (-1 : ℝ) 1) (hb : e.b.dst 2 ∈ Icc (-1 : ℝ) 1) : Still e := by
  intro r hr
  exact ⟨by rw [Wire.src,Wire.dst,h1,h2],mix_mem ha hb hr⟩

lemma UniformLift.travel (h : UniformLift e) : Travel e := by
  intro r hr
  have hz : bump (e.dst r 2) = (1-r)*bump (e.a.dst 2) + r*bump (e.b.dst 2) := by
    rcases h.2.2 with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hle : e.dst r 2 ≤ 1 := by
        rw [Wire.dst,pt_apply]
        linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2),
          mul_le_mul_of_nonneg_left hb hr.1]
      simp only [bump_low hle,bump_low ha,bump_low hb,mul_zero,add_zero]
    have hge : 1 ≤ e.dst r 2 := by
      rw [Wire.dst,pt_apply]
      linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2),
        mul_le_mul_of_nonneg_left hb hr.1]
    rw [bump_high hge,bump_high ha,bump_high hb,Wire.dst,pt_apply]
    ring
  rw [hz]
  simp only [Wire.dst,Wire.src,pt_apply,h.1.1,h.1.2,h.2.1.1,h.2.1.2]
  constructor <;> ring

lemma Travel.shifted (h : Travel e) (k : ℝ) : Travel ((shift k).wire e) := by
  intro r hr
  rw [Stretch.dst,Stretch.src,shift0,shift0,shift2,shift1,shift1]
  exact ⟨(h r hr).1,by rw [(h r hr).2,add_sub_assoc]⟩

lemma Still.shifted (h : Still e) (k : ℝ) : Still ((shift k).wire e) := by
  intro r hr
  rw [Stretch.dst,Stretch.src,shift2]
  exact ⟨congrArg _ (h r hr).1,(h r hr).2⟩

lemma travel_stack (h : ∀ e ∈ E, Travel e) (g : ∀ e ∈ B, Travel e) (k : ℝ) :
    ∀ e ∈ E ∪ (shift k).pack B, Travel e := by
  rintro e (he|⟨f,hf,rfl⟩)
  · exact h _ he
  exact (g f hf).shifted k

lemma still_stack (h : ∀ e ∈ E, Still e) (g : ∀ e ∈ B, Still e) (k : ℝ) :
    ∀ e ∈ E ∪ (shift k).pack B, Still e := by
  rintro e (he|⟨f,hf,rfl⟩)
  · exact h _ he
  exact (g f hf).shifted k

def Sign (x : ℝ) := x = 1 ∨ x = -1

lemma Sign.sq (h : Sign x) : x*x = 1 := by rcases h with rfl|rfl <;> norm_num
lemma Sign.ne (h : Sign x) : x ≠ 0 := by rcases h with rfl|rfl <;> norm_num
lemma Sign.le (h : Sign x) (hy : y ∈ Icc (-1:ℝ) 1) : x*y ≤ 1 := by
  rcases h with rfl|rfl
  · rw [one_mul]; exact hy.2
  rw [neg_one_mul]
  exact neg_le.mp (by simpa using hy.1)

def Kinematics (σ q : ℝ) (e : Wire) : Prop := xOk σ e ∧ ∀ t ∈ J,
    e.dst t 1 - e.src t 1 = -(q * (14/5)) * bump (σ * e.dst t 2)

lemma Kinematics.pair {σ q : ℝ} {f : Wire} (he : Kinematics σ q e) (hf : Kinematics σ q f) :
    yPair e f := by
  intro s hs t ht _ hh
  rw [he.2 s hs,hf.2 t ht,hh]

lemma Still.kin {σ : ℝ} (h : Still e) (hσ : Sign σ) (q : ℝ) : Kinematics σ q e := by
  constructor <;> intro r hr <;>
    simp only [(h r hr).1,bump_low (hσ.le (h r hr).2),mul_zero,add_zero,sub_self]

lemma Still.place (h : Still e) {g : Stretch} (hz : Sign g.z) : Still (g.wire e) := by
  intro r hr
  rw [Stretch.src,Stretch.dst,(h r hr).1,Stretch.place,cart2]
  refine ⟨rfl,?_,hz.le (h r hr).2⟩
  rcases hz with h1|h1
  · rw [h1,one_mul]; exact (h r hr).2.1
  rw [h1,neg_one_mul]
  exact neg_le_neg (h r hr).2.2

lemma Travel.place (h : Travel e) {g : Stretch} (hz : Sign g.z) :
    Kinematics g.z g.q (g.wire e) := by
  constructor <;> intro r hr <;>
    simp only [Stretch.src,Stretch.dst,Stretch.place,cart0,cart1,cart2,← mul_assoc g.z,
      hz.sq,one_mul,(h r hr).1,(h r hr).2] <;> ring

end Travel

section Tiles

/-! Three elementary blocks. In the length-four block the left start of
the second diagonal moves from (0,3) to (6/5,1/5). The heights below make
the change of height single-valued in the original projection. -/

def bit (b : Bool) : ℝ := if b then 1 else 0
def dot (x y z : ℝ) : Node := ⟨cart x y z,cart x y z⟩
def port (a y : ℝ) (b : Bool) : Node := dot (bit b) y (if b then a else -a)
def straight (u v : Node) : Wire := ⟨u,v,∅⟩

def foot (b : Bool) : Wire := straight (port 1 0 b) (port 0 1 b)
def closeBlock : Set Wire := {foot false,foot true}

def enter (a : ℝ) (b : Bool) : Wire := straight (port a 0 b) (port (-1) 1 b)
def diag (b : Bool) : Wire :=
  ⟨port (-1) 1 b,port 1 2 (!b),{(1/2,if b then 1 else -1)}⟩
def single (a : ℝ) : Set Wire := {enter a false,enter a true,diag false,diag true}

def l1 : Node := port (-1) 1 false
def r1 : Node := ⟨cart 1 1 (-1),cart 1 1 (-3)⟩
def l2 : Node := ⟨cart 0 2 (-1),cart 0 2 1⟩
def r2 : Node := port 1 2 true
def l3 : Node := ⟨cart 0 3 1,cart (6/5) (1/5) 2⟩
def r3 : Node := ⟨cart 1 3 (-1),cart 1 3 0⟩

/- The four consecutive edges on one strand are m0, m2, m5, m7.
The other strand uses m1, m3, m4, m6. The new intersections pair
m1 with m4 at parameters 1/2 and 5/6, m2 with m4 at 2/5 and 1/3,
and m2 with m3 at 1/2 and 1/2. -/
def m0 (a : ℝ) : Wire := straight (port a 0 false) l1
def m1 (a : ℝ) : Wire := ⟨port a 0 true,r1,{(1/2,11/6)}⟩
def m2 : Wire := ⟨l1,r2,{(2/5,4/3),(1/2,-1)}⟩
def m3 : Wire := ⟨r1,l2,{(1/2,1)}⟩
def m4 (a : ℝ) : Wire := ⟨l2,l3,{(1/3,1),(5/6,(a-3)/2)}⟩
def m5 : Wire := straight r2 r3
def m6 : Wire := straight l3 (port 1 4 true)
def m7 : Wire := straight r3 (port 1 4 false)

def doubleBlock (a : ℝ) : Set Wire := {m0 a,m1 a,m2,m3,m4 a,m5,m6,m7}

lemma mem_close {e : Wire} : e ∈ closeBlock ↔ e = foot false ∨ e = foot true := Iff.rfl
lemma mem_single {e : Wire} {a : ℝ} :
    e ∈ single a ↔ e = enter a false ∨ e = enter a true ∨ e = diag false ∨ e = diag true := Iff.rfl
lemma mem_double {e : Wire} {a : ℝ} :
    e ∈ doubleBlock a ↔ e = m0 a ∨ e = m1 a ∨ e = m2 ∨ e = m3 ∨ e = m4 a ∨
      e = m5 ∨ e = m6 ∨ e = m7 := Iff.rfl

lemma foot_mem (b : Bool) : foot b ∈ closeBlock := by cases b <;> simp [mem_close]
lemma enter_mem (a : ℝ) (b : Bool) : enter a b ∈ single a := by cases b <;> simp [mem_single]
lemma diag_mem (a : ℝ) (b : Bool) : diag b ∈ single a := by cases b <;> simp [mem_single]

lemma port_slide (a k t : ℝ) (b : Bool) :
    (shift k).node (port a t b) = port a (k+t) b := by
  have h : ∀ x y z, (shift k).place (cart x y z) = cart x (k+y) z := by
    intro x y z
    simp only [shift,Stretch.place,cart0,cart1,cart2,zero_add,one_mul]
  simp only [Stretch.node,port,dot,h]

lemma close_band : Band 0 1 1 0 closeBlock := by
  apply band_of
  intro e he
  rcases mem_close.mp he with rfl|rfl <;>
    norm_num [Bounded,Site,Pin,foot,straight,port,dot,bit,cart0,cart1,cart2]

lemma single_band (a : ℝ) : Band 0 2 a 1 (single a) := by
  apply band_of
  intro e he
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    norm_num [Bounded,Site,Pin,enter,straight,diag,port,dot,bit,cart0,cart1,cart2]

lemma double_band (a : ℝ) : Band 0 4 a 1 (doubleBlock a) := by
  apply band_of
  intro e he
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Bounded,Site,Pin,m0,m1,m2,m3,m4,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,
      port,dot,bit,cart0,cart1,cart2]

lemma close_still : ∀ e ∈ closeBlock, Still e := by
  intro e he
  rcases mem_close.mp he with rfl|rfl <;>
    apply still_of rfl rfl <;> norm_num [foot,straight,port,dot,cart2]

lemma single_still {a : ℝ} (ha : a ∈ J) : ∀ e ∈ single a, Still e := by
  intro e he
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    apply still_of rfl rfl <;> norm_num [enter,straight,diag,port,dot,cart2] <;>
    constructor <;> linarith [ha.1,ha.2]

lemma double_travel {a : ℝ} (ha : a ∈ J) : ∀ e ∈ doubleBlock a, Travel e := by
  intro e he
  have hx : -a ≤ 1 := by linarith [ha.1]
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply UniformLift.travel <;>
    norm_num [UniformLift,Moved,m0,m1,m2,m3,m4,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,
      port,dot,bit,cart0,cart1,cart2,bump_low ha.2,bump_low hx,ha.2,hx,bump,max_def]

end Tiles

section TileFacts

variable {e f : Wire} {s t a : ℝ} {E : Set Wire}

lemma close_self : ∀ e ∈ closeBlock, SelfOk e := by
  intro e he
  rcases mem_close.mp he with rfl|rfl <;>
    norm_num [SelfOk,foot,straight,port,dot,bit,cart0,cart1]

lemma single_self (a : ℝ) : ∀ e ∈ single a, SelfOk e := by
  intro e he
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    norm_num [SelfOk,K,enter,straight,diag,port,dot,bit,cart0,cart1] <;>
    intros <;> subst_vars <;> norm_num at *

lemma good_marks {s t z w : ℝ} (hs : s ∈ K) (ht : t ∈ K) (hne : s ≠ t)
    (h : e.marks = {(s,z),(t,w)}) (htip : e.a.dst 0 ≠ e.b.dst 0 ∨ e.a.dst 1 ≠ e.b.dst 1) :
    SelfOk e := by
  refine ⟨?_,?_,htip⟩
  · intro u y hy
    rw [h] at hy
    rcases hy with he|he <;> simp only [mem_singleton_iff,Prod.mk.injEq] at he
    · exact he.1.symm ▸ hs
    · exact he.1.symm ▸ ht
  intro x y v hy hv
  rw [h] at hy hv
  simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hy hv
  rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hv with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2.symm
  · exact (hne h1).elim
  · exact (hne h1.symm).elim
  exact h2.symm

lemma double_self (a : ℝ) : ∀ e ∈ doubleBlock a, SelfOk e := by
  intro e he
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inr.inr.inl =>
    exact good_marks (s := 2/5) (t := 1/2) (z := 4/3) (w := -1)
      (by norm_num [K]) (by norm_num [K]) (by norm_num) rfl
      (Or.inl (show (0:ℝ) ≠ 1 from zero_ne_one))
  case inr.inr.inr.inr.inl =>
    exact good_marks (s := 1/3) (t := 5/6) (z := 1) (w := (a-3)/2)
      (by norm_num [K]) (by norm_num [K]) (by norm_num) rfl
      (Or.inl (show (0:ℝ) ≠ 6/5 by norm_num))
  all_goals
    norm_num [SelfOk,K,m0,m1,m3,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,
      port,dot,bit,cart0,cart1] <;> intros <;> subst_vars <;> norm_num at *

lemma close_real : Marked closeBlock := by
  intro e he t h
  rcases mem_close.mp he with rfl|rfl <;> simp [Wire.hit,foot,straight] at h

lemma single_real (a : ℝ) : Marked (single a) := by
  intro e he t h
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    simp [Wire.hit,enter,straight,diag] at h <;> subst t
  · refine ⟨_,diag_mem a true,1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,diag,port,dot,bit,cart0,cart1,cart2]
  refine ⟨_,diag_mem a false,1/2,by norm_num [J],?_⟩
  norm_num [projectsTogether,Wire.dst,pt_apply,diag,port,dot,bit,cart0,cart1,cart2]

lemma hit_two (h : e.marks = {(s,a),(t,x)}) (u : ℝ) : e.hit u ↔ u = s ∨ u = t := by
  simp only [Wire.hit,h,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨y,hy⟩
    exact hy.imp And.left And.left
  rintro (rfl|rfl)
  · exact ⟨a,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨x,Or.inr ⟨rfl,rfl⟩⟩

lemma hit_m2 (u : ℝ) : m2.hit u ↔ u = 2/5 ∨ u = 1/2 :=
  hit_two (a := 4/3) (x := -1) rfl u

lemma hit_m4 (a u : ℝ) : (m4 a).hit u ↔ u = 1/3 ∨ u = 5/6 :=
  hit_two (a := 1) (x := (a-3)/2) rfl u

lemma double_real (ha : a ∈ J) : Marked (doubleBlock a) := by
  intro e he t h
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [Wire.hit,m0,straight] at h
  · simp [Wire.hit,m1] at h
    subst t
    refine ⟨m4 a,by simp [mem_double],5/6,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m1,m4,r1,l2,l3,port,dot,bit,cart0,cart1,cart2]
    linarith [ha.2]
  · rcases (hit_m2 t).mp h with rfl|rfl
    · refine ⟨m4 a,by simp [mem_double],1/3,by norm_num [J],?_⟩
      norm_num [projectsTogether,Wire.dst,pt_apply,m2,m4,l1,r2,l2,l3,port,dot,bit,cart0,cart1,cart2]
    refine ⟨m3,by simp [mem_double],1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m2,m3,l1,r2,r1,l2,port,dot,bit,cart0,cart1,cart2]
  · simp [Wire.hit,m3] at h
    subst t
    refine ⟨m2,by simp [mem_double],1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m2,m3,l1,r2,r1,l2,port,dot,bit,cart0,cart1,cart2]
  · rcases (hit_m4 a t).mp h with rfl|rfl
    · refine ⟨m2,by simp [mem_double],2/5,by norm_num [J],?_⟩
      norm_num [projectsTogether,Wire.dst,pt_apply,m2,m4,l1,r2,l2,l3,port,dot,bit,cart0,cart1,cart2]
    refine ⟨m1 a,by simp [mem_double],1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m1,m4,r1,l2,l3,port,dot,bit,cart0,cart1,cart2]
    linarith [ha.2]
  all_goals simp [Wire.hit,m5,m6,m7,straight] at h

end TileFacts

section Screen

/-! The finite projection checks use the same table of lines for both
pictures. Only rows four and six change planar coordinates. -/

abbrev Plot := Bool → ℝ → ℝ × ℝ

def XY (p : Space) := (p 0,p 1)

def Shows (e : Wire) (p : Plot) : Prop :=
  (∀ t, XY (e.src t) = p false t) ∧ (∀ t, XY (e.dst t) = p true t)

def nonmeet (p q : Plot) : Prop := ∀ b s t, s ∈ J → t ∈ J → p b s ≠ q b t
def abut (p q : Plot) : Prop := ∀ b s t, p b s = q b t → s = 1 ∧ t = 0

variable {e f : Wire} {p q : Plot}

lemma clear_pair (he : Shows e p) (hf : Shows f q) (hh : nonmeet p q) : Match e f := by
  constructor
  · intro s hs t ht hp
    exact (hh true s t hs ht ((he.2 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.2 _)))).elim
  intro s hs t ht hp
  exact (hh false s t hs ht ((he.1 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.1 _)))).elim

lemma abut_pair (he : Shows e p) (hf : Shows f q) (hn : e.b = f.a) (hh : abut p q) :
    Match e f := by
  constructor
  · intro s _ t _ hp
    obtain ⟨rfl,rfl⟩ := hh true s t ((he.2 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.2 _)))
    exact Or.inr (Or.inl ⟨Or.inr rfl,Or.inl rfl,by rw [Wire.one_dst,Wire.zero_dst,hn]⟩)
  intro s _ t _ hp
  obtain ⟨rfl,rfl⟩ := hh false s t ((he.1 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.1 _)))
  rw [Wire.one_dst,Wire.one_src,Wire.zero_dst,Wire.zero_src,hn]

lemma check_pair (he : Shows e p) (hf : Shows f q)
    (h1 : ∀ s t, s ∈ J → t ∈ J → p true s = q true t → Cross e f s t)
    (h2 : ∀ s t, s ∈ J → t ∈ J → p false s = q false t →
      e.dst s 2 - e.src s 2 = f.dst t 2 - f.src t 2) : Match e f := by
  constructor
  · intro s hs t ht hp
    exact Or.inr (Or.inr (h1 s t hs ht ((he.2 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.2 _)))))
  intro s hs t ht hp
  exact h2 s t hs ht ((he.1 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.1 _)))

def p0 : Plot := fun _ s => (0,s)
def p1 : Plot := fun _ s => (1,s)
def p2 : Plot := fun _ s => (s,1+s)
def p3 : Plot := fun _ s => (1-s,1+s)
def p4 : Plot := fun b s => if b then (6/5*s,2-9/5*s) else (0,2+s)
def p5 : Plot := fun _ s => (1,2+s)
def p6 : Plot := fun b s => if b then (6/5-s/5,1/5+19/5*s) else (s,3+s)
def p7 : Plot := fun _ s => (1-s,3+s)

lemma showF0 : Shows (foot false) p0 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,foot,straight,port,dot,bit,cart0,cart1,p0]

lemma showF1 : Shows (foot true) p1 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,foot,straight,port,dot,bit,cart0,cart1,p1]

lemma showS0 (a : ℝ) : Shows (enter a false) p0 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,enter,straight,port,dot,bit,cart0,cart1,p0]

lemma showS1 (a : ℝ) : Shows (enter a true) p1 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,enter,straight,port,dot,bit,cart0,cart1,p1]

lemma showS2 : Shows (diag false) p2 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,diag,straight,port,dot,bit,cart0,cart1,p2] <;> ring

lemma showS3 : Shows (diag true) p3 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,diag,straight,port,dot,bit,cart0,cart1,p3] <;> ring

lemma showM0 (a : ℝ) : Shows (m0 a) p0 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m0,straight,l1,port,dot,bit,cart0,cart1,p0]

lemma showM1 (a : ℝ) : Shows (m1 a) p1 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m1,r1,port,dot,bit,cart0,cart1,p1]

lemma showM2 : Shows (m2) p2 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m2,l1,r2,port,dot,bit,cart0,cart1,p2] <;> ring

lemma showM3 : Shows (m3) p3 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m3,r1,l2,cart0,cart1,p3] <;> ring

lemma showM4 (a : ℝ) : Shows (m4 a) p4 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m4,l2,l3,cart0,cart1,p4]
      <;> (first | ring1 | constructor <;> ring)

lemma showM5 : Shows (m5) p5 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m5,straight,r2,r3,port,dot,bit,cart0,cart1,p5] <;> ring

lemma showM6 : Shows (m6) p6 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m6,straight,l3,port,dot,bit,cart0,cart1,p6]
      <;> (first | ring1 | constructor <;> ring)

lemma showM7 : Shows (m7) p7 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m7,straight,r3,port,dot,bit,cart0,cart1,p7] <;> ring

end Screen

section Plane

lemma plane01 : nonmeet p0 p1 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p1,Prod.mk.injEq] at h
  linarith

lemma plane02 : abut p0 p2 := by
  intro b s t h
  simp only [p0,p2,Prod.mk.injEq] at h
  constructor <;> linarith

lemma plane03 : nonmeet p0 p3 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p3,Prod.mk.injEq] at h
  linarith

lemma plane04 : nonmeet p0 p4 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p0,p4,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane05 : nonmeet p0 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p5,Prod.mk.injEq] at h
  linarith

lemma plane06 : nonmeet p0 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p0,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane07 : nonmeet p0 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p7,Prod.mk.injEq] at h
  linarith

lemma plane12 : nonmeet p1 p2 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p1,p2,Prod.mk.injEq] at h
  linarith

lemma plane13 : abut p1 p3 := by
  intro b s t h
  simp only [p1,p3,Prod.mk.injEq] at h
  constructor <;> linarith

lemma plane15 : nonmeet p1 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p1,p5,Prod.mk.injEq] at h
  linarith

lemma plane16 : nonmeet p1 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p1,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane17 : nonmeet p1 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p1,p7,Prod.mk.injEq] at h
  linarith

lemma plane25 : abut p2 p5 := by
  intro b s t h
  simp only [p2,p5,Prod.mk.injEq] at h
  constructor <;> linarith

lemma plane26 : nonmeet p2 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p2,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane27 : nonmeet p2 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p2,p7,Prod.mk.injEq] at h
  linarith

lemma plane34 : abut p3 p4 := by
  intro b s t h
  cases b <;> simp only [p3,p4,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;>
    constructor <;> linarith

lemma plane35 : nonmeet p3 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p3,p5,Prod.mk.injEq] at h
  linarith

lemma plane36 : nonmeet p3 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p3,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane37 : nonmeet p3 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p3,p7,Prod.mk.injEq] at h
  linarith

lemma plane45 : nonmeet p4 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p4,p5,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane46 : abut p4 p6 := by
  intro b s t h
  cases b <;> simp only [p4,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;>
    constructor <;> linarith

lemma plane47 : nonmeet p4 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p4,p7,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane56 : nonmeet p5 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p5,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane57 : abut p5 p7 := by
  intro b s t h
  simp only [p5,p7,Prod.mk.injEq] at h
  constructor <;> linarith


lemma single23 : Match (diag false) (diag true) := by
  apply check_pair showS2 showS3
  · intro s t _ _ hp
    simp only [p2,p3,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 1/2 := by constructor <;> linarith
    norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,diag,port,bit,dot,cart0,cart1,cart2]
  intro s t _ _ _
  change (diag false).src s 2 - _ = (diag true).src t 2 - _
  rw [sub_self,sub_self]

lemma moved23 : Match m2 m3 := by
  apply check_pair showM2 showM3 <;> intro s t _ _ hp <;>
    simp only [p2,p3,Prod.mk.injEq] at hp <;>
    obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 1/2 := by constructor <;> linarith
  · norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,m2,m3,l1,r1,l2,r2,
      port,bit,dot,cart0,cart1,cart2]
  norm_num [Wire.dst,Wire.src,pt_apply,m2,m3,l1,r1,l2,r2,port,dot,cart2]

lemma moved14 {a : ℝ} (ha : a ∈ J) : Match (m1 a) (m4 a) := by
  apply check_pair (showM1 a) (showM4 a)
  · intro s t _ _ hp
    simp only [p1,p4,if_true,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 5/6 := by constructor <;> linarith
    norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,m1,m4,r1,l2,l3,
      port,bit,dot,cart0,cart1,cart2]
    constructor <;> linarith [ha.2]
  intro s t _ _ hp
  norm_num [p1,p4] at hp

lemma moved24 (a : ℝ) : Match m2 (m4 a) := by
  apply check_pair showM2 (showM4 a)
  · intro s t _ _ hp
    simp only [p2,p4,if_true,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ : s = 2/5 ∧ t = 1/3 := by constructor <;> linarith
    norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,m2,m4,l1,r2,l2,l3,
      port,bit,dot,cart0,cart1,cart2]
  rintro s t _ ⟨ht,_⟩ hp
  norm_num [p2,p4] at hp
  linarith

lemma moved67 : Match m6 m7 := by
  apply check_pair showM6 showM7
  · rintro s t ⟨_,hs⟩ ⟨ht,_⟩ hp
    simp only [p6,p7,if_true,Prod.mk.injEq] at hp
    linarith
  intro s t _ _ hp
  norm_num [p6,p7] at hp
  obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 1/2 := by constructor <;> linarith
  norm_num [Wire.dst,Wire.src,pt_apply,m6,m7,straight,l3,r3,port,dot,cart2]

end Plane

section TilePieces

def Fits (E : Set Wire) := ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Match e f

lemma Fits.cons {e : Wire} {E : Set Wire} (h : ∀ f ∈ E, Match e f) (g : Fits E) :
    Fits (insert e E) := by
  rintro x (rfl|hx) y (h1|hy) hn
  · exact (hn h1.symm).elim
  · exact h y hy
  · subst y; exact (h x hx).rev
  exact g x hx y hy hn

lemma Fits.last (e : Wire) : Fits {e} := by
  intro f hf g hg hn
  exact (hn ((mem_singleton_iff.mp hf).trans (mem_singleton_iff.mp hg).symm)).elim

lemma Fits.piece {E : Set Wire} (h : Fits E) (fin : E.Finite)
    (hs : ∀ e ∈ E, SelfOk e) (hr : Marked E)
    (hn : ∀ e ∈ E, e.a.src 1 ≠ e.b.src 1) : Piece E := by
  refine ⟨fin,hs,?_,hr⟩
  intro e he f hf
  by_cases heq : e = f
  · subst f; exact Match.self (hs e he) (Or.inr (hn e he))
  exact h e he f hf heq

lemma close_piece : Piece closeBlock := by
  refine Fits.piece ?_ (by simp [closeBlock]) close_self close_real ?_
  case refine_2 =>
    intro e he
    rcases mem_close.mp he with rfl|rfl <;> exact zero_ne_one
  unfold closeBlock
  apply Fits.cons
  · intro f hf
    rw [mem_singleton_iff] at hf
    subst f
    exact clear_pair showF0 showF1 plane01
  exact Fits.last _

lemma single_piece (a : ℝ) : Piece (single a) := by
  refine Fits.piece ?_ (by simp [single]) (single_self a) (single_real a) ?_
  case refine_2 =>
    intro e he
    rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
      norm_num [enter,straight,diag,port,dot,cart1]
  unfold single
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact clear_pair (showS0 a) (showS1 a) plane01
    · exact abut_pair (showS0 a) showS2 rfl plane02
    · exact clear_pair (showS0 a) showS3 plane03
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact clear_pair (showS1 a) showS2 plane12
    · exact abut_pair (showS1 a) showS3 rfl plane13
  apply Fits.cons
  · intro f hf
    rw [mem_singleton_iff] at hf
    subst f
    exact single23
  exact Fits.last _

lemma double_piece {a : ℝ} (ha : a ∈ J) : Piece (doubleBlock a) := by
  refine Fits.piece ?_ (by simp [doubleBlock]) (double_self a) (double_real ha) ?_
  case refine_2 =>
    intro e he
    rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [m0,m1,m2,m3,m4,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,port,dot,cart1]
  unfold doubleBlock
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact clear_pair (showM0 a) (showM1 a) plane01
    · exact abut_pair (showM0 a) showM2 rfl plane02
    · exact clear_pair (showM0 a) showM3 plane03
    · exact clear_pair (showM0 a) (showM4 a) plane04
    · exact clear_pair (showM0 a) showM5 plane05
    · exact clear_pair (showM0 a) showM6 plane06
    · exact clear_pair (showM0 a) showM7 plane07
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact clear_pair (showM1 a) showM2 plane12
    · exact abut_pair (showM1 a) showM3 rfl plane13
    · exact moved14 ha
    · exact clear_pair (showM1 a) showM5 plane15
    · exact clear_pair (showM1 a) showM6 plane16
    · exact clear_pair (showM1 a) showM7 plane17
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact moved23
    · exact moved24 a
    · exact abut_pair showM2 showM5 rfl plane25
    · exact clear_pair showM2 showM6 plane26
    · exact clear_pair showM2 showM7 plane27
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact abut_pair showM3 (showM4 a) rfl plane34
    · exact clear_pair showM3 showM5 plane35
    · exact clear_pair showM3 showM6 plane36
    · exact clear_pair showM3 showM7 plane37
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact clear_pair (showM4 a) showM5 plane45
    · exact abut_pair (showM4 a) showM6 rfl plane46
    · exact clear_pair (showM4 a) showM7 plane47
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact clear_pair showM5 showM6 plane56
    · exact abut_pair showM5 showM7 rfl plane57
  apply Fits.cons
  · intro f hf
    rw [mem_singleton_iff] at hf
    subst f
    exact moved67
  exact Fits.last _

end TilePieces

section Profile

/-! A vertical smoothing connects each top port to the bottom port on its
side. A horizontal smoothing connects the two top ports to each other and
the two bottom ports to each other. Only colors off the ports incur a cost. -/

variable {C : Type}

def Border (u v : Bool → C) (x : C) : Prop :=
  (∃ b, x = u b) ∨ (∃ b, x = v b)

structure Profile (S : Set C) (u v : Bool → C) (d : Bool) (n : ℕ) : Prop where
  vert : d = true → ∀ b, u b = v b
  horiz : d = false → u false = u true ∧ v false = v true
  cost : ∃ T : Finset C, T.card ≤ n ∧ ∀ x ∈ S, x ∈ T ∨ Border u v x

def toll (d e : Bool) : ℕ := if d || e then 0 else 1

variable {u m v : Bool → C} {d e : Bool} {n k : ℕ} {S R : Set C}

lemma Profile.stack (h : Profile S u m d n) (g : Profile R m v e k) :
    Profile (S ∪ R) u v (d && e) (n+k+toll d e) := by
  classical
  constructor
  · intro hh b
    obtain ⟨hd,he⟩ := Bool.and_eq_true _ _ |>.mp hh
    exact (h.vert hd b).trans (g.vert he b)
  · intro hh
    cases d <;> cases e
    · exact ⟨(h.horiz rfl).1,(g.horiz rfl).2⟩
    · exact ⟨(h.horiz rfl).1,by rw [← g.vert rfl,← g.vert rfl,(h.horiz rfl).2]⟩
    · exact ⟨by rw [h.vert rfl,h.vert rfl,(g.horiz rfl).1],(g.horiz rfl).2⟩
    · contradiction
  obtain ⟨T,hT,ht⟩ := h.cost
  obtain ⟨U,hU,hu⟩ := g.cost
  have mid : ∃ V : Finset C, V.card ≤ toll d e ∧ ∀ b, m b ∈ V ∨ Border u v (m b) := by
    cases d
    · cases e
      · refine ⟨{m false},by simp [toll],?_⟩
        intro b
        left
        rw [Finset.mem_singleton]
        cases b
        · rfl
        · exact (h.horiz rfl).2.symm
      exact ⟨∅,by simp,fun b => Or.inr (Or.inr ⟨b,g.vert rfl b⟩)⟩
    exact ⟨∅,by simp,fun b => Or.inr (Or.inl ⟨b,(h.vert rfl b).symm⟩)⟩
  obtain ⟨V,hV,hv⟩ := mid
  refine ⟨T ∪ U ∪ V,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU)) hV)
  rintro x (hx|hx)
  · rcases ht _ hx with ht'|⟨b,rfl⟩|⟨b,rfl⟩
    · exact Or.inl (by simp [ht'])
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · exact (hv b).imp_left (fun h' => by simp [h'])
  rcases hu _ hx with hu'|⟨b,rfl⟩|⟨b,rfl⟩
  · exact Or.inl (by simp [hu'])
  · exact (hv b).imp_left (fun h' => by simp [h'])
  exact Or.inr (Or.inr ⟨b,rfl⟩)

def ports (A : Ink C) (a t : ℝ) := fun b => A.atN (port a t b)

def LocalProfile (A : Ink C) (E : Set Wire) (a b L : ℝ) (d : Bool) (n : ℕ) :=
  Profile (A.seen E) (ports A a 0) (ports A b L) d n

lemma local_stack {A : Ink C} {E B : Set Wire} {a b c L M : ℝ}
    (h : LocalProfile A E a b L d n)
    (g : LocalProfile ((shift L).pull A) B b c M e k) :
    LocalProfile A (E ∪ (shift L).pack B) a c (L+M) (d && e) (n+k+toll d e) := by
  have hh : ∀ x y, ports ((shift L).pull A) x y = ports A x (L+y) := by
    intro x y
    funext i
    exact (Stretch.atN _ _ _).trans (congrArg A.atN (port_slide _ _ _ _))
  unfold LocalProfile at *
  rw [hh,hh,add_zero] at g
  rw [seen_union,Stretch.seen]
  exact h.stack g

def ShowsIn (A : Ink C) (w : Wire) (S : Set C) :=
  ∀ t, w.stop t → ∀ b, A.k (w.dst t) b ∈ S

lemma seen_of_shows {A : Ink C} {E : Set Wire} (h : ∀ w ∈ E, ShowsIn A w S) :
    A.seen E ⊆ S := by
  rintro c ⟨w,hw,t,ht,b,rfl⟩
  exact h _ hw t ht b

lemma zero_cost {A : Ink C} {E : Set Wire}
    (h : ∀ w ∈ E, ShowsIn A w {x | Border u v x}) :
    ∃ T : Finset C, T.card ≤ 0 ∧ ∀ x ∈ A.seen E, x ∈ T ∨ Border u v x :=
  ⟨∅,le_rfl,fun _ hx => Or.inr (seen_of_shows h hx)⟩

lemma one_cost {A : Ink C} {E : Set Wire} (o : C)
    (h : ∀ w ∈ E, ShowsIn A w {x | x = o ∨ Border u v x}) :
    ∃ T : Finset C, T.card ≤ 1 ∧ ∀ x ∈ A.seen E, x ∈ T ∨ Border u v x := by
  refine ⟨{o},by simp,fun x hx => ?_⟩
  rw [Finset.mem_singleton]
  exact seen_of_shows h hx

lemma bit_eq {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

lemma flip_bit (d f : Bool) : d = f ∨ d = !f := by
  by_cases h : d = f
  · exact Or.inl h
  exact Or.inr (bit_eq h)

end Profile

section Runs

variable {C : Type} {A : Ink C} {E : Set Wire} {e f : Wire} {s t a : ℝ} {S : Set C}

lemma hit_only {z : ℝ} (h : e.marks = {(s,z)}) : ∀ u, e.hit u ↔ u = s := by
  intro u
  simp [Wire.hit,h]

structure OneRun (A : Ink C) (e : Wire) (s : ℝ) : Prop where
  first : A.k (e.dst s) (!A.dir e) = A.atN e.a
  last : A.k (e.dst s) (A.dir e) = A.atN e.b
  shows : ∀ {S : Set C}, A.atN e.a ∈ S → A.atN e.b ∈ S → ShowsIn A e S

structure TwoRuns (A : Ink C) (e : Wire) (s t : ℝ) : Prop where
  first : A.k (e.dst s) (!A.dir e) = A.atN e.a
  last : A.k (e.dst t) (A.dir e) = A.atN e.b
  mid : A.k (e.dst s) (A.dir e) = A.k (e.dst t) (!A.dir e)
  shows : ∀ {S : Set C}, A.atN e.a ∈ S → A.atN e.b ∈ S →
    A.k (e.dst s) (A.dir e) ∈ S → ShowsIn A e S

namespace Traffic

variable (h : Traffic A E)
include h

lemma show_tips (he : e ∈ E) (ha : A.atN e.a ∈ S) (hb : A.atN e.b ∈ S)
    (hi : ∀ r, e.hit r → ∀ b, A.k (e.dst r) b ∈ S) : ShowsIn A e S := by
  rintro r ((rfl|rfl)|hr) b
  · rwa [Wire.zero_dst,h.start he]
  · rwa [Wire.one_dst,h.finish he]
  exact hi r hr b

lemma clear (he : e ∈ E) (hm : e.marks = ∅) (ha : A.atN e.a ∈ S) : ShowsIn A e S := by
  exact h.show_tips he ha ((h.plain he hm) ▸ ha) (by simp [Wire.hit,hm])

lemma one (he : e ∈ E) (hs : s ∈ K) (hm : ∀ r, e.hit r ↔ r = s) : OneRun A e s := by
  have hh : e.stop s := Or.inr ((hm s).mpr rfl)
  have h1 := h.run e he 0 s (Or.inl (Or.inl rfl)) hh hs.1 (by
    intro u hu hhit
    exact hu.2.ne ((hm u).mp hhit))
  have h2 := h.run e he s 1 hh (Or.inl (Or.inr rfl)) hs.2 (by
    intro u hu hhit
    exact hu.1.ne' ((hm u).mp hhit))
  rw [Wire.zero_dst,h.start he] at h1
  rw [Wire.one_dst,h.finish he] at h2
  refine ⟨h1.symm,h2,?_⟩
  intro S ha hb
  apply h.show_tips he ha hb
  intro u hu b
  obtain rfl := (hm u).mp hu
  rcases flip_bit b (A.dir e) with rfl|rfl
  · rwa [h2]
  rwa [← h1]

lemma two (he : e ∈ E) (hs : 0 < s) (ht : t < 1) (hst : s < t)
    (hm : ∀ r, e.hit r ↔ r = s ∨ r = t) : TwoRuns A e s t := by
  have h1 : e.stop s := Or.inr ((hm s).mpr (Or.inl rfl))
  have h2 : e.stop t := Or.inr ((hm t).mpr (Or.inr rfl))
  have hl := h.run e he 0 s (Or.inl (Or.inl rfl)) h1 hs (by
    intro u hu hhit
    rcases (hm u).mp hhit with rfl|rfl <;> linarith [hu.2])
  have hr := h.run e he t 1 h2 (Or.inl (Or.inr rfl)) ht (by
    intro u hu hhit
    rcases (hm u).mp hhit with rfl|rfl <;> linarith [hu.1])
  have hx := h.run e he s t h1 h2 hst (by
    intro u hu hhit
    exact ((hm u).mp hhit).elim hu.1.ne' hu.2.ne)
  rw [Wire.zero_dst,h.start he] at hl
  rw [Wire.one_dst,h.finish he] at hr
  refine ⟨hl.symm,hr,hx,?_⟩
  intro S ha hb hm'
  apply h.show_tips he ha hb
  intro u hu b
  rcases (hm u).mp hu with rfl|rfl <;> rcases flip_bit b (A.dir e) with rfl|rfl
  · exact hm'
  · rwa [← hl]
  · rwa [hr]
  rwa [← hx]

end Traffic

end Runs

section SingleFlow

variable {C : Type} {A : Ink C} {a : ℝ} {p : Bool}

lemma glue {k : Space → Bool → C} {x y : Space} {b d : Bool} {u v : C}
    (h : ∀ f, k x f = k y (!f)) (h1 : k x b = u) (h2 : k y d = v) (hn : d = !b) :
    u = v := h1.symm.trans ((h b).trans (by rw [← hn]; exact h2))

lemma close_profile (h : Traffic A closeBlock) : LocalProfile A closeBlock 1 0 1 true 0 := by
  constructor
  · intro _ b
    exact h.plain (foot_mem b) rfl
  · simp
  apply zero_cost
  intro e he
  rcases mem_close.mp he with rfl|rfl
  · exact h.clear (foot_mem false) rfl (Or.inl ⟨false,rfl⟩)
  exact h.clear (foot_mem true) rfl (Or.inl ⟨true,rfl⟩)

lemma enter_dir (h : Traffic A (single a)) (b : Bool) :
    A.dir (enter a b) = A.dir (diag b) :=
  h.step _ (enter_mem a b) _ (diag_mem a b) rfl

lemma single_profile (h : Traffic A (single a))
    (hp : (A.dir (enter a false) = A.dir (enter a true)) ↔ p = true) :
    LocalProfile A (single a) a 1 2 p 0 := by
  have e0 := h.plain (enter_mem a false) rfl
  have e1 := h.plain (enter_mem a true) rfl
  have h0 := h.one (diag_mem a false) (s := 1/2) (by norm_num [K])
    (hit_only (z := -1) rfl)
  have h1 := h.one (diag_mem a true) (s := 1/2) (by norm_num [K])
    (hit_only (z := 1) rfl)
  have hc := h.turn _ (diag_mem a false) _ (diag_mem a true) (1/2) (by norm_num [J])
    (1/2) (by norm_num [J])
    (by norm_num [projectsTogether,Wire.dst,pt_apply,diag,port,dot,bit,cart0,cart1])
    (by norm_num [Wire.dst,pt_apply,diag,port,dot,bit,cart2])
  rw [enter_dir h,enter_dir h] at hp
  constructor
  · intro hd b
    have hw := hp.mpr hd
    cases b
    · exact e0.trans (glue hc h0.first h1.last (by rw [hw,Bool.not_not]))
    exact e1.trans (glue hc h0.last h1.first (by rw [hw])).symm
  · intro hd
    have hw := bit_eq (show A.dir (diag true) ≠ A.dir (diag false) by
      intro he
      exact Bool.noConfusion (hd.symm.trans (hp.mp he.symm)))
    exact ⟨e0.trans ((glue hc h0.first h1.first (by rw [hw])).trans e1.symm),
      (glue hc h0.last h1.last hw).symm⟩
  · apply zero_cost
    intro e he
    rcases mem_single.mp he with rfl|rfl|rfl|rfl
    · exact h.clear (enter_mem a false) rfl (Or.inl ⟨false,rfl⟩)
    · exact h.clear (enter_mem a true) rfl (Or.inl ⟨true,rfl⟩)
    · exact h0.shows (Or.inl ⟨false,e0.symm⟩) (Or.inr ⟨true,rfl⟩)
    exact h1.shows (Or.inl ⟨true,e1.symm⟩) (Or.inr ⟨false,rfl⟩)

end SingleFlow

section DoubleFlow

/-! The rerouted pair. In this block the smoothing is vertical, and every
color off the boundary is represented at the right vertex of level one. -/

lemma inM0 (a : ℝ) : m0 a ∈ doubleBlock a := by simp [mem_double]
lemma inM1 (a : ℝ) : m1 a ∈ doubleBlock a := by simp [mem_double]
lemma inM2 (a : ℝ) : m2 ∈ doubleBlock a := by simp [mem_double]
lemma inM3 (a : ℝ) : m3 ∈ doubleBlock a := by simp [mem_double]
lemma inM4 (a : ℝ) : m4 a ∈ doubleBlock a := by simp [mem_double]
lemma inM5 (a : ℝ) : m5 ∈ doubleBlock a := by simp [mem_double]
lemma inM6 (a : ℝ) : m6 ∈ doubleBlock a := by simp [mem_double]
lemma inM7 (a : ℝ) : m7 ∈ doubleBlock a := by simp [mem_double]

variable {C : Type} {A : Ink C} {a : ℝ}

lemma double_out (h : Traffic A (doubleBlock a)) :
    A.dir (m0 a) = A.dir m7 ∧ A.dir (m1 a) = A.dir m6 := by
  exact ⟨(h.step _ (inM0 a) _ (inM2 a) rfl).trans
    ((h.step _ (inM2 a) _ (inM5 a) rfl).trans (h.step _ (inM5 a) _ (inM7 a) rfl)),
    (h.step _ (inM1 a) _ (inM3 a) rfl).trans
      ((h.step _ (inM3 a) _ (inM4 a) rfl).trans (h.step _ (inM4 a) _ (inM6 a) rfl))⟩

lemma double_turns (ha : a ∈ J) (h : Traffic A (doubleBlock a)) :
    (∀ b, A.k ((m1 a).dst (1/2)) b = A.k ((m4 a).dst (5/6)) (!b)) ∧
    (∀ b, A.k (m2.dst (2/5)) b = A.k ((m4 a).dst (1/3)) (!b)) ∧
    (∀ b, A.k (m2.dst (1/2)) b = A.k (m3.dst (1/2)) (!b)) := by
  refine ⟨h.turn _ (inM1 a) _ (inM4 a) _ (by norm_num [J]) _ (by norm_num [J]) ?_ ?_,
    h.turn _ (inM2 a) _ (inM4 a) _ (by norm_num [J]) _ (by norm_num [J]) ?_ ?_,
    h.turn _ (inM2 a) _ (inM3 a) _ (by norm_num [J]) _ (by norm_num [J]) ?_ ?_⟩
  all_goals
    norm_num [projectsTogether,Wire.dst,pt_apply,m1,m2,m3,m4,l1,l2,l3,r1,r2,
      port,dot,bit,cart0,cart1,cart2]
  linarith [ha.2]

lemma double_profile (ha : a ∈ J) (h : Traffic A (doubleBlock a))
    (hanti : A.dir (m0 a) ≠ A.dir (m1 a)) :
    LocalProfile A (doubleBlock a) a 1 4 true 1 := by
  have h0 : A.atN (port a 0 false) = A.atN l1 := h.plain (inM0 a) rfl
  have h1 := h.one (inM1 a) (s := 1/2) (by norm_num [K]) (hit_only (z := 11/6) rfl)
  have h2 := h.two (inM2 a) (s := 2/5) (t := 1/2) (by norm_num) (by norm_num)
    (by norm_num) hit_m2
  have h3 := h.one (inM3 a) (s := 1/2) (by norm_num [K]) (hit_only (z := 1) rfl)
  have h4 := h.two (inM4 a) (s := 1/3) (t := 5/6) (by norm_num) (by norm_num)
    (by norm_num) (hit_m4 a)
  have h5 : A.atN r2 = A.atN r3 := h.plain (inM5 a) rfl
  have h6 : A.atN l3 = A.atN (port 1 4 true) := h.plain (inM6 a) rfl
  have h7 : A.atN r3 = A.atN (port 1 4 false) := h.plain (inM7 a) rfl
  have d02 := h.step _ (inM0 a) _ (inM2 a) rfl
  have d13 := h.step _ (inM1 a) _ (inM3 a) rfl
  have d34 := h.step _ (inM3 a) _ (inM4 a) rfl
  have d32 : A.dir m3 = !A.dir m2 := by rw [← d02,← d13]; exact bit_eq hanti.symm
  have d42 := d34.symm.trans d32
  obtain ⟨c14,c24,c23⟩ := double_turns ha h
  have a12 : A.atN l1 = A.atN l2 := glue c24 h2.first h4.first (by rw [d42])
  have b12 : A.atN r2 = A.atN l2 := glue c23 h2.last h3.last d32
  have hR : A.atN (port a 0 true) = A.atN l3 :=
    glue c14 h1.first h4.last (by rw [Bool.not_not,d13,d34])
  have hmid2 : A.k (m2.dst (2/5)) (A.dir m2) = A.atN r1 :=
    h2.mid.trans ((c23 _).trans (by have hz := h3.first; rw [d32] at hz; exact hz))
  have hmid4 : A.k ((m4 a).dst (1/3)) (A.dir (m4 a)) = A.atN r1 :=
    (by rw [d42,← c24]; exact hmid2)
  constructor
  · intro _ b
    cases b
    · exact h0.trans (a12.trans (b12.symm.trans (h5.trans h7)))
    exact hR.trans h6
  · simp
  apply one_cost (A.atN r1)
  let S := {x | x = A.atN r1 ∨ Border (ports A a 0) (ports A 1 4) x}
  have hL : A.atN l1 ∈ S := Or.inr (Or.inl ⟨false,h0.symm⟩)
  have hL2 : A.atN l2 ∈ S := a12 ▸ hL
  have hR2 : A.atN r2 ∈ S := b12.symm ▸ hL2
  have hL3 : A.atN l3 ∈ S := Or.inr (Or.inr ⟨true,h6⟩)
  have hR3 : A.atN r3 ∈ S := Or.inr (Or.inr ⟨false,h7⟩)
  intro e he
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.clear (inM0 a) rfl (Or.inr (Or.inl ⟨false,rfl⟩))
  · exact h1.shows (Or.inr (Or.inl ⟨true,rfl⟩)) (Or.inl rfl)
  · exact h2.shows hL hR2 (Or.inl hmid2)
  · exact h3.shows (Or.inl rfl) hL2
  · exact h4.shows hL2 hL3 (Or.inl hmid4)
  · exact h.clear (inM5 a) rfl hR2
  · exact h.clear (inM6 a) rfl hL3
  exact h.clear (inM7 a) rfl hR3

end DoubleFlow

section Stacks

/-! Stacking blocks with a final pair of straight exit edges. -/

def depth (r : ℕ) : ℝ := 2*(r:ℝ)+1

lemma depth_pos (r : ℕ) : 0 < depth r := by unfold depth; positivity
lemma depth_succ (r : ℕ) : depth (r+1) = 2 + depth r := by simp [depth]; ring
lemma depth_double (p l : ℕ) : depth (2*(p+1)+l) = 4 + depth (2*p+l) := by
  simp [depth]
  ring

def ordinary : ℕ → ℝ → Set Wire
  | 0,_ => closeBlock
  | k+1,a => single a ∪ (shift 2).pack (ordinary k 1)

def blocks : ℕ → ℕ → ℝ → Set Wire
  | 0,l,a => ordinary l a
  | p+1,l,a => doubleBlock a ∪ (shift 4).pack (blocks p l 1)

structure Stack (a L : ℝ) (E : Set Wire) : Prop where
  piece : Piece E
  band : Band 0 L a 0 E
  travel : ∀ e ∈ E, Travel e

variable {a : ℝ} {C : Type} {A : Ink C} {d : Bool} {p k l : ℕ}

lemma ordinary_stack (k : ℕ) (ha : a ∈ J) (h0 : k = 0 → a = 1) :
    Stack a (depth k) (ordinary k a) ∧ ∀ e ∈ ordinary k a, Still e := by
  induction k generalizing a with
  | zero =>
    have he := h0 rfl
    subst a
    rw [ordinary,show depth 0 = 1 by norm_num [depth]]
    exact ⟨⟨close_piece,close_band,fun e he => (close_still e he).travel⟩,close_still⟩
  | succ k ih =>
    obtain ⟨h,g⟩ := ih j1 (fun _ => rfl)
    rw [ordinary,depth_succ]
    have still := still_stack (single_still ha) g 2
    exact ⟨⟨(single_band a).stack_piece h.band (single_piece a) h.piece,
      (single_band a).stack h.band (by norm_num) (depth_pos _),fun e he => (still e he).travel⟩,still⟩

lemma blocks_stack (p : ℕ) (hl : 0 < l) (ha : a ∈ J) :
    Stack a (depth (2*p+l)) (blocks p l a) := by
  induction p generalizing a with
  | zero =>
    simp only [blocks,mul_zero,zero_add]
    exact (ordinary_stack l ha (fun h => (hl.ne' h).elim)).1
  | succ p ih =>
    have h := ih j1
    rw [blocks,depth_double]
    exact ⟨(double_band a).stack_piece h.band (double_piece ha) h.piece,
      (double_band a).stack h.band (by norm_num) (depth_pos _),
      travel_stack (double_travel ha) h.travel _⟩

def firstEdge (p : ℕ) (a : ℝ) (b : Bool) : Wire :=
  if p = 0 then enter a b else if b then m1 a else m0 a

lemma first_mem (p : ℕ) (hl : 0 < l) (a : ℝ) (b : Bool) :
    firstEdge p a b ∈ blocks p l a := by
  cases p
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    exact Or.inl (enter_mem a b)
  · cases b
    · exact Or.inl (inM0 a)
    · exact Or.inl (inM1 a)

lemma first_node (p : ℕ) (a : ℝ) (b : Bool) : (firstEdge p a b).a = port a 0 b := by
  cases p <;> cases b <;> rfl

lemma first_far (p : ℕ) (a : ℝ) (b : Bool) :
    (firstEdge p a b).b.src = (port (-1) 1 b).src := by
  cases p <;> cases b <;> rfl

lemma ordinary_profile (k : ℕ) (h : Traffic A (ordinary (k+1) a))
    (hd : (A.dir (enter a false) = A.dir (enter a true)) ↔ d = true) :
    LocalProfile A (ordinary (k+1) a) a 0 (depth (k+1)) d (if d then 0 else k) := by
  induction k generalizing a A with
  | zero =>
    rw [ordinary,ordinary] at h
    have x := single_profile (h.sub subset_union_left) hd
    have y := close_profile ((shift 2).traffic (h.sub subset_union_right))
    have hh := local_stack x y
    rw [ordinary,ordinary,depth_succ,show depth 0 = 1 by norm_num [depth]]
    cases d <;> simpa [toll] using hh
  | succ k ih =>
    rw [ordinary] at h
    have h0 := h.sub subset_union_left
    have h1 := (shift 2).traffic (h.sub subset_union_right)
    have pass : ∀ b, A.dir (enter a b) = ((shift 2).pull A).dir (enter 1 (!b)) := by
      intro b
      rw [enter_dir h0]
      have g : enter 1 (!b) ∈ ordinary (k+1) 1 := Or.inl (enter_mem _ _)
      apply h.step _ (Or.inl (diag_mem a b)) _ (Or.inr ((shift 2).mem g))
      change port 1 2 (!b) = (shift 2).node (port 1 0 (!b))
      rw [port_slide,add_zero]
    have hd' := hd
    rw [pass,pass,eq_comm] at hd'
    have hh := local_stack (single_profile h0 hd) (ih h1 hd')
    rw [ordinary,depth_succ]
    cases d <;> simpa [toll] using hh

lemma blocks_profile (p : ℕ) (ha : a ∈ J) (h : Traffic A (blocks p 2 a))
    (hd : A.dir (firstEdge p a false) ≠ A.dir (firstEdge p a true)) :
    LocalProfile A (blocks p 2 a) a 0 (depth (2*p+2)) false (p+1) := by
  induction p generalizing a A with
  | zero =>
    rw [blocks,mul_zero,zero_add]
    exact ordinary_profile 1 h ⟨fun he => (hd he).elim,fun he => (Bool.noConfusion he)⟩
  | succ p ih =>
    rw [blocks] at h
    have h0 := h.sub subset_union_left
    have h1 := (shift 4).traffic (h.sub subset_union_right)
    change A.dir (m0 a) ≠ A.dir (m1 a) at hd
    have hprev : ((shift 4).pull A).dir (firstEdge p 1 false) ≠
        ((shift 4).pull A).dir (firstEdge p 1 true) := by
      have hL := h.step _ (Or.inl (inM7 a)) _
        (Or.inr ((shift 4).mem (first_mem p (l := 2) (by decide) 1 false))) (by
          change port 1 4 false = (shift 4).node (firstEdge p 1 false).a
          rw [first_node,port_slide,add_zero])
      have hR := h.step _ (Or.inl (inM6 a)) _
        (Or.inr ((shift 4).mem (first_mem p (l := 2) (by decide) 1 true))) (by
          change port 1 4 true = (shift 4).node (firstEdge p 1 true).a
          rw [first_node,port_slide,add_zero])
      intro he
      apply hd
      exact (double_out h0).1.trans (hL.trans (he.trans (hR.symm.trans (double_out h0).2.symm)))
    have hh := local_stack (double_profile ha h0 hd) (ih j1 h1 hprev)
    rw [blocks,depth_double]
    simpa [toll,Nat.add_comm] using hh

end Stacks

section Trace

/-! The source of the blocks is exactly the prescribed carrier, before
the shear. Grouping two half twists into one block preserves this trace. -/

lemma image_seg (g : Stretch) (p q : Space) :
    g.place '' segment ℝ p q = segment ℝ (g.place p) (g.place q) := by
  rw [seg,seg,image_image]
  simp only [g.affine]

lemma trace_cons (e : Wire) (E : Set Wire) : traceSet (insert e E) = e.trace ∪ traceSet E :=
  biUnion_insert _ _ _

lemma trace_singleton (e : Wire) : traceSet {e} = e.trace := by
  simp [traceSet]

lemma shift_cart (k x y z : ℝ) : (shift k).place (cart x y z) = cart x (k+y) z := by
  simp only [shift,Stretch.place,cart0,cart1,cart2,zero_add,one_mul]

lemma shift_shift (i j : ℝ) (x : Space) :
    (shift i).place ((shift j).place x) = (shift (i+j)).place x := by
  ext k
  fin_cases k
  · change (shift i).place ((shift j).place x) 0 = (shift (i+j)).place x 0
    rw [shift0,shift0,shift0]
  · change (shift i).place ((shift j).place x) 1 = (shift (i+j)).place x 1
    rw [shift1,shift1,shift1,add_assoc]
  · change (shift i).place ((shift j).place x) 2 = (shift (i+j)).place x 2
    rw [shift2,shift2,shift2]

lemma shift_none (x : Space) : (shift 0).place x = x := by
  simp only [shift,Stretch.place,zero_add,one_mul,cart_eta]

lemma trace_double (a : ℝ) : traceSet (doubleBlock a) =
    traceSet (single a) ∪ (shift 2).place '' traceSet (single 1) := by
  norm_num [doubleBlock,single,trace_cons,trace_singleton,Wire.trace,enter,straight,
    diag,m0,m1,m2,m3,m4,m5,m6,m7,l1,r1,l2,r2,l3,r3,port,dot,bit,
    image_union,image_seg,shift_cart,union_assoc]

lemma trace_blocks (p l : ℕ) (a : ℝ) :
    traceSet (blocks p l a) = traceSet (ordinary (2*p+l) a) := by
  induction p generalizing a with
  | zero => simp [blocks]
  | succ p ih =>
    have h : 2*(p+1)+l = 2*p+l+1+1 := by omega
    rw [blocks,h,ordinary,ordinary,trace_union,trace_union,Stretch.trace,ih,trace_double,
      Stretch.trace,trace_union,Stretch.trace,image_union,image_image]
    simp only [shift_shift,union_assoc,show (2:ℝ)+2=4 by norm_num]

def onLevel (i : ℕ) : ℝ := if i = 0 then 0 else 1

def raised (i : ℕ) (S : Set Space) := (shift (2*(i:ℝ))).place '' S

lemma raised_succ (i : ℕ) (S : Set Space) :
    raised i ((shift 2).place '' S) = raised (i+1) S := by
  unfold raised
  rw [image_image]
  simp only [shift_shift,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma raised_zero (S : Set Space) : raised 0 S = S := by
  simp [raised,shift_none]

lemma ordinary_trace (l i : ℕ) (x : Space) :
    x ∈ raised i (traceSet (ordinary l (onLevel i))) ↔
      (∃ k : ℕ, i ≤ k ∧ k < i+l ∧ x ∈ raised k (traceSet (single (onLevel k)))) ∨
      x ∈ raised (i+l) (traceSet closeBlock) := by
  induction l generalizing i with
  | zero =>
    rw [ordinary,Nat.add_zero]
    exact (or_iff_right (by rintro ⟨k,hk,hk',_⟩; omega)).symm
  | succ l ih =>
    rw [ordinary,trace_union,Stretch.trace,show ordinary l 1 = ordinary l (onLevel (i+1)) by simp [onLevel]]
    have hr : ∀ S T, raised i (S ∪ T) = raised i S ∪ raised i T :=
      fun _ _ => image_union _ _ _
    rw [hr,raised_succ,mem_union,ih,show i+1+l = i+l.succ by omega]
    constructor
    · rintro (h|(⟨k,h1,h2,h3⟩|h))
      · exact Or.inl ⟨i,le_rfl,by omega,h⟩
      · exact Or.inl ⟨k,by omega,h2,h3⟩
      exact Or.inr h
    rintro (⟨k,h1,h2,h3⟩|h)
    · rcases h1.eq_or_lt with rfl|hk
      · exact Or.inl h3
      exact Or.inr (Or.inl ⟨k,hk,h2,h3⟩)
    exact Or.inr (Or.inr h)

lemma source_trace (p l : ℕ) (x : Space) :
    x ∈ traceSet (blocks p l 0) ↔
      (∃ k : ℕ, k < 2*p+l ∧ x ∈ raised k (traceSet (single (onLevel k)))) ∨
      x ∈ raised (2*p+l) (traceSet closeBlock) := by
  rw [trace_blocks]
  have h := ordinary_trace (2*p+l) 0 x
  simpa only [raised_zero,onLevel,if_true,Nat.zero_add,Nat.zero_le,true_and] using h

end Trace

section Placement

/-! Place the normalized strip in the coordinates of pretzelCarrier. -/

def polarity (s : Strip) := strandDepth s false

lemma polarity_sign (s : Strip) : Sign (polarity s) := by
  unfold polarity strandDepth
  split
  · exact Or.inl rfl
  exact Or.inr rfl

lemma depth_side (s : Strip) (b : Bool) :
    strandDepth s b = if b then -polarity s else polarity s := by
  cases b
  · rfl
  cases h : leftOver s <;> simp [polarity,strandDepth,h]

def placeStrip (j : ℕ) (s : Strip) : Stretch :=
  ⟨4*j,1, -(1 / depth s.2.natAbs),polarity s,
    neg_ne_zero.mpr (one_div_ne_zero (depth_pos _).ne'),(polarity_sign s).ne⟩

def levelIn (i : ℕ) (s : Strip) (b : Bool) : ℝ :=
  if i = 0 then 0 else strandDepth s (!b)

def inlet (j : ℕ) (s : Strip) (i : ℕ) (b : Bool) :=
  segment ℝ (stripLevel j s (2*i) b (levelIn i s b))
    (stripLevel j s (2*i+1) b (strandDepth s b))

def slash (j : ℕ) (s : Strip) (i : ℕ) (b : Bool) :=
  segment ℝ (stripLevel j s (2*i+1) b (strandDepth s b))
    (stripLevel j s (2*i+2) (!b) (strandDepth s b))

def outlet (j : ℕ) (s : Strip) (b : Bool) :=
  segment ℝ (stripLevel j s (2*s.2.natAbs) b (strandDepth s (!b)))
    (stripLevel j s (2*s.2.natAbs+1) b 0)

variable (j : ℕ) (s : Strip)

lemma level_at (i h : ℕ) (b : Bool) (z : ℝ) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (cart (bit b) h z)) =
      stripLevel j s (2*i+h) b (polarity s*z) := by
  rw [shift_cart]
  simp only [placeStrip,Stretch.place,cart0,cart1,cart2,stripLevel,stripHeight,lane,bit,
    depth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

lemma port_at (i h : ℕ) (a : ℝ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port a h b).src) =
      stripLevel j s (2*i+h) b (polarity s*(if b then a else -a)) :=
  level_at j s i h b _

lemma at_entry (i : ℕ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port (onLevel i) 0 b).src) =
      stripLevel j s (2*i) b (levelIn i s b) := by
  have hh := port_at j s i 0 (onLevel i) b
  simp only [Nat.cast_zero,Nat.add_zero] at hh
  rw [hh,levelIn,onLevel]
  by_cases hi : i = 0 <;> cases b <;> simp [hi,depth_side]

lemma at_first (i : ℕ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port (-1) 1 b).src) =
      stripLevel j s (2*i+1) b (strandDepth s b) := by
  have hh := port_at j s i 1 (-1) b
  rw [Nat.cast_one] at hh
  rw [hh,depth_side]
  cases b <;> simp

lemma at_end (i : ℕ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port 1 2 (!b)).src) =
      stripLevel j s (2*i+2) (!b) (strandDepth s b) := by
  have hh := port_at j s i 2 1 (!b)
  rw [Nat.cast_ofNat] at hh
  rw [hh,depth_side]
  cases b <;> simp

lemma entry_image (i : ℕ) (b : Bool) :
    (placeStrip j s).place '' raised i (enter (onLevel i) b).trace = inlet j s i b := by
  unfold raised Wire.trace
  rw [image_seg,image_seg]
  exact congrArg₂ (segment ℝ) (at_entry j s i b) (at_first j s i b)

lemma diag_image (i : ℕ) (b : Bool) :
    (placeStrip j s).place '' raised i (diag b).trace = slash j s i b := by
  unfold raised Wire.trace
  rw [image_seg,image_seg]
  exact congrArg₂ (segment ℝ) (at_first j s i b) (at_end j s i b)

lemma exit_image (b : Bool) :
    (placeStrip j s).place '' raised s.2.natAbs (foot b).trace = outlet j s b := by
  have h1 := port_at j s s.2.natAbs 0 1 b
  have h2 := port_at j s s.2.natAbs 1 0 b
  simp only [Nat.cast_zero,Nat.add_zero] at h1
  simp only [Nat.cast_one] at h2
  unfold raised Wire.trace foot straight outlet
  rw [image_seg,image_seg]
  simp only [h1,h2,depth_side]
  cases b <;> simp

lemma raised_union (i : ℕ) (U V : Set Space) :
    raised i (U ∪ V) = raised i U ∪ raised i V := image_union _ _ _

lemma at_single (i : ℕ) (x : Space) :
    x ∈ (placeStrip j s).place '' raised i (traceSet (single (onLevel i))) ↔
    ∃ b, x ∈ inlet j s i b ∨ x ∈ slash j s i b := by
  simp only [single,trace_cons,trace_singleton,raised_union,image_union,entry_image,diag_image,
    mem_union,Bool.exists_bool]
  tauto

lemma at_exit (x : Space) :
    x ∈ (placeStrip j s).place '' raised s.2.natAbs (traceSet closeBlock) ↔
    ∃ b, x ∈ outlet j s b := by
  simp only [closeBlock,trace_cons,trace_singleton,raised_union,image_union,exit_image,
    mem_union,Bool.exists_bool]

end Placement

section StripTrace

variable (j : ℕ) (s : Strip)

lemma inlet_zero (b : Bool) : inlet j s 0 b = segment ℝ (stripLevel j s 0 b 0)
    (stripLevel j s 1 b (strandDepth s b)) := by simp [inlet,levelIn]

lemma inlet_succ (i : ℕ) (b : Bool) :
    inlet j s (i+1) b = segment ℝ (stripLevel j s (2*i+2) b (strandDepth s (!b)))
    (stripLevel j s (2*i+3) b (strandDepth s b)) := by
  unfold inlet levelIn
  rw [if_neg (Nat.succ_ne_zero i),show 2*(i+1) = 2*i+2 by omega]

lemma strip_iff (hpos : 0 < s.2.natAbs) (x : Space) :
    x ∈ stripCarrier j s ↔
      (∃ k : ℕ, k < s.2.natAbs ∧ ∃ b, x ∈ inlet j s k b ∨ x ∈ slash j s k b) ∨
      (∃ b, x ∈ outlet j s b) := by
  simp only [stripCarrier,mem_union,mem_iUnion]
  constructor
  · rintro (((⟨b,hb⟩|⟨i,b,hb⟩)|⟨i,b,hb⟩)|⟨b,hb⟩)
    · exact Or.inl ⟨0,hpos,b,Or.inl (by rwa [inlet_zero])⟩
    · exact Or.inl ⟨i.val,i.isLt,b,Or.inr hb⟩
    · exact Or.inl ⟨i.val+1,by omega,b,Or.inl (by rwa [inlet_succ])⟩
    · exact Or.inr ⟨b,hb⟩
  rintro (⟨k,hk,b,hb|hb⟩|⟨b,hb⟩)
  · cases k with
    | zero =>
      rw [inlet_zero] at hb
      exact Or.inl (Or.inl (Or.inl ⟨b,hb⟩))
    | succ i =>
      rw [inlet_succ] at hb
      exact Or.inl (Or.inr ⟨⟨i,by omega⟩,b,hb⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨⟨k,hk⟩,b,hb⟩))
  · exact Or.inr ⟨b,hb⟩

lemma strip_trace (p l : ℕ) (hr : 2*p+l = s.2.natAbs) (hl : 0 < l) :
    traceSet ((placeStrip j s).pack (blocks p l 0)) = stripCarrier j s := by
  ext x
  rw [Stretch.trace,strip_iff j s (by omega)]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [source_trace,hr] at hy
    rcases hy with ⟨k,hk,h⟩|h
    · exact Or.inl ⟨k,hk,(at_single j s k _).mp ⟨y,h,rfl⟩⟩
    · exact Or.inr ((at_exit j s _).mp ⟨y,h,rfl⟩)
  rintro (⟨k,hk,h⟩|h)
  · obtain ⟨y,hy,rfl⟩ := (at_single j s k x).mpr h
    exact ⟨y,by rw [source_trace,hr]; exact Or.inl ⟨k,hk,hy⟩,rfl⟩
  obtain ⟨y,hy,rfl⟩ := (at_exit j s x).mpr h
  exact ⟨y,by rw [source_trace,hr]; exact Or.inr hy,rfl⟩

def rim (j : ℕ) (top b : Bool) : Node := dot (lane j b) (bit top) 0

lemma top_port (b : Bool) : (placeStrip j s).node (port 0 0 b) = rim j true b := by
  cases b <;> simp [Stretch.node,Stretch.place,placeStrip,rim,port,dot,cart0,cart1,cart2,lane,bit]

lemma floor_port (b : Bool) :
    (placeStrip j s).node (port 0 (depth s.2.natAbs) b) = rim j false b := by
  have he : 1 + -(1 / depth s.2.natAbs) * depth s.2.natAbs = 0 := by
    rw [neg_mul,div_mul_cancel₀ _ (depth_pos _).ne',add_neg_cancel]
  cases b <;> simp only [Stretch.node,Stretch.place,placeStrip,rim,port,dot,cart0,cart1,
    cart2,he,lane,bit] <;> simp

lemma first_source (p : ℕ) (b : Bool) :
    ((placeStrip j s).wire (firstEdge p 0 b)).a.src = stripLevel j s 0 b 0 ∧
    ((placeStrip j s).wire (firstEdge p 0 b)).b.src =
      stripLevel j s 1 b (strandDepth s b) := by
  change (placeStrip j s).place (firstEdge p 0 b).a.src = _ ∧
    (placeStrip j s).place (firstEdge p 0 b).b.src = _
  rw [first_node,first_far]
  have h0 := at_entry j s 0 b
  have h1 := at_first j s 0 b
  simp only [Nat.cast_zero,mul_zero,shift_none,onLevel,if_true,levelIn,zero_add] at h0 h1
  exact ⟨h0,h1⟩

end StripTrace

section Column

/-! A column for each strip. Use all but the last pair of twists for
the local moves, and leave the parallel strips fixed. -/

def Allowed (σ : ℝ) (s : Strip) : Prop :=
  0 < s.2.natAbs ∧ (s.1 = false → polarity s = σ ∧ ∃ k : ℕ, s.2.natAbs = 2*(k+1))

def pairs (s : Strip) : ℕ := if s.1 then 0 else s.2.natAbs/2-1
def leftCount (s : Strip) : ℕ := if s.1 then s.2.natAbs else 2
def charge (s : Strip) : ℕ := if s.1 then 0 else s.2.natAbs/2
def price (s : Strip) : ℕ := if s.1 then 1 else s.2.natAbs/2
def column (j : ℕ) (s : Strip) :=
  (placeStrip j s).pack (blocks (pairs s) (leftCount s) 0)

def Orients {n : ℕ} (P : PolygonalLink n) (j : ℕ) (s : Strip) :=
  ((pointsDown P j s false ↔ pointsDown P j s true) ↔ s.1 = true)

def edgeColors {C : Type} (A : Ink C) (j : ℕ) (top : Bool) : Bool → C :=
  fun b => A.atN (rim j top b)

variable {σ : ℝ} {s : Strip} {n : ℕ} {P : PolygonalLink n} {C : Type} {A : Ink C}

lemma Allowed.split (h : Allowed σ s) :
    2 * pairs s + leftCount s = s.2.natAbs ∧ 0 < leftCount s := by
  unfold pairs leftCount
  cases he : s.1
  · obtain ⟨k,hk⟩ := (h.2 he).2
    simp only [Bool.false_eq_true,if_false]
    omega
  · simpa using h.1

lemma Allowed.stacked (h : Allowed σ s) :
    Stack 0 (depth s.2.natAbs) (blocks (pairs s) (leftCount s) 0) := by
  have hw := blocks_stack (pairs s) h.split.2 j0
  rwa [h.split.1] at hw

lemma column_piece (j : ℕ) (h : Allowed σ s) : Piece (column j s) :=
  (placeStrip j s).piece h.stacked.piece

lemma column_trace (j : ℕ) (h : Allowed σ s) : traceSet (column j s) = stripCarrier j s :=
  strip_trace j s _ _ h.split.1 h.split.2

lemma column_kin (j : ℕ) (hs : Sign σ) (h : Allowed σ s) :
    ∀ e ∈ column j s, Kinematics σ (placeStrip j s).q e := by
  rintro _ ⟨e,he,rfl⟩
  cases hd : s.1
  · rw [← (h.2 hd).1]
    exact (h.stacked.travel e he).place (g := placeStrip j s) (polarity_sign s)
  simp only [pairs,leftCount,hd,if_true,blocks] at he
  have h0 := (ordinary_stack _ j0 (fun hh => (h.1.ne' hh).elim)).2 e he
  exact (h0.place (g := placeStrip j s) (polarity_sign s)).kin hs _

lemma col_profile_aux {a : ℝ} {l p : ℕ} (hl : 0 < l) (ha : a ∈ J)
    (h : Traffic A (blocks p l a))
    (hd : (A.dir (firstEdge p a false) = A.dir (firstEdge p a true)) ↔ s.1 = true)
    (hp : p = pairs s) (hu : l = leftCount s) (hr : 2*p+l = s.2.natAbs) :
    LocalProfile A (blocks p l a) a 0 (depth s.2.natAbs) s.1 (charge s) := by
  cases he : s.1
  · have hn : A.dir (firstEdge p a false) ≠ A.dir (firstEdge p a true) :=
      fun hh => Bool.noConfusion (he.symm.trans (hd.mp hh))
    simp only [leftCount,he,Bool.false_eq_true,if_false] at hu
    subst l
    have hc : charge s = p+1 := by
      simp only [charge,he,Bool.false_eq_true,if_false]
      omega
    rw [← hr,hc]
    exact blocks_profile p ha h hn
  have hzero : p = 0 := by simp [hp,pairs,he]
  clear hp
  subst p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have heq : A.dir (enter a false) = A.dir (enter a true) := hd.mpr he
  rw [← hr,Nat.mul_zero,Nat.zero_add,show charge s = 0 by simp [charge,he]]
  exact ordinary_profile (d := true) k h ⟨fun _ => rfl,fun _ => heq⟩

lemma column_profile {j : ℕ} (h : Allowed σ s) (ho : Orients P j s)
    (hf : Flow P A (column j s)) (ht : Traffic A (column j s)) :
    Profile (A.seen (column j s)) (edgeColors A j true) (edgeColors A j false) s.1 (charge s) := by
  let g := placeStrip j s
  have hdir : ∀ b, pointsDown P j s b ↔ (g.pull A).dir (firstEdge (pairs s) 0 b) = true := by
    intro b
    have hm := g.mem (first_mem (pairs s) h.split.2 0 b)
    have hw := (hf.along _ hm).follows_iff (hf.cord _ hm).1 (hf.cord _ hm).2
    obtain ⟨h0,h1⟩ := first_source j s (pairs s) b
    unfold pointsDown
    rw [← h0,← h1]
    exact hw
  have hd : ((g.pull A).dir (firstEdge (pairs s) 0 false) =
      (g.pull A).dir (firstEdge (pairs s) 0 true)) ↔ s.1 = true := by
    unfold Orients at ho
    rw [hdir,hdir] at ho
    rw [← ho]
    cases (g.pull A).dir (firstEdge (pairs s) 0 false) <;>
      cases (g.pull A).dir (firstEdge (pairs s) 0 true) <;> simp
  have hh := col_profile_aux h.split.2 j0 (g.traffic ht) hd rfl rfl h.split.1
  have h0 : ports (g.pull A) 0 0 = edgeColors A j true := by
    funext b
    exact congrArg A.atN (top_port j s b)
  have h1 : ports (g.pull A) 0 (depth s.2.natAbs) = edgeColors A j false := by
    funext b
    exact congrArg A.atN (floor_port j s b)
  unfold LocalProfile at hh
  rw [h0,h1,← g.seen] at hh
  exact hh

end Column

section Regions

/-! Disjoint strip interiors. The source stays in the two original lanes.
The target has room for the displaced vertex between neighboring strips. -/

def localX (j : ℕ) : Set Space := {p | p 0 ∈ Icc (4*(j:ℝ)) (4*(j:ℝ)+1)}

lemma lane_range (j : ℕ) (b : Bool) :
    lane j b ∈ Icc (4*(j:ℝ)) (4*(j:ℝ)+1) := by
  cases b <;> simp [lane]

lemma between_levels (j : ℕ) (s : Strip) (i k : ℕ) (b c : Bool) (d e : ℝ) :
    segment ℝ (stripLevel j s i b d) (stripLevel j s k c e) ⊆ localX j := by
  rw [seg]
  rintro _ ⟨t,ht,rfl⟩
  exact mix_mem (lane_range j b) (lane_range j c) ht

lemma localX_strip (j : ℕ) (s : Strip) : stripCarrier j s ⊆ localX j := by
  intro x hx
  simp only [stripCarrier,mem_union,mem_iUnion] at hx
  rcases hx with (((⟨b,h⟩|⟨i,b,h⟩)|⟨i,b,h⟩)|⟨b,h⟩) <;>
    exact between_levels j s _ _ _ _ _ _ h

def Within (j : ℕ) (t : ℝ) (p q : Space) : Prop :=
  p 0 ∈ Icc (4*(j:ℝ)) (4*(j:ℝ)+2) ∧ p 1 ∈ J ∧
  (EndPt (p 1) → EndPt t ∧ p = q ∧ p 2 = 0 ∧ p ∈ localX j)

lemma within_place {j : ℕ} {s : Strip} {p q : Space} {t : ℝ}
    (h : Fence 0 (depth s.2.natAbs) 0 0 t p q)
    (hX : (placeStrip j s).place p ∈ localX j ∨ (placeStrip j s).place q ∈ localX j) :
    Within j t ((placeStrip j s).place p) ((placeStrip j s).place q) := by
  let g := placeStrip j s
  let L := depth s.2.natAbs
  have hp : 0 < L := depth_pos _
  have hv : g.place p 1 = 1 - p 1/L := by
    change 1 + -(1/L)*p 1 = _
    rw [neg_mul,one_div,inv_mul_eq_div,sub_eq_add_neg]
  have hle : p 1/L ≤ 1 := (div_le_one hp).mpr h.1.2.1.2
  have hge : 0 ≤ p 1/L := div_nonneg h.1.2.1.1 hp.le
  refine ⟨⟨le_add_of_nonneg_right h.1.1.1,add_le_add_right h.1.1.2 _⟩,?_,?_⟩
  · exact hv.symm ▸ (show 1 - p 1/L ∈ J from ⟨sub_nonneg.mpr hle, sub_le_self _ hge⟩)
  intro hend
  have ha : p 1 = 0 ∨ p 1 = L := by
    change EndPt (g.place p 1) at hend
    rw [hv] at hend
    rcases hend with he|he
    · right
      exact (div_eq_one_iff_eq hp.ne').mp (by linarith)
    left
    exact (div_eq_zero_iff.mp (show p 1 / L = 0 by linarith)).resolve_right hp.ne'
  have hn : Pin 0 p q := ha.elim h.1.2.2.1 h.1.2.2.2
  have hz : p 2 = 0 := hn.2.trans (zero_mul _)
  refine ⟨h.2 ha,congrArg _ hn.1,?_,hX.elim id ?_⟩
  · change polarity s * p 2 = 0
    rw [hz,mul_zero]
  · rw [hn.1]
    exact id

variable {σ : ℝ} {s u : Strip} {i j : ℕ} {e f : Wire} {t : ℝ}

lemma column_loc (h : Allowed σ s) (he : e ∈ column j s) (ht : t ∈ J) :
    Within j t (e.src t) (e.dst t) ∧ Within j t (e.dst t) (e.src t) := by
  have hx : e.src t ∈ localX j := by
    apply localX_strip j s
    rw [← column_trace j h]
    exact traceSet_iff.mpr ⟨e,he,t,ht,rfl⟩
  obtain ⟨w,hw,rfl⟩ := he
  rw [Stretch.src] at hx
  rw [Stretch.src,Stretch.dst]
  have hz := h.stacked.band _ hw t ht
  exact ⟨within_place hz.1 (Or.inl hx),within_place hz.2 (Or.inr hx)⟩

lemma lane_gap (h : i < j) : 4*(i:ℝ)+2 < 4*(j:ℝ) := by
  have hi : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
  linarith

lemma Within.separate {a b : ℝ} {p q p' q' : Space}
    (hi : Within i a p p') (hj : Within j b q q') (hne : i ≠ j) : p 0 ≠ q 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hi.1.2.trans_lt ((lane_gap h).trans_le hj.1.1)).ne
  exact (hj.1.2.trans_lt ((lane_gap h).trans_le hi.1.1)).ne'

lemma columns_apart (h : Allowed σ s) (g : Allowed σ u) (hne : i ≠ j)
    (he : e ∈ column i s) (hf : f ∈ column j u) : Match e f ∧ yPair e f := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha b hb hp
    exact ((column_loc h he ha).2.separate (column_loc g hf hb).2 hne hp.1).elim
  · intro a ha b hb hp
    exact ((column_loc h he ha).1.separate (column_loc g hf hb).1 hne hp.1).elim
  intro a ha b hb hp
  exact ((column_loc h he ha).1.separate (column_loc g hf hb).1 hne hp).elim

end Regions

section Outside

/-! The inter-strip segments and the outer rectangle. The index n here
is the index of the last strip. -/

def farX (n : ℕ) (b : Bool) := if b then lane n true else (0:ℝ)
def farY (h : Bool) := if h then (2:ℝ) else -1
def corner (n : ℕ) (h b : Bool) := dot (farX n b) (farY h) 0
def sideIndex (n : ℕ) (b : Bool) : ℕ := if b then n else 0
def bridge (i : ℕ) (h : Bool) := straight (rim i h true) (rim (i+1) h false)
def lid (n : ℕ) (h : Bool) := straight (corner n h false) (corner n h true)
def side (n : ℕ) (h b : Bool) := straight (corner n h b) (rim (sideIndex n b) h b)
def row (n : ℕ) (h : Bool) : Set Wire :=
  (⋃ i : Fin n, {bridge i.val h}) ∪ {lid n h,side n h false,side n h true}
def shell (n : ℕ) := row n true ∪ row n false

variable {n i j : ℕ} {h b : Bool} {e f : Wire} {t s : ℝ}

lemma mem_row : e ∈ row n h ↔
    (∃ i : Fin n, e = bridge i.val h) ∨ e = lid n h ∨ ∃ b, e = side n h b := by
  simp only [row,mem_union,mem_iUnion,mem_insert_iff,mem_singleton_iff,Bool.exists_bool]

lemma bridge_mem (hi : i < n) (h : Bool) : bridge i h ∈ row n h :=
  mem_row.mpr (Or.inl ⟨⟨i,hi⟩,rfl⟩)

lemma lid_mem (n : ℕ) (h : Bool) : lid n h ∈ row n h := mem_row.mpr (Or.inr (Or.inl rfl))

lemma side_mem (n : ℕ) (h b : Bool) : side n h b ∈ row n h :=
  mem_row.mpr (Or.inr (Or.inr ⟨b,rfl⟩))

lemma row_sub (n : ℕ) (h : Bool) : row n h ⊆ shell n := by
  cases h
  · exact subset_union_right
  exact subset_union_left

lemma side_lane (n : ℕ) (b : Bool) : lane (sideIndex n b) b = farX n b := by
  cases b <;> simp [lane,farX,sideIndex]

lemma far_pos (n : ℕ) : 0 < lane n true := by simp [lane]; positivity

lemma far_ne (h : Bool) : farY h ≠ bit h := by cases h <;> norm_num [farY,bit]

def Flat (e : Wire) : Prop := e.marks = ∅ ∧ e.src = e.dst ∧
  (∀ t, e.dst t 2 = 0) ∧ (e.a.dst 0 ≠ e.b.dst 0 ∨ e.a.dst 1 ≠ e.b.dst 1)

lemma row_flat (he : e ∈ row n h) : Flat e := by
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · refine ⟨rfl,rfl,fun t => ?_,Or.inl ?_⟩
    · simp [Wire.dst,pt_apply,bridge,rim,dot,straight,cart2]
    change lane i.val true ≠ lane (i.val+1) false
    simp [lane]
    linarith
  · refine ⟨rfl,rfl,fun t => ?_,Or.inl (far_pos n).ne⟩
    simp [Wire.dst,pt_apply,lid,corner,dot,straight,cart2]
  · refine ⟨rfl,rfl,fun t => ?_,Or.inr (far_ne h)⟩
    simp [Wire.dst,pt_apply,side,corner,rim,dot,straight,cart2]

lemma Flat.one (h : Flat e) : SelfOk e := by
  refine ⟨?_,?_,h.2.2.2⟩ <;> simp [h.1]

lemma Flat.still (h : Flat e) : Still e := by
  intro r _
  rw [h.2.1,h.2.2.1]
  exact ⟨rfl,by norm_num⟩

def Apart (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) → EndPt s ∧ EndPt t

lemma Apart.rev (h : Apart e f) : Apart f e :=
  fun s hs t ht hp => (h t ht s hs (rev_proj hp)).symm

lemma Apart.matches (h : Apart e f) (he : Flat e) (hf : Flat f) : Match e f := by
  constructor
  · intro s hs t ht hp
    obtain ⟨h1,h2⟩ := h s hs t ht hp
    exact Or.inr (Or.inl ⟨h1,h2,space_eq hp (by rw [he.2.2.1,hf.2.2.1])⟩)
  intro s _ t _ _
  rw [he.2.1,hf.2.1,sub_self,sub_self]

lemma Flat.piece {E : Set Wire} (h : ∀ e ∈ E, Flat e) (fin : E.Finite)
    (apart : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Apart e f) : Piece E := by
  refine ⟨fin,fun e he => (h e he).one,?_,?_⟩
  · intro e he f hf
    by_cases hn : e = f
    · subst f
      have hw := h e he
      apply Match.self hw.one
      have ha : e.a.src = e.a.dst := by rw [← e.zero_src,← e.zero_dst,hw.2.1]
      have hb : e.b.src = e.b.dst := by rw [← e.one_src,← e.one_dst,hw.2.1]
      rw [ha,hb]
      exact hw.2.2.2
    exact (apart e he f hf hn).matches (h e he) (h f hf)
  · intro e he t ht
    simp [Wire.hit,(h e he).1] at ht

lemma bridge_x (i : ℕ) (h : Bool) (s : ℝ) :
    (bridge i h).dst s 0 = 4*(i:ℝ)+1+3*s := by
  change (1-s)*lane i true+s*lane (i+1) false = _
  simp [lane]
  ring

lemma bridge_y (i : ℕ) (h : Bool) (s : ℝ) : (bridge i h).dst s 1 = bit h := by
  change (1-s)*bit h+s*bit h = _
  ring

lemma side_x (n : ℕ) (h b : Bool) (s : ℝ) : (side n h b).dst s 0 = farX n b := by
  change (1-s)*farX n b+s*lane (sideIndex n b) b = _
  rw [side_lane]
  ring

lemma side_y (n : ℕ) (h b : Bool) (s : ℝ) :
    (side n h b).dst s 1 = (1-s)*farY h+s*bit h := rfl

lemma lid_x (n : ℕ) (h : Bool) (s : ℝ) : (lid n h).dst s 0 = s * lane n true := by
  change (1-s)*0 + s*lane n true = _
  ring

lemma lid_y (n : ℕ) (h : Bool) (s : ℝ) : (lid n h).dst s 1 = farY h := by
  change (1-s)*farY h+s*farY h = _
  ring

lemma row_y (he : e ∈ row n h) (ht : t ∈ J) :
    if h then 1 ≤ e.dst t 1 else e.dst t 1 ≤ 0 := by
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · rw [bridge_y]; cases h <;> simp [bit]
  · rw [lid_y]; cases h <;> norm_num [farY]
  rw [side_y]
  cases h <;> norm_num [farY,bit] <;> linarith [ht.2]

end Outside

section Separation

variable {n i j : ℕ} {h b : Bool} {e f : Wire} {t s : ℝ}

lemma bridge_bound (h : Bool) (hi : i < j) (hs : s ∈ J) :
    (bridge i h).dst s 0 < lane j true := by
  have h1 : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hi
  rw [bridge_x]
  simp only [lane,if_true]
  linarith [hs.2]

lemma bridge_low (i : ℕ) (h : Bool) (hs : s ∈ J) :
    lane i true ≤ (bridge i h).dst s 0 := by
  rw [bridge_x]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hs.1)

lemma gaps (h : Bool) (hne : i ≠ j) : Apart (bridge i h) (bridge j h) := by
  intro s hs t ht hp
  rcases lt_or_gt_of_ne hne with h1|h1
  · exact (((bridge_bound h h1 hs).trans_le (bridge_low j h ht)).ne hp.1).elim
  exact (((bridge_bound h h1 ht).trans_le (bridge_low i h hs)).ne' hp.1).elim

lemma bridge_side (hi : i < n) (h b : Bool) : Apart (bridge i h) (side n h b) := by
  intro s hs t _ hp
  have hw := hp.1
  rw [side_x] at hw
  cases b
  · exact (((far_pos i).trans_le (bridge_low i h hs)).ne' hw).elim
  exact ((bridge_bound h hi hs).ne hw).elim

lemma bridge_lid (n i : ℕ) (h : Bool) : Apart (bridge i h) (lid n h) := by
  intro s _ t _ hp
  have hw := hp.2
  rw [bridge_y,lid_y] at hw
  exact (far_ne h hw.symm).elim

lemma lid_side (n : ℕ) (h b : Bool) : Apart (lid n h) (side n h b) := by
  intro s _ t _ hp
  have hx := hp.1
  have hy := hp.2
  rw [lid_x,side_x] at hx
  rw [lid_y,side_y] at hy
  constructor
  · cases b
    · exact Or.inl ((mul_eq_zero.mp hx).resolve_right (far_pos n).ne')
    · exact Or.inr (mul_right_cancel₀ (far_pos n).ne' (hx.trans (one_mul _).symm))
  · exact Or.inl ((mul_eq_zero.mp (show t * (farY h - bit h) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr (far_ne h)))

lemma sides (n : ℕ) (h : Bool) {b c : Bool} (hn : side n h b ≠ side n h c) :
    Apart (side n h b) (side n h c) := by
  intro s _ t _ hp
  have hw := hp.1
  rw [side_x,side_x] at hw
  cases b <;> cases c
  · exact (hn rfl).elim
  · exact ((far_pos n).ne hw).elim
  · exact ((far_pos n).ne' hw).elim
  exact (hn rfl).elim

lemma row_piece (n : ℕ) (h : Bool) : Piece (row n h) := by
  refine Flat.piece (fun _ he => row_flat he) ?_ ?_
  · exact (finite_iUnion (fun _ => finite_singleton _)).union (by simp)
  intro e he f hf hn
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩ <;>
    rcases mem_row.mp hf with ⟨j,rfl⟩|rfl|⟨c,rfl⟩
  · exact gaps h (fun he => hn (congrArg (fun x => bridge x h) he))
  · exact bridge_lid _ _ _
  · exact bridge_side i.isLt _ _
  · exact (bridge_lid _ _ _).rev
  · exact (hn rfl).elim
  · exact lid_side _ _ _
  · exact (bridge_side j.isLt _ _).rev
  · exact (lid_side _ _ _).rev
  exact sides _ _ hn

lemma shell_piece (n : ℕ) : Piece (shell n) := by
  apply (row_piece n true).union (row_piece n false)
  intro e he f hf
  refine Apart.matches ?_ (row_flat he) (row_flat hf)
  intro s hs t ht hp
  have h1 : 1 ≤ e.dst s 1 := row_y he hs
  have h2 : f.dst t 1 ≤ 0 := row_y hf ht
  linarith [hp.2]

lemma shell_flat (he : e ∈ shell n) : Flat e :=
  he.elim row_flat row_flat

lemma bridge_touch (hj : (bridge i h).dst t ∈ localX j) (ht : t ∈ J) : EndPt t := by
  have h1 := hj.1
  have h2 := hj.2
  rw [bridge_x] at h1 h2
  rcases lt_or_ge i j with ha|ha
  · have hc : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast ha
    exact Or.inr (by linarith [ht.2])
  · have hc : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast ha
    exact Or.inl (by linarith [ht.1])

lemma shell_touch (he : e ∈ shell n) (ht : t ∈ J) (hy : e.dst t 1 ∈ J) (j : ℕ) :
    EndPt (e.dst t 1) ∧ (e.dst t ∈ localX j → EndPt t) := by
  obtain ⟨h,hh⟩ : ∃ h, e ∈ row n h := he.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  constructor
  · cases h
    · exact Or.inl (le_antisymm (row_y hh ht) hy.1)
    exact Or.inr (le_antisymm hy.2 (row_y hh ht))
  intro hx
  rcases mem_row.mp hh with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · exact bridge_touch hx ht
  · rw [lid_y] at hy
    cases h <;> norm_num [J,farY] at hy
  · rw [side_y] at hy
    right
    cases h <;> norm_num [J,farY,bit] at hy <;> linarith [ht.2]

lemma shell_contact {p q : Space} (hw : Within j s p q) (he : e ∈ shell n)
    (ht : t ∈ J) (hp : projectsTogether p (e.dst t)) :
    EndPt s ∧ EndPt t ∧ p = q ∧ p = e.dst t := by
  have hy : e.dst t 1 ∈ J := hp.2 ▸ hw.2.1
  obtain ⟨ha,hb⟩ := shell_touch he ht hy j
  rw [← hp.2] at ha
  obtain ⟨hs,hq,hz,hx⟩ := hw.2.2 ha
  have heq := space_eq hp (hz.trans ((shell_flat he).2.2.1 t).symm)
  exact ⟨hs,hb (heq ▸ hx),hq,heq⟩

lemma shell_column {σ : ℝ} {u : Strip} (hu : Allowed σ u) (he : e ∈ column j u)
    (hf : f ∈ shell n) : Match e f := by
  have hg := shell_flat hf
  constructor
  · intro s hs t ht hp
    obtain ⟨h1,h2,_,h3⟩ := shell_contact (column_loc hu he hs).2 hf ht hp
    exact Or.inr (Or.inl ⟨h1,h2,h3⟩)
  intro s hs t ht hp
  rw [hg.2.1] at hp
  obtain ⟨_,_,h1,_⟩ := shell_contact (column_loc hu he hs).1 hf ht hp
  rw [h1,hg.2.1,sub_self,sub_self]

lemma flat_y {σ q : ℝ} (he : Kinematics σ q e) (hf : Flat f) : yPair e f := by
  intro s hs t _ _ hp
  rw [he.2 s hs,hp,hf.2.2.1,mul_zero,bump_low zero_le_one,mul_zero,hf.2.1,sub_self]

end Separation

section Assembly

/-! Global assembly of the diagram and the ambient isotopy. -/

def columns (L : List Strip) := ⋃ i : Fin L.length, column i.val (L.get i)
def whole (L : List Strip) := columns L ∪ shell (L.length-1)
def Suitable (σ : ℝ) (L : List Strip) := ∀ i : Fin L.length, Allowed σ (L.get i)

variable {σ : ℝ} {L : List Strip} {e f : Wire}

lemma columns_piece (h : Suitable σ L) : Piece (columns L) := by
  apply Piece.iUnion (fun i => column_piece i.val (h i))
  intro i j hij e he f hf
  exact (columns_apart (h i) (h j) (fun heq => hij (Fin.ext heq)) he hf).1

lemma whole_piece (h : Suitable σ L) : Piece (whole L) := by
  apply (columns_piece h).union (shell_piece _)
  intro e he f hf
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact shell_column (h i) hi hf

lemma columns_y (hs : Sign σ) (h : Suitable σ L) (he : e ∈ columns L) (hf : f ∈ columns L) :
    yPair e f := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  obtain ⟨j,hj⟩ := mem_iUnion.mp hf
  by_cases hne : i = j
  · subst j
    exact (column_kin i.val hs (h i) _ hi).pair (column_kin i.val hs (h i) _ hj)
  exact (columns_apart (h i) (h j) (fun heq => hne (Fin.ext heq)) hi hj).2

lemma whole_kin (hs : Sign σ) (h : Suitable σ L) (he : e ∈ whole L) :
    ∃ q, Kinematics σ q e := by
  rcases he with he|he
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact ⟨_,column_kin i.val hs (h i) _ hi⟩
  exact ⟨0,(shell_flat he).still.kin hs 0⟩

lemma whole_shear (hs : Sign σ) (h : Suitable σ L) : Shearable σ (whole L) where
  z _ he _ hf := ((whole_piece h).both _ he _ hf).2
  y e he f hf := by
    obtain ⟨q,hq⟩ := whole_kin hs h he
    obtain ⟨r,hr⟩ := whole_kin hs h hf
    rcases hf with hf|hf
    · rcases he with he|he
      · exact columns_y hs h he hf
      intro s hh t ht hx hz
      exact (flat_y hr (shell_flat he) _ ht _ hh hx.symm hz.symm).symm
    exact flat_y hq (shell_flat hf)
  x _ he := (whole_kin hs h he).choose_spec.1

lemma trace_columns (h : Suitable σ L) : traceSet (columns L) =
    ⋃ i : Fin L.length, stripCarrier i.val (L.get i) := by
  rw [columns,trace_iUnion]
  exact iUnion_congr fun i => column_trace i.val (h i)

lemma row_trace (n : ℕ) (top : Bool) :
    traceSet (row n top) =
      (⋃ i : Fin n, (bridge i.val top).trace) ∪ (lid n top).trace ∪
        (⋃ b : Bool, (side n top b).trace) := by
  rw [row,trace_union,trace_iUnion,trace_cons,trace_cons,trace_singleton]
  have hb : (⋃ b : Bool, (side n top b).trace) =
      (side n top false).trace ∪ (side n top true).trace := by
    ext x
    simp only [mem_iUnion,Bool.exists_bool,mem_union]
  simp only [trace_singleton,hb]
  ac_rfl

lemma side_source (n : ℕ) (h b : Bool) :
    (side n h b).trace =
    segment ℝ (corner n h b).src (cart (farX n b) (bit h) 0) := by
  simp only [Wire.trace,side,straight,rim,dot,side_lane]

lemma whole_trace (h : Suitable σ L) : traceSet (whole L) = pretzelCarrier L := by
  rw [whole,trace_union,trace_columns h,shell,trace_union,row_trace,row_trace]
  simp only [side_source,pretzelCarrier,iUnion_union_distrib]
  have ht : (lid (L.length-1) true).trace =
      segment ℝ (outsideTop L.length true) (outsideTop L.length false) :=
    segment_symm _ _ _
  have hb : (lid (L.length-1) false).trace =
      segment ℝ (outsideBottom L.length true) (outsideBottom L.length false) :=
    segment_symm _ _ _
  rw [ht,hb]
  have hv (b : Bool) : (corner (L.length-1) true b).src = outsideTop L.length b := rfl
  have hw (b : Bool) : (corner (L.length-1) false b).src = outsideBottom L.length b := rfl
  simp only [hv,hw,Wire.trace,bridge,straight,rim,dot,farX,bit,if_true,Bool.false_eq_true,if_false]
  ac_rfl

end Assembly

section Boundary

/-! Counting globally. For a parallel strip reserve its right-hand port.
The other strips transport both horizontal colors. One reserved column
is enough to begin the cyclic argument, in any order of the strips. -/

variable {C : Type} {A : Ink C} {L : List Strip} {j n : ℕ} {s : Strip} {U : Finset C}

structure Reserve (A : Ink C) (j : ℕ) (s : Strip) (U : Finset C) : Prop where
  seen : ∀ x ∈ A.seen (column j s), x ∈ U ∨
    Border (edgeColors A j true) (edgeColors A j false) x
  right : s.1 = true → ∀ top, edgeColors A j top true ∈ U
  through : ∀ top, edgeColors A j top false ∈ U → edgeColors A j top true ∈ U

lemma Reserve.mono {V : Finset C} (h : Reserve A j s U) (hu : U ⊆ V)
    (hp : Profile (A.seen (column j s)) (edgeColors A j true) (edgeColors A j false)
      s.1 (charge s)) : Reserve A j s V where
  seen x hx := (h.seen x hx).imp_left (fun hh => hu hh)
  right h1 top := hu (h.right h1 top)
  through top hx := by
    cases hd : s.1
    · cases top
      · rwa [← (hp.horiz hd).2]
      rwa [← (hp.horiz hd).1]
    exact hu (h.right hd top)

lemma reserve_exists (h : Profile (A.seen (column j s)) (edgeColors A j true)
    (edgeColors A j false) s.1 (charge s)) :
    ∃ U : Finset C, U.card ≤ price s ∧ Reserve A j s U := by
  classical
  obtain ⟨V,hv,hseen⟩ := h.cost
  cases hd : s.1
  · refine ⟨V,by simpa [price,charge,hd] using hv,hseen,?_,?_⟩
    · intro he; exact (Bool.noConfusion (hd.symm.trans he))
    intro top hh
    cases top
    · rwa [← (h.horiz hd).2]
    rwa [← (h.horiz hd).1]
  let x := edgeColors A j true true
  have hr : ∀ top, edgeColors A j top true ∈ insert x V := by
    intro top
    cases top
    · rw [← h.vert hd]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_self _ _
  refine ⟨insert x V,?_,?_,fun _ => hr,fun top _ => hr top⟩
  · apply (Finset.card_insert_le _ _).trans
    simp [price,hd]
    simpa [charge,hd] using hv
  · exact fun z hz => (hseen z hz).imp_left (fun hh => Finset.mem_insert_of_mem hh)

lemma bridge_eq (h : Traffic A (shell n)) (top : Bool) (hj : j < n) :
    edgeColors A j top true = edgeColors A (j+1) top false :=
  h.plain (row_sub n top (bridge_mem hj top)) rfl

lemma outside_eq (h : Traffic A (shell n)) (top : Bool) :
    edgeColors A n top true = edgeColors A 0 top false := by
  have hL := h.plain (row_sub n top (side_mem n top false)) rfl
  have hR := h.plain (row_sub n top (side_mem n top true)) rfl
  have hM := h.plain (row_sub n top (lid_mem n top)) rfl
  exact hR.symm.trans (hM.symm.trans hL)

lemma walk {R : ℕ → Prop} (step : ∀ i, i < n → R i → R (i+1)) {k : ℕ}
    (hk : R k) {l : ℕ} (h1 : k ≤ l) (h2 : l ≤ n) : R l := by
  induction l, h1 using Nat.le_induction with
  | base => exact hk
  | succ i _ ih => exact step i h2 (ih (by omega))

lemma all_ports (h : Traffic A (shell (L.length-1)))
    (hr : ∀ i : Fin L.length, Reserve A i.val (L.get i) U)
    (hp : ∃ k : Fin L.length, (L.get k).1 = true) (top : Bool) :
    ∀ i, i < L.length → ∀ b, edgeColors A i top b ∈ U := by
  obtain ⟨k,hk⟩ := hp
  let R := fun i => edgeColors A i top true ∈ U
  have hstep : ∀ i, i < L.length-1 → R i → R (i+1) := by
    intro i hi hh
    apply (hr ⟨i+1,by omega⟩).through top
    exact (bridge_eq h top hi) ▸ hh
  have hlast : R (L.length-1) :=
    walk hstep ((hr k).right hk top) (by omega) le_rfl
  have hstart : edgeColors A 0 top false ∈ U := (outside_eq h top) ▸ hlast
  have first : R 0 := (hr ⟨0,k.pos⟩).through top hstart
  have right : ∀ i, i < L.length → R i := fun i hi =>
    walk hstep first (Nat.zero_le _) (by omega)
  intro i hi b
  cases b
  · cases i with
    | zero => exact hstart
    | succ j =>
      rw [← bridge_eq h top (j := j) (by omega)]
      exact right j (by omega)
  exact right i hi

lemma row_seen (h : Traffic A (shell (L.length-1)))
    (hb : ∀ i, i < L.length → ∀ top b, edgeColors A i top b ∈ U)
    (hl : 0 < L.length) (top : Bool) :
    A.seen (row (L.length-1) top) ⊆ (↑U : Set C) := by
  apply seen_of_shows
  intro e he
  have hw := row_sub _ top he
  apply h.clear hw (row_flat he).1
  have side_left : A.atN (corner (L.length-1) top false) ∈ U := by
    have hh : A.atN (corner (L.length-1) top false) = edgeColors A 0 top false :=
      h.plain (row_sub _ top (side_mem _ top false)) rfl
    rw [hh]; exact hb 0 hl top false
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · exact hb i.val (by omega) top true
  · exact side_left
  · cases b
    · exact side_left
    have hh : A.atN (corner (L.length-1) top true) = edgeColors A (L.length-1) top true :=
      h.plain hw rfl
    exact (hh.symm ▸ hb (L.length-1) (by omega) top true : A.atN (corner (L.length-1) top true) ∈ U)

end Boundary

section Count

variable {C : Type} {A : Ink C} {L : List Strip} {σ : ℝ} {n : ℕ}
  {P : PolygonalLink n}

lemma whole_seen {U : Finset C} (h : Traffic A (shell (L.length-1)))
    (hr : ∀ i : Fin L.length, Reserve A i.val (L.get i) U)
    (hp : ∃ k : Fin L.length, (L.get k).1 = true) :
    A.seen (whole L) ⊆ (↑U : Set C) := by
  have hb : ∀ i, i < L.length → ∀ top b, edgeColors A i top b ∈ U :=
    fun i hi top => all_ports h hr hp top i hi
  have hl : 0 < L.length := hp.choose.pos
  rw [whole,seen_union,columns,seen_iUnion,shell,seen_union]
  rintro x (hh|ht|hb')
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    rcases (hr i).seen x hi with hx|⟨b,rfl⟩|⟨b,rfl⟩
    · exact hx
    · exact hb i i.isLt true b
    exact hb i i.isLt false b
  · exact row_seen h hb hl true ht
  exact row_seen h hb hl false hb'

lemma count_profiles [Finite C] (h : Traffic A (whole L))
    (hp : ∃ k : Fin L.length, (L.get k).1 = true)
    (profiles : ∀ i : Fin L.length, Profile (A.seen (column i.val (L.get i)))
      (edgeColors A i.val true) (edgeColors A i.val false) (L.get i).1 (charge (L.get i)))
    (hall : A.seen (whole L) = univ) : Nat.card C ≤ (L.map price).sum := by
  classical
  let _ := Fintype.ofFinite C
  choose T hsize hres using fun i => reserve_exists (profiles i)
  let U := Finset.univ.biUnion T
  have hr : ∀ i : Fin L.length, Reserve A i.val (L.get i) U := by
    intro i
    apply (hres i).mono _ (profiles i)
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have hh := whole_seen (h.sub subset_union_right) hr hp
  rw [hall] at hh
  calc
    Nat.card C = (Finset.univ : Finset C).card := by rw [Nat.card_eq_fintype_card,Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun x _ => hh (mem_univ x))
    _ ≤ ∑ i, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin L.length, price (L.get i) := Finset.sum_le_sum (fun i _ => hsize i)
    _ = (L.map price).sum := Fin.sum_univ_fun_getElem L price

lemma bound_for_order (emb : P.embedded) (cover : P.carrier = pretzelCarrier L)
    (orient : ∀ i : Fin L.length, Orients P i.val (L.get i))
    (hs : Sign σ) (h : Suitable σ L) (hp : ∃ k : Fin L.length, (L.get k).1 = true) :
    braidIndex P ≤ (L.map price).sum := by
  have draw := (whole_piece h).draw
  obtain ⟨G,mv,lift⟩ := make_motion draw.fin (whole_shear hs h)
  rw [← whole_trace h] at cover
  apply estimate emb cover draw mv lift
  intro D _ B flow hall
  have ht := flow.traffic emb cover draw lift
  apply count_profiles ht hp _ hall
  intro i
  have sub : column i.val (L.get i) ⊆ whole L :=
    fun _ he => Or.inl (mem_iUnion.mpr ⟨i,he⟩)
  exact column_profile (h i) (orient i) (flow.sub sub) (ht.sub sub)

end Count

section Family

/-! Application to the larger family and its mirror. -/

def signed (rev : Bool) (z : ℤ) := if rev then -z else z
def handed (rev : Bool) : ℝ := if rev then -1 else 1
def evenSpec (rev : Bool) (k : ℕ) : Strip := (false,signed rev (2*(k:ℤ)))

def family (rev : Bool) (m : ℕ) (a : List ℕ) : List Strip :=
  (true,signed rev m) :: (true,signed rev (-(m+1))) :: a.map (evenSpec rev)

lemma abs_signed (rev : Bool) (z : ℤ) : (signed rev z).natAbs = z.natAbs := by
  cases rev <;> simp [signed]

lemma abs_even (rev : Bool) (k : ℕ) : (evenSpec rev k).2.natAbs = 2*k := by
  simp [evenSpec,abs_signed,Int.natAbs_mul]

lemma price_even (rev : Bool) (k : ℕ) : price (evenSpec rev k) = k := by
  rw [price,abs_even]
  change (if false then 1 else 2*k/2) = k
  simp

lemma price_family (rev : Bool) (m : ℕ) (a : List ℕ) :
    ((family rev m a).map price).sum = 2 + a.sum := by
  have hh : (a.map (evenSpec rev)).map price = a := by
    rw [List.map_map,show price ∘ evenSpec rev = id from funext (price_even rev),List.map_id]
  rw [family,List.map_cons,List.map_cons,hh,List.sum_cons,List.sum_cons]
  change 1+(1+a.sum) = _
  omega

lemma even_allowed (rev : Bool) {k : ℕ} (hk : 1 < k) :
    Allowed (handed rev) (evenSpec rev k) := by
  rw [Allowed,abs_even]
  refine ⟨by omega,fun _ => ⟨?_,k-1,by omega⟩⟩
  have hp : (0:ℤ) < 2*(k:ℤ) := by omega
  cases rev <;> simp [evenSpec,signed,handed,polarity,strandDepth,leftOver,hp]

lemma family_allowed (rev : Bool) {m : ℕ} {a : List ℕ}
    (hm : 1 < m) (ha : ∀ k ∈ a, 1 < k) :
    ∀ s ∈ family rev m a, Allowed (handed rev) s := by
  intro s hs
  simp only [family,List.mem_cons,List.mem_map] at hs
  rcases hs with rfl|rfl|⟨k,hk,rfl⟩
  · simp [Allowed,abs_signed]
    omega
  · simp [Allowed,abs_signed]
    omega
  · exact even_allowed rev (ha k hk)

lemma even_map (a : List ℕ) : positiveEvenStrips a = a.map (evenSpec false) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change evenSpec false x :: positiveEvenStrips xs = evenSpec false x :: xs.map (evenSpec false)
    rw [ih]

lemma original (m : ℕ) (a : List ℕ) :
    largerFamily m a = family false m a := by
  rw [largerFamily,even_map]
  rfl

lemma mirrored (m : ℕ) (a : List ℕ) :
    mirrorStrips (largerFamily m a) = family true m a := by
  simp only [mirrorStrips,largerFamily,even_map,List.cons_append,List.nil_append,
    List.map_cons,List.map_map]
  rfl

/- Both signs use the same construction in their respective coordinates.
No identification of a link with its mirror is needed. -/
lemma family_bound (rev : Bool) {m : ℕ} {a : List ℕ} (hm : 1 < m)
    (ha : ∀ k ∈ a, 1 < k) {v c : ℕ} {D : Diagram v c}
    (h : IsPretzelDiagram D (family rev m a)) : braidIndex D.link ≤ 2 + a.sum := by
  obtain ⟨L,hperm,_,hcover,_,horient,_⟩ := h
  have hs : Sign (handed rev) := by cases rev <;> simp [Sign,handed]
  have hL : Suitable (handed rev) L := fun i =>
    family_allowed rev hm ha _ (hperm.mem_iff.mp (L.get_mem i))
  have hp : ∃ k : Fin L.length, (L.get k).1 = true := by
    have hmem : (true,signed rev m) ∈ L := hperm.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    exact ⟨i,congrArg Prod.fst hi⟩
  have hbound := bound_for_order D.embedded hcover horient hs hL hp
  rwa [(hperm.map price).sum_eq,price_family] at hbound

end Family

end Pretzel

end

theorem OMA.solution : OMA.R_arxiv_2407_00238_R2.H1 := by
  intro m a hm ha _ v c D hD
  rcases hD with h | h
  · rw [Pretzel.original] at h
    exact Pretzel.family_bound false hm ha h
  · rw [Pretzel.mirrored] at h
    exact Pretzel.family_bound true hm ha h
