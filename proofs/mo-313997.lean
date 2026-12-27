import OMAStatements.S_mo_313997
import Mathlib

/-!
Hide a vertical rectangular component behind a projected edge of the
link. Move it sideways, then upwards outside the link, then rotate and
resize it in the free space above. In this way adding any horizontal
square above the link preserves the invariant.

Starting with one square and adding one per edge gives a stack that
covers the whole link. Adding the stack preserves its value. The same
stack alone has the value of a single square and has exactly the same
visible points as the stack together with the link.
-/

open OMA.S_mo_313997 Set

namespace Occlusion

inductive Reaches (L : Set Space) : Set Space → Set Space → Prop where
  | move (p d : ℝ → Plane) (z r : ℝ → ℝ) (hp : Continuous p) (hd : Continuous d)
      (hz : Continuous z) (hr : Continuous r)
      (hgood : ∀ t ∈ Set.Icc (0:ℝ) 1, d t ≠ 0 ∧ Disjoint L (frame (p t) (d t) (z t) (r t))) :
      Reaches L (frame (p 0) (d 0) (z 0) (r 0)) (frame (p 1) (d 1) (z 1) (r 1))
  | trans {A B C : Set Space} : Reaches L A B → Reaches L B C → Reaches L A C

theorem box_inj (p d : Plane) (z r : ℝ) (hd : d ≠ 0) :
    Function.Injective (box p d z r) := by
  have hn : d.1^2 + d.2^2 ≠ 0 := by
    intro h
    apply hd
    apply Prod.ext
    · change d.1 = 0
      nlinarith [sq_nonneg d.2]
    · change d.2 = 0
      nlinarith [sq_nonneg d.1]
  intro u v h
  have hx := congrArg (fun w : Space => w.1.1) h
  have hy := congrArg (fun w : Space => w.1.2) h
  have hz := congrArg (fun w : Space => w.2) h
  simp only [box, skew, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy hz
  apply Prod.ext
  · apply mul_right_cancel₀ hn
    linear_combination d.1 * hx + d.2 * hy
  · apply mul_right_cancel₀ hn
    linear_combination -d.2 * hx + d.1 * hy + (d.1^2 + d.2^2) * hz

theorem turn (d e : Plane) (hd : d ≠ 0) (he : e ≠ 0) :
    ∃ f : ℝ → Plane, Continuous f ∧ f 0 = d ∧ f 1 = e ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
  have hr : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Plane, Module.finrank_prod]
  obtain ⟨γ, hγ⟩ := (isPathConnected_compl_singleton_of_one_lt_rank hr 0).joinedIn d hd e he
  refine ⟨γ.extend, γ.continuous_extend, γ.extend_zero, γ.extend_one, ?_⟩
  intro t ht
  rw [γ.extend_apply ht]
  exact hγ _

theorem travel (L : Set Space) (hL : IsCompact L) (p d q e : Plane) (hd : d ≠ 0)
    (he : e ≠ 0) (z w : ℝ) (hz : ∀ x ∈ L, z+1 < x.2) (hw : ∀ x ∈ L, x.2 < w) :
    Reaches L (frame p d z 0) (frame q e w 1) := by
  obtain ⟨f, hf, hf0, hf1, hfne⟩ := turn d e hd he
  obtain ⟨M, hM⟩ := (hL.image (show Continuous (fun x : Space => x.1.1) by
    fun_prop)).bddAbove
  let a : Plane := (M + |d.1| + 1, 0)
  have low : Reaches L (frame p d z 0) (frame a d z 0) := by
    have H := Reaches.move (L := L) (fun t => (1-t) • p + t • a) (fun _ => d)
        (fun _ => z) (fun _ => 0) (by fun_prop) continuous_const continuous_const
        continuous_const (by
          intro t ht
          refine ⟨hd, Set.disjoint_left.mpr ?_⟩
          rintro x hx ⟨u, hu, rfl⟩
          have hh := hz _ hx
          simp only [box, sub_zero, mul_one] at hh
          exact (not_lt_of_ge (add_le_add_right hu.2.1.2 z)) hh)
    simpa using H
  have side : Reaches L (frame a d z 0) (frame a d w 0) := by
    have H := Reaches.move (L := L) (fun _ => a) (fun _ => d)
        (fun t => (1-t)*z + t*w) (fun _ => 0) continuous_const continuous_const
        (by fun_prop) continuous_const (by
          intro t ht
          refine ⟨hd, Set.disjoint_left.mpr ?_⟩
          rintro x hx ⟨u, hu, rfl⟩
          have hh := hM (Set.mem_image_of_mem (fun x : Space => x.1.1) hx)
          change (box a d _ 0 u).1.1 ≤ M at hh
          simp [box, a] at hh
          have h1 := mul_le_mul_of_nonneg_left (neg_le_abs d.1) hu.1.1
          have h2 := mul_le_mul_of_nonneg_right hu.1.2 (abs_nonneg d.1)
          linarith)
    simpa using H
  have high : Reaches L (frame a d w 0) (frame q e w 1) := by
    have H := Reaches.move (L := L) (fun t => (1-t) • a + t • q) f
        (fun _ => w) (fun t => t) (by fun_prop) hf continuous_const continuous_id (by
          intro t ht
          refine ⟨hfne t ht, Set.disjoint_left.mpr ?_⟩
          rintro x hx ⟨u, hu, rfl⟩
          have hh := hw _ hx
          simp only [box] at hh
          exact (not_lt_of_ge (le_add_of_nonneg_right
            (mul_nonneg hu.2.1.1 (sub_nonneg.mpr ht.2)))) hh)
    simpa [hf0, hf1] using H
  exact low.trans (side.trans high)

private lemma polygon_union {L K : Set Space} (hL : Polygonal L) (hK : Polygonal K) :
    Polygonal (L ∪ K) := by
  classical
  obtain ⟨E,rfl⟩ := hL
  obtain ⟨F,rfl⟩ := hK
  refine ⟨E ∪ F, ?_⟩
  ext x
  simp only [Set.mem_union,mem_iUnion,Finset.mem_union]
  aesop

private lemma polygon_edge (a d : Space) : Polygonal (edge a d) := by
  classical
  exact ⟨{(a,d)},by simp⟩

private lemma polygon_frame (p d : Plane) (z r : ℝ) : Polygonal (frame p d z r) := by
  let a : Space := (p,z)
  let b : Space := (d,0)
  let c : Space := (r • skew d,1-r)
  have H (s t : ℝ) : box p d z r (s,t) = a + s • b + t • c := by
    ext <;> simp [box,a,b,c,mul_assoc]
  have he : frame p d z r = (edge a b ∪ edge a c) ∪ (edge (a+c) b ∪ edge (a+b) c) := by
    ext y
    constructor
    · rintro ⟨⟨s,t⟩,⟨hs,ht,(hs0|hs1|ht0|ht1)⟩,rfl⟩
      · exact .inl (.inr ⟨t,ht,by change s = 0 at hs0; simp [H,hs0]⟩)
      · exact .inr (.inr ⟨t,ht,by change s = 1 at hs1; simp [H,hs1]⟩)
      · exact .inl (.inl ⟨s,hs,by change t = 0 at ht0; simp [H,ht0]⟩)
      · exact .inr (.inl ⟨s,hs,by change t = 1 at ht1; simp [H,ht1,add_right_comm]⟩)
    · rintro ((⟨s,hs,rfl⟩|⟨t,ht,rfl⟩)|(⟨s,hs,rfl⟩|⟨t,ht,rfl⟩))
      · exact ⟨(s,0),⟨hs,by simp,Or.inr (Or.inr (Or.inl rfl))⟩,by simp [H]⟩
      · exact ⟨(0,t),⟨by simp,ht,Or.inl rfl⟩,by simp [H]⟩
      · exact ⟨(s,1),⟨hs,by simp,Or.inr (Or.inr (Or.inr rfl))⟩,by simp [H,add_right_comm]⟩
      · exact ⟨(1,t),⟨by simp,ht,Or.inr (Or.inl rfl)⟩,by simp [H]⟩
  rw [he]
  exact polygon_union (polygon_union (polygon_edge ..) (polygon_edge ..))
    (polygon_union (polygon_edge ..) (polygon_edge ..))

private theorem frame_loop (p d : Plane) (z r : ℝ) (hd : d ≠ 0) : Loop (box p d z r) := by
  refine ⟨Continuous.continuousOn ?_, (box_inj p d z r hd).injOn,polygon_frame p d z r⟩
  unfold box
  fun_prop

private lemma polygon_link {L : Set Space} (hl : Link L) : Polygonal L := by
  induction hl with
  | empty => exact ⟨∅,by simp⟩
  | add hl f hf hd ih => exact polygon_union ih hf.2.2

private lemma compact_link {L : Set Space} (hl : Link L) : IsCompact L := by
  obtain ⟨E,rfl⟩ := polygon_link hl
  apply E.isCompact_biUnion
  intro e _
  unfold edge
  exact isCompact_Icc.image (by fun_prop)

variable {Y : Type*} {V : Set Space → Y}

private theorem reach_value {L A B : Set Space} (hm : MotionInvariant V)
    (hl : Link L) (h : Reaches L A B) : V (L ∪ A) = V (L ∪ B) := by
  induction h with
  | move p d z r hp hd hz hr hgood =>
    refine hm L hl p d z r hp hd hz hr ?_ ?_
    · apply Continuous.continuousOn
      unfold box skew
      fun_prop
    · intro t ht
      exact ⟨(hgood t ht).1,frame_loop _ _ _ _ (hgood t ht).1,(hgood t ht).2⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def Hides (L K : Set Space) : Prop :=
  ∀ x ∈ L, ∃ y ∈ K, x.1 = y.1 ∧ x.2 < y.2

private lemma behind {L K : Set Space} (h : Hides L K) :
    visible (L ∪ K) = visible K := by
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨?_,fun y hy => hm y (Or.inr hy)⟩
    rcases hx with hx|hx
    · obtain ⟨y,hy,he,hlt⟩ := h x hx
      exact (hlt.not_ge (hm y (Or.inr hy) he)).elim
    · exact hx
  · rintro ⟨hx,hm⟩
    refine ⟨Or.inr hx,?_⟩
    rintro y (hy|hy) he
    · obtain ⟨z,hz,he',hlt⟩ := h y hy
      exact hlt.le.trans (hm z hz (he.trans he'))
    · exact hm y hy he

private lemma split_front {L : Set Space} (hl : Link L)
    (q e : Plane) (he : e ≠ 0) (w : ℝ) (hw : ∀ x ∈ L, x.2 < w) :
    Link (L ∪ frame q e w 1) := by
  refine Link.add hl _ (frame_loop _ _ _ _ he) (Set.disjoint_left.mpr ?_)
  rintro _ hx ⟨u,hu,rfl⟩
  have h := hw _ hx
  simp [box] at h

private lemma raise {L : Set Space} (hm : MotionInvariant V) (hr : Readable V)
    (hl : Link L) (a d : Space) (hd : d.1 ≠ 0) (he : edge a d ⊆ L)
    (q e : Plane) (he' : e ≠ 0) (w : ℝ) (hw : ∀ x ∈ L, x.2 < w) :
    V (L ∪ frame q e w 1) = V L := by
  obtain ⟨m,hmin⟩ := ((compact_link hl).image continuous_snd).bddBelow
  let z := m - 2
  have hz : ∀ x ∈ L, z + 1 < x.2 := by
    intro x hx
    have hh : m ≤ x.2 := hmin (Set.mem_image_of_mem Prod.snd hx)
    unfold z
    linarith
  have hlow : ∀ y ∈ frame a.1 d.1 z 0, y.2 ≤ z+1 := by
    rintro _ ⟨u,hu,rfl⟩
    simp only [box,sub_zero,mul_one]
    exact add_le_add_right hu.2.1.2 z
  have hk : Link (L ∪ frame a.1 d.1 z 0) := by
    refine Link.add hl _ (frame_loop _ _ _ _ hd) (Set.disjoint_left.mpr ?_)
    exact fun x hx hy => (hz _ hx).not_ge (hlow x hy)
  have hh : Hides (frame a.1 d.1 z 0) L := by
    rintro _ ⟨u,hu,rfl⟩
    have ht : a + u.1 • d ∈ L := he ⟨u.1,hu.1,rfl⟩
    refine ⟨_,ht,?_,(hlow _ ⟨u,hu,rfl⟩).trans_lt (hz _ ht)⟩
    simp [box]
  rw [← reach_value hm hl (travel L (compact_link hl) a.1 d.1 q e hd he' z w hz hw)]
  exact hr _ _ hk hl Set.subset_union_left (by rw [union_comm]; exact behind hh)

private lemma has_edge {L : Set Space} (hl : Link L) (hn : L.Nonempty)
    (noFlat : ∀ f : Plane → Space, ContinuousOn f rim → Set.InjOn f rim →
      ¬(Set.image (fun u => (f u).1) rim).Finite) :
    ∃ a d : Space, d.1 ≠ 0 ∧ edge a d ⊆ L := by
  cases hl with
  | empty => exact (Set.not_nonempty_empty hn).elim
  | @add K hk f hf hd =>
    obtain ⟨E,hE⟩ := hf.2.2
    by_contra! he
    apply noFlat f hf.1 hf.2.1
    refine (E.finite_toSet.image (fun e => e.1.1)).subset ?_
    rintro _ ⟨u,hu,rfl⟩
    have hfu : f u ∈ f '' rim := ⟨u,hu,rfl⟩
    rw [hE] at hfu
    obtain ⟨e,hfu'⟩ := Set.mem_iUnion.mp hfu
    obtain ⟨he',t,ht,h⟩ := Set.mem_iUnion.mp hfu'
    have hzero : e.2.1 = 0 := by
      by_contra hne
      apply he e.1 e.2 hne
      intro x hx
      refine Or.inr ?_
      rw [hE]
      exact Set.mem_iUnion₂.mpr ⟨e,he',hx⟩
    exact ⟨e,he',by change e.1.1 = (f u).1; rw [← h]; simp [hzero]⟩

private def axis : Plane := (1,0)
private theorem axis_ne : axis ≠ 0 := by simp [axis,Prod.ext_iff]

private theorem ceiling {L : Set Space} (hl : Link L) : ∃ w : ℝ, ∀ x ∈ L, x.2 < w := by
  obtain ⟨m,hm⟩ := ((compact_link hl).image continuous_snd).bddAbove
  refine ⟨m+1,fun x hx => ?_⟩
  exact lt_of_le_of_lt (hm (Set.mem_image_of_mem Prod.snd hx)) (by linarith)

private theorem square_move (hm : MotionInvariant V) (w : ℝ) :
    V (frame 0 axis w 1) = V (frame 0 axis 0 1) := by
  have he := Reaches.move (L := ∅) (fun _ => 0) (fun _ => axis)
    (fun t => (1-t)*w) (fun _ => 1) continuous_const continuous_const (by fun_prop)
    continuous_const (fun _ _ => ⟨axis_ne,by simp⟩)
  simpa using reach_value hm Link.empty he

private lemma front_side (a d : Space) :
    ∃ e : Plane, e ≠ 0 ∧ ∀ x ∈ edge a d, ∀ w : ℝ, x.2 < w →
      ∃ y ∈ frame a.1 e w 1, x.1 = y.1 ∧ x.2 < y.2 := by
  by_cases hd : d.1 = 0
  · refine ⟨axis,axis_ne,?_⟩
    rintro _ ⟨t,ht,rfl⟩ w hw
    have hr : ((0,0) : Plane) ∈ rim := by simp [rim]
    exact ⟨_,⟨_,hr,rfl⟩,by simp [box,hd],by simpa [box,hd] using hw⟩
  · refine ⟨d.1,hd,?_⟩
    rintro _ ⟨t,ht,rfl⟩ w hw
    have hr : ((t,0) : Plane) ∈ rim := ⟨ht,by simp,Or.inr (Or.inr (Or.inl rfl))⟩
    exact ⟨_,⟨_,hr,rfl⟩,by simp [box],by simpa [box] using hw⟩

private theorem cover (hm : MotionInvariant V) (hr : Readable V)
    {L : Set Space} (hl : Link L) (hn : L.Nonempty)
    (noFlat : ∀ f : Plane → Space, ContinuousOn f rim → Set.InjOn f rim →
      ¬(Set.image (fun u => (f u).1) rim).Finite)
    (E : Finset (Space × Space)) :
    ∃ U : Set Space, Link U ∧ U.Nonempty ∧ Link (L ∪ U) ∧ V (L ∪ U) = V L ∧
      V U = V (frame 0 axis 0 1) ∧
      ∀ e ∈ E, ∀ x ∈ L, x ∈ edge e.1 e.2 → ∃ y ∈ U, x.1 = y.1 ∧ x.2 < y.2 := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨w,hw⟩ := ceiling hl
    obtain ⟨a,d,hd,he⟩ := has_edge hl hn noFlat
    have hF : Link (frame 0 axis w 1) := by
      simpa using split_front Link.empty 0 axis axis_ne w (by simp)
    have hnF : (frame 0 axis w 1).Nonempty :=
      ⟨_,⟨(0,0),by simp [rim],rfl⟩⟩
    exact ⟨_,hF,hnF,split_front hl 0 axis axis_ne w hw,raise hm hr hl a d hd he 0 axis axis_ne w hw,
      square_move hm w,by simp⟩
  | @insert e E _ ih =>
    obtain ⟨U,hu,hnu,hlu,hv,hs,hcovered⟩ := ih
    obtain ⟨w,hw⟩ := ceiling hlu
    obtain ⟨f,hf,hside⟩ := front_side e.1 e.2
    have hwU : ∀ y ∈ U, y.2 < w := fun y hy => hw y (Or.inr hy)
    obtain ⟨a,d,hd,he⟩ := has_edge hu hnu noFlat
    let F := frame e.1.1 f w 1
    refine ⟨U ∪ F,split_front hu _ _ hf w hwU,hnu.mono Set.subset_union_left,?_,?_,?_,?_⟩
    · rw [← union_assoc]
      exact split_front hlu _ _ hf w hw
    · rw [← union_assoc]
      exact (raise hm hr hlu a d hd (he.trans Set.subset_union_right) _ _ hf w hw).trans hv
    · exact (raise hm hr hu a d hd he _ _ hf w hwU).trans hs
    · intro g hg x hx hxg
      rcases Finset.mem_insert.mp hg with rfl|h
      · obtain ⟨y,hy,h₁,h₂⟩ := hside x hxg w (hw x (Or.inl hx))
        exact ⟨y,Or.inr hy,h₁,h₂⟩
      · obtain ⟨y,hy,h₁,h₂⟩ := hcovered g h x hx hxg
        exact ⟨y,Or.inl hy,h₁,h₂⟩

private theorem constant (hm : MotionInvariant V) (hr : Readable V)
    (noFlat : ∀ f : Plane → Space, ContinuousOn f rim → Set.InjOn f rim →
      ¬(Set.image (fun u => (f u).1) rim).Finite)
    {L : Set Space} (hl : Link L) (hn : L.Nonempty) : V L = V (frame 0 axis 0 1) := by
  obtain ⟨E,hE⟩ := polygon_link hl
  obtain ⟨U,hu,_,hlu,hv,hs,hcovered⟩ := cover hm hr hl hn noFlat E
  have hh : Hides L U := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp (hE ▸ hx : x ∈ ⋃ e ∈ E, edge e.1 e.2)
    exact hcovered e he x hx hxe
  exact hv.symm.trans ((hr _ _ hlu hu Set.subset_union_right (behind hh)).trans hs)

theorem shadow_nontrivial (f : Plane → Space) (hf : ContinuousOn f rim) (hinj : Set.InjOn f rim) :
    ¬ (Set.image (fun u => (f u).1) rim).Finite := by
  intro h
  let a : ℝ → Plane := fun t => (min t 1, max (t-1) 0)
  let b : ℝ → Plane := fun t => (1 - min t 1, 1 - max (t-1) 0)
  have ha : ∀ t ∈ Set.Icc (0:ℝ) 2, a t ∈ rim := by
    rintro t ⟨ht, ht'⟩
    rcases le_total t 1 with h | h
    · simp [a, rim, ht, h]
    · simp [a, rim, min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      constructor <;> linarith
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 2, b t ∈ rim := by
    rintro t ⟨ht, ht'⟩
    rcases le_total t 1 with h | h
    · simp [b, rim, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      constructor <;> linarith
    · simp [b, rim, min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      constructor <;> linarith
  have cst (g : ℝ → Plane) (hc : Continuous g)
      (hg : ∀ t ∈ Set.Icc (0:ℝ) 2, g t ∈ rim) :
      ∀ t ∈ Set.Icc (0:ℝ) 2, (f (g t)).1 = (f (g 0)).1 := by
    let P := fun t => (f (g t)).1
    have hp : ContinuousOn P (Set.Icc (0:ℝ) 2) := (hf.comp hc.continuousOn (fun t ht => hg t ht)).fst
    have hfin : (P '' Set.Icc (0:ℝ) 2).Finite := by
      apply h.subset
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,hg _ ht,rfl⟩
    have hs := (isPreconnected_Icc.image P hp).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
    exact fun t ht => hs ⟨t,ht,rfl⟩ ⟨0,by norm_num,rfl⟩
  have ca := cst a (by unfold a; fun_prop) ha
  have cb := cst b (by unfold b; fun_prop) hb
  have hab : a 2 = b 0 := by norm_num [a,b]
  have hba : b 2 = a 0 := by norm_num [a,b]
  let F := fun t => (f (a t)).2 - (f (b t)).2
  have hc : ContinuousOn F (Set.Icc (0:ℝ) 2) := by
    have h1 : Continuous a := by unfold a; fun_prop
    have h2 : Continuous b := by unfold b; fun_prop
    exact (hf.comp h1.continuousOn (fun t ht => ha t ht)).snd.sub
      (hf.comp h2.continuousOn (fun t ht => hb t ht)).snd
  have he : F 2 = - F 0 := by simp [F, hab, hba]
  have hz : 0 ∈ F '' Set.Icc (0:ℝ) 2 := by
    rcases le_total (F 0) 0 with h | h
    · exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hc ⟨h,by linarith⟩
    · exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2) hc ⟨by linarith,h⟩
  obtain ⟨t,ht,heq⟩ := hz
  have ht' : a t = b t := by
    apply hinj (ha t ht) (hb t ht)
    apply Prod.ext
    · rw [ca t ht, cb t ht, ← hab, ca 2 (by norm_num)]
    · exact sub_eq_zero.mp heq
  rcases le_total t 1 with h | h
  · have hu := congrArg Prod.snd ht'
    norm_num [a,b,max_eq_right (sub_nonpos.mpr h)] at hu
  · have hu := congrArg Prod.fst ht'
    norm_num [a,b,min_eq_right h] at hu

end Occlusion

open Occlusion

theorem OMA.solution : type_of% @OMA.S_mo_313997.main := by
  intro Y V hm hr L K hl hn hk hnk
  exact (Occlusion.constant hm hr shadow_nontrivial hl hn).trans
    (Occlusion.constant hm hr shadow_nontrivial hk hnk).symm
