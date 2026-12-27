import OMAReductions.R_arxiv_2511_03668_R3_H2_R1_H1_R2
import Mathlib

/-!
# Connected critical obstructions at squared distance ratio one half

We first prove the order bound for critical graphs with connected
complement. Our proof uses saturation of a finite set of color classes,
following the singleton exchanges of M. Stehlík, Critical graphs with
connected complements, JCTB 89 (2003), section 2.
https://www.sciencedirect.com/science/article/pii/S0095895603000698

Throughout the graph argument R is compatibility, including the diagonal.
A cover is encoded by arbitrary natural labels with compatible fibers.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos628.erdos_628.R2.H1.lean (via LTS Wiki)
-- Compare W5Gallai.two_mul_card_image_le on the count of singleton classes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21c2b026ac5e59fb8a5444591a93799448038630/reductions/arxiv-2511.03668.R3.H2.R1.H1.R2.lean

namespace OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H1_R1
open Finset

section Exchange
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {k : ℕ} {f g : V → ℕ} {x y z : V}

lemma one_iff (f : V → ℕ) (x : V) :
    x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) ↔ (∀ j₀, f j₀ = f x → j₀ = x) := by simp

lemma best_exists (h : ∃ f : V → ℕ, (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ (∀ j₀, f j₀ = f x → j₀ = x)) :
    ∃ f : V → ℕ, ((∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) ∧ (∀ e₀ : V → ℕ, (∀ i₀ j₀, e₀ i₀ = e₀ j₀ → R i₀ j₀) → (Finset.univ.image e₀).card = k → x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)) → (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)).card)) := by
  classical
  let Q := fun m : ℕ => ∃ f : V → ℕ, (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) ∧ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card = m
  have hQ : ∃ m, Q m := by
    obtain ⟨e,he,hk,hx⟩ := h
    exact ⟨_,e,he,hk,(one_iff _ _).mpr hx,rfl⟩
  obtain ⟨e,he,hk,hx,hn⟩ := Nat.find_spec hQ
  refine ⟨e,he,hk,hx,?_⟩
  intro c hc hkc hxc
  rw [hn]
  exact Nat.find_min' hQ ⟨c,hc,hkc,hxc,rfl⟩

/-- Recolor v by the singleton w. No new label is used. -/
lemma recolor (hr : ∀ ⦃i j⦄, R i j → R j i) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (w v : V)
    (hw : w ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) (hvw : R v w) :
    ∃ c : V → ℕ, (∀ i₀ j₀, c i₀ = c j₀ → R i₀ j₀) ∧ c v = f w ∧
      (∀ u, u ≠ v → c u = f u) ∧ univ.image c ⊆ univ.image f := by
  let c := fun i => if i = v then f w else f i
  have hsame (i : V) (hi : i ≠ v) : c i = f i := if_neg hi
  have hc : c v = f w := if_pos rfl
  refine ⟨c, ?_, hc, hsame, ?_⟩
  · intro i j he
    by_cases hi : i = v
    · subst i
      by_cases hj : j = v
      · subst j
        exact hf v v rfl
      rw [hc,hsame j hj] at he
      rw [(one_iff _ _).mp hw j he.symm]
      exact hvw
    by_cases hj : j = v
    · subst j
      rw [hsame i hi,hc] at he
      rw [(one_iff _ _).mp hw i he]
      exact hr hvw
    rw [hsame i hi,hsame j hj] at he
    exact hf i j he
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    by_cases h : i = v
    · subst i
      exact mem_image.mpr ⟨w,mem_univ _,hc.symm⟩
    exact mem_image.mpr ⟨i,mem_univ _,(hsame i h).symm⟩

lemma isolated_separate (hr : ∀ ⦃i j⦄, R i j → R j i) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card))
    (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (hk : (Finset.univ.image f).card = k) (hx : x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)))
    (hy : y ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) (hne : x ≠ y) : ¬ R x y := by
  intro hxy
  obtain ⟨c,hc,hcxy,hs,hle⟩ := recolor hr hf y x hy hxy
  have hsub : ¬univ.image f ⊆ univ.image c := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp (h (mem_image_of_mem f (mem_univ x)))
    by_cases he : i = x
    · subst i
      rw [hcxy] at hi
      exact hne ((one_iff _ _).mp hx y hi).symm
    rw [hs i he] at hi
    exact he ((one_iff _ _).mp hx _ hi)
  have hh := card_lt_card (show univ.image c ⊂ univ.image f from ⟨hle,hsub⟩)
  have := hmin c hc
  omega

set_option maxHeartbeats 850000 in
/-- A singleton other than the protected one can only meet a two-point
class. Moving that neighbor into the singleton class exposes its mate. -/
theorem exchange (hr : ∀ ⦃i j⦄, R i j → R j i) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card)) (hf : ((∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) ∧ (∀ e₀ : V → ℕ, (∀ i₀ j₀, e₀ i₀ = e₀ j₀ → R i₀ j₀) → (Finset.univ.image e₀).card = k → x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)) → (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)).card)))
    (hw : z ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) (hz : z ≠ x) (hv : y ≠ z) (ha : R y z) :
    ∃ (p : V) (c : V → ℕ), p ≠ y ∧ f p = f y ∧
      (∀ u, f u = f y → u = y ∨ u = p) ∧
      ((∀ i₀ j₀, c i₀ = c j₀ → R i₀ j₀) ∧ (Finset.univ.image c).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ∧ (∀ e₀ : V → ℕ, (∀ i₀ j₀, e₀ i₀ = e₀ j₀ → R i₀ j₀) → (Finset.univ.image e₀).card = k → x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)) → (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)).card)) ∧ p ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ∧
      ∀ u, u ≠ z → f u ≠ f y → ∀ j, c j = c u ↔ f j = f u := by
  obtain ⟨hf,hk,hx,hbest⟩ := hf
  have hy : y ∉ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) := fun h => isolated_separate hr hmin hf hk h hw hv ha
  have hyx : y ≠ x := fun h => hy (h.symm ▸ hx)
  obtain ⟨c,hc,hcz,hs,hsub⟩ := recolor hr hf z y hw ha
  have cost : (Finset.univ.image c).card = k := le_antisymm ((card_le_card hsub).trans hk.le) (hmin c hc)
  have pair : c y = c z := hcz.trans (hs z hv.symm).symm
  have nz : z ∉ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) := fun h => hv ((one_iff _ _).mp h y pair)
  have ny : y ∉ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) := fun h => hv.symm ((one_iff _ _).mp h z pair.symm)
  have fixed (u : V) (huz : u ≠ z) (hu : f u ≠ f y) (j : V) :
      c j = c u ↔ f j = f u := by
    rw [hs u (fun h => hu (congrArg f h))]
    by_cases hj : j = y
    · subst j
      rw [hcz]
      exact iff_of_false (fun h => huz ((one_iff _ _).mp hw _ h.symm)) (Ne.symm hu)
    rw [hs j hj]
  have hxy : f x ≠ f y := fun h => hyx ((one_iff _ _).mp hx _ h.symm)
  have hcx : x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) :=
    (one_iff _ _).mpr fun j hj => (one_iff _ _).mp hx j ((fixed x hz.symm hxy j).mp hj)
  have hle := hbest c hc cost hcx
  have split (u : V) (hu : u ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀))) : u ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).erase z ∨ f u = f y := by
    by_cases he : f u = f y
    · exact Or.inr he
    have huz : u ≠ z := by rintro rfl; exact nz hu
    left
    exact mem_erase.mpr ⟨huz,(one_iff _ _).mpr fun j hj =>
      (one_iff _ _).mp hu _ ((fixed u huz he j).mpr hj)⟩
  have hlt := (card_erase_lt_of_mem hw).trans_le hle
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hpy := (split p hp).resolve_left hp'
  have pne : p ≠ y := by rintro rfl; exact ny hp
  have mates (u : V) (h : f u = f y) : u = y ∨ u = p := by
    by_cases hu : u = y
    · exact Or.inl hu
    right
    apply (one_iff _ _).mp hp
    rw [hs u hu,hs p pne,h,hpy]
  have hsub' : (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ⊆ insert p ((Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).erase z) := by
    intro u hu
    rcases split u hu with h | h
    · exact mem_insert_of_mem h
    rcases mates u h with rfl | rfl
    · exact (ny hu).elim
    · exact mem_insert_self .. 
  have heq : (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card :=
    (card_le_card hsub').trans ((card_insert_le ..).trans
      (le_of_eq (card_erase_add_one hw)))
  exact ⟨p,c,pne,hpy,mates,⟨hc,cost,hcx,fun e he hk' hx' => heq.trans (hbest e he hk' hx')⟩,
    hp,fixed⟩

set_option maxHeartbeats 1500000 in
/-- A finite saturation argument in place of a shortest alternating
path. Every second-cover class meeting T must have a possible singleton
there. A crossing edge would then allow the first-cover class outside T
to be added in its entirety. -/
theorem exchange_singleton (hr : ∀ ⦃i j⦄, R i j → R j i) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card))
    (hf : ((∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) ∧ (∀ e₀ : V → ℕ, (∀ i₀ j₀, e₀ i₀ = e₀ j₀ → R i₀ j₀) → (Finset.univ.image e₀).card = k → x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)) → (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)).card))) (hg : (∀ i₀ j₀, g i₀ = g j₀ → R i₀ j₀))
    (hz : z ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) (hne : z ≠ x) :
    ∃ T : Finset V, (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T) ∧ (∀ i₀ ∈ T, ∀ j₀, g j₀ = g i₀ → j₀ ∈ T) ∧ z ∈ T ∧ x ∉ T := by
  classical
  let P := fun T : Finset V =>
    (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T) ∧ z ∈ T ∧ x ∉ T ∧
    ∀ i ∈ T, ∃ (w : V) (b : V → ℕ), w ∈ T ∧ g w = g i ∧
      ((∀ i₀ j₀, b i₀ = b j₀ → R i₀ j₀) ∧ (Finset.univ.image b).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀)) ∧ (∀ e₀ : V → ℕ, (∀ i₀ j₀, e₀ i₀ = e₀ j₀ → R i₀ j₀) → (Finset.univ.image e₀).card = k → x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)) → (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)).card)) ∧ w ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀)) ∧
      ∀ a, a ∉ T → ∀ j, b j = b a ↔ f j = f a
  have hstart : P {z} := by
    refine ⟨?_,mem_singleton_self _,fun h => hne (mem_singleton.mp h).symm,?_⟩
    · intro i hi j h
      obtain rfl := mem_singleton.mp hi
      exact mem_singleton.mpr ((one_iff _ _).mp hz _ h)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨_,f,mem_singleton_self _,rfl,hf,hz,fun _ _ _ => Iff.rfl⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨{z},mem_filter.mpr ⟨mem_univ _,hstart⟩⟩
  obtain ⟨hclosed,hzT,hxT,hreach⟩ := (mem_filter.mp hT).2
  refine ⟨T,hclosed,?_,hzT,hxT⟩
  intro i hi y hy
  by_contra hyT
  obtain ⟨w,b,hw,hwi,hb,hw',hfixed⟩ := hreach i hi
  have hwy : y ≠ w := by rintro rfl; exact hyT hw
  have hwx : w ≠ x := by rintro rfl; exact hxT hw
  obtain ⟨p,c,hpy,hbp,hpair,hc,hcp,hfix⟩ :=
    exchange hr hmin hb hw' hwx hwy (hg y w (hy.trans hwi.symm))
  have hp : f p = f y := (hfixed y hyT p).mp hbp
  have hpT : p ∉ T := fun h => hyT (hclosed p h y hp.symm)
  have hpX : p ≠ x := by
    intro h
    apply hpy
    rw [h]
    exact ((one_iff _ _).mp hf.2.2.1 _ (hp.symm.trans (congrArg f h))).symm
  have hyX : y ≠ x := by
    intro h
    apply hpy
    rw [h]
    exact (one_iff _ _).mp hf.2.2.1 _ (hp.trans (congrArg f h))
  let U := insert y (insert p T)
  have hmem (j : V) : j ∈ U ↔ j = y ∨ j = p ∨ j ∈ T := by simp only [U,mem_insert]
  have hTU : T ⊆ U := fun j hj => (hmem j).mpr (.inr (.inr hj))
  have hnew : P U := by
    refine ⟨?_,hTU hzT,fun h => ?_,?_⟩
    · intro j hj a heq
      rcases (hmem j).mp hj with rfl | rfl | hj
      · exact (hmem a).mpr ((hpair a ((hfixed _ hyT _).mpr heq)).imp_right Or.inl)
      · exact (hmem a).mpr ((hpair a ((hfixed _ hyT _).mpr (heq.trans hp))).imp_right Or.inl)
      · exact hTU (hclosed _ hj _ heq)
    · rcases (hmem x).mp h with h|h|h
      · exact hyX h.symm
      · exact hpX h.symm
      · exact hxT h
    intro j hj
    rcases (hmem j).mp hj with rfl | rfl | hj
    · exact ⟨w,b,hTU hw,hwi.trans hy.symm,hb,hw',fun a ha =>
        hfixed _ (fun h => ha (hTU h))⟩
    · refine ⟨_,c,(hmem _).mpr (.inr (.inl rfl)),rfl,hc,hcp,?_⟩
      intro a ha t
      have han : b a ≠ b y := fun h => ha ((hmem a).mpr ((hpair a h).imp_right Or.inl))
      have haw : a ≠ w := by rintro rfl; exact ha (hTU hw)
      exact (hfix _ haw han t).trans (hfixed a (fun h => ha (hTU h)) t)
    · obtain ⟨v,e,hv,hvj,he,hev,hfix'⟩ := hreach j hj
      exact ⟨v,e,hTU hv,hvj,he,hev,fun a ha => hfix' _ (fun h => ha (hTU h))⟩
  have hh := hmax U (mem_filter.mpr ⟨mem_univ _,hnew⟩)
  have hlt : T ⊂ U := ⟨hTU,fun h => hyT (h (mem_insert_self ..))⟩
  exact (card_lt_card hlt).not_ge hh

lemma separation_cost (T : Finset V) (f : V → ℕ) (hT : (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T)) :
    (T.image f).card + ((univ \ T).image f).card = (Finset.univ.image f).card := by
  have hdis : Disjoint (T.image f) ((univ \ T).image f) := by
    apply disjoint_left.mpr
    intro i h1 h2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    obtain ⟨y,hy,he⟩ := mem_image.mp h2
    exact (mem_sdiff.mp hy).2 (hT _ hx _ he)
  rw [← card_union_of_disjoint hdis,← image_union,union_sdiff_of_subset (subset_univ T)]

set_option maxHeartbeats 600000 in
lemma splice (T : Finset V) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (hg : (∀ i₀ j₀, g i₀ = g j₀ → R i₀ j₀))
    (ht : (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T)) (ht' : (∀ i₀ ∈ T, ∀ j₀, g j₀ = g i₀ → j₀ ∈ T)) :
    ∃ c : V → ℕ, (∀ i₀ j₀, c i₀ = c j₀ → R i₀ j₀) ∧
      (Finset.univ.image c).card = (T.image f).card + ((univ \ T).image g).card ∧
      (∀ v ∈ T, v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ↔ v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) ∧
      (∀ v ∉ T, v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ↔ v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, g j₀ = g x₀ → j₀ = x₀))) := by
  let c := fun i => if i ∈ T then 2*f i else 2*g i+1
  have cin (i) (hi : i ∈ T) (j) : c j = c i ↔ f j = f i := by
    dsimp only [c]
    rw [if_pos hi]
    by_cases hj : j ∈ T
    · rw [if_pos hj]; omega
    rw [if_neg hj]
    have he : f j ≠ f i := fun h => hj (ht i hi j h)
    omega
  have cout (i) (hi : i ∉ T) (j) : c j = c i ↔ g j = g i := by
    dsimp only [c]
    rw [if_neg hi]
    by_cases hj : j ∈ T
    · rw [if_pos hj]
      have he : g j ≠ g i := fun h => hi (ht' j hj i h.symm)
      omega
    rw [if_neg hj]; omega
  have hc : (∀ i₀ j₀, c i₀ = c j₀ → R i₀ j₀) := by
    intro j i he
    by_cases hi : i ∈ T
    · exact hf j i ((cin i hi j).mp he)
    exact hg j i ((cout i hi j).mp he)
  refine ⟨c,hc,?_,?_,?_⟩
  · have htC : (∀ i₀ ∈ T, ∀ j₀, c j₀ = c i₀ → j₀ ∈ T) := fun i hi j he => ht i hi j ((cin i hi j).mp he)
    have h1 : T.image c = (T.image f).image (fun n => 2*n) := by
      rw [image_image]
      exact image_congr fun i hi => if_pos hi
    have h2 : (univ \ T).image c = ((univ \ T).image g).image (fun n => 2*n+1) := by
      rw [image_image]
      exact image_congr fun i hi => if_neg (mem_sdiff.mp hi).2
    rw [← separation_cost T c htC,h1,h2,card_image_of_injective _ (show Function.Injective (fun n : ℕ => 2*n) by intros a b h; dsimp at h; omega),
      card_image_of_injective _ (show Function.Injective (fun n : ℕ => 2*n+1) by
        intros a b h; dsimp at h; omega)]
  · intro v hv
    rw [one_iff,one_iff]
    exact forall_congr' fun j => imp_congr_left (cin v hv j)
  · intro v hv
    rw [one_iff,one_iff]
    exact forall_congr' fun j => imp_congr_left (cout v hv j)

lemma mix (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card)) (T : Finset V) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (hg : (∀ i₀ j₀, g i₀ = g j₀ → R i₀ j₀))
    (hk : (Finset.univ.image f).card = k) (hk' : (Finset.univ.image g).card = k) (ht : (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T)) (ht' : (∀ i₀ ∈ T, ∀ j₀, g j₀ = g i₀ → j₀ ∈ T)) :
    (T.image f).card = (T.image g).card ∧
    ∃ c : V → ℕ, (∀ i₀ j₀, c i₀ = c j₀ → R i₀ j₀) ∧ (Finset.univ.image c).card = k ∧
      (∀ v ∈ T, v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ↔ v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) ∧
      (∀ v ∉ T, v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)) ↔ v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, g j₀ = g x₀ → j₀ = x₀))) := by
  obtain ⟨c,hc,hcost,hin,hout⟩ := splice T hf hg ht ht'
  obtain ⟨e,he,hcost',_⟩ := splice T hg hf ht' ht
  have := hmin c hc
  have h := hmin e he
  have h1 := separation_cost T f ht
  have h2 := separation_cost T g ht'
  exact ⟨by omega,c,hc,by omega,hin,hout⟩

set_option maxHeartbeats 1200000 in
/-- In an optimal cover with as few singletons as possible, one
singleton can be moved along any edge while keeping all the others. -/
theorem slide (hr : ∀ ⦃i j⦄, R i j → R j i) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card))
    (hc : (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = k ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀))) (hxy : R x y) (hne : x ≠ y)
    (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (hk : (Finset.univ.image f).card = k) (hx : x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)))
    (hext : ∀ e : V → ℕ, (∀ i₀ j₀, e i₀ = e j₀ → R i₀ j₀) → (Finset.univ.image e).card = k → (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e j₀ = e x₀ → j₀ = x₀)).card) :
    ∃ b : V → ℕ, (∀ i₀ j₀, b i₀ = b j₀ → R i₀ j₀) ∧ (Finset.univ.image b).card = k ∧ y ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀)) ∧
      (∀ z ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)), z ≠ x → z ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀))) ∧ (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card := by
  classical
  obtain ⟨g,hg⟩ := best_exists (R := R) (k := k) (x := y) (hc y)
  have hfx : ((∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)) ∧ (∀ e₀ : V → ℕ, (∀ i₀ j₀, e₀ i₀ = e₀ j₀ → R i₀ j₀) → (Finset.univ.image e₀).card = k → x ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)) → (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, e₀ j₀ = e₀ x₀ → j₀ = x₀)).card)) := ⟨hf,hk,hx,fun e he he' _ => hext e he he'⟩
  let D := fun i : V => ∀ S : Finset V, (∀ i₀ ∈ S, ∀ j₀, f j₀ = f i₀ → j₀ ∈ S) → (∀ i₀ ∈ S, ∀ j₀, g j₀ = g i₀ → j₀ ∈ S) → (x ∈ S ↔ i ∈ S)
  let T := univ.filter D
  have memT (i : V) : i ∈ T ↔ D i := by simp [T]
  have ht : x ∈ T := (memT x).mpr fun _ _ _ => Iff.rfl
  have hfT : (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T) := by
    intro i hi j he
    apply (memT j).mpr
    intro S hs hs'
    exact ((memT i).mp hi S hs hs').trans
      ⟨fun h => hs _ h _ he,fun h => hs _ h _ he.symm⟩
  have hgT : (∀ i₀ ∈ T, ∀ j₀, g j₀ = g i₀ → j₀ ∈ T) := by
    intro i hi j he
    apply (memT j).mpr
    intro S hs hs'
    exact ((memT i).mp hi S hs hs').trans
      ⟨fun h => hs' _ h _ he,fun h => hs' _ h _ he.symm⟩
  have hy : y ∈ T := by
    by_contra hy
    obtain ⟨_,e,he,he',hin,hout⟩ := mix hmin T hf hg.1 hk hg.2.1 hfT hgT
    exact isolated_separate hr hmin he he' ((hin _ ht).mpr hx)
      ((hout _ hy).mpr hg.2.2.1) hne hxy
  have houtside (v : V) (hv : v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))) (hvx : v ≠ x) : v ∉ T := by
    obtain ⟨S,h1,h2,h3,h4⟩ := exchange_singleton hr hmin hfx hg.1 hv hvx
    exact fun h => h4 (((memT v).mp h S h1 h2).mpr h3)
  have honly (v : V) (hv : v ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, g j₀ = g x₀ → j₀ = x₀))) (hvt : v ∈ T) : v = y := by
    by_contra hne'
    obtain ⟨S,h1,h2,h3,h4⟩ := exchange_singleton hr hmin hg hf hv hne'
    exact h4 (((memT y).mp hy S h2 h1).mp (((memT v).mp hvt S h2 h1).mpr h3))
  obtain ⟨_,b,hb,hb',hin,hout⟩ := mix hmin T hg.1 hf hg.2.1 hk hgT hfT
  refine ⟨b,hb,hb',(hin _ hy).mpr hg.2.2.1,fun v hv hvx =>
    (hout _ (houtside v hv hvx)).mpr hv,?_⟩
  have hsub : (Finset.univ.filter (fun x₀ => ∀ j₀, b j₀ = b x₀ → j₀ = x₀)) ⊆ insert y ((Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).erase x) := by
    intro v hv
    by_cases hvt : v ∈ T
    · exact mem_insert.mpr (.inl (honly v ((hin _ hvt).mp hv) hvt))
    have hvx : v ≠ x := by rintro rfl; exact hvt ht
    exact mem_insert_of_mem (mem_erase.mpr ⟨hvx,(hout _ hvt).mp hv⟩)
  exact (card_le_card hsub).trans ((card_insert_le ..).trans (le_of_eq (card_erase_add_one hx)))

/-- The order bound follows as soon as at most one vertex lies
alone in its color class. -/
lemma count_fibers (f : V → ℕ) (h : (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ 1) :
    2*(Finset.univ.image f).card ≤ Fintype.card V + 1 := by
  let U := univ.image f
  let S := (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀))
  have hc (i : ℕ) (hi : i ∈ U) :
      2 ≤ (univ.filter (fun v => f v = i)).card + (if i ∈ S.image f then 1 else 0) := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    have hv : v ∈ univ.filter (fun a => f a = f v) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hpos := card_pos.mpr ⟨v,hv⟩
    by_cases h1 : (univ.filter (fun a => f a = f v)).card ≤ 1
    · have hs : v ∈ S := (one_iff _ _).mpr fun j hj =>
        card_le_one.mp h1 _ (mem_filter.mpr ⟨mem_univ _,hj⟩) _ hv
      rw [if_pos (mem_image_of_mem f hs)]
      omega
    omega
  have hsum := sum_le_sum hc
  have hw : (U.filter (fun i => i ∈ S.image f)).card ≤ 1 := by
    refine (card_le_card (show U.filter (fun i => i ∈ S.image f) ⊆ S.image f from
      fun i hi => (mem_filter.mp hi).2)).trans ?_
    exact card_image_le.trans h
  have hu : Fintype.card V = ∑ i ∈ U, (univ.filter (fun v => f v = i)).card := by
    simpa only [card_univ] using card_eq_sum_card_image f univ
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← hu,← card_filter] at hsum
  change 2*U.card ≤ _
  simpa only [Nat.cast_id, Nat.mul_comm] using hsum.trans (Nat.add_le_add le_rfl hw)

set_option maxHeartbeats 900000 in
/-- Gallai's bound in clique-cover form. The last hypothesis says
every vertex can be singled out by an optimal cover. -/
theorem gallai [Nonempty V] (hr : ∀ ⦃i j⦄, R i j → R j i)
    (hconn : ∀ T : Finset V, T.Nonempty → (∀ i ∈ T, ∀ j, R i j → j ∈ T) → T = univ)
    (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card)) (hc : (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = k ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀))) :
    2*k ≤ Fintype.card V + 1 := by
  classical
  let Q := fun n : ℕ => ∃ f : V → ℕ, (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀) ∧ (Finset.univ.image f).card = k ∧ (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card = n
  have hQ : ∃ n, Q n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨f,hf,hk,_⟩ := hc v
    exact ⟨_,f,hf,hk,rfl⟩
  obtain ⟨f,hf,hk,hs⟩ := Nat.find_spec hQ
  have hsmall : (Finset.univ.filter (fun x₀ => ∀ j₀, f j₀ = f x₀ → j₀ = x₀)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx z hz
    by_contra hne
    let T := univ.filter (fun y => y ≠ z ∧ ∃ e : V → ℕ,
      (∀ i₀ j₀, e i₀ = e j₀ → R i₀ j₀) ∧ (Finset.univ.image e).card = k ∧ y ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e j₀ = e x₀ → j₀ = x₀)) ∧ z ∈ (Finset.univ.filter (fun x₀ => ∀ j₀, e j₀ = e x₀ → j₀ = x₀)) ∧ (Finset.univ.filter (fun x₀ => ∀ j₀, e j₀ = e x₀ → j₀ = x₀)).card = Nat.find hQ)
    have hx' : x ∈ T := mem_filter.mpr ⟨mem_univ _,hne,f,hf,hk,hx,hz,hs⟩
    have hT : T = univ := by
      refine hconn T ⟨x,hx'⟩ ?_
      intro a ha b hab
      by_cases he : a = b
      · exact he ▸ ha
      obtain ⟨haz,e,hoe,hke,hae,hze,hse⟩ := (mem_filter.mp ha).2
      have hbz : b ≠ z := by
        intro h
        subst b
        exact isolated_separate hr hmin hoe hke hae hze haz hab
      have hopt (c : V → ℕ) (hco : (∀ i₀ j₀, c i₀ = c j₀ → R i₀ j₀)) (hck : (Finset.univ.image c).card = k) : (Finset.univ.filter (fun x₀ => ∀ j₀, e j₀ = e x₀ → j₀ = x₀)).card ≤ (Finset.univ.filter (fun x₀ => ∀ j₀, c j₀ = c x₀ → j₀ = x₀)).card :=
        hse.le.trans (Nat.find_min' hQ ⟨c,hco,hck,rfl⟩)
      obtain ⟨c,hco,hck,hbc,hfix,hs'⟩ := slide hr hmin hc hab he hoe hke hae hopt
      have heq := (le_antisymm hs' (hopt c hco hck)).trans hse
      exact mem_filter.mpr ⟨mem_univ _,hbz,c,hco,hck,hbc,hfix z hze haz.symm,heq⟩
    have hzT : z ∈ T := hT.symm ▸ mem_univ z
    exact (mem_filter.mp hzT).2.1 rfl
  exact hk ▸ count_fibers f hsmall

end Exchange

section Extraction
variable {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}

/-- Pick the least number of vertices that still cannot be covered
by m cliques. Every one can be isolated with exactly m+1 colors. -/
theorem critical_subset (R : V → V → Prop) (hrefl : ∀ i, R i i)
    (m : ℕ) (hm : 0 < m) (hbad : ¬ ∃ f : V → Fin m, ∀ i j, f i = f j → R i j) :
    ∃ S : Finset V, S.Nonempty ∧
      (∀ c : S → ℕ, (∀ i j : S, c i = c j → R i.val j.val) → m+1 ≤ (univ.image c).card) ∧
      ∀ x : S, ∃ c : S → ℕ, (∀ i j : S, c i = c j → R i.val j.val) ∧
        (univ.image c).card = m+1 ∧ ∀ i : S, c i = c x → i = x := by
  classical
  let Bad := fun S : Finset V => ¬ ∃ c : V → Fin m,
      ∀ i ∈ S, ∀ j ∈ S, c i = c j → R i j
  have hu : Bad univ := by
    rintro ⟨c,hc⟩
    exact hbad ⟨c,fun i j => hc _ (mem_univ i) _ (mem_univ j)⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image (univ.filter Bad) Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hs := (mem_filter.mp hS).2
  have hne : S.Nonempty := by
    by_contra! h
    apply hs
    exact ⟨fun _ => ⟨0,hm⟩,by simp [h]⟩
  have hlow (c : S → ℕ) (hc : ∀ i j : S, c i = c j → R i.val j.val) :
      m+1 ≤ (univ.image c).card := by
    by_contra! h
    let T := univ.image c
    let lift := fun i : S => (⟨c i,mem_image_of_mem _ (mem_univ i)⟩ : T)
    let g := fun i : S => (⟨(T.equivFin (lift i)).val,
      (T.equivFin (lift i)).isLt.trans_le (show T.card ≤ m from Nat.lt_succ_iff.mp h)⟩ : Fin m)
    apply hs
    refine ⟨fun i => if hi : i ∈ S then g ⟨i,hi⟩ else ⟨0,hm⟩,?_⟩
    intro i hi j hj he
    simp only [dif_pos hi,dif_pos hj] at he
    apply hc ⟨i,hi⟩ ⟨j,hj⟩
    have h1 : T.equivFin (lift ⟨i,hi⟩) = T.equivFin (lift ⟨j,hj⟩) :=
      Fin.ext (congrArg (fun z : Fin m => z.val) he)
    exact congrArg Subtype.val (T.equivFin.injective h1)
  refine ⟨S,hne,hlow,?_⟩
  intro x
  have hv : ¬ Bad (S.erase x.val) := fun h =>
    (card_erase_lt_of_mem x.property).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨c,hc⟩ := not_not.mp hv
  let f := fun i : S => if i = x then m else (c i.val).val
  have hlt (i : S) (hi : i ≠ x) : f i < m := by
    dsimp [f]
    rw [if_neg hi]
    exact (c i.val).isLt
  have hx : f x = m := if_pos rfl
  have hfx (i : S) (hi : f i = f x) : i = x := by
    by_contra h
    exact (hlt i h).ne (hi.trans hx)
  have hf (i j : S) (he : f i = f j) : R i.val j.val := by
    by_cases hi : i = x
    · have hj := hfx j (he.symm.trans (congrArg f hi))
      rw [hi,hj]
      exact hrefl _
    have hj : j ≠ x := fun h => hi (hfx i (he.trans (congrArg f h)))
    apply hc _ (mem_erase.mpr ⟨fun h => hi (Subtype.ext h),i.property⟩)
      _ (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩)
    apply Fin.ext
    simpa only [f,if_neg hi,if_neg hj] using he
  have hsub : univ.image f ⊆ Finset.range (m+1) := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    by_cases h : v = x
    · rw [h,hx]; omega
    exact (hlt v h).trans (Nat.lt_succ_self _)
  refine ⟨f,hf,le_antisymm ?_ (hlow f hf),hfx⟩
  simpa using card_le_card hsub

/-- Finite subsets constant on each compatible pair are precisely
unions of the components of a finite partition. -/
theorem partition_components (R : V → V → Prop) (hr : ∀ ⦃i j⦄, R i j → R j i) :
    ∃ (I : Type) (_ : Fintype I) (p : V → I), Function.Surjective p ∧
      (∀ i j, R i j → p i = p j) ∧
      ∀ i j, p i = p j → ∀ T : Finset V, (∀ a ∈ T, ∀ b, R a b → b ∈ T) →
        (i ∈ T ↔ j ∈ T) := by
  classical
  let C := fun i : V => univ.filter fun j =>
    ∀ T : Finset V, (∀ a ∈ T, ∀ b, R a b → b ∈ T) → (i ∈ T ↔ j ∈ T)
  let I := (univ.image C : Finset (Finset V))
  let p := fun i : V => (⟨C i,mem_image_of_mem _ (mem_univ i)⟩ : I)
  refine ⟨I, inferInstance,p,?_,?_,?_⟩
  · intro t
    obtain ⟨i,_,hi⟩ := mem_image.mp t.property
    exact ⟨i,Subtype.ext hi⟩
  · intro i j hij
    apply Subtype.ext
    change C i = C j
    ext y
    simp only [C, mem_filter,mem_univ,true_and]
    refine forall_congr' fun T => forall_congr' fun h => ?_
    exact iff_congr ⟨fun hi => h _ hi _ hij,fun hj => h _ hj _ (hr hij)⟩ Iff.rfl
  · intro i j he
    have hij : C i = C j := congrArg Subtype.val he
    have h : j ∈ C i := by
      rw [hij]
      exact mem_filter.mpr ⟨mem_univ _,fun _ _ => Iff.rfl⟩
    exact (mem_filter.mp h).2

end Extraction

section Projection
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {R : V → V → Prop} {k : ℕ} {f : V → ℕ} (p : V → I)
variable (hmap : ∀ i j, R i j → p i = p j)

lemma image_fiber (a : I) (f : V → ℕ) :
    (univ.filter (fun i => p i = a)).image f =
      univ.image (fun i : {v // p v = a} => f i.val) := by
  ext u
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨x,(mem_filter.mp hx).2⟩, mem_univ _,rfl⟩
  intro h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _, x.property⟩,rfl⟩

include hmap in
theorem cost_sum [Fintype I] (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) :
    (∑ a, (univ.image (fun i : {v // p v = a} => f i.val)).card) = (Finset.univ.image f).card := by
  let A := fun a => univ.image (fun i : {v // p v = a} => f i.val)
  have hdis : ((univ : Finset I) : Set I).PairwiseDisjoint A := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro l ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    exact hne (i.property.symm.trans ((hmap _ _ (hf i.val j.val he.symm)).trans j.property))
  have heq : univ.biUnion A = univ.image f := by
    ext l
    constructor
    · intro h
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (mem_univ i.val)
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨p i,mem_univ _,mem_image.mpr ⟨⟨i,rfl⟩,mem_univ _,rfl⟩⟩
  exact (card_biUnion hdis).symm.trans (congrArg Finset.card heq)

include hmap in
lemma fiber_closed (a : I) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) :
    let T := univ.filter (fun i => p i = a)
    (∀ i₀ ∈ T, ∀ j₀, f j₀ = f i₀ → j₀ ∈ T) := by
  intro T i hi j he
  exact mem_filter.mpr ⟨mem_univ _,(hmap j i (hf j i he)).trans (mem_filter.mp hi).2⟩

set_option maxHeartbeats 800000 in
include hmap in
/-- A minimum cover restricts to a minimum cover on every component. -/
theorem fiber_minimum (a : I) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (hk : (Finset.univ.image f).card = k) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card))
    (c : {v // p v = a} → ℕ) (hc : ∀ i j, c i = c j → R i.val j.val) :
    (univ.image (fun i : {v // p v = a} => f i.val)).card ≤ (Finset.univ.image c).card := by
  let T := univ.filter (fun i => p i = a)
  let g := fun i => if hi : p i = a then 2*c ⟨i,hi⟩ else 2*f i+1
  have hg : (∀ i₀ j₀, g i₀ = g j₀ → R i₀ j₀) := by
    intro i j he
    dsimp only [g] at he
    by_cases hi : p i = a <;> by_cases hj : p j = a
    · rw [dif_pos hi,dif_pos hj] at he
      exact hc ⟨i,hi⟩ ⟨j,hj⟩ (by omega)
    · rw [dif_pos hi,dif_neg hj] at he
      omega
    · rw [dif_neg hi,dif_pos hj] at he
      omega
    · rw [dif_neg hi,dif_neg hj] at he
      exact hf i j (by omega)
  have h1 : T.image g = (univ.image c).image (fun n => 2*n) := by
    dsimp only [T]
    rw [image_fiber, image_image]
    apply image_congr
    intro i _
    exact dif_pos i.property
  have h2 : (univ \ T).image g = ((univ \ T).image f).image (fun n => 2*n+1) := by
    rw [image_image]
    apply image_congr
    intro i hi
    exact dif_neg (show p i ≠ a from fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have cc := separation_cost T g (fiber_closed p hmap a hg)
  rw [h1,h2] at cc
  have cf := separation_cost T f (fiber_closed p hmap a hf)
  have hlo := hmin g hg
  have b1 := card_image_le (s := univ.image c) (f := fun n : ℕ => 2*n)
  have b2 := card_image_le (s := (univ \ T).image f) (f := fun n : ℕ => 2*n+1)
  rw [← image_fiber]
  change (T.image f).card ≤ _
  omega

include hmap in
lemma fiber_critical (a : I) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀)) (hk : (Finset.univ.image f).card = k)
    (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card)) (hc : (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = k ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀))) (x : {v // p v = a}) :
    ∃ c : {v // p v = a} → ℕ, (∀ i j, c i = c j → R i.val j.val) ∧
      (Finset.univ.image c).card = (univ.image (fun i : {v // p v = a} => f i.val)).card ∧
      (∀ j₀, c j₀ = c x → j₀ = x) := by
  obtain ⟨g,hg,hgk,hgx⟩ := hc x.val
  have h1 := (mix hmin (univ.filter (fun i => p i = a)) hg hf hgk hk
    (fiber_closed p hmap a hg) (fiber_closed p hmap a hf)).1
  rw [image_fiber,image_fiber] at h1
  exact ⟨fun i => g i.val,fun i j => hg i.val j.val,h1,fun i hi => Subtype.ext (hgx _ hi)⟩

include hmap in
lemma fiber_connected
    (hcomp : ∀ i j, p i = p j → ∀ T : Finset V, (∀ a ∈ T, ∀ b, R a b → b ∈ T) →
        (i ∈ T ↔ j ∈ T)) (a : I)
    (T : Finset {v // p v = a}) (he : T.Nonempty)
    (hcl : ∀ i ∈ T, ∀ j : {v // p v = a}, R i.val j.val → j ∈ T) : T = univ := by
  let U := T.image Subtype.val
  have hU (i) (hi : i ∈ U) (j) (hij : R i j) : j ∈ U := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have hp : p j = a := (hmap _ _ hij).symm.trans u.property
    exact mem_image.mpr ⟨⟨j,hp⟩,hcl _ hu ⟨j,hp⟩ hij,rfl⟩
  obtain ⟨i,hi⟩ := he
  apply eq_univ_of_forall
  intro j
  have hj : j.val ∈ U :=
    (hcomp _ _ (i.property.trans j.property.symm) U hU).mp (mem_image_of_mem _ hi)
  obtain ⟨v,hv,hvj⟩ := mem_image.mp hj
  exact (show v = j from Subtype.ext hvj) ▸ hv

set_option maxHeartbeats 800000 in
include hmap in
/-- Numerical restrictions on the cost of one component. The extra
point is needed to certify the shifted Gram matrix later. -/
theorem component_size (hr : ∀ ⦃i j⦄, R i j → R j i)
    (hcomp : ∀ i j, p i = p j → ∀ T : Finset V, (∀ a ∈ T, ∀ b, R a b → b ∈ T) →
        (i ∈ T ↔ j ∈ T)) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀))
    (d : ℕ) (hd : d ≤ 63) (hn : Fintype.card V ≤ 2*d+2)
    (hk : (Finset.univ.image f).card = d+2) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → d+2 ≤ (Finset.univ.image c₀).card)) (hc : (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = d+2 ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀)))
    (a : I) (ha : ∃ v, p v = a) :
    let m := (univ.image (fun i : {v // p v = a} => f i.val)).card
    let n := Fintype.card {v // p v = a}
    1 ≤ m ∧ m ≤ 64 ∧ 2*m ≤ n+1 ∧ n ≤ m+63 ∧ ∃ v, p v ≠ a := by
  intro m n
  obtain ⟨v,hv⟩ := ha
  let W := {v // p v = a}
  letI : Nonempty W := ⟨⟨v,hv⟩⟩
  let r := fun i j : W => R i.val j.val
  have hpos : 0 < m := card_pos.mpr ⟨f v,mem_image.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩⟩
  have hcount : 2*m ≤ n+1 := gallai (R := r) (k := m) (fun _ _ h => hr h)
    (fiber_connected p hmap hcomp a)
    (fiber_minimum p hmap a hf hk hmin) (fiber_critical p hmap a hf hk hmin hc)
  have hnle : n ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun i : W => i.val) Subtype.val_injective
  let T := univ.filter (fun i => p i = a)
  have hcT : T.card = n := by
    simpa only [T,n] using (Fintype.card_subtype (fun i => p i = a)).symm
  have h1 := separation_cost T f (fiber_closed p hmap a hf)
  have hm : (T.image f).card = m := congrArg Finset.card (image_fiber p a f)
  have h2 : ((univ \ T).image f).card ≤ (univ \ T).card := card_image_le
  have h3 := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ] at h3
  refine ⟨hpos,by omega,hcount,by omega,?_⟩
  by_contra! h
  have hT : T = univ := eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,h i⟩
  rw [hT] at hm
  omega

end Projection

open Matrix
open OMA.R_arxiv_2511_03668_R3_H2_R1 (affine_rank distance_form)
open OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2 (null_rank ker_mul on_fiber fiber_count)

-- Source: https://github.com/Antimony67/open-math-agents/blob/a4e5a0a0eaf52475adb1f74bbbbdc1e9cc4871c7/reductions/arxiv-2511.03668.R3.H2.R1.H2.R2.lean
-- Same positive semidefinite rank estimate as in our larger-order branch.
section Refinement
variable {V : Type} [Fintype V]

/-- A positive semidefinite form with an affine expansion of this
type has rank at most d+1. The two affine terms cost only one rank. -/
theorem psd_affine_rank {d : ℕ} (M : Matrix V V ℝ) (q r : V → ℝ) (u v : V → Fin d → ℝ)
    (he : ∀ i j, M i j = q i + r j + ∑ l, u i l * v j l) (hp : M.PosSemidef) :
    M.rank ≤ d+1 := by
  classical
  let L : Matrix (Option (Fin d)) V ℝ :=
    Matrix.of fun i j => Option.elim i 1 (v j)
  have hle : LinearMap.ker L.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    intro x hx
    change L *ᵥ x = 0 at hx
    have hx0 : ∑ j, x j = 0 := by
      simpa [L,Matrix.mulVec,dotProduct] using congrFun hx none
    have hx1 (l : Fin d) : ∑ j, v j l * x j = 0 := by
      simpa [L,Matrix.mulVec,dotProduct] using congrFun hx (some l)
    have hx2 (i : V) :
        ∑ j, (∑ l, u i l * v j l) * x j = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum,hx1]
    have hy (i : V) : (M *ᵥ x) i = ∑ j, r j * x j := by
      simp only [Matrix.mulVec,dotProduct,he,add_mul,Finset.sum_add_distrib,hx2,
        ← Finset.mul_sum, hx0,mul_zero,zero_add,add_zero]
    have hz : star x ⬝ᵥ (M *ᵥ x) = 0 := by
      simp only [dotProduct,hy,star_trivial,← Finset.sum_mul,hx0,zero_mul]
    exact (hp.dotProduct_mulVec_zero_iff x).mp hz
  have hm := Submodule.finrank_mono hle
  have hM : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card V := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hL : L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) = Fintype.card V := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hw : L.rank ≤ d+1 := by simpa using L.rank_le_card_height
  omega

end Refinement

section Ranks
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]

/-- An exterior point at the long distance makes the shifted matrix
of the entire component a scaled Gram matrix. -/
theorem shifted_gram {d : ℕ} (q : V → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d)) (a b : ℝ) (ha : 0 < a) (hab : 2*a^2 = b^2)
    (hp : ∀ i, dist (q i) p = b) (M : Matrix V V ℝ)
    (hM : ∀ i j, M i j = 2 - (a^2)⁻¹ * dist (q i) (q j)^2) :
    (Matrix.of (fun i j => M i j + 2)).PosSemidef := by
  let v := fun i => q i - p
  have hv (i : V) : ‖v i‖ = b := by rw [← hp i,dist_eq_norm]
  have he (i j : V) : dist (q i) (q j)^2 =
      b^2 - 2 * (Matrix.gram ℝ v) i j + b^2 := by
    have hdiff : q i - q j = v i - v j := (sub_sub_sub_cancel_right _ _ _).symm
    rw [dist_eq_norm,hdiff,norm_sub_sq_real,hv,hv,Matrix.gram_apply]
  have heq : Matrix.of (fun i j => M i j + 2) = (2/(a^2)) • Matrix.gram ℝ v := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,hM,he,← hab]
    field_simp
    ring
  rw [heq]
  exact (Matrix.posSemidef_gram ℝ v).smul (by positivity)

set_option maxHeartbeats 800000 in
theorem rank_sum (p : V → I) (M : Matrix V V ℝ) (hz : ∀ i j, p i ≠ p j → M i j = 0) :
    (∑ a, (M.submatrix (fun i : {v // p v = a} => i.val) (fun j : {v // p v = a} => j.val)).rank) ≤ M.rank := by
  classical
  let W := fun a => {v // p v = a}
  let B := fun a => (M.submatrix (fun i : W a => i.val) (fun i : W a => i.val))
  let Z := fun a => LinearMap.ker (B a).mulVecLin
  let L := LinearMap.ker M.mulVecLin
  let φ : L →ₗ[ℝ] ((a : I) → Z a) :=
    { toFun := fun x a => ⟨fun i => x.val i.val,ker_mul.mpr (by
        ext i
        exact (on_fiber M p hz a x.val i).trans (congrFun (ker_mul.mp x.property) i.val))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg (fun z : (a : I) → Z a => (z (p i)).val ⟨i,rfl⟩) h
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hdim
  have htot : (∑ a, (B a).rank) + (∑ a, Module.finrank ℝ (Z a)) = Fintype.card V := by
    rw [← sum_add_distrib,← fiber_count p]
    exact sum_congr rfl fun a _ => null_rank (B a)
  have he : M.rank + Module.finrank ℝ L = Fintype.card V := null_rank M
  change (∑ a, (B a).rank) ≤ M.rank
  omega

theorem assemble_psd (p : V → I) (M : Matrix V V ℝ) (hs : M.IsHermitian)
    (hz : ∀ i j, p i ≠ p j → M i j = 0)
    (hp : ∀ a, (M.submatrix (fun i : {v // p v = a} => i.val)
       (fun i : {v // p v = a} => i.val)).PosSemidef) : M.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro v
  simp only [dotProduct, star_trivial]
  rw [← Fintype.sum_fiberwise p (fun i => v i * (M *ᵥ v) i)]
  apply sum_nonneg
  intro a _
  let w := fun i : {v // p v = a} => v i.val
  have hb := (hp a).dotProduct_mulVec_nonneg w
  simp only [dotProduct,star_trivial] at hb
  refine hb.trans (le_of_eq (sum_congr rfl (fun i _ => ?_)))
  exact congrArg (fun t : ℝ => w i * t) (on_fiber M p hz a v i)

end Ranks

/-!
## Covering a sparse Gram representation

The sign of the product on the pivot support tells us which endpoint
to use as the color. The entries of the representing matrix can be
arbitrary real numbers. In particular, this includes signed incidence
representations and the two-coordinate root configurations.
-/

section Sparse

variable {V : Type} [Fintype V] {m : ℕ}

set_option maxHeartbeats 600000 in
/-- Choose at most rank-many columns which detect every homogeneous
linear relation on two rows. -/
lemma pivot_columns (N : Matrix V (Fin m) ℝ) :
    ∃ P : Finset (Fin m), P.card ≤ (N * Nᵀ).rank ∧
      ∀ i j : V, ∀ a b : ℝ, (∀ t ∈ P, a * N i t = b * N j t) →
         ∀ t, a * N i t = b * N j t := by
  classical
  obtain ⟨U,hu,hcard,hspan,_⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range N.col)
  have hs (x : U) : ∃ t, N.col t = x.val := hu x.property
  choose f hf using hs
  refine ⟨univ.image f,?_,?_⟩
  · rw [Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_cols,← hcard]
    simpa using (card_image_le (s := (univ : Finset U)) (f := f))
  intro i j a b h t
  have ht : N.col t ∈ Submodule.span ℝ (U : Set (V → ℝ)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  refine Submodule.span_induction (p := fun x _ => a*x i = b*x j) ?_ ?_ ?_ ?_ ht
  · intro x hx
    have he : a * N.col (f ⟨x,hx⟩) i = b * N.col (f ⟨x,hx⟩) j :=
      h _ (mem_image_of_mem f (mem_univ (⟨x,hx⟩ : U)))
    rw [hf] at he
    exact he
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply,mul_add,hx,hy]
  · intro c x _ hx
    simp only [Pi.smul_apply,smul_eq_mul]
    calc
      _ = c*(a*x i) := by ring
      _ = c*(b*x j) := by rw [hx]
      _ = _ := by ring

lemma two_coordinates (N : Matrix V (Fin m) ℝ)
    (thin : ∀ i, ∃ s t, ∀ j, j ≠ s → j ≠ t → N i j = 0)
    (i : V) (a b : Fin m) (hne : a ≠ b) (ha : N i a ≠ 0) (hb : N i b ≠ 0) :
    ∀ t, t ≠ a → t ≠ b → N i t = 0 := by
  obtain ⟨s,t,h⟩ := thin i
  have h1 : a = s ∨ a = t := by by_contra! he; exact ha (h _ he.1 he.2)
  have h2 : b = s ∨ b = t := by by_contra! he; exact hb (h _ he.1 he.2)
  intro j hj hq
  apply h <;> grind

set_option maxHeartbeats 900000 in
/-- Two orthogonal rows sharing a pivot have identical two-element
pivot supports. Their two coordinate products have opposite signs. -/
lemma opposite_products (N : Matrix V (Fin m) ℝ)
    (thin : ∀ i, ∃ s t, ∀ j, j ≠ s → j ≠ t → N i j = 0)
    (P : Finset (Fin m))
    (det : ∀ i j : V, ∀ a b : ℝ, (∀ t ∈ P, a * N i t = b * N j t) →
         ∀ t, a * N i t = b * N j t)
    (i j : V) (hij : (N * Nᵀ) i j = 0) (a : Fin m)
    (ha : a ∈ P) (hi : N i a ≠ 0) (hj : N j a ≠ 0) :
    let S := P.filter (fun t => N i t ≠ 0)
    let T := P.filter (fun t => N j t ≠ 0)
    S = T ∧ 1 < S.card ∧ ((∏ t ∈ S, N i t) * (∏ t ∈ T, N j t) < 0) := by
  classical
  intro S T
  have hsum : ∑ t, N i t*N j t = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hij
  have hex : ∃ b, b ≠ a ∧ N i b*N j b ≠ 0 := by
    by_contra! h
    rw [Fintype.sum_eq_single a h] at hsum
    exact (mul_ne_zero hi hj) hsum
  obtain ⟨b,hba,hb⟩ := hex
  obtain ⟨hbi,hbj⟩ := mul_ne_zero_iff.mp hb
  have h1 := two_coordinates N thin i a b hba.symm hi hbi
  have h2 := two_coordinates N thin j a b hba.symm hj hbj
  have hform : N i a*N j a + N i b*N j b = 0 := by
    have he : (∑ t ∈ ({a,b} : Finset (Fin m)), N i t*N j t) = ∑ t, N i t*N j t := by
      refine sum_subset (subset_univ _) ?_
      intro t _ ht
      simp only [mem_insert,mem_singleton,not_or] at ht
      rw [h1 _ ht.1 ht.2,zero_mul]
    rw [sum_pair hba.symm] at he
    exact he.trans hsum
  have hneg : (N i a*N i b)*(N j a*N j b) < 0 := by
    have heq : (N i a*N i b)*(N j a*N j b) = -(N i a*N j a)^2 := by
      calc
        _ = (N i a*N j a) * (N i b*N j b) := by ring
        _ = _ := by rw [show N i b*N j b = -(N i a*N j a) by linarith only [hform]];ring
    rw [heq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero hi hj))
  have hp : b ∈ P := by
    by_contra hnot
    have hdet := det i j (N j a) (N i a) (by
      intro t ht
      by_cases hta : t = a
      · subst t; ring
      have htb : t ≠ b := by rintro rfl; exact hnot ht
      rw [h1 t hta htb,h2 t hta htb,mul_zero,mul_zero]) b
    have hzero : 0 ≤ (N i a*N i b)*(N j a*N j b) := by
      rw [show (N i a*N i b)*(N j a*N j b) = (N j a*N i b)*(N i a*N j b) by ring, hdet]
      exact mul_self_nonneg _
    exact hneg.not_ge hzero
  have hS : S = {a,b} := by
    apply Subset.antisymm
    · intro t ht
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact (mem_filter.mp ht).2 (h1 _ h.1 h.2)
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨ha,hi⟩
    · exact mem_filter.mpr ⟨hp,hbi⟩
  have hT : T = {a,b} := by
    apply Subset.antisymm
    · intro t ht
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact (mem_filter.mp ht).2 (h2 _ h.1 h.2)
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨ha,hj⟩
    · exact mem_filter.mpr ⟨hp,hbj⟩
  rw [hS,hT,card_pair hba.symm,prod_pair hba.symm,prod_pair hba.symm]
  exact ⟨rfl,by decide,hneg⟩

lemma choose_extreme (U W : Finset (Fin m)) (hu : U.Nonempty) (hw : W.Nonempty)
    (h : U = W) (hs : 1 < U.card) (a b : ℝ) (hab : a*b < 0) :
    (if 0 < a then U.min' hu else U.max' hu) ≠
      (if 0 < b then W.min' hw else W.max' hw) := by
  subst W
  have hlt : U.min' hu < U.max' hu := U.min'_lt_max'_of_card hs
  rcases mul_neg_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [if_pos ha, if_neg hb.not_gt]
    exact hlt.ne
  · rw [if_neg ha.not_gt, if_pos hb]
    exact hlt.ne.symm

set_option maxHeartbeats 850000 in
/-- Arbitrary nonzero real vectors with at most two supported
coordinates can be colored by their rank, separating orthogonal pairs. -/
theorem sparse_coloring (N : Matrix V (Fin m) ℝ)
    (hdiag : ∀ i, (N * Nᵀ) i i ≠ 0)
    (thin : ∀ i, ∃ s t, ∀ j, j ≠ s → j ≠ t → N i j = 0) :
    ∃ c : V → ℕ, (Finset.univ.image c).card ≤ (N * Nᵀ).rank ∧
      ∀ i j, (N * Nᵀ) i j = 0 → c i ≠ c j := by
  classical
  obtain ⟨P,hP,hdet⟩ := pivot_columns N
  let S := fun i => P.filter (fun t => N i t ≠ 0)
  have hne (i : V) : (S i).Nonempty := by
    by_contra h
    have hzero (t) (ht : t ∈ P) : N i t = 0 := by
      by_contra hne'
      exact h ⟨t,mem_filter.mpr ⟨ht,hne'⟩⟩
    have hall (t) : N i t = 0 := by
      have he := hdet i i 1 0 (by intro r hr; simp [hzero r hr]) t
      simpa using he
    exact hdiag i (by simp [Matrix.mul_apply,hall])
  let f := fun i => if 0 < ∏ t ∈ S i, N i t then (S i).min' (hne i) else (S i).max' (hne i)
  have hmem (i : V) : f i ∈ S i := by
    dsimp only [f]
    split
    · exact min'_mem _ _
    · exact max'_mem _ _
  have hc : univ.image f ⊆ P := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (hmem i)).1
  refine ⟨fun i => (f i).val,?_,?_⟩
  · have hh := card_image_le (s := univ.image f) (f := Fin.val)
    rw [image_image] at hh
    exact hh.trans ((card_le_card hc).trans hP)
  · intro i j hij he
    have h : f i = f j := Fin.ext he
    obtain ⟨ha,hi⟩ := mem_filter.mp (hmem i)
    have hj := (mem_filter.mp (show f i ∈ S j from h.symm ▸ hmem j)).2
    obtain ⟨hs,hsize,hn⟩ := opposite_products N thin P hdet i j hij (f i) ha hi hj
    exact choose_extreme (S i) (S j) (hne i) (hne j) hs hsize _ _ hn h

end Sparse

/-- Connected critical compatibility graphs admitting a positive
semidefinite representation but no two-coordinate Gram factor.
R is reflexive, so A=2I+Adj. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop)
    [DecidableRel R], (∀ i, R i i) → (∀ i j, R i j → R j i) →
    (∀ T : Finset V, T.Nonempty → (∀ i ∈ T, ∀ j, R i j → j ∈ T) → T = univ) →
    ∀ k : ℕ, 1 ≤ k → k ≤ 64 → 2*k ≤ Fintype.card V+1 → Fintype.card V ≤ k+63 →
      (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card) → (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = k ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀)) →
      let A : Matrix V V ℝ := Matrix.of fun i j => if i = j then 2 else if R i j then 1 else 0
      A.PosSemidef →
        (¬ ∃ (s : ℕ) (N : Matrix V (Fin s) ℝ), A = N * Nᵀ ∧
          ∀ i, ∃ u v, ∀ j, j ≠ u → j ≠ v → N i j = 0) → k ≤ A.rank

/-- The indefinite case. Its shifted Gram matrix comes from taking a
point outside the component as the origin. A negative direction uses
one rank in addition to the desired cover cost. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (R : V → V → Prop)
    [DecidableRel R], (∀ i, R i i) → (∀ i j, R i j → R j i) →
    (∀ T : Finset V, T.Nonempty → (∀ i ∈ T, ∀ j, R i j → j ∈ T) → T = univ) →
    ∀ k : ℕ, 1 ≤ k → k ≤ 64 → 2*k ≤ Fintype.card V+1 → Fintype.card V ≤ k+63 →
      (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → k ≤ (Finset.univ.image c₀).card) → (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = k ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀)) →
      let A : Matrix V V ℝ := Matrix.of fun i j => if i = j then 2 else if R i j then 1 else 0
      (Matrix.of (fun i j => A i j + 2)).PosSemidef → ¬ A.PosSemidef → k+1 ≤ A.rank

section Geometry
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {R : V → V → Prop} {f : V → ℕ} {d : ℕ}

set_option maxHeartbeats 1200000 in
/-- Under the two local rank estimates, a block diagonal distance
matrix would have to spend at least d+2 positive directions. -/
theorem blocks (h₁ : H1) (h₂ : H2)
    (hr : ∀ ⦃i j⦄, R i j → R j i) (hrefl : ∀ i, R i i)
    (p : V → I) (hp : Function.Surjective p)
    (hmap : ∀ i j, R i j → p i = p j)
    (hcomp : ∀ i j, p i = p j → ∀ T : Finset V, (∀ a ∈ T, ∀ b, R a b → b ∈ T) →
        (i ∈ T ↔ j ∈ T)) (hf : (∀ i₀ j₀, f i₀ = f j₀ → R i₀ j₀))
    (hd : d ≤ 63) (hn : Fintype.card V ≤ 2*d+2)
    (hk : (Finset.univ.image f).card = d+2) (hmin : (∀ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) → d+2 ≤ (Finset.univ.image c₀).card)) (hc : (∀ x₀ : V, ∃ c₀ : V → ℕ, (∀ i₀ j₀, c₀ i₀ = c₀ j₀ → R i₀ j₀) ∧ (Finset.univ.image c₀).card = d+2 ∧ (∀ j₀, c₀ j₀ = c₀ x₀ → j₀ = x₀)))
    (M : Matrix V V ℝ) (hsym : M.IsHermitian)
    (hdiag : ∀ i, M i i = 2) (hedge : ∀ i j, i ≠ j → R i j → M i j = 1)
    (hfar : ∀ i j, ¬ R i j → M i j = 0)
    (hshift : ∀ a : I, (∃ v, p v ≠ a) →
      (Matrix.of (fun i j : {v // p v = a} => M i.val j.val + 2)).PosSemidef)
    (hrk : M.rank ≤ d+2) (hps : M.PosSemidef → M.rank ≤ d+1) : False := by
  classical
  let W := fun a => {v // p v = a}
  let B := fun a => M.submatrix (fun i : W a => i.val) (fun j : W a => j.val)
  let m := fun a => (univ.image (fun i : W a => f i.val)).card
  have hz (i j : V) (h : p i ≠ p j) : M i j = 0 := hfar i j (fun h' => h (hmap i j h'))
  have local_cost (a : I) :
      m a ≤ (B a).rank ∧ (¬ (B a).PosSemidef → m a+1 ≤ (B a).rank) := by
    obtain ⟨lo,hi,hord,hcard,hext⟩ :=
      component_size p hmap hr hcomp hf d hd hn hk hmin hc a (hp a)
    have hnonempty : Nonempty (W a) := by
      obtain ⟨v,hv⟩ := hp a
      exact ⟨⟨v,hv⟩⟩
    let r := fun i j : W a => R i.val j.val
    let A : Matrix (W a) (W a) ℝ := Matrix.of fun i j =>
      if i = j then 2 else if r i j then 1 else 0
    have heq : B a = A := by
      ext i j
      change M i.val j.val = if i = j then 2 else if r i j then 1 else 0
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl,hdiag]
      rw [if_neg hij]
      by_cases hij' : r i j
      · rw [if_pos hij']
        exact hedge _ _ (fun h => hij (Subtype.ext h)) hij'
      rw [if_neg hij']
      exact hfar _ _ hij'
    have hB (h : ¬ (B a).PosSemidef) : m a+1 ≤ (B a).rank := by
      have hA := h₂ (W a) r (fun i => hrefl _) (fun _ _ h => hr h)
        (fiber_connected p hmap hcomp a) (m a) lo hi hord hcard
        (fiber_minimum p hmap a hf hk hmin) (fiber_critical p hmap a hf hk hmin hc)
      change (Matrix.of (fun i j => A i j + 2)).PosSemidef → ¬ A.PosSemidef → m a+1 ≤ A.rank at hA
      rw [← heq] at hA
      exact hA (hshift a hext) h
    refine ⟨?_,hB⟩
    by_cases h : (B a).PosSemidef
    · have hA := h₁ (W a) r (fun i => hrefl _) (fun _ _ h => hr h)
        (fiber_connected p hmap hcomp a) (m a) lo hi hord hcard
        (fiber_minimum p hmap a hf hk hmin) (fiber_critical p hmap a hf hk hmin hc)
      rw [heq] at h ⊢
      by_cases sparse : ∃ (s : ℕ) (N : Matrix (W a) (Fin s) ℝ), A = N * Nᵀ ∧
          ∀ i, ∃ u v, ∀ j, j ≠ u → j ≠ v → N i j = 0
      · obtain ⟨s,N,hN,thin⟩ := sparse
        have diag (i : W a) : (N * Nᵀ) i i ≠ 0 := by rw [← hN]; simp [A]
        obtain ⟨c,hnc,hcol⟩ := sparse_coloring N diag thin
        have ok (i j : W a) (hij : c i = c j) : r i j := by
          by_contra bad
          have hne : i ≠ j := by rintro rfl; exact bad (hrefl _)
          exact hcol i j (by rw [← hN]; simp [A,hne,bad]) hij
        rw [hN]
        exact (fiber_minimum p hmap a hf hk hmin c ok).trans hnc
      exact hA h sparse
    exact (Nat.le_succ _).trans (hB h)
  have hsum : ∑ a, m a = d+2 := (cost_sum p hmap hf).trans hk
  have hsub : ∑ a, (B a).rank ≤ M.rank := rank_sum p M hz
  have hle : (∑ a, m a) ≤ ∑ a, (B a).rank :=
    sum_le_sum fun a _ => (local_cost a).1
  have heq : (∑ a, m a) = ∑ a, (B a).rank := by omega
  have hpos (a : I) : (B a).PosSemidef := by
    have h := (sum_eq_sum_iff_of_le (fun a _ => (local_cost a).1)).mp heq a (mem_univ _)
    by_contra hn'
    have := (local_cost a).2 hn'
    omega
  have := hps (assemble_psd p M hsym hz hpos)
  omega

end Geometry

set_option maxHeartbeats 1100000 in
/-- The entire smaller-order reduction works without a lower bound
on the number of triangles, and without a minimum size assumption. -/
theorem finite_reduction (h₁ : H1) (h₂ : H2)
    {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : d ≤ 63)
    (hn : Fintype.card V ≤ 2*d+2) (q : V → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 2*a^2 = b^2)
    (he : ∀ i j, i ≠ j → dist (q i) (q j) = a ∨ dist (q i) (q j) = b) :
    ∃ c : V → Fin (d+1), ∀ i j, dist (q i) (q j) = b → c i ≠ c j := by
  classical
  let R := fun i j => dist (q i) (q j) ≠ b
  have hrefl (i : V) : R i i := by simpa [R] using (ha.trans hab).ne
  by_contra hbad
  have hbad' : ¬ ∃ c : V → Fin (d+1), ∀ i j, c i = c j → R i j := by
    rintro ⟨c,hc⟩
    exact hbad ⟨c,fun i j h heq => hc i j heq h⟩
  obtain ⟨S,hS,hmin,hc⟩ := critical_subset R hrefl (d+1) (by omega) hbad'
  let r := fun i j : S => R i.val j.val
  have hr : ∀ ⦃i j⦄, r i j → r j i := by
    intro i j hij
    change dist (q j.val) (q i.val) ≠ b
    rw [dist_comm]
    exact hij
  obtain ⟨x,hx⟩ := hS
  obtain ⟨f,hf,hk,_⟩ := hc ⟨x,hx⟩
  obtain ⟨I,fi,p,hp,hmap,hcomp⟩ := partition_components r hr
  letI : Fintype I := fi
  let y := fun i : S => q i.val
  let M : Matrix S S ℝ := Matrix.of fun i j => 2-(a^2)⁻¹ * dist (y i) (y j)^2
  have hM (i j : S) : M i j = 2-(a^2)⁻¹ * dist (y i) (y j)^2 := rfl
  have hs : M.IsHermitian := by
    ext i j
    simp [M,dist_comm (y j) (y i)]
  have hdiag (i : S) : M i i = 2 := by simp [hM]
  have ha' : a^2 ≠ 0 := by positivity
  have hedge (i j : S) (hij : i ≠ j) (h : r i j) : M i j = 1 := by
    have hh : dist (y i) (y j) = a :=
      (he _ _ (fun e => hij (Subtype.ext e))).resolve_right h
    rw [hM,hh,inv_mul_cancel₀ ha']
    norm_num
  have hfar (i j : S) (h : ¬ r i j) : M i j = 0 := by
    have hh : dist (y i) (y j) = b := of_not_not h
    rw [hM,hh,← hrel,← mul_assoc,mul_comm (a^2)⁻¹, mul_assoc,inv_mul_cancel₀ ha']
    ring
  have hshift (t : I) (h : ∃ v, p v ≠ t) :
      (Matrix.of (fun i j : {v // p v = t} => M i.val j.val+2)).PosSemidef := by
    obtain ⟨v,hv⟩ := h
    refine shifted_gram (fun i : {v // p v = t} => y i.val) (y v) a b ha hrel ?_
      (M.submatrix (fun i : {v // p v = t} => i.val) (fun j : {v // p v = t} => j.val))
      (fun _ _ => rfl)
    intro i
    exact of_not_not fun hne => hv ((hmap i.val v hne).symm.trans i.property)
  obtain ⟨u,v,w,z,heq⟩ := distance_form y 2 (a^2)⁻¹
  have hm : Fintype.card S ≤ 2*d+2 := by
    rw [Fintype.card_coe]
    exact (card_le_univ S).trans hn
  exact blocks h₁ h₂ hr (fun i => hrefl i.val) p hp hmap hcomp hf hd hm hk hmin hc M hs
    hdiag hedge hfar hshift (affine_rank M u v w z heq) (psd_affine_rank M u v w z heq)

theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2.H1 := by
  intro h₁ h₂ d _ hd X _ hn _ a b ha hab hrel he
  dsimp only
  intro _
  exact finite_reduction h₁ h₂ hd (V := X) (by simpa using hn) (fun i => i.val)
    a b ha hab hrel (fun i j hij => he i.val i.property j.val j.property
      (fun h => hij (Subtype.ext h)))

end OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H1_R1
