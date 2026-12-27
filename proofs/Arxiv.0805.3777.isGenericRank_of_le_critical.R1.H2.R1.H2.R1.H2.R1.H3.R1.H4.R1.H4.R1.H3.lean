import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3

open MvPolynomial


private def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

section FillsEngine

private abbrev Coord (α β γ : Type) := α ⊕ β ⊕ γ
private abbrev Pt (S E F G : Type) := S ⊕ E ⊕ F ⊕ G
private abbrev Conf (α β γ S E F G : Type) := Pt S E F G × Coord α β γ → ℂ
private abbrev Col (α β γ S E F G : Type) := ((S ⊕ E) × α) ⊕ ((S ⊕ F) × β) ⊕ ((S ⊕ G) × γ)

private def pt1 {S E F G : Type} : S ⊕ E → Pt S E F G :=
  Sum.elim Sum.inl (fun x => Sum.inr (Sum.inl x))

private def pt2 {S E F G : Type} : S ⊕ F → Pt S E F G :=
  Sum.elim Sum.inl (fun y => Sum.inr (Sum.inr (Sum.inl y)))

private def pt3 {S E F G : Type} : S ⊕ G → Pt S E F G :=
  Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr (Sum.inr z)))

private def gen1 {α β γ : Type} [DecidableEq α] (v : β → ℂ) (w : γ → ℂ) (i : α) : α × β × γ → ℂ :=
  fun t => if t.1 = i then v t.2.1 * w t.2.2 else 0

private def gen2 {α β γ : Type} [DecidableEq β] (u : α → ℂ) (w : γ → ℂ) (j : β) : α × β × γ → ℂ :=
  fun t => if t.2.1 = j then u t.1 * w t.2.2 else 0

private def gen3 {α β γ : Type} [DecidableEq γ] (u : α → ℂ) (v : β → ℂ) (k : γ) : α × β × γ → ℂ :=
  fun t => if t.2.2 = k then u t.1 * v t.2.1 else 0

private def uvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : α → ℂ :=
  fun i => c (p, Sum.inl i)

private def vvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : β → ℂ :=
  fun j => c (p, Sum.inr (Sum.inl j))

private def wvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : γ → ℂ :=
  fun k => c (p, Sum.inr (Sum.inr k))

private def gens {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) : Col α β γ S E F G → (α × β × γ → ℂ)
  | Sum.inl (p, i) => gen1 (vvec c (pt1 p)) (wvec c (pt1 p)) i
  | Sum.inr (Sum.inl (p, j)) => gen2 (uvec c (pt2 p)) (wvec c (pt2 p)) j
  | Sum.inr (Sum.inr (p, k)) => gen3 (uvec c (pt3 p)) (vvec c (pt3 p)) k

private def SpanC {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) : Submodule ℂ (α × β × γ → ℂ) :=
  Submodule.span ℂ (Set.range (gens c))

private def FillsT (α β γ S E F G : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] : Prop :=
  ∃ c : Conf α β γ S E F G, SpanC c = ⊤

private def GenT (α β γ S E F G : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] : Prop :=
  ∃ P : MvPolynomial (Pt S E F G × Coord α β γ) ℂ, P ≠ 0 ∧
    ∀ c : Conf α β γ S E F G, eval c P ≠ 0 → SpanC c = ⊤

private lemma exists_eval_ne_zero {σ : Type} {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∃ x : σ → ℂ, eval x P ≠ 0 := by
  by_contra! h
  exact hP (MvPolynomial.funext fun x => by simpa using h x)

private lemma eq_top_of_single {T : Type} [Fintype T] [DecidableEq T] (N : Submodule ℂ (T → ℂ))
    (h : ∀ t, (Pi.single t 1 : T → ℂ) ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [pi_eq_sum_univ' y]
  exact N.sum_mem fun t _ => N.smul_mem _ (h t)

private lemma map_mem_of_span {α β γ S E F G V : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [AddCommGroup V] [Module ℂ V]
    (L : (α × β × γ → ℂ) →ₗ[ℂ] V) (N : Submodule ℂ V) (c : Conf α β γ S E F G)
    (hc : SpanC c = ⊤) (h : ∀ col, L (gens c col) ∈ N) (f : α × β × γ → ℂ) : L f ∈ N := by
  have hle : (SpanC c).map L ≤ N := by
    rw [SpanC, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨col, rfl⟩, rfl⟩
    exact h col
  exact hle (Submodule.mem_map_of_mem (by rw [hc]; trivial))

private noncomputable def gensP {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] : Col α β γ S E F G → (α × β × γ) →
    MvPolynomial (Pt S E F G × Coord α β γ) ℂ
  | Sum.inl (p, i) => fun t =>
      if t.1 = i then X (pt1 p, Sum.inr (Sum.inl t.2.1)) * X (pt1 p, Sum.inr (Sum.inr t.2.2)) else 0
  | Sum.inr (Sum.inl (p, j)) => fun t =>
      if t.2.1 = j then X (pt2 p, Sum.inl t.1) * X (pt2 p, Sum.inr (Sum.inr t.2.2)) else 0
  | Sum.inr (Sum.inr (p, k)) => fun t =>
      if t.2.2 = k then X (pt3 p, Sum.inl t.1) * X (pt3 p, Sum.inr (Sum.inl t.2.1)) else 0

private lemma eval_gensP {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) (col : Col α β γ S E F G) (t : α × β × γ) :
    eval c (gensP col t) = gens c col t := by
  rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
  · simp only [gensP, gens, gen1, vvec, wvec]; split_ifs <;> simp
  · simp only [gensP, gens, gen2, uvec, wvec]; split_ifs <;> simp
  · simp only [gensP, gens, gen3, uvec, vvec]; split_ifs <;> simp

private lemma FillsT.gen {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype S] [Fintype E] [Fintype F] [Fintype G]
    (h : FillsT α β γ S E F G) : GenT α β γ S E F G := by
  classical
  obtain ⟨c0, hc0⟩ := h
  have hmem : ∀ t : α × β × γ, ∃ r : Col α β γ S E F G → ℂ,
      ∑ col, r col • gens c0 col = Pi.single t 1 := by
    intro t
    have ht : (Pi.single t 1 : α × β × γ → ℂ) ∈ SpanC c0 := by rw [hc0]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
  choose r hr using hmem
  let NP : Matrix (α × β × γ) (α × β × γ) (MvPolynomial (Pt S E F G × Coord α β γ) ℂ) :=
    fun t t' => ∑ col, gensP col t * C (r t' col)
  have hN : ∀ c : Conf α β γ S E F G, ∀ t t',
      (eval c).mapMatrix NP t t' = ∑ col, r t' col * gens c col t := by
    intro c t t'
    show eval c (∑ col, gensP col t * C (r t' col)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [map_mul, eval_gensP, eval_C, mul_comm]
  have hdet : ∀ c : Conf α β γ S E F G, eval c NP.det = ((eval c).mapMatrix NP).det :=
    fun c => RingHom.map_det _ _
  refine ⟨NP.det, ?_, ?_⟩
  · intro h0
    have h1 : ((eval c0).mapMatrix NP) = 1 := by
      ext t t'
      rw [hN]
      have := congrFun (hr t') t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, Matrix.one_apply, Pi.single_apply]
    have h2 := hdet c0
    rw [h0, map_zero, h1, Matrix.det_one] at h2
    exact zero_ne_one h2
  · intro c hc
    rw [hdet] at hc
    set N := (eval c).mapMatrix NP with hNdef
    rw [eq_top_iff]
    intro y _
    have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hc
    have hy : y = ∑ t', (N⁻¹.mulVec y) t' • ∑ col, r t' col • gens c col := by
      have h3 : N.mulVec (N⁻¹.mulVec y) = y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hunit, Matrix.one_mulVec]
      conv_lhs => rw [← h3]
      funext t
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro t' _
      rw [hNdef, hN, mul_comm]
    rw [hy]
    refine Submodule.sum_mem _ fun t' _ => Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨col, rfl⟩

private lemma FillsT.congr {α β γ S E F G α' β' γ' S' E' F' G' : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (ea : α ≃ α') (eb : β ≃ β') (ec : γ ≃ γ') (eS : S ≃ S') (eE : E ≃ E')
    (eF : F ≃ F') (eG : G ≃ G') (h : FillsT α β γ S E F G) : FillsT α' β' γ' S' E' F' G' := by
  obtain ⟨c, hc⟩ := h
  let ptm : Pt S' E' F' G' → Pt S E F G :=
    Sum.map eS.symm (Sum.map eE.symm (Sum.map eF.symm eG.symm))
  let cm : Coord α' β' γ' → Coord α β γ := Sum.map ea.symm (Sum.map eb.symm ec.symm)
  let c' : Conf α' β' γ' S' E' F' G' := fun pc => c (ptm pc.1, cm pc.2)
  let Φ : (α × β × γ → ℂ) →ₗ[ℂ] (α' × β' × γ' → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun t => (ea.symm t.1, eb.symm t.2.1, ec.symm t.2.2))
  refine ⟨c', ?_⟩
  rw [eq_top_iff]
  intro f' _
  have key := map_mem_of_span Φ (SpanC c') c hc ?_ (fun t => f' (ea t.1, eb t.2.1, ec t.2.2))
  · have he : Φ (fun t => f' (ea t.1, eb t.2.1, ec t.2.2)) = f' := by
      funext t; simp [Φ, LinearMap.funLeft]
    rwa [he] at key
  · intro col
    rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
    · have : Φ (gens c (Sum.inl (p, i))) = gens c' (Sum.inl (Sum.map eS eE p, ea i)) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, vvec, wvec, pt1, c', ptm, cm, LinearMap.funLeft, Equiv.symm_apply_eq]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inl (p, j)))) =
          gens c' (Sum.inr (Sum.inl (Sum.map eS eF p, eb j))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen2, uvec, wvec, pt2, c', ptm, cm, LinearMap.funLeft, Equiv.symm_apply_eq]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inr (p, k)))) =
          gens c' (Sum.inr (Sum.inr (Sum.map eS eG p, ec k))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen3, uvec, vvec, pt3, c', ptm, cm, LinearMap.funLeft, Equiv.symm_apply_eq]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma FillsT.swap12 {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (h : FillsT α β γ S E F G) : FillsT β α γ S F E G := by
  obtain ⟨c, hc⟩ := h
  let ptm : Pt S F E G → Pt S E F G :=
    Sum.elim Sum.inl (Sum.elim (fun f => Sum.inr (Sum.inr (Sum.inl f)))
      (Sum.elim (fun e => Sum.inr (Sum.inl e)) (fun g => Sum.inr (Sum.inr (Sum.inr g)))))
  let cm : Coord β α γ → Coord α β γ :=
    Sum.elim (fun b => Sum.inr (Sum.inl b)) (Sum.elim Sum.inl (fun k => Sum.inr (Sum.inr k)))
  let c' : Conf β α γ S F E G := fun pc => c (ptm pc.1, cm pc.2)
  let Φ : (α × β × γ → ℂ) →ₗ[ℂ] (β × α × γ → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun t => (t.2.1, t.1, t.2.2))
  refine ⟨c', ?_⟩
  rw [eq_top_iff]
  intro f' _
  have key := map_mem_of_span Φ (SpanC c') c hc ?_ (fun t => f' (t.2.1, t.1, t.2.2))
  · have he : Φ (fun t => f' (t.2.1, t.1, t.2.2)) = f' := by
      funext t; simp [Φ, LinearMap.funLeft]
    rwa [he] at key
  · intro col
    rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
    · have : Φ (gens c (Sum.inl (p, i))) = gens c' (Sum.inr (Sum.inl (p, i))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, gen2, uvec, vvec, wvec, pt1, pt2, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inl (p, j)))) = gens c' (Sum.inl (p, j)) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, gen2, uvec, vvec, wvec, pt1, pt2, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inr (p, k)))) = gens c' (Sum.inr (Sum.inr (p, k))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen3, uvec, vvec, pt3, c', ptm, cm, LinearMap.funLeft, mul_comm]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma FillsT.swap23 {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (h : FillsT α β γ S E F G) : FillsT α γ β S E G F := by
  obtain ⟨c, hc⟩ := h
  let ptm : Pt S E G F → Pt S E F G :=
    Sum.elim Sum.inl (Sum.elim (fun e => Sum.inr (Sum.inl e))
      (Sum.elim (fun g => Sum.inr (Sum.inr (Sum.inr g))) (fun f => Sum.inr (Sum.inr (Sum.inl f)))))
  let cm : Coord α γ β → Coord α β γ :=
    Sum.elim Sum.inl (Sum.elim (fun k => Sum.inr (Sum.inr k)) (fun b => Sum.inr (Sum.inl b)))
  let c' : Conf α γ β S E G F := fun pc => c (ptm pc.1, cm pc.2)
  let Φ : (α × β × γ → ℂ) →ₗ[ℂ] (α × γ × β → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun t => (t.1, t.2.2, t.2.1))
  refine ⟨c', ?_⟩
  rw [eq_top_iff]
  intro f' _
  have key := map_mem_of_span Φ (SpanC c') c hc ?_ (fun t => f' (t.1, t.2.2, t.2.1))
  · have he : Φ (fun t => f' (t.1, t.2.2, t.2.1)) = f' := by
      funext t; simp [Φ, LinearMap.funLeft]
    rwa [he] at key
  · intro col
    rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
    · have : Φ (gens c (Sum.inl (p, i))) = gens c' (Sum.inl (p, i)) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, vvec, wvec, pt1, c', ptm, cm, LinearMap.funLeft, mul_comm]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inl (p, j)))) = gens c' (Sum.inr (Sum.inr (p, j))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen2, gen3, uvec, vvec, wvec, pt2, pt3, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inr (p, k)))) = gens c' (Sum.inr (Sum.inl (p, k))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen2, gen3, uvec, vvec, wvec, pt2, pt3, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma FillsT.mono {α β γ S E F G S' E' F' G' : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {fS : S → S'} {fE : E → E'} {fF : F → F'} {fG : G → G'}
    (hS : Function.Injective fS) (hE : Function.Injective fE) (hF : Function.Injective fF)
    (hG : Function.Injective fG) (h : FillsT α β γ S E F G) : FillsT α β γ S' E' F' G' := by
  classical
  obtain ⟨c, hc⟩ := h
  let pe : Pt S E F G → Pt S' E' F' G' := Sum.map fS (Sum.map fE (Sum.map fF fG))
  have hpe : Function.Injective pe := hS.sumMap (hE.sumMap (hF.sumMap hG))
  let e : Pt S E F G × Coord α β γ → Pt S' E' F' G' × Coord α β γ := Prod.map pe id
  have he : Function.Injective e := hpe.prodMap Function.injective_id
  let c' : Conf α β γ S' E' F' G' := Function.extend e c 0
  have hc' : ∀ p x, c' (pe p, x) = c (p, x) := fun p x => he.extend_apply c 0 (p, x)
  refine ⟨c', ?_⟩
  rw [eq_top_iff, ← hc]
  apply Submodule.span_le.mpr
  rintro _ ⟨col, rfl⟩
  rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
  · have : gens c (Sum.inl (p, i)) = gens c' (Sum.inl (Sum.map fS fE p, i)) := by
      rcases p with s | x <;> simp only [gens, pt1, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inl, Sum.map_inr] <;> congr 1 <;> funext y <;> exact (hc' _ _).symm
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  · have : gens c (Sum.inr (Sum.inl (p, j))) = gens c' (Sum.inr (Sum.inl (Sum.map fS fF p, j))) := by
      rcases p with s | x <;> simp only [gens, pt2, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inl, Sum.map_inr] <;> congr 1 <;> funext y <;> exact (hc' _ _).symm
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  · have : gens c (Sum.inr (Sum.inr (p, k))) = gens c' (Sum.inr (Sum.inr (Sum.map fS fG p, k))) := by
      rcases p with s | x <;> simp only [gens, pt3, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inl, Sum.map_inr] <;> congr 1 <;> funext y <;> exact (hc' _ _).symm
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩


private def Fills (a b c s x y z : ℕ) : Prop :=
  FillsT (Fin a) (Fin b) (Fin c) (Fin s) (Fin x) (Fin y) (Fin z)

private theorem Fills.swap12 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills b a c s y x z :=
  FillsT.swap12 h

private theorem Fills.swap23 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills a c b s x z y :=
  FillsT.swap23 h

private theorem Fills.swap13 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills c b a s z y x :=
  h.swap12.swap23.swap12

private theorem Fills.mono {a b c s x y z s' x' y' z' : ℕ} (h : Fills a b c s x y z)
    (hs : s ≤ s') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : Fills a b c s' x' y' z' :=
  FillsT.mono (Fin.castLE_injective hs) (Fin.castLE_injective hx) (Fin.castLE_injective hy)
    (Fin.castLE_injective hz) h

private theorem Fills.cast {a b c s x y z a' b' c' s' x' y' z' : ℕ} (h : Fills a b c s x y z)
    (ha : a = a') (hb : b = b') (hc : c = c') (hs : s = s') (hx : x = x') (hy : y = y')
    (hz : z = z') : Fills a' b' c' s' x' y' z' := by
  subst ha hb hc hs hx hy hz; exact h

private def extL {α1 α2 β γ : Type} : (α1 × β × γ → ℂ) →ₗ[ℂ] ((α1 ⊕ α2) × β × γ → ℂ) where
  toFun f := fun t => Sum.elim (fun i => f (i, t.2)) (fun _ => 0) t.1
  map_add' f g := by funext ⟨a, t⟩; cases a <;> simp
  map_smul' r f := by funext ⟨a, t⟩; cases a <;> simp

private def extR {α1 α2 β γ : Type} : (α2 × β × γ → ℂ) →ₗ[ℂ] ((α1 ⊕ α2) × β × γ → ℂ) where
  toFun f := fun t => Sum.elim (fun _ => 0) (fun i => f (i, t.2)) t.1
  map_add' f g := by funext ⟨a, t⟩; cases a <;> simp
  map_smul' r f := by funext ⟨a, t⟩; cases a <;> simp

private def extCL {α β γ1 γ2 : Type} : (α × β × γ1 → ℂ) →ₗ[ℂ] (α × β × (γ1 ⊕ γ2) → ℂ) where
  toFun f := fun t => Sum.elim (fun k => f (t.1, t.2.1, k)) (fun _ => 0) t.2.2
  map_add' f g := by funext ⟨a, b, k⟩; cases k <;> simp
  map_smul' r f := by funext ⟨a, b, k⟩; cases k <;> simp

private def extCR {α β γ1 γ2 : Type} : (α × β × γ2 → ℂ) →ₗ[ℂ] (α × β × (γ1 ⊕ γ2) → ℂ) where
  toFun f := fun t => Sum.elim (fun _ => 0) (fun k => f (t.1, t.2.1, k)) t.2.2
  map_add' f g := by funext ⟨a, b, k⟩; cases k <;> simp
  map_smul' r f := by funext ⟨a, b, k⟩; cases k <;> simp

private lemma splitT {α1 α2 β γ S1 S2 E F1 F2 G1 G2 : Type}
    [Fintype α1] [Fintype α2] [Fintype β] [Fintype γ]
    [DecidableEq α1] [DecidableEq α2] [DecidableEq β] [DecidableEq γ]
    (h1 : GenT α1 β γ S1 (E ⊕ S2) F1 G1) (h2 : GenT α2 β γ S2 (E ⊕ S1) F2 G2) :
    FillsT (α1 ⊕ α2) β γ (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) := by
  obtain ⟨P1, hP1, hf1⟩ := h1
  obtain ⟨P2, hP2, hf2⟩ := h2
  let p1 : Pt S1 (E ⊕ S2) F1 G1 → Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) :=
    Sum.elim (fun s => Sum.inl (Sum.inl s))
      (Sum.elim (Sum.elim (fun e => Sum.inr (Sum.inl e)) (fun s => Sum.inl (Sum.inr s)))
        (Sum.elim (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inl f))))
          (fun g => Sum.inr (Sum.inr (Sum.inr (Sum.inl g))))))
  let p2 : Pt S2 (E ⊕ S1) F2 G2 → Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) :=
    Sum.elim (fun s => Sum.inl (Sum.inr s))
      (Sum.elim (Sum.elim (fun e => Sum.inr (Sum.inl e)) (fun s => Sum.inl (Sum.inl s)))
        (Sum.elim (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inr f))))
          (fun g => Sum.inr (Sum.inr (Sum.inr (Sum.inr g))))))
  let k1 : Coord α1 β γ → Coord (α1 ⊕ α2) β γ := Sum.map Sum.inl id
  let k2 : Coord α2 β γ → Coord (α1 ⊕ α2) β γ := Sum.map Sum.inr id
  have hp1 : Function.Injective p1 := by
    rintro (s | (e | s) | f | g) (s' | (e' | s') | f' | g') h <;> simp [p1] at h <;> simp [h]
  have hp2 : Function.Injective p2 := by
    rintro (s | (e | s) | f | g) (s' | (e' | s') | f' | g') h <;> simp [p2] at h <;> simp [h]
  let e1 := Prod.map p1 k1
  let e2 := Prod.map p2 k2
  have he1 : Function.Injective e1 := hp1.prodMap (Sum.inl_injective.sumMap Function.injective_id)
  have he2 : Function.Injective e2 := hp2.prodMap (Sum.inr_injective.sumMap Function.injective_id)
  have hQ : rename e1 P1 * rename e2 P2 ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective e1 he1)).mpr hP1)
      ((map_ne_zero_iff _ (rename_injective e2 he2)).mpr hP2)
  obtain ⟨g, hg⟩ := exists_eval_ne_zero hQ
  rw [map_mul, eval_rename, eval_rename] at hg
  have hs1 := hf1 (g ∘ e1) (left_ne_zero_of_mul hg)
  have hs2 := hf2 (g ∘ e2) (right_ne_zero_of_mul hg)
  let noR : Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) → Bool :=
    Sum.elim (Sum.elim (fun _ => true) (fun _ => false))
      (Sum.elim (fun _ => false)
        (Sum.elim (Sum.elim (fun _ => true) (fun _ => false))
          (Sum.elim (fun _ => true) (fun _ => false))))
  let noL : Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) → Bool :=
    Sum.elim (Sum.elim (fun _ => false) (fun _ => true))
      (Sum.elim (fun _ => false)
        (Sum.elim (Sum.elim (fun _ => false) (fun _ => true))
          (Sum.elim (fun _ => false) (fun _ => true))))
  let c : Conf (α1 ⊕ α2) β γ (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) := fun pc =>
    Sum.elim
      (Sum.elim (fun i => if noL pc.1 then 0 else g (pc.1, Sum.inl (Sum.inl i)))
        (fun i => if noR pc.1 then 0 else g (pc.1, Sum.inl (Sum.inr i))))
      (fun y => g (pc.1, Sum.inr y)) pc.2
  refine ⟨c, eq_top_of_single _ ?_⟩
  have hL : ∀ f, extL (α2 := α2) f ∈ SpanC c := by
    apply map_mem_of_span extL (SpanC c) (g ∘ e1) hs1
    rintro (⟨s | e | s, i⟩ | ⟨s | f, j⟩ | ⟨s | f, k⟩)
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inl (Sum.inl s, i))) =
          gens c (Sum.inl (Sum.inl (Sum.inl s), Sum.inl i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen1, vvec, wvec, c, e1, p1, k1, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inl (Sum.inr (Sum.inl e), i))) =
          gens c (Sum.inl (Sum.inr e, Sum.inl i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen1, vvec, wvec, c, e1, p1, k1, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inl (Sum.inr (Sum.inr s), i))) =
          gens c (Sum.inl (Sum.inl (Sum.inr s), Sum.inl i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen1, vvec, wvec, c, e1, p1, k1, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inl (Sum.inl s, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (Sum.inl s), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen2, uvec, wvec, c, e1, p1, k1, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inl (Sum.inr f, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inr (Sum.inl f), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen2, uvec, wvec, c, e1, p1, k1, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inr (Sum.inl s, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (Sum.inl s), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen3, uvec, vvec, c, e1, p1, k1, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inr (Sum.inr f, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inr (Sum.inl f), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen3, uvec, vvec, c, e1, p1, k1, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  have hR : ∀ f, extR (α1 := α1) f ∈ SpanC c := by
    apply map_mem_of_span extR (SpanC c) (g ∘ e2) hs2
    rintro (⟨s | e | s, i⟩ | ⟨s | f, j⟩ | ⟨s | f, k⟩)
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inl (Sum.inl s, i))) =
          gens c (Sum.inl (Sum.inl (Sum.inr s), Sum.inr i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen1, vvec, wvec, c, e2, p2, k2, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inl (Sum.inr (Sum.inl e), i))) =
          gens c (Sum.inl (Sum.inr e, Sum.inr i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen1, vvec, wvec, c, e2, p2, k2, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inl (Sum.inr (Sum.inr s), i))) =
          gens c (Sum.inl (Sum.inl (Sum.inl s), Sum.inr i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen1, vvec, wvec, c, e2, p2, k2, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inl (Sum.inl s, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (Sum.inr s), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen2, uvec, wvec, c, e2, p2, k2, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inl (Sum.inr f, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inr (Sum.inr f), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen2, uvec, wvec, c, e2, p2, k2, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inr (Sum.inl s, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (Sum.inr s), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen3, uvec, vvec, c, e2, p2, k2, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inr (Sum.inr f, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inr (Sum.inr f), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen3, uvec, vvec, c, e2, p2, k2, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  rintro ⟨a | a, t⟩
  · have : (Pi.single (Sum.inl a, t) 1 : (α1 ⊕ α2) × β × γ → ℂ) = extL (Pi.single (a, t) 1) := by
      funext ⟨x, t'⟩; cases x <;> simp [extL, Pi.single_apply]
    rw [this]; exact hL _
  · have : (Pi.single (Sum.inr a, t) 1 : (α1 ⊕ α2) × β × γ → ℂ) = extR (Pi.single (a, t) 1) := by
      funext ⟨x, t'⟩; cases x <;> simp [extR, Pi.single_apply]
    rw [this]; exact hR _

private theorem Fills.splitA {a1 a2 b c s1 s2 x y1 y2 z1 z2 : ℕ}
    (h1 : Fills a1 b c s1 (x + s2) y1 z1) (h2 : Fills a2 b c s2 (x + s1) y2 z2) :
    Fills (a1 + a2) b c (s1 + s2) x (y1 + y2) (z1 + z2) := by
  have g1 : GenT (Fin a1) (Fin b) (Fin c) (Fin s1) (Fin x ⊕ Fin s2) (Fin y1) (Fin z1) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _) h1).gen
  have g2 : GenT (Fin a2) (Fin b) (Fin c) (Fin s2) (Fin x ⊕ Fin s1) (Fin y2) (Fin z2) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _) h2).gen
  exact FillsT.congr finSumFinEquiv (Equiv.refl _) (Equiv.refl _) finSumFinEquiv (Equiv.refl _)
    finSumFinEquiv finSumFinEquiv (splitT g1 g2)

private theorem Fills.splitB {a b1 b2 c s1 s2 x1 x2 y z1 z2 : ℕ}
    (h1 : Fills a b1 c s1 x1 (y + s2) z1) (h2 : Fills a b2 c s2 x2 (y + s1) z2) :
    Fills a (b1 + b2) c (s1 + s2) (x1 + x2) y (z1 + z2) :=
  (Fills.splitA h1.swap12 h2.swap12).swap12

private theorem Fills.splitC {a b c1 c2 s1 s2 x1 x2 y1 y2 z : ℕ}
    (h1 : Fills a b c1 s1 x1 y1 (z + s2)) (h2 : Fills a b c2 s2 x2 y2 (z + s1)) :
    Fills a b (c1 + c2) (s1 + s2) (x1 + x2) (y1 + y2) z :=
  (Fills.splitA h1.swap13 h2.swap13).swap13

section DiagSplit

private abbrev DPt (Nss Nsr Nrs Nrr D1 D2 : Type) := Nss ⊕ Nsr ⊕ Nrs ⊕ Nrr ⊕ D1 ⊕ D2
private def qss {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nss) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inl n
private def qsr {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nsr) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inr (Sum.inl n)
private def qrs {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nrs) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inr (Sum.inr (Sum.inl n))
private def qrr {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nrr) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))
private def qd1 {Nss Nsr Nrs Nrr D1 D2 : Type} (n : D1) : DPt Nss Nsr Nrs Nrr D1 D2 :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))
private def qd2 {Nss Nsr Nrs Nrr D1 D2 : Type} (n : D2) : DPt Nss Nsr Nrs Nrr D1 D2 :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr n))))

private def uS {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)))))
private def uR {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => true)))))
private def wS {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)))))
private def wR {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => true)))))

private def dmask {αs αr β γs γr Nss Nsr Nrs Nrr D1 D2 : Type}
    (g : Conf (αs ⊕ αr) β (γs ⊕ γr) (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty) :
    Conf (αs ⊕ αr) β (γs ⊕ γr) (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty := fun pc =>
  Sum.elim
    (fun q => Sum.elim
      (Sum.elim (fun i => if uS q then g (Sum.inl q, Sum.inl (Sum.inl i)) else 0)
        (fun i => if uR q then g (Sum.inl q, Sum.inl (Sum.inr i)) else 0))
      (Sum.elim (fun j => g (Sum.inl q, Sum.inr (Sum.inl j)))
        (Sum.elim (fun k => if wS q then g (Sum.inl q, Sum.inr (Sum.inr (Sum.inl k))) else 0)
          (fun k => if wR q then g (Sum.inl q, Sum.inr (Sum.inr (Sum.inr k))) else 0))) pc.2)
    (fun _ => 0) pc.1

private lemma diagT {αs αr β γs γr Nss Nsr Nrs Nrr D1 D2 : Type}
    [Fintype αs] [Fintype αr] [Fintype β] [Fintype γs] [Fintype γr]
    [DecidableEq αs] [DecidableEq αr] [DecidableEq β] [DecidableEq γs] [DecidableEq γr]
    (hss : GenT αs β γs Nss Nrs Empty Nsr)
    (hsr : GenT αs β γr (Nsr ⊕ D2) (Nrr ⊕ D1) Empty Nss)
    (hrs : GenT αr β γs (Nrs ⊕ D1) Nss Empty (Nrr ⊕ D2))
    (hrr : GenT αr β γr Nrr (Nsr ⊕ D2) Empty (Nrs ⊕ D1)) :
    FillsT (αs ⊕ αr) β (γs ⊕ γr) (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty := by
  obtain ⟨Pss, hPss, fss⟩ := hss
  obtain ⟨Psr, hPsr, fsr⟩ := hsr
  obtain ⟨Prs, hPrs, frs⟩ := hrs
  obtain ⟨Prr, hPrr, frr⟩ := hrr
  let pss : Pt Nss Nrs Empty Nsr → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (fun n => Sum.inl (qss n)) (Sum.elim (fun n => Sum.inl (qrs n))
      (Sum.elim (fun e => e.elim) (fun n => Sum.inl (qsr n))))
  let psr : Pt (Nsr ⊕ D2) (Nrr ⊕ D1) Empty Nss → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (Sum.elim (fun n => Sum.inl (qsr n)) (fun d => Sum.inl (qd2 d)))
      (Sum.elim (Sum.elim (fun n => Sum.inl (qrr n)) (fun d => Sum.inl (qd1 d)))
        (Sum.elim (fun e => e.elim) (fun n => Sum.inl (qss n))))
  let prs : Pt (Nrs ⊕ D1) Nss Empty (Nrr ⊕ D2) → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (Sum.elim (fun n => Sum.inl (qrs n)) (fun d => Sum.inl (qd1 d)))
      (Sum.elim (fun n => Sum.inl (qss n))
        (Sum.elim (fun e => e.elim) (Sum.elim (fun n => Sum.inl (qrr n)) (fun d => Sum.inl (qd2 d)))))
  let prr : Pt Nrr (Nsr ⊕ D2) Empty (Nrs ⊕ D1) → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (fun n => Sum.inl (qrr n))
      (Sum.elim (Sum.elim (fun n => Sum.inl (qsr n)) (fun d => Sum.inl (qd2 d)))
        (Sum.elim (fun e => e.elim) (Sum.elim (fun n => Sum.inl (qrs n)) (fun d => Sum.inl (qd1 d)))))
  have pss_inj : Function.Injective pss := by
    rintro (n | n | e | n) (n' | n' | e' | n') h <;>
      first | exact e.elim | exact e'.elim | (simp [pss, qss, qsr, qrs] at h <;> simp [h])
  have psr_inj : Function.Injective psr := by
    rintro ((n | n) | (n | n) | e | n) ((n' | n') | (n' | n') | e' | n') h <;>
      first | exact e.elim | exact e'.elim | (simp [psr, qss, qsr, qrr, qd1, qd2] at h <;> simp [h])
  have prs_inj : Function.Injective prs := by
    rintro ((n | n) | n | e | (n | n)) ((n' | n') | n' | e' | (n' | n')) h <;>
      first | exact e.elim | exact e'.elim | (simp [prs, qss, qrs, qrr, qd1, qd2] at h <;> simp [h])
  have prr_inj : Function.Injective prr := by
    rintro (n | (n | n) | e | (n | n)) (n' | (n' | n') | e' | (n' | n')) h <;>
      first | exact e.elim | exact e'.elim | (simp [prr, qsr, qrs, qrr, qd1, qd2] at h <;> simp [h])
  let kss : Coord αs β γs → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inl (Sum.map id Sum.inl)
  let ksr : Coord αs β γr → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inl (Sum.map id Sum.inr)
  let krs : Coord αr β γs → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inr (Sum.map id Sum.inl)
  let krr : Coord αr β γr → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inr (Sum.map id Sum.inr)
  let ess := Prod.map pss kss
  let esr := Prod.map psr ksr
  let ers := Prod.map prs krs
  let err := Prod.map prr krr
  have hess : Function.Injective ess := pss_inj.prodMap (Sum.inl_injective.sumMap (Function.injective_id.sumMap Sum.inl_injective))
  have hesr : Function.Injective esr := psr_inj.prodMap (Sum.inl_injective.sumMap (Function.injective_id.sumMap Sum.inr_injective))
  have hers : Function.Injective ers := prs_inj.prodMap (Sum.inr_injective.sumMap (Function.injective_id.sumMap Sum.inl_injective))
  have herr : Function.Injective err := prr_inj.prodMap (Sum.inr_injective.sumMap (Function.injective_id.sumMap Sum.inr_injective))
  have hQ : (rename ess Pss * rename esr Psr) * (rename ers Prs * rename err Prr) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero ((map_ne_zero_iff _ (rename_injective ess hess)).mpr hPss)
        ((map_ne_zero_iff _ (rename_injective esr hesr)).mpr hPsr))
      (mul_ne_zero ((map_ne_zero_iff _ (rename_injective ers hers)).mpr hPrs)
        ((map_ne_zero_iff _ (rename_injective err herr)).mpr hPrr))
  obtain ⟨g, hg⟩ := exists_eval_ne_zero hQ
  rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hg
  have sss := fss (g ∘ ess) (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have ssr := fsr (g ∘ esr) (right_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have srs := frs (g ∘ ers) (left_ne_zero_of_mul (right_ne_zero_of_mul hg))
  have srr := frr (g ∘ err) (right_ne_zero_of_mul (right_ne_zero_of_mul hg))
  let c := dmask g
  let ιss : (αs × β × γs → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCL.comp extL
  let ιsr : (αs × β × γr → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCR.comp extL
  let ιrs : (αr × β × γs → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCL.comp extR
  let ιrr : (αr × β × γr → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCR.comp extR
  refine ⟨c, eq_top_of_single _ ?_⟩
  have Hrr : ∀ f, ιrr f ∈ SpanC c := by
    apply map_mem_of_span ιrr (SpanC c) (g ∘ err) srr
    rintro (⟨n | (n | d), i⟩ | ⟨n | e, j⟩ | ⟨n | (n | d), k⟩)
    · have : ιrr (gens (g ∘ err) (Sum.inl (Sum.inl n, i))) = gens c (Sum.inl (Sum.inl (qrr n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCR, pt1, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inl (Sum.inr (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qsr n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCR, pt1, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inl (Sum.inr (Sum.inr d), i))) = gens c (Sum.inl (Sum.inl (qd2 d), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCR, pt1, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inl (Sum.inl n, j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qrr n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extR, extCR, pt2, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · exact e.elim
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inr (Sum.inl n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrr n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCR, pt3, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inr (Sum.inr (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrs n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCR, pt3, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inr (Sum.inr (Sum.inr d), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qd1 d), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCR, pt3, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  have Hss : ∀ f, ιss f ∈ SpanC c := by
    apply map_mem_of_span ιss (SpanC c) (g ∘ ess) sss
    rintro (⟨n | n, i⟩ | ⟨n | e, j⟩ | ⟨n | n, k⟩)
    · have : ιss (gens (g ∘ ess) (Sum.inl (Sum.inl n, i))) = gens c (Sum.inl (Sum.inl (qss n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCL, pt1, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιss (gens (g ∘ ess) (Sum.inl (Sum.inr n, i))) = gens c (Sum.inl (Sum.inl (qrs n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCL, pt1, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιss (gens (g ∘ ess) (Sum.inr (Sum.inl (Sum.inl n, j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qss n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extL, extCL, pt2, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · exact e.elim
    · have : ιss (gens (g ∘ ess) (Sum.inr (Sum.inr (Sum.inl n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qss n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCL, pt3, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιss (gens (g ∘ ess) (Sum.inr (Sum.inr (Sum.inr n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qsr n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCL, pt3, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  have Hrs : ∀ f, ιrs f ∈ SpanC c := by
    apply map_mem_of_span ιrs (SpanC c) (g ∘ ers) srs
    rintro (⟨(n | d) | n, i⟩ | ⟨(n | d) | e, j⟩ | ⟨(n | d) | (n | d), k⟩)
    · have : ιrs (gens (g ∘ ers) (Sum.inl (Sum.inl (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qrs n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCL, pt1, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inl (Sum.inl (Sum.inr d), i))) =
          gens c (Sum.inl (Sum.inl (qd1 d), Sum.inr i)) -
          ιrr (gen1 (fun j => g (Sum.inl (qd1 d), Sum.inr (Sum.inl j))) (fun k => g (Sum.inl (qd1 d), Sum.inr (Sum.inr (Sum.inr k)))) i) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCL, extCR, pt1, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · have : ιrs (gens (g ∘ ers) (Sum.inl (Sum.inr n, i))) = gens c (Sum.inl (Sum.inl (qss n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCL, pt1, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inl (Sum.inl (Sum.inl n), j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qrs n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extR, extCL, pt2, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inl (Sum.inl (Sum.inr d), j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (qd1 d), j))) -
          ιrr (gen2 (fun i => g (Sum.inl (qd1 d), Sum.inl (Sum.inr i))) (fun k => g (Sum.inl (qd1 d), Sum.inr (Sum.inr (Sum.inr k)))) j) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extR, extCL, extCR, pt2, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · exact e.elim
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inl (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrs n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inl (Sum.inr d), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qd1 d), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inr (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrr n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inr (Sum.inr d), k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (qd2 d), Sum.inl k))) -
          ιss (gen3 (fun i => g (Sum.inl (qd2 d), Sum.inl (Sum.inl i))) (fun j => g (Sum.inl (qd2 d), Sum.inr (Sum.inl j))) k) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιss, ιrs]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hss _)
  have Hsr : ∀ f, ιsr f ∈ SpanC c := by
    apply map_mem_of_span ιsr (SpanC c) (g ∘ esr) ssr
    rintro (⟨(n | d) | (n | d), i⟩ | ⟨(n | d) | e, j⟩ | ⟨(n | d) | n, k⟩)
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inl (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qsr n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inl (Sum.inr d), i))) = gens c (Sum.inl (Sum.inl (qd2 d), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inr (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qrr n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inr (Sum.inr d), i))) =
          gens c (Sum.inl (Sum.inl (qd1 d), Sum.inl i)) -
          ιss (gen1 (fun j => g (Sum.inl (qd1 d), Sum.inr (Sum.inl j))) (fun k => g (Sum.inl (qd1 d), Sum.inr (Sum.inr (Sum.inl k)))) i) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιss, ιsr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hss _)
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inl (Sum.inl (Sum.inl n), j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qsr n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extL, extCR, pt2, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inl (Sum.inl (Sum.inr d), j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (qd2 d), j))) -
          ιrr (gen2 (fun i => g (Sum.inl (qd2 d), Sum.inl (Sum.inr i))) (fun k => g (Sum.inl (qd2 d), Sum.inr (Sum.inr (Sum.inr k)))) j) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extL, extR, extCR, pt2, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · exact e.elim
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inr (Sum.inl (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qsr n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCR, pt3, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inr (Sum.inl (Sum.inr d), k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (qd2 d), Sum.inr k))) -
          ιrr (gen3 (fun i => g (Sum.inl (qd2 d), Sum.inl (Sum.inr i))) (fun j => g (Sum.inl (qd2 d), Sum.inr (Sum.inl j))) k) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extR, extCR, pt3, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inr (Sum.inr n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qss n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCR, pt3, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  rintro ⟨a | a, b, l | l⟩
  · have : (Pi.single (Sum.inl a, b, Sum.inl l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιss (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιss, extL, extCL, Pi.single_apply]
    rw [this]; exact Hss _
  · have : (Pi.single (Sum.inl a, b, Sum.inr l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιsr (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιsr, extL, extCR, Pi.single_apply]
    rw [this]; exact Hsr _
  · have : (Pi.single (Sum.inr a, b, Sum.inl l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιrs (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιrs, extR, extCL, Pi.single_apply]
    rw [this]; exact Hrs _
  · have : (Pi.single (Sum.inr a, b, Sum.inr l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιrr (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιrr, extR, extCR, Pi.single_apply]
    rw [this]; exact Hrr _

private theorem Fills.diag {as ar b cs cr nss nsr nrs nrr d1 d2 : ℕ}
    (hss : Fills as b cs nss nrs 0 nsr) (hsr : Fills as b cr (nsr + d2) (nrr + d1) 0 nss)
    (hrs : Fills ar b cs (nrs + d1) nss 0 (nrr + d2))
    (hrr : Fills ar b cr nrr (nsr + d2) 0 (nrs + d1)) :
    Fills (as + ar) b (cs + cr) (nss + (nsr + (nrs + (nrr + (d1 + d2))))) 0 0 0 := by
  have e0 : Fin 0 ≃ Empty := finZeroEquiv
  have gss : GenT (Fin as) (Fin b) (Fin cs) (Fin nss) (Fin nrs) Empty (Fin nsr) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) e0
      (Equiv.refl _) hss).gen
  have gsr : GenT (Fin as) (Fin b) (Fin cr) (Fin nsr ⊕ Fin d2) (Fin nrr ⊕ Fin d1) Empty (Fin nss) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm
      finSumFinEquiv.symm e0 (Equiv.refl _) hsr).gen
  have grs : GenT (Fin ar) (Fin b) (Fin cs) (Fin nrs ⊕ Fin d1) (Fin nss) Empty (Fin nrr ⊕ Fin d2) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm (Equiv.refl _)
      e0 finSumFinEquiv.symm hrs).gen
  have grr : GenT (Fin ar) (Fin b) (Fin cr) (Fin nrr) (Fin nsr ⊕ Fin d2) Empty (Fin nrs ⊕ Fin d1) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm
      e0 finSumFinEquiv.symm hrr).gen
  have eP : DPt (Fin nss) (Fin nsr) (Fin nrs) (Fin nrr) (Fin d1) (Fin d2) ≃
      Fin (nss + (nsr + (nrs + (nrr + (d1 + d2))))) :=
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
            finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
  exact FillsT.congr finSumFinEquiv (Equiv.refl _) finSumFinEquiv eP e0.symm e0.symm e0.symm
    (diagT gss gsr grs grr)

end DiagSplit

section Atoms

private lemma eq_top_of_pivots {T K : Type} [Fintype T] [DecidableEq T] (N : Submodule ℂ (T → ℂ))
    (gv : K → T → ℂ) (hg : ∀ col, gv col ∈ N) (level : T → ℕ) (pivot : T → K)
    (diag : ∀ t, gv (pivot t) t = 1)
    (below : ∀ t u, u ≠ t → gv (pivot t) u ≠ 0 → level u < level t) : N = ⊤ := by
  apply eq_top_of_single
  intro t
  induction t using (measure level).wf.induction with
  | h t ih =>
    let c := gv (pivot t)
    have hc : c ∈ N := hg _
    have he := Finset.sum_erase_add Finset.univ
      (fun u => c u • (Pi.single u 1 : T → ℂ)) (Finset.mem_univ t)
    rw [← pi_eq_sum_univ', show c t = 1 from diag t, one_smul] at he
    rw [← he] at hc
    refine (N.add_mem_iff_right ?_).mp hc
    apply N.sum_mem
    intro u hu
    by_cases hz : c u = 0
    · simp [hz]
    · exact N.smul_mem _ (ih u (below t u (Finset.ne_of_mem_erase hu) hz))

private def actB {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (m : Pt S E F G × Coord α β γ → Bool) : Col α β γ S E F G → α × β × γ → Bool
  | Sum.inl (p, i) => fun t =>
      decide (t.1 = i) && m (pt1 p, Sum.inr (Sum.inl t.2.1)) && m (pt1 p, Sum.inr (Sum.inr t.2.2))
  | Sum.inr (Sum.inl (p, j)) => fun t =>
      decide (t.2.1 = j) && m (pt2 p, Sum.inl t.1) && m (pt2 p, Sum.inr (Sum.inr t.2.2))
  | Sum.inr (Sum.inr (p, k)) => fun t =>
      decide (t.2.2 = k) && m (pt3 p, Sum.inl t.1) && m (pt3 p, Sum.inr (Sum.inl t.2.1))

private lemma gens_bool {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (m : Pt S E F G × Coord α β γ → Bool) (col : Col α β γ S E F G) (t : α × β × γ) :
    gens (fun pc => if m pc then (1 : ℂ) else 0) col t = if actB m col t then 1 else 0 := by
  rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩ <;> simp only [gens, gen1, gen2, gen3, uvec, vvec, wvec, actB] <;> split_ifs <;> simp_all

private lemma fills_of_pivots {α β γ S E F G : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β] [Fintype γ]
    (m : Pt S E F G × Coord α β γ → Bool) (level : α × β × γ → ℕ)
    (pivot : α × β × γ → Col α β γ S E F G)
    (h : ∀ t, actB m (pivot t) t = true ∧
      ∀ u, u ≠ t → actB m (pivot t) u = true → level u < level t) :
    FillsT α β γ S E F G := by
  refine ⟨fun pc => if m pc then 1 else 0,
    eq_top_of_pivots _ (gens _) (fun col => Submodule.subset_span ⟨col, rfl⟩) level pivot ?_ ?_⟩
  · intro t; rw [gens_bool, (h t).1]; rfl
  · intro t u hut hne
    rw [gens_bool] at hne
    refine (h t).2 u hut ?_
    by_contra hb; simp [hb] at hne

private def wMask : Pt (Fin 0) (Fin 3) (Fin 0) (Fin 3) × Coord (Fin 2) (Fin 3) (Fin 2) → Bool := fun pc =>
  Sum.elim (fun p : Fin 0 => p.elim0)
    (Sum.elim
      (fun l : Fin 3 => Sum.elim (fun _ => false)
        (Sum.elim (fun j : Fin 3 => ([7, 2, 6].getD l.val 0).testBit j.val)
          (fun k : Fin 2 => ([1, 3, 2].getD l.val 0).testBit k.val)))
      (Sum.elim (fun p : Fin 0 => p.elim0)
        (fun l : Fin 3 => Sum.elim (fun i : Fin 2 => ([2, 1, 3].getD l.val 0).testBit i.val)
          (Sum.elim (fun j : Fin 3 => ([5, 4, 1].getD l.val 0).testBit j.val)
            (fun _ => false)))))
    pc.1 pc.2

private def wCell (t : Fin 2 × Fin 3 × Fin 2) : ℕ := (t.1.val * 3 + t.2.1.val) * 2 + t.2.2.val
private def wLevel (t : Fin 2 × Fin 3 × Fin 2) : ℕ := [4, 11, 2, 1, 3, 0, 5, 10, 7, 8, 6, 9].getD (wCell t) 0
private def wPivot (t : Fin 2 × Fin 3 × Fin 2) :
    Col (Fin 2) (Fin 3) (Fin 2) (Fin 0) (Fin 3) (Fin 0) (Fin 3) :=
  let g := [0, 11, 2, 4, 8, 9, 10, 7, 1, 3, 6, 5].getD (wCell t) 0
  if g < 6 then Sum.inl (Sum.inr (Fin.ofNat 3 (g / 2)), Fin.ofNat 2 g)
  else Sum.inr (Sum.inr (Sum.inr (Fin.ofNat 3 ((g - 6) / 2)), Fin.ofNat 2 g))

private theorem fills_W : Fills 2 3 2 0 3 0 3 :=
  fills_of_pivots wMask wLevel wPivot (by decide +kernel)

private def unitConf (a b s x y z : ℕ) :
    Conf (Fin a) (Fin b) (Fin 1) (Fin s) (Fin x) (Fin y) (Fin z) := fun pc =>
  Sum.elim
    (fun p : Fin s => Sum.elim (fun i : Fin a => if i.val = p.val then (1 : ℂ) else 0)
        (Sum.elim (fun j : Fin b => if j.val = p.val then (1 : ℂ) else 0) (fun _ => 1)))
    (Sum.elim
      (fun q : Fin x => Sum.elim (fun _ => 0)
        (Sum.elim (fun j : Fin b => if j.val = s + q.val then (1 : ℂ) else 0) (fun _ => 1)))
      (Sum.elim
        (fun q : Fin y => Sum.elim (fun i : Fin a => if i.val = s + q.val then (1 : ℂ) else 0)
          (Sum.elim (fun _ => 0) (fun _ => 1)))
        (fun q : Fin z => Sum.elim
          (fun i : Fin a => if i.val = s + y + q.val / (b - s - x) then (1 : ℂ) else 0)
          (Sum.elim (fun j : Fin b => if j.val = s + x + q.val % (b - s - x) then (1 : ℂ) else 0)
            (fun _ => 1)))))
    pc.1 pc.2

private theorem Fills.unitC {a b s x y z : ℕ} (h : (a - s - y) * (b - s - x) ≤ z) :
    Fills a b 1 s x y z := by
  refine ⟨unitConf a b s x y z, eq_top_of_single _ ?_⟩
  rintro ⟨i, j, k⟩
  by_cases h1 : i.val < s
  · have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inr (Sum.inl (Sum.inl ⟨i.val, h1⟩, j))) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen2, uvec, wvec, pt2, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h2 : i.val < s + y
  · have hq : i.val - s < y := by omega
    have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inr (Sum.inl (Sum.inr ⟨i.val - s, hq⟩, j))) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      have hs : s + (i.val - s) = i.val := by omega
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen2, uvec, wvec, pt2, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff, hs]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h3 : j.val < s
  · have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inl (Sum.inl ⟨j.val, h3⟩, i)) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen1, vvec, wvec, pt1, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h4 : j.val < s + x
  · have hq : j.val - s < x := by omega
    have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inl (Sum.inr ⟨j.val - s, hq⟩, i)) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      have hs : s + (j.val - s) = j.val := by omega
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen1, vvec, wvec, pt1, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff, hs]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  · have hw : 0 < b - s - x := by have := j.isLt; omega
    have hjw : j.val - s - x < b - s - x := by have := j.isLt; omega
    have hia : i.val - s - y < a - s - y := by have := i.isLt; omega
    have hq : (j.val - s - x) + (i.val - s - y) * (b - s - x) < z := by
      have h5 : (i.val - s - y + 1) * (b - s - x) ≤ (a - s - y) * (b - s - x) :=
        Nat.mul_le_mul_right _ hia
      have h6 : (i.val - s - y + 1) * (b - s - x) =
          (i.val - s - y) * (b - s - x) + (b - s - x) := by ring
      omega
    have hdiv : ((j.val - s - x) + (i.val - s - y) * (b - s - x)) / (b - s - x) = i.val - s - y := by
      rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hjw, Nat.zero_add]
    have hmod : ((j.val - s - x) + (i.val - s - y) * (b - s - x)) % (b - s - x) = j.val - s - x := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjw]
    have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inr (Sum.inr (Sum.inr
          ⟨(j.val - s - x) + (i.val - s - y) * (b - s - x), hq⟩, k))) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      have hsi : s + y + (i.val - s - y) = i.val := by omega
      have hsj : s + x + (j.val - s - x) = j.val := by omega
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen3, uvec, vvec, pt3, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff, hdiv, hmod, hsi, hsj]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private theorem Fills.unitB {a c s x y z : ℕ} (h : (a - s - z) * (c - s - x) ≤ y) :
    Fills a 1 c s x y z :=
  (Fills.unitC (a := a) (b := c) (s := s) (x := x) (y := z) (z := y) h).swap23

private theorem Fills.unitA {b c s x y z : ℕ} (h : (c - s - y) * (b - s - z) ≤ x) :
    Fills 1 b c s x y z :=
  (Fills.unitC (a := c) (b := b) (s := s) (x := z) (y := y) (z := x) h).swap13

end Atoms

section DerEngine

private inductive Der : Type
  | U : Der
  | W : Der
  | P : ℕ → ℕ → ℕ → ℕ → ℕ → Der → Der → Der

private def checkUnit (a b c s x y z : ℕ) : Bool :=
  (c == 1 && decide ((a - s - y) * (b - s - x) ≤ z)) ||
  (b == 1 && decide ((a - s - z) * (c - s - x) ≤ y)) ||
  (a == 1 && decide ((c - s - y) * (b - s - z) ≤ x))

private def checkW (a b c x y z : ℕ) : Bool :=
  (a == 2 && b == 3 && c == 2 && decide (3 ≤ x) && decide (3 ≤ z)) ||
  (a == 3 && b == 2 && c == 2 && decide (3 ≤ y) && decide (3 ≤ z)) ||
  (a == 2 && b == 2 && c == 3 && decide (3 ≤ x) && decide (3 ≤ y))

private def check : Der → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | Der.U, a, b, c, s, x, y, z => checkUnit a b c s x y z
  | Der.W, a, b, c, _, x, y, z => checkW a b c x y z
  | Der.P ax k s1 l1 l2 d1 d2, a, b, c, s, x, y, z =>
    if ax = 0 then
      decide (k ≤ a) && decide (s1 ≤ s) && decide (l1 ≤ y) && decide (l2 ≤ z) &&
        check d1 k b c s1 (x + (s - s1)) l1 l2 &&
        check d2 (a - k) b c (s - s1) (x + s1) (y - l1) (z - l2)
    else if ax = 1 then
      decide (k ≤ b) && decide (s1 ≤ s) && decide (l1 ≤ x) && decide (l2 ≤ z) &&
        check d1 a k c s1 l1 (y + (s - s1)) l2 &&
        check d2 a (b - k) c (s - s1) (x - l1) (y + s1) (z - l2)
    else
      decide (k ≤ c) && decide (s1 ≤ s) && decide (l1 ≤ x) && decide (l2 ≤ y) &&
        check d1 a b k s1 l1 l2 (z + (s - s1)) &&
        check d2 a b (c - k) (s - s1) (x - l1) (y - l2) (z + s1)

private theorem check_sound : ∀ (d : Der) (a b c s x y z : ℕ),
    check d a b c s x y z = true → Fills a b c s x y z := by
  intro d
  induction d with
  | U =>
    intro a b c s x y z h
    simp only [check, checkUnit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
    · exact Fills.unitC h
    · exact Fills.unitB h
    · exact Fills.unitA h
  | W =>
    intro a b c s x y z h
    simp only [check, checkW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩, hz⟩ | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hy⟩, hz⟩) |
      ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩, hy⟩
    · exact fills_W.mono (Nat.zero_le _) hx (Nat.zero_le _) hz
    · exact fills_W.swap12.mono (Nat.zero_le _) (Nat.zero_le _) hy hz
    · exact fills_W.swap23.mono (Nat.zero_le _) hx hy (Nat.zero_le _)
  | P ax k s1 l1 l2 d1 d2 ih1 ih2 =>
    intro a b c s x y z h
    simp only [check] at h
    split_ifs at h with h0 h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hk, hs⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩ := h
      exact (Fills.splitA (ih1 _ _ _ _ _ _ _ hc1) (ih2 _ _ _ _ _ _ _ hc2)).cast
        (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hk, hs⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩ := h
      exact (Fills.splitB (ih1 _ _ _ _ _ _ _ hc1) (ih2 _ _ _ _ _ _ _ hc2)).cast
        rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hk, hs⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩ := h
      exact (Fills.splitC (ih1 _ _ _ _ _ _ _ hc1) (ih2 _ _ _ _ _ _ _ hc2)).cast
        rfl rfl (by omega) (by omega) (by omega) (by omega) rfl

end DerEngine

private theorem fills_iff_spans {a b c r : ℕ} : Fills a b c r 0 0 0 ↔ Spans a b c r := by
  constructor
  · rintro ⟨conf, hconf⟩
    refine ⟨fun t => uvec conf (Sum.inl t), fun t => vvec conf (Sum.inl t),
      fun t => wvec conf (Sum.inl t), ?_⟩
    intro T
    let f : Fin a × Fin b × Fin c → ℂ := fun z => T z.1 z.2.1 z.2.2
    have hf : f ∈ SpanC conf := by rw [hconf]; trivial
    obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    refine ⟨fun t i => coeff (Sum.inl (Sum.inl t, i)),
      fun t j => coeff (Sum.inr (Sum.inl (Sum.inl t, j))),
      fun t k => coeff (Sum.inr (Sum.inr (Sum.inl t, k))), ?_⟩
    intro i j k
    have hval := congrFun hcoeff (i, j, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f] at hval
    rw [← hval, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ p : Fin r ⊕ Fin 0, ∑ i' : Fin a, coeff (Sum.inl (p, i')) *
        gens conf (Sum.inl (p, i')) (i, j, k)) =
        ∑ t : Fin r, coeff (Sum.inl (Sum.inl t, i)) *
          (vvec conf (Sum.inl t) j * wvec conf (Sum.inl t) k) := by
      rw [Fintype.sum_sum_type]
      simp [gens, gen1, pt1, mul_ite, Finset.sum_ite_eq]
    have h2 : (∑ p : Fin r ⊕ Fin 0, ∑ j' : Fin b, coeff (Sum.inr (Sum.inl (p, j'))) *
        gens conf (Sum.inr (Sum.inl (p, j'))) (i, j, k)) =
        ∑ t : Fin r, uvec conf (Sum.inl t) i *
          (coeff (Sum.inr (Sum.inl (Sum.inl t, j))) * wvec conf (Sum.inl t) k) := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_empty, add_zero, gens, gen2, pt2, Sum.elim_inl, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    have h3 : (∑ p : Fin r ⊕ Fin 0, ∑ k' : Fin c, coeff (Sum.inr (Sum.inr (p, k'))) *
        gens conf (Sum.inr (Sum.inr (p, k'))) (i, j, k)) =
        ∑ t : Fin r, uvec conf (Sum.inl t) i *
          (vvec conf (Sum.inl t) j * coeff (Sum.inr (Sum.inr (Sum.inl t, k)))) := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_empty, add_zero, gens, gen3, pt3, Sum.elim_inl, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _; ring
  · rintro ⟨x, y, z, hspan⟩
    let conf : Conf (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) := fun pc =>
      match pc.1, pc.2 with
      | Sum.inl t, Sum.inl i => x t i
      | Sum.inl t, Sum.inr (Sum.inl j) => y t j
      | Sum.inl t, Sum.inr (Sum.inr k) => z t k
      | Sum.inr _, _ => 0
    refine ⟨conf, ?_⟩
    rw [eq_top_iff]
    intro f _
    obtain ⟨u, v, w, huvw⟩ := hspan (fun i j k => f (i, j, k))
    have hf : f = ∑ t : Fin r,
        ((∑ i : Fin a, u t i • gens conf (Sum.inl (Sum.inl t, i))) +
         (∑ j : Fin b, v t j • gens conf (Sum.inr (Sum.inl (Sum.inl t, j)))) +
         (∑ k : Fin c, w t k • gens conf (Sum.inr (Sum.inr (Sum.inl t, k))))) := by
      funext ⟨i, j, k⟩
      rw [huvw i j k]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        gens, gen1, gen2, gen3, uvec, vvec, wvec, pt1, pt2, pt3, conf,
        Sum.elim_inl, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hf]
    refine Submodule.sum_mem _ fun t _ => Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end FillsEngine







-- Preorder data uses a fixed base per chunk. Each split records its axis, cut, and point counts.
private def decodeTree (base : ℕ) : ℕ → ℕ → Der × ℕ
  | 0, data => (Der.U, data)
  | fuel + 1, data =>
      let tag := data % base
      let rest := data / base
      if tag = 0 then (Der.U, rest)
      else if tag = 1 then (Der.W, rest)
      else
        let left := decodeTree base fuel (rest / base ^ 4)
        let right := decodeTree base fuel left.2
        (Der.P (tag - 2) (rest % base) (rest / base % base)
          (rest / base ^ 2 % base) (rest / base ^ 3 % base) left.1 right.1, right.2)

private theorem box_1 : Fills 4 6 6 0 3 11 11 :=
  check_sound (decodeTree 8 63 820745546142135551331062062751341952183130468898859035186427779291528773270318719992589441696139838143128574154651191170711667423903050118346937316372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 8 6 6 0 3 22 22 :=
  @Fills.splitA 4 4 6 6 0 0 3 11 11 11 11 (box_1) (box_1)

private theorem box_3 : Fills 4 6 6 1 1 11 10 :=
  check_sound (decodeTree 8 63 56401204464290098569053453255413015435829458669147915005437129201968354096624285917836048231037109988280217888283867644689406061260952186914821858628521383800916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_4 : Fills 8 6 6 2 0 22 20 :=
  @Fills.splitA 4 4 6 6 1 1 0 11 11 10 10 (box_3) (box_3)

private theorem box_5 : Fills 8 6 12 2 3 44 20 :=
  @Fills.splitC 8 6 6 6 0 2 3 0 22 22 20 (box_2) (box_4)

private theorem box_6 : Fills 2 7 6 0 3 6 6 :=
  check_sound (decodeTree 8 63 140360047053668691658996638453584884176311786927771257073282157070182870689989047104962213060998475803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_7 : Fills 6 3 6 0 1 16 9 :=
  check_sound (decodeTree 16 63 9176794691868085093756286941000459331057100626840688864178560158222440292689083421024374042502138895597620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_8 : Fills 6 4 6 2 0 14 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533884755132045435419988273676343490475825978695509413653821899948894392034028153494038689609893229981788).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_9 : Fills 6 7 6 2 1 14 19 :=
  @Fills.splitB 6 3 4 6 0 2 1 0 14 9 10 (box_7) (box_8)

private theorem box_10 : Fills 8 7 6 2 1 20 25 :=
  @Fills.splitA 2 6 7 6 0 2 1 6 14 6 19 (box_6) (box_9)

private theorem box_11 : Fills 2 7 6 1 0 5 6 :=
  check_sound (decodeTree 8 63 140394691458467564404201900718384475817155977740518470771021336694148302735232835979444452137792057371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_12 : Fills 6 3 6 0 0 18 9 :=
  check_sound (decodeTree 16 63 1453899348824572977999926805302237543419913976556000747887834170565293343958724432022787571036200333666265653313464352400171120095461428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_13 : Fills 6 4 6 0 1 18 11 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918311849899733633894572348848941157276381030129816355551199122306454414406077623775603865586800938759668108924763185683734461358428581992948689793393097048099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 6 7 6 0 1 18 20 :=
  @Fills.splitB 6 3 4 6 0 0 0 1 18 9 11 (box_12) (box_13)

private theorem box_15 : Fills 8 7 6 1 0 23 26 :=
  @Fills.splitA 2 6 7 6 1 0 0 5 18 6 20 (box_11) (box_14)

private theorem box_16 : Fills 8 7 12 3 1 43 24 :=
  @Fills.splitC 8 7 6 6 2 1 1 0 20 23 24 (box_10) (box_15)

private theorem box_17 : Fills 8 13 12 5 4 41 44 :=
  @Fills.splitB 8 6 7 12 2 3 3 1 41 20 24 (box_5) (box_16)

private theorem box_18 : Fills 4 3 6 0 0 12 6 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753374784454159456718960498878266246012758663979036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 4 4 6 3 0 9 4 :=
  check_sound (decodeTree 8 63 662992972273457644816383434337681571838332199923902167683389511543111246194976004647785259122873671937720508284044948648020).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_20 : Fills 4 7 6 3 0 9 10 :=
  @Fills.splitB 4 3 4 6 0 3 0 0 9 6 4 (box_18) (box_19)

private theorem box_21 : Fills 4 4 6 0 3 12 6 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186356169651583190269367859950157925866003162363800384007369490971399827908081598996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_22 : Fills 4 7 6 0 3 12 12 :=
  @Fills.splitB 4 3 4 6 0 0 0 3 12 6 6 (box_18) (box_21)

private theorem box_23 : Fills 8 7 6 3 0 21 22 :=
  @Fills.splitA 4 4 7 6 3 0 0 9 12 10 12 (box_20) (box_22)

private theorem box_24 : Fills 3 7 6 0 4 6 12 :=
  check_sound (decodeTree 8 63 130630900835473409973776836983543053906699933918653063207950295126231033225875046023226610715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_25 : Fills 5 7 6 0 4 16 13 :=
  check_sound (decodeTree 16 63 1168271273395945602613186709837534252303717840768628254218839496515865090404422665753191305540070673690038330659825247315004633454201705876530053452605842845652957440061459328841170965227326611491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_26 : Fills 8 7 6 0 4 22 25 :=
  @Fills.splitA 3 5 7 6 0 0 4 6 16 12 13 (box_24) (box_25)

private theorem box_27 : Fills 8 7 12 3 4 43 22 :=
  @Fills.splitC 8 7 6 6 3 0 0 4 21 22 22 (box_23) (box_26)

private theorem box_28 : Fills 8 14 12 6 5 40 46 :=
  @Fills.splitB 8 7 7 12 3 3 1 4 40 24 22 (box_16) (box_27)

private theorem box_29 : Fills 8 27 12 11 9 35 90 :=
  @Fills.splitB 8 13 14 12 5 6 4 5 35 44 46 (box_17) (box_28)

private theorem box_30 : Fills 4 7 3 1 2 4 12 :=
  check_sound (decodeTree 8 63 85240325089858410110170805088958570506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_31 : Fills 4 7 4 0 1 8 13 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066654715442657832333616788067326978952834393835590488646691166862605041832157194715541830281798588381683739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_32 : Fills 4 7 7 1 3 12 12 :=
  @Fills.splitC 4 7 3 4 1 0 2 1 4 8 12 (box_30) (box_31)

private theorem box_33 : Fills 4 7 3 1 1 5 11 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744883488943490582472960023674182244589595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_34 : Fills 4 7 4 0 2 8 12 :=
  check_sound (decodeTree 8 63 36803503149133050817011060381894930034849997202305566352002438386799438646294689563490226577385627079528987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_35 : Fills 4 7 7 1 3 13 11 :=
  @Fills.splitC 4 7 3 4 1 0 1 2 5 8 11 (box_33) (box_34)

private theorem box_36 : Fills 8 7 7 2 2 25 23 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 13 12 11 (box_32) (box_35)

private theorem box_37 : Fills 8 13 7 3 2 24 46 :=
  @Fills.splitB 8 6 7 7 1 2 0 2 24 23 23 (box_15.swap23) (box_36)

private theorem box_38 : Fills 4 6 4 0 2 6 13 :=
  check_sound (decodeTree 8 63 140394222846497558394357501977314072975328997609742276744153513189007567095009111778015110450354209299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_39 : Fills 4 6 4 1 1 8 8 :=
  check_sound (decodeTree 8 63 2042507505915187787367476523131814676907231874006423262161867446413729502889334790855204947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_40 : Fills 8 6 4 1 1 14 21 :=
  @Fills.splitA 4 4 6 4 0 1 1 6 8 13 8 (box_38) (box_39)

private theorem box_41 : Fills 8 6 8 2 2 28 20 :=
  @Fills.splitC 8 6 4 4 1 1 1 1 14 14 20 (box_40) (box_40)

private theorem box_42 : Fills 8 7 2 0 2 6 27 :=
  check_sound (decodeTree 32 63 6210279652911832322372179198304273329574721171739141055338037778903658826475962004023000371799923654573796203395573383913889611440475695300654928197163364552496176297499032058844426299734003081237069872670421857371120683641646153858).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_43 : Fills 8 7 8 1 2 29 26 :=
  @Fills.splitC 8 7 2 6 0 1 2 0 6 23 26 (box_42) (box_15)

private theorem box_44 : Fills 8 13 8 3 4 27 46 :=
  @Fills.splitB 8 6 7 8 2 1 2 2 27 20 26 (box_41) (box_43)

private theorem box_45 : Fills 8 13 15 6 6 51 43 :=
  @Fills.splitC 8 13 7 8 3 3 2 4 24 27 43 (box_37) (box_44)

private theorem box_46 : Fills 8 7 3 1 0 11 25 :=
  check_sound (decodeTree 16 63 361578586801251467626900348144103034233203456241223793524174767512009361488043337536749724921104479612585529142705139501561968905240159480584042374541269411894920670354279532108257916612848643195246469629973597723803070514).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_47 : Fills 8 7 4 0 1 16 26 :=
  @Fills.splitA 4 4 7 4 0 0 1 8 8 13 13 (box_31) (box_31)

private theorem box_48 : Fills 8 7 7 1 1 27 25 :=
  @Fills.splitC 8 7 3 4 1 0 0 1 11 16 25 (box_46) (box_47)

private theorem box_49 : Fills 8 14 7 2 2 26 50 :=
  @Fills.splitB 8 7 7 7 1 1 1 1 26 25 25 (box_48) (box_48)

private theorem box_50 : Fills 4 6 4 1 4 4 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338884690479095970260511707367507374675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_51 : Fills 4 6 4 1 4 6 8 :=
  check_sound (decodeTree 8 63 9645468986943556418257211617156737827407583147750852239752386163053520950315166187225212070789178508577061085779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_52 : Fills 8 6 4 2 3 10 19 :=
  @Fills.splitA 4 4 6 4 1 1 3 4 6 11 8 (box_50) (box_51)

private theorem box_53 : Fills 2 6 4 1 0 3 5 :=
  check_sound (decodeTree 8 63 6295515691437420978544455289158604135663152423014614315035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_54 : Fills 6 6 4 0 1 13 15 :=
  check_sound (decodeTree 16 63 14745656603114541837615892311273904546167864738181302011081935011639854906933836042721946602023922937328474616269702367033424328746899960275273204535630258945176043556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_55 : Fills 8 6 4 1 0 16 20 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 13 5 15 (box_53) (box_54)

private theorem box_56 : Fills 8 6 8 3 3 26 18 :=
  @Fills.splitC 8 6 4 4 2 1 3 0 10 16 18 (box_52) (box_55)

private theorem box_57 : Fills 4 8 4 0 2 7 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313479747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_58 : Fills 4 8 8 0 4 14 16 :=
  @Fills.splitC 4 8 4 4 0 0 2 2 7 7 16 (box_57) (box_57)

private theorem box_59 : Fills 4 8 4 0 1 8 15 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589277825010455119782183357085446457229168717351333122347324134949843297303307354417817552786830131267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_60 : Fills 4 8 4 0 3 7 15 :=
  check_sound (decodeTree 8 63 215153520447883984573119909837339879635376967306975518186734617705872149851075546529061273584272663356914524270000340446613884810427803724666748239639835683).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_61 : Fills 4 8 8 0 4 15 15 :=
  @Fills.splitC 4 8 4 4 0 0 1 3 8 7 15 (box_59) (box_60)

private theorem box_62 : Fills 8 8 8 0 4 29 31 :=
  @Fills.splitA 4 4 8 8 0 0 4 14 15 16 15 (box_58) (box_61)

private theorem box_63 : Fills 8 14 8 3 7 26 49 :=
  @Fills.splitB 8 6 8 8 3 0 3 4 26 18 31 (box_56) (box_62)

private theorem box_64 : Fills 8 14 15 5 9 52 47 :=
  @Fills.splitC 8 14 7 8 2 3 2 7 26 26 47 (box_49) (box_63)

private theorem box_65 : Fills 8 27 15 11 15 46 90 :=
  @Fills.splitB 8 13 14 15 6 5 6 9 46 43 47 (box_45) (box_64)

private theorem box_66 : Fills 8 27 27 22 24 81 79 :=
  @Fills.splitC 8 27 12 15 11 11 9 15 35 46 79 (box_29) (box_65)

private theorem box_67 : Fills 8 13 12 5 7 41 42 :=
  @Fills.splitB 8 6 7 12 2 3 3 4 41 20 22 (box_5) (box_27)

private theorem box_68 : Fills 8 27 12 11 12 35 88 :=
  @Fills.splitB 8 13 14 12 5 6 7 5 35 42 46 (box_67) (box_28)

private theorem box_69 : Fills 8 7 7 2 2 24 24 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 12 12 12 (box_32) (box_32)

private theorem box_70 : Fills 3 7 7 2 4 8 7 :=
  check_sound (decodeTree 8 63 582836991200471788897147093618389514038383152936900164945678323747410559961934271980700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_71 : Fills 5 7 3 1 3 5 14 :=
  check_sound (decodeTree 16 63 11134014300840794656736198002735674378070791933951812623875054356319538523438345782364735976119588102278080026475777547818530046003).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_72 : Fills 5 7 4 0 2 10 15 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725146275913484283308041639349825729993986716363198649371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_73 : Fills 5 7 7 1 5 15 14 :=
  @Fills.splitC 5 7 3 4 1 0 3 2 5 10 14 (box_71) (box_72)

private theorem box_74 : Fills 8 7 7 3 3 23 21 :=
  @Fills.splitA 3 5 7 7 2 1 3 8 15 7 14 (box_70) (box_73)

private theorem box_75 : Fills 8 14 7 5 5 21 45 :=
  @Fills.splitB 8 7 7 7 2 3 2 3 21 24 21 (box_69) (box_74)

private theorem box_76 : Fills 4 6 4 0 1 8 11 :=
  check_sound (decodeTree 8 63 535561457933116628803124483056947018861575012139949116168121373380309486741799726258298542514203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_77 : Fills 8 6 4 0 1 16 22 :=
  @Fills.splitA 4 4 6 4 0 0 1 8 8 11 11 (box_76) (box_76)

private theorem box_78 : Fills 8 6 8 1 2 30 21 :=
  @Fills.splitC 8 6 4 4 0 1 1 1 16 14 21 (box_77) (box_40)

private theorem box_79 : Fills 8 8 2 0 0 9 28 :=
  check_sound (decodeTree 16 63 14749254855469480394136558748671072444132778371489807559199154328344870008934755099467900034630692172100366462003423817516623521467220068471997222863546203600222814275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_80 : Fills 8 8 2 0 1 8 28 :=
  check_sound (decodeTree 32 63 8863607305677182046705023345706442005953819615662850486558103832949689424018694711710102717696200615200760613168682016369229354872612410230324100642231740348875102989479947053465955788904094952114365744897290092402084210181208546600870894730003352011092654687642025224428322947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_81 : Fills 8 8 4 0 1 17 28 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 9 8 28 (box_79) (box_80)

private theorem box_82 : Fills 8 4 4 2 0 12 13 :=
  check_sound (decodeTree 16 63 4563832981003446368044087637976746754959989768807062622080612891695600688975786488350401879856996868305991782934939866022037864938699557341007590405336817175368737945587612283415034474887929922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 8 4 4 2 1 12 11 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501679154747405112965129765658997996015856403505749797366361756364398625792424882160137916186040878881286257698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_84 : Fills 8 8 4 4 1 10 24 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 10 13 11 (box_82) (box_83)

private theorem box_85 : Fills 8 8 8 4 2 27 24 :=
  @Fills.splitC 8 8 4 4 0 4 1 1 17 10 24 (box_81) (box_84)

private theorem box_86 : Fills 8 14 8 5 4 26 45 :=
  @Fills.splitB 8 6 8 8 1 4 2 2 26 21 24 (box_78) (box_85)

private theorem box_87 : Fills 8 14 15 10 9 47 40 :=
  @Fills.splitC 8 14 7 8 5 5 5 4 21 26 40 (box_75) (box_86)

private theorem box_88 : Fills 8 27 15 16 15 41 83 :=
  @Fills.splitB 8 13 14 15 6 10 6 9 41 43 40 (box_45) (box_87)

private theorem box_89 : Fills 8 27 27 27 27 76 72 :=
  @Fills.splitC 8 27 12 15 11 16 12 15 35 41 72 (box_68) (box_88)

private theorem box_90 : Fills 8 54 27 49 51 54 151 :=
  @Fills.splitB 8 27 27 27 22 27 24 27 54 79 72 (box_66) (box_89)

private theorem box_91 : Fills 3 6 6 0 4 7 9 :=
  check_sound (decodeTree 8 63 535300721623373220968285889563431671375282445547760798035611966501125792759917421871848699310100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_92 : Fills 5 6 3 0 0 9 12 :=
  check_sound (decodeTree 8 63 4080055391858125927111074572949585115582803021148832747166873476758324341176185112048001051).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_93 : Fills 5 6 3 1 3 5 11 :=
  check_sound (decodeTree 8 63 1900930007446865860179901007174637154766692899902262494638522147045724812716099099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_94 : Fills 5 6 6 1 3 14 11 :=
  @Fills.splitC 5 6 3 3 0 1 0 3 9 5 11 (box_92) (box_93)

private theorem box_95 : Fills 8 6 6 1 3 21 20 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 14 9 11 (box_91) (box_94)

private theorem box_96 : Fills 8 13 6 3 4 19 45 :=
  @Fills.splitB 8 6 7 6 1 2 3 1 19 20 25 (box_95) (box_10)

private theorem box_97 : Fills 8 6 3 1 0 11 21 :=
  check_sound (decodeTree 16 63 57602795191456304943492023649404093530643281328830744593446946671044330642369535371615177831479596288779671718918824592949716749967671997917472982028814284727463986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_98 : Fills 8 6 7 1 1 27 21 :=
  @Fills.splitC 8 6 3 4 1 0 0 1 11 16 21 (box_97) (box_77)

private theorem box_99 : Fills 8 13 7 2 2 26 46 :=
  @Fills.splitB 8 6 7 7 1 1 1 1 26 21 25 (box_98) (box_48)

private theorem box_100 : Fills 8 13 13 5 6 45 43 :=
  @Fills.splitC 8 13 6 7 3 2 4 2 19 26 43 (box_96) (box_99)

private theorem box_101 : Fills 4 4 6 1 1 11 6 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275100931562839864211702068617523284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_102 : Fills 4 7 6 1 1 11 12 :=
  @Fills.splitB 4 3 4 6 0 1 0 1 11 6 6 (box_18) (box_101)

private theorem box_103 : Fills 8 7 6 2 0 22 24 :=
  @Fills.splitA 4 4 7 6 1 1 0 11 11 12 12 (box_102) (box_102)

private theorem box_104 : Fills 8 7 13 4 2 46 22 :=
  @Fills.splitC 8 7 6 7 2 2 0 2 22 24 22 (box_103) (box_69)

private theorem box_105 : Fills 4 4 6 0 2 12 7 :=
  check_sound (decodeTree 8 63 662836316427308630141613419614287549064012353442215438224864009369066716528570404824745582062568526979122258494949320942108).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_106 : Fills 4 7 6 0 2 12 13 :=
  @Fills.splitB 4 3 4 6 0 0 0 2 12 6 7 (box_18) (box_105)

private theorem box_107 : Fills 8 7 6 1 1 23 25 :=
  @Fills.splitA 4 4 7 6 0 1 1 12 11 13 12 (box_106) (box_102)

private theorem box_108 : Fills 8 7 13 3 3 47 23 :=
  @Fills.splitC 8 7 6 7 1 2 1 2 23 24 23 (box_107) (box_69)

private theorem box_109 : Fills 8 14 13 7 5 43 45 :=
  @Fills.splitB 8 7 7 13 4 3 2 3 43 22 23 (box_104) (box_108)

private theorem box_110 : Fills 8 27 13 12 11 38 88 :=
  @Fills.splitB 8 13 14 13 5 7 6 5 38 43 45 (box_100) (box_109)

private theorem box_111 : Fills 4 6 7 0 5 13 10 :=
  check_sound (decodeTree 8 63 11943419611520010968249146575564255940583469075652386257192838842477616066025869517167994117658629231889778744164071594665109424006696130076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 4 6 3 0 3 4 12 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400880422605406901638124880403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_113 : Fills 4 6 7 1 4 10 11 :=
  @Fills.splitC 4 6 3 4 0 1 3 1 4 6 11 (box_112) (box_101.swap23)

private theorem box_114 : Fills 8 6 7 1 4 23 21 :=
  @Fills.splitA 4 4 6 7 0 1 4 13 10 10 11 (box_111) (box_113)

private theorem box_115 : Fills 8 13 7 4 7 20 44 :=
  @Fills.splitB 8 6 7 7 1 3 4 3 20 21 23 (box_114) (box_74.swap23)

private theorem box_116 : Fills 8 13 14 6 9 46 42 :=
  @Fills.splitC 8 13 7 7 2 4 2 7 26 20 42 (box_99) (box_115)

private theorem box_117 : Fills 8 14 7 4 4 22 48 :=
  @Fills.splitB 8 7 7 7 2 2 2 2 22 24 24 (box_69) (box_69)

private theorem box_118 : Fills 8 14 14 8 8 44 44 :=
  @Fills.splitC 8 14 7 7 4 4 4 4 22 22 44 (box_117) (box_117)

private theorem box_119 : Fills 8 27 14 14 17 38 86 :=
  @Fills.splitB 8 13 14 14 6 8 9 8 38 42 44 (box_116) (box_118)

private theorem box_120 : Fills 8 27 27 26 28 76 74 :=
  @Fills.splitC 8 27 13 14 12 14 11 17 38 38 74 (box_110) (box_119)

private theorem box_121 : Fills 8 6 4 1 0 14 23 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 11 5 18 (box_53) (box_13.swap23)

private theorem box_122 : Fills 2 6 5 1 0 4 5 :=
  check_sound (decodeTree 8 63 432624544104365360557125554285573292420880092987335688618897268420635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_123 : Fills 6 6 5 0 1 14 18 :=
  check_sound (decodeTree 16 63 21552091902905733363046914380179302360241837456915920513657820354786634789700683098915985887331537123792104775500949655033701055109091309173536247557464126825404908615528799847948346664753433139460023859821646577700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_124 : Fills 8 6 5 1 0 18 23 :=
  @Fills.splitA 2 6 6 5 1 0 0 4 14 5 18 (box_122) (box_123)

private theorem box_125 : Fills 8 6 9 2 0 32 22 :=
  @Fills.splitC 8 6 4 5 1 1 0 0 14 18 22 (box_121) (box_124)

private theorem box_126 : Fills 4 7 4 0 4 4 17 :=
  check_sound (decodeTree 8 63 45560530140144237376254118424624568301642462933602006433248527129812224740271301825059852240688462627588064700394229411388177729090587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_127 : Fills 4 7 4 1 3 9 6 :=
  check_sound (decodeTree 8 63 3130133645000133394883094352902999518897801643070119706328816500491341874138113080076124697127390857204574863886417743510928736434227868382929499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_128 : Fills 8 7 4 1 3 13 23 :=
  @Fills.splitA 4 4 7 4 0 1 3 4 9 17 6 (box_126) (box_127)

private theorem box_129 : Fills 4 3 5 0 0 10 6 :=
  check_sound (decodeTree 8 63 432624544104365360557125553630661667331211493826680878947726449524756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_130 : Fills 4 4 5 1 2 9 5 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744872709344935264080565519938386733416980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_131 : Fills 4 7 5 1 2 9 11 :=
  @Fills.splitB 4 3 4 5 0 1 0 2 9 6 5 (box_129) (box_130)

private theorem box_132 : Fills 8 7 5 2 1 18 22 :=
  @Fills.splitA 4 4 7 5 1 1 1 9 9 11 11 (box_131) (box_131)

private theorem box_133 : Fills 8 7 9 3 4 31 21 :=
  @Fills.splitC 8 7 4 5 1 2 3 1 13 18 21 (box_128) (box_132)

private theorem box_134 : Fills 8 13 9 5 4 29 43 :=
  @Fills.splitB 8 6 7 9 2 3 0 4 29 22 21 (box_125) (box_133)

private theorem box_135 : Fills 4 7 4 0 0 8 14 :=
  check_sound (decodeTree 8 63 3130895791051147167595526327185458604811885129043030140622711077883771380958313164812934751152126777229001012146118273678915982902420236497739803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_136 : Fills 8 7 4 0 0 16 28 :=
  @Fills.splitA 4 4 7 4 0 0 0 8 8 14 14 (box_135) (box_135)

private theorem box_137 : Fills 8 3 5 1 0 17 11 :=
  check_sound (decodeTree 8 63 2353228409152738422825948368830470999191150188638523149696301248247350708362856527623097289804685157193115674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_138 : Fills 8 4 5 0 1 18 16 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366820791454045425013293962789706076428594784661047833135048290973161195951009576353950481675643682078972812218660928734767424432823339460667980180299642346028262232892218314818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_139 : Fills 8 7 5 1 1 17 27 :=
  @Fills.splitB 8 3 4 5 1 0 0 1 17 11 16 (box_137) (box_138)

private theorem box_140 : Fills 8 7 9 1 1 33 27 :=
  @Fills.splitC 8 7 4 5 0 1 0 1 16 17 27 (box_136) (box_139)

private theorem box_141 : Fills 8 14 9 4 5 30 48 :=
  @Fills.splitB 8 7 7 9 1 3 1 4 30 27 21 (box_140) (box_133)

private theorem box_142 : Fills 8 27 9 9 9 25 91 :=
  @Fills.splitB 8 13 14 9 5 4 4 5 25 43 48 (box_134) (box_141)

private theorem box_143 : Fills 8 13 18 10 8 58 38 :=
  @Fills.splitC 8 13 9 9 5 5 4 4 29 29 38 (box_134) (box_134)

private theorem box_144 : Fills 8 14 18 8 10 60 44 :=
  @Fills.splitC 8 14 9 9 4 4 5 5 30 30 44 (box_141) (box_141)

private theorem box_145 : Fills 8 27 18 18 18 50 82 :=
  @Fills.splitB 8 13 14 18 10 8 8 10 50 38 44 (box_143) (box_144)

private theorem box_146 : Fills 8 27 27 27 27 75 73 :=
  @Fills.splitC 8 27 9 18 9 18 9 18 25 50 73 (box_142) (box_145)

private theorem box_147 : Fills 8 54 27 53 55 49 147 :=
  @Fills.splitB 8 27 27 27 26 27 28 27 49 74 73 (box_120) (box_146)

private theorem box_148 : Fills 8 54 54 102 106 103 98 :=
  @Fills.splitC 8 54 27 27 49 53 51 55 54 49 98 (box_90) (box_147)

private theorem box_149 : Fills 8 13 6 2 4 20 47 :=
  @Fills.splitB 8 6 7 6 1 1 3 1 20 20 27 (box_95) (box_98.swap23)

private theorem box_150 : Fills 8 13 13 5 6 44 44 :=
  @Fills.splitC 8 13 6 7 2 3 4 2 20 24 44 (box_149) (box_37)

private theorem box_151 : Fills 4 6 6 1 4 10 9 :=
  check_sound (decodeTree 8 63 399376259920794072297543297608441563222270087737489120677777642062362365444961835748428942100047804051032157689099273105112555202463779437270556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_152 : Fills 8 6 6 2 3 20 18 :=
  @Fills.splitA 4 4 6 6 1 1 3 10 10 9 9 (box_151) (box_151)

private theorem box_153 : Fills 8 13 6 4 4 18 43 :=
  @Fills.splitB 8 6 7 6 2 2 3 1 18 18 25 (box_152) (box_10)

private theorem box_154 : Fills 8 13 7 4 3 23 43 :=
  @Fills.splitB 8 6 7 7 2 2 1 2 23 20 23 (box_10.swap23) (box_36)

private theorem box_155 : Fills 8 13 13 8 7 41 39 :=
  @Fills.splitC 8 13 6 7 4 4 4 3 18 23 39 (box_153) (box_154)

private theorem box_156 : Fills 8 26 13 13 13 36 83 :=
  @Fills.splitB 8 13 13 13 5 8 6 7 36 44 39 (box_150) (box_155)

private theorem box_157 : Fills 8 26 13 10 12 40 86 :=
  @Fills.splitB 8 13 13 13 5 5 6 6 40 43 43 (box_100) (box_100)

private theorem box_158 : Fills 8 26 26 23 25 76 73 :=
  @Fills.splitC 8 26 13 13 13 10 13 12 36 40 73 (box_156) (box_157)

private theorem box_159 : Fills 8 3 5 0 2 18 10 :=
  check_sound (decodeTree 16 63 2582959268154822512226246650308500524874577946819610917020464682891646002285445695708651020258693003049839862346498146354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_160 : Fills 8 7 5 0 3 18 26 :=
  @Fills.splitB 8 3 4 5 0 0 2 1 18 10 16 (box_159) (box_138)

private theorem box_161 : Fills 8 7 8 0 2 32 26 :=
  @Fills.splitC 8 7 4 4 0 0 1 1 16 16 26 (box_47) (box_47)

private theorem box_162 : Fills 8 7 13 0 5 50 26 :=
  @Fills.splitC 8 7 5 8 0 0 3 2 18 32 26 (box_160) (box_161)

private theorem box_163 : Fills 8 14 13 4 7 46 48 :=
  @Fills.splitB 8 7 7 13 0 4 5 2 46 26 22 (box_162) (box_104)

private theorem box_164 : Fills 8 7 7 3 3 22 22 :=
  @Fills.splitA 3 5 7 7 2 1 3 8 14 7 15 (box_70) (box_73.swap23)

private theorem box_165 : Fills 8 7 13 6 3 43 19 :=
  @Fills.splitC 8 7 6 7 3 3 0 3 21 22 19 (box_23) (box_164)

private theorem box_166 : Fills 8 14 13 9 5 40 43 :=
  @Fills.splitB 8 7 7 13 3 6 2 3 40 24 19 (box_37.swap23) (box_165)

private theorem box_167 : Fills 8 14 26 13 12 86 39 :=
  @Fills.splitC 8 14 13 13 4 9 7 5 46 40 39 (box_163) (box_166)

private theorem box_168 : Fills 8 28 26 26 24 73 78 :=
  @Fills.splitB 8 14 14 26 13 13 12 12 73 39 39 (box_167) (box_167)

private theorem box_169 : Fills 8 54 26 49 49 50 151 :=
  @Fills.splitB 8 26 28 26 23 26 25 24 50 73 78 (box_158) (box_168)

private theorem box_170 : Fills 4 6 4 0 2 8 10 :=
  check_sound (decodeTree 8 63 432623100422761695226795491978048823785163343993547026542374636868123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_171 : Fills 8 6 4 0 2 14 23 :=
  @Fills.splitA 4 4 6 4 0 0 2 6 8 13 10 (box_38) (box_170)

private theorem box_172 : Fills 2 6 6 1 0 5 5 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753340731216241300457423373836463911964738981834780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_173 : Fills 6 3 6 0 1 18 8 :=
  check_sound (decodeTree 8 63 113409550037224441833533077277612012435268690811267031873798306772085125131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_174 : Fills 6 6 6 0 1 18 17 :=
  @Fills.splitB 6 3 3 6 0 0 0 1 18 9 8 (box_12) (box_173)

private theorem box_175 : Fills 8 6 6 1 0 23 22 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 18 5 17 (box_172) (box_174)

private theorem box_176 : Fills 8 6 10 1 2 37 22 :=
  @Fills.splitC 8 6 4 6 0 1 2 0 14 23 22 (box_171) (box_175)

private theorem box_177 : Fills 3 7 5 1 2 8 6 :=
  check_sound (decodeTree 8 63 498315498741786039830627404347202910567295587344820064488699204832979275823428703760923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_178 : Fills 5 7 5 0 3 10 18 :=
  check_sound (decodeTree 16 63 247391080634319717598410458286690828123169913234717546084914447624635408500283125764811229418720716218984393109209471287136824540916773238688840502294754008080278166758232115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_179 : Fills 8 7 5 1 2 18 24 :=
  @Fills.splitA 3 5 7 5 1 0 2 8 10 6 18 (box_177) (box_178)

private theorem box_180 : Fills 8 7 10 2 4 36 23 :=
  @Fills.splitC 8 7 5 5 1 1 2 2 18 18 23 (box_179) (box_179)

private theorem box_181 : Fills 8 13 10 3 6 35 45 :=
  @Fills.splitB 8 6 7 10 1 2 2 4 35 22 23 (box_176) (box_180)

private theorem box_182 : Fills 8 13 19 8 10 64 40 :=
  @Fills.splitC 8 13 9 10 5 3 4 6 29 35 40 (box_134) (box_181)

private theorem box_183 : Fills 4 7 4 0 3 4 18 :=
  check_sound (decodeTree 16 63 4563832964007336543635519498433495769127981498585411939607797446985568635999119748075617145030809993436154413635157321520855979254935308527925151435968654723506134034402002729153962609488756787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_184 : Fills 4 7 4 1 2 9 7 :=
  check_sound (decodeTree 8 63 662831581656077217616527171369578481448540748025563080106278156200514323507008519252076669194653818614262922374277392638555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_185 : Fills 8 7 4 1 2 13 25 :=
  @Fills.splitA 4 4 7 4 0 1 2 4 9 18 7 (box_183) (box_184)

private theorem box_186 : Fills 8 7 10 3 2 35 23 :=
  @Fills.splitC 8 7 4 6 1 2 2 0 13 22 23 (box_185) (box_103)

private theorem box_187 : Fills 8 14 10 6 4 32 46 :=
  @Fills.splitB 8 7 7 10 3 3 2 2 32 23 23 (box_186) (box_186)

private theorem box_188 : Fills 8 14 19 10 9 62 42 :=
  @Fills.splitC 8 14 9 10 4 6 5 4 30 32 42 (box_141) (box_187)

private theorem box_189 : Fills 8 27 19 18 19 54 82 :=
  @Fills.splitB 8 13 14 19 8 10 10 9 54 40 42 (box_182) (box_188)

private theorem box_190 : Fills 8 27 28 27 28 79 73 :=
  @Fills.splitC 8 27 9 19 9 18 9 19 25 54 73 (box_142) (box_189)

private theorem box_191 : Fills 8 54 28 54 56 52 146 :=
  @Fills.splitB 8 27 27 28 27 27 28 28 52 73 73 (box_190) (box_190)

private theorem box_192 : Fills 8 54 54 103 105 102 97 :=
  @Fills.splitC 8 54 26 28 49 54 49 56 50 52 97 (box_169) (box_191)

private theorem box_193 : Fills 8 108 54 205 211 0 195 :=
  @Fills.splitB 8 54 54 54 102 103 106 105 0 98 97 (box_148) (box_192)

private theorem box_194 : Fills 5 6 2 1 1 3 13 :=
  check_sound (decodeTree 16 63 2046487061028965823153022246484674269853571847444017329641184476919078341672649147080572979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_195 : Fills 5 6 4 0 2 9 14 :=
  check_sound (decodeTree 8 63 2527886186050152036933463386279330933010353719590225003059346869855324829125121620734447786425607066714190074453284882).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_196 : Fills 5 6 6 1 3 12 13 :=
  @Fills.splitC 5 6 2 4 1 0 1 2 3 9 13 (box_194) (box_195)

private theorem box_197 : Fills 8 6 6 1 3 19 22 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 12 9 13 (box_91) (box_196)

private theorem box_198 : Fills 8 6 12 2 3 42 21 :=
  @Fills.splitC 8 6 6 6 1 1 3 0 19 23 21 (box_197) (box_175)

private theorem box_199 : Fills 3 7 6 0 6 6 11 :=
  check_sound (decodeTree 8 63 27662182218366293412241342890435538160077649137003007401129738035418139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_200 : Fills 5 3 6 1 3 13 4 :=
  check_sound (decodeTree 8 63 432519231807188248148054450817845392934888834495260327906540316612124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_201 : Fills 5 7 6 1 5 13 13 :=
  @Fills.splitB 5 3 4 6 1 0 3 2 13 4 9 (box_200) (box_195.swap23)

private theorem box_202 : Fills 8 7 6 1 5 19 24 :=
  @Fills.splitA 3 5 7 6 0 1 5 6 13 11 13 (box_199) (box_201)

private theorem box_203 : Fills 8 7 12 4 5 40 21 :=
  @Fills.splitC 8 7 6 6 3 1 0 5 21 19 21 (box_23) (box_202)

private theorem box_204 : Fills 8 13 12 6 8 38 42 :=
  @Fills.splitB 8 6 7 12 2 4 3 5 38 21 21 (box_198) (box_203)

private theorem box_205 : Fills 8 7 6 0 5 20 26 :=
  @Fills.splitA 4 4 7 6 0 0 5 10 10 13 13 (box_111.swap23) (box_111.swap23)

private theorem box_206 : Fills 8 7 12 2 5 42 24 :=
  @Fills.splitC 8 7 6 6 2 0 0 5 22 20 24 (box_103) (box_205)

private theorem box_207 : Fills 8 7 12 4 2 40 23 :=
  @Fills.splitC 8 7 6 6 2 2 1 1 20 20 23 (box_10) (box_10)

private theorem box_208 : Fills 8 14 12 6 7 38 47 :=
  @Fills.splitB 8 7 7 12 2 4 5 2 38 24 23 (box_206) (box_207)

private theorem box_209 : Fills 8 27 12 12 15 32 89 :=
  @Fills.splitB 8 13 14 12 6 6 8 7 32 42 47 (box_204) (box_208)

private theorem box_210 : Fills 8 13 7 2 6 23 47 :=
  @Fills.splitB 8 6 7 7 0 2 4 2 23 22 25 (box_26.swap23) (box_36.swap23)

private theorem box_211 : Fills 8 13 15 5 10 50 44 :=
  @Fills.splitC 8 13 7 8 2 3 6 4 23 27 44 (box_210) (box_44)

private theorem box_212 : Fills 8 8 7 2 3 25 26 :=
  @Fills.splitB 8 2 6 7 0 2 2 1 25 6 20 (box_42.swap23) (box_10.swap23)

private theorem box_213 : Fills 8 14 7 3 3 24 49 :=
  @Fills.splitB 8 6 8 7 1 2 0 3 24 23 26 (box_15.swap23) (box_212)

private theorem box_214 : Fills 8 7 8 2 4 26 24 :=
  @Fills.splitC 8 7 4 4 1 1 2 2 13 13 24 (box_185) (box_185)

private theorem box_215 : Fills 8 14 8 4 8 24 48 :=
  @Fills.splitB 8 7 7 8 2 2 4 4 24 24 24 (box_214) (box_214)

private theorem box_216 : Fills 8 14 15 7 11 48 45 :=
  @Fills.splitC 8 14 7 8 3 4 3 8 24 24 45 (box_213) (box_215)

private theorem box_217 : Fills 8 27 15 12 21 43 89 :=
  @Fills.splitB 8 13 14 15 5 7 10 11 43 44 45 (box_211) (box_216)

private theorem box_218 : Fills 8 27 27 24 36 75 77 :=
  @Fills.splitC 8 27 12 15 12 12 15 21 32 43 77 (box_209) (box_217)

private theorem box_219 : Fills 8 54 27 48 72 51 154 :=
  @Fills.splitB 8 27 27 27 24 24 36 36 51 77 77 (box_218) (box_218)

private theorem box_220 : Fills 4 6 3 0 1 6 11 :=
  check_sound (decodeTree 8 63 402537586682987495744617692824024600105117598007341357817883).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_221 : Fills 4 6 4 2 0 6 9 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911868938197611715245057364199333884312309671109302456712694561257530459918827466725636367343643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_222 : Fills 4 6 7 2 1 12 9 :=
  @Fills.splitC 4 6 3 4 0 2 1 0 6 6 9 (box_220) (box_221)

private theorem box_223 : Fills 8 6 7 2 1 24 21 :=
  @Fills.splitA 4 4 6 7 0 2 1 12 12 12 9 (box_22.swap23) (box_222)

private theorem box_224 : Fills 8 13 7 4 3 22 45 :=
  @Fills.splitB 8 6 7 7 2 2 1 2 22 21 24 (box_223) (box_69)

private theorem box_225 : Fills 8 13 13 6 7 42 43 :=
  @Fills.splitC 8 13 6 7 2 4 4 3 20 22 43 (box_149) (box_224)

private theorem box_226 : Fills 8 27 13 12 16 36 89 :=
  @Fills.splitB 8 13 14 13 6 6 7 9 36 43 46 (box_225) (box_116.swap23)

private theorem box_227 : Fills 3 7 7 0 5 8 11 :=
  check_sound (decodeTree 8 63 535300721623373220970121643663742586206015582558075356713528521536088002073312996082250054219292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_228 : Fills 5 7 3 0 3 6 16 :=
  check_sound (decodeTree 16 63 11093399683012235055806619226995498247330124068518827100396146287706993583493476067788416072202101807643397708481668099457245839411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_229 : Fills 5 7 4 2 0 8 14 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725145948536961367649302144589170639719487519592681128091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_230 : Fills 5 7 7 2 3 14 14 :=
  @Fills.splitC 5 7 3 4 0 2 3 0 6 8 14 (box_228) (box_229)

private theorem box_231 : Fills 8 7 7 2 3 22 25 :=
  @Fills.splitA 3 5 7 7 0 2 3 8 14 11 14 (box_227) (box_230)

private theorem box_232 : Fills 8 13 7 3 7 21 46 :=
  @Fills.splitB 8 6 7 7 1 2 4 3 21 21 25 (box_114) (box_231)

private theorem box_233 : Fills 8 13 14 6 9 45 43 :=
  @Fills.splitC 8 13 7 7 3 3 2 7 24 21 43 (box_37) (box_232)

private theorem box_234 : Fills 3 7 7 0 5 9 10 :=
  check_sound (decodeTree 8 63 2223346676637541919315949469227313971962493565215002509304319097254828368443885083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_235 : Fills 8 7 7 2 3 23 24 :=
  @Fills.splitA 3 5 7 7 0 2 3 9 14 10 14 (box_234) (box_230)

private theorem box_236 : Fills 8 14 7 4 6 21 48 :=
  @Fills.splitB 8 7 7 7 2 2 3 3 21 24 24 (box_235) (box_235)

private theorem box_237 : Fills 4 7 3 0 2 5 14 :=
  check_sound (decodeTree 8 63 24015406353703566714453539902649217457262030255120923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_238 : Fills 4 7 4 0 2 7 14 :=
  check_sound (decodeTree 8 63 45560530134277386142178112467634841640731165846146784549106301360217330417443896900026452109445726370834876333918514216843232590586395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_239 : Fills 4 7 7 0 4 12 14 :=
  @Fills.splitC 4 7 3 4 0 0 2 2 5 7 14 (box_237) (box_238)

private theorem box_240 : Fills 8 7 7 1 3 25 25 :=
  @Fills.splitA 4 4 7 7 0 1 3 12 13 14 11 (box_239) (box_35)

private theorem box_241 : Fills 8 14 7 3 5 23 49 :=
  @Fills.splitB 8 7 7 7 2 1 2 3 23 24 25 (box_69) (box_240)

private theorem box_242 : Fills 8 14 14 7 11 44 45 :=
  @Fills.splitC 8 14 7 7 4 3 6 5 21 23 45 (box_236) (box_241)

private theorem box_243 : Fills 8 27 14 13 20 38 88 :=
  @Fills.splitB 8 13 14 14 6 7 9 11 38 43 45 (box_233) (box_242)

private theorem box_244 : Fills 8 27 27 25 36 74 76 :=
  @Fills.splitC 8 27 13 14 12 13 16 20 36 38 76 (box_226) (box_243)

private theorem box_245 : Fills 8 54 27 49 72 50 153 :=
  @Fills.splitB 8 27 27 27 24 25 36 36 50 77 76 (box_218) (box_244)

private theorem box_246 : Fills 8 54 54 97 144 101 105 :=
  @Fills.splitC 8 54 27 27 48 49 72 72 51 50 105 (box_219) (box_245)

private theorem box_247 : Fills 8 13 12 4 8 40 45 :=
  @Fills.splitB 8 6 7 12 2 2 3 5 40 21 24 (box_198) (box_206)

private theorem box_248 : Fills 8 26 12 10 16 34 87 :=
  @Fills.splitB 8 13 13 12 4 6 8 8 34 45 42 (box_247) (box_204)

private theorem box_249 : Fills 4 6 6 0 3 12 10 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118319850320730652107287925492177156955126767857886358307093100429947174661243412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_250 : Fills 8 6 6 0 3 23 21 :=
  @Fills.splitA 4 4 6 6 0 0 3 12 11 10 11 (box_249) (box_1)

private theorem box_251 : Fills 8 12 6 1 3 22 44 :=
  @Fills.splitB 8 6 6 6 0 1 3 0 22 21 23 (box_250) (box_175.swap23)

private theorem box_252 : Fills 8 6 4 0 3 12 24 :=
  @Fills.splitA 4 4 6 4 0 0 3 6 6 12 12 (box_21.swap23) (box_21.swap23)

private theorem box_253 : Fills 4 6 4 0 0 8 12 :=
  check_sound (decodeTree 8 63 662995184700636145862153702687408537145846183697510293881118516212302080486720988963434814960479076648109065117807111987227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_254 : Fills 8 6 4 0 0 16 24 :=
  @Fills.splitA 4 4 6 4 0 0 0 8 8 12 12 (box_253) (box_253)

private theorem box_255 : Fills 8 6 8 0 3 28 24 :=
  @Fills.splitC 8 6 4 4 0 0 3 0 12 16 24 (box_252) (box_254)

private theorem box_256 : Fills 8 6 4 2 0 14 19 :=
  @Fills.splitA 4 4 6 4 1 1 0 6 8 11 8 (box_101.swap23) (box_39)

private theorem box_257 : Fills 8 6 8 4 3 24 17 :=
  @Fills.splitC 8 6 4 4 2 2 3 0 10 14 17 (box_52) (box_256)

private theorem box_258 : Fills 8 12 8 4 6 24 41 :=
  @Fills.splitB 8 6 6 8 0 4 3 3 24 24 17 (box_255) (box_257)

private theorem box_259 : Fills 8 12 14 5 9 46 40 :=
  @Fills.splitC 8 12 6 8 1 4 3 6 22 24 40 (box_251) (box_258)

private theorem box_260 : Fills 8 14 7 5 5 20 47 :=
  @Fills.splitB 8 7 7 7 2 3 2 3 20 25 22 (box_36.swap23) (box_164)

private theorem box_261 : Fills 8 14 14 9 9 42 43 :=
  @Fills.splitC 8 14 7 7 4 5 4 5 22 20 43 (box_117) (box_260)

private theorem box_262 : Fills 8 26 14 14 18 37 83 :=
  @Fills.splitB 8 12 14 14 5 9 9 9 37 40 43 (box_259) (box_261)

private theorem box_263 : Fills 8 26 26 24 34 71 73 :=
  @Fills.splitC 8 26 12 14 10 14 16 18 34 37 73 (box_248) (box_262)

private theorem box_264 : Fills 8 7 13 3 7 44 22 :=
  @Fills.splitC 8 7 6 7 0 3 4 3 22 22 22 (box_26) (box_164)

private theorem box_265 : Fills 8 14 13 7 10 40 45 :=
  @Fills.splitB 8 7 7 13 4 3 3 7 40 23 22 (box_154.swap23) (box_264)

private theorem box_266 : Fills 8 14 26 13 19 82 39 :=
  @Fills.splitC 8 14 13 13 6 7 9 10 42 40 39 (box_116.swap23) (box_265)

private theorem box_267 : Fills 8 28 26 26 38 69 78 :=
  @Fills.splitB 8 14 14 26 13 13 19 19 69 39 39 (box_266) (box_266)

private theorem box_268 : Fills 8 54 26 50 72 45 151 :=
  @Fills.splitB 8 26 28 26 24 26 34 38 45 73 78 (box_263) (box_267)

private theorem box_269 : Fills 8 13 14 5 8 47 44 :=
  @Fills.splitC 8 13 7 7 3 2 2 6 24 23 44 (box_37) (box_210)

private theorem box_270 : Fills 8 26 14 11 17 41 86 :=
  @Fills.splitB 8 13 13 14 6 5 9 8 41 42 44 (box_116) (box_269)

private theorem box_271 : Fills 8 26 28 25 35 78 72 :=
  @Fills.splitC 8 26 14 14 11 14 17 18 41 37 72 (box_270) (box_262)

private theorem box_272 : Fills 8 10 7 0 6 26 36 :=
  @Fills.splitB 8 5 5 7 0 0 3 3 26 18 18 (box_160.swap23) (box_160.swap23)

private theorem box_273 : Fills 8 14 7 0 7 26 52 :=
  @Fills.splitB 8 4 10 7 0 0 1 6 26 16 36 (box_47.swap23) (box_272)

private theorem box_274 : Fills 8 14 14 4 11 48 48 :=
  @Fills.splitC 8 14 7 7 0 4 7 4 26 22 48 (box_273) (box_117)

private theorem box_275 : Fills 8 28 14 12 19 40 92 :=
  @Fills.splitB 8 14 14 14 4 8 11 8 40 48 44 (box_274) (box_118)

private theorem box_276 : Fills 8 6 6 2 0 21 21 :=
  @Fills.splitA 4 4 6 6 1 1 0 10 11 11 10 (box_3.swap23) (box_3)

private theorem box_277 : Fills 8 2 6 0 1 23 7 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677372634772423543051272824020881552647366814446077843001131890569709560157243749506458226857779418775146562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_278 : Fills 8 8 6 2 1 21 28 :=
  @Fills.splitB 8 2 6 6 0 2 1 0 21 7 21 (box_277) (box_276)

private theorem box_279 : Fills 8 14 6 4 1 19 49 :=
  @Fills.splitB 8 6 8 6 2 2 0 1 19 21 28 (box_276) (box_278)

private theorem box_280 : Fills 8 14 8 4 7 24 49 :=
  @Fills.splitB 8 7 7 8 2 2 4 3 24 24 25 (box_214) (box_212.swap23)

private theorem box_281 : Fills 8 14 14 8 8 43 45 :=
  @Fills.splitC 8 14 6 8 4 4 1 7 19 24 45 (box_279) (box_280)

private theorem box_282 : Fills 8 14 6 3 5 19 48 :=
  @Fills.splitB 8 7 7 6 2 1 1 4 19 25 23 (box_10) (box_114.swap23)

private theorem box_283 : Fills 8 4 4 0 1 15 15 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836121004658393211089916633865674087778869447677852061674114270203567760965698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_284 : Fills 8 8 4 0 2 15 30 :=
  @Fills.splitB 8 4 4 4 0 0 1 1 15 15 15 (box_283) (box_283)

private theorem box_285 : Fills 8 4 4 0 2 14 14 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272593573222053459409998455828133775649180324233422318862625273693928108134751079155060086748071352877977334303995162001324736034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_286 : Fills 8 4 4 0 1 14 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313504322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_287 : Fills 8 8 4 0 3 14 30 :=
  @Fills.splitB 8 4 4 4 0 0 2 1 14 14 16 (box_285) (box_286)

private theorem box_288 : Fills 8 8 8 0 5 29 30 :=
  @Fills.splitC 8 8 4 4 0 0 2 3 15 14 30 (box_284) (box_287)

private theorem box_289 : Fills 8 14 8 3 8 26 48 :=
  @Fills.splitB 8 6 8 8 3 0 3 5 26 18 30 (box_56) (box_288)

private theorem box_290 : Fills 8 14 14 6 13 45 45 :=
  @Fills.splitC 8 14 6 8 3 3 5 8 19 26 45 (box_282) (box_289)

private theorem box_291 : Fills 8 28 14 14 21 37 90 :=
  @Fills.splitB 8 14 14 14 8 6 8 13 37 45 45 (box_281) (box_290)

private theorem box_292 : Fills 8 28 28 26 40 77 78 :=
  @Fills.splitC 8 28 14 14 12 14 19 21 40 37 78 (box_275) (box_291)

private theorem box_293 : Fills 8 54 28 51 75 52 150 :=
  @Fills.splitB 8 26 28 28 25 26 35 40 52 72 78 (box_271) (box_292)

private theorem box_294 : Fills 8 54 54 101 147 97 100 :=
  @Fills.splitC 8 54 26 28 50 51 72 75 45 52 100 (box_268) (box_293)

private theorem box_295 : Fills 8 108 54 198 291 0 205 :=
  @Fills.splitB 8 54 54 54 97 101 144 147 0 105 100 (box_246) (box_294)

private theorem box_296 : Fills 6 6 6 0 2 17 17 :=
  check_sound (decodeTree 16 63 4563694001381471871451764656171966336526129144045369917203817954446621651242607744566906006283931109661772825982323343440848118547920959568756225915448730251252926939948616759155761422935883826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_297 : Fills 10 6 6 1 1 28 27 :=
  @Fills.splitA 4 6 6 6 1 0 1 11 17 10 17 (box_3) (box_296)

private theorem box_298 : Fills 10 12 6 2 2 27 54 :=
  @Fills.splitB 10 6 6 6 1 1 1 1 27 27 27 (box_297) (box_297)

private theorem box_299 : Fills 5 6 3 0 3 6 13 :=
  check_sound (decodeTree 8 63 2043019415553282502609169684752044033362518684346466942678124616789363340306249256985511451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_300 : Fills 5 6 4 1 1 9 12 :=
  check_sound (decodeTree 8 63 1228324556393407715398253626573397382551198637028174730685955493405678324397378418805211803159147440476613333011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_301 : Fills 5 6 7 1 4 15 12 :=
  @Fills.splitC 5 6 3 4 0 1 3 1 6 9 12 (box_299) (box_300)

private theorem box_302 : Fills 10 6 7 2 3 30 24 :=
  @Fills.splitA 5 5 6 7 1 1 3 15 15 12 12 (box_301) (box_301)

private theorem box_303 : Fills 6 6 7 0 2 19 18 :=
  @Fills.splitC 6 6 3 4 0 0 1 1 8 11 18 (box_173.swap23) (box_13.swap23)

private theorem box_304 : Fills 10 6 7 1 1 31 29 :=
  @Fills.splitA 4 6 6 7 1 0 1 12 19 11 18 (box_102.swap23) (box_303)

private theorem box_305 : Fills 10 12 7 3 4 29 53 :=
  @Fills.splitB 10 6 6 7 2 1 3 1 29 24 29 (box_302) (box_304)

private theorem box_306 : Fills 10 12 13 5 6 56 51 :=
  @Fills.splitC 10 12 6 7 2 3 2 4 27 29 51 (box_298) (box_305)

private theorem box_307 : Fills 5 6 6 0 0 15 15 :=
  check_sound (decodeTree 8 63 893195090066414314084162842001674660337200182796919069670344102628280713081754736833431590630188789762899598909544303605999735813331174936596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_308 : Fills 10 6 6 0 0 30 30 :=
  @Fills.splitA 5 5 6 6 0 0 0 15 15 15 15 (box_307) (box_307)

private theorem box_309 : Fills 5 3 6 3 0 12 3 :=
  check_sound (decodeTree 8 63 1900922770468895513304849289137813123798003433756849092951230339040267189480935580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_310 : Fills 5 4 6 0 0 15 10 :=
  check_sound (decodeTree 8 63 152787220221256475736398985409344103557723628762573277433784006967604865242107568751781695508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_311 : Fills 5 7 6 3 0 12 13 :=
  @Fills.splitB 5 3 4 6 3 0 0 0 12 3 10 (box_309) (box_310)

private theorem box_312 : Fills 5 3 6 0 3 15 5 :=
  check_sound (decodeTree 8 63 7251447488452862773748917833381381002676175098648014984768926249006551093780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_313 : Fills 5 7 6 0 3 15 15 :=
  @Fills.splitB 5 3 4 6 0 0 3 0 15 5 10 (box_312) (box_310)

private theorem box_314 : Fills 10 7 6 3 0 27 28 :=
  @Fills.splitA 5 5 7 6 3 0 0 12 15 13 15 (box_311) (box_313)

private theorem box_315 : Fills 10 13 6 3 0 27 58 :=
  @Fills.splitB 10 6 7 6 0 3 0 0 27 30 28 (box_308) (box_314)

private theorem box_316 : Fills 5 6 4 1 3 8 11 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685968971398771957802073426479501727081379998542148627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_317 : Fills 5 6 7 1 3 17 11 :=
  @Fills.splitC 5 6 3 4 0 1 0 3 9 8 11 (box_92) (box_316)

private theorem box_318 : Fills 10 6 7 1 3 30 27 :=
  @Fills.splitA 5 5 6 7 0 1 3 13 17 16 11 (box_25.swap23) (box_317)

private theorem box_319 : Fills 4 7 4 2 1 6 10 :=
  check_sound (decodeTree 8 63 84407608886450191791890875028249104980264558905496241182617346992482897579316806636087955858399892303482275995895024214043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_320 : Fills 4 7 7 3 2 11 9 :=
  @Fills.splitC 4 7 3 4 1 2 1 1 5 6 9 (box_33) (box_319)

private theorem box_321 : Fills 6 7 3 0 0 9 21 :=
  check_sound (decodeTree 16 63 32423038922446453010451284890621927227340168238722132200266636299113241217765067492161929210664855788984671731950162427371775593263444007400672898195939577006082309684814026440755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_322 : Fills 6 7 4 1 4 7 20 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366818919292266074777412865832797505262860867658214368709600307410448570146144407250689500029701610470176042728615989761488765033466666070295100480370582900175270803239615406131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_323 : Fills 6 7 7 1 4 16 20 :=
  @Fills.splitC 6 7 3 4 0 1 0 4 9 7 20 (box_321) (box_322)

private theorem box_324 : Fills 10 7 7 4 1 27 29 :=
  @Fills.splitA 4 6 7 7 3 1 1 11 16 9 20 (box_320) (box_323)

private theorem box_325 : Fills 10 13 7 5 4 26 56 :=
  @Fills.splitB 10 6 7 7 1 4 3 1 26 27 29 (box_318) (box_324)

private theorem box_326 : Fills 10 13 13 8 4 53 53 :=
  @Fills.splitC 10 13 6 7 3 5 0 4 27 26 53 (box_315) (box_325)

private theorem box_327 : Fills 10 25 13 13 10 48 104 :=
  @Fills.splitB 10 12 13 13 5 8 6 4 48 51 53 (box_306) (box_326)

private theorem box_328 : Fills 5 4 6 1 1 15 7 :=
  check_sound (decodeTree 16 63 14745656555048535047926265942869796390042612259045653571068341364977603419546927561385886581577569059517987147548982128962335466274729984081621797906221466628026597428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_329 : Fills 10 4 6 2 0 27 16 :=
  @Fills.splitA 5 5 4 6 1 1 0 15 12 7 9 (box_328) (box_300.swap23)

private theorem box_330 : Fills 2 8 6 1 0 5 7 :=
  check_sound (decodeTree 8 63 662995185316292492681762366868167374658645793235662074156084862062782799542869422645026596968432871283699202184028133146659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_331 : Fills 8 4 3 0 0 12 16 :=
  check_sound (decodeTree 16 63 57603673885609175911261879615800901992167644859118585072499497269752370158172424989330824416259340167232791512698187525977313211746924727617752835427989317144305730).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_332 : Fills 8 8 3 0 0 12 32 :=
  @Fills.splitB 8 4 4 3 0 0 0 0 12 16 16 (box_331) (box_331)

private theorem box_333 : Fills 8 8 3 0 1 11 32 :=
  check_sound (decodeTree 32 63 6210285575298353855227919520805152290606609554047431663580747327031755702073590018642744216097448680394522534187720333734194808799539769972836111613473356574418305353086022301643429787881912512805831004372361429997422392611507798052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_334 : Fills 8 8 6 0 1 23 32 :=
  @Fills.splitC 8 8 3 3 0 0 0 1 12 11 32 (box_332) (box_333)

private theorem box_335 : Fills 10 8 6 1 0 28 39 :=
  @Fills.splitA 2 8 8 6 1 0 0 5 23 7 32 (box_330) (box_334)

private theorem box_336 : Fills 10 12 6 3 0 26 55 :=
  @Fills.splitB 10 4 8 6 2 1 0 0 26 16 39 (box_329) (box_335)

private theorem box_337 : Fills 5 6 4 2 0 7 13 :=
  check_sound (decodeTree 8 63 2527886186050152036933463386279330933010353719590225003059397086669208013915079195713395100471822516331715606801663122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_338 : Fills 5 6 7 2 3 12 13 :=
  @Fills.splitC 5 6 3 4 0 2 3 0 5 7 13 (box_312.swap23) (box_337)

private theorem box_339 : Fills 10 6 7 3 2 27 25 :=
  @Fills.splitA 5 5 6 7 2 1 2 12 15 13 12 (box_338) (box_301)

private theorem box_340 : Fills 10 6 7 0 3 30 30 :=
  @Fills.splitA 5 5 6 7 0 0 3 15 15 15 15 (box_313.swap23) (box_313.swap23)

private theorem box_341 : Fills 10 12 7 3 5 27 55 :=
  @Fills.splitB 10 6 6 7 3 0 2 3 27 25 30 (box_339) (box_340)

private theorem box_342 : Fills 10 12 13 6 5 53 52 :=
  @Fills.splitC 10 12 6 7 3 3 0 5 26 27 52 (box_336) (box_341)

private theorem box_343 : Fills 10 6 6 2 2 26 24 :=
  @Fills.splitA 5 5 6 6 1 1 2 13 13 12 12 (box_196.swap23) (box_196.swap23)

private theorem box_344 : Fills 10 7 6 2 1 26 31 :=
  @Fills.splitA 2 8 7 6 0 2 1 6 20 6 25 (box_6) (box_10)

private theorem box_345 : Fills 10 13 6 4 3 24 55 :=
  @Fills.splitB 10 6 7 6 2 2 2 1 24 24 31 (box_343) (box_344)

private theorem box_346 : Fills 10 7 7 2 4 29 29 :=
  @Fills.splitA 5 5 7 7 1 1 4 14 15 15 14 (box_73.swap23) (box_73)

private theorem box_347 : Fills 10 13 7 3 7 28 56 :=
  @Fills.splitB 10 6 7 7 1 2 3 4 28 27 29 (box_318) (box_346)

private theorem box_348 : Fills 10 13 13 7 10 52 52 :=
  @Fills.splitC 10 13 6 7 4 3 3 7 24 28 52 (box_345) (box_347)

private theorem box_349 : Fills 10 25 13 13 15 46 104 :=
  @Fills.splitB 10 12 13 13 6 7 5 10 46 52 52 (box_342) (box_348)

private theorem box_350 : Fills 10 25 26 26 25 94 91 :=
  @Fills.splitC 10 25 13 13 13 13 10 15 48 46 91 (box_327) (box_349)

private theorem box_351 : Fills 10 7 2 2 0 6 32 :=
  check_sound (decodeTree 32 63 240497143324833766845980629610347344894010644305112419858430089646772623852093187098221018268557571850913174211132975949352544780630822506144480520669818920074893826413960120637436978022163078201776378151484072969967010358921269851188317742147045164216059042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_352 : Fills 10 7 3 3 0 9 31 :=
  check_sound (decodeTree 32 63 7687953837498871483058923477098360884154465377843157848965356888379086687657361240999600709399030416042818727381599545629023828991598737101035639267007647689395159831863338781982094380701149768983888234098596254821326450812178181891173391315417471189495384226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_353 : Fills 2 7 8 1 0 7 6 :=
  check_sound (decodeTree 8 63 3130895791039801403207183952701317441708639519954448715060335225072516614755383326136127847870575618090932415050222837549333938940382174103060516).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_354 : Fills 8 2 8 0 0 32 8 :=
  check_sound (decodeTree 32 63 8863615758389680471042973662111430841404884763868874921949443581198120624734618889124641769431368404801765220101911519427575069440559891475021204816235385662773385991773930257216412767123739623104810810437226900820413952939642939809692061849362173100857585795349692675048603780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_355 : Fills 8 2 8 0 1 32 7 :=
  check_sound (decodeTree 32 63 5783779151084231077905669361819905718179288113922887216360518156774124798524427943360830936132599337884254601785862203855413094874987330448394164924154511121047651141282712083990182679163849785184301467923834761297012981892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_356 : Fills 8 4 8 0 1 32 15 :=
  @Fills.splitB 8 2 2 8 0 0 0 1 32 8 7 (box_354) (box_355)

private theorem box_357 : Fills 8 7 8 0 1 32 27 :=
  @Fills.splitB 8 3 4 8 0 0 0 1 32 12 15 (box_332.swap23) (box_356)

private theorem box_358 : Fills 10 7 8 1 0 39 33 :=
  @Fills.splitA 2 8 7 8 1 0 0 7 32 6 27 (box_353) (box_357)

private theorem box_359 : Fills 10 7 11 4 0 48 30 :=
  @Fills.splitC 10 7 3 8 3 1 0 0 9 39 30 (box_352) (box_358)

private theorem box_360 : Fills 10 7 13 6 0 54 28 :=
  @Fills.splitC 10 7 2 11 2 4 0 0 6 48 28 (box_351) (box_359)

private theorem box_361 : Fills 10 7 7 2 4 28 30 :=
  @Fills.splitA 5 5 7 7 1 1 4 14 14 15 15 (box_73.swap23) (box_73.swap23)

private theorem box_362 : Fills 10 7 13 3 5 57 29 :=
  @Fills.splitC 10 7 6 7 1 2 1 4 29 28 29 (box_304.swap23) (box_361)

private theorem box_363 : Fills 10 14 13 9 5 51 57 :=
  @Fills.splitB 10 7 7 13 6 3 0 5 51 28 29 (box_360) (box_362)

private theorem box_364 : Fills 10 14 26 18 10 102 48 :=
  @Fills.splitC 10 14 13 13 9 9 5 5 51 51 48 (box_363) (box_363)

private theorem box_365 : Fills 10 7 12 4 2 52 29 :=
  @Fills.splitC 10 7 6 6 2 2 1 1 26 26 29 (box_344) (box_344)

private theorem box_366 : Fills 10 14 12 7 6 49 58 :=
  @Fills.splitB 10 7 7 12 4 3 2 4 49 29 29 (box_365) (box_305.swap23)

private theorem box_367 : Fills 4 8 6 0 3 12 14 :=
  @Fills.splitB 4 4 4 6 0 0 3 0 12 6 8 (box_21) (box_253.swap23)

private theorem box_368 : Fills 6 4 6 1 0 16 11 :=
  check_sound (decodeTree 16 63 76568411710218716461351513587556291865793111647666305013970038306227661080245241462746388795361347814393621382395529412904462776289409810089009746113103719298364576264033433945092554974950054802554932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_369 : Fills 6 4 6 1 1 16 10 :=
  check_sound (decodeTree 8 63 14785237343086863599285948427830879053372306986830369235679485187788110836775344939844847857323154436946277748305059340432328836800717263902808855161877790601335362068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_370 : Fills 6 8 6 2 1 15 21 :=
  @Fills.splitB 6 4 4 6 1 1 0 1 15 11 10 (box_368) (box_369)

private theorem box_371 : Fills 10 8 6 2 1 27 35 :=
  @Fills.splitA 4 6 8 6 0 2 1 12 15 14 21 (box_367) (box_370)

private theorem box_372 : Fills 10 14 6 3 2 26 62 :=
  @Fills.splitB 10 6 8 6 1 2 1 1 26 27 35 (box_297) (box_371)

private theorem box_373 : Fills 4 6 8 1 4 12 11 :=
  @Fills.splitC 4 6 4 4 0 1 3 1 6 6 11 (box_21.swap23) (box_101.swap23)

private theorem box_374 : Fills 6 6 3 0 2 8 16 :=
  check_sound (decodeTree 16 63 29650045434230114602997922921738484737312321168340195041946113994534264555180083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_375 : Fills 6 2 5 0 2 14 4 :=
  check_sound (decodeTree 8 63 432413919125570839847535599253087179610978612014557029337648320884250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_376 : Fills 6 4 5 1 0 13 11 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321481059739885447591211472895746265909139440398506801234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_377 : Fills 6 6 5 1 2 13 15 :=
  @Fills.splitB 6 2 4 5 0 1 2 0 13 4 11 (box_375) (box_376)

private theorem box_378 : Fills 6 6 8 1 4 21 15 :=
  @Fills.splitC 6 6 3 5 0 1 2 2 8 13 15 (box_374) (box_377)

private theorem box_379 : Fills 10 6 8 2 3 33 26 :=
  @Fills.splitA 4 6 6 8 1 1 3 12 21 11 15 (box_373) (box_378)

private theorem box_380 : Fills 4 8 4 0 2 8 14 :=
  check_sound (decodeTree 8 63 3130895790642301755260704275170625775206424851058167458331718731854464768445475087000881196564584674532968314783114299162690432039838051866374691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_381 : Fills 4 8 4 2 3 5 12 :=
  check_sound (decodeTree 8 63 27391835153597079937845911947333314769323958865597559449536043341931717509177267714402292040361055062958060635207195797421976238745369758640994793548248099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_382 : Fills 4 8 8 2 5 13 12 :=
  @Fills.splitC 4 8 4 4 0 2 2 3 8 5 12 (box_380) (box_381)

private theorem box_383 : Fills 6 2 4 0 1 11 5 :=
  check_sound (decodeTree 8 63 91611504950346246428241413216861571469204399634).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_384 : Fills 6 8 4 0 2 11 23 :=
  @Fills.splitB 6 2 6 4 0 0 1 1 11 5 18 (box_383) (box_13.swap23)

private theorem box_385 : Fills 6 4 4 0 2 9 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789754973261827394582834988562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_386 : Fills 6 4 4 1 2 8 10 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433328269039551976257605104802763251525202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_387 : Fills 6 8 4 1 4 8 22 :=
  @Fills.splitB 6 4 4 4 0 1 2 2 8 12 10 (box_385) (box_386)

private theorem box_388 : Fills 6 8 8 1 6 19 22 :=
  @Fills.splitC 6 8 4 4 0 1 2 4 11 8 22 (box_384) (box_387)

private theorem box_389 : Fills 10 8 8 3 4 32 34 :=
  @Fills.splitA 4 6 8 8 2 1 4 13 19 12 22 (box_382) (box_388)

private theorem box_390 : Fills 10 14 8 5 7 30 60 :=
  @Fills.splitB 10 6 8 8 2 3 3 4 30 26 34 (box_379) (box_389)

private theorem box_391 : Fills 10 14 14 8 9 56 57 :=
  @Fills.splitC 10 14 6 8 3 5 2 7 26 30 57 (box_372) (box_390)

private theorem box_392 : Fills 10 14 26 15 15 105 50 :=
  @Fills.splitC 10 14 12 14 7 8 6 9 49 56 50 (box_366) (box_391)

private theorem box_393 : Fills 10 28 26 33 25 87 98 :=
  @Fills.splitB 10 14 14 26 18 15 10 15 87 48 50 (box_364) (box_392)

private theorem box_394 : Fills 10 53 26 59 50 61 189 :=
  @Fills.splitB 10 25 28 26 26 33 25 25 61 91 98 (box_350) (box_393)

private theorem box_395 : Fills 5 4 7 1 1 18 7 :=
  check_sound (decodeTree 16 63 80635695859495882291273119566823869494994312832018917815219133384817713233348454709278737127397982704508301055053197748682795959134379966156414937383355755553130045124806607262930368837266131256367160819764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_396 : Fills 10 4 7 1 1 33 17 :=
  @Fills.splitA 5 5 4 7 0 1 1 15 18 10 7 (box_72.swap23) (box_395)

private theorem box_397 : Fills 10 12 7 2 1 32 56 :=
  @Fills.splitB 10 4 8 7 1 1 1 0 32 17 39 (box_396) (box_358.swap23)

private theorem box_398 : Fills 10 12 7 4 3 27 54 :=
  @Fills.splitB 10 6 6 7 1 3 3 0 27 27 27 (box_318) (box_314.swap23)

private theorem box_399 : Fills 10 12 14 6 4 59 52 :=
  @Fills.splitC 10 12 7 7 2 4 1 3 32 27 52 (box_397) (box_398)

private theorem box_400 : Fills 10 26 14 14 13 51 108 :=
  @Fills.splitB 10 12 14 14 6 8 4 9 51 52 56 (box_399) (box_391.swap23)

private theorem box_401 : Fills 10 26 28 28 26 102 94 :=
  @Fills.splitC 10 26 14 14 14 14 13 13 51 51 94 (box_400) (box_400)

private theorem box_402 : Fills 4 6 5 1 1 8 11 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321481059739885447591211473054047848432757444149938630739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_403 : Fills 4 6 9 1 1 16 11 :=
  @Fills.splitC 4 6 4 5 0 1 0 1 8 8 11 (box_253) (box_402)

private theorem box_404 : Fills 6 6 9 0 2 25 18 :=
  @Fills.splitC 6 6 4 5 0 0 1 1 11 14 18 (box_13.swap23) (box_123)

private theorem box_405 : Fills 10 6 9 1 1 41 29 :=
  @Fills.splitA 4 6 6 9 1 0 1 16 25 11 18 (box_403) (box_404)

private theorem box_406 : Fills 4 7 9 1 4 17 11 :=
  @Fills.splitC 4 7 4 5 0 1 2 2 8 9 11 (box_34) (box_131)

private theorem box_407 : Fills 6 3 9 0 3 24 8 :=
  check_sound (decodeTree 16 63 661218108353622053314783569452337563950228017524980873103805177688635407141897237559005747288124537566402756322432844828724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_408 : Fills 6 4 9 0 2 24 12 :=
  check_sound (decodeTree 16 63 186116363346856857164171967438702381744204507711340433820953931069399330153392865862238631557761638760280329050806378637214393399998414916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_409 : Fills 6 7 9 0 5 24 20 :=
  @Fills.splitB 6 3 4 9 0 0 3 2 24 8 12 (box_407) (box_408)

private theorem box_410 : Fills 10 7 9 1 4 41 31 :=
  @Fills.splitA 4 6 7 9 1 0 4 17 24 11 20 (box_406) (box_409)

private theorem box_411 : Fills 10 13 9 2 5 40 60 :=
  @Fills.splitB 10 6 7 9 1 1 1 4 40 29 31 (box_405) (box_410)

private theorem box_412 : Fills 5 7 5 1 3 10 15 :=
  check_sound (decodeTree 16 63 328839149066385386689636355338130449992614680485787975579440664546386237724931294790506560661976194201646195681786290680898422908640080136182378092962350837707124035627572310796561258420047314775198117617991972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_413 : Fills 5 7 9 3 3 18 13 :=
  @Fills.splitC 5 7 4 5 2 1 0 3 8 10 13 (box_229) (box_412)

private theorem box_414 : Fills 10 7 9 6 0 36 26 :=
  @Fills.splitA 5 5 7 9 3 3 0 18 18 13 13 (box_413) (box_413)

private theorem box_415 : Fills 10 14 9 7 4 35 57 :=
  @Fills.splitB 10 7 7 9 6 1 0 4 35 26 31 (box_414) (box_410)

private theorem box_416 : Fills 10 27 9 9 9 33 117 :=
  @Fills.splitB 10 13 14 9 2 7 5 4 33 60 57 (box_411) (box_415)

private theorem box_417 : Fills 4 6 9 2 2 14 10 :=
  @Fills.splitC 4 6 4 5 1 1 1 1 6 8 10 (box_101.swap23) (box_402)

private theorem box_418 : Fills 6 6 6 0 3 17 16 :=
  check_sound (decodeTree 16 63 4563763618704842851629616019002552357655123453306010823181552748420588484283959831204314701352301104281893853134807170428866363687300207581813779346632319960026024990833039710865909240378695732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_419 : Fills 6 6 9 0 4 26 16 :=
  @Fills.splitC 6 6 3 6 0 0 1 3 9 17 16 (box_7.swap23) (box_418)

private theorem box_420 : Fills 10 6 9 2 2 40 26 :=
  @Fills.splitA 4 6 6 9 2 0 2 14 26 10 16 (box_417) (box_419)

private theorem box_421 : Fills 10 13 9 8 2 34 52 :=
  @Fills.splitB 10 6 7 9 2 6 2 0 34 26 26 (box_420) (box_414)

private theorem box_422 : Fills 10 6 4 1 1 18 26 :=
  @Fills.splitA 5 5 6 4 0 1 1 9 9 14 12 (box_195) (box_300)

private theorem box_423 : Fills 10 6 6 2 2 25 25 :=
  @Fills.splitA 5 5 6 6 1 1 2 12 13 13 12 (box_196) (box_196.swap23)

private theorem box_424 : Fills 10 6 10 3 3 43 24 :=
  @Fills.splitC 10 6 4 6 1 2 1 2 18 25 24 (box_422) (box_423)

private theorem box_425 : Fills 5 3 5 0 0 10 9 :=
  check_sound (decodeTree 8 63 29729845345038957058701921556378424187460312866148408766670630905981285194874900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_426 : Fills 5 4 5 0 1 10 11 :=
  check_sound (decodeTree 8 63 8976887150965783471617422262233886602553677532146187204524787524396402509304663927363424655375503876115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_427 : Fills 5 7 5 0 1 10 20 :=
  @Fills.splitB 5 3 4 5 0 0 0 1 10 9 11 (box_425) (box_426)

private theorem box_428 : Fills 5 3 5 0 0 15 6 :=
  check_sound (decodeTree 8 63 59372620189360545585966240803093898511474297573278203303443621359635876152958996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_429 : Fills 5 4 5 0 1 15 7 :=
  check_sound (decodeTree 8 63 140360047049840562591195407475019526769422738625166697916691085157998831457080128451676783385504268307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_430 : Fills 5 7 5 0 1 15 13 :=
  @Fills.splitB 5 3 4 5 0 0 0 1 15 6 7 (box_428) (box_429)

private theorem box_431 : Fills 10 7 5 0 1 25 33 :=
  @Fills.splitA 5 5 7 5 0 0 1 10 15 20 13 (box_427) (box_430)

private theorem box_432 : Fills 5 7 5 0 4 10 17 :=
  check_sound (decodeTree 8 63 52478965709667878513680430313949875234964878789488945927415193923967028721438003092840685628841316867847610236140201785929426099691930017780058682684443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_433 : Fills 10 7 5 1 3 20 32 :=
  @Fills.splitA 5 5 7 5 0 1 3 10 10 17 15 (box_432) (box_412)

private theorem box_434 : Fills 10 7 10 1 4 45 32 :=
  @Fills.splitC 10 7 5 5 0 1 1 3 25 20 32 (box_431) (box_433)

private theorem box_435 : Fills 10 13 10 4 7 42 56 :=
  @Fills.splitB 10 6 7 10 3 1 3 4 42 24 32 (box_424) (box_434)

private theorem box_436 : Fills 10 13 19 12 9 76 48 :=
  @Fills.splitC 10 13 9 10 8 4 2 7 34 42 48 (box_421) (box_435)

private theorem box_437 : Fills 5 6 5 2 0 12 10 :=
  check_sound (decodeTree 8 63 200190533243022110300451615696570230706334861492428908830845190151696028337815201566211913279596799276604347880814612780294644277426663381556416603).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_438 : Fills 5 6 9 3 3 20 9 :=
  @Fills.splitC 5 6 4 5 1 2 3 0 8 12 9 (box_316) (box_437)

private theorem box_439 : Fills 5 6 5 0 4 10 14 :=
  check_sound (decodeTree 8 63 45538500772496014771532451918887635987744235569274259299461702684268533750290292376143766822318281883617987437796381412913273293370395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_440 : Fills 5 6 9 0 6 19 14 :=
  @Fills.splitC 5 6 4 5 0 0 2 4 9 10 14 (box_195) (box_439)

private theorem box_441 : Fills 10 6 9 3 3 39 23 :=
  @Fills.splitA 5 5 6 9 3 0 3 20 19 9 14 (box_438) (box_440)

private theorem box_442 : Fills 4 8 4 0 0 8 16 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305457731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_443 : Fills 4 4 5 0 1 9 8 :=
  check_sound (decodeTree 8 63 113409550037224443206649076218945799373003659487332210090521263689175777300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_444 : Fills 4 4 5 2 0 7 6 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211313443740886408938701761143298241199397789089812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_445 : Fills 4 8 5 2 1 7 14 :=
  @Fills.splitB 4 4 4 5 0 2 1 0 7 8 6 (box_443) (box_444)

private theorem box_446 : Fills 4 8 9 2 1 15 14 :=
  @Fills.splitC 4 8 4 5 0 2 0 1 8 7 14 (box_442) (box_445)

private theorem box_447 : Fills 6 8 4 0 0 12 24 :=
  check_sound (decodeTree 16 63 2522853386429063484408629789023350396737983471147006964406075270184076142349557088065209593323597540486807619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_448 : Fills 6 3 5 0 1 13 9 :=
  check_sound (decodeTree 8 63 27662067011536410913741877347909756639103706848329735274060794722674714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_449 : Fills 6 5 5 1 1 12 14 :=
  check_sound (decodeTree 16 63 57603673885612437314160995406326035858523923956413346279477886095748478926018973607566539796705915268880581952985555755013817773123053269746023378341719424918487076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_450 : Fills 6 8 5 1 2 12 23 :=
  @Fills.splitB 6 3 5 5 0 1 1 1 12 9 14 (box_448) (box_449)

private theorem box_451 : Fills 6 8 9 1 2 24 23 :=
  @Fills.splitC 6 8 4 5 0 1 0 2 12 12 23 (box_447) (box_450)

private theorem box_452 : Fills 10 8 9 3 0 39 37 :=
  @Fills.splitA 4 6 8 9 2 1 0 15 24 14 23 (box_446) (box_451)

private theorem box_453 : Fills 10 14 9 6 3 36 60 :=
  @Fills.splitB 10 6 8 9 3 3 3 0 36 23 37 (box_441) (box_452)

private theorem box_454 : Fills 5 7 5 3 1 10 11 :=
  check_sound (decodeTree 8 63 945373064374626147021323789071514002690148633787620019745078024152881999292057248966216066247986857797578389989370158763483424844322218768819053563990455425044052590747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_455 : Fills 10 7 5 3 1 20 28 :=
  @Fills.splitA 5 5 7 5 3 0 1 10 10 11 17 (box_454) (box_432)

private theorem box_456 : Fills 10 7 10 6 2 40 25 :=
  @Fills.splitC 10 7 5 5 3 3 1 1 20 20 25 (box_455) (box_455)

private theorem box_457 : Fills 5 4 5 0 0 10 12 :=
  check_sound (decodeTree 8 63 662997705821818204604639442179176522070024882629470444659766448406791197896901709506909043705600781277113836620948496269332).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_458 : Fills 5 7 5 0 0 10 21 :=
  @Fills.splitB 5 3 4 5 0 0 0 0 10 9 12 (box_425) (box_457)

private theorem box_459 : Fills 5 4 5 0 0 15 8 :=
  check_sound (decodeTree 8 63 1324053674621686438562593603160271418445096251764728232684295385033188716807800082720290914820872553248305046561408667967508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_460 : Fills 5 7 5 0 0 15 14 :=
  @Fills.splitB 5 3 4 5 0 0 0 0 15 6 8 (box_428) (box_459)

private theorem box_461 : Fills 10 7 5 0 0 25 35 :=
  @Fills.splitA 5 5 7 5 0 0 0 10 15 21 14 (box_458) (box_460)

private theorem box_462 : Fills 6 7 5 0 3 11 23 :=
  check_sound (decodeTree 16 63 328839149066385532972888640853379269513766685922022816586389894326830977468522957504487282158212200834626853214919026469827372910544829940052045415801500567976595033938959855669537193475325672312925570931957811).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_463 : Fills 10 7 5 1 2 20 34 :=
  @Fills.splitA 4 6 7 5 1 0 2 9 11 11 23 (box_131) (box_462)

private theorem box_464 : Fills 10 7 10 1 2 45 34 :=
  @Fills.splitC 10 7 5 5 0 1 0 2 25 20 34 (box_461) (box_463)

private theorem box_465 : Fills 10 14 10 7 4 39 59 :=
  @Fills.splitB 10 7 7 10 6 1 2 2 39 25 34 (box_456) (box_464)

private theorem box_466 : Fills 10 14 19 13 7 75 53 :=
  @Fills.splitC 10 14 9 10 6 7 3 4 36 39 53 (box_453) (box_465)

private theorem box_467 : Fills 10 27 19 25 16 63 101 :=
  @Fills.splitB 10 13 14 19 12 13 9 7 63 48 53 (box_436) (box_466)

private theorem box_468 : Fills 10 27 28 34 25 96 92 :=
  @Fills.splitC 10 27 9 19 9 25 9 16 33 63 92 (box_416) (box_467)

private theorem box_469 : Fills 10 53 28 62 51 68 186 :=
  @Fills.splitB 10 26 27 28 28 34 26 25 68 94 92 (box_401) (box_468)

private theorem box_470 : Fills 10 53 54 121 101 129 127 :=
  @Fills.splitC 10 53 26 28 59 62 50 51 61 68 127 (box_394) (box_469)

private theorem box_471 : Fills 4 6 6 0 3 9 13 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042015209455398896471886416270855012601912627521147095400995660167370707229486234966477832608711191316547901174292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_472 : Fills 6 6 2 2 0 3 15 :=
  check_sound (decodeTree 8 63 29729633088786476866699206242222589634879838643509995490509993620364715457331283).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_473 : Fills 6 6 6 3 0 14 14 :=
  @Fills.splitC 6 6 2 4 2 1 0 0 3 11 14 (box_472) (box_368.swap23)

private theorem box_474 : Fills 10 6 6 3 0 23 27 :=
  @Fills.splitA 4 6 6 6 0 3 0 9 14 13 14 (box_471) (box_473)

private theorem box_475 : Fills 10 6 12 3 0 53 27 :=
  @Fills.splitC 10 6 6 6 3 0 0 0 23 30 27 (box_474) (box_308)

private theorem box_476 : Fills 10 13 12 7 2 49 56 :=
  @Fills.splitB 10 6 7 12 3 4 0 2 49 27 29 (box_475) (box_365)

private theorem box_477 : Fills 10 6 12 4 4 52 22 :=
  @Fills.splitC 10 6 6 6 2 2 2 2 26 26 22 (box_343) (box_343)

private theorem box_478 : Fills 10 13 12 8 6 48 51 :=
  @Fills.splitB 10 6 7 12 4 4 4 2 48 22 29 (box_477) (box_365)

private theorem box_479 : Fills 10 26 12 15 8 41 107 :=
  @Fills.splitB 10 13 13 12 7 8 2 6 41 56 51 (box_476) (box_478)

private theorem box_480 : Fills 3 7 6 0 2 6 13 :=
  check_sound (decodeTree 8 63 616886987732507965534774492473032678527687178318970651958687802517152642796659415299149822317618422062757916336155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_481 : Fills 7 7 3 0 1 11 21 :=
  check_sound (decodeTree 8 63 535561458003052474561307192757025255519560075273474369077884546753582934342810842409403553693708).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_482 : Fills 7 7 6 0 2 22 21 :=
  @Fills.splitC 7 7 3 3 0 0 1 1 11 11 21 (box_481) (box_481)

private theorem box_483 : Fills 10 7 6 0 2 28 34 :=
  @Fills.splitA 3 7 7 6 0 0 2 6 22 13 21 (box_480) (box_482)

private theorem box_484 : Fills 10 13 6 1 3 27 62 :=
  @Fills.splitB 10 6 7 6 1 0 1 2 27 28 34 (box_297.swap23) (box_483)

private theorem box_485 : Fills 5 6 5 3 0 8 12 :=
  check_sound (decodeTree 8 63 42319867869192165191947014244777412746151742876343879803792577463305414793458771509131145210445434812063687605525532268707923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_486 : Fills 5 6 9 3 0 18 12 :=
  @Fills.splitC 5 6 4 5 0 3 0 0 10 8 12 (box_310.swap23) (box_485)

private theorem box_487 : Fills 5 6 5 0 3 10 15 :=
  check_sound (decodeTree 8 63 616886987732490477209826765441870061775374883433926311077247559243041810393672989905184363233420671023534961980443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_488 : Fills 5 6 9 0 3 20 15 :=
  @Fills.splitC 5 6 4 5 0 0 0 3 10 10 15 (box_310.swap23) (box_487)

private theorem box_489 : Fills 10 6 9 3 0 38 27 :=
  @Fills.splitA 5 5 6 9 3 0 0 18 20 12 15 (box_486) (box_488)

private theorem box_490 : Fills 6 7 4 0 0 12 21 :=
  check_sound (decodeTree 16 63 15836207370080038726916653787858779222656685162682784588977899111221153838360135419589312481867892532374140575521305591787467554691620625394307558943788295204159160371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_491 : Fills 6 7 5 1 4 10 20 :=
  check_sound (decodeTree 16 63 5515743024847038917344051913043780834240398101929580681309715049093904038557696017042283173794064725643079995591082285589009147587248555589058169811150479951155150415529077001544353995448480859339872127865315905839155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_492 : Fills 6 7 9 1 4 22 20 :=
  @Fills.splitC 6 7 4 5 0 1 0 4 12 10 20 (box_490) (box_491)

private theorem box_493 : Fills 10 7 9 2 3 39 31 :=
  @Fills.splitA 4 6 7 9 1 1 3 17 22 11 20 (box_406) (box_492)

private theorem box_494 : Fills 10 13 9 5 3 36 58 :=
  @Fills.splitB 10 6 7 9 3 2 0 3 36 27 31 (box_489) (box_493)

private theorem box_495 : Fills 10 13 15 6 6 63 57 :=
  @Fills.splitC 10 13 6 9 1 5 3 3 27 36 57 (box_484) (box_494)

private theorem box_496 : Fills 10 13 7 6 2 27 53 :=
  @Fills.splitB 10 6 7 7 2 4 1 1 27 26 27 (box_344.swap23) (box_324.swap23)

private theorem box_497 : Fills 5 6 4 0 4 8 13 :=
  check_sound (decodeTree 16 63 4563693746435235319156166498447997105992610380940124947557718142854133523128644594240437701776028999662329092306202916536540122852938314191595927453963543238771738779681950257251160681192423475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_498 : Fills 5 6 8 1 5 17 12 :=
  @Fills.splitC 5 6 4 4 1 0 1 4 9 8 12 (box_300) (box_497)

private theorem box_499 : Fills 10 6 8 2 4 34 24 :=
  @Fills.splitA 5 5 6 8 1 1 4 17 17 12 12 (box_498) (box_498)

private theorem box_500 : Fills 5 7 4 0 3 7 19 :=
  check_sound (decodeTree 8 63 215153520444359275380393707418347591530573997137816414532973960992941873868809435542529633490775655432760161834890061091313839642617163989400944482999419923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_501 : Fills 5 7 8 1 4 14 18 :=
  @Fills.splitC 5 7 4 4 0 1 3 1 7 7 18 (box_500) (box_395.swap23)

private theorem box_502 : Fills 5 3 4 0 0 12 6 :=
  check_sound (decodeTree 8 63 863985335881596877910718283665437305964028290944490529165065197336594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_503 : Fills 5 4 4 0 0 12 8 :=
  check_sound (decodeTree 8 63 280379271580853333288650395457244611917532293434068643406900930801569085877250206248225652746679371794).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_504 : Fills 5 7 4 0 0 12 14 :=
  @Fills.splitB 5 3 4 4 0 0 0 0 12 6 8 (box_502) (box_503)

private theorem box_505 : Fills 5 7 4 2 3 7 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685969692134895647909573537050069105656200157727376475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_506 : Fills 5 7 8 2 3 19 12 :=
  @Fills.splitC 5 7 4 4 0 2 0 3 12 7 12 (box_504) (box_505)

private theorem box_507 : Fills 10 7 8 3 2 33 30 :=
  @Fills.splitA 5 5 7 8 1 2 2 14 19 18 12 (box_501) (box_506)

private theorem box_508 : Fills 10 13 8 5 6 31 54 :=
  @Fills.splitB 10 6 7 8 2 3 4 2 31 24 30 (box_499) (box_507)

private theorem box_509 : Fills 10 13 15 11 8 58 48 :=
  @Fills.splitC 10 13 7 8 6 5 2 6 27 31 48 (box_496) (box_508)

private theorem box_510 : Fills 10 26 15 17 14 52 105 :=
  @Fills.splitB 10 13 13 15 6 11 6 8 52 57 48 (box_495) (box_509)

private theorem box_511 : Fills 10 26 27 32 22 93 90 :=
  @Fills.splitC 10 26 12 15 15 17 8 14 41 52 90 (box_479) (box_510)

private theorem box_512 : Fills 10 13 6 3 2 25 59 :=
  @Fills.splitB 10 6 7 6 1 2 1 1 25 28 31 (box_297.swap23) (box_344)

private theorem box_513 : Fills 10 7 7 4 1 28 28 :=
  @Fills.splitA 5 5 7 7 2 2 1 14 14 14 14 (box_230) (box_230)

private theorem box_514 : Fills 10 13 7 5 2 27 57 :=
  @Fills.splitB 10 6 7 7 1 4 1 1 27 29 28 (box_304) (box_513)

private theorem box_515 : Fills 10 13 13 8 4 52 54 :=
  @Fills.splitC 10 13 6 7 3 5 2 2 25 27 54 (box_512) (box_514)

private theorem box_516 : Fills 10 13 6 2 4 26 58 :=
  @Fills.splitB 10 6 7 6 1 1 1 3 26 28 30 (box_297.swap23) (box_318.swap23)

private theorem box_517 : Fills 10 13 13 5 9 55 55 :=
  @Fills.splitC 10 13 6 7 2 3 4 5 26 29 55 (box_516) (box_362.swap23)

private theorem box_518 : Fills 10 26 13 13 13 47 109 :=
  @Fills.splitB 10 13 13 13 8 5 4 9 47 54 55 (box_515) (box_517)

private theorem box_519 : Fills 10 26 27 27 26 98 95 :=
  @Fills.splitC 10 26 13 14 13 14 13 13 47 51 95 (box_518) (box_400)

private theorem box_520 : Fills 10 26 54 59 48 191 63 :=
  @Fills.splitC 10 26 27 27 32 27 22 26 93 98 63 (box_511) (box_519)

private theorem box_521 : Fills 10 7 3 0 1 14 34 :=
  check_sound (decodeTree 16 63 1284604782039346374800981494288857525781740847980641954086943669707734598441131292995348187691593322077916221608433910549063454219870559264628167843480507095706286780610897066542928755706085861839919361372210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_522 : Fills 10 7 7 1 2 31 33 :=
  @Fills.splitC 10 7 3 4 0 1 1 1 14 17 33 (box_521) (box_396.swap23)

private theorem box_523 : Fills 10 14 7 5 3 27 61 :=
  @Fills.splitB 10 7 7 7 1 4 2 1 27 33 28 (box_522) (box_513)

private theorem box_524 : Fills 10 7 3 0 2 13 33 :=
  check_sound (decodeTree 32 63 6828255377289186055572794761505393812709207130749109208940106595183917041163318351544363994254684181971042702551161697591246218932390359548303908270068976636397579256789995750587921592022136855630191992800331633829733875921393106950328420565154).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_525 : Fills 6 3 4 0 0 12 9 :=
  check_sound (decodeTree 8 63 59372620189360542702115837379396867754461556358519880932729776323752680818894874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_526 : Fills 6 4 4 1 0 11 10 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275106477688958367626005052350150226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_527 : Fills 6 7 4 1 0 11 19 :=
  @Fills.splitB 6 3 4 4 0 1 0 0 11 9 10 (box_525) (box_526)

private theorem box_528 : Fills 10 7 4 1 0 19 32 :=
  @Fills.splitA 4 6 7 4 0 1 0 8 11 13 19 (box_31) (box_527)

private theorem box_529 : Fills 10 7 7 1 2 32 32 :=
  @Fills.splitC 10 7 3 4 0 1 2 0 13 19 32 (box_524) (box_528)

private theorem box_530 : Fills 10 14 7 2 4 31 64 :=
  @Fills.splitB 10 7 7 7 1 1 2 2 31 32 32 (box_529) (box_529)

private theorem box_531 : Fills 10 14 14 7 7 58 59 :=
  @Fills.splitC 10 14 7 7 5 2 3 4 27 31 59 (box_523) (box_530)

private theorem box_532 : Fills 10 14 27 16 12 109 50 :=
  @Fills.splitC 10 14 13 14 9 7 5 7 51 58 50 (box_363) (box_531)

private theorem box_533 : Fills 4 8 6 1 1 11 14 :=
  @Fills.splitB 4 4 4 6 0 1 0 1 11 8 6 (box_253.swap23) (box_101)

private theorem box_534 : Fills 6 8 6 0 2 18 22 :=
  @Fills.splitB 6 4 4 6 0 0 1 1 18 11 11 (box_13) (box_13)

private theorem box_535 : Fills 10 8 6 1 1 29 36 :=
  @Fills.splitA 4 6 8 6 1 0 1 11 18 14 22 (box_533) (box_534)

private theorem box_536 : Fills 4 8 8 0 6 14 15 :=
  @Fills.splitC 4 8 4 4 0 0 3 3 7 7 15 (box_60) (box_60)

private theorem box_537 : Fills 6 4 4 0 2 11 10 :=
  check_sound (decodeTree 8 63 662992972358834213327960593654472683968463865045608425855754529643780518661743328308677166836450526714100162081083078883346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_538 : Fills 6 8 4 1 2 10 21 :=
  @Fills.splitB 6 4 4 4 0 1 2 0 10 10 11 (box_537) (box_526.swap23)

private theorem box_539 : Fills 6 8 8 2 4 20 20 :=
  @Fills.splitC 6 8 4 4 1 1 2 2 10 10 20 (box_538) (box_538)

private theorem box_540 : Fills 10 8 8 2 4 34 35 :=
  @Fills.splitA 4 6 8 8 0 2 4 14 20 15 20 (box_536) (box_539)

private theorem box_541 : Fills 10 8 14 3 5 63 34 :=
  @Fills.splitC 10 8 6 8 1 2 1 4 29 34 34 (box_535) (box_540)

private theorem box_542 : Fills 10 15 14 8 8 58 61 :=
  @Fills.splitB 10 7 8 14 5 3 3 5 58 27 34 (box_523.swap23) (box_541)

private theorem box_543 : Fills 10 15 27 19 16 106 50 :=
  @Fills.splitC 10 15 13 14 11 8 8 8 48 58 50 (box_509.swap23) (box_542)

private theorem box_544 : Fills 10 29 27 35 28 90 100 :=
  @Fills.splitB 10 14 15 27 16 19 12 16 90 50 50 (box_532) (box_543)

private theorem box_545 : Fills 10 29 54 70 56 180 65 :=
  @Fills.splitC 10 29 27 27 35 35 28 28 90 90 65 (box_544) (box_544)

private theorem box_546 : Fills 10 55 54 129 104 121 128 :=
  @Fills.splitB 10 26 29 54 59 70 48 56 121 63 65 (box_520) (box_545)

private theorem box_547 : Fills 10 108 54 250 205 0 255 :=
  @Fills.splitB 10 53 55 54 121 129 101 104 0 127 128 (box_470) (box_546)

private theorem box_548 : Fills 5 2 5 1 0 10 4 :=
  check_sound (decodeTree 8 63 85095255775997291571658108486627708948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_549 : Fills 5 5 5 0 4 11 10 :=
  check_sound (decodeTree 8 63 173715015953529190631009982771095021179575036193283077122673989655993617264458677494548387101718694170842962709766093507324920852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_550 : Fills 5 7 5 1 4 10 14 :=
  @Fills.splitB 5 2 5 5 1 0 0 4 10 4 10 (box_548) (box_549)

private theorem box_551 : Fills 5 7 9 1 6 20 14 :=
  @Fills.splitC 5 7 4 5 0 1 2 4 10 10 14 (box_72) (box_550)

private theorem box_552 : Fills 10 7 9 2 5 40 28 :=
  @Fills.splitA 5 5 7 9 1 1 5 20 20 14 14 (box_551) (box_551)

private theorem box_553 : Fills 10 13 9 3 6 39 57 :=
  @Fills.splitB 10 6 7 9 1 2 1 5 39 29 28 (box_405) (box_552)

private theorem box_554 : Fills 10 13 18 11 8 73 49 :=
  @Fills.splitC 10 13 9 9 8 3 2 6 34 39 49 (box_421) (box_553)

private theorem box_555 : Fills 10 14 18 12 6 72 54 :=
  @Fills.splitC 10 14 9 9 6 6 3 3 36 36 54 (box_453) (box_453)

private theorem box_556 : Fills 10 27 18 23 14 61 103 :=
  @Fills.splitB 10 13 14 18 11 12 8 6 61 49 54 (box_554) (box_555)

private theorem box_557 : Fills 4 6 5 0 3 8 12 :=
  check_sound (decodeTree 8 63 2529117478460151454809807377384849577943352432160014789310262510956114860719345247073367474299837811269050512934846995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_558 : Fills 4 6 9 0 3 16 12 :=
  @Fills.splitC 4 6 4 5 0 0 0 3 8 8 12 (box_253) (box_557)

private theorem box_559 : Fills 6 6 6 0 2 18 16 :=
  check_sound (decodeTree 16 63 361578605659434393940214276379614034353042477655427967269639835046708786409975779548187696342372712966871616395622608173270342798323558732436109143419889043925761863751320971777304124188566216935042138594483714858491121716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_560 : Fills 6 6 9 0 3 27 16 :=
  @Fills.splitC 6 6 3 6 0 0 1 2 9 18 16 (box_7.swap23) (box_559)

private theorem box_561 : Fills 10 6 9 0 3 43 28 :=
  @Fills.splitA 4 6 6 9 0 0 3 16 27 12 16 (box_558) (box_560)

private theorem box_562 : Fills 4 7 5 1 3 7 13 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533884755073466679340342848630954683930156206701712928815347147012860130202796089290872481349987493106267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_563 : Fills 4 7 9 1 3 15 13 :=
  @Fills.splitC 4 7 4 5 0 1 0 3 8 7 13 (box_135) (box_562)

private theorem box_564 : Fills 6 3 4 1 0 11 7 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470618131362143938999235520082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_565 : Fills 6 7 4 2 0 10 17 :=
  @Fills.splitB 6 3 4 4 1 1 0 0 10 7 10 (box_564) (box_526)

private theorem box_566 : Fills 6 3 5 0 0 15 9 :=
  check_sound (decodeTree 16 63 2583038226081302005711134378302482158499563716276873024466005352220626041160861738246602755693062670121498593671537467442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_567 : Fills 6 4 5 1 1 14 9 :=
  check_sound (decodeTree 8 63 1900922770468849334070691697491466181058103894595413454181958242518302273659628570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_568 : Fills 6 7 5 1 1 14 18 :=
  @Fills.splitB 6 3 4 5 0 1 0 1 14 9 9 (box_566) (box_567)

private theorem box_569 : Fills 6 7 9 3 1 24 16 :=
  @Fills.splitC 6 7 4 5 2 1 0 1 10 14 16 (box_565) (box_568)

private theorem box_570 : Fills 10 7 9 4 0 39 29 :=
  @Fills.splitA 4 6 7 9 1 3 0 15 24 13 16 (box_563) (box_569)

private theorem box_571 : Fills 10 13 9 4 3 39 57 :=
  @Fills.splitB 10 6 7 9 0 4 3 0 39 28 29 (box_561) (box_570)

private theorem box_572 : Fills 5 7 4 1 2 8 15 :=
  check_sound (decodeTree 16 63 1254673606469270094629656446690547629004715301238263358143346009605919137575448116890758911970108830292648746267065097719147423884118391150263925506293331512625079062605903949250987033338813095972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_573 : Fills 5 7 9 2 5 18 14 :=
  @Fills.splitC 5 7 4 5 1 1 2 3 8 10 14 (box_572) (box_412)

private theorem box_574 : Fills 10 7 9 3 4 38 28 :=
  @Fills.splitA 5 5 7 9 2 1 4 18 20 14 14 (box_573) (box_551)

private theorem box_575 : Fills 10 13 9 6 4 35 55 :=
  @Fills.splitB 10 6 7 9 3 3 0 4 35 27 28 (box_489) (box_574)

private theorem box_576 : Fills 10 13 18 10 7 74 51 :=
  @Fills.splitC 10 13 9 9 4 6 3 4 39 35 51 (box_571) (box_575)

private theorem box_577 : Fills 5 7 4 0 3 11 12 :=
  check_sound (decodeTree 8 63 52478741285082458525391538445803206321872603155637734265169473000891508234986075667059363964929732826406209962681786094803886643295335452035276518007827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_578 : Fills 10 7 4 0 3 18 31 :=
  @Fills.splitA 5 5 7 4 0 0 3 7 11 19 12 (box_500) (box_577)

private theorem box_579 : Fills 5 7 5 0 2 10 19 :=
  check_sound (decodeTree 16 63 19600340668343635361656270351092695644739046093609907655179425430266629672591508825240241448676645142325236729691995404756107463253814915940245937014212072611252263860872110627794537257018233870905511987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_580 : Fills 5 7 5 0 2 15 12 :=
  check_sound (decodeTree 8 63 820545754316738207936127184444830661520965252186076353669745222655207200551759422905323428890306883472682941380814313185112653450740775949387954508315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_581 : Fills 10 7 5 0 2 25 31 :=
  @Fills.splitA 5 5 7 5 0 0 2 10 15 19 12 (box_579) (box_580)

private theorem box_582 : Fills 10 7 9 0 5 43 31 :=
  @Fills.splitC 10 7 4 5 0 0 3 2 18 25 31 (box_578) (box_581)

private theorem box_583 : Fills 10 14 9 4 5 39 60 :=
  @Fills.splitB 10 7 7 9 4 0 0 5 39 29 31 (box_570) (box_582)

private theorem box_584 : Fills 10 14 9 5 7 36 59 :=
  @Fills.splitB 10 7 7 9 2 3 3 4 36 31 28 (box_493) (box_574)

private theorem box_585 : Fills 10 14 18 9 12 75 55 :=
  @Fills.splitC 10 14 9 9 4 5 5 7 39 36 55 (box_583) (box_584)

private theorem box_586 : Fills 10 27 18 19 19 65 106 :=
  @Fills.splitB 10 13 14 18 10 9 7 12 65 51 55 (box_576) (box_585)

private theorem box_587 : Fills 10 54 18 42 33 42 209 :=
  @Fills.splitB 10 27 27 18 23 19 14 19 42 103 106 (box_556) (box_586)

private theorem box_588 : Fills 10 13 12 6 4 50 56 :=
  @Fills.splitB 10 6 7 12 3 3 0 4 50 27 29 (box_475) (box_305.swap23)

private theorem box_589 : Fills 10 14 12 6 8 50 58 :=
  @Fills.splitB 10 7 7 12 3 3 4 4 50 29 29 (box_305.swap23) (box_305.swap23)

private theorem box_590 : Fills 10 27 12 12 12 44 114 :=
  @Fills.splitB 10 13 14 12 6 6 4 8 44 56 58 (box_588) (box_589)

private theorem box_591 : Fills 6 6 2 0 0 7 15 :=
  check_sound (decodeTree 8 63 470811753564380089357276607394752900362425109193207833251859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_592 : Fills 6 6 4 3 0 9 12 :=
  check_sound (decodeTree 8 63 36803503149133050817011060437543896825842557251070150860999212834567014915919540370622688514388899356561563).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_593 : Fills 6 6 6 3 0 16 12 :=
  @Fills.splitC 6 6 2 4 0 3 0 0 7 9 12 (box_591) (box_592)

private theorem box_594 : Fills 10 6 6 3 0 26 24 :=
  @Fills.splitA 4 6 6 6 0 3 0 10 16 12 12 (box_249.swap23) (box_593)

private theorem box_595 : Fills 10 6 12 5 2 51 22 :=
  @Fills.splitC 10 6 6 6 2 3 2 0 25 26 22 (box_423) (box_594)

private theorem box_596 : Fills 5 7 4 2 2 6 15 :=
  check_sound (decodeTree 8 63 5800598715115321976190914239755633711520336942861467953357111924568190896788354476656859869472465994543341346496609807534898337636955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_597 : Fills 10 7 4 4 0 12 30 :=
  @Fills.splitA 5 5 7 4 2 2 0 6 6 15 15 (box_596) (box_596)

private theorem box_598 : Fills 10 7 12 5 0 51 29 :=
  @Fills.splitC 10 7 4 8 4 1 0 0 12 39 29 (box_597) (box_358)

private theorem box_599 : Fills 10 13 12 10 2 46 51 :=
  @Fills.splitB 10 6 7 12 5 5 2 0 46 22 29 (box_595) (box_598)

private theorem box_600 : Fills 10 13 24 15 8 97 46 :=
  @Fills.splitC 10 13 12 12 10 5 2 6 46 51 46 (box_599) (box_306.swap23)

private theorem box_601 : Fills 10 14 24 14 12 98 51 :=
  @Fills.splitC 10 14 12 12 7 7 6 6 49 49 51 (box_366) (box_366)

private theorem box_602 : Fills 10 27 24 29 20 83 97 :=
  @Fills.splitB 10 13 14 24 15 14 8 12 83 46 51 (box_600) (box_601)

private theorem box_603 : Fills 10 27 36 41 32 127 85 :=
  @Fills.splitC 10 27 12 24 12 29 12 20 44 83 85 (box_590) (box_602)

private theorem box_604 : Fills 6 6 4 1 2 11 13 :=
  check_sound (decodeTree 16 63 4563763363684467085221576520486912318342737125956374869699357221200850387812637915379827767607731529307488943921435315792618209280730317791276305397830234031785212784082185863574330490491568179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_605 : Fills 6 6 4 1 1 12 13 :=
  check_sound (decodeTree 8 63 14781638212051222572152949490533923348602263623161103789675001031955298245190356310100057158699972877304876323911137440473238808063373161904441418568267551939668558355).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_606 : Fills 6 6 8 2 3 23 12 :=
  @Fills.splitC 6 6 4 4 1 1 2 1 11 12 12 (box_604) (box_605)

private theorem box_607 : Fills 10 6 8 3 2 35 23 :=
  @Fills.splitA 4 6 6 8 1 2 2 12 23 11 12 (box_373) (box_606)

private theorem box_608 : Fills 4 8 4 2 0 6 13 :=
  check_sound (decodeTree 16 63 361584101106900516269014995919578162568151594731490827597516244508202754301233355286327762554623929291842707782977816527856776118190629357719650607568302170619241788368133874891806558555938620898689183792735051169328005187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_609 : Fills 4 8 8 2 1 14 13 :=
  @Fills.splitC 4 8 4 4 0 2 1 0 8 6 13 (box_59) (box_608)

private theorem box_610 : Fills 6 4 4 0 0 10 14 :=
  check_sound (decodeTree 16 63 2522853386429063484408596520790671019433356831627721106798290876797148169570876085329273971886009206151069746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_611 : Fills 6 4 4 1 2 9 9 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895368804617550556549604357747182806610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_612 : Fills 6 8 4 1 2 9 23 :=
  @Fills.splitB 6 4 4 4 0 1 0 2 9 14 9 (box_610) (box_611)

private theorem box_613 : Fills 6 8 8 1 2 21 23 :=
  @Fills.splitC 6 8 4 4 0 1 0 2 12 9 23 (box_447) (box_612)

private theorem box_614 : Fills 10 8 8 3 0 35 36 :=
  @Fills.splitA 4 6 8 8 2 1 0 14 21 13 23 (box_609) (box_613)

private theorem box_615 : Fills 10 14 8 6 2 32 59 :=
  @Fills.splitB 10 6 8 8 3 3 2 0 32 23 36 (box_607) (box_614)

private theorem box_616 : Fills 10 7 10 1 3 45 33 :=
  @Fills.splitC 10 7 4 6 1 0 1 2 17 28 33 (box_396.swap23) (box_483)

private theorem box_617 : Fills 10 14 10 7 5 39 58 :=
  @Fills.splitB 10 7 7 10 6 1 2 3 39 25 33 (box_456) (box_616)

private theorem box_618 : Fills 10 14 18 13 7 71 52 :=
  @Fills.splitC 10 14 8 10 6 7 2 5 32 39 52 (box_615) (box_617)

private theorem box_619 : Fills 10 27 18 24 15 60 101 :=
  @Fills.splitB 10 13 14 18 11 13 8 7 60 49 52 (box_554) (box_618)

private theorem box_620 : Fills 10 27 36 43 34 125 82 :=
  @Fills.splitC 10 27 18 18 24 19 15 19 60 65 82 (box_619) (box_586)

private theorem box_621 : Fills 10 54 36 84 66 84 167 :=
  @Fills.splitB 10 27 27 36 41 43 32 34 84 85 82 (box_603) (box_620)

private theorem box_622 : Fills 10 54 54 126 99 126 125 :=
  @Fills.splitC 10 54 18 36 42 84 33 66 42 84 125 (box_587) (box_621)

private theorem box_623 : Fills 10 108 54 252 198 0 250 :=
  @Fills.splitB 10 54 54 54 126 126 99 99 0 125 125 (box_622) (box_622)

private theorem box_624 : Fills 18 108 108 905 0 0 0 :=
  (@Fills.diag 8 10 108 54 54 205 195 211 252 39 3 (box_193) (box_295) (box_547) (box_623))

private theorem box_625 : Fills 5 6 5 0 2 11 15 :=
  check_sound (decodeTree 16 63 272017344619943816611649910334950775650963402309998902142436433132532618358351177629749725175502485683962154987523657652791683047763459692506934591882597811971799518741624833988883709988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_626 : Fills 9 6 5 1 1 19 26 :=
  @Fills.splitA 4 5 6 5 1 0 1 8 11 11 15 (box_402) (box_625)

private theorem box_627 : Fills 9 7 5 1 2 19 29 :=
  @Fills.splitA 4 5 7 5 1 0 2 9 10 11 18 (box_131) (box_178)

private theorem box_628 : Fills 9 13 5 2 3 18 55 :=
  @Fills.splitB 9 6 7 5 1 1 1 2 18 26 29 (box_626) (box_627)

private theorem box_629 : Fills 9 3 5 0 1 22 12 :=
  check_sound (decodeTree 16 63 204646238413842121227710353278552073202644925063138002085314556063785483192439384473747566205114968245689254574577483498264917621068875915007818858532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_630 : Fills 9 6 5 0 2 22 24 :=
  @Fills.splitB 9 3 3 5 0 0 1 1 22 12 12 (box_629) (box_629)

private theorem box_631 : Fills 2 7 5 3 0 2 4 :=
  check_sound (decodeTree 8 63 7793470949616774468238328306045860555085395973376135532208719463219821609506770133083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_632 : Fills 7 7 2 0 1 7 21 :=
  check_sound (decodeTree 8 63 2043004829418382547612408419635869047239532757848641849814928233160335290309184426915754523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_633 : Fills 7 7 3 0 2 10 21 :=
  check_sound (decodeTree 16 63 3433446327850234486335167744135453504914771475401182047982721625277303057215738107283686222750490020864515409953046687185462720660637970293900998532860739604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_634 : Fills 7 7 5 0 3 17 21 :=
  @Fills.splitC 7 7 2 3 0 0 1 2 7 10 21 (box_632) (box_633)

private theorem box_635 : Fills 9 7 5 3 0 19 25 :=
  @Fills.splitA 2 7 7 5 3 0 0 2 17 4 21 (box_631) (box_634)

private theorem box_636 : Fills 9 13 5 3 2 19 49 :=
  @Fills.splitB 9 6 7 5 0 3 2 0 19 24 25 (box_630) (box_635)

private theorem box_637 : Fills 18 13 5 5 0 37 104 :=
  @Fills.splitA 9 9 13 5 2 3 0 18 19 55 49 (box_628) (box_636)

private theorem box_638 : Fills 4 4 5 1 1 9 6 :=
  check_sound (decodeTree 8 63 140361049662651810070411582583217916275595879714146468266652836332708265686641588626317256520599449684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_639 : Fills 4 7 5 1 1 9 12 :=
  @Fills.splitB 4 3 4 5 0 1 0 1 9 6 6 (box_129) (box_638)

private theorem box_640 : Fills 9 7 5 1 1 19 31 :=
  @Fills.splitA 4 5 7 5 1 0 1 9 10 12 19 (box_639) (box_579)

private theorem box_641 : Fills 9 14 5 2 3 18 60 :=
  @Fills.splitB 9 7 7 5 1 1 2 1 18 29 31 (box_627) (box_640)

private theorem box_642 : Fills 4 7 5 0 2 9 14 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321670001952226874910971594645122492664387436805674918427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_643 : Fills 5 7 5 0 2 13 15 :=
  check_sound (decodeTree 8 63 11112805724724830921360728205422449733242093005295557075883336781497742110766078027435308291712310399568507050124840696914580754451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_644 : Fills 9 7 5 0 2 22 29 :=
  @Fills.splitA 4 5 7 5 0 0 2 9 13 14 15 (box_642) (box_643)

private theorem box_645 : Fills 9 14 5 3 2 19 54 :=
  @Fills.splitB 9 7 7 5 3 0 0 2 19 25 29 (box_635) (box_644)

private theorem box_646 : Fills 18 14 5 5 0 37 114 :=
  @Fills.splitA 9 9 14 5 2 3 0 18 19 60 54 (box_641) (box_645)

private theorem box_647 : Fills 18 27 5 10 0 32 218 :=
  @Fills.splitB 18 13 14 5 5 5 0 0 32 104 114 (box_637) (box_646)

private theorem box_648 : Fills 4 7 5 1 4 8 11 :=
  check_sound (decodeTree 8 63 215154238621343836790658369980319503538924867972812172665134994340133193851527320299967427442014402414445635333567434250312701087590080298273888832039051803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_649 : Fills 5 2 5 2 0 10 2 :=
  check_sound (decodeTree 8 63 801519171758706714851979709186077836364415833626083155988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_650 : Fills 5 5 5 0 3 12 10 :=
  check_sound (decodeTree 8 63 36785585486361408212237675253107579286292258694880805874408172877396629641277141753901007366182859816161812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_651 : Fills 5 7 5 2 3 10 12 :=
  @Fills.splitB 5 2 5 5 2 0 0 3 10 2 10 (box_649) (box_650)

private theorem box_652 : Fills 9 7 5 3 2 18 23 :=
  @Fills.splitA 4 5 7 5 1 2 2 8 10 11 12 (box_648) (box_651)

private theorem box_653 : Fills 9 1 5 0 0 21 5 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_654 : Fills 9 6 2 0 0 9 27 :=
  check_sound (decodeTree 16 63 3353447338055168252228417801742754178614520105652643828046454545537616438327377315861232620067552453555420226648282055865607030883389054620811330).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_655 : Fills 9 6 3 0 1 12 27 :=
  check_sound (decodeTree 16 63 57602795191459566346586248727231694251066142190679845924280247589644475711079453945173073238302998216085760279879739120296458247050068701800375915142464186347106354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_656 : Fills 9 6 5 0 1 21 27 :=
  @Fills.splitC 9 6 2 3 0 0 0 1 9 12 27 (box_654) (box_655)

private theorem box_657 : Fills 9 7 5 0 1 21 32 :=
  @Fills.splitB 9 1 6 5 0 0 0 1 21 5 27 (box_653) (box_656)

private theorem box_658 : Fills 9 14 5 3 3 18 55 :=
  @Fills.splitB 9 7 7 5 3 0 2 1 18 23 32 (box_652) (box_657)

private theorem box_659 : Fills 18 14 5 6 0 36 110 :=
  @Fills.splitA 9 9 14 5 3 3 0 18 18 55 55 (box_658) (box_658)

private theorem box_660 : Fills 18 27 5 11 0 31 214 :=
  @Fills.splitB 18 13 14 5 5 6 0 0 31 104 110 (box_637) (box_659)

private theorem box_661 : Fills 18 54 5 21 0 21 432 :=
  @Fills.splitB 18 27 27 5 10 11 0 0 21 218 214 (box_647) (box_660)

private theorem box_662 : Fills 9 4 5 0 2 18 18 :=
  check_sound (decodeTree 16 63 19600340741075355554640563025992003798504358733887696070783086904047223729413213892808576040532955405414985857249986866148009554987018803461676367258762148854863994781080961909228741241572306941725147202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_663 : Fills 9 9 2 0 1 7 45 :=
  check_sound (decodeTree 32 63 8452970730011984096566252825552292947008278475297290850293076517484552927903971253968547422356079572024461914150484732765432061963726558392022988394146171004014493919952446733055402008779561286341230723233515392800097472289868830360197003110177713833004989802708404797571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_664 : Fills 9 9 3 0 1 11 45 :=
  check_sound (decodeTree 32 63 9076308209861679345706040445753672836303004273165652019852198914455431752632150591079755347911115257154685108318472887443707586361012776645093270608261340576466434024046650148413748445960230149515819363169593995797253127274313214631704507118855891415200809151861522707474240503844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_665 : Fills 9 9 5 0 2 18 45 :=
  @Fills.splitC 9 9 2 3 0 0 1 1 7 11 45 (box_663) (box_664)

private theorem box_666 : Fills 9 13 5 0 4 18 63 :=
  @Fills.splitB 9 4 9 5 0 0 2 2 18 18 45 (box_662) (box_665)

private theorem box_667 : Fills 4 6 5 1 2 9 9 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967632021721838129482909020641069539869217666941619790744835396524439214210728946184685050642284537197518875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_668 : Fills 5 6 5 2 1 12 9 :=
  check_sound (decodeTree 8 63 45549591492338905490506560360636193792402475117817454629827508935964161632269984873336008835773435098634366607261819122809252308734043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_669 : Fills 9 6 5 3 0 21 18 :=
  @Fills.splitA 4 5 6 5 1 2 0 9 12 9 9 (box_667) (box_668)

private theorem box_670 : Fills 2 7 5 1 0 4 6 :=
  check_sound (decodeTree 8 63 7793470949616774468238328306045860555085396316380761388514690634301425900729127284763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_671 : Fills 7 7 2 0 0 8 21 :=
  check_sound (decodeTree 16 63 2349691860547947571335857918343058112173957377146672083702529587512106891794222763872364982627950993468882995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_672 : Fills 7 7 5 0 1 19 21 :=
  @Fills.splitC 7 7 2 3 0 0 0 1 8 11 21 (box_671) (box_481)

private theorem box_673 : Fills 9 7 5 1 0 23 27 :=
  @Fills.splitA 2 7 7 5 1 0 0 4 19 6 21 (box_670) (box_672)

private theorem box_674 : Fills 9 13 5 4 0 20 45 :=
  @Fills.splitB 9 6 7 5 3 1 0 0 20 18 27 (box_669) (box_673)

private theorem box_675 : Fills 18 13 5 4 0 38 108 :=
  @Fills.splitA 9 9 13 5 0 4 0 18 20 63 45 (box_666) (box_674)

private theorem box_676 : Fills 4 7 5 2 2 7 11 :=
  check_sound (decodeTree 8 63 2529117478460151454809807377384849577943352559372565356485411556177395458823157280610390821020717196753653464467583643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_677 : Fills 9 7 5 3 1 17 26 :=
  @Fills.splitA 4 5 7 5 2 1 1 7 10 11 15 (box_676) (box_412)

private theorem box_678 : Fills 9 14 5 4 3 16 55 :=
  @Fills.splitB 9 7 7 5 1 3 2 1 16 29 26 (box_627) (box_677)

private theorem box_679 : Fills 9 4 2 0 2 7 13 :=
  check_sound (decodeTree 8 63 2042010199008122196866169751381127185103173876848816222328722629310107734491916516303955490).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_680 : Fills 9 4 3 0 1 15 13 :=
  check_sound (decodeTree 8 63 2042508477457012118437496780117589897438295095004023068983094143645982233104796196987845658).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_681 : Fills 9 4 5 0 3 22 13 :=
  @Fills.splitC 9 4 2 3 0 0 2 1 7 15 13 (box_679) (box_680)

private theorem box_682 : Fills 9 7 5 0 4 22 25 :=
  @Fills.splitB 9 3 4 5 0 0 1 3 22 12 13 (box_629) (box_681)

private theorem box_683 : Fills 9 14 5 3 4 19 50 :=
  @Fills.splitB 9 7 7 5 3 0 0 4 19 25 25 (box_635) (box_682)

private theorem box_684 : Fills 18 14 5 7 0 35 105 :=
  @Fills.splitA 9 9 14 5 4 3 0 16 19 55 50 (box_678) (box_683)

private theorem box_685 : Fills 18 27 5 11 0 31 213 :=
  @Fills.splitB 18 13 14 5 4 7 0 0 31 108 105 (box_675) (box_684)

private theorem box_686 : Fills 2 7 5 2 0 3 5 :=
  check_sound (decodeTree 8 63 7793470949616774468238328306045860555085396316380761388514690634301425900729127280731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_687 : Fills 2 14 5 3 0 2 11 :=
  @Fills.splitB 2 7 7 5 2 1 0 0 2 5 6 (box_686) (box_670)

private theorem box_688 : Fills 7 6 2 0 0 7 21 :=
  check_sound (decodeTree 16 63 546979587784959186490742466135570989527899222437290071030708731126455852400930507704502855510077490).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_689 : Fills 7 8 2 0 0 7 28 :=
  check_sound (decodeTree 16 63 727060540579653612484604921002769405945878147322389915467484530072029219189965605988701388331504631913523596551185416243939336453488707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_690 : Fills 7 14 2 0 0 7 49 :=
  @Fills.splitB 7 6 8 2 0 0 0 0 7 21 28 (box_688) (box_689)

private theorem box_691 : Fills 7 7 3 0 3 9 21 :=
  check_sound (decodeTree 16 63 272025658847554233760910193066465013452272389173512843422061183953830849520029355678899264682603739490803374708974617516070480599992312704449661964528518086216447279707264260304242737203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_692 : Fills 7 3 3 0 0 9 12 :=
  check_sound (decodeTree 8 63 1650331665437184755543234076044699353527875885940397406052312602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_693 : Fills 7 4 3 0 0 9 16 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677946009426421060929175529244707074382565954870510923891961870131232909899081958049239645429198127013310514).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_694 : Fills 7 7 3 0 0 9 28 :=
  @Fills.splitB 7 3 4 3 0 0 0 0 9 12 16 (box_692) (box_693)

private theorem box_695 : Fills 7 14 3 0 3 9 49 :=
  @Fills.splitB 7 7 7 3 0 0 3 0 9 21 28 (box_691) (box_694)

private theorem box_696 : Fills 7 14 5 0 3 16 49 :=
  @Fills.splitC 7 14 2 3 0 0 0 3 7 9 49 (box_690) (box_695)

private theorem box_697 : Fills 9 14 5 3 0 18 60 :=
  @Fills.splitA 2 7 14 5 3 0 0 2 16 11 49 (box_687) (box_696)

private theorem box_698 : Fills 3 8 5 0 2 5 15 :=
  check_sound (decodeTree 16 63 4150533580873858090321898819359313052557401728315073889663035683435136861623601946089255697432454171795899966027527600185403550981541687580849013456223996551437636539673761347534915).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_699 : Fills 6 4 5 0 1 16 10 :=
  check_sound (decodeTree 8 63 140360113799689924713035636651365626301399545776631873115394284421227985147074382561041451488998420500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_700 : Fills 6 8 5 0 2 16 20 :=
  @Fills.splitB 6 4 4 5 0 0 1 1 16 10 10 (box_699) (box_699)

private theorem box_701 : Fills 9 8 5 0 2 21 35 :=
  @Fills.splitA 3 6 8 5 0 0 2 5 16 15 20 (box_698) (box_700)

private theorem box_702 : Fills 9 14 5 0 3 21 62 :=
  @Fills.splitB 9 6 8 5 0 0 1 2 21 27 35 (box_656) (box_701)

private theorem box_703 : Fills 18 14 5 3 0 39 122 :=
  @Fills.splitA 9 9 14 5 3 0 0 18 21 60 62 (box_697) (box_702)

private theorem box_704 : Fills 18 28 5 10 0 32 227 :=
  @Fills.splitB 18 14 14 5 3 7 0 0 32 122 105 (box_703) (box_684)

private theorem box_705 : Fills 18 55 5 21 0 21 440 :=
  @Fills.splitB 18 27 28 5 11 10 0 0 21 213 227 (box_685) (box_704)

private theorem box_706 : Fills 18 109 5 42 0 0 872 :=
  @Fills.splitB 18 54 55 5 21 21 0 0 0 432 440 (box_661) (box_705)

private theorem box_707 : Fills 5 8 4 1 1 9 17 :=
  check_sound (decodeTree 16 63 286475539679627936675647673207918833409004523218822121376160557505904027782678350566238866034744541993391601355698212949930610747212525286893714701140182064134385370702852190109600658204786755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_708 : Fills 9 8 4 1 1 16 33 :=
  @Fills.splitA 4 5 8 4 0 1 1 7 9 16 17 (box_57) (box_707)

private theorem box_709 : Fills 5 8 8 2 2 18 16 :=
  @Fills.splitC 5 8 4 4 1 1 1 1 9 9 16 (box_707) (box_707)

private theorem box_710 : Fills 9 8 8 2 2 32 32 :=
  @Fills.splitA 4 5 8 8 0 2 2 14 18 16 16 (box_58) (box_709)

private theorem box_711 : Fills 9 8 12 3 3 48 31 :=
  @Fills.splitC 9 8 4 8 1 2 1 2 16 32 31 (box_708) (box_710)

private theorem box_712 : Fills 18 8 12 6 0 96 62 :=
  @Fills.splitA 9 9 8 12 3 3 0 48 48 31 31 (box_711) (box_711)

private theorem box_713 : Fills 8 10 6 2 0 22 36 :=
  @Fills.splitB 8 5 5 6 1 1 0 0 22 18 18 (box_124.swap23) (box_124.swap23)

private theorem box_714 : Fills 8 5 2 0 1 6 21 :=
  check_sound (decodeTree 16 63 43335526617043272731352779679752920911040604567735649640054514287404668856924371620703729857029340386413187627042515167701966914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_715 : Fills 8 5 4 1 0 13 20 :=
  check_sound (decodeTree 8 63 13756987257755476590783651058235941284995384626656901292103865127402467313727878552370322994502449854935678069526603814022137107606340568768217429108048119378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_716 : Fills 8 5 6 1 1 19 20 :=
  @Fills.splitC 8 5 2 4 0 1 1 0 6 13 20 (box_714) (box_715)

private theorem box_717 : Fills 4 5 6 0 5 8 10 :=
  check_sound (decodeTree 8 63 42970595148771534382100355886418840928531429325655509075692631445542769260277269830702529119909009904847376276339412404133916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_718 : Fills 4 5 6 1 4 11 6 :=
  check_sound (decodeTree 8 63 34310611828110202572558861084559990442104173486961204683323327221117357883371772258776431228200980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_719 : Fills 8 5 6 1 4 19 16 :=
  @Fills.splitA 4 4 5 6 0 1 4 8 11 10 6 (box_717) (box_718)

private theorem box_720 : Fills 8 10 6 2 5 18 36 :=
  @Fills.splitB 8 5 5 6 1 1 1 4 18 20 16 (box_716) (box_719)

private theorem box_721 : Fills 8 10 12 4 5 40 34 :=
  @Fills.splitC 8 10 6 6 2 2 0 5 22 18 34 (box_713) (box_720)

private theorem box_722 : Fills 5 5 6 0 1 17 10 :=
  check_sound (decodeTree 16 63 247391064974275570645377075683903467254469227498781833099499326043011002316468157952235673380975748144135468729595170798306825668393841820892374487183459349428707287616782388).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_723 : Fills 5 10 6 0 2 17 20 :=
  @Fills.splitB 5 5 5 6 0 0 1 1 17 10 10 (box_722) (box_722)

private theorem box_724 : Fills 5 10 2 0 0 5 25 :=
  check_sound (decodeTree 16 63 150373779360347294750505734558227605569499945027637526495485255508686629475857620353271266231712350275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_725 : Fills 5 10 2 0 2 4 25 :=
  check_sound (decodeTree 16 63 57601913279429927232053825489911445581311045999057111157330104254043790460277519243774957714223684202324232167552271230802165607048603690498158885844306928804495443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_726 : Fills 5 10 4 0 2 9 25 :=
  @Fills.splitC 5 10 2 2 0 0 0 2 5 4 25 (box_724) (box_725)

private theorem box_727 : Fills 5 10 6 0 2 14 25 :=
  @Fills.splitC 5 10 2 4 0 0 0 2 5 9 25 (box_724) (box_726)

private theorem box_728 : Fills 10 10 6 0 2 31 45 :=
  @Fills.splitA 5 5 10 6 0 0 2 17 14 20 25 (box_723) (box_727)

private theorem box_729 : Fills 5 4 6 1 3 14 6 :=
  check_sound (decodeTree 8 63 9645473574920104345331043847486985440049824490097874201243815854576810159430223466397149551412783131830994429468).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_730 : Fills 10 4 6 2 2 25 14 :=
  @Fills.splitA 5 5 4 6 1 1 2 11 14 8 6 (box_316.swap23) (box_729)

private theorem box_731 : Fills 10 10 6 5 2 22 40 :=
  @Fills.splitB 10 4 6 6 2 3 2 0 22 14 26 (box_730) (box_594.swap23)

private theorem box_732 : Fills 10 10 12 5 4 53 40 :=
  @Fills.splitC 10 10 6 6 0 5 2 2 31 22 40 (box_728) (box_731)

private theorem box_733 : Fills 18 10 12 9 0 93 74 :=
  @Fills.splitA 8 10 10 12 4 5 0 40 53 34 40 (box_721) (box_732)

private theorem box_734 : Fills 18 18 12 15 0 87 136 :=
  @Fills.splitB 18 8 10 12 6 9 0 0 87 62 74 (box_712) (box_733)

private theorem box_735 : Fills 9 4 2 0 0 8 20 :=
  check_sound (decodeTree 16 63 2583038226081284228611665013439743993367106147942369941395703452059740490436487598138578321693246830483014930940149907522).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_736 : Fills 9 5 2 2 0 6 16 :=
  check_sound (decodeTree 8 63 1228324556638704399861986714746972924555898442482172234332293321597469957408587809154035594060107538250190153314).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_737 : Fills 9 9 2 2 0 6 36 :=
  @Fills.splitB 9 4 5 2 0 2 0 0 6 20 16 (box_735) (box_736)

private theorem box_738 : Fills 9 3 5 2 1 17 9 :=
  check_sound (decodeTree 16 63 966399795089229780607576440268486109537452619096681233097820822684634110077477584282955640511682149646029044741882255766221211628224892576824269090656673295268500813877570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_739 : Fills 9 3 6 0 1 29 11 :=
  check_sound (decodeTree 16 63 3433446327850234486346757413561582790558424658183315175776865411197322111490684684381527093480460818399004698828400188370083707244479020364985814972155277362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_740 : Fills 9 3 11 2 2 46 9 :=
  @Fills.splitC 9 3 5 6 2 0 1 1 17 29 9 (box_738) (box_739)

private theorem box_741 : Fills 4 6 6 0 0 12 12 :=
  check_sound (decodeTree 8 63 14785286682049894425766085851421497795612253356950886195265728276747086132887051663570043599289362418266032880832805415477104187479760016173483198649466396080398524444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_742 : Fills 9 6 6 0 0 27 27 :=
  @Fills.splitA 4 5 6 6 0 0 0 12 15 12 15 (box_741) (box_307)

private theorem box_743 : Fills 9 6 11 0 1 48 27 :=
  @Fills.splitC 9 6 5 6 0 0 1 0 21 27 27 (box_656) (box_742)

private theorem box_744 : Fills 9 9 11 2 3 46 36 :=
  @Fills.splitB 9 3 6 11 2 0 2 1 46 9 27 (box_740) (box_743)

private theorem box_745 : Fills 9 9 13 4 3 52 34 :=
  @Fills.splitC 9 9 2 11 2 2 0 3 6 46 34 (box_737) (box_744)

private theorem box_746 : Fills 3 9 6 0 3 5 18 :=
  check_sound (decodeTree 8 63 662995185316292492682340074465850942190160421283713965229279358831368039199870488000231470787784739063365931122240745529883).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_747 : Fills 3 9 6 3 0 6 10 :=
  check_sound (decodeTree 8 63 7239079553100100326449338138988546092350567536224021299460652682007200555043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_748 : Fills 3 9 6 0 3 11 9 :=
  check_sound (decodeTree 8 63 42391994346387656046275814708048807858814220105463528538426671626351947471755191974070525050164955203687148901926832085807643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_749 : Fills 6 9 6 3 0 17 19 :=
  @Fills.splitA 3 3 9 6 3 0 0 6 11 10 9 (box_747) (box_748)

private theorem box_750 : Fills 9 9 6 3 0 22 37 :=
  @Fills.splitA 3 6 9 6 0 3 0 5 17 18 19 (box_746) (box_749)

private theorem box_751 : Fills 3 4 7 0 0 7 8 :=
  check_sound (decodeTree 8 63 140395225194485940631827727696488018197682360285727524412931027384356034059644800765085947145587634204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_752 : Fills 9 4 7 0 0 28 20 :=
  @Fills.splitA 3 6 4 7 0 0 0 7 21 8 12 (box_751) (box_490.swap23)

private theorem box_753 : Fills 4 5 7 0 4 11 10 :=
  check_sound (decodeTree 8 63 56401204457743492463879767769203666814168934588779073707547520788256388796804030824522521663492848671430234584611788562232022049164387036768898171622629172699164).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_754 : Fills 9 5 7 0 4 28 20 :=
  @Fills.splitA 4 5 5 7 0 0 4 11 17 10 10 (box_753) (box_432.swap23)

private theorem box_755 : Fills 9 9 7 0 4 28 40 :=
  @Fills.splitB 9 4 5 7 0 0 0 4 28 20 20 (box_752) (box_754)

private theorem box_756 : Fills 9 9 13 3 4 50 37 :=
  @Fills.splitC 9 9 6 7 3 0 0 4 22 28 37 (box_750) (box_755)

private theorem box_757 : Fills 18 9 13 7 0 102 71 :=
  @Fills.splitA 9 9 9 13 4 3 0 52 50 34 37 (box_745) (box_756)

private theorem box_758 : Fills 9 6 5 2 1 20 21 :=
  @Fills.splitA 4 5 6 5 0 2 1 8 12 12 9 (box_557) (box_668)

private theorem box_759 : Fills 9 9 5 2 2 20 33 :=
  @Fills.splitB 9 3 6 5 0 2 1 1 20 12 21 (box_629) (box_758)

private theorem box_760 : Fills 4 4 8 2 2 13 5 :=
  check_sound (decodeTree 16 63 286475284663383513497968851967083165755574943464578352953313937539883900455428074867296338137100155051607477563165016306845873131220876297570641089447050430171891579470105518817470067305353284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_761 : Fills 5 4 8 2 2 18 6 :=
  check_sound (decodeTree 16 63 22696930614099143916760832065103869121211440124363695303536014063124733051452655504489798940121846336208029909488743415434347375483778298397869836247561061963300472661908434540865457190447884265058370038542350533349937476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_762 : Fills 9 4 8 4 0 31 11 :=
  @Fills.splitA 4 5 4 8 2 2 0 13 18 5 6 (box_760) (box_761)

private theorem box_763 : Fills 4 5 4 0 0 8 10 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134154953116511876357997885471630966803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_764 : Fills 4 5 8 1 2 13 9 :=
  @Fills.splitC 4 5 4 4 0 1 0 2 8 5 9 (box_763) (box_130.swap23)

private theorem box_765 : Fills 5 5 4 0 2 10 10 :=
  check_sound (decodeTree 8 63 1900923450412987258961636316513928741565543245059992134410086760588422236481343507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_766 : Fills 5 5 8 0 3 21 10 :=
  @Fills.splitC 5 5 4 4 0 0 2 1 10 11 10 (box_765) (box_426.swap23)

private theorem box_767 : Fills 9 5 8 1 2 34 19 :=
  @Fills.splitA 4 5 5 8 1 0 2 13 21 9 10 (box_764) (box_766)

private theorem box_768 : Fills 9 9 8 5 2 30 30 :=
  @Fills.splitB 9 4 5 8 4 1 0 2 30 11 19 (box_762) (box_767)

private theorem box_769 : Fills 9 9 13 7 4 50 28 :=
  @Fills.splitC 9 9 5 8 2 5 2 2 20 30 28 (box_759) (box_768)

private theorem box_770 : Fills 9 4 4 2 2 11 13 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324245225829141060887743695164903257733450780041173833397903049474740634473061210580482793250587506623670773570303030819362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_771 : Fills 5 5 4 1 2 6 12 :=
  check_sound (decodeTree 8 63 9647817530505646198399614315954544693095187472223599069504895417501897449271995388541802651171347348743262913555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_772 : Fills 9 5 4 2 1 11 21 :=
  @Fills.splitA 4 5 5 4 1 1 1 5 6 9 12 (box_130.swap23) (box_771)

private theorem box_773 : Fills 9 9 4 4 3 9 34 :=
  @Fills.splitB 9 4 5 4 2 2 2 1 9 13 21 (box_770) (box_772)

private theorem box_774 : Fills 9 3 9 0 3 39 11 :=
  check_sound (decodeTree 16 63 69634394283468294897320692790744351305393253797240314948925973123079283561014577964269008238722389675450993571749287269136115223056751206412270000232317496741473597845924691602531823718452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_775 : Fills 9 6 4 0 0 18 27 :=
  @Fills.splitA 4 5 6 4 0 0 0 8 10 12 15 (box_253) (box_310.swap23)

private theorem box_776 : Fills 9 6 9 0 1 39 27 :=
  @Fills.splitC 9 6 4 5 0 0 0 1 18 21 27 (box_775) (box_656)

private theorem box_777 : Fills 9 9 9 0 4 39 38 :=
  @Fills.splitB 9 3 6 9 0 0 3 1 39 11 27 (box_774) (box_776)

private theorem box_778 : Fills 9 9 13 4 7 48 34 :=
  @Fills.splitC 9 9 4 9 4 0 3 4 9 39 34 (box_773) (box_777)

private theorem box_779 : Fills 18 9 13 11 0 98 62 :=
  @Fills.splitA 9 9 9 13 7 4 0 50 48 28 34 (box_769) (box_778)

private theorem box_780 : Fills 18 18 13 18 0 91 133 :=
  @Fills.splitB 18 9 9 13 7 11 0 0 91 71 62 (box_757) (box_779)

private theorem box_781 : Fills 18 18 25 33 0 178 118 :=
  @Fills.splitC 18 18 12 13 15 18 0 0 87 91 118 (box_734) (box_780)

private theorem box_782 : Fills 10 8 14 4 5 61 33 :=
  @Fills.splitC 10 8 6 8 2 2 1 4 27 34 33 (box_371) (box_540)

private theorem box_783 : Fills 18 8 14 9 0 106 59 :=
  @Fills.splitA 8 10 8 14 5 4 0 45 61 26 33 (box_86.swap23) (box_782)

private theorem box_784 : Fills 4 4 6 1 2 10 6 :=
  check_sound (decodeTree 8 63 140394222828418925540966264274196357859992970284673943908700707957456354144553423636103466364130927188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_785 : Fills 8 4 6 1 2 22 12 :=
  @Fills.splitA 4 4 4 6 0 1 2 12 10 6 6 (box_21) (box_784)

private theorem box_786 : Fills 8 10 6 2 2 21 35 :=
  @Fills.splitB 8 4 6 6 1 1 2 0 21 12 23 (box_785) (box_175.swap23)

private theorem box_787 : Fills 4 5 4 0 2 4 13 :=
  check_sound (decodeTree 8 63 2043004829414677526118987899474183979165340601820837047764529356504105769970921907161817107).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_788 : Fills 4 5 4 1 1 9 5 :=
  check_sound (decodeTree 8 63 3785067298887822937296489725303756142233536840379241427420468069154491218931731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_789 : Fills 8 5 4 1 1 13 18 :=
  @Fills.splitA 4 4 5 4 0 1 1 4 9 13 5 (box_787) (box_788)

private theorem box_790 : Fills 8 5 8 2 2 26 17 :=
  @Fills.splitC 8 5 4 4 1 1 1 1 13 13 17 (box_789) (box_789)

private theorem box_791 : Fills 4 5 4 1 3 5 8 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992252217963176960072053314372125203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_792 : Fills 8 5 4 2 2 10 16 :=
  @Fills.splitA 4 4 5 4 1 1 2 5 5 8 8 (box_791) (box_791)

private theorem box_793 : Fills 8 5 8 2 3 26 16 :=
  @Fills.splitC 8 5 4 4 0 2 1 2 16 10 16 (box_138.swap23) (box_792)

private theorem box_794 : Fills 8 10 8 4 5 24 33 :=
  @Fills.splitB 8 5 5 8 2 2 2 3 24 17 16 (box_790) (box_793)

private theorem box_795 : Fills 8 10 14 6 7 45 31 :=
  @Fills.splitC 8 10 6 8 2 4 2 5 21 24 31 (box_786) (box_794)

private theorem box_796 : Fills 10 5 7 2 3 28 20 :=
  @Fills.splitA 5 5 5 7 1 1 3 14 14 10 10 (box_550.swap23) (box_550.swap23)

private theorem box_797 : Fills 10 5 7 4 0 26 20 :=
  @Fills.splitA 5 5 5 7 3 1 0 11 15 10 10 (box_454.swap23) (box_412.swap23)

private theorem box_798 : Fills 10 10 7 6 3 24 40 :=
  @Fills.splitB 10 5 5 7 2 4 3 0 24 20 20 (box_796) (box_797)

private theorem box_799 : Fills 10 10 14 7 6 57 39 :=
  @Fills.splitC 10 10 7 7 6 1 3 3 24 33 39 (box_798) (box_616.swap23)

private theorem box_800 : Fills 18 10 14 13 0 102 70 :=
  @Fills.splitA 8 10 10 14 6 7 0 45 57 31 39 (box_795) (box_799)

private theorem box_801 : Fills 18 18 14 22 0 93 129 :=
  @Fills.splitB 18 8 10 14 9 13 0 0 93 59 70 (box_783) (box_800)

private theorem box_802 : Fills 18 18 26 37 0 180 114 :=
  @Fills.splitC 18 18 12 14 15 22 0 0 87 93 114 (box_734) (box_801)

private theorem box_803 : Fills 18 18 51 70 0 358 81 :=
  @Fills.splitC 18 18 25 26 33 37 0 0 178 180 81 (box_781) (box_802)

private theorem box_804 : Fills 8 4 8 0 2 28 16 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 14 14 16 (box_286) (box_286)

private theorem box_805 : Fills 8 9 8 2 5 26 32 :=
  @Fills.splitB 8 4 5 8 0 2 2 3 26 16 16 (box_804) (box_793)

private theorem box_806 : Fills 8 4 4 0 0 16 16 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305490498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_807 : Fills 8 9 4 0 1 16 34 :=
  @Fills.splitB 8 4 5 4 0 0 0 1 16 16 18 (box_806) (box_138.swap23)

private theorem box_808 : Fills 4 5 5 1 2 7 9 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620917187392770145108793115099263374458407045772647071583861281547557642716168212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_809 : Fills 8 5 5 2 1 16 16 :=
  @Fills.splitA 4 4 5 5 1 1 1 7 9 9 7 (box_808) (box_808.swap23)

private theorem box_810 : Fills 8 9 5 2 2 16 32 :=
  @Fills.splitB 8 4 5 5 0 2 1 1 16 16 16 (box_138) (box_809)

private theorem box_811 : Fills 8 9 9 2 3 32 32 :=
  @Fills.splitC 8 9 4 5 0 2 1 2 16 16 32 (box_807) (box_810)

private theorem box_812 : Fills 8 9 17 4 8 58 30 :=
  @Fills.splitC 8 9 8 9 2 2 5 3 26 32 30 (box_805) (box_811)

private theorem box_813 : Fills 5 4 8 0 0 20 10 :=
  check_sound (decodeTree 16 63 15836207370080038726916444959777606228261392751136890498736175896734961849682373874778541946466512250310491263003294292023765033007571547234472470339250933313793818692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_814 : Fills 5 5 8 4 0 16 7 :=
  check_sound (decodeTree 16 63 92538806548057143541170380199234811619771851302797678203433100715107242467361293434003601772213171699074867922155455183737633206009776046745049532913930830827238247049293525374588093065155941068183203988153834201835348951620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_815 : Fills 5 9 8 4 0 16 17 :=
  @Fills.splitB 5 4 5 8 0 4 0 0 16 10 7 (box_813) (box_814)

private theorem box_816 : Fills 5 5 8 0 4 20 10 :=
  check_sound (decodeTree 16 63 92559986652826358570380438358815116799766466177680416945247982442179478590752782363298718973260300281078048074615709424546855979931519626445365263792602734361557590100422964836179701892234793676709256542607721050853122646084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_817 : Fills 5 9 8 0 4 20 20 :=
  @Fills.splitB 5 4 5 8 0 0 0 4 20 10 10 (box_813) (box_816)

private theorem box_818 : Fills 10 9 8 4 0 36 37 :=
  @Fills.splitA 5 5 9 8 4 0 0 16 20 17 20 (box_815) (box_817)

private theorem box_819 : Fills 5 9 2 1 0 4 20 :=
  check_sound (decodeTree 16 63 8343836123077519714480500858918803475858299125722329496418801922732843693642541768237843611715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_820 : Fills 5 9 9 2 6 18 19 :=
  @Fills.splitC 5 9 2 7 1 1 0 6 4 14 19 (box_819) (box_551.swap23)

private theorem box_821 : Fills 10 9 9 4 4 37 37 :=
  @Fills.splitA 5 5 9 9 2 2 4 18 19 19 18 (box_820) (box_820.swap23)

private theorem box_822 : Fills 10 9 17 8 4 73 33 :=
  @Fills.splitC 10 9 8 9 4 4 0 4 36 37 33 (box_818) (box_821)

private theorem box_823 : Fills 18 9 17 12 0 131 63 :=
  @Fills.splitA 8 10 9 17 4 8 0 58 73 30 33 (box_812) (box_822)

private theorem box_824 : Fills 4 3 8 2 1 14 3 :=
  check_sound (decodeTree 16 63 43336187673012062979951731595060953682080433086279739348493505701505969811396259168611074588588135508141169571150754914930004036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_825 : Fills 5 3 8 0 3 19 6 :=
  check_sound (decodeTree 8 63 1324053674612064459600969208358846399848987127381090038747703108582841526951113086606171842598625934329273670418638771418660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_826 : Fills 9 3 8 2 1 33 9 :=
  @Fills.splitA 4 5 3 8 2 0 1 14 19 3 6 (box_824) (box_825)

private theorem box_827 : Fills 5 2 8 0 0 20 5 :=
  check_sound (decodeTree 16 63 31842888147187776551964313317965509216906264499101816486254159449928472107548740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_828 : Fills 5 4 8 1 1 19 8 :=
  check_sound (decodeTree 16 63 22696930614099143916760832065103864464189321018924665379051080760127182499197936183876494921213257027290226232227219903815015295453502619845402107243855310626333304641272242007069619760866173612644690678816798582755360803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_829 : Fills 5 6 8 1 1 19 13 :=
  @Fills.splitB 5 2 4 8 0 1 0 1 19 5 8 (box_827) (box_828)

private theorem box_830 : Fills 9 6 8 2 0 33 24 :=
  @Fills.splitA 4 5 6 8 1 1 0 14 19 11 13 (box_533.swap23) (box_829)

private theorem box_831 : Fills 9 9 8 4 1 31 33 :=
  @Fills.splitB 9 3 6 8 2 2 1 0 31 9 24 (box_826) (box_830)

private theorem box_832 : Fills 9 3 4 0 1 17 12 :=
  check_sound (decodeTree 8 63 130630404483571446299995766280180697486670114678740332997359695219329015095287647598843411994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_833 : Fills 9 6 4 2 0 15 23 :=
  @Fills.splitA 4 5 6 4 1 1 0 6 9 11 12 (box_101.swap23) (box_300)

private theorem box_834 : Fills 9 9 4 2 1 15 35 :=
  @Fills.splitB 9 3 6 4 0 2 1 0 15 12 23 (box_832) (box_833)

private theorem box_835 : Fills 5 6 5 1 1 12 12 :=
  check_sound (decodeTree 8 63 200190533243017247037813416229371994628006219820418797111675071514384864327523393024565139581790702538808239009421405371165425986799136102492557331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_836 : Fills 9 6 5 2 0 20 23 :=
  @Fills.splitA 4 5 6 5 1 1 0 8 12 11 12 (box_402) (box_835)

private theorem box_837 : Fills 9 9 5 2 1 20 35 :=
  @Fills.splitB 9 3 6 5 0 2 1 0 20 12 23 (box_629) (box_836)

private theorem box_838 : Fills 9 9 9 4 2 35 33 :=
  @Fills.splitC 9 9 4 5 2 2 1 1 15 20 33 (box_834) (box_837)

private theorem box_839 : Fills 9 9 17 8 3 66 29 :=
  @Fills.splitC 9 9 8 9 4 4 1 2 31 35 29 (box_831) (box_838)

private theorem box_840 : Fills 4 3 8 0 3 12 6 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134300721444901306795900256237839336996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_841 : Fills 9 3 8 0 3 31 12 :=
  @Fills.splitA 4 5 3 8 0 0 3 12 19 6 6 (box_840) (box_825)

private theorem box_842 : Fills 4 6 4 0 1 6 14 :=
  check_sound (decodeTree 8 63 29729633088786463497043795379901927331590629503358159888387348377893373731295251).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_843 : Fills 4 6 4 1 2 4 13 :=
  check_sound (decodeTree 8 63 140394222846497558394357038833693845230425741091890635046777962955258703934310424116075894764657586771).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_844 : Fills 4 6 8 1 3 10 13 :=
  @Fills.splitC 4 6 4 4 0 1 1 2 6 4 13 (box_842) (box_843)

private theorem box_845 : Fills 5 6 8 2 2 18 11 :=
  @Fills.splitC 5 6 4 4 1 1 1 1 9 9 11 (box_300) (box_300)

private theorem box_846 : Fills 9 6 8 3 1 28 24 :=
  @Fills.splitA 4 5 6 8 1 2 1 10 18 13 11 (box_844) (box_845)

private theorem box_847 : Fills 9 9 8 3 4 28 36 :=
  @Fills.splitB 9 3 6 8 0 3 3 1 28 12 24 (box_841) (box_846)

private theorem box_848 : Fills 9 9 17 3 8 66 36 :=
  @Fills.splitC 9 9 8 9 3 0 4 4 28 38 36 (box_847) (box_777.swap23)

private theorem box_849 : Fills 18 9 17 11 0 132 65 :=
  @Fills.splitA 9 9 9 17 8 3 0 66 66 29 36 (box_839) (box_848)

private theorem box_850 : Fills 18 18 17 23 0 120 128 :=
  @Fills.splitB 18 9 9 17 12 11 0 0 120 63 65 (box_823) (box_849)

private theorem box_851 : Fills 18 36 17 46 0 97 256 :=
  @Fills.splitB 18 18 18 17 23 23 0 0 97 128 128 (box_850) (box_850)

private theorem box_852 : Fills 8 8 4 0 1 16 30 :=
  @Fills.splitB 8 4 4 4 0 0 0 1 16 16 14 (box_806) (box_286.swap23)

private theorem box_853 : Fills 8 8 8 0 2 32 30 :=
  @Fills.splitC 8 8 4 4 0 0 1 1 16 16 30 (box_852) (box_852)

private theorem box_854 : Fills 8 4 4 2 0 11 14 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457712953901784668696712669932914452379786485287109766352115963417784540827077426084000913947989447043870496211432949784950655286157071414730416734681919152194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_855 : Fills 8 8 4 4 1 9 26 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 9 14 12 (box_854) (box_83.swap23)

private theorem box_856 : Fills 8 8 8 4 3 24 26 :=
  @Fills.splitC 8 8 4 4 0 4 2 1 15 9 26 (box_284) (box_855)

private theorem box_857 : Fills 8 8 16 4 5 56 26 :=
  @Fills.splitC 8 8 8 8 0 4 2 3 32 24 26 (box_853) (box_856)

private theorem box_858 : Fills 10 8 8 3 0 37 34 :=
  @Fills.splitA 4 6 8 8 2 1 0 14 23 13 21 (box_609) (box_613.swap23)

private theorem box_859 : Fills 10 8 16 5 4 71 32 :=
  @Fills.splitC 10 8 8 8 3 2 0 4 37 34 32 (box_858) (box_540)

private theorem box_860 : Fills 18 8 16 9 0 127 58 :=
  @Fills.splitA 8 10 8 16 4 5 0 56 71 26 32 (box_857) (box_859)

private theorem box_861 : Fills 8 10 8 2 4 28 35 :=
  @Fills.splitB 8 4 6 8 0 2 2 2 28 15 20 (box_284.swap23) (box_41)

private theorem box_862 : Fills 8 4 4 0 0 18 14 :=
  check_sound (decodeTree 16 63 14749254855469480394136753191055495812681248819762180095695849828725395355789069318437585929407231107155692013579543841525545422412787960200662707587949985570209955906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_863 : Fills 8 4 8 2 1 29 12 :=
  @Fills.splitC 8 4 4 4 0 2 0 1 18 11 12 (box_862) (box_83.swap23)

private theorem box_864 : Fills 8 6 8 1 1 30 22 :=
  @Fills.splitC 8 6 2 6 0 1 1 0 7 23 22 (box_277.swap23) (box_175)

private theorem box_865 : Fills 8 10 8 3 2 28 34 :=
  @Fills.splitB 8 4 6 8 2 1 1 1 28 12 22 (box_863) (box_864)

private theorem box_866 : Fills 8 10 16 5 6 56 32 :=
  @Fills.splitC 8 10 8 8 2 3 4 2 28 28 32 (box_861) (box_865)

private theorem box_867 : Fills 10 5 8 2 1 36 21 :=
  @Fills.splitA 4 6 5 8 1 1 1 13 23 9 12 (box_764) (box_450.swap23)

private theorem box_868 : Fills 4 5 8 0 2 16 9 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798062095919401196432247201763756563973022575263038173165686422476881441483504065635074826261474977783093348003840115928934769130547591416453153272279803726509694975976716898372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_869 : Fills 6 5 4 0 0 12 15 :=
  check_sound (decodeTree 16 63 9126274125584292161579488331500389183250888858792294747171605678392986831316350806216080136282998314448368105232269713293861616138503303285823249142333959679794724023190588922986543905297285170).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_870 : Fills 6 5 8 1 1 21 14 :=
  @Fills.splitC 6 5 4 4 0 1 0 1 12 9 14 (box_869) (box_567.swap23)

private theorem box_871 : Fills 10 5 8 1 1 37 23 :=
  @Fills.splitA 4 6 5 8 0 1 1 16 21 9 14 (box_868) (box_870)

private theorem box_872 : Fills 10 10 8 3 2 35 44 :=
  @Fills.splitB 10 5 5 8 2 1 1 1 35 21 23 (box_867) (box_871)

private theorem box_873 : Fills 4 4 8 0 3 13 8 :=
  check_sound (decodeTree 8 63 45560530134277386142178112467634841640731165846146784549106301360217330417442423863903064527511249869996697891628844614711717483144228).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_874 : Fills 10 4 8 1 2 36 17 :=
  @Fills.splitA 4 6 4 8 0 1 2 13 23 8 9 (box_873) (box_612.swap23)

private theorem box_875 : Fills 10 10 8 3 3 34 44 :=
  @Fills.splitB 10 4 6 8 1 2 2 1 34 17 27 (box_874) (box_371.swap23)

private theorem box_876 : Fills 10 10 16 6 5 69 41 :=
  @Fills.splitC 10 10 8 8 3 3 2 3 35 34 41 (box_872) (box_875)

private theorem box_877 : Fills 18 10 16 11 0 125 73 :=
  @Fills.splitA 8 10 10 16 5 6 0 56 69 32 41 (box_866) (box_876)

private theorem box_878 : Fills 18 18 16 20 0 116 131 :=
  @Fills.splitB 18 8 10 16 9 11 0 0 116 58 73 (box_860) (box_877)

private theorem box_879 : Fills 18 8 8 4 0 64 64 :=
  @Fills.splitA 9 9 8 8 2 2 0 32 32 32 32 (box_710) (box_710)

private theorem box_880 : Fills 2 5 8 0 4 8 4 :=
  check_sound (decodeTree 8 63 140360515535522465191838490011678070066886964973699698738331768687519122491932191968568765594297025572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_881 : Fills 7 5 4 1 1 11 16 :=
  check_sound (decodeTree 8 63 1228324565319577923254020511221050540050732193260389935665709736849572063749769677104099536596717270810594241562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_882 : Fills 7 5 8 2 2 22 15 :=
  @Fills.splitC 7 5 4 4 1 1 1 1 11 11 15 (box_881) (box_881)

private theorem box_883 : Fills 9 5 8 2 2 30 19 :=
  @Fills.splitA 2 7 5 8 0 2 2 8 22 4 15 (box_880) (box_882)

private theorem box_884 : Fills 9 2 8 0 0 32 10 :=
  check_sound (decodeTree 16 63 199881048448436359876619683645476283695056610880850581563383513715534500491049849187597867306368345824700541737359705469601240851002277954).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_885 : Fills 9 1 8 0 0 32 5 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_886 : Fills 4 2 8 0 2 12 4 :=
  check_sound (decodeTree 8 63 29729633088786463497043795379901927328759500128236287413648788596007672558019108).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_887 : Fills 5 2 8 1 1 19 3 :=
  check_sound (decodeTree 16 63 45638186500091913495123863713567572722144318245838919402398430807900370608064113787788581141149096508290656558761025998835575484579908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_888 : Fills 9 2 8 1 1 31 7 :=
  @Fills.splitA 4 5 2 8 0 1 1 12 19 4 3 (box_886) (box_887)

private theorem box_889 : Fills 9 3 8 1 1 31 12 :=
  @Fills.splitB 9 1 2 8 0 1 0 1 31 5 7 (box_885) (box_888)

private theorem box_890 : Fills 9 5 8 1 1 31 22 :=
  @Fills.splitB 9 2 3 8 0 1 0 1 31 10 12 (box_884) (box_889)

private theorem box_891 : Fills 9 10 8 3 3 29 41 :=
  @Fills.splitB 9 5 5 8 2 1 2 1 29 19 22 (box_883) (box_890)

private theorem box_892 : Fills 9 4 8 1 1 35 15 :=
  @Fills.splitA 4 5 4 8 0 1 1 16 19 7 8 (box_57.swap23) (box_828)

private theorem box_893 : Fills 4 6 8 1 3 14 10 :=
  @Fills.splitC 4 6 4 4 0 1 1 2 8 6 10 (box_76) (box_784.swap23)

private theorem box_894 : Fills 5 6 4 0 0 12 12 :=
  check_sound (decodeTree 8 63 6252666694508404497646042931137302092925171598842636712126715634034979659164885697709520841275067986196089610168181017595074940968736815414075419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_895 : Fills 5 6 8 1 3 20 11 :=
  @Fills.splitC 5 6 4 4 0 1 0 3 12 8 11 (box_894) (box_316)

private theorem box_896 : Fills 9 6 8 2 2 34 21 :=
  @Fills.splitA 4 5 6 8 1 1 2 14 20 10 11 (box_893) (box_895)

private theorem box_897 : Fills 9 10 8 3 3 33 36 :=
  @Fills.splitB 9 4 6 8 1 2 1 2 33 15 21 (box_892) (box_896)

private theorem box_898 : Fills 18 10 8 6 0 62 77 :=
  @Fills.splitA 9 9 10 8 3 3 0 29 33 41 36 (box_891) (box_897)

private theorem box_899 : Fills 18 18 8 10 0 58 141 :=
  @Fills.splitB 18 8 10 8 4 6 0 0 58 64 77 (box_879) (box_898)

private theorem box_900 : Fills 8 4 4 0 1 13 17 :=
  check_sound (decodeTree 16 63 16213991859371810619661879719588860614439002487636086952928531098611938747233852666971752513774862891912367764803100088337406231891943988709265357413513289401603486377730683527234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_901 : Fills 8 8 4 2 2 11 29 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 11 17 12 (box_900) (box_83.swap23)

private theorem box_902 : Fills 8 8 10 3 4 32 28 :=
  @Fills.splitC 8 8 4 6 2 1 2 2 11 21 28 (box_901) (box_78.swap23)

private theorem box_903 : Fills 5 4 4 0 4 8 7 :=
  check_sound (decodeTree 8 63 140326339612577365979475064845095434699396458791996689465474068284169779423788743982554048676265342482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_904 : Fills 5 8 4 0 4 8 19 :=
  @Fills.splitB 5 4 4 4 0 0 0 4 8 12 7 (box_503.swap23) (box_903)

private theorem box_905 : Fills 5 8 4 2 2 7 16 :=
  check_sound (decodeTree 16 63 22696930614099143916760832065103869121211440124363695304457391608260587478582208582293736721661050758620769638389397493028037892859206382436416777132054721702377672431879216076265744387746882229231356339050264064327946563).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_906 : Fills 10 8 4 2 2 15 35 :=
  @Fills.splitA 5 5 8 4 0 2 2 8 7 19 16 (box_904) (box_905)

private theorem box_907 : Fills 10 8 10 4 3 42 33 :=
  @Fills.splitC 10 8 4 6 2 2 2 1 15 27 33 (box_906) (box_371)

private theorem box_908 : Fills 18 8 10 7 0 74 61 :=
  @Fills.splitA 8 10 8 10 3 4 0 32 42 28 33 (box_902) (box_907)

private theorem box_909 : Fills 9 4 4 0 0 18 18 :=
  check_sound (decodeTree 16 63 1254673611126291954390619695346736970335776011284532079222293906488156605659575440825157211025157013310513512486837399523112363500640603699032993723081456983915604883172984201014786164555996758082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_910 : Fills 9 6 4 1 1 17 22 :=
  @Fills.splitA 4 5 6 4 0 1 1 8 9 10 12 (box_170) (box_300)

private theorem box_911 : Fills 9 10 4 1 1 17 40 :=
  @Fills.splitB 9 4 6 4 0 1 0 1 17 18 22 (box_909) (box_910)

private theorem box_912 : Fills 5 5 6 2 3 13 7 :=
  check_sound (decodeTree 8 63 42391994346311751438979849337957960485505696180871149974257144966534663994629251601755600993129665976218516828611097462924380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_913 : Fills 9 5 6 2 3 21 17 :=
  @Fills.splitA 4 5 5 6 0 2 3 8 13 10 7 (box_717) (box_912)

private theorem box_914 : Fills 9 10 6 4 4 19 37 :=
  @Fills.splitB 9 5 5 6 2 2 1 3 19 20 17 (box_758.swap23) (box_913)

private theorem box_915 : Fills 9 10 10 5 5 36 36 :=
  @Fills.splitC 9 10 4 6 1 4 1 4 17 19 36 (box_911) (box_914)

private theorem box_916 : Fills 5 4 5 2 1 9 7 :=
  check_sound (decodeTree 8 63 8961582205518906753225630858049071194542594565202913291974560363889592465722147598445108220105375495762).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_917 : Fills 9 4 5 3 0 18 12 :=
  @Fills.splitA 4 5 4 5 1 2 0 9 9 5 7 (box_130) (box_916)

private theorem box_918 : Fills 9 10 5 3 1 18 39 :=
  @Fills.splitB 9 4 6 5 3 0 0 1 18 12 27 (box_917) (box_656)

private theorem box_919 : Fills 9 2 5 1 0 18 8 :=
  check_sound (decodeTree 16 63 661066843753581370498998781557464300444797314791472027713930425232635906476748959092630280983420061345921249994764955451458).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_920 : Fills 9 3 5 0 2 19 12 :=
  check_sound (decodeTree 8 63 535432874876388608281853389567839085479946156122559015636851398394222166807140978169355135185428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_921 : Fills 9 5 5 1 2 18 20 :=
  @Fills.splitB 9 2 3 5 1 0 0 2 18 8 12 (box_919) (box_920)

private theorem box_922 : Fills 9 10 5 2 4 17 40 :=
  @Fills.splitB 9 5 5 5 1 1 2 2 17 20 20 (box_921) (box_921)

private theorem box_923 : Fills 9 10 10 5 5 35 37 :=
  @Fills.splitC 9 10 5 5 3 2 1 4 18 17 37 (box_918) (box_922)

private theorem box_924 : Fills 18 10 10 10 0 71 73 :=
  @Fills.splitA 9 9 10 10 5 5 0 36 35 36 37 (box_915) (box_923)

private theorem box_925 : Fills 18 18 10 17 0 64 134 :=
  @Fills.splitB 18 8 10 10 7 10 0 0 64 61 73 (box_908) (box_924)

private theorem box_926 : Fills 18 18 18 27 0 122 124 :=
  @Fills.splitC 18 18 8 10 10 17 0 0 58 64 124 (box_899) (box_925)

private theorem box_927 : Fills 18 18 34 47 0 238 104 :=
  @Fills.splitC 18 18 16 18 20 27 0 0 116 122 104 (box_878) (box_926)

private theorem box_928 : Fills 18 36 34 94 0 191 208 :=
  @Fills.splitB 18 18 18 34 47 47 0 0 191 104 104 (box_927) (box_927)

private theorem box_929 : Fills 18 36 51 140 0 288 162 :=
  @Fills.splitC 18 36 17 34 46 94 0 0 97 191 162 (box_851) (box_928)

private theorem box_930 : Fills 18 54 51 210 0 218 243 :=
  @Fills.splitB 18 18 36 51 70 140 0 0 218 81 162 (box_803) (box_929)

private theorem box_931 : Fills 2 13 2 0 0 2 13 :=
  check_sound (decodeTree 8 63 1650326158438444818843496347848005375482472982251537508695138355).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_932 : Fills 2 6 11 0 6 9 6 :=
  check_sound (decodeTree 8 63 14785286682049894425766085851421480860145761667033621095392124737030085021324896346327776155996059727999594916755858581255084446597171267942342242192180373068127520300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_933 : Fills 2 7 3 0 0 3 7 :=
  check_sound (decodeTree 8 63 91611810745721268582255295207448494840251559963).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_934 : Fills 2 7 8 0 7 6 7 :=
  check_sound (decodeTree 8 63 173800209859554179201572500897520848405539264463760466025002593365983667701334656671082579627157547892223773733657813149333430292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_935 : Fills 2 7 11 0 7 9 7 :=
  @Fills.splitC 2 7 3 8 0 0 0 7 3 6 7 (box_933) (box_934)

private theorem box_936 : Fills 2 13 11 0 13 9 13 :=
  @Fills.splitB 2 6 7 11 0 0 6 7 9 6 7 (box_932) (box_935)

private theorem box_937 : Fills 2 13 13 0 13 11 13 :=
  @Fills.splitC 2 13 2 11 0 0 0 13 2 9 13 (box_931) (box_936)

private theorem box_938 : Fills 6 6 5 1 1 14 15 :=
  check_sound (decodeTree 16 63 4563763618704842851629616019002552412145289774257957190866322181278590701242137263305494861160990907200452462730361531215036134191131532288165745116955677867696052572297409204228924594924879923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_939 : Fills 12 6 5 2 0 28 30 :=
  @Fills.splitA 6 6 6 5 1 1 0 14 14 15 15 (box_938) (box_938)

private theorem box_940 : Fills 12 7 5 2 0 28 36 :=
  @Fills.splitA 6 6 7 5 1 1 0 14 14 18 18 (box_568) (box_568)

private theorem box_941 : Fills 12 13 5 4 0 26 66 :=
  @Fills.splitB 12 6 7 5 2 2 0 0 26 30 36 (box_939) (box_940)

private theorem box_942 : Fills 6 6 8 2 0 22 15 :=
  @Fills.splitC 6 6 4 4 1 1 0 0 11 11 15 (box_368.swap23) (box_368.swap23)

private theorem box_943 : Fills 12 6 8 2 0 44 33 :=
  @Fills.splitA 6 6 6 8 0 2 0 22 22 18 15 (box_534.swap23) (box_942)

private theorem box_944 : Fills 6 4 4 1 2 11 7 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751227396729746654367273735231993731984038839834956430237332670455930949737434981970).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_945 : Fills 6 7 4 1 2 11 16 :=
  @Fills.splitB 6 3 4 4 0 1 0 2 11 9 7 (box_525) (box_944)

private theorem box_946 : Fills 6 7 4 4 0 8 13 :=
  check_sound (decodeTree 8 63 84409820777334301562073199066338212825860472675666825941710049633787789866446295301920368018038766587412163620264813088923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_947 : Fills 6 7 8 5 2 19 12 :=
  @Fills.splitC 6 7 4 4 1 4 2 0 11 8 12 (box_945) (box_946)

private theorem box_948 : Fills 6 7 4 0 2 12 18 :=
  @Fills.splitB 6 3 4 4 0 0 0 2 12 9 9 (box_525) (box_385.swap23)

private theorem box_949 : Fills 6 7 4 2 3 8 16 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409815938292607388566688750939643978657012859052179408152921765026230406602737979617014363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_950 : Fills 6 7 8 2 5 20 16 :=
  @Fills.splitC 6 7 4 4 0 2 2 3 12 8 16 (box_948) (box_949)

private theorem box_951 : Fills 12 7 8 7 0 39 28 :=
  @Fills.splitA 6 6 7 8 5 2 0 19 20 12 16 (box_947) (box_950)

private theorem box_952 : Fills 12 13 8 9 0 37 61 :=
  @Fills.splitB 12 6 7 8 2 7 0 0 37 33 28 (box_943) (box_951)

private theorem box_953 : Fills 12 13 13 13 0 63 57 :=
  @Fills.splitC 12 13 5 8 4 9 0 0 26 37 57 (box_941) (box_952)

private theorem box_954 : Fills 14 13 13 13 0 74 70 :=
  @Fills.splitA 2 12 13 13 0 13 0 11 63 13 57 (box_937) (box_953)

private theorem box_955 : Fills 16 13 13 13 0 85 83 :=
  @Fills.splitA 2 14 13 13 0 13 0 11 74 13 70 (box_937) (box_954)

private theorem box_956 : Fills 18 13 13 13 0 96 96 :=
  @Fills.splitA 2 16 13 13 0 13 0 11 85 13 83 (box_937) (box_955)

private theorem box_957 : Fills 18 13 26 26 0 192 83 :=
  @Fills.splitC 18 13 13 13 13 13 0 0 96 96 83 (box_956) (box_956)

private theorem box_958 : Fills 18 14 12 13 0 87 105 :=
  @Fills.splitA 8 10 14 12 6 7 0 38 49 47 58 (box_208) (box_366)

private theorem box_959 : Fills 9 8 4 1 1 17 31 :=
  @Fills.splitA 4 5 8 4 0 1 1 8 9 14 17 (box_380) (box_707)

private theorem box_960 : Fills 9 14 4 1 1 17 58 :=
  @Fills.splitB 9 6 8 4 0 1 0 1 17 27 31 (box_775) (box_959)

private theorem box_961 : Fills 5 7 4 1 3 9 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828906319232942389513694641327371595880006761645722915867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_962 : Fills 9 7 4 1 3 13 29 :=
  @Fills.splitA 4 5 7 4 0 1 3 4 9 17 12 (box_126) (box_961)

private theorem box_963 : Fills 9 7 6 0 1 27 30 :=
  @Fills.splitB 9 3 4 6 0 0 1 0 27 12 18 (box_655.swap23) (box_775.swap23)

private theorem box_964 : Fills 9 7 10 1 4 40 29 :=
  @Fills.splitC 9 7 4 6 1 0 3 1 13 27 29 (box_962) (box_963)

private theorem box_965 : Fills 9 7 3 0 2 12 29 :=
  check_sound (decodeTree 16 63 272021495144433426048184210664319189242359373860835827581887185583397265637113820001800241735360404930756262860282748182167929608976291200075896693643485788933817487692884083484233838642).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_966 : Fills 4 7 4 2 0 6 11 :=
  check_sound (decodeTree 8 63 3130895790642300385179247451251463962874882578468506128882241913014759544063918759556908786057465497123340841882879570952860438643535683133267995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_967 : Fills 4 7 7 3 2 10 10 :=
  @Fills.splitC 4 7 3 4 1 2 2 0 4 6 10 (box_30) (box_966)

private theorem box_968 : Fills 9 7 7 5 0 24 24 :=
  @Fills.splitA 4 5 7 7 3 2 0 10 14 10 14 (box_967) (box_230)

private theorem box_969 : Fills 9 7 10 5 2 36 24 :=
  @Fills.splitC 9 7 3 7 0 5 2 0 12 24 24 (box_965) (box_968)

private theorem box_970 : Fills 9 14 10 6 6 35 53 :=
  @Fills.splitB 9 7 7 10 1 5 4 2 35 29 24 (box_964) (box_969)

private theorem box_971 : Fills 9 14 14 7 7 52 52 :=
  @Fills.splitC 9 14 4 10 1 6 1 6 17 35 52 (box_960) (box_970)

private theorem box_972 : Fills 18 14 14 14 0 104 104 :=
  @Fills.splitA 9 9 14 14 7 7 0 52 52 52 52 (box_971) (box_971)

private theorem box_973 : Fills 18 14 26 27 0 191 91 :=
  @Fills.splitC 18 14 12 14 13 14 0 0 87 104 91 (box_958) (box_972)

private theorem box_974 : Fills 18 27 26 53 0 165 174 :=
  @Fills.splitB 18 13 14 26 26 27 0 0 165 83 91 (box_957) (box_973)

private theorem box_975 : Fills 6 6 6 0 3 15 18 :=
  check_sound (decodeTree 16 63 272025643646922491077161203021561745722335668450323559776950208816067937099349704723582377690577806885178716474666867212517140990444752704326967343470051955387328504987576369598495662132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_976 : Fills 12 6 6 3 0 31 30 :=
  @Fills.splitA 6 6 6 6 3 0 0 16 15 12 18 (box_593) (box_975)

private theorem box_977 : Fills 6 7 6 2 3 14 17 :=
  check_sound (decodeTree 16 63 92559986351111144098513875159156458284838507134990140412575877506831563985878158654401588171115452476885361789778360682569477734321604796970373016169850295211145682314659968404502304113284383277202921218234784187313266692147).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_978 : Fills 6 4 6 3 1 15 6 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324535466026435364804470414261215798058702173586488276413144201509559198652055969406360209550616784430460387924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_979 : Fills 6 7 6 3 2 15 14 :=
  @Fills.splitB 6 3 4 6 0 3 1 1 15 8 6 (box_173) (box_978)

private theorem box_980 : Fills 12 7 6 5 0 29 31 :=
  @Fills.splitA 6 6 7 6 2 3 0 14 15 17 14 (box_977) (box_979)

private theorem box_981 : Fills 12 13 6 8 0 26 61 :=
  @Fills.splitB 12 6 7 6 3 5 0 0 26 30 31 (box_976) (box_980)

private theorem box_982 : Fills 7 5 3 1 0 10 14 :=
  check_sound (decodeTree 8 63 1900922558153923510499519868357374259176813306561029438567292582926964489787655250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_983 : Fills 7 5 4 2 0 12 13 :=
  check_sound (decodeTree 16 63 1017765568476308285865276169200075634873906924262615606163393814151233904457555244541844343855691174476930982669382232763321737485877950893100164365935351934510384831294351094066).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_984 : Fills 7 5 7 3 0 22 12 :=
  @Fills.splitC 7 5 3 4 1 2 0 0 10 12 12 (box_982) (box_983)

private theorem box_985 : Fills 12 5 7 3 0 40 22 :=
  @Fills.splitA 5 7 5 7 0 3 0 18 22 10 12 (box_178.swap23) (box_984)

private theorem box_986 : Fills 6 8 7 2 0 18 22 :=
  @Fills.splitB 6 4 4 7 1 1 0 0 18 11 11 (box_527.swap23) (box_527.swap23)

private theorem box_987 : Fills 6 4 7 0 1 23 10 :=
  check_sound (decodeTree 16 63 9126274125584277974274831629911631145021728968543601452388800755867138186761165031998167445572370821318562554915788188864498157082966590389115056738026386170746646207807573467287972668393459764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_988 : Fills 6 8 7 0 2 23 20 :=
  @Fills.splitB 6 4 4 7 0 0 1 1 23 10 10 (box_987) (box_987)

private theorem box_989 : Fills 12 8 7 2 0 41 42 :=
  @Fills.splitA 6 6 8 7 2 0 0 18 23 22 20 (box_986) (box_988)

private theorem box_990 : Fills 12 13 7 5 0 38 64 :=
  @Fills.splitB 12 5 8 7 3 2 0 0 38 22 42 (box_985) (box_989)

private theorem box_991 : Fills 12 13 13 13 0 64 56 :=
  @Fills.splitC 12 13 6 7 8 5 0 0 26 38 56 (box_981) (box_990)

private theorem box_992 : Fills 14 13 13 13 0 75 69 :=
  @Fills.splitA 2 12 13 13 0 13 0 11 64 13 56 (box_937) (box_991)

private theorem box_993 : Fills 16 13 13 13 0 86 82 :=
  @Fills.splitA 2 14 13 13 0 13 0 11 75 13 69 (box_937) (box_992)

private theorem box_994 : Fills 18 13 13 13 0 97 95 :=
  @Fills.splitA 2 16 13 13 0 13 0 11 86 13 82 (box_937) (box_993)

private theorem box_995 : Fills 8 7 3 0 1 11 28 :=
  check_sound (decodeTree 16 63 247391064974275570645377075683903467254469227498781833099501788668397165911448957579443795927556572559350191027842514422428444836384534297081622880839690223704189392471797810).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_996 : Fills 4 7 4 0 2 4 19 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579001512438869400755320031519787025005100158902210694386309713148351539981769183409249496416201301617144272029272944647071684384266633836751866903285046689906884659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_997 : Fills 4 7 4 1 1 9 8 :=
  check_sound (decodeTree 8 63 7791547797833205419548999944148642995107949043950176387710370519501378246491997843547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_998 : Fills 8 7 4 1 1 13 27 :=
  @Fills.splitA 4 4 7 4 0 1 1 4 9 19 8 (box_996) (box_997)

private theorem box_999 : Fills 8 7 7 1 2 24 27 :=
  @Fills.splitC 8 7 3 4 0 1 1 1 11 13 27 (box_995) (box_998)

private theorem box_1000 : Fills 8 7 13 2 3 45 26 :=
  @Fills.splitC 8 7 6 7 1 1 1 2 21 24 26 (box_98.swap23) (box_999)

private theorem box_1001 : Fills 4 7 6 0 3 8 17 :=
  check_sound (decodeTree 8 63 3130895791045468740061956569905176991236914984659793557326298183986655488916336733485236308307304823951984346786503241568758926478905617157092379).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1002 : Fills 4 7 6 1 2 13 9 :=
  check_sound (decodeTree 8 63 11940512256622823314240962232552658046426367371163464035383331321821563999472005219581435605410996667046546631864382933835883469310842778203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1003 : Fills 8 7 6 1 2 21 26 :=
  @Fills.splitA 4 4 7 6 0 1 2 8 13 17 9 (box_1001) (box_1002)

private theorem box_1004 : Fills 8 7 13 3 4 44 24 :=
  @Fills.splitC 8 7 6 7 1 2 2 2 21 23 24 (box_1003) (box_36.swap23)

private theorem box_1005 : Fills 8 14 13 5 7 42 50 :=
  @Fills.splitB 8 7 7 13 2 3 3 4 42 26 24 (box_1000) (box_1004)

private theorem box_1006 : Fills 6 7 5 2 1 11 19 :=
  check_sound (decodeTree 16 63 4149583847530204043063247854455715869126004772952789036541345464350407291874833946990211162661324400620221690937701688962954974574041342609206563311048298166291871938175866977718323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1007 : Fills 10 7 5 3 0 20 30 :=
  @Fills.splitA 4 6 7 5 1 2 0 9 11 11 19 (box_131) (box_1006)

private theorem box_1008 : Fills 4 7 8 0 2 16 13 :=
  @Fills.splitC 4 7 4 4 0 0 1 1 8 8 13 (box_31) (box_31)

private theorem box_1009 : Fills 10 7 8 2 0 38 31 :=
  @Fills.splitA 4 6 7 8 0 2 0 16 22 13 18 (box_1008) (box_986.swap23)

private theorem box_1010 : Fills 10 7 13 5 0 58 28 :=
  @Fills.splitC 10 7 5 8 3 2 0 0 20 38 28 (box_1007) (box_1009)

private theorem box_1011 : Fills 10 7 2 1 0 9 30 :=
  check_sound (decodeTree 16 63 56261510335176577683978646798083363289517823502888913486202434396362061896337438858925684918267662023294051859682224294227563214826505058166028868997202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1012 : Fills 10 7 7 1 2 34 30 :=
  @Fills.splitC 10 7 2 5 1 0 0 2 9 25 30 (box_1011) (box_581)

private theorem box_1013 : Fills 10 7 13 2 5 61 29 :=
  @Fills.splitC 10 7 6 7 1 1 3 2 27 34 29 (box_318.swap23) (box_1012)

private theorem box_1014 : Fills 10 14 13 7 5 56 57 :=
  @Fills.splitB 10 7 7 13 5 2 0 5 56 28 29 (box_1010) (box_1013)

private theorem box_1015 : Fills 18 14 13 12 0 98 107 :=
  @Fills.splitA 8 10 14 13 5 7 0 42 56 50 57 (box_1005) (box_1014)

private theorem box_1016 : Fills 18 27 13 25 0 85 202 :=
  @Fills.splitB 18 13 14 13 13 12 0 0 85 95 107 (box_994) (box_1015)

private theorem box_1017 : Fills 4 4 7 1 3 13 5 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990632267054752710974757758910426523221820085443266675347716789328896232942865719289975648460789147509117801052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1018 : Fills 4 8 7 1 3 13 13 :=
  @Fills.splitB 4 4 4 7 0 1 0 3 13 8 5 (box_135.swap23) (box_1017)

private theorem box_1019 : Fills 5 8 7 0 4 15 20 :=
  @Fills.splitB 5 4 4 7 0 0 2 2 15 10 10 (box_72.swap23) (box_72.swap23)

private theorem box_1020 : Fills 9 8 7 1 3 28 33 :=
  @Fills.splitA 4 5 8 7 1 0 3 13 15 13 20 (box_1018) (box_1019)

private theorem box_1021 : Fills 9 13 7 4 4 25 50 :=
  @Fills.splitB 9 5 8 7 3 1 1 3 25 17 33 (box_677.swap23) (box_1020)

private theorem box_1022 : Fills 9 13 14 8 8 50 46 :=
  @Fills.splitC 9 13 7 7 4 4 4 4 25 25 46 (box_1021) (box_1021)

private theorem box_1023 : Fills 18 13 14 16 0 100 92 :=
  @Fills.splitA 9 9 13 14 8 8 0 50 50 46 46 (box_1022) (box_1022)

private theorem box_1024 : Fills 6 8 6 1 3 15 22 :=
  @Fills.splitB 6 3 5 6 0 1 1 2 15 9 13 (box_7) (box_377.swap23)

private theorem box_1025 : Fills 6 14 6 1 5 15 40 :=
  @Fills.splitB 6 6 8 6 0 1 2 3 15 18 22 (box_559.swap23) (box_1024)

private theorem box_1026 : Fills 6 6 4 0 2 10 18 :=
  check_sound (decodeTree 16 63 14745656548611805249089845732475309314394978357537040164292229067677107867792584692745514900808113990569260616887738686033992498729473740164534506124743451719768805427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1027 : Fills 6 6 8 0 3 21 18 :=
  @Fills.splitC 6 6 4 4 0 0 2 1 10 11 18 (box_1026) (box_13.swap23)

private theorem box_1028 : Fills 6 8 4 1 0 11 22 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589273553557864487903647005070223147320778957394004499110687421788335121898754541063711421338240155715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1029 : Fills 6 8 8 2 4 19 21 :=
  @Fills.splitC 6 8 4 4 1 1 0 4 11 8 21 (box_1028) (box_387)

private theorem box_1030 : Fills 6 14 8 2 7 19 39 :=
  @Fills.splitB 6 6 8 8 0 2 3 4 19 18 21 (box_1027) (box_1029)

private theorem box_1031 : Fills 6 14 14 3 12 34 38 :=
  @Fills.splitC 6 14 6 8 1 2 5 7 15 19 38 (box_1025) (box_1030)

private theorem box_1032 : Fills 12 7 7 3 1 36 36 :=
  @Fills.splitA 4 8 7 7 1 2 1 12 24 12 24 (box_32) (box_69)

private theorem box_1033 : Fills 12 14 7 6 2 33 72 :=
  @Fills.splitB 12 7 7 7 3 3 1 1 33 36 36 (box_1032) (box_1032)

private theorem box_1034 : Fills 6 7 3 1 1 7 19 :=
  check_sound (decodeTree 16 63 43336185251451117649027686615390190778693027007328094292463331011183772043651953789695575908748466795295619112118760926605742131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1035 : Fills 6 7 7 2 1 18 18 :=
  @Fills.splitC 6 7 3 4 1 1 1 0 7 11 18 (box_1034) (box_527)

private theorem box_1036 : Fills 6 7 3 0 2 8 20 :=
  check_sound (decodeTree 16 63 31842886387244439794773028989041786070441927233063236742472899552788840100401203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1037 : Fills 6 7 7 1 2 19 19 :=
  @Fills.splitC 6 7 3 4 0 1 2 0 8 11 19 (box_1036) (box_527)

private theorem box_1038 : Fills 12 7 7 3 0 37 37 :=
  @Fills.splitA 6 6 7 7 2 1 0 18 19 18 19 (box_1035) (box_1037)

private theorem box_1039 : Fills 5 7 3 0 0 9 14 :=
  check_sound (decodeTree 8 63 5050863932120080713510870373383603738575348860796845370042020359165911547881317454349744165712230885865650684724600859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1040 : Fills 5 7 4 3 1 7 11 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828905991856419473854955146566716505605507564875205394587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1041 : Fills 5 7 7 3 1 16 11 :=
  @Fills.splitC 5 7 3 4 0 3 0 1 9 7 11 (box_1039) (box_1040)

private theorem box_1042 : Fills 7 4 3 0 2 7 14 :=
  check_sound (decodeTree 8 63 29729732321230981705622632142832498239558127116170553100716634233241331514861082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1043 : Fills 7 4 4 0 0 14 14 :=
  check_sound (decodeTree 8 63 140394222846752187891399312738097628567698247741573684389653065215920893188882712930441236882039401498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1044 : Fills 7 4 7 0 2 21 14 :=
  @Fills.splitC 7 4 3 4 0 0 2 0 7 14 14 (box_1042) (box_1043)

private theorem box_1045 : Fills 7 7 7 0 4 21 24 :=
  @Fills.splitB 7 3 4 7 0 0 2 2 21 10 14 (box_633.swap23) (box_1044)

private theorem box_1046 : Fills 12 7 7 3 1 37 35 :=
  @Fills.splitA 5 7 7 7 3 0 1 16 21 11 24 (box_1041) (box_1045)

private theorem box_1047 : Fills 12 14 7 6 1 34 72 :=
  @Fills.splitB 12 7 7 7 3 3 0 1 34 37 35 (box_1038) (box_1046)

private theorem box_1048 : Fills 12 14 14 12 3 67 66 :=
  @Fills.splitC 12 14 7 7 6 6 2 1 33 34 66 (box_1033) (box_1047)

private theorem box_1049 : Fills 18 14 14 15 0 101 104 :=
  @Fills.splitA 6 12 14 14 3 12 0 34 67 38 66 (box_1031) (box_1048)

private theorem box_1050 : Fills 18 27 14 31 0 85 196 :=
  @Fills.splitB 18 13 14 14 16 15 0 0 85 92 104 (box_1023) (box_1049)

private theorem box_1051 : Fills 18 27 27 56 0 170 171 :=
  @Fills.splitC 18 27 13 14 25 31 0 0 85 85 171 (box_1016) (box_1050)

private theorem box_1052 : Fills 18 27 53 109 0 335 118 :=
  @Fills.splitC 18 27 26 27 53 56 0 0 165 170 118 (box_974) (box_1051)

private theorem box_1053 : Fills 4 4 4 0 0 8 8 :=
  check_sound (decodeTree 8 63 29729633088840383390378096659491261336632794191053017789120665732659111816445972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1054 : Fills 9 4 4 0 0 20 16 :=
  @Fills.splitA 4 5 4 4 0 0 0 8 12 8 8 (box_1053) (box_503)

private theorem box_1055 : Fills 4 4 5 2 2 5 6 :=
  check_sound (decodeTree 8 63 260605169320422222217962700051055889561442225884032715891191512586612178936644310831575572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1056 : Fills 5 4 5 2 2 9 6 :=
  check_sound (decodeTree 8 63 130630418102166759611225159873375112660206867976460727149357912528757951739663907424918123092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1057 : Fills 9 4 5 4 0 14 12 :=
  @Fills.splitA 4 5 4 5 2 2 0 5 9 6 6 (box_1055) (box_1056)

private theorem box_1058 : Fills 9 4 9 4 0 34 12 :=
  @Fills.splitC 9 4 4 5 0 4 0 0 20 14 12 (box_1054) (box_1057)

private theorem box_1059 : Fills 9 13 9 4 4 34 51 :=
  @Fills.splitB 9 4 9 9 4 0 0 4 34 12 39 (box_1058) (box_777.swap23)

private theorem box_1060 : Fills 18 13 9 8 0 68 102 :=
  @Fills.splitA 9 9 13 9 4 4 0 34 34 51 51 (box_1059) (box_1059)

private theorem box_1061 : Fills 9 4 4 1 1 16 14 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817552551798575952829854520473576491893375138996800559985815712925406192916599038155655365851247764633159103255194484190044847650).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1062 : Fills 9 4 9 4 1 34 11 :=
  @Fills.splitC 9 4 4 5 1 3 1 0 16 18 11 (box_1061) (box_917)

private theorem box_1063 : Fills 4 10 4 0 2 8 18 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798062095919401196432247201763756563973022575263038173165686422476881441483504065635074826261474977783093348003840115928934769130547591416453153272279803726509694975976716963923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1064 : Fills 9 10 4 0 2 17 43 :=
  @Fills.splitA 4 5 10 4 0 0 2 8 9 18 25 (box_1063) (box_726)

private theorem box_1065 : Fills 4 4 5 0 2 8 8 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593751056203952236013814395412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1066 : Fills 5 4 5 1 1 12 7 :=
  check_sound (decodeTree 8 63 8976853977785801908296091778376281760254464936855821947876391083666143712701992173569623642098610298900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1067 : Fills 9 4 5 1 1 20 15 :=
  @Fills.splitA 4 5 4 5 0 1 1 8 12 8 7 (box_1065) (box_1066)

private theorem box_1068 : Fills 9 10 5 1 2 20 42 :=
  @Fills.splitB 9 4 6 5 1 0 1 1 20 15 27 (box_1067) (box_656)

private theorem box_1069 : Fills 9 10 9 1 4 37 42 :=
  @Fills.splitC 9 10 4 5 0 1 2 2 17 20 42 (box_1064) (box_1068)

private theorem box_1070 : Fills 9 14 9 5 5 33 53 :=
  @Fills.splitB 9 4 10 9 4 1 1 4 33 11 42 (box_1062) (box_1069)

private theorem box_1071 : Fills 18 14 9 10 0 66 106 :=
  @Fills.splitA 9 9 14 9 5 5 0 33 33 53 53 (box_1070) (box_1070)

private theorem box_1072 : Fills 18 27 9 18 0 58 208 :=
  @Fills.splitB 18 13 14 9 8 10 0 0 58 102 106 (box_1060) (box_1071)

private theorem box_1073 : Fills 4 6 4 0 4 6 11 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469080017627723808011211513931489040174563859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1074 : Fills 9 6 4 1 3 14 22 :=
  @Fills.splitA 4 5 6 4 0 1 3 6 8 11 11 (box_1073) (box_316)

private theorem box_1075 : Fills 2 7 4 1 0 3 6 :=
  check_sound (decodeTree 8 63 432623100477687678590899488433956145911560764617225204491894406131739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1076 : Fills 7 7 2 0 0 6 28 :=
  check_sound (decodeTree 16 63 2366893100231952783935717620233229176004848847982653079919678856383159161342727778376105529444567424195887155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1077 : Fills 7 7 2 0 1 5 28 :=
  check_sound (decodeTree 16 63 666221180264401287329868576143361325627513184647960959074105875391442714355113969057657152044695810800432857404538538823731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1078 : Fills 7 7 4 0 1 11 28 :=
  @Fills.splitC 7 7 2 2 0 0 0 1 6 5 28 (box_1076) (box_1077)

private theorem box_1079 : Fills 9 7 4 1 0 14 34 :=
  @Fills.splitA 2 7 7 4 1 0 0 3 11 6 28 (box_1075) (box_1078)

private theorem box_1080 : Fills 9 13 4 2 3 13 56 :=
  @Fills.splitB 9 6 7 4 1 1 3 0 13 22 34 (box_1074) (box_1079)

private theorem box_1081 : Fills 9 6 4 0 2 17 24 :=
  @Fills.splitA 4 5 6 4 0 0 2 8 9 10 14 (box_170) (box_195)

private theorem box_1082 : Fills 4 7 4 1 2 5 14 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919971053277710771643169017188255590379819414736134006209824079377229290168849443290853560923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1083 : Fills 5 7 4 2 1 9 11 :=
  check_sound (decodeTree 8 63 27391836932604201927119742524595978817904883934688970521065207360218002894404458930531117317723340324932332166868552253352882105321471338021817828000747611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1084 : Fills 9 7 4 3 0 14 25 :=
  @Fills.splitA 4 5 7 4 1 2 0 5 9 14 11 (box_1082) (box_1083)

private theorem box_1085 : Fills 9 13 4 3 2 14 49 :=
  @Fills.splitB 9 6 7 4 0 3 2 0 14 24 25 (box_1081) (box_1084)

private theorem box_1086 : Fills 18 13 4 5 0 27 105 :=
  @Fills.splitA 9 9 13 4 2 3 0 13 14 56 49 (box_1080) (box_1085)

private theorem box_1087 : Fills 18 13 18 16 0 136 94 :=
  @Fills.splitC 18 13 9 9 8 8 0 0 68 68 94 (box_1060) (box_1060)

private theorem box_1088 : Fills 18 13 22 21 0 163 89 :=
  @Fills.splitC 18 13 4 18 5 16 0 0 27 136 89 (box_1086) (box_1087)

private theorem box_1089 : Fills 4 7 3 0 3 3 17 :=
  check_sound (decodeTree 16 63 788040170899314789390487153823442430169971114378473492570841613981868845745703410585025797535541148494415309616775219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1090 : Fills 5 7 3 1 2 7 11 :=
  check_sound (decodeTree 8 63 7791547797819098196096447200132690209822488857029008523594783785381592515343456751707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1091 : Fills 9 7 3 1 2 10 28 :=
  @Fills.splitA 4 5 7 3 0 1 2 3 7 17 11 (box_1089) (box_1090)

private theorem box_1092 : Fills 9 7 11 2 5 43 27 :=
  @Fills.splitC 9 7 3 8 1 1 2 3 10 33 27 (box_1091) (box_1020.swap23)

private theorem box_1093 : Fills 3 7 6 0 3 9 9 :=
  check_sound (decodeTree 8 63 32353952361700676869850886825903737850540447339491918599995105488025115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1094 : Fills 9 7 6 2 1 23 28 :=
  @Fills.splitA 3 6 7 6 0 2 1 9 14 9 19 (box_1093) (box_9)

private theorem box_1095 : Fills 9 7 11 3 3 42 27 :=
  @Fills.splitC 9 7 5 6 1 2 2 1 19 23 27 (box_627) (box_1094)

private theorem box_1096 : Fills 9 14 11 5 8 40 54 :=
  @Fills.splitB 9 7 7 11 2 3 5 3 40 27 27 (box_1092) (box_1095)

private theorem box_1097 : Fills 4 6 5 0 0 10 12 :=
  check_sound (decodeTree 8 63 3130906238574119373240790389538534136419036135928995880193327665531193001928824853455932099069640954832492099343716463709330200833953805814620187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1098 : Fills 5 6 5 0 0 15 12 :=
  check_sound (decodeTree 8 63 29527383626701825964903160369301089794466343682535479617058048212199789177520216781494637978739641783095771884372457513057104050649734594885257840458214444863370977307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1099 : Fills 9 6 5 0 0 25 24 :=
  @Fills.splitA 4 5 6 5 0 0 0 10 15 12 12 (box_1097) (box_1098)

private theorem box_1100 : Fills 4 6 6 0 6 8 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 3 4 4 12 (box_112) (box_112)

private theorem box_1101 : Fills 5 6 6 3 3 11 9 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708985809482628099354614424982420097716762579038976111408979037936262231159070876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1102 : Fills 9 6 6 3 3 19 21 :=
  @Fills.splitA 4 5 6 6 0 3 3 8 11 12 9 (box_1100) (box_1101)

private theorem box_1103 : Fills 9 6 11 3 3 44 21 :=
  @Fills.splitC 9 6 5 6 0 3 0 3 25 19 21 (box_1099) (box_1102)

private theorem box_1104 : Fills 4 8 3 1 2 3 17 :=
  check_sound (decodeTree 16 63 39709876791501121957890304580926782657066191029892407595408793747632920299439668096036523433445986406589564576079939).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1105 : Fills 5 8 3 2 1 6 13 :=
  check_sound (decodeTree 8 63 34243980322975234926357346831798655112693400374894395183896307089234480554670689602663656240795739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1106 : Fills 9 8 3 3 0 9 30 :=
  @Fills.splitA 4 5 8 3 1 2 0 3 6 17 13 (box_1104) (box_1105)

private theorem box_1107 : Fills 9 8 8 2 2 33 31 :=
  @Fills.splitA 4 5 8 8 0 2 2 15 18 15 16 (box_61) (box_709)

private theorem box_1108 : Fills 9 8 11 5 2 42 28 :=
  @Fills.splitC 9 8 3 8 3 2 0 2 9 33 28 (box_1106) (box_1107)

private theorem box_1109 : Fills 9 14 11 8 5 39 49 :=
  @Fills.splitB 9 6 8 11 3 5 3 2 39 21 28 (box_1103) (box_1108)

private theorem box_1110 : Fills 18 14 11 13 0 79 103 :=
  @Fills.splitA 9 9 14 11 5 8 0 40 39 54 49 (box_1096) (box_1109)

private theorem box_1111 : Fills 18 14 22 26 0 158 90 :=
  @Fills.splitC 18 14 11 11 13 13 0 0 79 79 90 (box_1110) (box_1110)

private theorem box_1112 : Fills 18 27 22 47 0 137 179 :=
  @Fills.splitB 18 13 14 22 21 26 0 0 137 89 90 (box_1088) (box_1111)

private theorem box_1113 : Fills 18 27 44 94 0 274 132 :=
  @Fills.splitC 18 27 22 22 47 47 0 0 137 137 132 (box_1112) (box_1112)

private theorem box_1114 : Fills 18 27 53 112 0 332 114 :=
  @Fills.splitC 18 27 9 44 18 94 0 0 58 274 114 (box_1072) (box_1113)

private theorem box_1115 : Fills 18 54 53 221 0 223 232 :=
  @Fills.splitB 18 27 27 53 109 112 0 0 223 118 114 (box_1052) (box_1114)

private theorem box_1116 : Fills 18 54 104 431 0 441 22 :=
  @Fills.splitC 18 54 51 53 210 221 0 0 218 223 22 (box_930) (box_1115)

private theorem box_1117 : Fills 18 13 12 14 0 86 93 :=
  @Fills.splitA 8 10 13 12 6 8 0 38 48 42 51 (box_204) (box_478)

private theorem box_1118 : Fills 18 27 12 27 0 73 198 :=
  @Fills.splitB 18 13 14 12 14 13 0 0 73 93 105 (box_1117) (box_958)

private theorem box_1119 : Fills 18 28 12 26 0 74 210 :=
  @Fills.splitB 18 14 14 12 13 13 0 0 74 105 105 (box_958) (box_958)

private theorem box_1120 : Fills 18 55 12 53 0 47 408 :=
  @Fills.splitB 18 27 28 12 27 26 0 0 47 198 210 (box_1118) (box_1119)

private theorem box_1121 : Fills 9 3 5 1 1 17 12 :=
  check_sound (decodeTree 8 63 45538500772496014771532451918887635987744235569274259299461702684221367007707895113538711717035287226703340994181010514142635166948962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1122 : Fills 9 3 6 0 2 22 13 :=
  check_sound (decodeTree 16 63 661218108353622053314783569452337563950228017524980873103805177688635407141897237559005830364869322363487671289128488886322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1123 : Fills 9 3 11 1 3 39 12 :=
  @Fills.splitC 9 3 5 6 1 0 1 2 17 22 12 (box_1121) (box_1122)

private theorem box_1124 : Fills 9 3 5 0 0 25 12 :=
  check_sound (decodeTree 16 63 2568817796953901087149315300856292927582170216896285627574492543756985863970407646267897989109793426570326502222733448639507932534173543258188007956931374949621422104531848356716704060656733118309703908499522).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1125 : Fills 4 3 6 2 2 8 3 :=
  check_sound (decodeTree 8 63 2043011646719201231508639484408453741429920511793677051970193973133253466593471633530892372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1126 : Fills 5 3 6 1 3 9 6 :=
  check_sound (decodeTree 8 63 498317395872139125994893086073792451546715328291165236506181547226757338276008607425556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1127 : Fills 9 3 6 3 1 17 9 :=
  @Fills.splitA 4 5 3 6 2 1 1 8 9 3 6 (box_1125) (box_1126)

private theorem box_1128 : Fills 9 3 11 3 1 42 9 :=
  @Fills.splitC 9 3 5 6 0 3 0 1 25 17 9 (box_1124) (box_1127)

private theorem box_1129 : Fills 18 3 11 4 0 81 21 :=
  @Fills.splitA 9 9 3 11 1 3 0 39 42 12 9 (box_1123) (box_1128)

private theorem box_1130 : Fills 2 3 12 0 3 10 3 :=
  check_sound (decodeTree 8 63 432624544104365360557125553630661172115898611067503902227545140905524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1131 : Fills 7 3 4 1 0 12 9 :=
  check_sound (decodeTree 8 63 1538541045272823402344388947336476766691228048629065242).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1132 : Fills 7 3 8 2 0 24 8 :=
  check_sound (decodeTree 16 63 52399879477141129780596549540768977311900716494409093390555144539121446316916817958229198352701588405165831752597412636281259876039740000395774118330692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1133 : Fills 7 3 12 3 0 36 7 :=
  @Fills.splitC 7 3 4 8 1 2 0 0 12 24 7 (box_1131) (box_1132)

private theorem box_1134 : Fills 9 3 12 3 0 46 10 :=
  @Fills.splitA 2 7 3 12 0 3 0 10 36 3 7 (box_1130) (box_1133)

private theorem box_1135 : Fills 9 3 6 0 2 24 12 :=
  check_sound (decodeTree 16 63 2582998670163495918421977387126457851255778950912013827394552043375597186902577539831587503475670157351003775677346701362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1136 : Fills 9 3 12 0 3 51 12 :=
  @Fills.splitC 9 3 6 6 0 0 2 1 24 27 12 (box_1135) (box_655.swap23)

private theorem box_1137 : Fills 18 3 12 3 0 97 22 :=
  @Fills.splitA 9 9 3 12 3 0 0 46 51 10 12 (box_1134) (box_1136)

private theorem box_1138 : Fills 18 3 23 7 0 178 18 :=
  @Fills.splitC 18 3 11 12 4 3 0 0 81 97 18 (box_1129) (box_1137)

private theorem box_1139 : Fills 8 3 2 0 1 6 11 :=
  check_sound (decodeTree 8 63 24009640487276276787160029540120689107589765412549666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1140 : Fills 8 3 10 0 2 38 11 :=
  @Fills.splitC 8 3 2 8 0 0 1 1 6 32 11 (box_1139) (box_333.swap23)

private theorem box_1141 : Fills 10 3 5 1 0 23 13 :=
  check_sound (decodeTree 16 63 878909620943578187218807300287691848095910327636127548497032113901851707750404955627914298269372668773882631263620835535948013810710045178451143974425149874258).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1142 : Fills 10 3 10 2 0 46 12 :=
  @Fills.splitC 10 3 5 5 1 1 0 0 23 23 12 (box_1141) (box_1141)

private theorem box_1143 : Fills 18 3 10 2 0 84 23 :=
  @Fills.splitA 8 10 3 10 0 2 0 38 46 11 12 (box_1140) (box_1142)

private theorem box_1144 : Fills 2 3 13 2 0 11 1 :=
  check_sound (decodeTree 8 63 2043011646719202136134229021779196126008275353289957566886134596332626895282982407457624180).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1145 : Fills 16 3 5 0 1 38 22 :=
  check_sound (decodeTree 16 63 361578585454656596569815138554707370110403377495985466376970676071961830665107603231962207323107053128540172147348886051835149703046027451699627505899165818190155653003540779603593529688918707588516042254367324317462155362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1146 : Fills 16 3 8 0 1 64 22 :=
  @Fills.splitA 8 8 3 8 0 0 1 32 32 11 11 (box_333.swap23) (box_333.swap23)

private theorem box_1147 : Fills 16 3 13 0 2 102 22 :=
  @Fills.splitC 16 3 5 8 0 0 1 1 38 64 22 (box_1145) (box_1146)

private theorem box_1148 : Fills 18 3 13 2 0 113 23 :=
  @Fills.splitA 2 16 3 13 2 0 0 11 102 1 22 (box_1144) (box_1147)

private theorem box_1149 : Fills 18 3 23 4 0 197 21 :=
  @Fills.splitC 18 3 10 13 2 2 0 0 84 113 21 (box_1143) (box_1148)

private theorem box_1150 : Fills 18 3 46 11 0 375 14 :=
  @Fills.splitC 18 3 23 23 7 4 0 0 178 197 14 (box_1138) (box_1149)

private theorem box_1151 : Fills 3 6 6 0 2 8 9 :=
  check_sound (decodeTree 8 63 432412479309081648303552493204243995971466224729929973210052792266772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1152 : Fills 6 2 6 0 1 15 6 :=
  check_sound (decodeTree 16 63 29650047297726608305590796217535639321062651336632084044290558240702423376658484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1153 : Fills 6 6 6 0 2 15 19 :=
  @Fills.splitB 6 2 4 6 0 0 1 1 15 6 13 (box_1152) (box_54.swap23)

private theorem box_1154 : Fills 9 6 6 0 2 23 28 :=
  @Fills.splitA 3 6 6 6 0 0 2 8 15 9 19 (box_1151) (box_1153)

private theorem box_1155 : Fills 9 11 6 2 3 21 48 :=
  @Fills.splitB 9 5 6 6 2 0 1 2 21 20 28 (box_758.swap23) (box_1154)

private theorem box_1156 : Fills 4 6 6 2 2 11 7 :=
  check_sound (decodeTree 8 63 215101146198157549546928923381113030316224665485222122365303236175609311046968185712924150881136444264184628693623786235712979688924449240804296985987101268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1157 : Fills 9 6 6 3 1 24 19 :=
  @Fills.splitA 4 5 6 6 2 1 1 11 13 7 12 (box_1156) (box_196.swap23)

private theorem box_1158 : Fills 9 11 6 3 2 24 40 :=
  @Fills.splitB 9 5 6 6 0 3 1 1 24 21 19 (box_656.swap23) (box_1157)

private theorem box_1159 : Fills 18 11 6 5 0 45 88 :=
  @Fills.splitA 9 9 11 6 2 3 0 21 24 48 40 (box_1155) (box_1158)

private theorem box_1160 : Fills 4 6 6 2 2 10 8 :=
  check_sound (decodeTree 8 63 27444927602537697453897728709956024441068262491385062503469637225885445633393742994027911823892049842738566304329040551156435199576100255341225396268814940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1161 : Fills 9 6 6 3 1 22 21 :=
  @Fills.splitA 4 5 6 6 2 1 1 10 12 8 13 (box_1160) (box_196)

private theorem box_1162 : Fills 9 6 6 0 2 25 26 :=
  @Fills.splitA 3 6 6 6 0 0 2 8 17 9 17 (box_1151) (box_296)

private theorem box_1163 : Fills 9 12 6 3 3 22 47 :=
  @Fills.splitB 9 6 6 6 3 0 1 2 22 21 26 (box_1161) (box_1162)

private theorem box_1164 : Fills 18 12 6 6 0 44 94 :=
  @Fills.splitA 9 9 12 6 3 3 0 22 22 47 47 (box_1163) (box_1163)

private theorem box_1165 : Fills 18 23 6 11 0 39 182 :=
  @Fills.splitB 18 11 12 6 5 6 0 0 39 88 94 (box_1159) (box_1164)

private theorem box_1166 : Fills 4 5 4 0 3 4 12 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259276416456141825751232064930496274451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1167 : Fills 5 5 4 1 2 10 7 :=
  check_sound (decodeTree 8 63 2353228163821878142096226998757456804869942786415550880551380828151468957836426245253275741554985687061177363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1168 : Fills 9 5 4 1 2 14 19 :=
  @Fills.splitA 4 5 5 4 0 1 2 4 10 12 7 (box_1166) (box_1167)

private theorem box_1169 : Fills 9 6 4 2 0 13 26 :=
  @Fills.splitA 4 5 6 4 1 1 0 6 7 11 15 (box_101.swap23) (box_328.swap23)

private theorem box_1170 : Fills 9 11 4 3 2 12 45 :=
  @Fills.splitB 9 5 6 4 1 2 2 0 12 19 26 (box_1168) (box_1169)

private theorem box_1171 : Fills 9 5 2 0 2 6 21 :=
  check_sound (decodeTree 16 63 12197679593140537955326310912095639642639301790395065420162736151332540258542320323769480888682019711827594688793080937399758789794588343869506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1172 : Fills 9 5 8 0 3 33 21 :=
  @Fills.splitC 9 5 2 6 0 0 2 1 6 27 21 (box_1171) (box_656.swap23)

private theorem box_1173 : Fills 3 6 8 0 2 11 9 :=
  check_sound (decodeTree 8 63 7789650722746929691786086822157705118385137503473020613929811594012911002440056823844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1174 : Fills 9 6 8 0 2 33 27 :=
  @Fills.splitA 3 6 6 8 0 0 2 11 22 9 18 (box_1173) (box_534.swap23)

private theorem box_1175 : Fills 9 11 8 0 5 33 48 :=
  @Fills.splitB 9 5 6 8 0 0 3 2 33 21 27 (box_1172) (box_1174)

private theorem box_1176 : Fills 9 11 12 3 7 45 45 :=
  @Fills.splitC 9 11 4 8 3 0 2 5 12 33 45 (box_1170) (box_1175)

private theorem box_1177 : Fills 9 11 4 0 2 18 45 :=
  @Fills.splitB 9 5 6 4 0 0 2 0 18 18 27 (box_662.swap23) (box_775)

private theorem box_1178 : Fills 7 2 8 1 1 25 5 :=
  check_sound (decodeTree 32 63 88820199198136937293593901219507970157659486929678523444305461449851700034839235797822372946286685467959630026732038170978409250948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1179 : Fills 7 5 8 3 1 23 13 :=
  @Fills.splitB 7 2 3 8 1 2 1 0 23 5 8 (box_1178) (box_1132)

private theorem box_1180 : Fills 9 5 8 3 1 31 17 :=
  @Fills.splitA 2 7 5 8 0 3 1 8 23 4 13 (box_880) (box_1179)

private theorem box_1181 : Fills 4 6 8 2 2 12 10 :=
  @Fills.splitC 4 6 4 4 1 1 1 1 6 6 10 (box_101.swap23) (box_101.swap23)

private theorem box_1182 : Fills 9 6 8 4 0 30 21 :=
  @Fills.splitA 4 5 6 8 2 2 0 12 18 10 11 (box_1181) (box_845)

private theorem box_1183 : Fills 9 11 8 7 1 27 38 :=
  @Fills.splitB 9 5 6 8 3 4 1 0 27 17 21 (box_1180) (box_1182)

private theorem box_1184 : Fills 9 11 12 7 3 45 38 :=
  @Fills.splitC 9 11 4 8 0 7 2 1 18 27 38 (box_1177) (box_1183)

private theorem box_1185 : Fills 18 11 12 10 0 90 83 :=
  @Fills.splitA 9 9 11 12 3 7 0 45 45 45 38 (box_1176) (box_1184)

private theorem box_1186 : Fills 18 11 18 15 0 135 78 :=
  @Fills.splitC 18 11 6 12 5 10 0 0 45 90 78 (box_1159) (box_1185)

private theorem box_1187 : Fills 9 7 4 1 1 15 30 :=
  @Fills.splitA 4 5 7 4 0 1 1 8 7 12 18 (box_34) (box_395.swap23)

private theorem box_1188 : Fills 9 4 5 0 1 19 19 :=
  @Fills.splitA 4 5 4 5 0 0 1 9 10 8 11 (box_443) (box_426)

private theorem box_1189 : Fills 9 7 5 0 3 19 31 :=
  @Fills.splitB 9 3 4 5 0 0 2 1 19 12 19 (box_920) (box_1188)

private theorem box_1190 : Fills 9 7 9 1 4 34 30 :=
  @Fills.splitC 9 7 4 5 1 0 1 3 15 19 30 (box_1187) (box_1189)

private theorem box_1191 : Fills 9 12 9 3 6 32 50 :=
  @Fills.splitB 9 5 7 9 2 1 2 4 32 20 30 (box_759.swap23) (box_1190)

private theorem box_1192 : Fills 9 6 9 3 2 37 20 :=
  @Fills.splitC 9 6 4 5 1 2 1 1 17 20 20 (box_910) (box_758)

private theorem box_1193 : Fills 9 6 4 0 0 20 24 :=
  @Fills.splitA 4 5 6 4 0 0 0 8 12 12 12 (box_253) (box_894)

private theorem box_1194 : Fills 4 6 5 0 4 9 10 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321484052906656682822017460130818504651226450382912366099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1195 : Fills 5 6 5 3 1 8 11 :=
  check_sound (decodeTree 8 63 199849961340963231778229291543778022741565114503256563900704479984248071715822258021353133689888052223144727426924231011545533791908093080629821523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1196 : Fills 9 6 5 3 1 17 21 :=
  @Fills.splitA 4 5 6 5 0 3 1 9 8 10 11 (box_1194) (box_1195)

private theorem box_1197 : Fills 9 6 9 3 1 37 21 :=
  @Fills.splitC 9 6 4 5 0 3 0 1 20 17 21 (box_1193) (box_1196)

private theorem box_1198 : Fills 9 12 9 6 3 34 41 :=
  @Fills.splitB 9 6 6 9 3 3 2 1 34 20 21 (box_1192) (box_1197)

private theorem box_1199 : Fills 18 12 9 9 0 66 91 :=
  @Fills.splitA 9 9 12 9 3 6 0 32 34 50 41 (box_1191) (box_1198)

private theorem box_1200 : Fills 18 12 18 18 0 132 82 :=
  @Fills.splitC 18 12 9 9 9 9 0 0 66 66 82 (box_1199) (box_1199)

private theorem box_1201 : Fills 18 23 18 33 0 117 160 :=
  @Fills.splitB 18 11 12 18 15 18 0 0 117 78 82 (box_1186) (box_1200)

private theorem box_1202 : Fills 9 3 6 0 2 26 11 :=
  check_sound (decodeTree 16 63 661218108353622053314783569452337563950228017524980873103805177688635407141897237559005747288124537566384309579450058776626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1203 : Fills 9 11 6 2 2 24 44 :=
  @Fills.splitB 9 3 8 6 0 2 2 0 24 11 33 (box_1202) (box_830.swap23)

private theorem box_1204 : Fills 9 5 7 2 2 28 17 :=
  @Fills.splitA 4 5 5 7 1 1 2 13 15 7 10 (box_562.swap23) (box_412.swap23)

private theorem box_1205 : Fills 9 11 7 2 3 28 44 :=
  @Fills.splitB 9 5 6 7 2 0 2 1 28 17 27 (box_1204) (box_963.swap23)

private theorem box_1206 : Fills 9 11 13 4 5 52 42 :=
  @Fills.splitC 9 11 6 7 2 2 2 3 24 28 42 (box_1203) (box_1205)

private theorem box_1207 : Fills 9 11 6 4 1 21 43 :=
  @Fills.splitB 9 4 7 6 2 2 0 1 21 15 28 (box_833.swap23) (box_1094)

private theorem box_1208 : Fills 9 11 7 1 3 29 46 :=
  @Fills.splitB 9 5 6 7 1 0 2 1 29 19 27 (box_627.swap23) (box_963.swap23)

private theorem box_1209 : Fills 9 11 13 5 4 50 42 :=
  @Fills.splitC 9 11 6 7 4 1 1 3 21 29 42 (box_1207) (box_1208)

private theorem box_1210 : Fills 18 11 13 9 0 102 84 :=
  @Fills.splitA 9 9 11 13 4 5 0 52 50 42 42 (box_1206) (box_1209)

private theorem box_1211 : Fills 18 11 19 14 0 147 79 :=
  @Fills.splitC 18 11 6 13 5 9 0 0 45 102 79 (box_1159) (box_1210)

private theorem box_1212 : Fills 9 6 10 2 2 41 23 :=
  @Fills.splitC 9 6 4 6 2 0 0 2 15 26 23 (box_833) (box_1162.swap23)

private theorem box_1213 : Fills 9 12 10 4 4 39 46 :=
  @Fills.splitB 9 6 6 10 2 2 2 2 39 23 23 (box_1212) (box_1212)

private theorem box_1214 : Fills 18 12 10 8 0 78 92 :=
  @Fills.splitA 9 9 12 10 4 4 0 39 39 46 46 (box_1213) (box_1213)

private theorem box_1215 : Fills 18 12 19 17 0 144 83 :=
  @Fills.splitC 18 12 9 10 9 8 0 0 66 78 83 (box_1199) (box_1214)

private theorem box_1216 : Fills 18 23 19 31 0 130 162 :=
  @Fills.splitB 18 11 12 19 14 17 0 0 130 79 83 (box_1211) (box_1215)

private theorem box_1217 : Fills 18 23 37 64 0 247 129 :=
  @Fills.splitC 18 23 18 19 33 31 0 0 117 130 129 (box_1201) (box_1216)

private theorem box_1218 : Fills 18 23 43 75 0 286 118 :=
  @Fills.splitC 18 23 6 37 11 64 0 0 39 247 118 (box_1165) (box_1217)

private theorem box_1219 : Fills 18 46 43 150 0 211 236 :=
  @Fills.splitB 18 23 23 43 75 75 0 0 211 118 118 (box_1218) (box_1218)

private theorem box_1220 : Fills 18 46 46 161 0 225 225 :=
  @Fills.splitC 18 46 3 43 11 150 0 0 14 211 225 (box_1150.swap23) (box_1219)

private theorem box_1221 : Fills 18 49 46 172 0 214 239 :=
  @Fills.splitB 18 3 46 46 11 161 0 0 214 14 225 (box_1150) (box_1220)

private theorem box_1222 : Fills 18 52 46 183 0 203 253 :=
  @Fills.splitB 18 3 49 46 11 172 0 0 203 14 239 (box_1150) (box_1221)

private theorem box_1223 : Fills 18 55 46 194 0 192 267 :=
  @Fills.splitB 18 3 52 46 11 183 0 0 192 14 253 (box_1150) (box_1222)

private theorem box_1224 : Fills 18 55 92 388 0 384 73 :=
  @Fills.splitC 18 55 46 46 194 194 0 0 192 192 73 (box_1223) (box_1223)

private theorem box_1225 : Fills 18 55 104 441 0 431 20 :=
  @Fills.splitC 18 55 12 92 53 388 0 0 47 384 20 (box_1120) (box_1224)

private theorem box_1226 : Fills 18 109 104 872 0 0 42 :=
  @Fills.splitB 18 54 55 104 431 441 0 0 0 22 20 (box_1116) (box_1225)

private theorem box_1227 : Fills 18 109 109 914 0 0 0 :=
  @Fills.splitC 18 109 5 104 42 872 0 0 0 0 0 (box_706) (box_1226)

private theorem box_1228 : Fills 9 2 5 0 0 25 8 :=
  check_sound (decodeTree 16 63 409236285350035329680784683523601252685670976290120116488366988936388476460187655319974254954299691484609439394612163771014417002984623241279125626946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1229 : Fills 9 2 9 0 0 45 8 :=
  @Fills.splitC 9 2 4 5 0 0 0 0 20 25 8 (box_735.swap23) (box_1228)

private theorem box_1230 : Fills 9 2 5 1 1 16 7 :=
  check_sound (decodeTree 8 63 1228324556638738575670857806083716512953582332582432149401039354292164283166200843401196076963156500707143207970).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1231 : Fills 9 2 9 1 1 36 7 :=
  @Fills.splitC 9 2 4 5 0 1 0 1 20 16 7 (box_735.swap23) (box_1230)

private theorem box_1232 : Fills 9 2 18 1 1 81 7 :=
  @Fills.splitC 9 2 9 9 0 1 0 1 45 36 7 (box_1229) (box_1231)

private theorem box_1233 : Fills 9 2 36 2 2 162 6 :=
  @Fills.splitC 9 2 18 18 1 1 1 1 81 81 6 (box_1232) (box_1232)

private theorem box_1234 : Fills 9 7 2 2 1 5 25 :=
  check_sound (decodeTree 16 63 1017764662711674854388235146057736867078223370112496907838699852081520332250434839435228023803357214915403222778507835819085230349866907576096056355920184810574926979394491584834).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1235 : Fills 2 7 7 1 0 6 6 :=
  check_sound (decodeTree 8 63 662992972357631759525580391041793269902907964880536714085965429575919464913187506856126997244757948410329671446536139943964).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1236 : Fills 7 7 7 0 1 28 20 :=
  @Fills.splitB 7 3 4 7 0 0 0 1 28 9 11 (box_694.swap23) (box_1078.swap23)

private theorem box_1237 : Fills 9 7 7 1 0 34 26 :=
  @Fills.splitA 2 7 7 7 1 0 0 6 28 6 20 (box_1235) (box_1236)

private theorem box_1238 : Fills 9 7 9 3 1 39 24 :=
  @Fills.splitC 9 7 2 7 2 1 1 0 5 34 24 (box_1234) (box_1237)

private theorem box_1239 : Fills 9 3 4 0 0 20 12 :=
  check_sound (decodeTree 16 63 32423038922446395423476020637211509208167430737973880585748240735723249217521544543699280625653064952264382833192679128586771953145508247013434175505717203906505921540287199871042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1240 : Fills 9 3 9 0 1 42 12 :=
  @Fills.splitC 9 3 4 5 0 0 0 1 20 22 12 (box_1239) (box_629)

private theorem box_1241 : Fills 7 7 4 0 1 15 21 :=
  @Fills.splitC 7 7 2 2 0 0 0 1 8 7 21 (box_671) (box_632)

private theorem box_1242 : Fills 9 7 4 1 0 18 27 :=
  @Fills.splitA 2 7 7 4 1 0 0 3 15 6 21 (box_1075) (box_1241)

private theorem box_1243 : Fills 7 7 5 0 2 18 21 :=
  @Fills.splitC 7 7 2 3 0 0 1 1 7 11 21 (box_632) (box_481)

private theorem box_1244 : Fills 9 7 5 2 0 21 26 :=
  @Fills.splitA 2 7 7 5 2 0 0 3 18 5 21 (box_686) (box_1243)

private theorem box_1245 : Fills 9 7 9 3 0 39 25 :=
  @Fills.splitC 9 7 4 5 1 2 0 0 18 21 25 (box_1242) (box_1244)

private theorem box_1246 : Fills 9 10 9 3 1 39 37 :=
  @Fills.splitB 9 3 7 9 0 3 1 0 39 12 25 (box_1240) (box_1245)

private theorem box_1247 : Fills 9 17 9 6 2 36 61 :=
  @Fills.splitB 9 7 10 9 3 3 1 1 36 24 37 (box_1238) (box_1246)

private theorem box_1248 : Fills 9 7 2 1 1 7 26 :=
  check_sound (decodeTree 16 63 4806257730638742730041364125914107608061837299691065295338180596071364786070118725821134352018860772744757979812622225019162978585050836956716921591479379903674065434878555023241019277254866721456194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1249 : Fills 9 7 7 4 0 28 23 :=
  @Fills.splitA 4 5 7 7 1 3 0 12 16 12 11 (box_32) (box_1041)

private theorem box_1250 : Fills 9 7 9 5 1 35 22 :=
  @Fills.splitC 9 7 2 7 1 4 1 0 7 28 22 (box_1248) (box_1249)

private theorem box_1251 : Fills 9 5 4 0 0 20 20 :=
  @Fills.splitA 4 5 5 4 0 0 0 8 12 10 10 (box_763) (box_457.swap23)

private theorem box_1252 : Fills 9 5 5 1 2 19 19 :=
  @Fills.splitA 4 5 5 5 1 0 2 7 12 9 10 (box_808) (box_650)

private theorem box_1253 : Fills 9 5 9 1 2 39 19 :=
  @Fills.splitC 9 5 4 5 0 1 0 2 20 19 19 (box_1251) (box_1252)

private theorem box_1254 : Fills 9 10 9 2 4 38 38 :=
  @Fills.splitB 9 5 5 9 1 1 2 2 38 19 19 (box_1253) (box_1253)

private theorem box_1255 : Fills 9 17 9 7 5 33 60 :=
  @Fills.splitB 9 7 10 9 5 2 1 4 33 22 38 (box_1250) (box_1254)

private theorem box_1256 : Fills 9 17 18 13 7 69 54 :=
  @Fills.splitC 9 17 9 9 6 7 2 5 36 33 54 (box_1247) (box_1255)

private theorem box_1257 : Fills 9 4 2 0 0 10 16 :=
  check_sound (decodeTree 16 63 5165288104168193391642238182895448619159332211532738391338509999517022058253228679478586202715246477831129605846450323522).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1258 : Fills 9 5 2 0 0 10 20 :=
  check_sound (decodeTree 16 63 409236285350034602830969709140227441605218500559982790787350234924585932582198842437367243202777610153641913536292340167046618879861069754866742214722).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1259 : Fills 9 9 2 0 0 10 36 :=
  @Fills.splitB 9 4 5 2 0 0 0 0 10 16 20 (box_1257) (box_1258)

private theorem box_1260 : Fills 9 18 2 0 0 10 72 :=
  @Fills.splitB 9 9 9 2 0 0 0 0 10 36 36 (box_1259) (box_1259)

private theorem box_1261 : Fills 5 8 4 1 1 10 15 :=
  check_sound (decodeTree 8 63 945372958785480098441416852509195772538423208970710539849974062771639184893956075837566915318630447799066060986173994445759164583614302311502266074728889421716483821659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1262 : Fills 5 8 8 2 2 20 14 :=
  @Fills.splitC 5 8 4 4 1 1 1 1 10 10 14 (box_1261) (box_1261)

private theorem box_1263 : Fills 9 8 8 2 2 34 30 :=
  @Fills.splitA 4 5 8 8 0 2 2 14 20 16 14 (box_58) (box_1262)

private theorem box_1264 : Fills 9 8 16 4 4 68 28 :=
  @Fills.splitC 9 8 8 8 2 2 2 2 34 34 28 (box_1263) (box_1263)

private theorem box_1265 : Fills 9 3 8 0 1 37 12 :=
  @Fills.splitC 9 3 4 4 0 0 0 1 20 17 12 (box_1239) (box_832)

private theorem box_1266 : Fills 4 7 4 1 1 5 15 :=
  check_sound (decodeTree 8 63 9239293225055608872280076089578828680392289867123947232482727896151317149005738679729455556493327356507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1267 : Fills 5 7 4 1 1 11 11 :=
  check_sound (decodeTree 8 63 398603688992504618919046432934259033879500329307423133669376296705994479517405750918986814774097179232677366480225351017084189840372308273356827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1268 : Fills 9 7 4 2 0 16 26 :=
  @Fills.splitA 4 5 7 4 1 1 0 5 11 15 11 (box_1266) (box_1267)

private theorem box_1269 : Fills 9 7 8 3 0 34 25 :=
  @Fills.splitC 9 7 4 4 2 1 0 0 16 18 25 (box_1268) (box_1242)

private theorem box_1270 : Fills 9 10 8 3 1 34 37 :=
  @Fills.splitB 9 3 7 8 0 3 1 0 34 12 25 (box_1265) (box_1269)

private theorem box_1271 : Fills 9 10 8 2 4 33 38 :=
  @Fills.splitB 9 5 5 8 1 1 2 2 33 19 19 (box_767) (box_767)

private theorem box_1272 : Fills 9 10 16 5 5 67 35 :=
  @Fills.splitC 9 10 8 8 3 2 1 4 34 33 35 (box_1270) (box_1271)

private theorem box_1273 : Fills 9 18 16 9 9 63 63 :=
  @Fills.splitB 9 8 10 16 4 5 4 5 63 28 35 (box_1264) (box_1272)

private theorem box_1274 : Fills 9 18 18 9 9 73 63 :=
  @Fills.splitC 9 18 2 16 0 9 0 9 10 63 63 (box_1260) (box_1273)

private theorem box_1275 : Fills 9 35 18 22 16 60 117 :=
  @Fills.splitB 9 17 18 18 13 9 7 9 60 54 63 (box_1256) (box_1274)

private theorem box_1276 : Fills 9 35 36 44 32 120 95 :=
  @Fills.splitC 9 35 18 18 22 22 16 16 60 60 95 (box_1275) (box_1275)

private theorem box_1277 : Fills 9 37 36 46 34 118 101 :=
  @Fills.splitB 9 2 35 36 2 44 2 32 118 6 95 (box_1233) (box_1276)

private theorem box_1278 : Fills 9 39 36 48 36 116 107 :=
  @Fills.splitB 9 2 37 36 2 46 2 34 116 6 101 (box_1233) (box_1277)

private theorem box_1279 : Fills 9 41 36 50 38 114 113 :=
  @Fills.splitB 9 2 39 36 2 48 2 36 114 6 107 (box_1233) (box_1278)

private theorem box_1280 : Fills 9 43 36 52 40 112 119 :=
  @Fills.splitB 9 2 41 36 2 50 2 38 112 6 113 (box_1233) (box_1279)

private theorem box_1281 : Fills 9 45 36 54 42 110 125 :=
  @Fills.splitB 9 2 43 36 2 52 2 40 110 6 119 (box_1233) (box_1280)

private theorem box_1282 : Fills 9 45 72 108 84 220 71 :=
  @Fills.splitC 9 45 36 36 54 54 42 42 110 110 71 (box_1281) (box_1281)

private theorem box_1283 : Fills 9 8 9 2 2 39 30 :=
  @Fills.splitC 9 8 4 5 1 1 1 1 17 22 30 (box_959) (box_890.swap23)

private theorem box_1284 : Fills 9 8 17 4 4 73 28 :=
  @Fills.splitC 9 8 8 9 2 2 2 2 34 39 28 (box_1263) (box_1283)

private theorem box_1285 : Fills 4 3 8 0 2 16 5 :=
  check_sound (decodeTree 16 63 32602522207532109998658123880548458643094654089194059689059286673926197068340693468035158084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1286 : Fills 5 3 8 2 0 20 4 :=
  check_sound (decodeTree 16 63 14745656548611805249089845732475309314394978357688387579085799403940546243094514806539932997807634436113489856985898578614347455458905171339882353228498233778531598660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1287 : Fills 9 3 8 2 0 36 9 :=
  @Fills.splitA 4 5 3 8 0 2 0 16 20 5 4 (box_1285) (box_1286)

private theorem box_1288 : Fills 2 7 8 2 0 6 5 :=
  check_sound (decodeTree 8 63 3130895791039801403207183952701317441708639519954448715060335225072516614755383326136127847870575618090932415050222837549333938940382174103056484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1289 : Fills 7 7 8 0 2 30 21 :=
  @Fills.splitC 7 7 4 4 0 0 1 1 15 15 21 (box_1241) (box_1241)

private theorem box_1290 : Fills 9 7 8 2 0 36 26 :=
  @Fills.splitA 2 7 7 8 2 0 0 6 30 5 21 (box_1288) (box_1289)

private theorem box_1291 : Fills 9 10 8 4 0 34 35 :=
  @Fills.splitB 9 3 7 8 2 2 0 0 34 9 26 (box_1287) (box_1290)

private theorem box_1292 : Fills 4 5 5 3 1 7 5 :=
  check_sound (decodeTree 8 63 625301815806551891591305957309721773880991491441420996521735343894472278943866334247718002782098669593178776650260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1293 : Fills 9 5 5 3 1 17 16 :=
  @Fills.splitA 4 5 5 5 3 0 1 7 10 5 11 (box_1292) (box_549.swap23)

private theorem box_1294 : Fills 9 5 9 3 2 36 16 :=
  @Fills.splitC 9 5 4 5 0 3 1 1 19 17 16 (box_1188.swap23) (box_1293)

private theorem box_1295 : Fills 9 5 9 3 1 36 17 :=
  @Fills.splitC 9 5 4 5 0 3 0 1 20 16 17 (box_1251) (box_1293.swap23)

private theorem box_1296 : Fills 9 10 9 6 3 33 33 :=
  @Fills.splitB 9 5 5 9 3 3 2 1 33 16 17 (box_1294) (box_1295)

private theorem box_1297 : Fills 9 10 17 10 3 67 29 :=
  @Fills.splitC 9 10 8 9 4 6 0 3 34 33 29 (box_1291) (box_1296)

private theorem box_1298 : Fills 9 18 17 14 7 63 57 :=
  @Fills.splitB 9 8 10 17 4 10 4 3 63 28 29 (box_1284) (box_1297)

private theorem box_1299 : Fills 9 10 17 5 5 72 35 :=
  @Fills.splitC 9 10 8 9 3 2 1 4 34 38 35 (box_1270) (box_1254)

private theorem box_1300 : Fills 9 18 17 9 9 68 63 :=
  @Fills.splitB 9 8 10 17 4 5 4 5 68 28 35 (box_1284) (box_1299)

private theorem box_1301 : Fills 9 36 17 23 16 54 120 :=
  @Fills.splitB 9 18 18 17 14 9 7 9 54 57 63 (box_1298) (box_1300)

private theorem box_1302 : Fills 9 18 19 9 9 78 63 :=
  @Fills.splitC 9 18 2 17 0 9 0 9 10 68 63 (box_1260) (box_1300)

private theorem box_1303 : Fills 6 6 8 0 2 26 15 :=
  @Fills.splitC 6 6 4 4 0 0 1 1 13 13 15 (box_54) (box_54)

private theorem box_1304 : Fills 9 6 8 0 2 37 24 :=
  @Fills.splitA 3 6 6 8 0 0 2 11 26 9 15 (box_1173) (box_1303)

private theorem box_1305 : Fills 9 9 8 0 3 37 36 :=
  @Fills.splitB 9 3 6 8 0 0 1 2 37 12 24 (box_1265) (box_1304)

private theorem box_1306 : Fills 9 2 8 2 0 35 5 :=
  check_sound (decodeTree 32 63 240497150260818076637462141117940346195826227892435986704577772220918308471423535296113401799749340796500529246462339198121940281051626206585983273328995920311635986760531178534861898285894677179527543554724489891058736400938616542130674520373868261404050562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1307 : Fills 9 9 8 5 0 32 30 :=
  @Fills.splitB 9 2 7 8 2 3 0 0 32 5 25 (box_1306) (box_1269)

private theorem box_1308 : Fills 9 18 8 5 3 32 66 :=
  @Fills.splitB 9 9 9 8 0 5 3 0 32 36 30 (box_1305) (box_1307)

private theorem box_1309 : Fills 4 4 5 2 1 6 6 :=
  check_sound (decodeTree 8 63 17908650870396095829404710087474281214953314284245843253547632656516352519899054020118753886616535060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1310 : Fills 4 8 5 2 3 6 14 :=
  @Fills.splitB 4 4 4 5 0 2 2 1 6 8 6 (box_1065) (box_1309)

private theorem box_1311 : Fills 5 8 5 2 3 11 13 :=
  @Fills.splitB 5 4 4 5 1 1 2 1 11 6 7 (box_771.swap23) (box_1066)

private theorem box_1312 : Fills 9 8 5 4 1 17 27 :=
  @Fills.splitA 4 5 8 5 2 2 1 6 11 14 13 (box_1310) (box_1311)

private theorem box_1313 : Fills 5 3 6 1 0 16 5 :=
  check_sound (decodeTree 16 63 2349118618218504320326228374094321066804251025478012483543125326282132892468125784897212359050621335078764596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1314 : Fills 5 8 6 1 1 16 15 :=
  @Fills.splitB 5 3 5 6 1 0 0 1 16 5 10 (box_1313) (box_722)

private theorem box_1315 : Fills 9 8 6 2 0 27 29 :=
  @Fills.splitA 4 5 8 6 1 1 0 11 16 14 15 (box_533) (box_1314)

private theorem box_1316 : Fills 9 8 11 6 1 44 25 :=
  @Fills.splitC 9 8 5 6 4 2 1 0 17 27 25 (box_1312) (box_1315)

private theorem box_1317 : Fills 4 5 5 0 0 10 10 :=
  check_sound (decodeTree 8 63 662995184709077982176616100278644648545102062539163972406446280824952742250858903398766935664264348135804283099644317777940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1318 : Fills 5 5 5 0 0 15 10 :=
  check_sound (decodeTree 8 63 6252666694508404801350937744979992662446486001540634623131885468168510948740700514708355316923389296169867917896988524040682803904640442272702484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1319 : Fills 9 5 5 0 0 25 20 :=
  @Fills.splitA 4 5 5 5 0 0 0 10 15 10 10 (box_1317) (box_1318)

private theorem box_1320 : Fills 9 10 5 0 0 25 40 :=
  @Fills.splitB 9 5 5 5 0 0 0 0 25 20 20 (box_1319) (box_1319)

private theorem box_1321 : Fills 9 5 6 1 2 24 19 :=
  @Fills.splitA 4 5 5 6 1 0 2 9 15 9 10 (box_667.swap23) (box_487.swap23)

private theorem box_1322 : Fills 9 10 6 2 4 23 38 :=
  @Fills.splitB 9 5 5 6 1 1 2 2 23 19 19 (box_1321) (box_1321)

private theorem box_1323 : Fills 9 10 11 2 4 48 38 :=
  @Fills.splitC 9 10 5 6 0 2 0 4 25 23 38 (box_1320) (box_1322)

private theorem box_1324 : Fills 9 18 11 8 5 42 63 :=
  @Fills.splitB 9 8 10 11 6 2 1 4 42 25 38 (box_1316) (box_1323)

private theorem box_1325 : Fills 9 18 19 13 8 74 58 :=
  @Fills.splitC 9 18 8 11 5 8 3 5 32 42 58 (box_1308) (box_1324)

private theorem box_1326 : Fills 9 36 19 22 17 65 121 :=
  @Fills.splitB 9 18 18 19 9 13 9 8 65 63 58 (box_1302) (box_1325)

private theorem box_1327 : Fills 9 36 36 45 33 119 98 :=
  @Fills.splitC 9 36 17 19 23 22 16 17 54 65 98 (box_1301) (box_1326)

private theorem box_1328 : Fills 9 38 36 47 35 117 104 :=
  @Fills.splitB 9 2 36 36 2 45 2 33 117 6 98 (box_1233) (box_1327)

private theorem box_1329 : Fills 9 40 36 49 37 115 110 :=
  @Fills.splitB 9 2 38 36 2 47 2 35 115 6 104 (box_1233) (box_1328)

private theorem box_1330 : Fills 9 42 36 51 39 113 116 :=
  @Fills.splitB 9 2 40 36 2 49 2 37 113 6 110 (box_1233) (box_1329)

private theorem box_1331 : Fills 9 44 36 53 41 111 122 :=
  @Fills.splitB 9 2 42 36 2 51 2 39 111 6 116 (box_1233) (box_1330)

private theorem box_1332 : Fills 9 46 36 55 43 109 128 :=
  @Fills.splitB 9 2 44 36 2 53 2 41 109 6 122 (box_1233) (box_1331)

private theorem box_1333 : Fills 9 46 72 110 86 218 73 :=
  @Fills.splitC 9 46 36 36 55 55 43 43 109 109 73 (box_1332) (box_1332)

private theorem box_1334 : Fills 9 92 72 220 172 108 146 :=
  @Fills.splitB 9 46 46 72 110 110 86 86 108 73 73 (box_1333) (box_1333)

private theorem box_1335 : Fills 9 137 72 328 256 0 217 :=
  @Fills.splitB 9 45 92 72 108 220 84 172 0 71 146 (box_1282) (box_1334)

private theorem box_1336 : Fills 4 5 8 0 0 16 10 :=
  @Fills.splitC 4 5 4 4 0 0 0 0 8 8 10 (box_763) (box_763)

private theorem box_1337 : Fills 4 10 8 0 2 16 19 :=
  @Fills.splitB 4 5 5 8 0 0 0 2 16 10 9 (box_1336) (box_868)

private theorem box_1338 : Fills 5 10 4 0 0 10 25 :=
  check_sound (decodeTree 16 63 353159225471247690619658908512270330619905973108630633245745705285498623271517882869968209697715862113714654918187778406052533845877937011848896085323223302595688749735544536768607044618971434268448111251292227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1339 : Fills 5 10 8 0 2 19 25 :=
  @Fills.splitC 5 10 4 4 0 0 0 2 10 9 25 (box_1338) (box_726)

private theorem box_1340 : Fills 9 10 8 0 2 35 44 :=
  @Fills.splitA 4 5 10 8 0 0 2 16 19 19 25 (box_1337) (box_1339)

private theorem box_1341 : Fills 9 10 16 3 5 64 41 :=
  @Fills.splitC 9 10 8 8 3 0 3 2 29 35 41 (box_891) (box_1340)

private theorem box_1342 : Fills 9 12 8 4 0 31 48 :=
  @Fills.splitB 9 6 6 8 2 2 0 0 31 24 24 (box_830) (box_830)

private theorem box_1343 : Fills 5 6 8 1 3 16 14 :=
  @Fills.splitC 5 6 4 4 0 1 0 3 10 6 14 (box_310.swap23) (box_729.swap23)

private theorem box_1344 : Fills 9 6 8 2 2 30 24 :=
  @Fills.splitA 4 5 6 8 1 1 2 14 16 10 14 (box_893) (box_1343)

private theorem box_1345 : Fills 9 12 8 4 4 28 48 :=
  @Fills.splitB 9 6 6 8 2 2 2 2 28 24 24 (box_1344) (box_1344)

private theorem box_1346 : Fills 9 12 16 8 4 59 44 :=
  @Fills.splitC 9 12 8 8 4 4 0 4 31 28 44 (box_1342) (box_1345)

private theorem box_1347 : Fills 9 22 16 11 9 56 85 :=
  @Fills.splitB 9 10 12 16 3 8 5 4 56 41 44 (box_1341) (box_1346)

private theorem box_1348 : Fills 9 7 16 3 5 63 27 :=
  @Fills.splitC 9 7 5 11 1 2 2 3 19 44 27 (box_627) (box_1205.swap23)

private theorem box_1349 : Fills 9 9 8 3 2 30 36 :=
  @Fills.splitB 9 3 6 8 3 0 0 2 30 9 27 (box_1106.swap23) (box_1174)

private theorem box_1350 : Fills 9 15 8 3 4 30 63 :=
  @Fills.splitB 9 6 9 8 0 3 2 2 30 27 36 (box_1174) (box_1349)

private theorem box_1351 : Fills 9 15 16 6 8 60 60 :=
  @Fills.splitC 9 15 8 8 3 3 4 4 30 30 60 (box_1350) (box_1350)

private theorem box_1352 : Fills 9 22 16 9 13 57 87 :=
  @Fills.splitB 9 7 15 16 3 6 5 8 57 27 60 (box_1348) (box_1351)

private theorem box_1353 : Fills 9 22 32 20 22 113 76 :=
  @Fills.splitC 9 22 16 16 11 9 9 13 56 57 76 (box_1347) (box_1352)

private theorem box_1354 : Fills 9 6 2 2 0 6 21 :=
  check_sound (decodeTree 16 63 1017765568461677833857361476550451523099439854783417758610649150618985697933736939705633009506461346909785855980489965424515155486147902091852662040952897231652407332705171681602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1355 : Fills 9 11 2 2 0 6 46 :=
  @Fills.splitB 9 5 6 2 0 2 0 0 6 25 21 (box_1228.swap23) (box_1354)

private theorem box_1356 : Fills 9 11 8 2 1 33 46 :=
  @Fills.splitC 9 11 2 6 2 0 0 1 6 27 46 (box_1355) (box_743.swap23)

private theorem box_1357 : Fills 9 5 5 1 2 17 21 :=
  @Fills.splitA 4 5 5 5 1 0 2 7 10 9 12 (box_808) (box_650.swap23)

private theorem box_1358 : Fills 9 5 8 1 3 29 21 :=
  @Fills.splitC 9 5 3 5 0 1 1 2 12 17 21 (box_629.swap23) (box_1357)

private theorem box_1359 : Fills 4 6 8 2 4 12 9 :=
  @Fills.splitC 4 6 4 4 1 1 2 2 6 6 9 (box_784.swap23) (box_784.swap23)

private theorem box_1360 : Fills 5 6 8 3 3 13 12 :=
  @Fills.splitC 5 6 4 4 2 1 0 3 7 6 12 (box_337) (box_729.swap23)

private theorem box_1361 : Fills 9 6 8 5 1 25 21 :=
  @Fills.splitA 4 5 6 8 2 3 1 12 13 9 12 (box_1359) (box_1360)

private theorem box_1362 : Fills 9 11 8 6 4 24 42 :=
  @Fills.splitB 9 5 6 8 1 5 3 1 24 21 21 (box_1358) (box_1361)

private theorem box_1363 : Fills 9 11 16 8 5 57 40 :=
  @Fills.splitC 9 11 8 8 2 6 1 4 33 24 40 (box_1356) (box_1362)

private theorem box_1364 : Fills 9 3 8 0 2 34 12 :=
  @Fills.splitC 9 3 4 4 0 0 1 1 17 17 12 (box_832) (box_832)

private theorem box_1365 : Fills 4 8 8 0 2 15 16 :=
  @Fills.splitC 4 8 4 4 0 0 0 2 8 7 16 (box_442) (box_57)

private theorem box_1366 : Fills 5 8 8 1 1 18 19 :=
  @Fills.splitC 5 8 4 4 0 1 0 1 10 8 19 (box_813.swap23) (box_828.swap23)

private theorem box_1367 : Fills 9 8 8 1 1 33 35 :=
  @Fills.splitA 4 5 8 8 0 1 1 15 18 16 19 (box_1365) (box_1366)

private theorem box_1368 : Fills 9 11 8 1 3 33 47 :=
  @Fills.splitB 9 3 8 8 0 1 2 1 33 12 35 (box_1364) (box_1367)

private theorem box_1369 : Fills 4 8 8 2 3 13 13 :=
  @Fills.splitC 4 8 4 4 0 2 1 2 8 5 13 (box_59) (box_760.swap23)

private theorem box_1370 : Fills 5 8 3 0 2 6 21 :=
  check_sound (decodeTree 16 63 16213497198816765344837302585935710550925052193169589884143018064886320802923301807177703105811838219983930621142690333380176891510846623651037285656391005968359693387495935574083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1371 : Fills 5 8 8 0 5 16 21 :=
  @Fills.splitC 5 8 3 5 0 0 2 3 6 10 21 (box_1370) (box_766.swap23)

private theorem box_1372 : Fills 9 8 8 2 3 29 34 :=
  @Fills.splitA 4 5 8 8 2 0 3 13 16 13 21 (box_1369) (box_1371)

private theorem box_1373 : Fills 9 11 8 2 6 29 46 :=
  @Fills.splitB 9 3 8 8 0 2 3 3 29 12 34 (box_841) (box_1372)

private theorem box_1374 : Fills 9 11 16 3 9 62 45 :=
  @Fills.splitC 9 11 8 8 1 2 3 6 33 29 45 (box_1368) (box_1373)

private theorem box_1375 : Fills 9 22 16 11 14 54 85 :=
  @Fills.splitB 9 11 11 16 8 3 5 9 54 40 45 (box_1363) (box_1374)

private theorem box_1376 : Fills 9 10 3 0 2 12 44 :=
  @Fills.splitB 9 5 5 3 0 0 1 1 12 22 22 (box_629.swap23) (box_629.swap23)

private theorem box_1377 : Fills 4 10 6 1 1 11 18 :=
  @Fills.splitB 4 5 5 6 0 1 0 1 11 10 8 (box_1097.swap23) (box_402.swap23)

private theorem box_1378 : Fills 9 10 6 1 1 25 43 :=
  @Fills.splitA 4 5 10 6 1 0 1 11 14 18 25 (box_1377) (box_727)

private theorem box_1379 : Fills 9 10 9 1 3 37 43 :=
  @Fills.splitC 9 10 3 6 0 1 2 1 12 25 43 (box_1376) (box_1378)

private theorem box_1380 : Fills 9 10 17 4 6 66 40 :=
  @Fills.splitC 9 10 8 9 3 1 3 3 29 37 40 (box_891) (box_1379)

private theorem box_1381 : Fills 9 12 9 3 3 35 49 :=
  @Fills.splitB 9 2 10 9 2 1 0 3 35 6 43 (box_737.swap23) (box_1379)

private theorem box_1382 : Fills 9 12 17 7 7 63 45 :=
  @Fills.splitC 9 12 8 9 4 3 4 3 28 35 45 (box_1345) (box_1381)

private theorem box_1383 : Fills 9 22 17 11 13 59 85 :=
  @Fills.splitB 9 10 12 17 4 7 6 7 59 40 45 (box_1380) (box_1382)

private theorem box_1384 : Fills 9 22 33 22 27 113 74 :=
  @Fills.splitC 9 22 16 17 11 11 14 13 54 59 74 (box_1375) (box_1383)

private theorem box_1385 : Fills 9 22 65 42 49 226 54 :=
  @Fills.splitC 9 22 32 33 20 22 22 27 113 113 54 (box_1353) (box_1384)

private theorem box_1386 : Fills 9 16 8 4 4 29 66 :=
  @Fills.splitB 9 8 8 8 2 2 2 2 29 33 33 (box_1107.swap23) (box_1107.swap23)

private theorem box_1387 : Fills 9 16 16 8 8 58 62 :=
  @Fills.splitC 9 16 8 8 4 4 4 4 29 29 62 (box_1386) (box_1386)

private theorem box_1388 : Fills 9 23 16 11 13 55 89 :=
  @Fills.splitB 9 7 16 16 3 8 5 8 55 27 62 (box_1348) (box_1387)

private theorem box_1389 : Fills 9 23 32 22 26 110 78 :=
  @Fills.splitC 9 23 16 16 11 11 13 13 55 55 78 (box_1388) (box_1388)

private theorem box_1390 : Fills 9 46 32 44 52 88 156 :=
  @Fills.splitB 9 23 23 32 22 22 26 26 88 78 78 (box_1389) (box_1389)

private theorem box_1391 : Fills 9 8 2 0 2 7 35 :=
  check_sound (decodeTree 32 63 8863598852964942912778621227214826790183844435171505201946298282132763550903666690444939809265457776781321718444933061669003954398617299516642941598589193782653858753958727845683354005095649112971018191550712456277907384664370927078212730517165137720645085389836892379375829122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1392 : Fills 9 8 2 1 1 6 35 :=
  check_sound (decodeTree 32 63 240497143324833766845980629610347344894010644305112419858430089646772623852093186848907882612085198553959340370219235678409548943261886386757598247983620176485988723626516171358059248030179687011704341376269439371791746202429245807486857753179127465761669250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1393 : Fills 9 16 2 1 3 6 70 :=
  @Fills.splitB 9 8 8 2 0 1 2 1 6 35 35 (box_1391) (box_1392)

private theorem box_1394 : Fills 4 8 6 0 2 11 16 :=
  @Fills.splitB 4 4 4 6 0 0 1 1 11 8 8 (box_76.swap23) (box_76.swap23)

private theorem box_1395 : Fills 9 8 6 1 1 24 35 :=
  @Fills.splitA 4 5 8 6 0 1 1 11 13 16 19 (box_1394) (box_829.swap23)

private theorem box_1396 : Fills 9 8 14 2 2 57 34 :=
  @Fills.splitC 9 8 6 8 1 1 1 1 24 33 34 (box_1395) (box_1367)

private theorem box_1397 : Fills 9 8 14 4 2 55 31 :=
  @Fills.splitC 9 8 6 8 2 2 0 2 24 31 31 (box_830.swap23) (box_1107.swap23)

private theorem box_1398 : Fills 9 16 14 6 4 53 65 :=
  @Fills.splitB 9 8 8 14 2 4 2 2 53 34 31 (box_1396) (box_1397)

private theorem box_1399 : Fills 9 16 16 7 7 59 64 :=
  @Fills.splitC 9 16 2 14 1 6 3 4 6 53 64 (box_1393) (box_1398)

private theorem box_1400 : Fills 9 23 16 10 12 56 91 :=
  @Fills.splitB 9 7 16 16 3 7 5 7 56 27 64 (box_1348) (box_1399)

private theorem box_1401 : Fills 2 7 8 0 4 8 6 :=
  check_sound (decodeTree 8 63 3130133645397634412911030857189816683128212173849375160933395819882264343324947509319461437648806695713667736304168364750754187989415460741170212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1402 : Fills 7 3 4 0 0 12 12 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134466835569447705533367658678175033370).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1403 : Fills 7 4 4 1 1 11 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475157884094071600239846203410392357913872986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1404 : Fills 7 7 4 1 1 11 24 :=
  @Fills.splitB 7 3 4 4 0 1 0 1 11 12 12 (box_1402) (box_1403)

private theorem box_1405 : Fills 7 7 8 2 2 22 23 :=
  @Fills.splitC 7 7 4 4 1 1 1 1 11 11 23 (box_1404) (box_1404)

private theorem box_1406 : Fills 9 7 8 2 2 30 29 :=
  @Fills.splitA 2 7 7 8 0 2 2 8 22 6 23 (box_1401) (box_1405)

private theorem box_1407 : Fills 9 13 8 4 4 28 53 :=
  @Fills.splitB 9 6 7 8 2 2 2 2 28 24 29 (box_1344) (box_1406)

private theorem box_1408 : Fills 9 3 5 3 0 15 9 :=
  check_sound (decodeTree 8 63 662670196355931124468896095277810107003972465091012713813923786013666215175252194014475286974625079965622663185286581349410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1409 : Fills 9 3 9 3 0 35 9 :=
  @Fills.splitC 9 3 4 5 0 3 0 0 20 15 9 (box_1239) (box_1408)

private theorem box_1410 : Fills 9 10 4 0 0 18 45 :=
  @Fills.splitB 9 4 6 4 0 0 0 0 18 18 27 (box_909) (box_775)

private theorem box_1411 : Fills 9 10 5 1 2 19 44 :=
  @Fills.splitB 9 5 5 5 0 1 0 2 19 25 19 (box_1319.swap23) (box_1252)

private theorem box_1412 : Fills 9 10 9 1 2 37 44 :=
  @Fills.splitC 9 10 4 5 0 1 0 2 18 19 44 (box_1410) (box_1411)

private theorem box_1413 : Fills 9 13 9 4 2 34 53 :=
  @Fills.splitB 9 3 10 9 3 1 0 2 34 9 44 (box_1409) (box_1412)

private theorem box_1414 : Fills 9 13 17 8 6 62 49 :=
  @Fills.splitC 9 13 8 9 4 4 4 2 28 34 49 (box_1407) (box_1413)

private theorem box_1415 : Fills 9 23 17 12 12 58 89 :=
  @Fills.splitB 9 10 13 17 4 8 6 6 58 40 49 (box_1380) (box_1414)

private theorem box_1416 : Fills 9 23 33 22 24 114 79 :=
  @Fills.splitC 9 23 16 17 10 12 12 12 56 58 79 (box_1400) (box_1415)

private theorem box_1417 : Fills 9 16 5 3 2 18 66 :=
  @Fills.splitB 9 2 14 5 0 3 2 0 18 6 60 (box_1171.swap23) (box_697)

private theorem box_1418 : Fills 3 9 6 0 3 9 12 :=
  check_sound (decodeTree 8 63 7251447488452862831813901889531420582916396021280491088468962377520399409187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1419 : Fills 9 9 6 0 3 25 39 :=
  @Fills.splitA 3 6 9 6 0 0 3 9 16 12 27 (box_1418) (box_560.swap23)

private theorem box_1420 : Fills 9 9 11 3 4 42 36 :=
  @Fills.splitC 9 9 5 6 3 0 1 3 17 25 36 (box_1295.swap23) (box_1419)

private theorem box_1421 : Fills 9 16 11 6 7 39 63 :=
  @Fills.splitB 9 7 9 11 3 3 3 4 39 27 36 (box_1095) (box_1420)

private theorem box_1422 : Fills 9 16 16 9 9 57 60 :=
  @Fills.splitC 9 16 5 11 3 6 2 7 18 39 60 (box_1417) (box_1421)

private theorem box_1423 : Fills 9 23 16 12 14 54 87 :=
  @Fills.splitB 9 7 16 16 3 9 5 9 54 27 60 (box_1348) (box_1422)

private theorem box_1424 : Fills 9 11 8 4 4 28 43 :=
  @Fills.splitB 9 5 6 8 2 2 2 2 28 19 24 (box_883) (box_1344)

private theorem box_1425 : Fills 9 11 9 2 4 36 45 :=
  @Fills.splitB 9 2 9 9 2 0 0 4 36 6 39 (box_737.swap23) (box_777.swap23)

private theorem box_1426 : Fills 9 11 17 6 8 64 41 :=
  @Fills.splitC 9 11 8 9 4 2 4 4 28 36 41 (box_1424) (box_1425)

private theorem box_1427 : Fills 9 23 17 13 15 57 86 :=
  @Fills.splitB 9 11 12 17 6 7 8 7 57 41 45 (box_1426) (box_1382)

private theorem box_1428 : Fills 9 23 33 25 29 111 74 :=
  @Fills.splitC 9 23 16 17 12 13 14 15 54 57 74 (box_1423) (box_1427)

private theorem box_1429 : Fills 9 46 33 47 53 89 153 :=
  @Fills.splitB 9 23 23 33 22 25 24 29 89 79 74 (box_1416) (box_1428)

private theorem box_1430 : Fills 9 46 65 91 105 177 109 :=
  @Fills.splitC 9 46 32 33 44 47 52 53 88 89 109 (box_1390) (box_1429)

private theorem box_1431 : Fills 9 68 65 133 154 135 163 :=
  @Fills.splitB 9 22 46 65 42 91 49 105 135 54 109 (box_1385) (box_1430)

private theorem box_1432 : Fills 9 8 16 4 4 62 31 :=
  @Fills.splitC 9 8 8 8 2 2 2 2 31 31 31 (box_1107.swap23) (box_1107.swap23)

private theorem box_1433 : Fills 9 9 16 6 4 60 33 :=
  @Fills.splitC 9 9 8 8 3 3 2 2 30 30 33 (box_1349) (box_1349)

private theorem box_1434 : Fills 9 17 16 10 8 56 64 :=
  @Fills.splitB 9 8 9 16 4 6 4 4 56 31 33 (box_1432) (box_1433)

private theorem box_1435 : Fills 9 17 32 20 16 112 54 :=
  @Fills.splitC 9 17 16 16 10 10 8 8 56 56 54 (box_1434) (box_1434)

private theorem box_1436 : Fills 4 8 4 2 1 6 12 :=
  check_sound (decodeTree 16 63 286475284663383513482450320031235855381451893068088788503737716758630090302669256418037089188209332115201747625486665696523503039851228727767256033487266428777083403306030942343127916098355267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1437 : Fills 4 8 8 2 3 14 12 :=
  @Fills.splitC 4 8 4 4 0 2 2 1 8 6 12 (box_380) (box_1436)

private theorem box_1438 : Fills 5 4 4 0 1 7 12 :=
  check_sound (decodeTree 8 63 113409550037224443206649076047441880200777399582775936978355883936297533450).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1439 : Fills 5 8 4 0 5 7 20 :=
  @Fills.splitB 5 4 4 4 0 0 1 4 7 12 8 (box_1438) (box_903.swap23)

private theorem box_1440 : Fills 5 8 8 0 5 17 20 :=
  @Fills.splitC 5 8 4 4 0 0 0 5 10 7 20 (box_813.swap23) (box_1439)

private theorem box_1441 : Fills 9 8 8 2 3 31 32 :=
  @Fills.splitA 4 5 8 8 2 0 3 14 17 12 20 (box_1437) (box_1440)

private theorem box_1442 : Fills 4 8 4 0 4 6 16 :=
  check_sound (decodeTree 16 63 57603670666750199628090029050003055795198045841360258102816887886466926961196733856070808904850411671533648364894928820792497354205940422680328944046102331099979843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1443 : Fills 4 8 8 0 6 13 16 :=
  @Fills.splitC 4 8 4 4 0 0 2 4 7 6 16 (box_57) (box_1442)

private theorem box_1444 : Fills 5 8 8 3 3 16 15 :=
  @Fills.splitC 5 8 4 4 2 1 2 1 7 9 15 (box_905) (box_707)

private theorem box_1445 : Fills 9 8 8 3 3 29 31 :=
  @Fills.splitA 4 5 8 8 0 3 3 13 16 16 15 (box_1443) (box_1444)

private theorem box_1446 : Fills 9 8 16 5 6 60 29 :=
  @Fills.splitC 9 8 8 8 2 3 3 3 31 29 29 (box_1441) (box_1445)

private theorem box_1447 : Fills 9 9 11 4 2 41 36 :=
  @Fills.splitC 9 9 5 6 1 3 2 0 19 22 36 (box_1253.swap23) (box_750)

private theorem box_1448 : Fills 9 9 16 5 4 60 35 :=
  @Fills.splitC 9 9 5 11 1 4 2 2 19 41 35 (box_1253.swap23) (box_1447)

private theorem box_1449 : Fills 9 17 16 10 10 55 64 :=
  @Fills.splitB 9 8 9 16 5 5 6 4 55 29 35 (box_1446) (box_1448)

private theorem box_1450 : Fills 9 7 16 2 5 65 28 :=
  @Fills.splitC 9 7 5 11 1 1 2 3 19 46 28 (box_627) (box_1208.swap23)

private theorem box_1451 : Fills 9 17 16 5 10 62 69 :=
  @Fills.splitB 9 7 10 16 2 3 5 5 62 28 41 (box_1450) (box_1341)

private theorem box_1452 : Fills 9 17 32 15 20 117 59 :=
  @Fills.splitC 9 17 16 16 10 5 10 10 55 62 59 (box_1449) (box_1451)

private theorem box_1453 : Fills 9 34 32 35 36 97 113 :=
  @Fills.splitB 9 17 17 32 20 15 16 20 97 54 59 (box_1435) (box_1452)

private theorem box_1454 : Fills 9 16 8 3 3 31 67 :=
  @Fills.splitB 9 8 8 8 2 1 2 1 31 32 35 (box_710) (box_1367)

private theorem box_1455 : Fills 9 16 16 7 7 60 63 :=
  @Fills.splitC 9 16 8 8 4 3 4 3 29 31 63 (box_1386) (box_1454)

private theorem box_1456 : Fills 9 8 4 0 0 18 36 :=
  @Fills.splitA 4 5 8 4 0 0 0 8 10 16 20 (box_442) (box_813.swap23)

private theorem box_1457 : Fills 4 8 5 0 4 8 16 :=
  check_sound (decodeTree 16 63 16213991859371810619661879719588860638069006263290602687737822044568892681920947468612756956539799112392561265538021210538663649386910773023019410867577071092218616119995631411267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1458 : Fills 9 8 5 0 4 18 36 :=
  @Fills.splitA 4 5 8 5 0 0 4 8 10 16 20 (box_1457) (box_816.swap23)

private theorem box_1459 : Fills 9 8 9 0 4 36 36 :=
  @Fills.splitC 9 8 4 5 0 0 0 4 18 18 36 (box_1456) (box_1458)

private theorem box_1460 : Fills 9 8 4 2 2 13 32 :=
  @Fills.splitA 4 5 8 4 0 2 2 6 7 16 16 (box_1442) (box_905)

private theorem box_1461 : Fills 5 8 5 1 2 10 19 :=
  @Fills.splitB 5 2 6 5 1 0 0 2 10 4 15 (box_548) (box_625)

private theorem box_1462 : Fills 9 8 5 2 1 19 32 :=
  @Fills.splitA 4 5 8 5 1 1 1 9 10 13 19 (box_764.swap23) (box_1461)

private theorem box_1463 : Fills 9 8 9 4 3 32 30 :=
  @Fills.splitC 9 8 4 5 2 2 2 1 13 19 30 (box_1460) (box_1462)

private theorem box_1464 : Fills 9 16 9 4 7 32 66 :=
  @Fills.splitB 9 8 8 9 0 4 4 3 32 36 30 (box_1459) (box_1463)

private theorem box_1465 : Fills 9 16 17 8 11 61 62 :=
  @Fills.splitC 9 16 8 9 4 4 4 7 29 32 62 (box_1386) (box_1464)

private theorem box_1466 : Fills 9 16 33 15 18 121 55 :=
  @Fills.splitC 9 16 16 17 7 8 7 11 60 61 55 (box_1455) (box_1465)

private theorem box_1467 : Fills 9 4 9 0 2 36 18 :=
  @Fills.splitC 9 4 4 5 0 0 0 2 18 18 18 (box_909) (box_662)

private theorem box_1468 : Fills 9 4 9 0 3 36 17 :=
  @Fills.splitC 9 4 3 6 0 0 1 2 12 24 17 (box_832.swap23) (box_1081.swap23)

private theorem box_1469 : Fills 9 8 9 0 5 36 35 :=
  @Fills.splitB 9 4 4 9 0 0 2 3 36 18 17 (box_1467) (box_1468)

private theorem box_1470 : Fills 9 8 15 2 5 60 33 :=
  @Fills.splitC 9 8 6 9 2 0 0 5 24 36 33 (box_830.swap23) (box_1469)

private theorem box_1471 : Fills 4 5 3 1 1 5 7 :=
  check_sound (decodeTree 8 63 210515179295604705753348493554446377290304561688378835500351507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1472 : Fills 4 5 7 3 2 11 5 :=
  @Fills.splitC 4 5 3 4 1 2 1 1 5 6 5 (box_1471) (box_1309.swap23)

private theorem box_1473 : Fills 4 5 7 0 0 14 10 :=
  @Fills.splitC 4 5 3 4 0 0 0 0 6 8 10 (box_129.swap23) (box_763)

private theorem box_1474 : Fills 4 10 7 3 2 11 15 :=
  @Fills.splitB 4 5 5 7 3 0 2 0 11 5 10 (box_1472) (box_1473)

private theorem box_1475 : Fills 5 10 7 0 5 15 25 :=
  @Fills.splitB 5 4 6 7 0 0 2 3 15 10 15 (box_72.swap23) (box_313.swap23)

private theorem box_1476 : Fills 9 10 7 3 2 26 40 :=
  @Fills.splitA 4 5 10 7 3 0 2 11 15 15 25 (box_1474) (box_1475)

private theorem box_1477 : Fills 9 4 8 4 0 29 12 :=
  @Fills.splitA 4 5 4 8 2 2 0 13 16 5 7 (box_760) (box_905.swap23)

private theorem box_1478 : Fills 9 10 8 4 2 29 39 :=
  @Fills.splitB 9 4 6 8 4 0 0 2 29 12 27 (box_1477) (box_1174)

private theorem box_1479 : Fills 9 10 15 7 4 55 36 :=
  @Fills.splitC 9 10 7 8 3 4 2 2 26 29 36 (box_1476) (box_1478)

private theorem box_1480 : Fills 9 18 15 9 9 53 69 :=
  @Fills.splitB 9 8 10 15 2 7 5 4 53 33 36 (box_1470) (box_1479)

private theorem box_1481 : Fills 9 9 8 3 3 29 36 :=
  @Fills.splitB 9 4 5 8 1 2 1 2 29 17 19 (box_959.swap23) (box_883)

private theorem box_1482 : Fills 9 18 8 6 6 26 72 :=
  @Fills.splitB 9 9 9 8 3 3 3 3 26 36 36 (box_1481) (box_1481)

private theorem box_1483 : Fills 9 8 8 1 1 34 34 :=
  @Fills.splitA 4 5 8 8 0 1 1 15 19 16 18 (box_1365) (box_1366.swap23)

private theorem box_1484 : Fills 9 8 10 1 3 41 34 :=
  @Fills.splitC 9 8 2 8 0 1 2 1 7 34 34 (box_1391) (box_1483)

private theorem box_1485 : Fills 9 10 10 2 4 40 41 :=
  @Fills.splitC 9 10 5 5 1 1 2 2 20 20 41 (box_1068) (box_1068)

private theorem box_1486 : Fills 9 18 10 3 7 39 75 :=
  @Fills.splitB 9 8 10 10 1 2 3 4 39 34 41 (box_1484) (box_1485)

private theorem box_1487 : Fills 9 18 18 9 13 65 69 :=
  @Fills.splitC 9 18 8 10 6 3 6 7 26 39 69 (box_1482) (box_1486)

private theorem box_1488 : Fills 9 18 33 18 22 118 60 :=
  @Fills.splitC 9 18 15 18 9 9 9 13 53 65 60 (box_1480) (box_1487)

private theorem box_1489 : Fills 9 34 33 33 40 103 115 :=
  @Fills.splitB 9 16 18 33 15 18 18 22 103 55 60 (box_1466) (box_1488)

private theorem box_1490 : Fills 9 34 65 68 76 200 80 :=
  @Fills.splitC 9 34 32 33 35 33 36 40 97 103 80 (box_1453) (box_1489)

private theorem box_1491 : Fills 9 16 32 16 16 116 54 :=
  @Fills.splitC 9 16 16 16 8 8 8 8 58 58 54 (box_1387) (box_1387)

private theorem box_1492 : Fills 9 11 15 5 7 57 42 :=
  @Fills.splitC 9 11 7 8 1 4 3 4 29 28 42 (box_1208) (box_1424)

private theorem box_1493 : Fills 9 19 15 7 12 55 75 :=
  @Fills.splitB 9 8 11 15 2 5 5 7 55 33 42 (box_1470) (box_1492)

private theorem box_1494 : Fills 9 4 2 1 1 6 13 :=
  check_sound (decodeTree 8 63 3784968332538096989856149731830504058231536353528832499365924367321980652348962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1495 : Fills 9 5 2 1 0 6 23 :=
  check_sound (decodeTree 16 63 39402652046178282935655081088003416369017882369116443928229703625492683062211367977610731946264088396853066770227266).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1496 : Fills 9 9 2 2 1 5 36 :=
  @Fills.splitB 9 4 5 2 1 1 1 0 5 13 23 (box_1494) (box_1495)

private theorem box_1497 : Fills 9 9 15 6 4 57 32 :=
  @Fills.splitC 9 9 2 13 2 4 1 3 5 52 32 (box_1496) (box_745)

private theorem box_1498 : Fills 9 9 17 8 5 62 30 :=
  @Fills.splitC 9 9 2 15 2 6 1 4 5 57 30 (box_1496) (box_1497)

private theorem box_1499 : Fills 9 19 17 12 11 58 70 :=
  @Fills.splitB 9 9 10 17 8 4 5 6 58 30 40 (box_1498) (box_1380)

private theorem box_1500 : Fills 9 19 32 19 23 113 63 :=
  @Fills.splitC 9 19 15 17 7 12 12 11 55 58 63 (box_1493) (box_1499)

private theorem box_1501 : Fills 9 35 32 35 39 97 117 :=
  @Fills.splitB 9 16 19 32 16 19 16 23 97 54 63 (box_1491) (box_1500)

private theorem box_1502 : Fills 9 8 8 2 3 30 33 :=
  @Fills.splitA 4 5 8 8 2 0 3 13 17 13 20 (box_1369) (box_1440)

private theorem box_1503 : Fills 9 17 8 5 6 27 69 :=
  @Fills.splitB 9 8 9 8 2 3 3 3 27 33 36 (box_1502) (box_1481)

private theorem box_1504 : Fills 9 9 3 0 2 12 39 :=
  @Fills.splitB 9 4 5 3 0 0 1 1 12 17 22 (box_832.swap23) (box_629.swap23)

private theorem box_1505 : Fills 9 9 9 0 5 37 39 :=
  @Fills.splitC 9 9 3 6 0 0 2 3 12 25 39 (box_1504) (box_1419)

private theorem box_1506 : Fills 9 17 9 4 6 33 70 :=
  @Fills.splitB 9 8 9 9 4 0 1 5 33 31 39 (box_831.swap23) (box_1505)

private theorem box_1507 : Fills 9 17 17 9 12 60 65 :=
  @Fills.splitC 9 17 8 9 5 4 6 6 27 33 65 (box_1503) (box_1506)

private theorem box_1508 : Fills 9 17 33 14 22 122 60 :=
  @Fills.splitC 9 17 16 17 5 9 10 12 62 60 60 (box_1451) (box_1507)

private theorem box_1509 : Fills 9 35 33 32 44 104 120 :=
  @Fills.splitB 9 17 18 33 14 18 22 22 104 60 60 (box_1508) (box_1488)

private theorem box_1510 : Fills 9 35 65 67 83 201 85 :=
  @Fills.splitC 9 35 32 33 35 32 39 44 97 104 85 (box_1501) (box_1509)

private theorem box_1511 : Fills 9 69 65 135 159 133 165 :=
  @Fills.splitB 9 34 35 65 68 67 76 83 133 80 85 (box_1490) (box_1510)

private theorem box_1512 : Fills 9 137 65 268 313 0 328 :=
  @Fills.splitB 9 68 69 65 133 135 154 159 0 163 165 (box_1431) (box_1511)

private theorem box_1513 : Fills 4 4 5 3 1 7 3 :=
  check_sound (decodeTree 8 63 432624544500591316400425161412763934149480815655936446869735545098260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1514 : Fills 4 8 5 3 1 7 11 :=
  @Fills.splitB 4 4 4 5 3 0 1 0 7 3 8 (box_1513) (box_763.swap23)

private theorem box_1515 : Fills 5 3 5 1 2 8 6 :=
  check_sound (decodeTree 8 63 6292450694681187186622347542739643827695998146562400859666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1516 : Fills 5 5 5 0 1 9 15 :=
  check_sound (decodeTree 8 63 36803503148530125288618685004932244794245977119608383581544564234416517296322277888415648390842088721858580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1517 : Fills 5 8 5 1 3 8 21 :=
  @Fills.splitB 5 3 5 5 1 0 2 1 8 6 15 (box_1515) (box_1516)

private theorem box_1518 : Fills 9 8 5 4 0 15 32 :=
  @Fills.splitA 4 5 8 5 3 1 0 7 8 11 21 (box_1514) (box_1517)

private theorem box_1519 : Fills 9 8 9 4 0 33 32 :=
  @Fills.splitC 9 8 4 5 0 4 0 0 18 15 32 (box_1456) (box_1518)

private theorem box_1520 : Fills 4 4 5 0 3 7 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400878300723743325085453890068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1521 : Fills 4 8 5 0 6 7 16 :=
  @Fills.splitB 4 4 4 5 0 0 3 3 7 8 8 (box_1520) (box_1520)

private theorem box_1522 : Fills 5 3 5 1 0 8 8 :=
  check_sound (decodeTree 8 63 432624544500591316399499937731009098093973473338152275225962611294228).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1523 : Fills 5 5 5 0 5 9 11 :=
  check_sound (decodeTree 8 63 45538500772496019505698887861059699264648154084037724659165737210390411960027371841744068437718564301971586010839711500421123124381714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1524 : Fills 5 8 5 1 5 8 19 :=
  @Fills.splitB 5 3 5 5 1 0 0 5 8 8 11 (box_1522) (box_1523)

private theorem box_1525 : Fills 9 8 5 1 5 15 35 :=
  @Fills.splitA 4 5 8 5 0 1 5 7 8 16 19 (box_1521) (box_1524)

private theorem box_1526 : Fills 9 8 9 1 5 33 35 :=
  @Fills.splitC 9 8 4 5 0 1 0 5 18 15 35 (box_1456) (box_1525)

private theorem box_1527 : Fills 9 8 18 5 5 66 31 :=
  @Fills.splitC 9 8 9 9 4 1 0 5 33 33 31 (box_1519) (box_1526)

private theorem box_1528 : Fills 9 8 36 10 10 132 26 :=
  @Fills.splitC 9 8 18 18 5 5 5 5 66 66 26 (box_1527) (box_1527)

private theorem box_1529 : Fills 9 8 18 4 4 69 32 :=
  @Fills.splitC 9 8 9 9 4 0 0 4 33 36 32 (box_1519) (box_1459)

private theorem box_1530 : Fills 9 8 36 9 9 135 27 :=
  @Fills.splitC 9 8 18 18 4 5 4 5 69 66 27 (box_1529) (box_1527)

private theorem box_1531 : Fills 9 8 72 19 19 267 17 :=
  @Fills.splitC 9 8 36 36 10 9 10 9 132 135 17 (box_1528) (box_1530)

private theorem box_1532 : Fills 9 2 9 0 1 36 9 :=
  check_sound (decodeTree 32 63 9076308218314391844122690699066493043450764562469006836731005720305659405428298828784345326746630138421616697748397929730487632421027372108871283213286178365645660842657168357229145891482195639504485910903931217926723343591307298253559318496646316295103436792390128595890549555332).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1533 : Fills 9 1 9 0 0 36 5 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1534 : Fills 9 3 9 0 1 36 14 :=
  @Fills.splitB 9 1 2 9 0 0 0 1 36 5 9 (box_1533) (box_1532)

private theorem box_1535 : Fills 9 5 9 0 2 36 23 :=
  @Fills.splitB 9 2 3 9 0 0 1 1 36 9 14 (box_1532) (box_1534)

private theorem box_1536 : Fills 9 9 9 0 4 36 41 :=
  @Fills.splitB 9 4 5 9 0 0 2 2 36 18 23 (box_1467) (box_1535)

private theorem box_1537 : Fills 9 9 17 2 6 66 39 :=
  @Fills.splitC 9 9 8 9 2 0 2 4 30 36 39 (box_1283.swap23) (box_1536)

private theorem box_1538 : Fills 9 9 4 1 1 15 40 :=
  @Fills.splitB 9 4 5 4 0 1 0 1 15 20 20 (box_1054.swap23) (box_1067.swap23)

private theorem box_1539 : Fills 9 2 7 3 1 24 3 :=
  check_sound (decodeTree 16 63 1352842486745068068311264041966430213943432643081051649316695078335841668650061730804685567839865992423495889555974442470497491877630407086993048244861894223297299682986340143776180537307002185801170263669047742530).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1540 : Fills 9 9 7 4 1 23 37 :=
  @Fills.splitB 9 2 7 7 3 1 1 0 23 3 34 (box_1539) (box_1237.swap23)

private theorem box_1541 : Fills 9 9 11 5 2 38 36 :=
  @Fills.splitC 9 9 4 7 1 4 1 1 15 23 36 (box_1538) (box_1540)

private theorem box_1542 : Fills 9 9 19 7 4 68 34 :=
  @Fills.splitC 9 9 8 11 2 5 2 2 30 38 34 (box_1283.swap23) (box_1541)

private theorem box_1543 : Fills 9 9 36 9 10 134 32 :=
  @Fills.splitC 9 9 17 19 2 7 6 4 66 68 32 (box_1537) (box_1542)

private theorem box_1544 : Fills 9 9 72 18 20 268 23 :=
  @Fills.splitC 9 9 36 36 9 9 10 10 134 134 23 (box_1543) (box_1543)

private theorem box_1545 : Fills 9 6 5 3 2 13 24 :=
  @Fills.splitA 4 5 6 5 1 2 2 6 7 11 13 (box_718.swap23) (box_912.swap23)

private theorem box_1546 : Fills 9 6 9 3 2 31 24 :=
  @Fills.splitC 9 6 4 5 0 3 0 2 18 13 24 (box_775) (box_1545)

private theorem box_1547 : Fills 9 6 18 3 3 70 24 :=
  @Fills.splitC 9 6 9 9 3 0 2 1 31 39 24 (box_1546) (box_776)

private theorem box_1548 : Fills 9 6 5 0 3 18 27 :=
  @Fills.splitA 4 5 6 5 0 0 3 8 10 12 15 (box_557) (box_487)

private theorem box_1549 : Fills 9 6 9 0 3 36 27 :=
  @Fills.splitC 9 6 4 5 0 0 0 3 18 18 27 (box_775) (box_1548)

private theorem box_1550 : Fills 9 6 18 3 5 67 24 :=
  @Fills.splitC 9 6 9 9 3 0 2 3 31 36 24 (box_1546) (box_1549)

private theorem box_1551 : Fills 9 6 36 6 8 137 21 :=
  @Fills.splitC 9 6 18 18 3 3 3 5 70 67 21 (box_1547) (box_1550)

private theorem box_1552 : Fills 9 6 72 12 16 274 15 :=
  @Fills.splitC 9 6 36 36 6 6 8 8 137 137 15 (box_1551) (box_1551)

private theorem box_1553 : Fills 4 4 7 1 4 12 5 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990632267054752710974757758910426523221820085443446652408673422093910604516625869033960791478754715657185117276).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1554 : Fills 9 4 7 3 2 24 12 :=
  @Fills.splitA 4 5 4 7 1 2 2 12 12 5 7 (box_1553) (box_505.swap23)

private theorem box_1555 : Fills 9 11 7 4 2 23 46 :=
  @Fills.splitB 9 4 7 7 3 1 2 0 23 12 34 (box_1554) (box_1237.swap23)

private theorem box_1556 : Fills 9 11 17 6 6 61 44 :=
  @Fills.splitC 9 11 7 10 4 2 2 4 23 38 44 (box_1555) (box_1323.swap23)

private theorem box_1557 : Fills 9 22 17 12 12 55 88 :=
  @Fills.splitB 9 11 11 17 6 6 6 6 55 44 44 (box_1556) (box_1556)

private theorem box_1558 : Fills 9 18 8 5 5 27 75 :=
  @Fills.splitB 9 9 9 8 2 3 2 3 27 39 36 (box_1283.swap23) (box_1481)

private theorem box_1559 : Fills 9 18 10 4 8 36 76 :=
  @Fills.splitB 9 9 9 10 2 2 4 4 36 38 38 (box_1254.swap23) (box_1254.swap23)

private theorem box_1560 : Fills 9 18 18 9 13 63 71 :=
  @Fills.splitC 9 18 8 10 5 4 5 8 27 36 71 (box_1558) (box_1559)

private theorem box_1561 : Fills 9 20 18 9 13 63 81 :=
  @Fills.splitB 9 2 18 18 0 9 0 13 63 10 71 (box_1260.swap23) (box_1560)

private theorem box_1562 : Fills 9 22 18 9 13 63 91 :=
  @Fills.splitB 9 2 20 18 0 9 0 13 63 10 81 (box_1260.swap23) (box_1561)

private theorem box_1563 : Fills 9 22 35 21 25 118 79 :=
  @Fills.splitC 9 22 17 18 12 9 12 13 55 63 79 (box_1557) (box_1562)

private theorem box_1564 : Fills 4 6 8 0 2 12 14 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583694963175918991131947040909954110431321804883046788192719073565561722457625307574670722963879194484730017317913211359914638529126948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1565 : Fills 9 6 8 1 1 31 27 :=
  @Fills.splitA 4 5 6 8 0 1 1 12 19 14 13 (box_1564) (box_829)

private theorem box_1566 : Fills 9 12 8 3 3 29 51 :=
  @Fills.splitB 9 6 6 8 2 1 2 1 29 24 27 (box_1344) (box_1565)

private theorem box_1567 : Fills 9 12 16 6 6 58 48 :=
  @Fills.splitC 9 12 8 8 3 3 3 3 29 29 48 (box_1566) (box_1566)

private theorem box_1568 : Fills 9 13 8 3 3 29 56 :=
  @Fills.splitB 9 6 7 8 1 2 1 2 29 27 29 (box_1565) (box_1406)

private theorem box_1569 : Fills 9 13 16 6 6 58 53 :=
  @Fills.splitC 9 13 8 8 3 3 3 3 29 29 53 (box_1568) (box_1568)

private theorem box_1570 : Fills 9 25 16 12 12 52 101 :=
  @Fills.splitB 9 12 13 16 6 6 6 6 52 48 53 (box_1567) (box_1569)

private theorem box_1571 : Fills 3 7 3 0 1 3 13 :=
  check_sound (decodeTree 8 63 1535558859749254309111208940014681777991024830136606747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1572 : Fills 3 7 9 0 3 9 13 :=
  @Fills.splitC 3 7 3 6 0 0 1 2 3 6 13 (box_1571) (box_480)

private theorem box_1573 : Fills 6 7 9 1 2 25 19 :=
  @Fills.splitC 6 7 3 6 1 0 1 1 7 18 19 (box_1034) (box_14)

private theorem box_1574 : Fills 9 7 9 1 2 34 32 :=
  @Fills.splitA 3 6 7 9 0 1 2 9 25 13 19 (box_1572) (box_1573)

private theorem box_1575 : Fills 9 12 9 3 4 32 52 :=
  @Fills.splitB 9 5 7 9 2 1 2 2 32 20 32 (box_759.swap23) (box_1574)

private theorem box_1576 : Fills 5 6 5 0 0 10 18 :=
  check_sound (decodeTree 16 63 361584142856867406527103075818596049458235820724520213266950703389121749155863157379271113508173056582529996204260740646866113097802856962835610294142915067483426965134251594523730287854557095973837513498533979215043821619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1577 : Fills 9 6 5 0 0 20 30 :=
  @Fills.splitA 4 5 6 5 0 0 0 10 10 12 18 (box_1097) (box_1576)

private theorem box_1578 : Fills 9 6 10 0 0 40 30 :=
  @Fills.splitC 9 6 5 5 0 0 0 0 20 20 30 (box_1577) (box_1577)

private theorem box_1579 : Fills 9 12 10 2 4 38 53 :=
  @Fills.splitB 9 6 6 10 0 2 0 4 38 30 23 (box_1578) (box_1322.swap23)

private theorem box_1580 : Fills 9 12 19 5 8 70 50 :=
  @Fills.splitC 9 12 9 10 3 2 4 4 32 38 50 (box_1575) (box_1579)

private theorem box_1581 : Fills 4 6 6 2 2 9 9 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534833859072232786387183042050415254949412604869880203855272385523241350488236762021107972669550676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1582 : Fills 9 6 6 3 1 20 23 :=
  @Fills.splitA 4 5 6 6 2 1 1 9 11 9 14 (box_1581) (box_94.swap23)

private theorem box_1583 : Fills 7 2 6 0 2 17 6 :=
  check_sound (decodeTree 8 63 432623100422761695226795491323898362860926705805459023790985014295578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1584 : Fills 5 5 6 0 1 11 15 :=
  check_sound (decodeTree 8 63 173799629720806121590598343781122487495139001651070561915055370539639066663237038741594429633009213636980026763162044555774779420).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1585 : Fills 7 5 6 1 0 16 19 :=
  @Fills.splitA 2 5 5 6 1 0 0 5 11 4 15 (box_122.swap23) (box_1584)

private theorem box_1586 : Fills 7 7 6 1 2 16 25 :=
  @Fills.splitB 7 2 5 6 0 1 2 0 16 6 19 (box_1583) (box_1585)

private theorem box_1587 : Fills 9 7 6 1 2 22 31 :=
  @Fills.splitA 2 7 7 6 0 1 2 6 16 6 25 (box_6) (box_1586)

private theorem box_1588 : Fills 9 13 6 4 3 19 54 :=
  @Fills.splitB 9 6 7 6 3 1 1 2 19 23 31 (box_1582) (box_1587)

private theorem box_1589 : Fills 9 6 4 0 0 16 30 :=
  check_sound (decodeTree 16 63 353159225471247690619658908512270330619905973108630633245745705285498623271517882869968209697715862113714654918187778406052531781760735884304315336940007684849163303382527180451884512067742584979289595086594114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1590 : Fills 4 7 4 2 2 6 9 :=
  check_sound (decodeTree 8 63 68183923459795167810412572643652783161727140637279303871506706160573609988139393651798826144283).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1591 : Fills 9 7 4 4 0 12 24 :=
  @Fills.splitA 4 5 7 4 2 2 0 6 6 9 15 (box_1590) (box_596)

private theorem box_1592 : Fills 9 13 4 4 0 12 54 :=
  @Fills.splitB 9 6 7 4 0 4 0 0 12 30 24 (box_1589) (box_1591)

private theorem box_1593 : Fills 9 2 5 0 2 16 8 :=
  check_sound (decodeTree 8 63 9643152630717383031198866784379911082040652905320942246145262905292069220151842896331629588175782763670566226978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1594 : Fills 9 2 9 0 2 36 8 :=
  @Fills.splitC 9 2 4 5 0 0 0 2 20 16 8 (box_735.swap23) (box_1593)

private theorem box_1595 : Fills 9 3 9 0 2 36 13 :=
  @Fills.splitB 9 1 2 9 0 0 0 2 36 5 8 (box_1533) (box_1594)

private theorem box_1596 : Fills 9 7 9 0 4 36 31 :=
  @Fills.splitB 9 3 4 9 0 0 2 2 36 13 18 (box_1595) (box_1467)

private theorem box_1597 : Fills 9 13 9 0 7 36 58 :=
  @Fills.splitB 9 6 7 9 0 0 3 4 36 27 31 (box_1549) (box_1596)

private theorem box_1598 : Fills 9 13 13 4 7 48 54 :=
  @Fills.splitC 9 13 4 9 4 0 0 7 12 36 54 (box_1592) (box_1597)

private theorem box_1599 : Fills 9 13 19 8 10 67 50 :=
  @Fills.splitC 9 13 6 13 4 4 3 7 19 48 50 (box_1588) (box_1598)

private theorem box_1600 : Fills 9 25 19 13 18 62 100 :=
  @Fills.splitB 9 12 13 19 5 8 8 10 62 50 50 (box_1580) (box_1599)

private theorem box_1601 : Fills 9 25 35 25 30 114 88 :=
  @Fills.splitC 9 25 16 19 12 13 12 18 52 62 88 (box_1570) (box_1600)

private theorem box_1602 : Fills 9 47 35 46 55 93 167 :=
  @Fills.splitB 9 22 25 35 21 25 25 30 93 79 88 (box_1563) (box_1601)

private theorem box_1603 : Fills 5 6 3 0 0 6 18 :=
  check_sound (decodeTree 16 63 2583038226081302005711134378302482158378148755949305800815088714676003703176724728799033865827646479909710987013988614195).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1604 : Fills 9 6 3 0 0 12 30 :=
  @Fills.splitA 4 5 6 3 0 0 0 6 6 12 18 (box_18.swap23) (box_1603)

private theorem box_1605 : Fills 9 11 3 0 0 12 55 :=
  @Fills.splitB 9 5 6 3 0 0 0 0 12 25 30 (box_1124.swap23) (box_1604)

private theorem box_1606 : Fills 9 6 3 3 0 9 20 :=
  check_sound (decodeTree 16 63 4563763618704584456655242229970087405452175420541595877828801541271868241818103784410496832545500876881957815048573948908353593019874300079202287357897088618645971447629482556696988177018007618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1607 : Fills 9 12 3 3 1 9 47 :=
  @Fills.splitB 9 6 6 3 3 0 0 1 9 20 27 (box_1606) (box_655)

private theorem box_1608 : Fills 9 23 3 3 1 9 102 :=
  @Fills.splitB 9 11 12 3 0 3 0 1 9 55 47 (box_1605) (box_1607)

private theorem box_1609 : Fills 9 11 5 1 2 19 49 :=
  @Fills.splitB 9 5 6 5 0 1 0 2 19 25 24 (box_1319.swap23) (box_1321.swap23)

private theorem box_1610 : Fills 9 11 6 3 1 21 47 :=
  @Fills.splitB 9 5 6 6 0 3 0 1 21 25 22 (box_1099.swap23) (box_1161.swap23)

private theorem box_1611 : Fills 9 11 11 4 3 40 46 :=
  @Fills.splitC 9 11 5 6 1 3 2 1 19 21 46 (box_1609) (box_1610)

private theorem box_1612 : Fills 9 11 16 5 5 59 45 :=
  @Fills.splitC 9 11 5 11 1 4 2 3 19 40 45 (box_1609) (box_1611)

private theorem box_1613 : Fills 9 12 5 1 2 19 54 :=
  @Fills.splitB 9 6 6 5 0 1 0 2 19 30 24 (box_1577) (box_1321.swap23)

private theorem box_1614 : Fills 5 6 6 0 0 12 18 :=
  @Fills.splitC 5 6 3 3 0 0 0 0 6 6 18 (box_1603) (box_1603)

private theorem box_1615 : Fills 9 6 6 0 0 24 30 :=
  @Fills.splitA 4 5 6 6 0 0 0 12 12 12 18 (box_741) (box_1614)

private theorem box_1616 : Fills 9 6 11 0 0 44 30 :=
  @Fills.splitC 9 6 5 6 0 0 0 0 20 24 30 (box_1577) (box_1615)

private theorem box_1617 : Fills 9 6 11 4 3 40 21 :=
  @Fills.splitC 9 6 5 6 1 3 2 1 19 21 21 (box_1321.swap23) (box_1161.swap23)

private theorem box_1618 : Fills 9 12 11 4 3 40 51 :=
  @Fills.splitB 9 6 6 11 0 4 0 3 40 30 21 (box_1616) (box_1617)

private theorem box_1619 : Fills 9 12 16 5 5 59 50 :=
  @Fills.splitC 9 12 5 11 1 4 2 3 19 40 50 (box_1613) (box_1618)

private theorem box_1620 : Fills 9 23 16 10 10 54 95 :=
  @Fills.splitB 9 11 12 16 5 5 5 5 54 45 50 (box_1612) (box_1619)

private theorem box_1621 : Fills 9 10 9 0 4 36 46 :=
  @Fills.splitB 9 5 5 9 0 0 2 2 36 23 23 (box_1535) (box_1535)

private theorem box_1622 : Fills 9 5 2 0 1 7 23 :=
  check_sound (decodeTree 16 63 39411670449696134455250176693495087423203004990104251876533219622823366744867808074033632550417885908672709400535106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1623 : Fills 9 5 9 2 1 33 21 :=
  @Fills.splitC 9 5 2 7 0 2 1 0 7 26 21 (box_1622) (box_1244.swap23)

private theorem box_1624 : Fills 9 10 9 4 2 31 42 :=
  @Fills.splitB 9 5 5 9 2 2 1 1 31 21 21 (box_1623) (box_1623)

private theorem box_1625 : Fills 9 10 18 4 6 67 42 :=
  @Fills.splitC 9 10 9 9 0 4 4 2 36 31 42 (box_1621) (box_1624)

private theorem box_1626 : Fills 7 3 7 0 0 21 12 :=
  @Fills.splitC 7 3 3 4 0 0 0 0 9 12 12 (box_692) (box_1402)

private theorem box_1627 : Fills 7 6 7 0 1 21 23 :=
  @Fills.splitB 7 3 3 7 0 0 0 1 21 12 11 (box_1626) (box_481.swap23)

private theorem box_1628 : Fills 9 6 7 1 0 27 28 :=
  @Fills.splitA 2 7 6 7 1 0 0 6 21 5 23 (box_11.swap23) (box_1627)

private theorem box_1629 : Fills 9 6 10 1 1 38 28 :=
  @Fills.splitC 9 6 3 7 0 1 1 0 11 27 28 (box_739.swap23) (box_1628)

private theorem box_1630 : Fills 9 7 10 3 4 36 27 :=
  @Fills.splitC 9 7 5 5 2 1 2 2 17 19 27 (box_1204.swap23) (box_627)

private theorem box_1631 : Fills 9 13 10 4 5 35 55 :=
  @Fills.splitB 9 6 7 10 1 3 1 4 35 28 27 (box_1629) (box_1630)

private theorem box_1632 : Fills 9 13 18 7 8 64 52 :=
  @Fills.splitC 9 13 8 10 3 4 3 5 29 35 52 (box_1568) (box_1631)

private theorem box_1633 : Fills 9 23 18 11 14 60 94 :=
  @Fills.splitB 9 10 13 18 4 7 6 8 60 42 52 (box_1625) (box_1632)

private theorem box_1634 : Fills 9 23 34 21 24 114 84 :=
  @Fills.splitC 9 23 16 18 10 11 10 14 54 60 84 (box_1620) (box_1633)

private theorem box_1635 : Fills 9 23 37 24 25 123 81 :=
  @Fills.splitC 9 23 3 34 3 21 1 24 9 114 81 (box_1608) (box_1634)

private theorem box_1636 : Fills 9 11 8 3 3 29 46 :=
  @Fills.splitB 9 5 6 8 1 2 1 2 29 22 24 (box_890) (box_1344)

private theorem box_1637 : Fills 9 5 10 1 2 38 22 :=
  @Fills.splitC 9 5 2 8 0 1 1 1 7 31 22 (box_1622) (box_890)

private theorem box_1638 : Fills 9 6 4 1 1 15 25 :=
  @Fills.splitA 4 5 6 4 0 1 1 6 9 13 12 (box_38) (box_300)

private theorem box_1639 : Fills 9 6 10 4 2 35 22 :=
  @Fills.splitC 9 6 4 6 1 3 1 1 15 20 22 (box_1638) (box_1582)

private theorem box_1640 : Fills 9 11 10 5 4 34 44 :=
  @Fills.splitB 9 5 6 10 1 4 2 2 34 22 22 (box_1637) (box_1639)

private theorem box_1641 : Fills 9 11 18 8 7 63 41 :=
  @Fills.splitC 9 11 8 10 3 5 3 4 29 34 41 (box_1636) (box_1640)

private theorem box_1642 : Fills 9 24 18 15 15 56 93 :=
  @Fills.splitB 9 11 13 18 8 7 7 8 56 41 52 (box_1641) (box_1632)

private theorem box_1643 : Fills 6 7 3 0 1 9 19 :=
  check_sound (decodeTree 16 63 204646227740488834321298749109749480679350451407515890126832299756872038842079340066764455926778954780149211221484859695052280418770771745455148171315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1644 : Fills 9 7 3 0 1 12 32 :=
  @Fills.splitA 3 6 7 3 0 0 1 3 9 13 19 (box_1571) (box_1643)

private theorem box_1645 : Fills 9 7 9 1 3 34 31 :=
  @Fills.splitC 9 7 3 6 0 1 1 2 12 22 31 (box_1644) (box_1587)

private theorem box_1646 : Fills 9 12 9 3 5 32 51 :=
  @Fills.splitB 9 5 7 9 2 1 2 3 32 20 31 (box_759.swap23) (box_1645)

private theorem box_1647 : Fills 9 8 10 2 2 39 34 :=
  @Fills.splitC 9 8 4 6 1 1 1 1 15 24 34 (box_892.swap23) (box_1395)

private theorem box_1648 : Fills 9 12 10 3 3 38 51 :=
  @Fills.splitB 9 4 8 10 1 2 1 2 38 17 34 (box_911.swap23) (box_1647)

private theorem box_1649 : Fills 9 12 19 6 8 70 48 :=
  @Fills.splitC 9 12 9 10 3 3 5 3 32 38 48 (box_1646) (box_1648)

private theorem box_1650 : Fills 9 24 19 12 16 64 96 :=
  @Fills.splitB 9 12 12 19 6 6 8 8 64 48 48 (box_1649) (box_1649)

private theorem box_1651 : Fills 9 24 37 27 31 120 81 :=
  @Fills.splitC 9 24 18 19 15 12 15 16 56 64 81 (box_1642) (box_1650)

private theorem box_1652 : Fills 9 47 37 51 56 96 162 :=
  @Fills.splitB 9 23 24 37 24 27 25 31 96 81 81 (box_1635) (box_1651)

private theorem box_1653 : Fills 9 47 72 97 111 189 116 :=
  @Fills.splitC 9 47 35 37 46 51 55 56 93 96 116 (box_1602) (box_1652)

private theorem box_1654 : Fills 9 50 35 50 60 89 176 :=
  @Fills.splitB 9 25 25 35 25 25 30 30 89 88 88 (box_1601) (box_1601)

private theorem box_1655 : Fills 9 2 18 0 2 72 9 :=
  @Fills.splitC 9 2 9 9 0 0 1 1 36 36 9 (box_1532) (box_1532)

private theorem box_1656 : Fills 9 20 18 9 15 63 80 :=
  @Fills.splitB 9 2 18 18 0 9 2 13 63 9 71 (box_1655) (box_1560)

private theorem box_1657 : Fills 9 22 18 9 15 63 90 :=
  @Fills.splitB 9 2 20 18 0 9 0 15 63 10 80 (box_1260.swap23) (box_1656)

private theorem box_1658 : Fills 9 24 18 9 15 63 100 :=
  @Fills.splitB 9 2 22 18 0 9 0 15 63 10 90 (box_1260.swap23) (box_1657)

private theorem box_1659 : Fills 9 12 4 0 0 18 54 :=
  @Fills.splitB 9 6 6 4 0 0 0 0 18 27 27 (box_775) (box_775)

private theorem box_1660 : Fills 9 12 5 3 1 17 51 :=
  @Fills.splitB 9 6 6 5 3 0 1 0 17 21 30 (box_1196) (box_1577)

private theorem box_1661 : Fills 9 12 9 3 1 35 51 :=
  @Fills.splitC 9 12 4 5 0 3 0 1 18 17 51 (box_1659) (box_1660)

private theorem box_1662 : Fills 9 6 10 3 3 34 24 :=
  @Fills.splitC 9 6 5 5 3 0 2 1 13 21 24 (box_1545) (box_656)

private theorem box_1663 : Fills 9 12 10 6 6 31 48 :=
  @Fills.splitB 9 6 6 10 3 3 3 3 31 24 24 (box_1662) (box_1662)

private theorem box_1664 : Fills 9 12 19 9 7 66 45 :=
  @Fills.splitC 9 12 9 10 3 6 1 6 35 31 45 (box_1661) (box_1663)

private theorem box_1665 : Fills 9 24 19 14 15 61 95 :=
  @Fills.splitB 9 12 12 19 5 9 8 7 61 50 45 (box_1580) (box_1664)

private theorem box_1666 : Fills 9 24 37 23 30 124 86 :=
  @Fills.splitC 9 24 18 19 9 14 15 15 63 61 86 (box_1658) (box_1665)

private theorem box_1667 : Fills 9 12 17 6 8 61 48 :=
  @Fills.splitC 9 12 8 9 3 3 3 5 29 32 48 (box_1566) (box_1646)

private theorem box_1668 : Fills 9 7 5 1 3 17 30 :=
  @Fills.splitA 4 5 7 5 1 0 3 7 10 13 17 (box_562) (box_432)

private theorem box_1669 : Fills 2 7 7 4 0 3 3 :=
  check_sound (decodeTree 8 63 662992972357631759525580391041793269902907964880536714085965429569740442892416242979226142031287901781978915305891723841692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1670 : Fills 9 7 7 4 0 24 27 :=
  @Fills.splitA 2 7 7 7 4 0 0 3 21 3 24 (box_1669) (box_1045)

private theorem box_1671 : Fills 9 7 12 5 3 41 26 :=
  @Fills.splitC 9 7 5 7 1 4 3 0 17 24 26 (box_1668) (box_1670)

private theorem box_1672 : Fills 9 7 12 2 4 44 30 :=
  @Fills.splitC 9 7 6 6 1 1 2 2 22 22 30 (box_1587) (box_1587)

private theorem box_1673 : Fills 9 14 12 7 7 39 56 :=
  @Fills.splitB 9 7 7 12 5 2 3 4 39 26 30 (box_1671) (box_1672)

private theorem box_1674 : Fills 9 14 17 10 7 57 53 :=
  @Fills.splitC 9 14 5 12 3 7 0 7 18 39 53 (box_697) (box_1673)

private theorem box_1675 : Fills 9 26 17 16 15 51 101 :=
  @Fills.splitB 9 12 14 17 6 10 8 7 51 48 53 (box_1667) (box_1674)

private theorem box_1676 : Fills 9 12 20 4 8 76 51 :=
  @Fills.splitC 9 12 10 10 2 2 4 4 38 38 51 (box_1579) (box_1579)

private theorem box_1677 : Fills 3 7 7 1 2 6 12 :=
  check_sound (decodeTree 8 63 2913166434586413614512348888563248238183881557497709197026076008217480721044000479498516603338359676511794975173796475966567054700294684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1678 : Fills 6 7 7 2 1 19 17 :=
  @Fills.splitC 6 7 3 4 0 2 1 0 9 10 17 (box_1643) (box_565)

private theorem box_1679 : Fills 9 7 7 3 0 25 29 :=
  @Fills.splitA 3 6 7 7 1 2 0 6 19 12 17 (box_1677) (box_1678)

private theorem box_1680 : Fills 9 7 10 3 1 37 29 :=
  @Fills.splitC 9 7 3 7 0 3 1 0 12 25 29 (box_1644) (box_1679)

private theorem box_1681 : Fills 9 7 10 2 4 38 28 :=
  @Fills.splitC 9 7 5 5 1 1 2 2 19 19 28 (box_627) (box_627)

private theorem box_1682 : Fills 9 14 10 5 5 35 57 :=
  @Fills.splitB 9 7 7 10 3 2 1 4 35 29 28 (box_1680) (box_1681)

private theorem box_1683 : Fills 9 14 20 10 10 70 52 :=
  @Fills.splitC 9 14 10 10 5 5 5 5 35 35 52 (box_1682) (box_1682)

private theorem box_1684 : Fills 9 26 20 14 18 66 103 :=
  @Fills.splitB 9 12 14 20 4 10 8 10 66 51 52 (box_1676) (box_1683)

private theorem box_1685 : Fills 9 26 37 30 33 117 87 :=
  @Fills.splitC 9 26 17 20 16 14 15 18 51 66 87 (box_1675) (box_1684)

private theorem box_1686 : Fills 9 50 37 53 63 94 173 :=
  @Fills.splitB 9 24 26 37 23 30 30 33 94 86 87 (box_1666) (box_1685)

private theorem box_1687 : Fills 9 50 72 103 123 183 123 :=
  @Fills.splitC 9 50 35 37 50 53 60 63 89 94 123 (box_1654) (box_1686)

private theorem box_1688 : Fills 9 97 72 200 234 86 239 :=
  @Fills.splitB 9 47 50 72 97 103 111 123 86 116 123 (box_1653) (box_1687)

private theorem box_1689 : Fills 9 103 72 212 250 74 254 :=
  @Fills.splitB 9 6 97 72 12 200 16 234 74 15 239 (box_1552) (box_1688)

private theorem box_1690 : Fills 9 112 72 230 270 56 277 :=
  @Fills.splitB 9 9 103 72 18 212 20 250 56 23 254 (box_1544) (box_1689)

private theorem box_1691 : Fills 9 121 72 248 290 38 300 :=
  @Fills.splitB 9 9 112 72 18 230 20 270 38 23 277 (box_1544) (box_1690)

private theorem box_1692 : Fills 9 129 72 267 309 19 317 :=
  @Fills.splitB 9 8 121 72 19 248 19 290 19 17 300 (box_1531) (box_1691)

private theorem box_1693 : Fills 9 137 72 286 328 0 334 :=
  @Fills.splitB 9 8 129 72 19 267 19 309 0 17 317 (box_1531) (box_1692)

private theorem box_1694 : Fills 9 16 32 17 17 122 49 :=
  @Fills.splitC 9 16 16 16 8 9 8 9 62 60 49 (box_1387.swap23) (box_1422.swap23)

private theorem box_1695 : Fills 3 8 7 3 3 6 9 :=
  check_sound (decodeTree 8 63 10499457825552743218372334694644434806377891262393643855487316244067978390184151390707884689364446229219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1696 : Fills 3 8 8 0 0 12 12 :=
  check_sound (decodeTree 8 63 2223346676637541921553159811317150069763892690933722328798336017601659786105053220).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1697 : Fills 3 8 15 3 3 18 9 :=
  @Fills.splitC 3 8 7 8 3 0 3 0 6 12 9 (box_1695) (box_1696)

private theorem box_1698 : Fills 6 4 7 2 1 19 8 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990922393648146275116091466569568864645354223265258828002491286635881390409619402500025047042920435230962446940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1699 : Fills 6 8 7 2 1 19 20 :=
  @Fills.splitB 6 4 4 7 0 2 0 1 19 12 8 (box_490.swap23) (box_1698)

private theorem box_1700 : Fills 6 8 15 3 3 42 19 :=
  @Fills.splitC 6 8 7 8 2 1 1 2 19 23 19 (box_1699) (box_613.swap23)

private theorem box_1701 : Fills 9 8 15 6 0 60 28 :=
  @Fills.splitA 3 6 8 15 3 3 0 18 42 9 19 (box_1697) (box_1700)

private theorem box_1702 : Fills 5 5 6 2 1 15 7 :=
  check_sound (decodeTree 16 63 4150533335415618389593364804678288911161697071977024016197256124113141483893999918126684560778478941506190791823853003441189879708361093303347376727614506215135331648989409337409844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1703 : Fills 9 5 6 3 0 24 16 :=
  @Fills.splitA 4 5 5 6 1 2 0 9 15 9 7 (box_667.swap23) (box_1702)

private theorem box_1704 : Fills 9 9 6 3 0 24 34 :=
  @Fills.splitB 9 4 5 6 0 3 0 0 24 18 16 (box_775.swap23) (box_1703)

private theorem box_1705 : Fills 9 9 15 3 5 63 34 :=
  @Fills.splitC 9 9 6 9 3 0 0 5 24 39 34 (box_1704) (box_1505.swap23)

private theorem box_1706 : Fills 9 17 15 9 5 57 62 :=
  @Fills.splitB 9 8 9 15 6 3 0 5 57 28 34 (box_1701) (box_1705)

private theorem box_1707 : Fills 2 4 8 0 0 8 4 :=
  check_sound (decodeTree 8 63 29729633088732648916001162656751550441413721331795292693940630346559095273308196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1708 : Fills 2 9 8 0 4 8 8 :=
  @Fills.splitB 2 4 5 8 0 0 0 4 8 4 4 (box_1707) (box_880)

private theorem box_1709 : Fills 7 6 4 0 0 14 21 :=
  check_sound (decodeTree 16 63 1284604853821054688610880310035058560878591161794217311851759156684183370162542314902528675796279950937914058734898751520244181339285649023232906163207836732925428533271763484030496893510028113943354534354994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1710 : Fills 3 6 4 0 2 5 9 :=
  check_sound (decodeTree 8 63 24003714533209577392167260634594727395999881598971924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1711 : Fills 7 6 4 1 1 11 20 :=
  @Fills.splitA 3 4 6 4 0 1 1 5 6 9 11 (box_1710) (box_101.swap23)

private theorem box_1712 : Fills 7 6 8 1 1 25 20 :=
  @Fills.splitC 7 6 4 4 0 1 0 1 14 11 20 (box_1709) (box_1711)

private theorem box_1713 : Fills 7 9 8 3 1 23 28 :=
  @Fills.splitB 7 3 6 8 2 1 0 1 23 8 20 (box_1132) (box_1712)

private theorem box_1714 : Fills 9 9 8 3 1 31 36 :=
  @Fills.splitA 2 7 9 8 0 3 1 8 23 8 28 (box_1708) (box_1713)

private theorem box_1715 : Fills 9 17 8 6 4 28 65 :=
  @Fills.splitB 9 8 9 8 3 3 3 1 28 29 36 (box_1445.swap23) (box_1714)

private theorem box_1716 : Fills 9 9 9 0 3 39 39 :=
  @Fills.splitC 9 9 3 6 0 0 2 1 12 27 39 (box_1504) (box_776.swap23)

private theorem box_1717 : Fills 9 17 9 3 6 36 68 :=
  @Fills.splitB 9 8 9 9 3 0 3 3 36 29 39 (box_1481.swap23) (box_1716)

private theorem box_1718 : Fills 9 17 17 9 10 64 62 :=
  @Fills.splitC 9 17 8 9 6 3 4 6 28 36 62 (box_1715) (box_1717)

private theorem box_1719 : Fills 9 17 32 18 15 121 53 :=
  @Fills.splitC 9 17 15 17 9 9 5 10 57 64 53 (box_1706) (box_1718)

private theorem box_1720 : Fills 9 33 32 35 32 104 102 :=
  @Fills.splitB 9 16 17 32 17 18 17 15 104 49 53 (box_1694) (box_1719)

private theorem box_1721 : Fills 9 16 15 9 4 57 58 :=
  @Fills.splitB 9 8 8 15 6 3 0 4 57 28 30 (box_1701) (box_1350.swap23)

private theorem box_1722 : Fills 9 17 15 6 9 60 64 :=
  @Fills.splitB 9 8 9 15 3 3 4 5 60 30 34 (box_1350.swap23) (box_1705)

private theorem box_1723 : Fills 9 33 15 15 13 51 122 :=
  @Fills.splitB 9 16 17 15 9 6 4 9 51 58 64 (box_1721) (box_1722)

private theorem box_1724 : Fills 4 4 8 0 0 12 10 :=
  check_sound (decodeTree 8 63 1956496442741385505462508926815173877779812264165116099841478446954183982915936292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1725 : Fills 4 5 8 0 3 12 11 :=
  check_sound (decodeTree 8 63 3130906238534253928375501348758645882190585010195391597014531184575954014200307327655803617941988570546058814325855244833493795073790264936124435).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1726 : Fills 4 9 8 0 3 12 21 :=
  @Fills.splitB 4 4 5 8 0 0 0 3 12 10 11 (box_1724) (box_1725)

private theorem box_1727 : Fills 5 3 8 1 0 22 5 :=
  check_sound (decodeTree 16 63 4150533333603840016014509420489383518719876403881536049063272252567777420408691543152261022238628233867575138323736032230650568174157038416727057858658169283281371990080621703331908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1728 : Fills 5 6 4 2 0 9 10 :=
  check_sound (decodeTree 8 63 42391989926823867667869485895381982592050115331158039740986157748214180067959472310953022753423979438319664509549577333461083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1729 : Fills 5 6 8 2 0 21 10 :=
  @Fills.splitC 5 6 4 4 0 2 0 0 12 9 10 (box_894) (box_1728)

private theorem box_1730 : Fills 5 9 8 3 0 20 15 :=
  @Fills.splitB 5 3 6 8 1 2 0 0 20 5 10 (box_1727) (box_1729)

private theorem box_1731 : Fills 9 9 8 3 0 32 36 :=
  @Fills.splitA 4 5 9 8 0 3 0 12 20 21 15 (box_1726) (box_1730)

private theorem box_1732 : Fills 9 18 8 3 5 32 72 :=
  @Fills.splitB 9 9 9 8 3 0 0 5 32 36 36 (box_1731) (box_1469.swap23)

private theorem box_1733 : Fills 3 9 6 0 4 6 16 :=
  check_sound (decodeTree 8 63 2913166759910482831986391776067859210820159686859120343275964576302376744398911567919376693984658974388832020578685605541805648725832739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1734 : Fills 6 4 6 1 0 19 9 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990922393648146275116091466569568864645354223265258828002491286635881864167453553768945936367409143619957649428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1735 : Fills 6 5 2 2 0 4 9 :=
  check_sound (decodeTree 8 63 14438885875273982762514075173609169730522701304442175050061679408827707986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1736 : Fills 6 5 4 0 1 14 11 :=
  check_sound (decodeTree 8 63 8976853041923058098206432338681625022391377973619406167827876492479799834822227246159734673582221774867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1737 : Fills 6 5 6 2 1 18 9 :=
  @Fills.splitC 6 5 2 4 2 0 0 1 4 14 9 (box_1735) (box_1736)

private theorem box_1738 : Fills 6 9 6 3 1 17 18 :=
  @Fills.splitB 6 4 5 6 1 2 0 1 17 9 9 (box_1734) (box_1737)

private theorem box_1739 : Fills 9 9 6 3 1 23 34 :=
  @Fills.splitA 3 6 9 6 0 3 1 6 17 16 18 (box_1733) (box_1738)

private theorem box_1740 : Fills 9 9 10 5 2 38 32 :=
  @Fills.splitC 9 9 4 6 2 3 1 1 15 23 32 (box_834) (box_1739)

private theorem box_1741 : Fills 9 18 10 6 6 37 69 :=
  @Fills.splitB 9 9 9 10 1 5 4 2 37 37 32 (box_1069.swap23) (box_1740)

private theorem box_1742 : Fills 9 18 18 9 11 69 66 :=
  @Fills.splitC 9 18 8 10 3 6 5 6 32 37 66 (box_1732) (box_1741)

private theorem box_1743 : Fills 9 33 18 18 20 60 119 :=
  @Fills.splitB 9 15 18 18 9 9 9 11 60 53 66 (box_1480.swap23) (box_1742)

private theorem box_1744 : Fills 9 33 33 33 33 111 104 :=
  @Fills.splitC 9 33 15 18 15 18 13 20 51 60 104 (box_1723) (box_1743)

private theorem box_1745 : Fills 9 33 65 68 65 215 69 :=
  @Fills.splitC 9 33 32 33 35 33 32 33 104 111 69 (box_1720) (box_1744)

private theorem box_1746 : Fills 9 16 32 14 14 126 53 :=
  @Fills.splitC 9 16 16 16 7 7 7 7 63 63 53 (box_1455.swap23) (box_1455.swap23)

private theorem box_1747 : Fills 9 11 8 3 2 32 43 :=
  @Fills.splitB 9 5 6 8 1 2 2 0 32 19 24 (box_767) (box_830)

private theorem box_1748 : Fills 9 11 16 6 4 64 40 :=
  @Fills.splitC 9 11 8 8 3 3 2 2 32 32 40 (box_1747) (box_1747)

private theorem box_1749 : Fills 9 19 16 10 8 60 69 :=
  @Fills.splitB 9 8 11 16 4 6 4 4 60 29 40 (box_1386.swap23) (box_1748)

private theorem box_1750 : Fills 9 19 32 20 16 120 59 :=
  @Fills.splitC 9 19 16 16 10 10 8 8 60 60 59 (box_1749) (box_1749)

private theorem box_1751 : Fills 9 35 32 34 30 106 112 :=
  @Fills.splitB 9 16 19 32 14 20 14 16 106 53 59 (box_1746) (box_1750)

private theorem box_1752 : Fills 5 4 8 1 0 19 9 :=
  check_sound (decodeTree 16 63 16213992825755071285972936596816044397605738888347328523222530361249677781415996196265285763980941200451545134065673164440673854794011557078764566608560330119232850832578035974212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1753 : Fills 9 4 8 1 0 34 17 :=
  @Fills.splitA 4 5 4 8 0 1 0 15 19 8 9 (box_59.swap23) (box_1752)

private theorem box_1754 : Fills 9 9 8 2 2 33 36 :=
  @Fills.splitB 9 4 5 8 1 1 0 2 33 17 19 (box_1753) (box_767)

private theorem box_1755 : Fills 4 3 8 1 1 13 5 :=
  check_sound (decodeTree 16 63 3615829656937936362251890492266600316263806847673272607288746454202188424343184304497558543387845816693569126693564540504488064159547291427208691432704255373869124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1756 : Fills 9 3 8 1 1 34 11 :=
  @Fills.splitA 4 5 3 8 1 0 1 13 21 5 6 (box_1755) (box_1370.swap23)

private theorem box_1757 : Fills 9 9 8 3 1 32 35 :=
  @Fills.splitB 9 3 6 8 1 2 1 0 32 11 24 (box_1756) (box_830)

private theorem box_1758 : Fills 9 9 16 5 3 65 33 :=
  @Fills.splitC 9 9 8 8 2 3 2 1 33 32 33 (box_1754) (box_1757)

private theorem box_1759 : Fills 9 17 16 9 7 61 62 :=
  @Fills.splitB 9 8 9 16 4 5 4 3 61 29 33 (box_1386.swap23) (box_1758)

private theorem box_1760 : Fills 9 17 33 18 17 125 53 :=
  @Fills.splitC 9 17 16 17 9 9 7 10 61 64 53 (box_1759) (box_1718)

private theorem box_1761 : Fills 9 9 15 6 2 59 32 :=
  @Fills.splitC 9 9 2 13 2 4 0 2 6 53 32 (box_737) (box_1413.swap23)

private theorem box_1762 : Fills 9 9 15 3 6 62 34 :=
  @Fills.splitC 9 9 6 9 3 0 1 5 23 39 34 (box_1739) (box_1505.swap23)

private theorem box_1763 : Fills 9 18 15 9 8 56 66 :=
  @Fills.splitB 9 9 9 15 6 3 2 6 56 32 34 (box_1761) (box_1762)

private theorem box_1764 : Fills 9 18 33 18 19 125 57 :=
  @Fills.splitC 9 18 15 18 9 9 8 11 56 69 57 (box_1763) (box_1742)

private theorem box_1765 : Fills 9 35 33 36 36 107 110 :=
  @Fills.splitB 9 17 18 33 18 18 17 19 107 53 57 (box_1760) (box_1764)

private theorem box_1766 : Fills 9 35 65 70 66 213 76 :=
  @Fills.splitC 9 35 32 33 34 36 30 36 106 107 76 (box_1751) (box_1765)

private theorem box_1767 : Fills 9 68 65 138 131 145 145 :=
  @Fills.splitB 9 33 35 65 68 70 65 66 145 69 76 (box_1745) (box_1766)

private theorem box_1768 : Fills 9 12 8 2 2 34 48 :=
  @Fills.splitB 9 6 6 8 1 1 1 1 34 24 24 (box_1395.swap23) (box_1395.swap23)

private theorem box_1769 : Fills 4 6 8 0 4 12 13 :=
  @Fills.splitC 4 6 4 4 0 0 2 2 6 6 13 (box_38) (box_38)

private theorem box_1770 : Fills 9 6 8 1 3 32 24 :=
  @Fills.splitA 4 5 6 8 0 1 3 12 20 13 11 (box_1769) (box_895)

private theorem box_1771 : Fills 9 12 8 2 6 31 48 :=
  @Fills.splitB 9 6 6 8 1 1 3 3 31 24 24 (box_1770) (box_1770)

private theorem box_1772 : Fills 9 12 16 4 8 65 46 :=
  @Fills.splitC 9 12 8 8 2 2 2 6 34 31 46 (box_1768) (box_1771)

private theorem box_1773 : Fills 9 17 16 7 10 62 64 :=
  @Fills.splitB 9 5 12 16 3 4 2 8 62 18 46 (box_1417.swap23) (box_1772)

private theorem box_1774 : Fills 9 17 31 16 15 119 55 :=
  @Fills.splitC 9 17 15 16 9 7 5 10 57 62 55 (box_1706) (box_1773)

private theorem box_1775 : Fills 9 10 15 7 4 58 34 :=
  @Fills.splitC 9 10 7 8 5 2 2 2 24 34 34 (box_969.swap23) (box_1647.swap23)

private theorem box_1776 : Fills 9 19 15 10 10 55 68 :=
  @Fills.splitB 9 9 10 15 3 7 6 4 55 34 34 (box_1762) (box_1775)

private theorem box_1777 : Fills 9 8 16 5 5 65 27 :=
  @Fills.splitC 9 8 8 8 2 3 2 3 34 31 27 (box_1263) (box_1445.swap23)

private theorem box_1778 : Fills 9 19 16 11 9 59 67 :=
  @Fills.splitB 9 8 11 16 5 6 5 4 59 27 40 (box_1777) (box_1748)

private theorem box_1779 : Fills 9 19 31 21 19 114 57 :=
  @Fills.splitC 9 19 15 16 10 11 10 9 55 59 57 (box_1776) (box_1778)

private theorem box_1780 : Fills 9 36 31 37 34 98 112 :=
  @Fills.splitB 9 17 19 31 16 21 15 19 98 55 57 (box_1774) (box_1779)

private theorem box_1781 : Fills 9 17 8 5 1 31 66 :=
  @Fills.splitB 9 8 9 8 1 4 1 0 31 33 33 (box_1367.swap23) (box_1519.swap23)

private theorem box_1782 : Fills 9 17 17 8 7 67 63 :=
  @Fills.splitC 9 17 8 9 5 3 1 6 31 36 63 (box_1781) (box_1717)

private theorem box_1783 : Fills 9 17 34 17 17 131 54 :=
  @Fills.splitC 9 17 17 17 8 9 7 10 67 64 54 (box_1782) (box_1718)

private theorem box_1784 : Fills 9 9 17 4 5 71 33 :=
  @Fills.splitC 9 9 8 9 4 0 0 5 32 39 33 (box_1519.swap23) (box_1505.swap23)

private theorem box_1785 : Fills 9 2 4 0 0 22 7 :=
  check_sound (decodeTree 16 63 65195101593303119368317640875411482156876000415848194671016271448767111090545344876078407746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1786 : Fills 9 2 5 3 0 14 4 :=
  check_sound (decodeTree 8 63 140360047049840554941699047570077226682809561257037381792857989530709148053051261642234857387522144354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1787 : Fills 9 2 9 3 0 36 4 :=
  @Fills.splitC 9 2 4 5 0 3 0 0 22 14 4 (box_1785) (box_1786)

private theorem box_1788 : Fills 9 10 9 6 1 33 35 :=
  @Fills.splitB 9 2 8 9 3 3 0 1 33 4 31 (box_1787) (box_1714.swap23)

private theorem box_1789 : Fills 9 10 17 8 3 67 33 :=
  @Fills.splitC 9 10 8 9 2 6 2 1 34 33 33 (box_1647.swap23) (box_1788)

private theorem box_1790 : Fills 9 19 17 12 8 63 66 :=
  @Fills.splitB 9 9 10 17 4 8 5 3 63 33 33 (box_1784) (box_1789)

private theorem box_1791 : Fills 9 9 8 4 2 30 33 :=
  @Fills.splitB 9 4 5 8 1 3 1 1 30 16 17 (box_708.swap23) (box_1180)

private theorem box_1792 : Fills 9 9 17 4 7 69 33 :=
  @Fills.splitC 9 9 8 9 4 0 2 5 30 39 33 (box_1791) (box_1505.swap23)

private theorem box_1793 : Fills 9 4 4 1 1 15 15 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817557840246365676824879226253108865904062730395631853335824550854808287178418470178406466955235454716261169004047024106601283106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1794 : Fills 9 4 9 2 2 35 14 :=
  @Fills.splitC 9 4 4 5 1 1 1 1 15 20 14 (box_1793) (box_1067)

private theorem box_1795 : Fills 9 6 9 3 2 34 22 :=
  @Fills.splitC 9 6 4 5 2 1 0 2 15 19 22 (box_833) (box_1321.swap23)

private theorem box_1796 : Fills 9 10 9 5 4 32 36 :=
  @Fills.splitB 9 4 6 9 2 3 2 2 32 14 22 (box_1794) (box_1795)

private theorem box_1797 : Fills 9 10 17 7 6 66 34 :=
  @Fills.splitC 9 10 8 9 2 5 2 4 34 32 34 (box_1647.swap23) (box_1796)

private theorem box_1798 : Fills 9 19 17 11 13 62 67 :=
  @Fills.splitB 9 9 10 17 4 7 7 6 62 33 34 (box_1792) (box_1797)

private theorem box_1799 : Fills 9 19 34 23 21 125 55 :=
  @Fills.splitC 9 19 17 17 12 11 8 13 63 62 55 (box_1790) (box_1798)

private theorem box_1800 : Fills 9 36 34 40 38 108 109 :=
  @Fills.splitB 9 17 19 34 17 23 17 21 108 54 55 (box_1783) (box_1799)

private theorem box_1801 : Fills 9 36 65 77 72 206 72 :=
  @Fills.splitC 9 36 31 34 37 40 34 38 98 108 72 (box_1780) (box_1800)

private theorem box_1802 : Fills 9 69 65 145 137 138 141 :=
  @Fills.splitB 9 33 36 65 68 77 65 72 138 69 72 (box_1745) (box_1801)

private theorem box_1803 : Fills 9 137 65 283 268 0 286 :=
  @Fills.splitB 9 68 69 65 138 145 131 137 0 145 141 (box_1767) (box_1802)

private theorem box_1804 : Fills 18 137 137 1165 0 0 0 :=
  (@Fills.diag 9 9 137 72 65 328 217 256 283 30 51 (box_1335) (box_1512) (box_1693) (box_1803))

private theorem box_1805 : Fills 8 10 2 0 1 7 41 :=
  check_sound (decodeTree 32 63 8863615758389680217348965212477973061463361950016530707126321332363268351524402668707500655680950854106021115423751898553953614019823881722523484246330739544387586483004119488679916690359362130687291767608669700182919821881121842512104908877811492731167633699669802228549419139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1806 : Fills 10 5 2 0 0 10 25 :=
  check_sound (decodeTree 16 63 115189773888056363032730921646418109379127751661275301331237558648767355734078577707420834091753631802737909458621273954598003634387824743537762695365529564795060306).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1807 : Fills 10 5 2 1 0 9 20 :=
  check_sound (decodeTree 16 63 2348581078420775111654703681946004412711732528753069072135893698189967372794760287003927405740996431386923090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1808 : Fills 10 10 2 1 0 9 45 :=
  @Fills.splitB 10 5 5 2 0 1 0 0 9 25 20 (box_1806) (box_1807)

private theorem box_1809 : Fills 18 10 2 1 0 16 86 :=
  @Fills.splitA 8 10 10 2 0 1 0 7 9 41 45 (box_1805) (box_1808)

private theorem box_1810 : Fills 8 6 2 0 0 7 27 :=
  check_sound (decodeTree 16 63 666221180264401287329877359321168975642981322396663700445731709111657818239845291248721238574746633487225772762510548287554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1811 : Fills 8 12 2 0 1 7 50 :=
  @Fills.splitB 8 6 6 2 0 0 0 1 7 27 23 (box_1810) (box_277.swap23)

private theorem box_1812 : Fills 10 6 2 0 0 10 30 :=
  check_sound (decodeTree 16 63 710120095553739302095267210758642180402486360099852198241086584294622735884412199635399399431324692132931606915140848406610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1813 : Fills 10 6 2 1 0 9 25 :=
  check_sound (decodeTree 16 63 14742282417768634440328784407393140059773712465342575573607109444960396028748332393550972905703229875912482659901926780209806237707338559326319392223742724311468359746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1814 : Fills 10 12 2 1 0 9 55 :=
  @Fills.splitB 10 6 6 2 0 1 0 0 9 30 25 (box_1812) (box_1813)

private theorem box_1815 : Fills 18 12 2 1 0 16 105 :=
  @Fills.splitA 8 10 12 2 0 1 0 7 9 50 55 (box_1811) (box_1814)

private theorem box_1816 : Fills 18 22 2 2 0 15 191 :=
  @Fills.splitB 18 10 12 2 1 1 0 0 15 86 105 (box_1809) (box_1815)

private theorem box_1817 : Fills 9 6 2 1 1 8 18 :=
  check_sound (decodeTree 16 63 52375108207951973464654523777177325517536456635327206652107767190483353130944562576468429657757696011699209066751232357096846315699504169596175911501890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1818 : Fills 9 12 2 1 1 8 45 :=
  @Fills.splitB 9 6 6 2 0 1 0 1 8 27 18 (box_654) (box_1817)

private theorem box_1819 : Fills 9 6 2 0 0 8 30 :=
  check_sound (decodeTree 16 63 16213993731505074265383283047641945405762796979168191179238080312921325395155768231179826788067109720659337320186011292281591577889268370692077034671263361053171436852032814465090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1820 : Fills 9 6 2 1 1 7 21 :=
  check_sound (decodeTree 16 63 186073763359047367290537962166671539128289426782200190232102582365610576903202575298470714074725830172639807032596139899760981750266409026).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1821 : Fills 9 12 2 1 1 7 51 :=
  @Fills.splitB 9 6 6 2 0 1 0 1 7 30 21 (box_1819) (box_1820)

private theorem box_1822 : Fills 18 12 2 2 0 15 96 :=
  @Fills.splitA 9 9 12 2 1 1 0 8 7 45 51 (box_1818) (box_1821)

private theorem box_1823 : Fills 18 24 2 3 0 14 201 :=
  @Fills.splitB 18 12 12 2 2 1 0 0 14 96 105 (box_1822) (box_1815)

private theorem box_1824 : Fills 18 46 2 5 0 12 392 :=
  @Fills.splitB 18 22 24 2 2 3 0 0 12 191 201 (box_1816) (box_1823)

private theorem box_1825 : Fills 9 3 11 3 0 45 9 :=
  @Fills.splitC 9 3 5 6 0 3 0 0 25 20 9 (box_1124) (box_1606.swap23)

private theorem box_1826 : Fills 9 4 5 1 0 20 17 :=
  check_sound (decodeTree 16 63 353159224236979522813823518438084353361931273021668245255730928370707998377336423615377010620254880482019960243026422313833966585570959845700992425041845201079949565768746829750348225902661837370963805967257666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1827 : Fills 9 4 11 1 0 47 17 :=
  @Fills.splitC 9 4 5 6 1 0 0 0 20 27 17 (box_1826) (box_775.swap23)

private theorem box_1828 : Fills 9 7 11 4 0 44 26 :=
  @Fills.splitB 9 3 4 11 3 1 0 0 44 9 17 (box_1825) (box_1827)

private theorem box_1829 : Fills 9 15 11 6 1 42 59 :=
  @Fills.splitB 9 7 8 11 4 2 0 1 42 26 33 (box_1828) (box_1356.swap23)

private theorem box_1830 : Fills 9 9 2 1 0 8 36 :=
  check_sound (decodeTree 32 63 9076039886956137416784757106967554597852486924533368969586624034699474268689971682419829513504208050007014099875965940396997501336089458457990002814158513248953013276371727557674928382097009503445402826919021381255322360973579454582078073066931380297565055703519763833083354153091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1831 : Fills 9 9 11 1 5 47 36 :=
  @Fills.splitC 9 9 2 9 1 0 0 5 8 39 36 (box_1830) (box_1505.swap23)

private theorem box_1832 : Fills 9 15 11 1 6 47 63 :=
  @Fills.splitB 9 6 9 11 0 1 1 5 47 27 36 (box_743) (box_1831)

private theorem box_1833 : Fills 18 15 11 7 0 89 122 :=
  @Fills.splitA 9 9 15 11 6 1 0 42 47 59 63 (box_1829) (box_1832)

private theorem box_1834 : Fills 18 15 22 14 0 178 115 :=
  @Fills.splitC 18 15 11 11 7 7 0 0 89 89 115 (box_1833) (box_1833)

private theorem box_1835 : Fills 9 7 3 1 0 13 27 :=
  check_sound (decodeTree 8 63 820745546249311923102161653513704860588790685213466932892880013247971568624952605249676178045881191336434707786918849168735315057120599090036743201874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1836 : Fills 5 8 3 1 1 7 15 :=
  check_sound (decodeTree 8 63 1900922558153923510499519868357374259176813317049429161966357889952476620617502811).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1837 : Fills 9 8 3 2 0 12 28 :=
  @Fills.splitA 4 5 8 3 1 1 0 5 7 13 15 (box_1755.swap23) (box_1836)

private theorem box_1838 : Fills 9 15 3 3 0 11 55 :=
  @Fills.splitB 9 7 8 3 1 2 0 0 11 27 28 (box_1835) (box_1837)

private theorem box_1839 : Fills 9 9 3 0 2 11 42 :=
  check_sound (decodeTree 16 63 361584101106900516270244500689774274427087119251569092296468202181452005779922935698062861084712861978882184641427037661309342747172568211568542619544682959540974311804924281979766674789291060964955368270671006667172024371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1840 : Fills 9 15 3 0 3 11 71 :=
  @Fills.splitB 9 6 9 3 0 0 1 2 11 29 42 (box_739.swap23) (box_1839)

private theorem box_1841 : Fills 18 15 3 3 0 22 126 :=
  @Fills.splitA 9 9 15 3 3 0 0 11 11 55 71 (box_1838) (box_1840)

private theorem box_1842 : Fills 9 15 9 6 3 32 58 :=
  @Fills.splitB 9 2 13 9 2 4 0 3 32 6 52 (box_737.swap23) (box_745.swap23)

private theorem box_1843 : Fills 18 15 9 9 0 66 120 :=
  @Fills.splitA 9 9 15 9 3 6 0 34 32 62 58 (box_1762.swap23) (box_1842)

private theorem box_1844 : Fills 6 7 5 0 0 15 21 :=
  @Fills.splitB 6 3 4 5 0 0 0 0 15 9 12 (box_566) (box_869.swap23)

private theorem box_1845 : Fills 6 7 11 2 1 29 19 :=
  @Fills.splitC 6 7 5 6 0 2 0 1 15 14 19 (box_1844) (box_9)

private theorem box_1846 : Fills 6 8 5 0 0 15 24 :=
  @Fills.splitB 6 4 4 5 0 0 0 0 15 12 12 (box_869.swap23) (box_869.swap23)

private theorem box_1847 : Fills 6 8 6 1 2 15 23 :=
  @Fills.splitB 6 3 5 6 0 1 1 1 15 9 14 (box_7) (box_938.swap23)

private theorem box_1848 : Fills 6 8 11 1 2 30 23 :=
  @Fills.splitC 6 8 5 6 0 1 0 2 15 15 23 (box_1846) (box_1847)

private theorem box_1849 : Fills 6 15 11 3 3 28 42 :=
  @Fills.splitB 6 7 8 11 2 1 1 2 28 19 23 (box_1845) (box_1848)

private theorem box_1850 : Fills 7 3 5 0 0 20 9 :=
  check_sound (decodeTree 16 63 3433446519706070036905959729988774369879462712698964668123289709228057073623678663509573122401973189675697506346003231200364318342590984693389482347542585394).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1851 : Fills 7 4 5 1 0 19 10 :=
  check_sound (decodeTree 8 63 215101146219607020781208124639105688933751915069066799656401691647726636381440422158093104943020607661062997726103009557710671812569787630052286412188432466).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1852 : Fills 7 7 5 1 0 19 19 :=
  @Fills.splitB 7 3 4 5 0 1 0 0 19 9 10 (box_1850) (box_1851)

private theorem box_1853 : Fills 12 7 5 1 0 29 39 :=
  @Fills.splitA 5 7 7 5 0 1 0 10 19 20 19 (box_427) (box_1852)

private theorem box_1854 : Fills 12 7 6 0 1 36 40 :=
  @Fills.splitA 6 6 7 6 0 0 1 18 18 20 20 (box_14) (box_14)

private theorem box_1855 : Fills 12 7 11 1 1 65 39 :=
  @Fills.splitC 12 7 5 6 1 0 0 1 29 36 39 (box_1853) (box_1854)

private theorem box_1856 : Fills 6 8 11 1 3 32 21 :=
  @Fills.splitC 6 8 5 6 1 0 1 2 14 18 21 (box_870.swap23) (box_534)

private theorem box_1857 : Fills 12 8 11 2 2 64 42 :=
  @Fills.splitA 6 6 8 11 1 1 2 32 32 21 21 (box_1856) (box_1856)

private theorem box_1858 : Fills 12 15 11 3 3 63 81 :=
  @Fills.splitB 12 7 8 11 1 2 1 2 63 39 42 (box_1855) (box_1857)

private theorem box_1859 : Fills 18 15 11 6 0 91 123 :=
  @Fills.splitA 6 12 15 11 3 3 0 28 63 42 81 (box_1849) (box_1858)

private theorem box_1860 : Fills 18 15 20 15 0 157 114 :=
  @Fills.splitC 18 15 9 11 9 6 0 0 66 91 114 (box_1843) (box_1859)

private theorem box_1861 : Fills 18 15 23 18 0 179 111 :=
  @Fills.splitC 18 15 3 20 3 15 0 0 22 157 111 (box_1841) (box_1860)

private theorem box_1862 : Fills 18 15 45 32 0 357 97 :=
  @Fills.splitC 18 15 22 23 14 18 0 0 178 179 97 (box_1834) (box_1861)

private theorem box_1863 : Fills 8 7 10 2 2 34 26 :=
  @Fills.splitC 8 7 5 5 1 1 1 1 17 17 26 (box_139) (box_139)

private theorem box_1864 : Fills 8 7 10 1 4 35 26 :=
  @Fills.splitC 8 7 2 8 0 1 2 2 6 29 26 (box_42) (box_43)

private theorem box_1865 : Fills 8 14 10 3 6 33 52 :=
  @Fills.splitB 8 7 7 10 2 1 2 4 33 26 26 (box_1863) (box_1864)

private theorem box_1866 : Fills 10 7 4 2 1 16 30 :=
  @Fills.splitA 5 5 7 4 1 1 1 8 8 15 15 (box_572) (box_572)

private theorem box_1867 : Fills 10 7 10 3 2 45 29 :=
  @Fills.splitC 10 7 4 6 2 1 1 1 16 29 29 (box_1866) (box_304.swap23)

private theorem box_1868 : Fills 10 7 10 3 1 45 30 :=
  @Fills.splitC 10 7 5 5 3 0 0 1 20 25 30 (box_1007) (box_431)

private theorem box_1869 : Fills 10 14 10 6 3 42 59 :=
  @Fills.splitB 10 7 7 10 3 3 2 1 42 29 30 (box_1867) (box_1868)

private theorem box_1870 : Fills 18 14 10 9 0 75 111 :=
  @Fills.splitA 8 10 14 10 3 6 0 33 42 52 59 (box_1865) (box_1869)

private theorem box_1871 : Fills 8 6 5 0 0 20 24 :=
  @Fills.splitA 4 4 6 5 0 0 0 10 10 12 12 (box_1097) (box_1097)

private theorem box_1872 : Fills 8 6 11 1 0 42 23 :=
  @Fills.splitC 8 6 5 6 0 1 0 0 20 22 23 (box_1871) (box_175.swap23)

private theorem box_1873 : Fills 8 8 11 1 3 42 29 :=
  @Fills.splitC 8 8 4 7 0 1 1 2 16 26 29 (box_852) (box_43.swap23)

private theorem box_1874 : Fills 8 14 11 2 3 41 52 :=
  @Fills.splitB 8 6 8 11 1 1 0 3 41 23 29 (box_1872) (box_1873)

private theorem box_1875 : Fills 10 7 11 3 2 52 28 :=
  @Fills.splitC 10 7 5 6 0 3 2 0 25 27 28 (box_581) (box_314)

private theorem box_1876 : Fills 4 7 6 0 0 12 14 :=
  @Fills.splitB 4 3 4 6 0 0 0 0 12 6 8 (box_18) (box_253.swap23)

private theorem box_1877 : Fills 6 4 6 0 0 18 12 :=
  check_sound (decodeTree 16 63 723057929571519246156117542043725071628266546596780293802818965516865069517043504369159466988855752276019017557281748694322110654870629601263552883725788902375800040459428259877876717641103723529229038936058722385310318644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1878 : Fills 6 7 6 0 0 18 21 :=
  @Fills.splitB 6 3 4 6 0 0 0 0 18 9 12 (box_12) (box_1877)

private theorem box_1879 : Fills 10 7 6 0 0 30 35 :=
  @Fills.splitA 4 6 7 6 0 0 0 12 18 14 21 (box_1876) (box_1878)

private theorem box_1880 : Fills 10 7 11 0 0 55 35 :=
  @Fills.splitC 10 7 5 6 0 0 0 0 25 30 35 (box_461) (box_1879)

private theorem box_1881 : Fills 10 14 11 3 2 52 63 :=
  @Fills.splitB 10 7 7 11 3 0 2 0 52 28 35 (box_1875) (box_1880)

private theorem box_1882 : Fills 18 14 11 5 0 93 115 :=
  @Fills.splitA 8 10 14 11 2 3 0 41 52 52 63 (box_1874) (box_1881)

private theorem box_1883 : Fills 18 14 21 14 0 168 106 :=
  @Fills.splitC 18 14 10 11 9 5 0 0 75 93 106 (box_1870) (box_1882)

private theorem box_1884 : Fills 9 12 9 0 2 39 54 :=
  @Fills.splitB 9 6 6 9 0 0 1 1 39 27 27 (box_776) (box_776)

private theorem box_1885 : Fills 9 17 9 3 3 36 71 :=
  @Fills.splitB 9 5 12 9 3 0 1 2 36 17 54 (box_1295) (box_1884)

private theorem box_1886 : Fills 18 17 9 6 0 72 142 :=
  @Fills.splitA 9 9 17 9 3 3 0 36 36 71 71 (box_1885) (box_1885)

private theorem box_1887 : Fills 4 8 6 0 0 12 16 :=
  @Fills.splitB 4 4 4 6 0 0 0 0 12 8 8 (box_253.swap23) (box_253.swap23)

private theorem box_1888 : Fills 5 8 6 0 0 15 20 :=
  @Fills.splitB 5 4 4 6 0 0 0 0 15 10 10 (box_310) (box_310)

private theorem box_1889 : Fills 9 8 6 0 0 27 36 :=
  @Fills.splitA 4 5 8 6 0 0 0 12 15 16 20 (box_1887) (box_1888)

private theorem box_1890 : Fills 9 8 12 1 1 51 35 :=
  @Fills.splitC 9 8 6 6 0 1 0 1 27 24 35 (box_1889) (box_1395)

private theorem box_1891 : Fills 9 17 12 4 4 48 70 :=
  @Fills.splitB 9 8 9 12 1 3 1 3 48 35 35 (box_1890) (box_1381.swap23)

private theorem box_1892 : Fills 18 17 12 8 0 96 140 :=
  @Fills.splitA 9 9 17 12 4 4 0 48 48 70 70 (box_1891) (box_1891)

private theorem box_1893 : Fills 18 17 21 14 0 168 134 :=
  @Fills.splitC 18 17 9 12 6 8 0 0 72 96 134 (box_1886) (box_1892)

private theorem box_1894 : Fills 18 31 21 28 0 154 240 :=
  @Fills.splitB 18 14 17 21 14 14 0 0 154 106 134 (box_1883) (box_1893)

private theorem box_1895 : Fills 4 7 3 0 0 6 14 :=
  check_sound (decodeTree 8 63 140394691458467564404213009521945680839654426581893863560830806877686540734410961768941650706885599259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1896 : Fills 5 7 3 0 0 6 21 :=
  check_sound (decodeTree 16 63 3433446724289861281864510613584456468306783493861657548403015111322289087355580494132538580838792330690535375431539143478315371448606495783830123422165827635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1897 : Fills 9 7 3 0 0 12 35 :=
  @Fills.splitA 4 5 7 3 0 0 0 6 6 14 21 (box_1895) (box_1896)

private theorem box_1898 : Fills 9 15 3 0 1 12 72 :=
  @Fills.splitB 9 7 8 3 0 0 0 1 12 35 37 (box_1897) (box_1265.swap23)

private theorem box_1899 : Fills 9 7 3 0 0 15 28 :=
  @Fills.splitA 4 5 7 3 0 0 0 6 9 14 14 (box_1895) (box_1039)

private theorem box_1900 : Fills 4 8 3 0 1 6 15 :=
  check_sound (decodeTree 16 63 57602798623907509258523219423403591694263967575458484063066799192264221416373584409416585652456365876269944537210598171498303255845907106145275096118536287372705859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1901 : Fills 5 8 3 1 0 8 14 :=
  check_sound (decodeTree 16 63 16213744589354600074779046217460583804902808732547578576023446382217408578379707366255057143987043309049697594887046833937029532548072894819865571687292617743118351972884759969859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1902 : Fills 9 8 3 1 0 14 29 :=
  @Fills.splitA 4 5 8 3 0 1 0 6 8 15 14 (box_1900) (box_1901)

private theorem box_1903 : Fills 9 15 3 1 0 14 57 :=
  @Fills.splitB 9 7 8 3 0 1 0 0 14 28 29 (box_1899) (box_1902)

private theorem box_1904 : Fills 18 15 3 1 0 26 129 :=
  @Fills.splitA 9 9 15 3 0 1 0 12 14 72 57 (box_1898) (box_1903)

private theorem box_1905 : Fills 9 7 2 0 0 8 35 :=
  check_sound (decodeTree 16 63 21552094391397530914353510481540122192278769111910730748880599110550226272516641770184980152650246240401900281534136509337001349907566822768030447769279623688906107229557695298910787288141668403458715396927892897858).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1906 : Fills 5 8 2 0 2 4 19 :=
  check_sound (decodeTree 16 63 727038359233168006262185319914371732331421503302497186578619126538972758014430671101109065528477556089881332392248089476043873566064707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1907 : Fills 9 8 2 0 2 8 31 :=
  @Fills.splitA 4 5 8 2 0 0 2 4 4 12 19 (box_886.swap23) (box_1906)

private theorem box_1908 : Fills 9 15 2 0 2 8 66 :=
  @Fills.splitB 9 7 8 2 0 0 0 2 8 35 31 (box_1905) (box_1907)

private theorem box_1909 : Fills 9 15 6 0 1 27 66 :=
  @Fills.splitB 9 7 8 6 0 0 1 0 27 30 36 (box_963) (box_1889)

private theorem box_1910 : Fills 9 15 8 0 3 35 66 :=
  @Fills.splitC 9 15 2 6 0 0 2 1 8 27 66 (box_1908) (box_1909)

private theorem box_1911 : Fills 9 15 10 0 5 43 66 :=
  @Fills.splitC 9 15 2 8 0 0 2 3 8 35 66 (box_1908) (box_1910)

private theorem box_1912 : Fills 9 6 10 0 0 45 27 :=
  @Fills.splitC 9 6 4 6 0 0 0 0 18 27 27 (box_775) (box_742)

private theorem box_1913 : Fills 4 5 4 1 1 5 10 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740145006240391689293843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1914 : Fills 5 5 4 1 1 11 7 :=
  check_sound (decodeTree 8 63 4685686326573973523705496046691885149499783638464599401519380056910431520016948085176792416431063605788691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1915 : Fills 9 5 4 2 0 16 17 :=
  @Fills.splitA 4 5 5 4 1 1 0 5 11 10 7 (box_1913) (box_1914)

private theorem box_1916 : Fills 9 9 4 2 0 16 35 :=
  @Fills.splitB 9 4 5 4 0 2 0 0 16 18 17 (box_909) (box_1915)

private theorem box_1917 : Fills 9 9 10 5 0 40 32 :=
  @Fills.splitC 9 9 4 6 2 3 0 0 16 24 32 (box_1916) (box_1704)

private theorem box_1918 : Fills 9 15 10 5 0 40 59 :=
  @Fills.splitB 9 6 9 10 0 5 0 0 40 27 32 (box_1912) (box_1917)

private theorem box_1919 : Fills 18 15 10 5 0 83 125 :=
  @Fills.splitA 9 9 15 10 0 5 0 43 40 66 59 (box_1911) (box_1918)

private theorem box_1920 : Fills 9 15 11 5 5 41 60 :=
  @Fills.splitB 9 7 8 11 2 3 3 2 41 28 32 (box_1205.swap23) (box_1747.swap23)

private theorem box_1921 : Fills 18 15 11 10 0 82 120 :=
  @Fills.splitA 9 9 15 11 5 5 0 41 41 60 60 (box_1920) (box_1920)

private theorem box_1922 : Fills 18 15 21 15 0 165 115 :=
  @Fills.splitC 18 15 10 11 5 10 0 0 83 82 115 (box_1919) (box_1921)

private theorem box_1923 : Fills 18 15 24 16 0 191 114 :=
  @Fills.splitC 18 15 3 21 1 15 0 0 26 165 114 (box_1904) (box_1922)

private theorem box_1924 : Fills 9 16 8 3 3 32 65 :=
  @Fills.splitB 9 8 8 8 2 1 2 1 32 31 34 (box_1107) (box_1483)

private theorem box_1925 : Fills 18 16 8 6 0 63 132 :=
  @Fills.splitA 9 9 16 8 3 3 0 32 31 65 67 (box_1924) (box_1454)

private theorem box_1926 : Fills 9 16 11 3 4 45 66 :=
  @Fills.splitB 9 8 8 11 2 1 1 3 45 33 33 (box_1356.swap23) (box_1368.swap23)

private theorem box_1927 : Fills 9 16 16 6 6 63 63 :=
  @Fills.splitC 9 16 5 11 3 3 2 4 18 45 63 (box_1417) (box_1926)

private theorem box_1928 : Fills 18 16 16 12 0 126 126 :=
  @Fills.splitA 9 9 16 16 6 6 0 63 63 63 63 (box_1927) (box_1927)

private theorem box_1929 : Fills 18 16 24 18 0 189 120 :=
  @Fills.splitC 18 16 8 16 6 12 0 0 63 126 120 (box_1925) (box_1928)

private theorem box_1930 : Fills 18 31 24 34 0 173 234 :=
  @Fills.splitB 18 15 16 24 16 18 0 0 173 114 120 (box_1923) (box_1929)

private theorem box_1931 : Fills 18 31 45 62 0 327 206 :=
  @Fills.splitC 18 31 21 24 28 34 0 0 154 173 206 (box_1894) (box_1930)

private theorem box_1932 : Fills 18 46 45 94 0 295 303 :=
  @Fills.splitB 18 15 31 45 32 62 0 0 295 97 206 (box_1862) (box_1931)

private theorem box_1933 : Fills 18 46 47 99 0 307 298 :=
  @Fills.splitC 18 46 2 45 5 94 0 0 12 295 298 (box_1824) (box_1932)

private theorem box_1934 : Fills 18 46 49 104 0 319 293 :=
  @Fills.splitC 18 46 2 47 5 99 0 0 12 307 293 (box_1824) (box_1933)

private theorem box_1935 : Fills 18 46 51 109 0 331 288 :=
  @Fills.splitC 18 46 2 49 5 104 0 0 12 319 288 (box_1824) (box_1934)

private theorem box_1936 : Fills 18 92 51 218 0 222 576 :=
  @Fills.splitB 18 46 46 51 109 109 0 0 222 288 288 (box_1935) (box_1935)

private theorem box_1937 : Fills 9 11 2 1 1 7 46 :=
  @Fills.splitB 9 5 6 2 0 1 0 1 7 25 21 (box_1228.swap23) (box_1820)

private theorem box_1938 : Fills 18 11 2 2 0 14 92 :=
  @Fills.splitA 9 9 11 2 1 1 0 7 7 46 46 (box_1937) (box_1937)

private theorem box_1939 : Fills 18 12 2 2 0 14 102 :=
  @Fills.splitA 9 9 12 2 1 1 0 7 7 51 51 (box_1821) (box_1821)

private theorem box_1940 : Fills 18 23 2 4 0 12 194 :=
  @Fills.splitB 18 11 12 2 2 2 0 0 12 92 102 (box_1938) (box_1939)

private theorem box_1941 : Fills 6 5 5 0 0 15 15 :=
  check_sound (decodeTree 16 63 361584142856867406527103075818596049475231977149934490361884022575869676683384617010561358812179902489708048158192512237499331361044257202477975403349193427805839846945926365836639678690479806827442689088010337115900846130).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1942 : Fills 6 5 9 0 0 27 15 :=
  @Fills.splitC 6 5 4 5 0 0 0 0 12 15 15 (box_869) (box_1941)

private theorem box_1943 : Fills 6 11 9 0 3 27 31 :=
  @Fills.splitB 6 5 6 9 0 0 0 3 27 15 16 (box_1942) (box_560)

private theorem box_1944 : Fills 6 11 17 1 5 50 30 :=
  @Fills.splitC 6 11 8 9 1 0 2 3 23 27 30 (box_1848.swap23) (box_1943)

private theorem box_1945 : Fills 5 11 3 2 0 7 18 :=
  check_sound (decodeTree 16 63 1284585258287812059241132518583804655349175784452943152028591785810431404614908713312187813090630489355362636816509456543630184417232511808617894416768943517558607813493327854067041419280511272257697579794771).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1946 : Fills 7 11 3 0 2 8 43 :=
  check_sound (decodeTree 16 63 93260336601542742755541479942148683324638313119026451630311894289860615838181802987522061726901907131512233648325768052253627047457270854927527395076174846945892175131389723515940905234439671766159302107414087197305380737091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1947 : Fills 12 11 3 2 0 15 61 :=
  @Fills.splitA 5 7 11 3 2 0 0 7 8 18 43 (box_1945) (box_1946)

private theorem box_1948 : Fills 6 6 4 0 0 10 21 :=
  check_sound (decodeTree 16 63 15836207370080038726916444959777694255493469731841538244792900422553438300742523159120350424363730307938776216565632440675231613766102324686318999221634172795088207907).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1949 : Fills 6 11 4 0 1 10 37 :=
  @Fills.splitB 6 5 6 4 0 0 1 0 10 16 21 (box_699.swap23) (box_1948)

private theorem box_1950 : Fills 6 6 4 0 0 14 15 :=
  check_sound (decodeTree 8 63 1324053674604827425630157475293179303003302648828001398164426067470189413432424308206012261438711609936314906575941506256915).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1951 : Fills 6 11 4 0 1 14 26 :=
  @Fills.splitB 6 5 6 4 0 0 1 0 14 11 15 (box_1736) (box_1950)

private theorem box_1952 : Fills 12 11 4 0 1 24 63 :=
  @Fills.splitA 6 6 11 4 0 0 1 10 14 37 26 (box_1949) (box_1951)

private theorem box_1953 : Fills 12 11 7 2 1 39 61 :=
  @Fills.splitC 12 11 3 4 2 0 0 1 15 24 61 (box_1947) (box_1952)

private theorem box_1954 : Fills 5 3 10 0 3 25 6 :=
  check_sound (decodeTree 16 63 723057929571517961923798963714141645685490806572631549169321985915755119069574303089227092321286679457649771878069648089890136369832967864000023220275355272731745646134338819693937201489913434196110159092128041785262485588).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1955 : Fills 5 5 10 0 3 25 11 :=
  @Fills.splitB 5 2 3 10 0 0 0 3 25 5 6 (box_724.swap23) (box_1954)

private theorem box_1956 : Fills 5 6 10 0 0 25 15 :=
  @Fills.splitC 5 6 4 6 0 0 0 0 10 15 15 (box_310.swap23) (box_307)

private theorem box_1957 : Fills 5 11 10 0 3 25 26 :=
  @Fills.splitB 5 5 6 10 0 0 3 0 25 11 15 (box_1955) (box_1956)

private theorem box_1958 : Fills 2 5 10 3 0 7 2 :=
  check_sound (decodeTree 8 63 662995184709077982176616105554137495195586724633385238136898582396330752009219572149253926325701535858142431263575184650412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1959 : Fills 7 5 10 3 0 32 13 :=
  @Fills.splitA 2 5 5 10 3 0 0 7 25 2 11 (box_1958) (box_1955)

private theorem box_1960 : Fills 3 6 6 0 0 9 9 :=
  check_sound (decodeTree 8 63 26135314583069377247568117854112742743060500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1961 : Fills 7 6 6 0 0 21 21 :=
  @Fills.splitA 3 4 6 6 0 0 0 9 12 9 12 (box_1960) (box_741)

private theorem box_1962 : Fills 7 6 10 0 0 35 21 :=
  @Fills.splitC 7 6 4 6 0 0 0 0 14 21 21 (box_1709) (box_1961)

private theorem box_1963 : Fills 7 11 10 3 0 32 34 :=
  @Fills.splitB 7 5 6 10 3 0 0 0 32 13 21 (box_1959) (box_1962)

private theorem box_1964 : Fills 12 11 10 3 0 57 60 :=
  @Fills.splitA 5 7 11 10 0 3 0 25 32 26 34 (box_1957) (box_1963)

private theorem box_1965 : Fills 12 11 17 5 1 96 58 :=
  @Fills.splitC 12 11 7 10 2 3 1 0 39 57 58 (box_1953) (box_1964)

private theorem box_1966 : Fills 18 11 17 6 0 146 88 :=
  @Fills.splitA 6 12 11 17 1 5 0 50 96 30 58 (box_1944) (box_1965)

private theorem box_1967 : Fills 18 11 19 8 0 160 86 :=
  @Fills.splitC 18 11 2 17 2 6 0 0 14 146 86 (box_1938) (box_1966)

private theorem box_1968 : Fills 18 11 21 10 0 174 84 :=
  @Fills.splitC 18 11 2 19 2 8 0 0 14 160 84 (box_1938) (box_1967)

private theorem box_1969 : Fills 9 12 10 2 2 42 50 :=
  @Fills.splitB 9 6 6 10 1 1 1 1 42 25 25 (box_1378.swap23) (box_1378.swap23)

private theorem box_1970 : Fills 18 12 10 4 0 84 100 :=
  @Fills.splitA 9 9 12 10 2 2 0 42 42 50 50 (box_1969) (box_1969)

private theorem box_1971 : Fills 8 4 5 0 0 20 16 :=
  @Fills.splitA 4 4 4 5 0 0 0 10 10 8 8 (box_763.swap23) (box_763.swap23)

private theorem box_1972 : Fills 8 4 11 2 0 39 14 :=
  @Fills.splitC 8 4 5 6 0 2 0 0 20 19 14 (box_1971) (box_256.swap23)

private theorem box_1973 : Fills 8 8 5 0 1 19 32 :=
  @Fills.splitC 8 8 2 3 0 0 0 1 8 11 32 (box_354.swap23) (box_333)

private theorem box_1974 : Fills 8 8 6 0 2 22 32 :=
  @Fills.splitB 8 4 4 6 0 0 1 1 22 16 16 (box_77.swap23) (box_77.swap23)

private theorem box_1975 : Fills 8 8 11 0 3 41 32 :=
  @Fills.splitC 8 8 5 6 0 0 1 2 19 22 32 (box_1973) (box_1974)

private theorem box_1976 : Fills 8 12 11 2 3 39 46 :=
  @Fills.splitB 8 4 8 11 2 0 0 3 39 14 32 (box_1972) (box_1975)

private theorem box_1977 : Fills 5 6 5 0 2 10 16 :=
  check_sound (decodeTree 16 63 661218147457375525299173933071448851921808820990270635304891091467864846641149385558824377972489005407759110731083646767155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1978 : Fills 5 6 5 0 2 15 10 :=
  check_sound (decodeTree 8 63 2042507506118862694583300726299341866576377466755834011891696428851273650813195366353457691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1979 : Fills 10 6 5 0 2 25 26 :=
  @Fills.splitA 5 5 6 5 0 0 2 10 15 16 10 (box_1977) (box_1978)

private theorem box_1980 : Fills 10 6 11 3 2 52 23 :=
  @Fills.splitC 10 6 5 6 0 3 2 0 25 27 23 (box_1979) (box_474.swap23)

private theorem box_1981 : Fills 10 6 5 0 0 25 30 :=
  @Fills.splitA 5 5 6 5 0 0 0 10 15 18 12 (box_1576) (box_1098)

private theorem box_1982 : Fills 10 6 11 0 0 55 30 :=
  @Fills.splitC 10 6 5 6 0 0 0 0 25 30 30 (box_1981) (box_308)

private theorem box_1983 : Fills 10 12 11 3 2 52 53 :=
  @Fills.splitB 10 6 6 11 3 0 2 0 52 23 30 (box_1980) (box_1982)

private theorem box_1984 : Fills 18 12 11 5 0 91 99 :=
  @Fills.splitA 8 10 12 11 2 3 0 39 52 46 53 (box_1976) (box_1983)

private theorem box_1985 : Fills 18 12 21 9 0 175 95 :=
  @Fills.splitC 18 12 10 11 4 5 0 0 84 91 95 (box_1970) (box_1984)

private theorem box_1986 : Fills 18 23 21 19 0 165 179 :=
  @Fills.splitB 18 11 12 21 10 9 0 0 165 84 95 (box_1968) (box_1985)

private theorem box_1987 : Fills 18 23 23 23 0 177 175 :=
  @Fills.splitC 18 23 2 21 4 19 0 0 12 165 175 (box_1940) (box_1986)

private theorem box_1988 : Fills 18 23 25 27 0 189 171 :=
  @Fills.splitC 18 23 2 23 4 23 0 0 12 177 171 (box_1940) (box_1987)

private theorem box_1989 : Fills 18 46 25 54 0 162 342 :=
  @Fills.splitB 18 23 23 25 27 27 0 0 162 171 171 (box_1988) (box_1988)

private theorem box_1990 : Fills 8 5 7 0 0 28 20 :=
  @Fills.splitA 4 4 5 7 0 0 0 14 14 10 10 (box_1473) (box_1473)

private theorem box_1991 : Fills 8 11 7 1 1 27 41 :=
  @Fills.splitB 8 5 6 7 0 1 0 1 27 20 21 (box_1990) (box_98)

private theorem box_1992 : Fills 8 5 5 0 0 20 20 :=
  @Fills.splitA 4 4 5 5 0 0 0 10 10 10 10 (box_1317) (box_1317)

private theorem box_1993 : Fills 8 5 9 0 0 36 20 :=
  @Fills.splitC 8 5 4 5 0 0 0 0 16 20 20 (box_1971.swap23) (box_1992)

private theorem box_1994 : Fills 8 6 9 3 0 33 19 :=
  @Fills.splitC 8 6 3 6 1 2 0 0 11 22 19 (box_97) (box_4)

private theorem box_1995 : Fills 8 11 9 3 0 33 39 :=
  @Fills.splitB 8 5 6 9 0 3 0 0 33 20 19 (box_1993) (box_1994)

private theorem box_1996 : Fills 8 11 16 4 1 60 38 :=
  @Fills.splitC 8 11 7 9 1 3 1 0 27 33 38 (box_1991) (box_1995)

private theorem box_1997 : Fills 10 6 6 1 1 29 26 :=
  @Fills.splitA 4 6 6 6 1 0 1 11 18 10 16 (box_3) (box_559)

private theorem box_1998 : Fills 10 11 6 1 1 29 51 :=
  @Fills.splitB 10 5 6 6 0 1 0 1 29 25 26 (box_1981.swap23) (box_1997)

private theorem box_1999 : Fills 10 2 10 0 0 50 10 :=
  @Fills.splitC 10 2 5 5 0 0 0 0 25 25 10 (box_1806.swap23) (box_1806.swap23)

private theorem box_2000 : Fills 10 1 10 0 0 50 5 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2001 : Fills 10 2 4 0 0 22 9 :=
  check_sound (decodeTree 16 63 18350789702623847402812764723594207324187522715703731566192647533879713991512694321253992061215398083010642).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2002 : Fills 10 2 6 0 1 28 9 :=
  check_sound (decodeTree 16 63 16213991859371810619661477485350965458274565582878371820769552410043573350794802507624334865683629215650322609738030941656932545641363354548457531004695511327028813225553773764674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2003 : Fills 10 2 10 0 1 50 9 :=
  @Fills.splitC 10 2 4 6 0 0 0 1 22 28 9 (box_2001) (box_2002)

private theorem box_2004 : Fills 10 3 10 0 1 50 14 :=
  @Fills.splitB 10 1 2 10 0 0 0 1 50 5 9 (box_2000) (box_2003)

private theorem box_2005 : Fills 10 5 10 0 1 50 24 :=
  @Fills.splitB 10 2 3 10 0 0 0 1 50 10 14 (box_1999) (box_2004)

private theorem box_2006 : Fills 10 6 5 0 1 25 28 :=
  @Fills.splitA 5 5 6 5 0 0 1 10 15 17 11 (box_722.swap23) (box_1584.swap23)

private theorem box_2007 : Fills 10 6 10 0 2 50 28 :=
  @Fills.splitC 10 6 5 5 0 0 1 1 25 25 28 (box_2006) (box_2006)

private theorem box_2008 : Fills 10 11 10 0 3 50 52 :=
  @Fills.splitB 10 5 6 10 0 0 1 2 50 24 28 (box_2005) (box_2007)

private theorem box_2009 : Fills 10 11 16 1 4 79 51 :=
  @Fills.splitC 10 11 6 10 1 0 1 3 29 50 51 (box_1998) (box_2008)

private theorem box_2010 : Fills 18 11 16 5 0 139 89 :=
  @Fills.splitA 8 10 11 16 4 1 0 60 79 38 51 (box_1996) (box_2009)

private theorem box_2011 : Fills 18 11 18 7 0 153 87 :=
  @Fills.splitC 18 11 2 16 2 5 0 0 14 139 87 (box_1938) (box_2010)

private theorem box_2012 : Fills 18 11 20 9 0 167 85 :=
  @Fills.splitC 18 11 2 18 2 7 0 0 14 153 85 (box_1938) (box_2011)

private theorem box_2013 : Fills 18 11 22 11 0 181 83 :=
  @Fills.splitC 18 11 2 20 2 9 0 0 14 167 83 (box_1938) (box_2012)

private theorem box_2014 : Fills 18 12 22 10 0 182 94 :=
  @Fills.splitC 18 12 11 11 5 5 0 0 91 91 94 (box_1984) (box_1984)

private theorem box_2015 : Fills 18 23 22 21 0 171 177 :=
  @Fills.splitB 18 11 12 22 11 10 0 0 171 83 94 (box_2013) (box_2014)

private theorem box_2016 : Fills 18 23 24 25 0 183 173 :=
  @Fills.splitC 18 23 2 22 4 21 0 0 12 171 173 (box_1940) (box_2015)

private theorem box_2017 : Fills 18 23 26 29 0 195 169 :=
  @Fills.splitC 18 23 2 24 4 25 0 0 12 183 169 (box_1940) (box_2016)

private theorem box_2018 : Fills 18 46 26 58 0 166 338 :=
  @Fills.splitB 18 23 23 26 29 29 0 0 166 169 169 (box_2017) (box_2017)

private theorem box_2019 : Fills 18 46 51 112 0 328 284 :=
  @Fills.splitC 18 46 25 26 54 58 0 0 162 166 284 (box_1989) (box_2018)

private theorem box_2020 : Fills 9 12 4 2 2 14 50 :=
  @Fills.splitB 9 6 6 4 1 1 1 1 14 25 25 (box_1638) (box_1638)

private theorem box_2021 : Fills 9 12 12 3 3 49 49 :=
  @Fills.splitC 9 12 4 8 2 1 2 1 14 35 49 (box_2020) (box_1890.swap23)

private theorem box_2022 : Fills 18 12 12 6 0 98 98 :=
  @Fills.splitA 9 9 12 12 3 3 0 49 49 49 49 (box_2021) (box_2021)

private theorem box_2023 : Fills 18 24 12 12 0 92 196 :=
  @Fills.splitB 18 12 12 12 6 6 0 0 92 98 98 (box_2022) (box_2022)

private theorem box_2024 : Fills 3 12 6 0 2 9 17 :=
  check_sound (decodeTree 16 63 3433341771203507806146123414954724243365194685318618648271407688968081199207864166779667298975032987550386873919317041612705911011812985963800953329986109539).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2025 : Fills 6 12 6 0 2 17 36 :=
  @Fills.splitB 6 6 6 6 0 0 1 1 17 18 18 (box_174.swap23) (box_174.swap23)

private theorem box_2026 : Fills 9 12 6 0 2 26 53 :=
  @Fills.splitA 3 6 12 6 0 0 2 9 17 17 36 (box_2024) (box_2025)

private theorem box_2027 : Fills 4 12 7 4 1 9 20 :=
  @Fills.splitB 4 6 6 7 1 3 1 0 9 11 9 (box_102.swap23) (box_20.swap23)

private theorem box_2028 : Fills 5 2 7 0 2 16 4 :=
  check_sound (decodeTree 16 63 153956369647670108578321935529257161318180847029654648028419685744261248133876241021996909547180123364560709681204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2029 : Fills 5 10 7 0 3 16 25 :=
  @Fills.splitC 5 10 3 4 0 0 3 0 6 10 25 (box_1954.swap23) (box_1338)

private theorem box_2030 : Fills 5 12 7 0 5 16 29 :=
  @Fills.splitB 5 2 10 7 0 0 2 3 16 4 25 (box_2028) (box_2029)

private theorem box_2031 : Fills 9 12 7 4 1 25 49 :=
  @Fills.splitA 4 5 12 7 4 0 1 9 16 20 29 (box_2027) (box_2030)

private theorem box_2032 : Fills 9 12 13 4 3 51 49 :=
  @Fills.splitC 9 12 6 7 0 4 2 1 26 25 49 (box_2026) (box_2031)

private theorem box_2033 : Fills 9 6 6 0 2 27 24 :=
  @Fills.splitA 3 6 6 6 0 0 2 9 18 8 16 (box_1151.swap23) (box_559)

private theorem box_2034 : Fills 9 12 6 0 2 27 51 :=
  @Fills.splitB 9 6 6 6 0 0 0 2 27 27 24 (box_742) (box_2033)

private theorem box_2035 : Fills 4 6 7 1 3 13 9 :=
  check_sound (decodeTree 8 63 820745546142135551331062062751341952182075501410469581424049401501437702607838486155186223096014784065886424825302428859107087648716933695230800941660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2036 : Fills 5 2 7 1 0 15 4 :=
  check_sound (decodeTree 8 63 1796010143534638098369356879115468492061452630279934044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2037 : Fills 5 6 7 2 2 14 12 :=
  @Fills.splitB 5 2 4 7 1 1 0 2 14 4 8 (box_2036) (box_572.swap23)

private theorem box_2038 : Fills 9 6 7 3 1 27 21 :=
  @Fills.splitA 4 5 6 7 1 2 1 13 14 9 12 (box_2035) (box_2037)

private theorem box_2039 : Fills 9 12 7 3 2 27 48 :=
  @Fills.splitB 9 6 6 7 3 0 1 1 27 21 27 (box_2038) (box_963.swap23)

private theorem box_2040 : Fills 9 12 13 3 4 54 48 :=
  @Fills.splitC 9 12 6 7 0 3 2 2 27 27 48 (box_2034) (box_2039)

private theorem box_2041 : Fills 18 12 13 7 0 105 97 :=
  @Fills.splitA 9 9 12 13 4 3 0 51 54 49 48 (box_2032) (box_2040)

private theorem box_2042 : Fills 18 24 13 14 0 98 194 :=
  @Fills.splitB 18 12 12 13 7 7 0 0 98 97 97 (box_2041) (box_2041)

private theorem box_2043 : Fills 18 24 25 26 0 190 182 :=
  @Fills.splitC 18 24 12 13 12 14 0 0 92 98 182 (box_2023) (box_2042)

private theorem box_2044 : Fills 18 47 25 53 0 163 353 :=
  @Fills.splitB 18 23 24 25 27 26 0 0 163 171 182 (box_1988) (box_2043)

private theorem box_2045 : Fills 18 24 26 28 0 196 180 :=
  @Fills.splitC 18 24 13 13 14 14 0 0 98 98 180 (box_2042) (box_2042)

private theorem box_2046 : Fills 18 47 26 57 0 167 349 :=
  @Fills.splitB 18 23 24 26 29 28 0 0 167 169 180 (box_2017) (box_2045)

private theorem box_2047 : Fills 18 47 51 110 0 330 296 :=
  @Fills.splitC 18 47 25 26 53 57 0 0 163 167 296 (box_2044) (box_2046)

private theorem box_2048 : Fills 18 93 51 222 0 218 580 :=
  @Fills.splitB 18 46 47 51 112 110 0 0 218 284 296 (box_2019) (box_2047)

private theorem box_2049 : Fills 18 185 51 440 0 0 1156 :=
  @Fills.splitB 18 92 93 51 218 222 0 0 0 576 580 (box_1936) (box_2048)

private theorem box_2050 : Fills 18 9 6 3 0 49 73 :=
  @Fills.splitA 9 9 9 6 3 0 0 24 25 34 39 (box_1704) (box_1419)

private theorem box_2051 : Fills 18 10 6 2 0 50 86 :=
  @Fills.splitA 9 9 10 6 1 1 0 25 25 43 43 (box_1378) (box_1378)

private theorem box_2052 : Fills 18 19 6 5 0 47 159 :=
  @Fills.splitB 18 9 10 6 3 2 0 0 47 73 86 (box_2050) (box_2051)

private theorem box_2053 : Fills 18 9 12 6 0 98 70 :=
  @Fills.splitA 9 9 9 12 3 3 0 49 49 35 35 (box_1381.swap23) (box_1381.swap23)

private theorem box_2054 : Fills 18 19 12 10 0 94 154 :=
  @Fills.splitB 18 9 10 12 6 4 0 0 94 70 84 (box_2053) (box_1970.swap23)

private theorem box_2055 : Fills 18 19 24 20 0 188 144 :=
  @Fills.splitC 18 19 12 12 10 10 0 0 94 94 144 (box_2054) (box_2054)

private theorem box_2056 : Fills 18 19 30 25 0 235 139 :=
  @Fills.splitC 18 19 6 24 5 20 0 0 47 188 139 (box_2052) (box_2055)

private theorem box_2057 : Fills 4 10 4 2 0 6 17 :=
  @Fills.splitB 4 5 5 4 0 2 0 0 6 10 7 (box_763) (box_444.swap23)

private theorem box_2058 : Fills 9 10 4 2 0 15 42 :=
  @Fills.splitA 4 5 10 4 2 0 0 6 9 17 25 (box_2057) (box_726)

private theorem box_2059 : Fills 9 10 7 2 2 27 42 :=
  @Fills.splitC 9 10 3 4 0 2 2 0 12 15 42 (box_1376) (box_2058)

private theorem box_2060 : Fills 9 10 13 3 3 52 41 :=
  @Fills.splitC 9 10 6 7 1 2 1 2 25 27 41 (box_1378) (box_2059)

private theorem box_2061 : Fills 18 10 13 6 0 104 82 :=
  @Fills.splitA 9 9 10 13 3 3 0 52 52 41 41 (box_2060) (box_2060)

private theorem box_2062 : Fills 18 19 13 14 0 96 150 :=
  @Fills.splitB 18 9 10 13 8 6 0 0 96 68 82 (box_1060.swap23) (box_2061)

private theorem box_2063 : Fills 18 19 25 24 0 190 140 :=
  @Fills.splitC 18 19 12 13 10 14 0 0 94 96 140 (box_2054) (box_2062)

private theorem box_2064 : Fills 18 19 31 29 0 237 135 :=
  @Fills.splitC 18 19 6 25 5 24 0 0 47 190 135 (box_2052) (box_2063)

private theorem box_2065 : Fills 18 19 61 54 0 472 110 :=
  @Fills.splitC 18 19 30 31 25 29 0 0 235 237 110 (box_2056) (box_2064)

private theorem box_2066 : Fills 18 19 67 59 0 519 105 :=
  @Fills.splitC 18 19 6 61 5 54 0 0 47 472 105 (box_2052) (box_2065)

private theorem box_2067 : Fills 18 19 134 118 0 1038 46 :=
  @Fills.splitC 18 19 67 67 59 59 0 0 519 519 46 (box_2066) (box_2066)

private theorem box_2068 : Fills 8 5 3 0 0 12 20 :=
  check_sound (decodeTree 16 63 4563833236023594136569713207760156824639030807185548483035841303899294337915727754170163718005566613082216827120807182429131739676803653927613304406686958939526535670247770960228519126895321154).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2069 : Fills 8 10 3 1 0 11 37 :=
  @Fills.splitB 8 5 5 3 0 1 0 0 11 20 17 (box_2068) (box_137.swap23)

private theorem box_2070 : Fills 18 10 3 1 0 25 87 :=
  @Fills.splitA 8 10 10 3 1 0 0 11 14 37 50 (box_2069) (box_2004.swap23)

private theorem box_2071 : Fills 18 20 3 2 0 24 174 :=
  @Fills.splitB 18 10 10 3 1 1 0 0 24 87 87 (box_2070) (box_2070)

private theorem box_2072 : Fills 9 11 3 0 2 12 49 :=
  @Fills.splitB 9 5 6 3 0 0 1 1 12 22 27 (box_629.swap23) (box_655)

private theorem box_2073 : Fills 9 4 3 1 0 13 14 :=
  check_sound (decodeTree 16 63 43335524356875253414805970238337886480756937756023227300834123282386457923882975998178638596812902865811599589031948361272938562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2074 : Fills 9 11 3 2 0 12 41 :=
  @Fills.splitB 9 4 7 3 1 1 0 0 12 14 27 (box_2073) (box_1835)

private theorem box_2075 : Fills 18 11 3 2 0 24 90 :=
  @Fills.splitA 9 9 11 3 0 2 0 12 12 49 41 (box_2072) (box_2074)

private theorem box_2076 : Fills 18 21 3 3 0 23 177 :=
  @Fills.splitB 18 10 11 3 1 2 0 0 23 87 90 (box_2070) (box_2075)

private theorem box_2077 : Fills 18 41 3 5 0 21 351 :=
  @Fills.splitB 18 20 21 3 2 3 0 0 21 174 177 (box_2071) (box_2076)

private theorem box_2078 : Fills 18 42 3 6 0 20 354 :=
  @Fills.splitB 18 21 21 3 3 3 0 0 20 177 177 (box_2076) (box_2076)

private theorem box_2079 : Fills 18 83 3 11 0 15 705 :=
  @Fills.splitB 18 41 42 3 5 6 0 0 15 351 354 (box_2077) (box_2078)

private theorem box_2080 : Fills 8 6 4 0 1 14 25 :=
  @Fills.splitA 4 4 6 4 0 0 1 6 8 14 11 (box_842) (box_76)

private theorem box_2081 : Fills 4 6 6 1 1 8 13 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919971053277710771643169017201805247438962003070988888622131846826324530004216244436382359636).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2082 : Fills 8 6 6 2 0 19 23 :=
  @Fills.splitA 4 4 6 6 1 1 0 11 8 10 13 (box_3) (box_2081)

private theorem box_2083 : Fills 8 6 10 2 1 33 23 :=
  @Fills.splitC 8 6 4 6 0 2 1 0 14 19 23 (box_2080) (box_2082)

private theorem box_2084 : Fills 8 6 5 0 3 16 24 :=
  @Fills.splitA 4 4 6 5 0 0 3 8 8 12 12 (box_557) (box_557)

private theorem box_2085 : Fills 8 6 10 1 3 34 23 :=
  @Fills.splitC 8 6 5 5 0 1 3 0 16 18 23 (box_2084) (box_124)

private theorem box_2086 : Fills 8 12 10 3 4 32 46 :=
  @Fills.splitB 8 6 6 10 2 1 1 3 32 23 23 (box_2083) (box_2085)

private theorem box_2087 : Fills 10 6 10 2 2 47 25 :=
  @Fills.splitC 10 6 4 6 1 1 1 1 18 29 25 (box_422) (box_1997)

private theorem box_2088 : Fills 10 6 5 2 0 22 26 :=
  @Fills.splitA 5 5 6 5 0 2 0 10 12 16 10 (box_1977) (box_437)

private theorem box_2089 : Fills 10 6 10 2 1 47 26 :=
  @Fills.splitC 10 6 5 5 0 2 1 0 25 22 26 (box_2006) (box_2088)

private theorem box_2090 : Fills 10 12 10 4 3 45 51 :=
  @Fills.splitB 10 6 6 10 2 2 2 1 45 25 26 (box_2087) (box_2089)

private theorem box_2091 : Fills 18 12 10 7 0 77 97 :=
  @Fills.splitA 8 10 12 10 3 4 0 32 45 46 51 (box_2086) (box_2090)

private theorem box_2092 : Fills 18 12 20 11 0 161 93 :=
  @Fills.splitC 18 12 10 10 7 4 0 0 77 84 93 (box_2091) (box_1970)

private theorem box_2093 : Fills 18 12 39 21 0 315 83 :=
  @Fills.splitC 18 12 19 20 10 11 0 0 154 161 83 (box_2054.swap23) (box_2092)

private theorem box_2094 : Fills 18 29 13 18 0 94 232 :=
  @Fills.splitB 18 5 24 13 4 14 0 0 94 38 194 (box_675.swap23) (box_2042)

private theorem box_2095 : Fills 18 5 26 8 0 216 34 :=
  @Fills.splitC 18 5 13 13 4 4 0 0 108 108 34 (box_675.swap23) (box_675.swap23)

private theorem box_2096 : Fills 18 29 26 36 0 188 214 :=
  @Fills.splitB 18 5 24 26 8 28 0 0 188 34 180 (box_2095) (box_2045)

private theorem box_2097 : Fills 18 29 39 54 0 282 196 :=
  @Fills.splitC 18 29 13 26 18 36 0 0 94 188 196 (box_2094) (box_2096)

private theorem box_2098 : Fills 18 41 39 75 0 261 279 :=
  @Fills.splitB 18 12 29 39 21 54 0 0 261 83 196 (box_2093) (box_2097)

private theorem box_2099 : Fills 9 4 13 2 1 54 15 :=
  @Fills.splitC 9 4 3 10 0 2 1 0 12 42 15 (box_832.swap23) (box_2058.swap23)

private theorem box_2100 : Fills 4 10 7 1 2 12 19 :=
  @Fills.splitB 4 4 6 7 0 1 1 1 12 8 11 (box_31.swap23) (box_102.swap23)

private theorem box_2101 : Fills 9 10 7 1 2 28 44 :=
  @Fills.splitA 4 5 10 7 1 0 2 12 16 19 25 (box_2100) (box_2029)

private theorem box_2102 : Fills 9 10 13 1 2 55 44 :=
  @Fills.splitC 9 10 6 7 0 1 0 2 27 28 44 (box_1912.swap23) (box_2101)

private theorem box_2103 : Fills 9 14 13 3 3 53 59 :=
  @Fills.splitB 9 4 10 13 2 1 1 2 53 15 44 (box_2099) (box_2102)

private theorem box_2104 : Fills 18 14 13 6 0 106 118 :=
  @Fills.splitA 9 9 14 13 3 3 0 53 53 59 59 (box_2103) (box_2103)

private theorem box_2105 : Fills 18 19 13 10 0 102 156 :=
  @Fills.splitB 18 5 14 13 4 6 0 0 102 38 118 (box_675.swap23) (box_2104)

private theorem box_2106 : Fills 9 10 6 0 2 27 42 :=
  @Fills.splitB 9 5 5 6 0 0 1 1 27 21 21 (box_656.swap23) (box_656.swap23)

private theorem box_2107 : Fills 3 5 7 2 1 11 3 :=
  check_sound (decodeTree 8 63 2353228163821878142096226998754213707828235998120115357445933011362282575770024016529365556074032191960113180).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2108 : Fills 3 10 7 4 2 9 6 :=
  @Fills.splitB 3 5 5 7 2 2 1 1 9 3 3 (box_2107) (box_2107)

private theorem box_2109 : Fills 6 5 7 0 3 16 16 :=
  check_sound (decodeTree 16 63 328839129475636356076582704035300204573700855266887726384666755372785479448912070163347395584139123292151032416524837126315368369663417256028490755100874008128610197576928421038214028549680846973513467940970548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2110 : Fills 6 10 7 0 6 16 32 :=
  @Fills.splitB 6 5 5 7 0 0 3 3 16 16 16 (box_2109) (box_2109)

private theorem box_2111 : Fills 9 10 7 4 2 25 38 :=
  @Fills.splitA 3 6 10 7 4 0 2 9 16 6 32 (box_2108) (box_2110)

private theorem box_2112 : Fills 9 10 13 4 4 52 38 :=
  @Fills.splitC 9 10 6 7 0 4 2 2 27 25 38 (box_2106) (box_2111)

private theorem box_2113 : Fills 18 10 13 8 0 104 76 :=
  @Fills.splitA 9 9 10 13 4 4 0 52 52 38 38 (box_2112) (box_2112)

private theorem box_2114 : Fills 18 22 13 15 0 97 173 :=
  @Fills.splitB 18 10 12 13 8 7 0 0 97 76 97 (box_2113) (box_2041)

private theorem box_2115 : Fills 18 41 13 25 0 87 329 :=
  @Fills.splitB 18 19 22 13 10 15 0 0 87 156 173 (box_2105) (box_2114)

private theorem box_2116 : Fills 9 10 8 1 1 35 42 :=
  @Fills.splitB 9 4 6 8 0 1 0 1 35 18 24 (box_1456.swap23) (box_1395.swap23)

private theorem box_2117 : Fills 9 10 14 3 3 58 40 :=
  @Fills.splitC 9 10 6 8 2 1 2 1 23 35 40 (box_1212.swap23) (box_2116)

private theorem box_2118 : Fills 18 10 14 6 0 116 80 :=
  @Fills.splitA 9 9 10 14 3 3 0 58 58 40 40 (box_2117) (box_2117)

private theorem box_2119 : Fills 18 20 14 12 0 110 160 :=
  @Fills.splitB 18 10 10 14 6 6 0 0 110 80 80 (box_2118) (box_2118)

private theorem box_2120 : Fills 9 9 14 3 5 55 36 :=
  @Fills.splitC 9 9 6 8 0 3 1 4 27 28 36 (box_776.swap23) (box_847)

private theorem box_2121 : Fills 9 9 14 5 3 55 33 :=
  @Fills.splitC 9 9 4 10 4 1 1 2 11 44 33 (box_1062.swap23) (box_1412.swap23)

private theorem box_2122 : Fills 18 9 14 8 0 110 69 :=
  @Fills.splitA 9 9 9 14 3 5 0 55 55 36 33 (box_2120) (box_2121)

private theorem box_2123 : Fills 9 2 5 0 1 18 9 :=
  check_sound (decodeTree 16 63 661218147457375525299173933071448851921808820990270615029135346679308210048351508381378111765838819421981947446247733624898).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2124 : Fills 9 2 11 0 1 45 9 :=
  @Fills.splitC 9 2 5 6 0 0 1 0 18 27 9 (box_2123) (box_654.swap23)

private theorem box_2125 : Fills 9 11 11 4 3 41 45 :=
  @Fills.splitB 9 2 9 11 0 4 1 2 41 9 36 (box_2124) (box_1447)

private theorem box_2126 : Fills 9 11 14 4 5 53 45 :=
  @Fills.splitC 9 11 3 11 0 4 2 3 12 41 45 (box_2072) (box_2125)

private theorem box_2127 : Fills 9 11 14 5 4 56 41 :=
  @Fills.splitC 9 11 6 8 2 3 2 2 24 32 41 (box_1203) (box_1747)

private theorem box_2128 : Fills 18 11 14 9 0 109 86 :=
  @Fills.splitA 9 9 11 14 4 5 0 53 56 45 41 (box_2126) (box_2127)

private theorem box_2129 : Fills 18 20 14 17 0 101 155 :=
  @Fills.splitB 18 9 11 14 8 9 0 0 101 69 86 (box_2122) (box_2128)

private theorem box_2130 : Fills 18 20 28 29 0 211 143 :=
  @Fills.splitC 18 20 14 14 12 17 0 0 110 101 143 (box_2119) (box_2129)

private theorem box_2131 : Fills 18 21 28 28 0 212 154 :=
  @Fills.splitC 18 21 14 14 14 14 0 0 106 106 154 (box_1883.swap23) (box_1883.swap23)

private theorem box_2132 : Fills 18 41 28 57 0 183 297 :=
  @Fills.splitB 18 20 21 28 29 28 0 0 183 143 154 (box_2130) (box_2131)

private theorem box_2133 : Fills 18 41 41 82 0 270 272 :=
  @Fills.splitC 18 41 13 28 25 57 0 0 87 183 272 (box_2115) (box_2132)

private theorem box_2134 : Fills 18 41 80 157 0 531 197 :=
  @Fills.splitC 18 41 39 41 75 82 0 0 261 270 197 (box_2098) (box_2133)

private theorem box_2135 : Fills 8 2 4 0 0 16 8 :=
  check_sound (decodeTree 16 63 9176794179074299776772181135460464135416293044366900695342592473590662245735364623399317907716115026706498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2136 : Fills 8 2 5 0 0 20 8 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677946009426421059018871751246758372529911771874903490336471793807342750049708636703402645312228742897377346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2137 : Fills 8 2 9 0 0 36 8 :=
  @Fills.splitC 8 2 4 5 0 0 0 0 16 20 8 (box_2135) (box_2136)

private theorem box_2138 : Fills 4 2 9 0 0 18 4 :=
  check_sound (decodeTree 16 63 2583038072171894609111244082121835708059695445438108234436776813431577337534833087515297703268183478040497477916304080964).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2139 : Fills 6 2 9 0 0 27 6 :=
  check_sound (decodeTree 16 63 2583038226081292831856141671071601454921984319397516469967647426461552236895686401962073343646473081915555803564302139460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2140 : Fills 10 2 9 0 0 45 10 :=
  @Fills.splitA 4 6 2 9 0 0 0 18 27 4 6 (box_2138) (box_2139)

private theorem box_2141 : Fills 18 2 9 0 0 81 18 :=
  @Fills.splitA 8 10 2 9 0 0 0 36 45 8 10 (box_2137) (box_2140)

private theorem box_2142 : Fills 8 2 5 0 1 16 8 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677372634772423541140969046022932850794712630627611420055537396597495679048319594562921677299343779707519042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2143 : Fills 8 2 10 0 1 36 8 :=
  @Fills.splitC 8 2 5 5 0 0 0 1 20 16 8 (box_2136) (box_2142)

private theorem box_2144 : Fills 18 2 10 1 0 81 17 :=
  @Fills.splitA 8 10 2 10 0 1 0 36 45 8 9 (box_2143) (box_1808.swap23)

private theorem box_2145 : Fills 18 2 19 1 0 162 17 :=
  @Fills.splitC 18 2 9 10 0 1 0 0 81 81 17 (box_2141) (box_2144)

private theorem box_2146 : Fills 9 2 8 0 0 36 9 :=
  check_sound (decodeTree 32 63 7061427716839718960006649409112291025712155168806078761933120665716397841091897895105757716718235891293459965677937491016673866018952671632885326616701128365382795925702397160936510204023533512376832073891989400510494862113497634812497903485058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2147 : Fills 9 2 17 0 1 72 9 :=
  @Fills.splitC 9 2 8 9 0 0 0 1 36 36 9 (box_2146) (box_1532)

private theorem box_2148 : Fills 9 2 17 1 0 72 8 :=
  @Fills.splitC 9 2 8 9 0 1 0 0 36 36 8 (box_2146) (box_1830.swap23)

private theorem box_2149 : Fills 18 2 17 1 0 144 17 :=
  @Fills.splitA 9 9 2 17 0 1 0 72 72 9 8 (box_2147) (box_2148)

private theorem box_2150 : Fills 2 17 2 0 0 2 17 :=
  check_sound (decodeTree 16 63 153961066732975606115432380437513640922182958035236377236427592871917231428031683539778543636773176710477353844867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2151 : Fills 2 8 8 0 4 7 8 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272598861669843183405023161607666149659621740630230767823000350345719141751137487882423930665242256436630671490942130535009468452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2152 : Fills 2 8 15 0 8 13 8 :=
  @Fills.splitC 2 8 7 8 0 0 4 4 6 7 8 (box_1401.swap23) (box_2151)

private theorem box_2153 : Fills 2 9 2 0 0 2 9 :=
  check_sound (decodeTree 8 63 349471323626139398120986104266065829281827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2154 : Fills 2 9 3 0 0 3 9 :=
  check_sound (decodeTree 8 63 1650331665437184755543234089176488386709128966080174444016943139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2155 : Fills 2 4 8 0 4 6 4 :=
  check_sound (decodeTree 8 63 29729633088786568809335463936340884471587760593142646210948225755858896037753892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2156 : Fills 2 5 8 0 5 6 5 :=
  check_sound (decodeTree 8 63 2043011646963888913209214281757797225159645690998821416037052073364589804237707559423295524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2157 : Fills 2 9 8 0 9 6 9 :=
  @Fills.splitB 2 4 5 8 0 0 4 5 6 4 5 (box_2155) (box_2156)

private theorem box_2158 : Fills 2 9 11 0 9 9 9 :=
  @Fills.splitC 2 9 3 8 0 0 0 9 3 6 9 (box_2154) (box_2157)

private theorem box_2159 : Fills 2 9 13 0 9 11 9 :=
  @Fills.splitC 2 9 2 11 0 0 0 9 2 9 9 (box_2153) (box_2158)

private theorem box_2160 : Fills 2 9 15 0 9 13 9 :=
  @Fills.splitC 2 9 2 13 0 0 0 9 2 11 9 (box_2153) (box_2159)

private theorem box_2161 : Fills 2 17 15 0 17 13 17 :=
  @Fills.splitB 2 8 9 15 0 0 8 9 13 8 9 (box_2152) (box_2160)

private theorem box_2162 : Fills 2 17 17 0 17 15 17 :=
  @Fills.splitC 2 17 2 15 0 0 0 17 2 13 17 (box_2150) (box_2161)

private theorem box_2163 : Fills 8 8 4 0 0 18 28 :=
  @Fills.splitB 8 4 4 4 0 0 0 0 18 14 14 (box_862) (box_862)

private theorem box_2164 : Fills 8 8 4 4 0 11 24 :=
  @Fills.splitB 8 4 4 4 2 2 0 0 11 12 12 (box_82.swap23) (box_82.swap23)

private theorem box_2165 : Fills 8 8 8 4 0 29 24 :=
  @Fills.splitC 8 8 4 4 0 4 0 0 18 11 24 (box_2163) (box_2164)

private theorem box_2166 : Fills 16 8 8 4 0 58 55 :=
  @Fills.splitA 8 8 8 8 0 4 0 29 29 31 24 (box_62) (box_2165)

private theorem box_2167 : Fills 2 4 8 1 0 7 3 :=
  check_sound (decodeTree 8 63 29729633088732648916001162656751550441413721331795292693940630346559095273308196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2168 : Fills 2 5 8 2 0 6 3 :=
  check_sound (decodeTree 8 63 140394691328097261918557656235451458205248072327142140457369285048980344585891700936398985628914135140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2169 : Fills 2 9 8 3 0 5 6 :=
  @Fills.splitB 2 4 5 8 1 2 0 0 5 3 3 (box_2167) (box_2168)

private theorem box_2170 : Fills 6 3 8 0 1 22 9 :=
  check_sound (decodeTree 16 63 1168271273412942278741094185204830340913776095372923174354677497080904940137145578035488789552330524217725318280381201250776983704083598520571085276507406772964299384623125129996225776094349623364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2171 : Fills 6 9 8 0 3 22 27 :=
  @Fills.splitB 6 3 6 8 0 0 1 2 22 9 18 (box_2170) (box_534.swap23)

private theorem box_2172 : Fills 8 5 8 0 2 32 18 :=
  @Fills.splitC 8 5 4 4 0 0 1 1 16 16 18 (box_138.swap23) (box_138.swap23)

private theorem box_2173 : Fills 8 9 8 0 3 32 33 :=
  @Fills.splitB 8 4 5 8 0 0 1 2 32 15 18 (box_356) (box_2172)

private theorem box_2174 : Fills 14 9 8 0 3 54 60 :=
  @Fills.splitA 6 8 9 8 0 0 3 22 32 27 33 (box_2171) (box_2173)

private theorem box_2175 : Fills 16 9 8 3 0 59 66 :=
  @Fills.splitA 2 14 9 8 3 0 0 5 54 6 60 (box_2169) (box_2174)

private theorem box_2176 : Fills 16 17 8 7 0 55 121 :=
  @Fills.splitB 16 8 9 8 4 3 0 0 55 55 66 (box_2166) (box_2175)

private theorem box_2177 : Fills 16 7 9 2 0 66 54 :=
  @Fills.splitA 8 8 7 9 1 1 0 33 33 27 27 (box_140) (box_140)

private theorem box_2178 : Fills 8 10 9 4 4 30 32 :=
  @Fills.splitB 8 5 5 9 2 2 2 2 30 16 16 (box_810.swap23) (box_810.swap23)

private theorem box_2179 : Fills 16 10 9 8 0 60 64 :=
  @Fills.splitA 8 8 10 9 4 4 0 30 30 32 32 (box_2178) (box_2178)

private theorem box_2180 : Fills 16 17 9 10 0 58 118 :=
  @Fills.splitB 16 7 10 9 2 8 0 0 58 54 64 (box_2177) (box_2179)

private theorem box_2181 : Fills 16 17 17 17 0 113 111 :=
  @Fills.splitC 16 17 8 9 7 10 0 0 55 58 111 (box_2176) (box_2180)

private theorem box_2182 : Fills 18 17 17 17 0 128 128 :=
  @Fills.splitA 2 16 17 17 0 17 0 15 113 17 111 (box_2162) (box_2181)

private theorem box_2183 : Fills 18 19 17 18 0 127 145 :=
  @Fills.splitB 18 2 17 17 1 17 0 0 127 17 128 (box_2149) (box_2182)

private theorem box_2184 : Fills 18 19 19 19 0 144 144 :=
  @Fills.splitC 18 19 2 17 1 18 0 0 17 127 144 (box_2145.swap23) (box_2183)

private theorem box_2185 : Fills 18 21 19 20 0 143 161 :=
  @Fills.splitB 18 2 19 19 1 19 0 0 143 17 144 (box_2145) (box_2184)

private theorem box_2186 : Fills 9 4 2 0 0 9 18 :=
  check_sound (decodeTree 16 63 8962975702306466981798752221955514285739781750549890896274688054118940817079218695389308272706).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2187 : Fills 9 10 2 0 0 9 45 :=
  @Fills.splitB 9 4 6 2 0 0 0 0 9 18 27 (box_2186) (box_654)

private theorem box_2188 : Fills 18 10 2 0 0 18 90 :=
  @Fills.splitA 9 9 10 2 0 0 0 9 9 45 45 (box_2187) (box_2187)

private theorem box_2189 : Fills 9 11 2 1 0 8 45 :=
  @Fills.splitB 9 5 6 2 1 0 0 0 8 18 27 (box_919.swap23) (box_654)

private theorem box_2190 : Fills 18 11 2 1 0 17 90 :=
  @Fills.splitA 9 9 11 2 0 1 0 9 8 45 45 (box_2124.swap23) (box_2189)

private theorem box_2191 : Fills 18 21 2 1 0 17 180 :=
  @Fills.splitB 18 10 11 2 0 1 0 0 17 90 90 (box_2188) (box_2190)

private theorem box_2192 : Fills 18 21 21 21 0 160 160 :=
  @Fills.splitC 18 21 2 19 1 20 0 0 17 143 160 (box_2191) (box_2185)

private theorem box_2193 : Fills 18 21 40 41 0 303 140 :=
  @Fills.splitC 18 21 19 21 20 21 0 0 143 160 140 (box_2185) (box_2192)

private theorem box_2194 : Fills 18 42 40 82 0 262 280 :=
  @Fills.splitB 18 21 21 40 41 41 0 0 262 140 140 (box_2193) (box_2193)

private theorem box_2195 : Fills 18 42 80 164 0 524 198 :=
  @Fills.splitC 18 42 40 40 82 82 0 0 262 262 198 (box_2194) (box_2194)

private theorem box_2196 : Fills 18 83 80 321 0 367 395 :=
  @Fills.splitB 18 41 42 80 157 164 0 0 367 197 198 (box_2134) (box_2195)

private theorem box_2197 : Fills 18 83 83 332 0 382 384 :=
  @Fills.splitC 18 83 3 80 11 321 0 0 15 367 384 (box_2079) (box_2196)

private theorem box_2198 : Fills 18 83 86 343 0 397 373 :=
  @Fills.splitC 18 83 3 83 11 332 0 0 15 382 373 (box_2079) (box_2197)

private theorem box_2199 : Fills 18 83 89 354 0 412 362 :=
  @Fills.splitC 18 83 3 86 11 343 0 0 15 397 362 (box_2079) (box_2198)

private theorem box_2200 : Fills 18 83 92 365 0 427 351 :=
  @Fills.splitC 18 83 3 89 11 354 0 0 15 412 351 (box_2079) (box_2199)

private theorem box_2201 : Fills 18 83 95 376 0 442 340 :=
  @Fills.splitC 18 83 3 92 11 365 0 0 15 427 340 (box_2079) (box_2200)

private theorem box_2202 : Fills 18 83 98 387 0 457 329 :=
  @Fills.splitC 18 83 3 95 11 376 0 0 15 442 329 (box_2079) (box_2201)

private theorem box_2203 : Fills 18 83 101 398 0 472 318 :=
  @Fills.splitC 18 83 3 98 11 387 0 0 15 457 318 (box_2079) (box_2202)

private theorem box_2204 : Fills 18 83 104 409 0 487 307 :=
  @Fills.splitC 18 83 3 101 11 398 0 0 15 472 307 (box_2079) (box_2203)

private theorem box_2205 : Fills 18 83 107 420 0 502 296 :=
  @Fills.splitC 18 83 3 104 11 409 0 0 15 487 296 (box_2079) (box_2204)

private theorem box_2206 : Fills 18 83 110 431 0 517 285 :=
  @Fills.splitC 18 83 3 107 11 420 0 0 15 502 285 (box_2079) (box_2205)

private theorem box_2207 : Fills 18 83 113 442 0 532 274 :=
  @Fills.splitC 18 83 3 110 11 431 0 0 15 517 274 (box_2079) (box_2206)

private theorem box_2208 : Fills 18 83 116 453 0 547 263 :=
  @Fills.splitC 18 83 3 113 11 442 0 0 15 532 263 (box_2079) (box_2207)

private theorem box_2209 : Fills 18 83 119 464 0 562 252 :=
  @Fills.splitC 18 83 3 116 11 453 0 0 15 547 252 (box_2079) (box_2208)

private theorem box_2210 : Fills 18 83 122 475 0 577 241 :=
  @Fills.splitC 18 83 3 119 11 464 0 0 15 562 241 (box_2079) (box_2209)

private theorem box_2211 : Fills 18 83 125 486 0 592 230 :=
  @Fills.splitC 18 83 3 122 11 475 0 0 15 577 230 (box_2079) (box_2210)

private theorem box_2212 : Fills 18 83 128 497 0 607 219 :=
  @Fills.splitC 18 83 3 125 11 486 0 0 15 592 219 (box_2079) (box_2211)

private theorem box_2213 : Fills 18 83 131 508 0 622 208 :=
  @Fills.splitC 18 83 3 128 11 497 0 0 15 607 208 (box_2079) (box_2212)

private theorem box_2214 : Fills 18 83 134 519 0 637 197 :=
  @Fills.splitC 18 83 3 131 11 508 0 0 15 622 197 (box_2079) (box_2213)

private theorem box_2215 : Fills 18 166 134 1038 0 118 394 :=
  @Fills.splitB 18 83 83 134 519 519 0 0 118 197 197 (box_2214) (box_2214)

private theorem box_2216 : Fills 18 185 134 1156 0 0 440 :=
  @Fills.splitB 18 19 166 134 118 1038 0 0 0 46 394 (box_2067) (box_2215)

private theorem box_2217 : Fills 18 185 185 1596 0 0 0 :=
  @Fills.splitC 18 185 51 134 440 1156 0 0 0 0 0 (box_2049) (box_2216)


theorem finiteCases : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro m hm
  change m ∈ ([108, 109, 137, 185] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_624)
  · exact fills_iff_spans.mp (box_1227)
  · exact fills_iff_spans.mp (box_1804)
  · exact fills_iff_spans.mp (box_2217)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3.finiteCases
