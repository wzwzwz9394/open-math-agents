import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Finite tangent-span certificates for the sixteen-slice family. -/

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3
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
private theorem box_1 : Fills 8 4 4 0 7 2 16 :=
  check_sound (decodeTree 16 63 4563832981003187023583881510247168240116955633716976600661728986249197902311177726398211028289427518493432310802418729068295512968288363423652390197100189644743275445048574790073006601705885762).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 8 8 4 0 14 2 32 :=
  @Fills.splitB 8 4 4 4 0 0 7 7 2 16 16 (box_1) (box_1)

private theorem box_3 : Fills 8 8 8 0 28 4 32 :=
  @Fills.splitC 8 8 4 4 0 0 14 14 2 2 32 (box_2) (box_2)

private theorem box_4 : Fills 8 4 4 0 6 2 18 :=
  check_sound (decodeTree 16 63 3616704931118202065671377254803960721684057059246289485642249688785552039266799454891921565720499075451907063981659300369291343306008586659493016222972923550961730).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_5 : Fills 8 4 4 2 8 0 9 :=
  check_sound (decodeTree 8 63 260100176671994386187209265112334765205270321143168485852605731234752441130032611233259554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_6 : Fills 8 8 4 2 14 0 27 :=
  @Fills.splitB 8 4 4 4 0 2 6 8 0 18 9 (box_4) (box_5)

private theorem box_7 : Fills 8 8 8 4 28 0 25 :=
  @Fills.splitC 8 8 4 4 2 2 14 14 0 0 25 (box_6) (box_6)

private theorem box_8 : Fills 8 16 8 4 56 0 57 :=
  @Fills.splitB 8 8 8 8 0 4 28 28 0 32 25 (box_3) (box_7)

private theorem box_9 : Fills 8 8 2 0 7 1 32 :=
  check_sound (decodeTree 16 63 966429225168877198874679289861903593221066725216361734019509212427703036345007084414803064427510993603741048062625596806001036306552638992446562439670621928579241188671555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_10 : Fills 8 8 2 1 7 0 28 :=
  check_sound (decodeTree 16 63 22702424799503471355635981643761916619028429800288280394629556786472297506871723333602343412910363305532291024724765960209620739349630523858244782534284211758783175685788060001030700374477062547800041021950094157774995523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_11 : Fills 8 16 2 1 14 0 60 :=
  @Fills.splitB 8 8 8 2 0 1 7 7 0 32 28 (box_9) (box_10)

private theorem box_12 : Fills 4 6 6 0 18 0 12 :=
  check_sound (decodeTree 16 63 45294579481873397483044368838612847357831010411132293653166928979987751550937298532222836597753264809239069381881551352606363509218537867296468753125518403999755339016668740721639799124502781295320138209331651685917954100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_13 : Fills 4 6 6 0 18 1 11 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090634660201123615810839414227484258669630238544040391376317840671077952910757423996037716091260067353381529952502923001095248656404122637494550696238576982068849497289242574882).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 8 6 6 0 18 1 23 :=
  @Fills.splitA 4 4 6 6 0 0 18 0 1 12 11 (box_12) (box_13)

private theorem box_15 : Fills 8 6 4 1 11 0 22 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090634603591687243488148176736939962432424002134590554882494084392720464451015175927001408666301688217522667646842056627510071907355131897680344941883848982265110137748957429826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_16 : Fills 8 6 8 2 22 0 21 :=
  @Fills.splitC 8 6 4 4 1 1 11 11 0 0 21 (box_15) (box_15)

private theorem box_17 : Fills 8 6 14 2 40 1 21 :=
  @Fills.splitC 8 6 6 8 0 2 18 22 1 0 21 (box_14) (box_16)

private theorem box_18 : Fills 8 4 4 0 8 1 15 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090634603591687243488148176736939962432424002134590554882494084392720464451015175927001408666301688217522669372270748319343603253168241306829334789994046838975389436091065434178).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 8 10 4 1 19 0 37 :=
  @Fills.splitB 8 4 6 4 0 1 8 11 0 15 22 (box_18) (box_15)

private theorem box_20 : Fills 4 5 5 0 10 0 12 :=
  check_sound (decodeTree 8 63 84573733737589846710093293284548995837269822487567805532633591778026078841498899411274125086178607783738338852899090171924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_21 : Fills 4 5 5 0 10 1 11 :=
  check_sound (decodeTree 8 63 9099373191553409338574267534854541209382147766736116935590103595580193496481926836717310365244557254674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_22 : Fills 8 5 5 0 10 1 23 :=
  @Fills.splitA 4 4 5 5 0 0 10 0 1 12 11 (box_20) (box_21)

private theorem box_23 : Fills 4 5 5 0 15 0 8 :=
  check_sound (decodeTree 8 63 167205729837573375954837563407182293071195158278824059255744992444543928635672280674508245728692014837662953529911175384084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_24 : Fills 4 5 5 0 15 1 7 :=
  check_sound (decodeTree 8 63 140325871257043027221861829757475538818911202035397419091950129990130472297520170104215697727578325010).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_25 : Fills 8 5 5 0 15 1 15 :=
  @Fills.splitA 4 4 5 5 0 0 15 0 1 8 7 (box_23) (box_24)

private theorem box_26 : Fills 8 10 5 0 25 1 38 :=
  @Fills.splitB 8 5 5 5 0 0 10 15 1 23 15 (box_22) (box_25)

private theorem box_27 : Fills 8 10 10 0 50 2 38 :=
  @Fills.splitC 8 10 5 5 0 0 25 25 1 1 38 (box_26) (box_26)

private theorem box_28 : Fills 8 10 14 1 69 2 37 :=
  @Fills.splitC 8 10 4 10 1 0 19 50 0 2 37 (box_19) (box_27)

private theorem box_29 : Fills 8 16 14 3 109 0 58 :=
  @Fills.splitB 8 6 10 14 2 1 40 69 0 21 37 (box_17) (box_28)

private theorem box_30 : Fills 8 16 16 4 123 0 57 :=
  @Fills.splitC 8 16 2 14 1 3 14 109 0 0 57 (box_11) (box_29)

private theorem box_31 : Fills 8 16 24 8 179 0 53 :=
  @Fills.splitC 8 16 8 16 4 4 56 123 0 0 53 (box_8) (box_30)

private theorem box_32 : Fills 10 8 2 0 7 1 41 :=
  check_sound (decodeTree 32 63 8254885448505803915991132238660901103853239126335009735401038835577767268861395150409156001429519997483690234577249908978000502451680289886975238828890861716545571356474778602652342199215904206541936855756975054847503731148842672889036701772441778360523016343251845250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_33 : Fills 5 8 2 0 8 0 20 :=
  check_sound (decodeTree 16 63 45649277178868084060231383145270689617542951880324684487170733089835628551004963682977124617809566282948613973854794855532852505362499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_34 : Fills 5 8 2 1 7 0 16 :=
  check_sound (decodeTree 16 63 45649277178868235359009926516347560403561770372840460686526216505560778718255775933131062168995874254978081259248932571922926687240259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_35 : Fills 10 8 2 1 7 0 36 :=
  @Fills.splitA 5 5 8 2 0 1 7 0 0 20 16 (box_33) (box_34)

private theorem box_36 : Fills 10 16 2 1 14 0 77 :=
  @Fills.splitB 10 8 8 2 0 1 7 7 0 41 36 (box_32) (box_35)

private theorem box_37 : Fills 18 16 2 2 13 0 137 :=
  @Fills.splitA 8 10 16 2 1 1 13 0 0 60 77 (box_11) (box_36)

private theorem box_38 : Fills 5 2 7 0 7 0 5 :=
  check_sound (decodeTree 8 63 994129812340343635873031209065589501040837999987049371909025012164473714792896988700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_39 : Fills 5 2 7 1 6 0 4 :=
  check_sound (decodeTree 8 63 994129812340343635873031209065589501040837999987049371909025012164473714792896988700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_40 : Fills 10 2 7 1 6 0 9 :=
  @Fills.splitA 5 5 2 7 0 1 6 0 0 5 4 (box_38) (box_39)

private theorem box_41 : Fills 5 6 3 0 9 0 15 :=
  check_sound (decodeTree 16 63 323569274927092754424321756058063739034922182630088484128813159860699568459007901514715926937865984803351416485786038323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_42 : Fills 5 6 4 0 12 0 15 :=
  check_sound (decodeTree 16 63 571697423657403900348051176551564909651858835101696052417133619715832210619009970871019040408760326464579724323890278998156365050034986352679562487182707541215479188263167349430623050639491123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_43 : Fills 5 6 7 0 21 0 15 :=
  @Fills.splitC 5 6 3 4 0 0 9 12 0 0 15 (box_41) (box_42)

private theorem box_44 : Fills 5 4 3 0 6 0 10 :=
  check_sound (decodeTree 8 63 55185290357029425729565490935857195061181846744826622510432319553554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_45 : Fills 5 4 4 0 8 0 10 :=
  check_sound (decodeTree 8 63 17908650609655490858178741600422984560089644863266655732791092591567439062503032756250134829423280146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_46 : Fills 5 4 7 0 14 0 10 :=
  @Fills.splitC 5 4 3 4 0 0 6 8 0 0 10 (box_44) (box_45)

private theorem box_47 : Fills 5 8 7 0 28 0 20 :=
  @Fills.splitB 5 4 4 7 0 0 14 14 0 10 10 (box_46) (box_46)

private theorem box_48 : Fills 5 14 7 0 49 0 35 :=
  @Fills.splitB 5 6 8 7 0 0 21 28 0 15 20 (box_43) (box_47)

private theorem box_49 : Fills 2 6 7 0 21 0 6 :=
  check_sound (decodeTree 16 63 31517223013187140040500985660509312316991626367118448019531812841633093363208244).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_50 : Fills 2 8 7 0 28 0 8 :=
  check_sound (decodeTree 16 63 286544886048774120080496092420249980239329656107221902140887576953888264878309386064954378274664098743508537681132206296685253731128408436651904928886821323272855216741283915940724861900742723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_51 : Fills 2 14 7 0 49 0 14 :=
  @Fills.splitB 2 6 8 7 0 0 21 28 0 6 8 (box_49) (box_50)

private theorem box_52 : Fills 1 14 7 0 49 0 7 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_53 : Fills 2 4 7 0 12 1 4 :=
  check_sound (decodeTree 8 63 55183667162087037273484903779063816389808381933133778621223494326300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_54 : Fills 2 10 7 0 37 1 8 :=
  check_sound (decodeTree 16 63 3123276388578992385801783184642547511859152117212176968249233848740248078760090012553516121891268974010381514930924396758831116686474694258561075).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_55 : Fills 2 14 7 0 49 1 12 :=
  @Fills.splitB 2 4 10 7 0 0 12 37 1 4 8 (box_53) (box_54)

private theorem box_56 : Fills 3 14 7 0 49 1 19 :=
  @Fills.splitA 1 2 14 7 0 0 49 0 1 7 12 (box_52) (box_55)

private theorem box_57 : Fills 5 14 7 0 49 1 33 :=
  @Fills.splitA 2 3 14 7 0 0 49 0 1 14 19 (box_51) (box_56)

private theorem box_58 : Fills 10 14 7 0 49 1 68 :=
  @Fills.splitA 5 5 14 7 0 0 49 0 1 35 33 (box_48) (box_57)

private theorem box_59 : Fills 10 16 7 1 55 0 77 :=
  @Fills.splitB 10 2 14 7 1 0 6 49 0 9 68 (box_40) (box_58)

private theorem box_60 : Fills 5 2 9 1 8 0 4 :=
  check_sound (decodeTree 8 63 1230673098959042263518890341322079123585615116368046270039376674844680915274362045350982287362892788494215219236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_61 : Fills 10 2 9 2 7 0 8 :=
  @Fills.splitA 5 5 2 9 1 1 7 0 0 4 4 (box_60) (box_60)

private theorem box_62 : Fills 10 6 2 0 6 1 27 :=
  check_sound (decodeTree 16 63 186116341295320648781141370104660246389198952497014646632170927468857780351752247335200351476878126636808919160565607911707874817524826194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_63 : Fills 10 14 2 0 13 1 68 :=
  @Fills.splitB 10 6 8 2 0 0 6 7 1 27 41 (box_62) (box_32)

private theorem box_64 : Fills 10 14 9 0 62 2 68 :=
  @Fills.splitC 10 14 2 7 0 0 13 49 1 1 68 (box_63) (box_58)

private theorem box_65 : Fills 10 16 9 2 69 0 76 :=
  @Fills.splitB 10 2 14 9 2 0 7 62 0 8 68 (box_61) (box_64)

private theorem box_66 : Fills 10 16 16 3 124 0 75 :=
  @Fills.splitC 10 16 7 9 1 2 55 69 0 0 75 (box_59) (box_65)

private theorem box_67 : Fills 18 16 16 7 120 0 132 :=
  @Fills.splitA 8 10 16 16 4 3 120 0 0 57 75 (box_30) (box_66)

private theorem box_68 : Fills 18 16 18 9 133 0 130 :=
  @Fills.splitC 18 16 2 16 2 7 13 120 0 0 130 (box_37) (box_67)

private theorem box_69 : Fills 18 16 20 11 146 0 128 :=
  @Fills.splitC 18 16 2 18 2 9 13 133 0 0 128 (box_37) (box_68)

private theorem box_70 : Fills 18 16 22 13 159 0 126 :=
  @Fills.splitC 18 16 2 20 2 11 13 146 0 0 126 (box_37) (box_69)

private theorem box_71 : Fills 18 16 24 15 172 0 124 :=
  @Fills.splitC 18 16 2 22 2 13 13 159 0 0 124 (box_37) (box_70)

private theorem box_72 : Fills 5 4 5 0 10 0 10 :=
  check_sound (decodeTree 8 63 84571211393536930644742467456348976493865214228005940709824253806057607862183664618842803464667086179556833093793245366292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_73 : Fills 5 8 5 0 20 0 20 :=
  @Fills.splitB 5 4 4 5 0 0 10 10 0 10 10 (box_72) (box_72)

private theorem box_74 : Fills 10 8 5 0 20 0 40 :=
  @Fills.splitA 5 5 8 5 0 0 20 0 0 20 20 (box_73) (box_73)

private theorem box_75 : Fills 4 4 6 0 11 1 8 :=
  check_sound (decodeTree 8 63 535561457870953127874752783994199385436155617960298390749993864116996455607562410822278455069724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_76 : Fills 4 8 6 0 22 1 16 :=
  @Fills.splitB 4 4 4 6 0 0 11 11 1 8 8 (box_75) (box_75)

private theorem box_77 : Fills 6 4 6 1 10 1 11 :=
  check_sound (decodeTree 8 63 820745546046870263353719891625033207757220623156305552100642536056800867432874221715905041177201885605968672501896153208681483215905743301824800951324).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_78 : Fills 6 8 6 2 20 0 22 :=
  @Fills.splitB 6 4 4 6 1 1 10 10 0 11 11 (box_77) (box_77)

private theorem box_79 : Fills 10 8 6 2 20 1 38 :=
  @Fills.splitA 4 6 8 6 0 2 20 1 0 16 22 (box_76) (box_78)

private theorem box_80 : Fills 10 8 11 2 40 1 38 :=
  @Fills.splitC 10 8 5 6 0 2 20 20 0 1 38 (box_74) (box_79)

private theorem box_81 : Fills 5 8 4 0 16 0 20 :=
  @Fills.splitB 5 4 4 4 0 0 8 8 0 10 10 (box_45) (box_45)

private theorem box_82 : Fills 5 8 4 0 16 1 18 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090636532333415721304443496417317982639804242810110685870000121841668090305611723625437066465559715564219952217093723870043512288471467507624184459606464328726466977622036938819).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 10 8 4 0 16 1 38 :=
  @Fills.splitA 5 5 8 4 0 0 16 0 1 20 18 (box_81) (box_82)

private theorem box_84 : Fills 5 8 3 1 11 0 17 :=
  check_sound (decodeTree 16 63 12197680274551755663256903491820699557683639414309804464209533300150409934292172418790914045105819872431213776204514355564620892296141968322611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_85 : Fills 5 8 7 1 27 1 17 :=
  @Fills.splitC 5 8 3 4 1 0 11 16 0 1 17 (box_84) (box_82)

private theorem box_86 : Fills 10 8 7 1 27 1 37 :=
  @Fills.splitA 5 5 8 7 0 1 27 0 1 20 17 (box_47) (box_85)

private theorem box_87 : Fills 10 8 11 1 43 2 37 :=
  @Fills.splitC 10 8 4 7 0 1 16 27 1 1 37 (box_83) (box_86)

private theorem box_88 : Fills 10 16 11 3 83 0 75 :=
  @Fills.splitB 10 8 8 11 2 1 40 43 0 38 37 (box_80) (box_87)

private theorem box_89 : Fills 20 16 11 6 80 0 150 :=
  @Fills.splitA 10 10 16 11 3 3 80 0 0 75 75 (box_88) (box_88)

private theorem box_90 : Fills 5 4 6 0 12 0 10 :=
  check_sound (decodeTree 8 63 399376254100522261910752491841653198859597897511043055165288390260939995057248522875572166827283224168437420399562773797724000594878250648931356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_91 : Fills 5 8 6 0 24 0 20 :=
  @Fills.splitB 5 4 4 6 0 0 12 12 0 10 10 (box_90) (box_90)

private theorem box_92 : Fills 10 8 6 0 24 0 40 :=
  @Fills.splitA 5 5 8 6 0 0 24 0 0 20 20 (box_91) (box_91)

private theorem box_93 : Fills 2 8 7 1 24 0 7 :=
  check_sound (decodeTree 16 63 286544901982912891518184619271724664995062379520125050053839354373516122888138425383487624095011237084408360896299813492018123229419054583041941596071643506848775220092816353977349836877643843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_94 : Fills 8 8 3 0 11 1 32 :=
  check_sound (decodeTree 16 63 16213991859370889242995451376739766754645972199367547545779854270889458224616034376757384609362268282064581971413051164743189482338875839746298346507840992950110502538439431307284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_95 : Fills 8 8 7 0 25 3 32 :=
  @Fills.splitC 8 8 3 4 0 0 11 14 1 2 32 (box_94) (box_2)

private theorem box_96 : Fills 10 8 7 1 24 3 39 :=
  @Fills.splitA 2 8 8 7 1 0 24 0 3 7 32 (box_93) (box_95)

private theorem box_97 : Fills 10 8 13 1 48 3 39 :=
  @Fills.splitC 10 8 6 7 0 1 24 24 0 3 39 (box_92) (box_96)

private theorem box_98 : Fills 5 2 6 1 5 0 4 :=
  check_sound (decodeTree 8 63 55185290357029425729555506470047516267747311724695440849589609498140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_99 : Fills 5 6 6 0 18 1 14 :=
  check_sound (decodeTree 16 63 5518351699175250953535425181322394940373271280854345159467993807976544300259152184891158845021705319495541476908252400099793494014602285307686044375767572228882866826714048785016176116586578886172586017364779318247458).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_100 : Fills 5 8 6 1 23 0 18 :=
  @Fills.splitB 5 2 6 6 1 0 5 18 0 4 14 (box_98) (box_99)

private theorem box_101 : Fills 10 8 6 2 22 0 36 :=
  @Fills.splitA 5 5 8 6 1 1 22 0 0 18 18 (box_100) (box_100)

private theorem box_102 : Fills 10 8 13 3 49 1 35 :=
  @Fills.splitC 10 8 6 7 2 1 22 27 0 1 35 (box_101) (box_86)

private theorem box_103 : Fills 10 16 13 4 97 0 74 :=
  @Fills.splitB 10 8 8 13 1 3 48 49 0 39 35 (box_97) (box_102)

private theorem box_104 : Fills 20 16 13 8 93 0 148 :=
  @Fills.splitA 10 10 16 13 4 4 93 0 0 74 74 (box_103) (box_103)

private theorem box_105 : Fills 20 16 24 14 173 0 142 :=
  @Fills.splitC 20 16 11 13 6 8 80 93 0 0 142 (box_89) (box_104)

private theorem box_106 : Fills 38 16 24 29 158 0 266 :=
  @Fills.splitA 18 20 16 24 15 14 158 0 0 124 142 (box_71) (box_105)

private theorem box_107 : Fills 46 16 24 37 150 0 319 :=
  @Fills.splitA 8 38 16 24 8 29 150 0 0 53 266 (box_31) (box_106)

private theorem box_108 : Fills 40 16 24 28 159 0 284 :=
  @Fills.splitA 20 20 16 24 14 14 159 0 0 142 142 (box_105) (box_105)

private theorem box_109 : Fills 48 16 24 36 151 0 337 :=
  @Fills.splitA 8 40 16 24 8 28 151 0 0 53 284 (box_31) (box_108)

private theorem box_110 : Fills 94 16 24 73 114 0 656 :=
  @Fills.splitA 46 48 16 24 37 36 114 0 0 319 337 (box_107) (box_109)

private theorem box_111 : Fills 5 8 11 0 44 0 20 :=
  @Fills.splitC 5 8 5 6 0 0 20 24 0 0 20 (box_73) (box_91)

private theorem box_112 : Fills 6 4 5 1 9 2 9 :=
  check_sound (decodeTree 8 63 1523499526637484833197839578787667275558977831188663964182177039230364145711223131200912838657390269276806675080020943874319489837025615898).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_113 : Fills 6 8 5 2 18 1 18 :=
  @Fills.splitB 6 4 4 5 1 1 9 9 1 9 9 (box_112) (box_112)

private theorem box_114 : Fills 11 8 5 2 18 1 38 :=
  @Fills.splitA 5 6 8 5 0 2 18 0 1 20 18 (box_73) (box_113)

private theorem box_115 : Fills 5 4 6 1 11 1 8 :=
  check_sound (decodeTree 8 63 11134467206730047030071150418780284922089198697345530294749005816131140128767547866865337233488633043286946385036858551398170166868).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_116 : Fills 5 8 6 2 22 0 16 :=
  @Fills.splitB 5 4 4 6 1 1 11 11 0 8 8 (box_115) (box_115)

private theorem box_117 : Fills 11 8 6 4 20 0 36 :=
  @Fills.splitA 5 6 8 6 2 2 20 0 0 16 20 (box_116) (box_78.swap13)

private theorem box_118 : Fills 11 8 11 6 38 1 34 :=
  @Fills.splitC 11 8 5 6 2 4 18 20 1 0 34 (box_114) (box_117)

private theorem box_119 : Fills 16 8 11 6 38 1 54 :=
  @Fills.splitA 5 11 8 11 0 6 38 0 1 20 34 (box_111) (box_118)

private theorem box_120 : Fills 8 8 2 0 8 0 32 :=
  check_sound (decodeTree 32 63 277282780798059810278036337561774132891751860553474031078749539182438970344888096814401658024663417372329341488014802205419557885768497175619489873091165625204393754303698675630301886853055498020745065749842087360265016800088325071848127979632721563082785239957088974844067971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_121 : Fills 8 8 5 0 19 1 32 :=
  @Fills.splitC 8 8 2 3 0 0 8 11 0 1 32 (box_120) (box_94)

private theorem box_122 : Fills 8 4 3 0 6 0 16 :=
  check_sound (decodeTree 16 63 3616705133216904143796965900717137794253279467976811042762291637576965488425919613759279962345091692481053794416831458605574113009267735019035233734964658180718658).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_123 : Fills 8 8 3 0 12 0 32 :=
  @Fills.splitB 8 4 4 3 0 0 6 6 0 16 16 (box_122) (box_122)

private theorem box_124 : Fills 8 8 6 0 23 1 32 :=
  @Fills.splitC 8 8 3 3 0 0 12 11 0 1 32 (box_123) (box_94)

private theorem box_125 : Fills 8 8 11 0 42 2 32 :=
  @Fills.splitC 8 8 5 6 0 0 19 23 1 1 32 (box_121) (box_124)

private theorem box_126 : Fills 8 4 4 0 8 2 14 :=
  check_sound (decodeTree 8 63 200580729452793789026182185250722815662043603379934000270525854505983541519198617452821764833172912670816946507484354326689434560188306696220275234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_127 : Fills 8 8 4 0 15 2 30 :=
  @Fills.splitB 8 4 4 4 0 0 8 7 2 14 16 (box_126) (box_1)

private theorem box_128 : Fills 2 8 7 0 27 2 6 :=
  check_sound (decodeTree 16 63 272021509331738083026290636798640875565975310420216401245941445545830454037711172864102452901489484736287755615931888865030900748289474824223322019003371054749774695949991266477735587891).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_129 : Fills 6 2 7 1 6 0 5 :=
  check_sound (decodeTree 8 63 17908650609655490858089820512894303054266556319957567955738514974948949886306307607619675006356489756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_130 : Fills 6 6 3 0 9 0 18 :=
  check_sound (decodeTree 16 63 91076654124387281443947888590892147356172228271037845430357736872406094009520743678585677418879854891919294189749761638387905827975219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_131 : Fills 6 6 7 0 20 1 18 :=
  @Fills.splitC 6 6 3 4 0 0 9 11 0 1 18 (box_130) (box_13.swap13)

private theorem box_132 : Fills 6 8 7 1 26 0 23 :=
  @Fills.splitB 6 2 6 7 1 0 6 20 0 5 18 (box_129) (box_131)

private theorem box_133 : Fills 8 8 7 1 26 2 29 :=
  @Fills.splitA 2 6 8 7 0 1 26 2 0 6 23 (box_128) (box_132)

private theorem box_134 : Fills 8 8 11 1 41 4 29 :=
  @Fills.splitC 8 8 4 7 0 1 15 26 2 2 29 (box_127) (box_133)

private theorem box_135 : Fills 16 8 11 1 41 6 61 :=
  @Fills.splitA 8 8 8 11 0 1 41 2 4 32 29 (box_125) (box_134)

private theorem box_136 : Fills 16 16 11 7 79 0 115 :=
  @Fills.splitB 16 8 8 11 6 1 38 41 0 54 61 (box_119) (box_135)

private theorem box_137 : Fills 4 5 6 0 15 0 10 :=
  check_sound (decodeTree 8 63 152786722897705111454663394624606769608740685304469449139381305335458262336746956218811648532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_138 : Fills 8 5 6 0 15 0 20 :=
  @Fills.splitA 4 4 5 6 0 0 15 0 0 10 10 (box_137) (box_137)

private theorem box_139 : Fills 4 5 7 2 14 0 8 :=
  check_sound (decodeTree 8 63 721514899239614775337862975366564226464678198367898022989872810572062372263728057793461027001395558136237712312476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_140 : Fills 8 5 7 4 12 0 16 :=
  @Fills.splitA 4 4 5 7 2 2 12 0 0 8 8 (box_139) (box_139)

private theorem box_141 : Fills 8 5 13 4 27 0 16 :=
  @Fills.splitC 8 5 6 7 0 4 15 12 0 0 16 (box_138) (box_140)

private theorem box_142 : Fills 8 5 3 0 6 3 19 :=
  check_sound (decodeTree 8 63 84573733737589846710093293284548995837269822487567805532633591778026273022431006203147380486969132304796960159116286359074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_143 : Fills 4 5 10 0 25 0 10 :=
  check_sound (decodeTree 16 63 353159205875714362159375025769181330463997407628650150402405257859232358773901939865329796325475878228920392155394357059107586966872843831357031826257906584594029163810218746176553083170410542584729013947768900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_144 : Fills 2 5 10 0 25 0 5 :=
  check_sound (decodeTree 16 63 148835877036273877322308468047433722666558502771349160927966271325920319386493728681656145040114753604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_145 : Fills 2 5 10 0 25 2 4 :=
  check_sound (decodeTree 16 63 7215842819071845084576500450350112579127738616502290837280901726480999295593633821521884533147583607140925113672490709143727315641025840805386372172377508790050900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_146 : Fills 4 5 10 0 25 2 9 :=
  @Fills.splitA 2 2 5 10 0 0 25 0 2 5 4 (box_144) (box_145)

private theorem box_147 : Fills 8 5 10 0 25 2 19 :=
  @Fills.splitA 4 4 5 10 0 0 25 0 2 10 9 (box_143) (box_146)

private theorem box_148 : Fills 8 5 13 0 31 5 19 :=
  @Fills.splitC 8 5 3 10 0 0 6 25 3 2 19 (box_142) (box_147)

private theorem box_149 : Fills 16 5 13 4 27 5 35 :=
  @Fills.splitA 8 8 5 13 4 0 27 0 5 16 19 (box_141) (box_148)

private theorem box_150 : Fills 8 6 6 0 18 2 22 :=
  @Fills.splitA 4 4 6 6 0 0 18 1 1 11 11 (box_13) (box_13)

private theorem box_151 : Fills 4 6 7 0 21 0 12 :=
  check_sound (decodeTree 16 63 15836206491385934381407309579778289419152987090139649285413493509917019774394175220208208053417838065821560465309907559766725697542438955030879040629071603247474577460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_152 : Fills 4 6 7 2 19 1 8 :=
  check_sound (decodeTree 8 63 893191768281465278831087004684839884609405978147593993367329189856065843184790741206637024666444697001375807890474066141325192782407415995996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_153 : Fills 8 6 7 2 19 1 20 :=
  @Fills.splitA 4 4 6 7 0 2 19 0 1 12 8 (box_151) (box_152)

private theorem box_154 : Fills 8 6 13 2 37 3 20 :=
  @Fills.splitC 8 6 6 7 0 2 18 19 2 1 20 (box_150) (box_153)

private theorem box_155 : Fills 8 11 13 2 68 3 39 :=
  @Fills.splitB 8 5 6 13 0 2 31 37 3 19 20 (box_148) (box_154)

private theorem box_156 : Fills 8 5 3 2 7 0 12 :=
  check_sound (decodeTree 8 63 662669954693957967848684367570870740255797369029018675279856738475845148615243128320107414266847404029130020676965593899106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_157 : Fills 8 6 3 0 6 2 28 :=
  check_sound (decodeTree 16 63 14799644392424782056573589596948533220236968548515124746170670753703460346935245134121357231012712257388616969182998980177623061809861957298400064667126339732986794050).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_158 : Fills 8 11 3 2 13 0 40 :=
  @Fills.splitB 8 5 6 3 2 0 7 6 0 12 28 (box_156) (box_157)

private theorem box_159 : Fills 8 6 10 1 29 1 22 :=
  @Fills.splitC 8 6 4 6 1 0 11 18 0 1 22 (box_15) (box_14)

private theorem box_160 : Fills 8 11 10 1 54 1 41 :=
  @Fills.splitB 8 5 6 10 0 1 25 29 1 19 22 (box_147) (box_159)

private theorem box_161 : Fills 8 11 13 3 67 1 39 :=
  @Fills.splitC 8 11 3 10 2 1 13 54 0 1 39 (box_158) (box_160)

private theorem box_162 : Fills 16 11 13 5 65 4 78 :=
  @Fills.splitA 8 8 11 13 2 3 65 3 1 39 39 (box_155) (box_161)

private theorem box_163 : Fills 16 16 13 9 92 0 113 :=
  @Fills.splitB 16 5 11 13 4 5 27 65 0 35 78 (box_149) (box_162)

private theorem box_164 : Fills 16 16 24 16 171 0 106 :=
  @Fills.splitC 16 16 11 13 7 9 79 92 0 0 106 (box_136) (box_163)

private theorem box_165 : Fills 8 8 12 0 46 2 32 :=
  @Fills.splitC 8 8 6 6 0 0 23 23 1 1 32 (box_124) (box_124)

private theorem box_166 : Fills 8 4 6 0 11 2 16 :=
  @Fills.splitA 4 4 4 6 0 0 11 1 1 8 8 (box_75) (box_75)

private theorem box_167 : Fills 4 4 6 0 12 0 8 :=
  check_sound (decodeTree 8 63 84569006111425819417295295210328781091180566329032640191074479317741630088465351995290462875796935279485778192985630542876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_168 : Fills 4 4 6 1 11 1 6 :=
  check_sound (decodeTree 8 63 618087092992272548190377269211726794969274545537378730191878290642850258954064271685936965778165767072155729233492).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_169 : Fills 8 4 6 1 11 1 14 :=
  @Fills.splitA 4 4 4 6 0 1 11 0 1 8 6 (box_167) (box_168)

private theorem box_170 : Fills 8 8 6 1 22 1 30 :=
  @Fills.splitB 8 4 4 6 0 1 11 11 1 16 14 (box_166) (box_169)

private theorem box_171 : Fills 8 8 12 2 44 2 29 :=
  @Fills.splitC 8 8 6 6 1 1 22 22 1 1 29 (box_170) (box_170)

private theorem box_172 : Fills 16 8 12 2 44 4 61 :=
  @Fills.splitA 8 8 8 12 0 2 44 2 2 32 29 (box_165) (box_171)

private theorem box_173 : Fills 8 2 6 1 5 0 7 :=
  check_sound (decodeTree 8 63 84569006111425819417295295210328781091180566329032638466585703245117697910057648675187133653889748095494081403642836828194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_174 : Fills 8 8 6 1 23 0 30 :=
  @Fills.splitB 8 2 6 6 1 0 5 18 0 7 23 (box_173) (box_14)

private theorem box_175 : Fills 8 8 12 2 45 1 29 :=
  @Fills.splitC 8 8 6 6 1 1 22 23 1 0 29 (box_170) (box_174)

private theorem box_176 : Fills 16 8 12 4 43 2 58 :=
  @Fills.splitA 8 8 8 12 2 2 43 1 1 29 29 (box_175) (box_175)

private theorem box_177 : Fills 16 16 12 6 87 0 119 :=
  @Fills.splitB 16 8 8 12 2 4 44 43 0 61 58 (box_172) (box_176)

private theorem box_178 : Fills 4 4 6 2 9 0 6 :=
  check_sound (decodeTree 8 63 84569006111425819417157498473073346853513723459258466174841713400320774386533971993813284817427240488171659874614779677724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_179 : Fills 8 4 6 2 9 1 14 :=
  @Fills.splitA 4 4 4 6 0 2 9 1 0 8 6 (box_75) (box_178)

private theorem box_180 : Fills 4 4 6 1 10 1 7 :=
  check_sound (decodeTree 8 63 68314299099853467103698807048735889540782895221333007158669999240779849552965560880032924441116).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_181 : Fills 8 4 6 1 10 2 15 :=
  @Fills.splitA 4 4 4 6 0 1 10 1 1 8 7 (box_75) (box_180)

private theorem box_182 : Fills 8 8 6 3 19 0 29 :=
  @Fills.splitB 8 4 4 6 2 1 9 10 0 14 15 (box_179) (box_181)

private theorem box_183 : Fills 8 4 6 0 12 0 16 :=
  @Fills.splitA 4 4 4 6 0 0 12 0 0 8 8 (box_167) (box_167)

private theorem box_184 : Fills 8 8 6 0 24 0 32 :=
  @Fills.splitB 8 4 4 6 0 0 12 12 0 16 16 (box_183) (box_183)

private theorem box_185 : Fills 8 8 12 3 43 0 29 :=
  @Fills.splitC 8 8 6 6 3 0 19 24 0 0 29 (box_182) (box_184)

private theorem box_186 : Fills 16 8 12 3 43 2 61 :=
  @Fills.splitA 8 8 8 12 3 0 43 0 2 29 32 (box_185) (box_165)

private theorem box_187 : Fills 8 8 4 0 16 1 30 :=
  @Fills.splitB 8 4 4 4 0 0 8 8 1 15 15 (box_18) (box_18)

private theorem box_188 : Fills 8 8 8 0 32 2 30 :=
  @Fills.splitC 8 8 4 4 0 0 16 16 1 1 30 (box_187) (box_187)

private theorem box_189 : Fills 8 8 12 0 48 3 30 :=
  @Fills.splitC 8 8 4 8 0 0 16 32 1 2 30 (box_187) (box_188)

private theorem box_190 : Fills 8 8 12 2 46 0 29 :=
  @Fills.splitC 8 8 6 6 1 1 23 23 0 0 29 (box_174) (box_174)

private theorem box_191 : Fills 16 8 12 2 46 3 59 :=
  @Fills.splitA 8 8 8 12 0 2 46 3 0 30 29 (box_189) (box_190)

private theorem box_192 : Fills 16 16 12 5 89 0 120 :=
  @Fills.splitB 16 8 8 12 3 2 43 46 0 61 59 (box_186) (box_191)

private theorem box_193 : Fills 16 16 24 11 176 0 114 :=
  @Fills.splitC 16 16 12 12 6 5 87 89 0 0 114 (box_177) (box_192)

private theorem box_194 : Fills 32 16 24 27 160 0 220 :=
  @Fills.splitA 16 16 16 24 16 11 160 0 0 106 114 (box_164) (box_193)

private theorem box_195 : Fills 28 16 24 22 165 0 195 :=
  @Fills.splitA 8 20 16 24 8 14 165 0 0 53 142 (box_31) (box_105)

private theorem box_196 : Fills 56 16 24 44 143 0 390 :=
  @Fills.splitA 28 28 16 24 22 22 143 0 0 195 195 (box_195) (box_195)

private theorem box_197 : Fills 64 16 24 52 135 0 443 :=
  @Fills.splitA 8 56 16 24 8 44 135 0 0 53 390 (box_31) (box_196)

private theorem box_198 : Fills 96 16 24 79 108 0 663 :=
  @Fills.splitA 32 64 16 24 27 52 108 0 0 220 443 (box_194) (box_197)

private theorem box_199 : Fills 190 16 24 152 35 0 1319 :=
  @Fills.splitA 94 96 16 24 73 79 35 0 0 656 663 (box_110) (box_198)

private theorem box_200 : Fills 6 8 2 0 8 0 24 :=
  check_sound (decodeTree 16 63 3616708350986058830568307747741112324807466386277625951935656256103528209963447002712617932506674942713752275014570160969562387835155381120052098510208292809883715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_201 : Fills 13 8 2 0 8 0 52 :=
  @Fills.splitA 6 7 8 2 0 0 8 0 0 24 28 (box_200) (box_50.swap13)

private theorem box_202 : Fills 13 16 2 0 16 0 104 :=
  @Fills.splitB 13 8 8 2 0 0 8 8 0 52 52 (box_201) (box_201)

private theorem box_203 : Fills 7 8 2 0 8 1 24 :=
  check_sound (decodeTree 16 63 4563693730431591152584352927801624282142306062678343712903148564994668598867600720402361880938712608851096729026632701139848884246092963209875042780985510896551723419947705575722426546894159939).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_204 : Fills 14 8 2 0 8 1 52 :=
  @Fills.splitA 7 7 8 2 0 0 8 0 1 28 24 (box_50.swap13) (box_203)

private theorem box_205 : Fills 14 8 2 1 7 0 52 :=
  @Fills.splitA 7 7 8 2 0 1 7 0 0 28 24 (box_50.swap13) (box_93.swap13)

private theorem box_206 : Fills 14 16 2 1 15 0 104 :=
  @Fills.splitB 14 8 8 2 0 1 8 7 0 52 52 (box_204) (box_205)

private theorem box_207 : Fills 27 16 2 1 15 0 208 :=
  @Fills.splitA 13 14 16 2 0 1 15 0 0 104 104 (box_202) (box_206)

private theorem box_208 : Fills 54 16 2 2 14 0 416 :=
  @Fills.splitA 27 27 16 2 1 1 14 0 0 208 208 (box_207) (box_207)

private theorem box_209 : Fills 2 8 10 0 40 0 8 :=
  @Fills.splitC 2 8 5 5 0 0 20 20 0 0 8 (box_33.swap13) (box_33.swap13)

private theorem box_210 : Fills 2 16 10 0 80 0 16 :=
  @Fills.splitB 2 8 8 10 0 0 40 40 0 8 8 (box_209) (box_209)

private theorem box_211 : Fills 2 8 5 0 16 1 8 :=
  check_sound (decodeTree 16 63 45649236564911473524928942618947346249366902273121818100151223182786019903869477822161015690386145027560632014204194419945659491975235).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_212 : Fills 2 8 10 0 36 1 8 :=
  @Fills.splitC 2 8 5 5 0 0 16 20 1 0 8 (box_211) (box_33.swap13)

private theorem box_213 : Fills 2 16 10 1 72 0 15 :=
  @Fills.splitB 2 8 8 10 0 1 36 36 0 8 7 (box_212) (box_35.swap13)

private theorem box_214 : Fills 2 16 20 1 152 0 15 :=
  @Fills.splitC 2 16 10 10 0 1 80 72 0 0 15 (box_210) (box_213)

private theorem box_215 : Fills 2 8 4 0 16 0 8 :=
  check_sound (decodeTree 16 63 576174337071726069915160950306271262432983903989601913595113734155370059719155751511293798696905179693123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_216 : Fills 2 8 9 0 36 0 8 :=
  @Fills.splitC 2 8 4 5 0 0 16 20 0 0 8 (box_215) (box_33.swap13)

private theorem box_217 : Fills 2 16 9 0 72 0 16 :=
  @Fills.splitB 2 8 8 9 0 0 36 36 0 8 8 (box_216) (box_216)

private theorem box_218 : Fills 2 8 4 0 12 1 8 :=
  check_sound (decodeTree 8 63 3792192731752207479099557491275697853429062114716903660453655717519573536885795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_219 : Fills 2 8 9 0 32 1 8 :=
  @Fills.splitC 2 8 4 5 0 0 12 20 1 0 8 (box_218) (box_33.swap13)

private theorem box_220 : Fills 2 8 9 1 32 0 7 :=
  @Fills.splitC 2 8 4 5 0 1 16 16 0 0 7 (box_215) (box_34.swap13)

private theorem box_221 : Fills 2 16 9 1 64 0 15 :=
  @Fills.splitB 2 8 8 9 0 1 32 32 0 8 7 (box_219) (box_220)

private theorem box_222 : Fills 2 16 18 1 136 0 15 :=
  @Fills.splitC 2 16 9 9 0 1 72 64 0 0 15 (box_217) (box_221)

private theorem box_223 : Fills 2 16 8 0 64 0 16 :=
  @Fills.splitB 2 8 8 8 0 0 32 32 0 8 8 (box_120.swap13) (box_120.swap13)

private theorem box_224 : Fills 2 8 8 0 28 1 8 :=
  check_sound (decodeTree 16 63 22702424799503631901835353590561612717229063229236153467062311069640801835281402710640273566607314069920315816898206217181208225674072735678197177728361800566615704633242830783440335170913159074869735231887248199899004996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_225 : Fills 2 16 8 1 56 0 15 :=
  @Fills.splitB 2 8 8 8 0 1 28 28 0 8 7 (box_224) (box_10.swap13)

private theorem box_226 : Fills 2 16 16 1 120 0 15 :=
  @Fills.splitC 2 16 8 8 0 1 64 56 0 0 15 (box_223) (box_225)

private theorem box_227 : Fills 4 4 7 0 12 2 8 :=
  check_sound (decodeTree 8 63 36803503144861207561135507054417102331500261505521258538888139813548640917921642178617816033085468306709020).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_228 : Fills 8 4 7 0 12 4 16 :=
  @Fills.splitA 4 4 4 7 0 0 12 2 2 8 8 (box_227) (box_227)

private theorem box_229 : Fills 4 4 7 0 14 0 8 :=
  check_sound (decodeTree 8 63 399364507018303153388156253955958426660908791492696703055487412816282643021004178982269478428607540162888998393598005299280225853881880949656604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_230 : Fills 4 4 7 1 13 3 5 :=
  check_sound (decodeTree 8 63 3129370197260462394208544376155973231645380766837124258991677389666577643165033815017134983338457104891586451254001211384202471043954279849728604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_231 : Fills 8 4 7 1 13 3 13 :=
  @Fills.splitA 4 4 4 7 0 1 13 0 3 8 5 (box_229) (box_230)

private theorem box_232 : Fills 8 8 7 1 25 3 29 :=
  @Fills.splitB 8 4 4 7 0 1 12 13 3 16 13 (box_228) (box_231)

private theorem box_233 : Fills 8 8 14 2 51 5 28 :=
  @Fills.splitC 8 8 7 7 1 1 26 25 2 3 28 (box_133) (box_232)

private theorem box_234 : Fills 4 4 7 2 10 1 6 :=
  check_sound (decodeTree 8 63 322604079599949601917164387359967670728446074274653467454377227412204635401986289530040532731946424823264739703790108).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_235 : Fills 8 4 7 2 10 3 14 :=
  @Fills.splitA 4 4 4 7 0 2 10 2 1 8 6 (box_227) (box_234)

private theorem box_236 : Fills 4 4 7 3 11 2 3 :=
  check_sound (decodeTree 8 63 398602361376136163092003158444436174222775282099161951771069130625864145043236384601656733337291806380225679819860204594875164428758236902529628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_237 : Fills 8 4 7 3 11 2 11 :=
  @Fills.splitA 4 4 4 7 3 0 11 2 0 3 8 (box_236) (box_229)

private theorem box_238 : Fills 8 8 7 5 21 0 25 :=
  @Fills.splitB 8 4 4 7 2 3 10 11 0 14 11 (box_235) (box_237)

private theorem box_239 : Fills 8 8 14 6 47 2 24 :=
  @Fills.splitC 8 8 7 7 1 5 26 21 2 0 24 (box_133) (box_238)

private theorem box_240 : Fills 16 8 14 8 45 7 52 :=
  @Fills.splitA 8 8 8 14 2 6 45 5 2 28 24 (box_233) (box_239)

private theorem box_241 : Fills 8 2 6 0 6 3 7 :=
  check_sound (decodeTree 8 63 84569006111425819417295295210328781091180566329032638466585883121657201951697031576759829888560460698964504813724544677410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_242 : Fills 3 6 6 0 16 1 9 :=
  check_sound (decodeTree 8 63 7497538055481313816727411460437375574204190528764425892720191285032747019378204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_243 : Fills 5 6 6 1 15 1 14 :=
  check_sound (decodeTree 16 63 4563832981081750294416419564420656699741344776738542921262900174186128231429148879696689756511924613077369726062157704029737918641155875237572057194770200793793602973736814302329234980871376948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_244 : Fills 8 6 6 1 15 2 23 :=
  @Fills.splitA 3 5 6 6 0 1 15 1 1 9 14 (box_242) (box_243)

private theorem box_245 : Fills 8 8 6 1 21 2 30 :=
  @Fills.splitB 8 2 6 6 0 1 6 15 2 7 23 (box_241) (box_244)

private theorem box_246 : Fills 8 4 4 0 5 2 20 :=
  check_sound (decodeTree 16 63 56261507261446505622271201122011602718734004422817927787220456604266185585926444107473340599506450699041128805742626736101325177410576806152067395227714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_247 : Fills 8 8 4 2 13 0 29 :=
  @Fills.splitB 8 4 4 4 0 2 5 8 0 20 9 (box_246) (box_5)

private theorem box_248 : Fills 8 8 8 4 26 0 27 :=
  @Fills.splitC 8 8 4 4 2 2 13 13 0 0 27 (box_247) (box_247)

private theorem box_249 : Fills 8 8 14 5 47 2 26 :=
  @Fills.splitC 8 8 6 8 1 4 21 26 2 0 26 (box_245) (box_248)

private theorem box_250 : Fills 8 8 14 2 50 6 28 :=
  @Fills.splitC 8 8 7 7 1 1 25 25 3 3 28 (box_232) (box_232)

private theorem box_251 : Fills 16 8 14 7 45 8 54 :=
  @Fills.splitA 8 8 8 14 5 2 45 2 6 26 28 (box_249) (box_250)

private theorem box_252 : Fills 16 16 14 15 90 0 106 :=
  @Fills.splitB 16 8 8 14 8 7 45 45 0 52 54 (box_240) (box_251)

private theorem box_253 : Fills 16 16 16 16 105 0 105 :=
  @Fills.splitC 16 16 2 14 1 15 15 90 0 0 105 (box_226.swap13) (box_252)

private theorem box_254 : Fills 18 16 16 17 104 0 120 :=
  @Fills.splitA 2 16 16 16 1 16 104 0 0 15 105 (box_226) (box_253)

private theorem box_255 : Fills 18 16 18 18 119 0 119 :=
  @Fills.splitC 18 16 2 16 1 17 15 104 0 0 119 (box_222.swap13) (box_254)

private theorem box_256 : Fills 20 16 18 19 118 0 134 :=
  @Fills.splitA 2 18 16 18 1 18 118 0 0 15 119 (box_222) (box_255)

private theorem box_257 : Fills 20 16 20 20 133 0 133 :=
  @Fills.splitC 20 16 2 18 1 19 15 118 0 0 133 (box_214.swap13) (box_256)

private theorem box_258 : Fills 22 16 20 21 132 0 148 :=
  @Fills.splitA 2 20 16 20 1 20 132 0 0 15 133 (box_214) (box_257)

private theorem box_259 : Fills 24 16 20 22 131 0 163 :=
  @Fills.splitA 2 22 16 20 1 21 131 0 0 15 148 (box_214) (box_258)

private theorem box_260 : Fills 26 16 20 23 130 0 178 :=
  @Fills.splitA 2 24 16 20 1 22 130 0 0 15 163 (box_214) (box_259)

private theorem box_261 : Fills 28 16 20 24 129 0 193 :=
  @Fills.splitA 2 26 16 20 1 23 129 0 0 15 178 (box_214) (box_260)

private theorem box_262 : Fills 54 16 20 47 106 0 371 :=
  @Fills.splitA 26 28 16 20 23 24 106 0 0 178 193 (box_260) (box_261)

private theorem box_263 : Fills 2 8 11 0 40 1 8 :=
  @Fills.splitC 2 8 5 6 0 0 16 24 1 0 8 (box_211) (box_200.swap13)

private theorem box_264 : Fills 2 8 6 1 20 0 7 :=
  check_sound (decodeTree 16 63 3616705133216916131311399114218172230802369218313528907021896610201612061761093446479182247443034718346940994316747534599529694567681598132784578874405876687740995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_265 : Fills 2 8 11 1 40 0 7 :=
  @Fills.splitC 2 8 5 6 0 1 20 20 0 0 7 (box_33.swap13) (box_264)

private theorem box_266 : Fills 2 16 11 1 80 0 15 :=
  @Fills.splitB 2 8 8 11 0 1 40 40 0 8 7 (box_263) (box_265)

private theorem box_267 : Fills 2 16 21 1 160 0 15 :=
  @Fills.splitC 2 16 10 11 0 1 80 80 0 0 15 (box_210) (box_266)

private theorem box_268 : Fills 2 8 11 0 44 0 8 :=
  @Fills.splitC 2 8 5 6 0 0 20 24 0 0 8 (box_33.swap13) (box_200.swap13)

private theorem box_269 : Fills 2 16 11 0 88 0 16 :=
  @Fills.splitB 2 8 8 11 0 0 44 44 0 8 8 (box_268) (box_268)

private theorem box_270 : Fills 2 16 22 1 168 0 15 :=
  @Fills.splitC 2 16 11 11 0 1 88 80 0 0 15 (box_269) (box_266)

private theorem box_271 : Fills 2 16 43 2 328 0 14 :=
  @Fills.splitC 2 16 21 22 1 1 160 168 0 0 14 (box_267) (box_270)

private theorem box_272 : Fills 4 8 5 0 16 2 16 :=
  check_sound (decodeTree 16 63 16213991859370889242995451376739766546583537765499574094866835806696484246453958430121215467649708604181412726026631892991189343039490764097572016589364109253550315063887371206723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_273 : Fills 6 4 5 0 8 3 12 :=
  check_sound (decodeTree 8 63 2529117478166592590946318775252233109286137335702440777593544329765853842715848270426216395204613792717325133647856146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_274 : Fills 6 8 5 0 16 3 24 :=
  @Fills.splitB 6 4 4 5 0 0 8 8 3 12 12 (box_273) (box_273)

private theorem box_275 : Fills 10 8 5 0 16 5 40 :=
  @Fills.splitA 4 6 8 5 0 0 16 2 3 16 24 (box_272) (box_274)

private theorem box_276 : Fills 10 8 10 0 36 5 40 :=
  @Fills.splitC 10 8 5 5 0 0 16 20 5 0 40 (box_275) (box_74)

private theorem box_277 : Fills 5 8 4 2 14 0 15 :=
  check_sound (decodeTree 16 63 22696930614099063650997959459401808750518434756449949393380687681779857064940167524061729020739648593637790248055359846684406567741942581879862130991686670514264814323602056523521100888379143880652927235577397711901184323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_278 : Fills 10 8 4 2 14 0 35 :=
  @Fills.splitA 5 5 8 4 0 2 14 0 0 20 15 (box_81) (box_277)

private theorem box_279 : Fills 10 8 6 3 21 0 34 :=
  @Fills.splitA 5 5 8 6 2 1 21 0 0 16 18 (box_116) (box_100)

private theorem box_280 : Fills 10 8 10 5 35 0 32 :=
  @Fills.splitC 10 8 4 6 2 3 14 21 0 0 32 (box_278) (box_279)

private theorem box_281 : Fills 10 16 10 5 71 0 72 :=
  @Fills.splitB 10 8 8 10 0 5 36 35 0 40 32 (box_276) (box_280)

private theorem box_282 : Fills 5 8 6 1 21 2 17 :=
  @Fills.splitB 5 4 4 6 1 0 9 12 2 9 8 (box_112.swap13) (box_273.swap13)

private theorem box_283 : Fills 5 8 10 1 37 3 17 :=
  @Fills.splitC 5 8 4 6 0 1 16 21 1 2 17 (box_82) (box_282)

private theorem box_284 : Fills 11 8 10 3 35 3 39 :=
  @Fills.splitA 5 6 8 10 1 2 35 3 0 17 22 (box_283) (box_101.swap13)

private theorem box_285 : Fills 11 16 10 6 70 0 78 :=
  @Fills.splitB 11 8 8 10 3 3 35 35 0 39 39 (box_284) (box_284)

private theorem box_286 : Fills 21 16 10 11 65 0 150 :=
  @Fills.splitA 10 11 16 10 5 6 65 0 0 72 78 (box_281) (box_285)

private theorem box_287 : Fills 2 7 11 1 37 1 5 :=
  check_sound (decodeTree 32 63 258239713542120987806301509540369534827231772377249289114963531399929022056875721530781183828995531032577346950884491232190262490368522491802774286639487584346711531701090334331415572278360360645739808714863068653867754719931369914200254249550743664473367365590581412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_288 : Fills 2 9 1 0 5 0 8 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_289 : Fills 2 4 8 0 12 2 4 :=
  check_sound (decodeTree 8 63 3792192731752207479099557491275697853429062114716903660453655717519573536873508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_290 : Fills 2 5 8 1 19 1 3 :=
  check_sound (decodeTree 16 63 45638186500752666856506524115300569910662624251643524942767376717624560408061152563750171281057022384643719880568857157104315556479044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_291 : Fills 2 9 8 1 31 1 7 :=
  @Fills.splitB 2 4 5 8 0 1 12 19 1 4 3 (box_289) (box_290)

private theorem box_292 : Fills 2 9 9 1 36 1 7 :=
  @Fills.splitC 2 9 1 8 0 1 5 31 0 1 7 (box_288) (box_291)

private theorem box_293 : Fills 2 9 10 1 41 1 7 :=
  @Fills.splitC 2 9 1 9 0 1 5 36 0 1 7 (box_288) (box_292)

private theorem box_294 : Fills 2 9 11 1 46 1 7 :=
  @Fills.splitC 2 9 1 10 0 1 5 41 0 1 7 (box_288) (box_293)

private theorem box_295 : Fills 2 16 11 2 83 0 12 :=
  @Fills.splitB 2 7 9 11 1 1 37 46 0 5 7 (box_287) (box_294)

private theorem box_296 : Fills 3 8 6 1 21 0 11 :=
  check_sound (decodeTree 8 63 167200685791575533873897968341755372357077550025213211397053822818758281992747741194158870629101198489987474586228665231955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_297 : Fills 7 8 6 1 21 1 27 :=
  @Fills.splitA 3 4 8 6 1 0 21 0 1 11 16 (box_296) (box_76)

private theorem box_298 : Fills 7 8 11 1 41 1 27 :=
  @Fills.splitC 7 8 5 6 0 1 20 21 0 1 27 (box_47.swap13) (box_297)

private theorem box_299 : Fills 15 8 11 1 41 3 59 :=
  @Fills.splitA 7 8 8 11 1 0 41 1 2 27 32 (box_298) (box_125)

private theorem box_300 : Fills 6 2 6 1 5 0 5 :=
  check_sound (decodeTree 8 63 3792304276859288755490315581755023286385691606027100355844916488350239304779292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_301 : Fills 6 6 3 0 8 1 18 :=
  check_sound (decodeTree 8 63 113409550024060808482782049296540449944786787047374160843188613812671219212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_302 : Fills 6 6 6 0 17 1 18 :=
  @Fills.splitC 6 6 3 3 0 0 8 9 1 0 18 (box_301) (box_130)

private theorem box_303 : Fills 6 8 6 1 22 0 23 :=
  @Fills.splitB 6 2 6 6 1 0 5 17 0 5 18 (box_300) (box_302)

private theorem box_304 : Fills 6 8 11 1 42 0 23 :=
  @Fills.splitC 6 8 5 6 0 1 20 22 0 0 23 (box_91.swap13) (box_303)

private theorem box_305 : Fills 3 8 3 1 10 0 10 :=
  check_sound (decodeTree 8 63 5857647626450398947218320674413826377758110209563).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_306 : Fills 6 8 3 1 10 0 23 :=
  check_sound (decodeTree 8 63 2529117478166592590946318791543274773924590770961398360552261979548203511623116671198928325197706718426615941411198035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_307 : Fills 9 8 3 2 9 0 33 :=
  @Fills.splitA 3 6 8 3 1 1 9 0 0 10 23 (box_305) (box_306)

private theorem box_308 : Fills 4 8 4 0 16 0 16 :=
  check_sound (decodeTree 16 63 22702424799503471355631496728135269060150959988515695104033600332797061658069730685091802979245936426014762100118939721018699189417256158834071186383574103457467158596093427718911633546934126359737931866195296087628611651).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_309 : Fills 4 8 8 0 32 0 16 :=
  @Fills.splitC 4 8 4 4 0 0 16 16 0 0 16 (box_308) (box_308)

private theorem box_310 : Fills 9 8 8 0 32 1 35 :=
  @Fills.splitA 4 5 8 8 0 0 32 0 1 16 19 (box_309) (box_121.swap13)

private theorem box_311 : Fills 9 8 11 2 41 1 33 :=
  @Fills.splitC 9 8 3 8 2 0 9 32 0 1 33 (box_307) (box_310)

private theorem box_312 : Fills 15 8 11 3 40 1 56 :=
  @Fills.splitA 6 9 8 11 1 2 40 0 1 23 33 (box_304) (box_311)

private theorem box_313 : Fills 15 16 11 4 81 0 115 :=
  @Fills.splitB 15 8 8 11 1 3 41 40 0 59 56 (box_299) (box_312)

private theorem box_314 : Fills 17 16 11 6 79 0 127 :=
  @Fills.splitA 2 15 16 11 2 4 79 0 0 12 115 (box_295) (box_313)

private theorem box_315 : Fills 19 16 11 8 77 0 139 :=
  @Fills.splitA 2 17 16 11 2 6 77 0 0 12 127 (box_295) (box_314)

private theorem box_316 : Fills 21 16 11 10 75 0 151 :=
  @Fills.splitA 2 19 16 11 2 8 75 0 0 12 139 (box_295) (box_315)

private theorem box_317 : Fills 21 16 21 21 140 0 140 :=
  @Fills.splitC 21 16 10 11 11 10 65 75 0 0 140 (box_286) (box_316)

private theorem box_318 : Fills 42 16 21 42 119 0 280 :=
  @Fills.splitA 21 21 16 21 21 21 119 0 0 140 140 (box_317) (box_317)

private theorem box_319 : Fills 22 16 22 22 147 0 147 :=
  @Fills.splitC 22 16 2 20 1 21 15 132 0 0 147 (box_270.swap13) (box_258)

private theorem box_320 : Fills 42 16 22 43 126 0 279 :=
  @Fills.splitA 20 22 16 22 21 22 126 0 0 132 147 (box_258.swap13) (box_319)

private theorem box_321 : Fills 42 16 43 85 245 0 237 :=
  @Fills.splitC 42 16 21 22 42 43 119 126 0 0 237 (box_318) (box_320)

private theorem box_322 : Fills 44 16 43 87 243 0 251 :=
  @Fills.splitA 2 42 16 43 2 85 243 0 0 14 237 (box_271) (box_321)

private theorem box_323 : Fills 46 16 43 89 241 0 265 :=
  @Fills.splitA 2 44 16 43 2 87 241 0 0 14 251 (box_271) (box_322)

private theorem box_324 : Fills 48 16 43 91 239 0 279 :=
  @Fills.splitA 2 46 16 43 2 89 239 0 0 14 265 (box_271) (box_323)

private theorem box_325 : Fills 50 16 43 93 237 0 293 :=
  @Fills.splitA 2 48 16 43 2 91 237 0 0 14 279 (box_271) (box_324)

private theorem box_326 : Fills 52 16 43 95 235 0 307 :=
  @Fills.splitA 2 50 16 43 2 93 235 0 0 14 293 (box_271) (box_325)

private theorem box_327 : Fills 54 16 43 97 233 0 321 :=
  @Fills.splitA 2 52 16 43 2 95 233 0 0 14 307 (box_271) (box_326)

private theorem box_328 : Fills 54 16 86 194 466 0 224 :=
  @Fills.splitC 54 16 43 43 97 97 233 233 0 0 224 (box_327) (box_327)

private theorem box_329 : Fills 54 16 106 241 572 0 177 :=
  @Fills.splitC 54 16 20 86 47 194 106 466 0 0 177 (box_262) (box_328)

private theorem box_330 : Fills 54 16 108 243 586 0 175 :=
  @Fills.splitC 54 16 2 106 2 241 14 572 0 0 175 (box_208) (box_329)

private theorem box_331 : Fills 54 16 110 245 600 0 173 :=
  @Fills.splitC 54 16 2 108 2 243 14 586 0 0 173 (box_208) (box_330)

private theorem box_332 : Fills 54 16 112 247 614 0 171 :=
  @Fills.splitC 54 16 2 110 2 245 14 600 0 0 171 (box_208) (box_331)

private theorem box_333 : Fills 54 16 114 249 628 0 169 :=
  @Fills.splitC 54 16 2 112 2 247 14 614 0 0 169 (box_208) (box_332)

private theorem box_334 : Fills 54 16 116 251 642 0 167 :=
  @Fills.splitC 54 16 2 114 2 249 14 628 0 0 167 (box_208) (box_333)

private theorem box_335 : Fills 54 16 118 253 656 0 165 :=
  @Fills.splitC 54 16 2 116 2 251 14 642 0 0 165 (box_208) (box_334)

private theorem box_336 : Fills 54 16 120 255 670 0 163 :=
  @Fills.splitC 54 16 2 118 2 253 14 656 0 0 163 (box_208) (box_335)

private theorem box_337 : Fills 54 16 122 257 684 0 161 :=
  @Fills.splitC 54 16 2 120 2 255 14 670 0 0 161 (box_208) (box_336)

private theorem box_338 : Fills 54 16 124 259 698 0 159 :=
  @Fills.splitC 54 16 2 122 2 257 14 684 0 0 159 (box_208) (box_337)

private theorem box_339 : Fills 54 16 126 261 712 0 157 :=
  @Fills.splitC 54 16 2 124 2 259 14 698 0 0 157 (box_208) (box_338)

private theorem box_340 : Fills 54 16 128 263 726 0 155 :=
  @Fills.splitC 54 16 2 126 2 261 14 712 0 0 155 (box_208) (box_339)

private theorem box_341 : Fills 54 16 130 265 740 0 153 :=
  @Fills.splitC 54 16 2 128 2 263 14 726 0 0 153 (box_208) (box_340)

private theorem box_342 : Fills 54 16 132 267 754 0 151 :=
  @Fills.splitC 54 16 2 130 2 265 14 740 0 0 151 (box_208) (box_341)

private theorem box_343 : Fills 54 16 134 269 768 0 149 :=
  @Fills.splitC 54 16 2 132 2 267 14 754 0 0 149 (box_208) (box_342)

private theorem box_344 : Fills 54 16 136 271 782 0 147 :=
  @Fills.splitC 54 16 2 134 2 269 14 768 0 0 147 (box_208) (box_343)

private theorem box_345 : Fills 54 16 138 273 796 0 145 :=
  @Fills.splitC 54 16 2 136 2 271 14 782 0 0 145 (box_208) (box_344)

private theorem box_346 : Fills 54 16 140 275 810 0 143 :=
  @Fills.splitC 54 16 2 138 2 273 14 796 0 0 143 (box_208) (box_345)

private theorem box_347 : Fills 54 16 142 277 824 0 141 :=
  @Fills.splitC 54 16 2 140 2 275 14 810 0 0 141 (box_208) (box_346)

private theorem box_348 : Fills 54 16 144 279 838 0 139 :=
  @Fills.splitC 54 16 2 142 2 277 14 824 0 0 139 (box_208) (box_347)

private theorem box_349 : Fills 54 16 146 281 852 0 137 :=
  @Fills.splitC 54 16 2 144 2 279 14 838 0 0 137 (box_208) (box_348)

private theorem box_350 : Fills 54 16 148 283 866 0 135 :=
  @Fills.splitC 54 16 2 146 2 281 14 852 0 0 135 (box_208) (box_349)

private theorem box_351 : Fills 54 16 150 285 880 0 133 :=
  @Fills.splitC 54 16 2 148 2 283 14 866 0 0 133 (box_208) (box_350)

private theorem box_352 : Fills 54 16 152 287 894 0 131 :=
  @Fills.splitC 54 16 2 150 2 285 14 880 0 0 131 (box_208) (box_351)

private theorem box_353 : Fills 54 16 154 289 908 0 129 :=
  @Fills.splitC 54 16 2 152 2 287 14 894 0 0 129 (box_208) (box_352)

private theorem box_354 : Fills 54 16 156 291 922 0 127 :=
  @Fills.splitC 54 16 2 154 2 289 14 908 0 0 127 (box_208) (box_353)

private theorem box_355 : Fills 54 16 158 293 936 0 125 :=
  @Fills.splitC 54 16 2 156 2 291 14 922 0 0 125 (box_208) (box_354)

private theorem box_356 : Fills 54 16 160 295 950 0 123 :=
  @Fills.splitC 54 16 2 158 2 293 14 936 0 0 123 (box_208) (box_355)

private theorem box_357 : Fills 54 16 162 297 964 0 121 :=
  @Fills.splitC 54 16 2 160 2 295 14 950 0 0 121 (box_208) (box_356)

private theorem box_358 : Fills 54 16 164 299 978 0 119 :=
  @Fills.splitC 54 16 2 162 2 297 14 964 0 0 119 (box_208) (box_357)

private theorem box_359 : Fills 54 16 166 301 992 0 117 :=
  @Fills.splitC 54 16 2 164 2 299 14 978 0 0 117 (box_208) (box_358)

private theorem box_360 : Fills 54 16 168 303 1006 0 115 :=
  @Fills.splitC 54 16 2 166 2 301 14 992 0 0 115 (box_208) (box_359)

private theorem box_361 : Fills 54 16 170 305 1020 0 113 :=
  @Fills.splitC 54 16 2 168 2 303 14 1006 0 0 113 (box_208) (box_360)

private theorem box_362 : Fills 54 16 172 307 1034 0 111 :=
  @Fills.splitC 54 16 2 170 2 305 14 1020 0 0 111 (box_208) (box_361)

private theorem box_363 : Fills 2 16 17 0 136 0 16 :=
  @Fills.splitC 2 16 8 9 0 0 64 72 0 0 16 (box_223) (box_217)

private theorem box_364 : Fills 2 16 17 1 128 0 15 :=
  @Fills.splitC 2 16 8 9 0 1 64 64 0 0 15 (box_223) (box_221)

private theorem box_365 : Fills 2 16 34 1 264 0 15 :=
  @Fills.splitC 2 16 17 17 0 1 136 128 0 0 15 (box_363) (box_364)

private theorem box_366 : Fills 6 8 2 0 8 1 20 :=
  check_sound (decodeTree 16 63 57601916497303433975331949117262160546695266691948933341470206676102484223584364041609128248847971072554643597313138251385569368991386449459707451104759394350022723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_367 : Fills 12 8 2 0 8 1 44 :=
  @Fills.splitA 6 6 8 2 0 0 8 0 1 24 20 (box_200) (box_366)

private theorem box_368 : Fills 12 8 2 1 7 0 44 :=
  @Fills.splitA 6 6 8 2 0 1 7 0 0 24 20 (box_200) (box_264.swap13)

private theorem box_369 : Fills 12 16 2 1 15 0 88 :=
  @Fills.splitB 12 8 8 2 0 1 8 7 0 44 44 (box_367) (box_368)

private theorem box_370 : Fills 6 2 10 0 10 0 6 :=
  check_sound (decodeTree 8 63 399376254100522261910752492444040577180237581188471266746408970745939937731782902350221328602386600347624026015752227668954858520627700535462444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_371 : Fills 6 2 10 0 10 5 5 :=
  check_sound (decodeTree 8 63 215049489722307155273188156541781968041047469710116104063866834434380710806812226199052888549023305810644980501266031817555345629330786321983541003277903908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_372 : Fills 12 2 10 0 10 5 11 :=
  @Fills.splitA 6 6 2 10 0 0 10 0 5 6 5 (box_370) (box_371)

private theorem box_373 : Fills 6 4 10 0 20 0 12 :=
  @Fills.splitC 6 4 5 5 0 0 10 10 0 0 12 (box_90.swap13) (box_90.swap13)

private theorem box_374 : Fills 6 4 4 0 8 2 10 :=
  check_sound (decodeTree 8 63 27715983815329981592641743409273530176839084099308386527985606865539610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_375 : Fills 6 4 6 0 12 3 10 :=
  check_sound (decodeTree 8 63 2918833771441041448650971655380740132671508043097052184325372472120110337940429707079254004583988698192204574996319409902663366028892180).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_376 : Fills 6 4 10 0 20 5 10 :=
  @Fills.splitC 6 4 4 6 0 0 8 12 2 3 10 (box_374) (box_375)

private theorem box_377 : Fills 12 4 10 0 20 5 22 :=
  @Fills.splitA 6 6 4 10 0 0 20 0 5 12 10 (box_373) (box_376)

private theorem box_378 : Fills 6 5 5 0 10 0 18 :=
  check_sound (decodeTree 16 63 22702446266365938363866957067058649166819173166623231134192245451201791700762350864527111206745959624904399480552983366812222047215116329271315828502602577331136829135381511583137969574013943597464970798829292085685321778).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_379 : Fills 6 5 5 0 15 0 12 :=
  check_sound (decodeTree 8 63 3728699890857505469054268798740144742953070631754589259129672835614860110317844495726359047961175177117865007802304993856977429354258483514954716981447074257497120794).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_380 : Fills 6 10 5 0 25 0 30 :=
  @Fills.splitB 6 5 5 5 0 0 10 15 0 18 12 (box_378) (box_379)

private theorem box_381 : Fills 6 10 10 0 50 0 30 :=
  @Fills.splitC 6 10 5 5 0 0 25 25 0 0 30 (box_380) (box_380)

private theorem box_382 : Fills 6 5 4 1 9 1 12 :=
  check_sound (decodeTree 8 63 1228324565321765173971674961205703732750258616312936803699791096936358374981314151032870188059234911072069210130).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_383 : Fills 6 10 4 2 18 0 24 :=
  @Fills.splitB 6 5 5 4 1 1 9 9 0 12 12 (box_382) (box_382)

private theorem box_384 : Fills 6 4 6 0 11 3 11 :=
  check_sound (decodeTree 8 63 52581034741673175030479502771678636582509940265844166963803220252920799960677019543362374815383311188482609407074995008609951074314248858033117362464276).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_385 : Fills 6 6 2 0 7 0 15 :=
  check_sound (decodeTree 8 63 1795999445253901426110142686083661568116035736579172379).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_386 : Fills 6 2 4 1 3 2 4 :=
  check_sound (decodeTree 8 63 801519171587197296808239145836505845516209137663487914010).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_387 : Fills 6 4 4 2 6 1 8 :=
  check_sound (decodeTree 8 63 84409820775079402527389934460201087378371785897070418861178787253336285390041587287279698791054928606449277674269400784922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_388 : Fills 6 6 4 3 9 0 12 :=
  @Fills.splitB 6 2 4 4 1 2 3 6 0 4 8 (box_386) (box_387)

private theorem box_389 : Fills 6 6 6 3 16 0 12 :=
  @Fills.splitC 6 6 2 4 0 3 7 9 0 0 12 (box_385) (box_388)

private theorem box_390 : Fills 6 10 6 3 27 0 23 :=
  @Fills.splitB 6 4 6 6 0 3 11 16 0 11 12 (box_384) (box_389)

private theorem box_391 : Fills 6 10 10 5 45 0 21 :=
  @Fills.splitC 6 10 4 6 2 3 18 27 0 0 21 (box_383) (box_390)

private theorem box_392 : Fills 12 10 10 5 45 0 51 :=
  @Fills.splitA 6 6 10 10 0 5 45 0 0 30 21 (box_381) (box_391)

private theorem box_393 : Fills 12 14 10 5 65 0 73 :=
  @Fills.splitB 12 4 10 10 0 5 20 45 0 22 51 (box_377) (box_392)

private theorem box_394 : Fills 12 16 10 5 75 0 84 :=
  @Fills.splitB 12 2 14 10 0 5 10 65 0 11 73 (box_372) (box_393)

private theorem box_395 : Fills 12 8 6 3 21 0 42 :=
  @Fills.splitA 6 6 8 6 2 1 21 0 0 20 22 (box_78.swap13) (box_303.swap13)

private theorem box_396 : Fills 6 8 6 0 24 3 20 :=
  @Fills.splitB 6 4 4 6 0 0 12 12 3 10 10 (box_375) (box_375)

private theorem box_397 : Fills 6 4 6 0 12 0 12 :=
  check_sound (decodeTree 8 63 1886001036418337036184519521595583149810444800182682162545757475397123888372996195448506989796841500804467627961624451610764833652552661973222365126871131807669881884).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_398 : Fills 6 8 6 0 24 0 24 :=
  @Fills.splitB 6 4 4 6 0 0 12 12 0 12 12 (box_397) (box_397)

private theorem box_399 : Fills 12 8 6 0 24 3 44 :=
  @Fills.splitA 6 6 8 6 0 0 24 3 0 20 24 (box_396) (box_398)

private theorem box_400 : Fills 12 16 6 3 45 0 86 :=
  @Fills.splitB 12 8 8 6 3 0 21 24 0 42 44 (box_395) (box_399)

private theorem box_401 : Fills 6 4 3 0 6 0 12 :=
  check_sound (decodeTree 8 63 3792304276859288755490315581755057384225100159349883763958155367694981998960666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_402 : Fills 6 4 7 1 12 1 11 :=
  @Fills.splitC 6 4 3 4 0 1 6 6 0 1 11 (box_401) (box_168.swap13)

private theorem box_403 : Fills 6 8 7 2 24 0 22 :=
  @Fills.splitB 6 4 4 7 1 1 12 12 0 11 11 (box_402) (box_402)

private theorem box_404 : Fills 6 4 7 0 13 5 10 :=
  check_sound (decodeTree 8 63 765154760180640369515160313628128741339039804449633647807790441331454204429082152789929164565891132521401714586712689207206490229727721765404).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_405 : Fills 6 8 7 0 26 5 20 :=
  @Fills.splitB 6 4 4 7 0 0 13 13 5 10 10 (box_404) (box_404)

private theorem box_406 : Fills 12 8 7 2 24 5 42 :=
  @Fills.splitA 6 6 8 7 2 0 24 0 5 22 20 (box_403) (box_405)

private theorem box_407 : Fills 6 2 7 0 6 3 6 :=
  check_sound (decodeTree 8 63 140394222846497557544439456352709962101654002622882375507622343441829901939994309261794885937102915100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_408 : Fills 6 6 4 2 10 0 14 :=
  check_sound (decodeTree 8 63 17874474947482888440887836058474258370685334290371379436391364473197942987564076181919110558737070683).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_409 : Fills 6 6 7 2 19 1 14 :=
  @Fills.splitC 6 6 3 4 0 2 9 10 1 0 14 (box_242.swap13) (box_408)

private theorem box_410 : Fills 6 8 7 2 25 1 20 :=
  @Fills.splitB 6 2 6 7 0 2 6 19 1 6 14 (box_407) (box_409)

private theorem box_411 : Fills 12 8 7 4 23 2 40 :=
  @Fills.splitA 6 6 8 7 2 2 23 1 1 20 20 (box_410) (box_410)

private theorem box_412 : Fills 12 8 14 6 47 7 38 :=
  @Fills.splitC 12 8 7 7 2 4 24 23 5 2 38 (box_406) (box_411)

private theorem box_413 : Fills 6 3 6 0 7 4 9 :=
  check_sound (decodeTree 8 63 40052126005310333013941490118017178469053207655992137544222217482820870459956973656123115301577748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_414 : Fills 6 5 3 0 9 0 12 :=
  check_sound (decodeTree 8 63 515226891980922822111314719509023759595088075977005349474145114363545587649240444078514202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_415 : Fills 6 5 3 1 5 3 11 :=
  check_sound (decodeTree 8 63 1926867435408370522660900235675323980061071930191722133678538384453692542513956378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_416 : Fills 6 5 6 1 14 3 11 :=
  @Fills.splitC 6 5 3 3 0 1 9 5 0 3 11 (box_414) (box_415)

private theorem box_417 : Fills 6 8 6 1 21 3 20 :=
  @Fills.splitB 6 3 5 6 0 1 7 14 3 9 11 (box_413) (box_416)

private theorem box_418 : Fills 12 8 6 3 19 3 42 :=
  @Fills.splitA 6 6 8 6 2 1 19 0 3 22 20 (box_78) (box_417)

private theorem box_419 : Fills 6 4 4 0 6 2 13 :=
  check_sound (decodeTree 8 63 17908123853008503987390532315513627105901901443981556951917121911624467990523957703612969310176821778).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_420 : Fills 6 4 4 1 8 1 8 :=
  check_sound (decodeTree 8 63 582834823634654818494667337371266861800598502270448896051323108606690712269822439858258).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_421 : Fills 6 8 4 1 14 1 21 :=
  @Fills.splitB 6 4 4 4 0 1 6 8 1 13 8 (box_419) (box_420)

private theorem box_422 : Fills 6 8 8 2 28 2 20 :=
  @Fills.splitC 6 8 4 4 1 1 14 14 1 1 20 (box_421) (box_421)

private theorem box_423 : Fills 6 8 2 0 7 1 23 :=
  check_sound (decodeTree 16 63 727060540579568398280502304132453918643758611324208630978267732414336669230326693884798043584124337674563150653718260277852709738659907).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_424 : Fills 6 8 6 2 21 0 21 :=
  @Fills.splitB 6 4 4 6 1 1 10 11 0 11 10 (box_77) (box_77.swap13)

private theorem box_425 : Fills 6 8 8 2 28 1 21 :=
  @Fills.splitC 6 8 2 6 0 2 7 21 1 0 21 (box_423) (box_424)

private theorem box_426 : Fills 12 8 8 4 26 3 41 :=
  @Fills.splitA 6 6 8 8 2 2 26 2 1 20 21 (box_422) (box_425)

private theorem box_427 : Fills 12 8 14 7 45 6 38 :=
  @Fills.splitC 12 8 6 8 3 4 19 26 3 3 38 (box_418) (box_426)

private theorem box_428 : Fills 12 16 14 13 92 0 76 :=
  @Fills.splitB 12 8 8 14 6 7 47 45 0 38 38 (box_412) (box_427)

private theorem box_429 : Fills 12 16 20 16 137 0 73 :=
  @Fills.splitC 12 16 6 14 3 13 45 92 0 0 73 (box_400) (box_428)

private theorem box_430 : Fills 12 16 22 17 152 0 72 :=
  @Fills.splitC 12 16 2 20 1 16 15 137 0 0 72 (box_369) (box_429)

private theorem box_431 : Fills 12 16 32 22 227 0 67 :=
  @Fills.splitC 12 16 10 22 5 17 75 152 0 0 67 (box_394) (box_430)

private theorem box_432 : Fills 12 16 34 23 242 0 66 :=
  @Fills.splitC 12 16 2 32 1 22 15 227 0 0 66 (box_369) (box_431)

private theorem box_433 : Fills 9 8 2 1 5 1 37 :=
  check_sound (decodeTree 32 63 168504143667489574898368111027107605523334129290527839427280534879751245643567248053525221104975847638332489824890486521784878047286383073482100074626289292110650403170426350376321973967722015455977573017182011522).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_434 : Fills 5 8 2 1 7 1 12 :=
  check_sound (decodeTree 8 63 17874474817303431925985977323703316519713465304352830429663267457131593585217020394006552711002679331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_435 : Fills 9 8 2 1 7 1 28 :=
  @Fills.splitA 4 5 8 2 0 1 7 0 1 16 12 (box_215.swap13) (box_434)

private theorem box_436 : Fills 9 16 2 2 12 0 65 :=
  @Fills.splitB 9 8 8 2 1 1 5 7 0 37 28 (box_433) (box_435)

private theorem box_437 : Fills 9 4 3 0 5 3 17 :=
  check_sound (decodeTree 16 63 105338115668169064862455637146876457525498196035004904726535340051).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_438 : Fills 9 4 4 0 8 1 17 :=
  check_sound (decodeTree 16 63 5518351699175250953535425181322394940404680448699574120450299188569935432245979341673960749139964163980888138286473866529152408537464643758450237926233970802950062041320655159107697690442034912482109518113920950730818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_439 : Fills 9 4 7 0 13 4 17 :=
  @Fills.splitC 9 4 3 4 0 0 5 8 3 1 17 (box_437) (box_438)

private theorem box_440 : Fills 4 4 8 0 16 0 8 :=
  check_sound (decodeTree 16 63 22702424799503471355631496728135269060150959988515695104033600332797061658069730685091802979245936426014762100118939721018699189417256158834071186383574103457467158596093427718911633546934126359737931866195296087628087364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_441 : Fills 5 4 8 0 16 2 9 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090636532333415721304443496417317982639804242810110685870000121841668090305611723625437066465559715564219952217093723870043512288471467507624184459606464328726466977622036414532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_442 : Fills 9 4 8 0 16 2 17 :=
  @Fills.splitA 4 5 4 8 0 0 16 0 2 8 9 (box_440) (box_441)

private theorem box_443 : Fills 9 4 15 0 29 6 17 :=
  @Fills.splitC 9 4 7 8 0 0 13 16 4 2 17 (box_439) (box_442)

private theorem box_444 : Fills 5 6 5 1 14 1 12 :=
  check_sound (decodeTree 16 63 727038399848446587518269031752389643054225933274776409393957329485894268936340945474732104250173564080457661298490894747912374877966628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_445 : Fills 9 6 5 1 14 1 24 :=
  @Fills.splitA 4 5 6 5 0 1 14 0 1 12 12 (box_42.swap13) (box_444)

private theorem box_446 : Fills 9 12 5 2 28 0 48 :=
  @Fills.splitB 9 6 6 5 1 1 14 14 0 24 24 (box_445) (box_445)

private theorem box_447 : Fills 9 6 10 2 28 2 23 :=
  @Fills.splitC 9 6 5 5 1 1 14 14 1 1 23 (box_445) (box_445)

private theorem box_448 : Fills 9 12 10 4 56 0 46 :=
  @Fills.splitB 9 6 6 10 2 2 28 28 0 23 23 (box_447) (box_447)

private theorem box_449 : Fills 9 12 15 6 84 0 44 :=
  @Fills.splitC 9 12 5 10 2 4 28 56 0 0 44 (box_446) (box_448)

private theorem box_450 : Fills 9 16 15 6 113 0 61 :=
  @Fills.splitB 9 4 12 15 0 6 29 84 0 17 44 (box_443) (box_449)

private theorem box_451 : Fills 9 16 17 8 125 0 59 :=
  @Fills.splitC 9 16 2 15 2 6 12 113 0 0 59 (box_436) (box_450)

private theorem box_452 : Fills 10 8 8 3 28 0 36 :=
  @Fills.splitA 4 6 8 8 2 1 28 0 0 13 23 (box_247.swap13) (box_174.swap13)

private theorem box_453 : Fills 5 8 8 0 32 2 18 :=
  @Fills.splitC 5 8 4 4 0 0 16 16 1 1 18 (box_82) (box_82)

private theorem box_454 : Fills 10 8 8 0 32 3 37 :=
  @Fills.splitA 5 5 8 8 0 0 32 2 1 18 19 (box_453) (box_121.swap13)

private theorem box_455 : Fills 10 16 8 3 60 0 73 :=
  @Fills.splitB 10 8 8 8 3 0 28 32 0 36 37 (box_452) (box_454)

private theorem box_456 : Fills 5 8 3 0 11 1 19 :=
  check_sound (decodeTree 16 63 2349118487530390326332230652201032866697482103430548196197233344514579463256711493966651344474713775470620723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_457 : Fills 5 8 9 1 34 1 18 :=
  @Fills.splitC 5 8 3 6 0 1 11 23 1 0 18 (box_456) (box_100)

private theorem box_458 : Fills 10 8 9 2 33 2 36 :=
  @Fills.splitA 5 5 8 9 1 1 33 1 1 18 18 (box_457) (box_457)

private theorem box_459 : Fills 10 16 9 4 66 0 72 :=
  @Fills.splitB 10 8 8 9 2 2 33 33 0 36 36 (box_458) (box_458)

private theorem box_460 : Fills 10 16 17 7 126 0 69 :=
  @Fills.splitC 10 16 8 9 3 4 60 66 0 0 69 (box_455) (box_459)

private theorem box_461 : Fills 19 16 17 15 118 0 128 :=
  @Fills.splitA 9 10 16 17 8 7 118 0 0 59 69 (box_451) (box_460)

private theorem box_462 : Fills 28 16 17 23 110 0 187 :=
  @Fills.splitA 9 19 16 17 8 15 110 0 0 59 128 (box_451) (box_461)

private theorem box_463 : Fills 3 7 3 0 9 0 12 :=
  check_sound (decodeTree 8 63 210515176227681830328237498992375164265372653424429941605688859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_464 : Fills 3 7 4 0 12 0 12 :=
  check_sound (decodeTree 8 63 17908650609655490858178741600422984560089644863266655732791092591731341688641176952384000786740963355).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_465 : Fills 3 7 7 0 21 0 12 :=
  @Fills.splitC 3 7 3 4 0 0 9 12 0 0 12 (box_463) (box_464)

private theorem box_466 : Fills 3 7 7 0 21 1 11 :=
  check_sound (decodeTree 8 63 68314071094545376348390528473706632685407423914248427298988395553605650664439640280168144060426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_467 : Fills 6 7 7 0 21 1 23 :=
  @Fills.splitA 3 3 7 7 0 0 21 0 1 12 11 (box_465) (box_466)

private theorem box_468 : Fills 2 7 7 0 21 0 8 :=
  check_sound (decodeTree 16 63 3616704931118202065670662743261767405549243538244167036052169296933863942556998630330127546108057001774910336516507895755244328786306038196437845494131865360044084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_469 : Fills 2 7 7 0 21 1 7 :=
  check_sound (decodeTree 8 63 260597500208074098008691896338297396413449950844758710094407636846945383699186860199616028).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_470 : Fills 4 7 7 0 21 1 15 :=
  @Fills.splitA 2 2 7 7 0 0 21 0 1 8 7 (box_468) (box_469)

private theorem box_471 : Fills 7 7 7 0 21 2 26 :=
  @Fills.splitA 3 4 7 7 0 0 21 1 1 11 15 (box_466) (box_470)

private theorem box_472 : Fills 13 7 7 0 21 3 49 :=
  @Fills.splitA 6 7 7 7 0 0 21 1 2 23 26 (box_467) (box_471)

private theorem box_473 : Fills 3 7 4 0 16 0 9 :=
  check_sound (decodeTree 16 63 45649277178868084060231383145270689617542953909923866702798373081707462672419409633712249065432605830973364969227867299878044690513971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_474 : Fills 3 7 7 0 28 0 9 :=
  @Fills.splitC 3 7 3 4 0 0 12 16 0 0 9 (box_463.swap13) (box_473)

private theorem box_475 : Fills 3 7 7 0 28 1 8 :=
  check_sound (decodeTree 16 63 661379501126957826863992228478008077814556944321612351674552754759485129028588613135196110035417424928216953726181203705874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_476 : Fills 6 7 7 0 28 1 17 :=
  @Fills.splitA 3 3 7 7 0 0 28 0 1 9 8 (box_474) (box_475)

private theorem box_477 : Fills 6 9 7 1 34 0 22 :=
  @Fills.splitB 6 2 7 7 1 0 6 28 0 5 17 (box_129) (box_476)

private theorem box_478 : Fills 7 2 7 2 5 0 5 :=
  check_sound (decodeTree 8 63 84568723852118508125092744899580828011170870792891458456199259342124517090115317795716824956380131863507564341335266493532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_479 : Fills 2 7 7 0 28 0 6 :=
  check_sound (decodeTree 16 63 2349692000531994391337781019181907607911701939394005809237098698574485350332933061173035609532178518653321268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_480 : Fills 2 7 7 0 28 1 5 :=
  check_sound (decodeTree 16 63 39421290226397384814261926917911057341966446895695468883189723179309673847471988984060055615628804262174186332594228).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_481 : Fills 4 7 7 0 28 1 11 :=
  @Fills.splitA 2 2 7 7 0 0 28 0 1 6 5 (box_479) (box_480)

private theorem box_482 : Fills 7 7 7 0 28 2 19 :=
  @Fills.splitA 3 4 7 7 0 0 28 1 1 8 11 (box_475) (box_481)

private theorem box_483 : Fills 7 9 7 2 33 0 24 :=
  @Fills.splitB 7 2 7 7 2 0 5 28 0 5 19 (box_478) (box_482)

private theorem box_484 : Fills 13 9 7 3 32 0 46 :=
  @Fills.splitA 6 7 9 7 1 2 32 0 0 22 24 (box_477) (box_483)

private theorem box_485 : Fills 13 16 7 3 53 0 95 :=
  @Fills.splitB 13 7 9 7 0 3 21 32 0 49 46 (box_472) (box_484)

private theorem box_486 : Fills 7 3 5 1 8 2 6 :=
  check_sound (decodeTree 8 63 498313549729339969623080834353146029694680405595485864312922265768675572152106851381786).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_487 : Fills 7 5 5 0 10 3 18 :=
  check_sound (decodeTree 16 63 248296831619651072868803454423508863756294718133064184000227479828018593183625372303118719576411332727327795632667678640855979085040514785641030743356108898705341924061483058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_488 : Fills 7 8 5 1 18 2 24 :=
  @Fills.splitB 7 3 5 5 1 0 8 10 2 6 18 (box_486) (box_487)

private theorem box_489 : Fills 7 8 10 2 36 4 23 :=
  @Fills.splitC 7 8 5 5 1 1 18 18 2 2 23 (box_488) (box_488)

private theorem box_490 : Fills 13 8 10 4 34 4 45 :=
  @Fills.splitA 6 7 8 10 2 2 34 0 4 22 23 (box_101.swap13) (box_489)

private theorem box_491 : Fills 13 16 10 8 68 0 90 :=
  @Fills.splitB 13 8 8 10 4 4 34 34 0 45 45 (box_490) (box_490)

private theorem box_492 : Fills 13 16 17 11 121 0 87 :=
  @Fills.splitC 13 16 7 10 3 8 53 68 0 0 87 (box_485) (box_491)

private theorem box_493 : Fills 7 8 3 1 11 0 25 :=
  check_sound (decodeTree 16 63 361573068624123132897598086644635230867354450016082560131856479159539445965827038525806357535108607856696310276900669655060716282748749998911583221405681733036410083550840400170861579200652231968770133094935875403729678387).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_494 : Fills 7 4 4 0 8 1 13 :=
  check_sound (decodeTree 8 63 2918833771441041448650971655307844276278681403781723933505794477328651418979418978946124027489138748271382855480109335941119086699372570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_495 : Fills 7 8 4 0 16 1 26 :=
  @Fills.splitB 7 4 4 4 0 0 8 8 1 13 13 (box_494) (box_494)

private theorem box_496 : Fills 7 8 7 1 27 1 25 :=
  @Fills.splitC 7 8 3 4 1 0 11 16 0 1 25 (box_493) (box_495)

private theorem box_497 : Fills 4 8 7 0 28 0 16 :=
  @Fills.splitB 4 4 4 7 0 0 14 14 0 8 8 (box_229) (box_229)

private theorem box_498 : Fills 4 4 7 1 15 1 5 :=
  check_sound (decodeTree 8 63 152786652007157155647131401741459056718347694331324458523283029147276799160228182989755456092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_499 : Fills 4 8 7 1 27 1 13 :=
  @Fills.splitB 4 4 4 7 0 1 12 15 1 8 5 (box_227) (box_498)

private theorem box_500 : Fills 8 8 7 1 27 1 29 :=
  @Fills.splitA 4 4 8 7 0 1 27 0 1 16 13 (box_497) (box_499)

private theorem box_501 : Fills 15 8 7 2 26 2 54 :=
  @Fills.splitA 7 8 8 7 1 1 26 1 1 25 29 (box_496) (box_500)

private theorem box_502 : Fills 15 16 7 4 52 0 108 :=
  @Fills.splitB 15 8 8 7 2 2 26 26 0 54 54 (box_501) (box_501)

private theorem box_503 : Fills 8 4 5 0 8 4 16 :=
  check_sound (decodeTree 16 63 16213991859370889242995451376739766546583537765499574094866835806696484246453958430121215467649708604181412726026631892991189343039490764097572016589364109253550315063887371182146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_504 : Fills 8 4 5 2 9 2 10 :=
  check_sound (decodeTree 8 63 27444927601854814958516116155742055681041365830615253797906378056236219988890158264791313468458835283772088907124732154170590990815312840877439063616541282).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_505 : Fills 8 8 5 2 17 2 26 :=
  @Fills.splitB 8 4 4 5 0 2 8 9 2 16 10 (box_503) (box_504)

private theorem box_506 : Fills 8 8 10 4 34 4 24 :=
  @Fills.splitC 8 8 5 5 2 2 17 17 2 2 24 (box_505) (box_505)

private theorem box_507 : Fills 15 8 10 5 33 5 51 :=
  @Fills.splitA 7 8 8 10 1 4 33 1 4 27 24 (box_86.swap13) (box_506)

private theorem box_508 : Fills 15 16 10 10 66 0 102 :=
  @Fills.splitB 15 8 8 10 5 5 33 33 0 51 51 (box_507) (box_507)

private theorem box_509 : Fills 15 16 17 14 118 0 98 :=
  @Fills.splitC 15 16 7 10 4 10 52 66 0 0 98 (box_502) (box_508)

private theorem box_510 : Fills 28 16 17 25 107 0 185 :=
  @Fills.splitA 13 15 16 17 11 14 107 0 0 87 98 (box_492) (box_509)

private theorem box_511 : Fills 28 16 34 48 217 0 162 :=
  @Fills.splitC 28 16 17 17 23 25 110 107 0 0 162 (box_462) (box_510)

private theorem box_512 : Fills 56 16 34 96 169 0 324 :=
  @Fills.splitA 28 28 16 34 48 48 169 0 0 162 162 (box_511) (box_511)

private theorem box_513 : Fills 68 16 34 119 146 0 390 :=
  @Fills.splitA 12 56 16 34 23 96 146 0 0 66 324 (box_432) (box_512)

private theorem box_514 : Fills 70 16 34 120 145 0 405 :=
  @Fills.splitA 2 68 16 34 1 119 145 0 0 15 390 (box_365) (box_513)

private theorem box_515 : Fills 72 16 34 121 144 0 420 :=
  @Fills.splitA 2 70 16 34 1 120 144 0 0 15 405 (box_365) (box_514)

private theorem box_516 : Fills 74 16 34 122 143 0 435 :=
  @Fills.splitA 2 72 16 34 1 121 143 0 0 15 420 (box_365) (box_515)

private theorem box_517 : Fills 76 16 34 123 142 0 450 :=
  @Fills.splitA 2 74 16 34 1 122 142 0 0 15 435 (box_365) (box_516)

private theorem box_518 : Fills 78 16 34 124 141 0 465 :=
  @Fills.splitA 2 76 16 34 1 123 141 0 0 15 450 (box_365) (box_517)

private theorem box_519 : Fills 80 16 34 125 140 0 480 :=
  @Fills.splitA 2 78 16 34 1 124 140 0 0 15 465 (box_365) (box_518)

private theorem box_520 : Fills 82 16 34 126 139 0 495 :=
  @Fills.splitA 2 80 16 34 1 125 139 0 0 15 480 (box_365) (box_519)

private theorem box_521 : Fills 84 16 34 127 138 0 510 :=
  @Fills.splitA 2 82 16 34 1 126 138 0 0 15 495 (box_365) (box_520)

private theorem box_522 : Fills 86 16 34 128 137 0 525 :=
  @Fills.splitA 2 84 16 34 1 127 137 0 0 15 510 (box_365) (box_521)

private theorem box_523 : Fills 88 16 34 129 136 0 540 :=
  @Fills.splitA 2 86 16 34 1 128 136 0 0 15 525 (box_365) (box_522)

private theorem box_524 : Fills 90 16 34 130 135 0 555 :=
  @Fills.splitA 2 88 16 34 1 129 135 0 0 15 540 (box_365) (box_523)

private theorem box_525 : Fills 92 16 34 131 134 0 570 :=
  @Fills.splitA 2 90 16 34 1 130 134 0 0 15 555 (box_365) (box_524)

private theorem box_526 : Fills 94 16 34 132 133 0 585 :=
  @Fills.splitA 2 92 16 34 1 131 133 0 0 15 570 (box_365) (box_525)

private theorem box_527 : Fills 96 16 34 133 132 0 600 :=
  @Fills.splitA 2 94 16 34 1 132 132 0 0 15 585 (box_365) (box_526)

private theorem box_528 : Fills 98 16 34 134 131 0 615 :=
  @Fills.splitA 2 96 16 34 1 133 131 0 0 15 600 (box_365) (box_527)

private theorem box_529 : Fills 100 16 34 135 130 0 630 :=
  @Fills.splitA 2 98 16 34 1 134 130 0 0 15 615 (box_365) (box_528)

private theorem box_530 : Fills 102 16 34 136 129 0 645 :=
  @Fills.splitA 2 100 16 34 1 135 129 0 0 15 630 (box_365) (box_529)

private theorem box_531 : Fills 104 16 34 137 128 0 660 :=
  @Fills.splitA 2 102 16 34 1 136 128 0 0 15 645 (box_365) (box_530)

private theorem box_532 : Fills 106 16 34 138 127 0 675 :=
  @Fills.splitA 2 104 16 34 1 137 127 0 0 15 660 (box_365) (box_531)

private theorem box_533 : Fills 108 16 34 139 126 0 690 :=
  @Fills.splitA 2 106 16 34 1 138 126 0 0 15 675 (box_365) (box_532)

private theorem box_534 : Fills 110 16 34 140 125 0 705 :=
  @Fills.splitA 2 108 16 34 1 139 125 0 0 15 690 (box_365) (box_533)

private theorem box_535 : Fills 112 16 34 141 124 0 720 :=
  @Fills.splitA 2 110 16 34 1 140 124 0 0 15 705 (box_365) (box_534)

private theorem box_536 : Fills 114 16 34 142 123 0 735 :=
  @Fills.splitA 2 112 16 34 1 141 123 0 0 15 720 (box_365) (box_535)

private theorem box_537 : Fills 116 16 34 143 122 0 750 :=
  @Fills.splitA 2 114 16 34 1 142 122 0 0 15 735 (box_365) (box_536)

private theorem box_538 : Fills 118 16 34 144 121 0 765 :=
  @Fills.splitA 2 116 16 34 1 143 121 0 0 15 750 (box_365) (box_537)

private theorem box_539 : Fills 120 16 34 145 120 0 780 :=
  @Fills.splitA 2 118 16 34 1 144 120 0 0 15 765 (box_365) (box_538)

private theorem box_540 : Fills 122 16 34 146 119 0 795 :=
  @Fills.splitA 2 120 16 34 1 145 119 0 0 15 780 (box_365) (box_539)

private theorem box_541 : Fills 124 16 34 147 118 0 810 :=
  @Fills.splitA 2 122 16 34 1 146 118 0 0 15 795 (box_365) (box_540)

private theorem box_542 : Fills 126 16 34 148 117 0 825 :=
  @Fills.splitA 2 124 16 34 1 147 117 0 0 15 810 (box_365) (box_541)

private theorem box_543 : Fills 128 16 34 149 116 0 840 :=
  @Fills.splitA 2 126 16 34 1 148 116 0 0 15 825 (box_365) (box_542)

private theorem box_544 : Fills 130 16 34 150 115 0 855 :=
  @Fills.splitA 2 128 16 34 1 149 115 0 0 15 840 (box_365) (box_543)

private theorem box_545 : Fills 132 16 34 151 114 0 870 :=
  @Fills.splitA 2 130 16 34 1 150 114 0 0 15 855 (box_365) (box_544)

private theorem box_546 : Fills 134 16 34 152 113 0 885 :=
  @Fills.splitA 2 132 16 34 1 151 113 0 0 15 870 (box_365) (box_545)

private theorem box_547 : Fills 136 16 34 153 112 0 900 :=
  @Fills.splitA 2 134 16 34 1 152 112 0 0 15 885 (box_365) (box_546)

private theorem box_548 : Fills 2 16 68 2 528 0 14 :=
  @Fills.splitC 2 16 34 34 1 1 264 264 0 0 14 (box_365) (box_365)

private theorem box_549 : Fills 12 8 2 0 8 0 48 :=
  @Fills.splitA 6 6 8 2 0 0 8 0 0 24 24 (box_200) (box_200)

private theorem box_550 : Fills 12 16 2 0 16 0 96 :=
  @Fills.splitB 12 8 8 2 0 0 8 8 0 48 48 (box_549) (box_549)

private theorem box_551 : Fills 13 8 2 0 8 1 48 :=
  @Fills.splitA 6 7 8 2 0 0 8 0 1 24 24 (box_200) (box_203)

private theorem box_552 : Fills 13 8 2 1 7 0 48 :=
  @Fills.splitA 6 7 8 2 0 1 7 0 0 24 24 (box_200) (box_93.swap13)

private theorem box_553 : Fills 13 16 2 1 15 0 96 :=
  @Fills.splitB 13 8 8 2 0 1 8 7 0 48 48 (box_551) (box_552)

private theorem box_554 : Fills 25 16 2 1 15 0 192 :=
  @Fills.splitA 12 13 16 2 0 1 15 0 0 96 96 (box_550) (box_553)

private theorem box_555 : Fills 2 16 23 1 176 0 15 :=
  @Fills.splitC 2 16 11 12 0 1 88 88 0 0 15 (box_269) (box_369.swap13)

private theorem box_556 : Fills 6 4 4 0 6 3 12 :=
  check_sound (decodeTree 8 63 140394222812123136753599193792950753689701665126284764438102332105064420374907127006494421654560195090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_557 : Fills 6 4 4 1 6 2 10 :=
  check_sound (decodeTree 8 63 9647817528406496394906306361273116873588804552103364798418292523282894886676025872126461213262406281074735456850).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_558 : Fills 6 8 4 1 12 2 22 :=
  @Fills.splitB 6 4 4 4 0 1 6 6 2 12 10 (box_556) (box_557)

private theorem box_559 : Fills 6 8 10 2 35 2 21 :=
  @Fills.splitC 6 8 4 6 1 1 12 23 2 0 21 (box_558) (box_303.swap13)

private theorem box_560 : Fills 12 8 10 4 33 4 42 :=
  @Fills.splitA 6 6 8 10 2 2 33 2 2 21 21 (box_559) (box_559)

private theorem box_561 : Fills 12 16 10 8 66 0 84 :=
  @Fills.splitB 12 8 8 10 4 4 33 33 0 42 42 (box_560) (box_560)

private theorem box_562 : Fills 6 4 11 1 20 1 11 :=
  @Fills.splitC 6 4 5 6 0 1 10 10 0 1 11 (box_90.swap13) (box_77)

private theorem box_563 : Fills 12 4 11 2 19 2 22 :=
  @Fills.splitA 6 6 4 11 1 1 19 1 1 11 11 (box_562) (box_562)

private theorem box_564 : Fills 6 3 5 0 10 0 6 :=
  check_sound (decodeTree 8 63 515226891980922822111321459290004733162923472323283825306781741767239725972968373756768282).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_565 : Fills 6 3 5 0 5 0 12 :=
  check_sound (decodeTree 8 63 260605165614680950109266168078406402439952263180937753911522048441396857416386087112826906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_566 : Fills 6 6 5 0 15 0 18 :=
  @Fills.splitB 6 3 3 5 0 0 10 5 0 6 12 (box_564) (box_565)

private theorem box_567 : Fills 6 6 6 0 18 0 18 :=
  @Fills.splitC 6 6 3 3 0 0 9 9 0 0 18 (box_130) (box_130)

private theorem box_568 : Fills 6 6 11 0 33 0 18 :=
  @Fills.splitC 6 6 5 6 0 0 15 18 0 0 18 (box_566) (box_567)

private theorem box_569 : Fills 6 6 6 0 18 2 16 :=
  check_sound (decodeTree 16 63 361573090006821991069650292859029258070170757695031327948317095427882453345609139751267523032553737058623071434436671150076289943261627446813886902388090015111357963089935967936643145065579379437342185354886679023664074804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_570 : Fills 6 6 11 1 32 3 15 :=
  @Fills.splitC 6 6 5 6 1 0 14 18 1 2 15 (box_243.swap13) (box_569)

private theorem box_571 : Fills 12 6 11 1 32 3 33 :=
  @Fills.splitA 6 6 6 11 0 1 32 0 3 18 15 (box_568) (box_570)

private theorem box_572 : Fills 12 12 11 2 64 2 66 :=
  @Fills.splitB 12 6 6 11 1 1 32 32 2 33 33 (box_571) (box_571)

private theorem box_573 : Fills 12 16 11 4 83 0 88 :=
  @Fills.splitB 12 4 12 11 2 2 19 64 0 22 66 (box_563) (box_572)

private theorem box_574 : Fills 12 16 21 12 149 0 80 :=
  @Fills.splitC 12 16 10 11 8 4 66 83 0 0 80 (box_561) (box_573)

private theorem box_575 : Fills 23 16 21 22 139 0 155 :=
  @Fills.splitA 11 12 16 21 10 12 139 0 0 75 80 (box_316.swap13) (box_574)

private theorem box_576 : Fills 23 16 23 23 154 0 154 :=
  @Fills.splitC 23 16 2 21 1 22 15 139 0 0 154 (box_555.swap13) (box_575)

private theorem box_577 : Fills 25 16 23 24 153 0 169 :=
  @Fills.splitA 2 23 16 23 1 23 153 0 0 15 154 (box_555) (box_576)

private theorem box_578 : Fills 25 16 25 25 168 0 168 :=
  @Fills.splitC 25 16 2 23 1 24 15 153 0 0 168 (box_554) (box_577)

private theorem box_579 : Fills 25 16 27 26 183 0 167 :=
  @Fills.splitC 25 16 2 25 1 25 15 168 0 0 167 (box_554) (box_578)

private theorem box_580 : Fills 25 16 29 27 198 0 166 :=
  @Fills.splitC 25 16 2 27 1 26 15 183 0 0 166 (box_554) (box_579)

private theorem box_581 : Fills 25 16 31 28 213 0 165 :=
  @Fills.splitC 25 16 2 29 1 27 15 198 0 0 165 (box_554) (box_580)

private theorem box_582 : Fills 25 16 33 29 228 0 164 :=
  @Fills.splitC 25 16 2 31 1 28 15 213 0 0 164 (box_554) (box_581)

private theorem box_583 : Fills 25 16 35 30 243 0 163 :=
  @Fills.splitC 25 16 2 33 1 29 15 228 0 0 163 (box_554) (box_582)

private theorem box_584 : Fills 25 16 68 59 471 0 134 :=
  @Fills.splitC 25 16 33 35 29 30 228 243 0 0 134 (box_582) (box_583)

private theorem box_585 : Fills 26 16 2 1 15 0 200 :=
  @Fills.splitA 13 13 16 2 0 1 15 0 0 104 96 (box_202) (box_553)

private theorem box_586 : Fills 2 16 24 1 184 0 15 :=
  @Fills.splitC 2 16 12 12 0 1 96 88 0 0 15 (box_550.swap13) (box_369.swap13)

private theorem box_587 : Fills 24 16 22 23 146 0 162 :=
  @Fills.splitA 2 22 16 22 1 22 146 0 0 15 147 (box_270) (box_319)

private theorem box_588 : Fills 24 16 24 24 161 0 161 :=
  @Fills.splitC 24 16 2 22 1 23 15 146 0 0 161 (box_586.swap13) (box_587)

private theorem box_589 : Fills 26 16 24 25 160 0 176 :=
  @Fills.splitA 2 24 16 24 1 24 160 0 0 15 161 (box_586) (box_588)

private theorem box_590 : Fills 26 16 26 26 175 0 175 :=
  @Fills.splitC 26 16 2 24 1 25 15 160 0 0 175 (box_585) (box_589)

private theorem box_591 : Fills 26 16 28 27 190 0 174 :=
  @Fills.splitC 26 16 2 26 1 26 15 175 0 0 174 (box_585) (box_590)

private theorem box_592 : Fills 26 16 30 28 205 0 173 :=
  @Fills.splitC 26 16 2 28 1 27 15 190 0 0 173 (box_585) (box_591)

private theorem box_593 : Fills 26 16 32 29 220 0 172 :=
  @Fills.splitC 26 16 2 30 1 28 15 205 0 0 172 (box_585) (box_592)

private theorem box_594 : Fills 26 16 34 30 235 0 171 :=
  @Fills.splitC 26 16 2 32 1 29 15 220 0 0 171 (box_585) (box_593)

private theorem box_595 : Fills 4 16 2 1 12 0 30 :=
  check_sound (decodeTree 32 63 180935456844063516240173992647118102827027812449904867923668597931825689309779124663130685344049192856885495641457999465442365939190928531219763172896499762135109315712526212837933331385761254884381337484400314794429841667).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_596 : Fills 4 2 14 1 13 0 3 :=
  check_sound (decodeTree 8 63 399364507018303153388156253955919950487775209741491576518272653894801442237092215070287366825620829935984860227107708192966243561872043052764732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_597 : Fills 2 14 14 0 98 0 14 :=
  @Fills.splitC 2 14 7 7 0 0 49 49 0 0 14 (box_51) (box_51)

private theorem box_598 : Fills 2 14 2 0 15 0 13 :=
  check_sound (decodeTree 16 63 91789867579106983175979183984617506090106912883).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_599 : Fills 2 4 12 0 22 1 4 :=
  check_sound (decodeTree 16 63 3616705133216904143796965900853431145737482243214247570398029060109495347641325863819298316991843411878592600715465221533724411213797337212949606528236213135056996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_600 : Fills 2 10 6 0 28 1 9 :=
  check_sound (decodeTree 16 63 4151546398867890446414633474820957803565328981446546506500926005120291729444552640636492594035520440319615256356819967616997867616640346253629959175654735177287751100337408755146819).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_601 : Fills 2 10 6 0 33 0 9 :=
  check_sound (decodeTree 16 63 430097747985830610071212080141908680148585952311890771226940829905230015158386867591385403275998930941572309934344296304211943839261806214567633713705119827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_602 : Fills 2 10 12 0 61 1 9 :=
  @Fills.splitC 2 10 6 6 0 0 28 33 1 0 9 (box_600) (box_601)

private theorem box_603 : Fills 2 14 12 0 83 1 13 :=
  @Fills.splitB 2 4 10 12 0 0 22 61 1 4 9 (box_599) (box_602)

private theorem box_604 : Fills 2 14 14 0 98 1 13 :=
  @Fills.splitC 2 14 2 12 0 0 15 83 0 1 13 (box_598) (box_603)

private theorem box_605 : Fills 4 14 14 0 98 1 27 :=
  @Fills.splitA 2 2 14 14 0 0 98 0 1 14 13 (box_597) (box_604)

private theorem box_606 : Fills 4 16 14 1 111 0 30 :=
  @Fills.splitB 4 2 14 14 1 0 13 98 0 3 27 (box_596) (box_605)

private theorem box_607 : Fills 4 16 16 2 123 0 29 :=
  @Fills.splitC 4 16 2 14 1 1 12 111 0 0 29 (box_595) (box_606)

private theorem box_608 : Fills 24 16 16 12 113 0 174 :=
  @Fills.splitA 12 12 16 16 6 6 113 0 0 87 87 (box_177.swap13) (box_177.swap13)

private theorem box_609 : Fills 28 16 16 14 111 0 203 :=
  @Fills.splitA 4 24 16 16 2 12 111 0 0 29 174 (box_607) (box_608)

private theorem box_610 : Fills 5 16 9 2 68 0 36 :=
  @Fills.splitB 5 8 8 9 1 1 34 34 0 18 18 (box_457) (box_457)

private theorem box_611 : Fills 5 16 18 4 136 0 34 :=
  @Fills.splitC 5 16 9 9 2 2 68 68 0 0 34 (box_610) (box_610)

private theorem box_612 : Fills 2 7 6 0 21 0 7 :=
  check_sound (decodeTree 16 63 34342668608898331106793560830264699584398302841650831592239101416412917481065138897703104856428595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_613 : Fills 2 7 8 0 28 0 7 :=
  check_sound (decodeTree 16 63 45649234014067232479452218925253403665050255427997175799877169919266162595745058227786197601802386705303422517238157158122807519928388).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_614 : Fills 2 7 14 0 49 0 7 :=
  @Fills.splitC 2 7 6 8 0 0 21 28 0 0 7 (box_612) (box_613)

private theorem box_615 : Fills 3 7 2 0 8 0 9 :=
  check_sound (decodeTree 8 63 23103572876404899477677468771489057524328817691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_616 : Fills 3 7 8 0 25 3 9 :=
  check_sound (decodeTree 8 63 11489943637497420644834111393098872507396676344684845647279572242434341878114729256099448063021981176031857115783745029223336912095244).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_617 : Fills 3 7 10 0 33 3 9 :=
  @Fills.splitC 3 7 2 8 0 0 8 25 0 3 9 (box_615) (box_616)

private theorem box_618 : Fills 3 7 12 0 41 3 9 :=
  @Fills.splitC 3 7 2 10 0 0 8 33 0 3 9 (box_615) (box_617)

private theorem box_619 : Fills 3 7 14 0 49 3 9 :=
  @Fills.splitC 3 7 2 12 0 0 8 41 0 3 9 (box_615) (box_618)

private theorem box_620 : Fills 5 7 14 0 49 3 16 :=
  @Fills.splitA 2 3 7 14 0 0 49 0 3 7 9 (box_614) (box_619)

private theorem box_621 : Fills 6 3 6 0 9 0 9 :=
  check_sound (decodeTree 8 63 26135229512423771856095691689906064648111636).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_622 : Fills 6 7 6 0 21 0 21 :=
  @Fills.splitB 6 3 4 6 0 0 9 12 0 9 12 (box_621) (box_397)

private theorem box_623 : Fills 6 7 4 0 14 0 21 :=
  check_sound (decodeTree 16 63 80655291392737959177960374350773903702729409641580566545670622810168926101947531557912029049782805990474804974895956195638110708203623366853729154601387519310734297373045727535856000478163294295751494557747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_624 : Fills 6 7 8 0 28 0 21 :=
  @Fills.splitC 6 7 4 4 0 0 14 14 0 0 21 (box_623) (box_623)

private theorem box_625 : Fills 6 7 14 0 49 0 21 :=
  @Fills.splitC 6 7 6 8 0 0 21 28 0 0 21 (box_622) (box_624)

private theorem box_626 : Fills 11 7 14 0 49 3 37 :=
  @Fills.splitA 5 6 7 14 0 0 49 3 0 16 21 (box_620) (box_625)

private theorem box_627 : Fills 5 2 7 2 5 0 3 :=
  check_sound (decodeTree 8 63 994129812340343635873031209065589501040837999987049371909025012164473714792896988252).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_628 : Fills 5 2 14 3 11 0 2 :=
  @Fills.splitC 5 2 7 7 2 1 5 6 0 0 2 (box_627) (box_39)

private theorem box_629 : Fills 5 9 14 3 60 0 18 :=
  @Fills.splitB 5 2 7 14 3 0 11 49 0 2 16 (box_628) (box_620)

private theorem box_630 : Fills 6 5 6 0 15 0 15 :=
  check_sound (decodeTree 8 63 893192182709675905615545510025565161224844295941886506166377213828289075256055792573365439043092149397162413646068993602774487320873597995540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_631 : Fills 6 9 6 0 27 0 27 :=
  @Fills.splitB 6 4 5 6 0 0 12 15 0 12 15 (box_397) (box_630)

private theorem box_632 : Fills 6 9 8 0 36 0 27 :=
  @Fills.splitB 6 4 5 8 0 0 16 20 0 12 15 (box_183.swap13) (box_138.swap13)

private theorem box_633 : Fills 6 9 14 0 63 0 27 :=
  @Fills.splitC 6 9 6 8 0 0 27 36 0 0 27 (box_631) (box_632)

private theorem box_634 : Fills 11 9 14 3 60 0 45 :=
  @Fills.splitA 5 6 9 14 3 0 60 0 0 18 27 (box_629) (box_633)

private theorem box_635 : Fills 11 16 14 3 109 0 82 :=
  @Fills.splitB 11 7 9 14 0 3 49 60 0 37 45 (box_626) (box_634)

private theorem box_636 : Fills 11 16 16 5 121 0 80 :=
  @Fills.splitC 11 16 2 14 2 3 12 109 0 0 80 (box_295.swap13) (box_635)

private theorem box_637 : Fills 11 16 18 7 133 0 78 :=
  @Fills.splitC 11 16 2 16 2 5 12 121 0 0 78 (box_295.swap13) (box_636)

private theorem box_638 : Fills 6 8 9 3 33 0 19 :=
  @Fills.splitC 6 8 3 6 1 2 11 22 0 0 19 (box_296.swap13) (box_78.swap13)

private theorem box_639 : Fills 6 8 4 0 16 0 24 :=
  @Fills.splitB 6 4 4 4 0 0 8 8 0 12 12 (box_167.swap13) (box_167.swap13)

private theorem box_640 : Fills 6 8 9 0 36 0 24 :=
  @Fills.splitC 6 8 4 5 0 0 16 20 0 0 24 (box_639) (box_91.swap13)

private theorem box_641 : Fills 12 8 9 3 33 0 43 :=
  @Fills.splitA 6 6 8 9 3 0 33 0 0 19 24 (box_638) (box_640)

private theorem box_642 : Fills 4 8 4 0 14 1 16 :=
  check_sound (decodeTree 16 63 4563832981003187023583881510247168240116955633716976600661728986249197902311177726398211028289427518493432310802418729068295512968288363423652390197100189644743275445048574790073006601705910339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_643 : Fills 4 8 9 0 34 1 16 :=
  @Fills.splitC 4 8 4 5 0 0 14 20 1 0 16 (box_642) (box_81.swap13)

private theorem box_644 : Fills 8 8 4 0 15 1 32 :=
  @Fills.splitC 8 8 2 2 0 0 8 7 0 1 32 (box_120) (box_9)

private theorem box_645 : Fills 8 8 9 0 34 2 32 :=
  @Fills.splitC 8 8 4 5 0 0 15 19 1 1 32 (box_644) (box_121)

private theorem box_646 : Fills 12 8 9 0 34 3 48 :=
  @Fills.splitA 4 8 8 9 0 0 34 1 2 16 32 (box_643) (box_645)

private theorem box_647 : Fills 12 16 9 3 67 0 91 :=
  @Fills.splitB 12 8 8 9 3 0 33 34 0 43 48 (box_641) (box_646)

private theorem box_648 : Fills 12 16 18 6 134 0 88 :=
  @Fills.splitC 12 16 9 9 3 3 67 67 0 0 88 (box_647) (box_647)

private theorem box_649 : Fills 23 16 18 13 127 0 166 :=
  @Fills.splitA 11 12 16 18 7 6 127 0 0 78 88 (box_637) (box_648)

private theorem box_650 : Fills 28 16 18 17 123 0 200 :=
  @Fills.splitA 5 23 16 18 4 13 123 0 0 34 166 (box_611) (box_649)

private theorem box_651 : Fills 28 16 34 31 234 0 186 :=
  @Fills.splitC 28 16 16 18 14 17 111 123 0 0 186 (box_609) (box_650)

private theorem box_652 : Fills 54 16 34 61 204 0 357 :=
  @Fills.splitA 26 28 16 34 30 31 204 0 0 171 186 (box_594) (box_651)

private theorem box_653 : Fills 54 16 68 122 408 0 296 :=
  @Fills.splitC 54 16 34 34 61 61 204 204 0 0 296 (box_652) (box_652)

private theorem box_654 : Fills 14 8 2 0 8 0 56 :=
  @Fills.splitA 7 7 8 2 0 0 8 0 0 28 28 (box_50.swap13) (box_50.swap13)

private theorem box_655 : Fills 14 16 2 0 16 0 112 :=
  @Fills.splitB 14 8 8 2 0 0 8 8 0 56 56 (box_654) (box_654)

private theorem box_656 : Fills 28 16 2 1 15 0 216 :=
  @Fills.splitA 14 14 16 2 0 1 15 0 0 112 104 (box_655) (box_206)

private theorem box_657 : Fills 55 16 2 2 14 0 424 :=
  @Fills.splitA 27 28 16 2 1 1 14 0 0 208 216 (box_207) (box_656)

private theorem box_658 : Fills 27 16 27 27 182 0 182 :=
  @Fills.splitC 27 16 2 25 1 26 15 167 0 0 182 (box_207) (box_579.swap13)

private theorem box_659 : Fills 27 16 54 54 364 0 155 :=
  @Fills.splitC 27 16 27 27 27 27 182 182 0 0 155 (box_658) (box_658)

private theorem box_660 : Fills 13 8 8 3 27 3 47 :=
  @Fills.splitA 6 7 8 8 2 1 27 1 2 21 26 (box_425) (box_133.swap13)

private theorem box_661 : Fills 13 16 8 6 54 0 94 :=
  @Fills.splitB 13 8 8 8 3 3 27 27 0 47 47 (box_660) (box_660)

private theorem box_662 : Fills 7 4 4 1 5 2 14 :=
  check_sound (decodeTree 8 63 84568723854525768286060415793538908824089845699638022279971574176453099464021469584290925048318199699732995551140885713498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_663 : Fills 7 4 4 1 9 2 7 :=
  check_sound (decodeTree 8 63 167200719953306843152810083429058580375459810056887964894146748784410692800586884225251602213388367095894024786977458102874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_664 : Fills 7 8 4 2 14 1 21 :=
  @Fills.splitB 7 4 4 4 1 1 5 9 1 14 7 (box_662) (box_663)

private theorem box_665 : Fills 13 8 4 2 14 1 45 :=
  @Fills.splitA 6 7 8 4 0 2 14 0 1 24 21 (box_639) (box_664)

private theorem box_666 : Fills 6 4 4 0 6 1 14 :=
  check_sound (decodeTree 8 63 3792192731752207479099557491275697856298313766934253955377365213026726569463826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_667 : Fills 6 8 4 0 14 1 25 :=
  @Fills.splitB 6 4 4 4 0 0 6 8 1 14 11 (box_666) (box_75.swap13)

private theorem box_668 : Fills 13 8 4 1 13 2 52 :=
  @Fills.splitA 6 7 8 4 0 1 13 1 1 25 27 (box_667) (box_499.swap13)

private theorem box_669 : Fills 13 16 4 3 27 0 97 :=
  @Fills.splitB 13 8 8 4 2 1 14 13 0 45 52 (box_665) (box_668)

private theorem box_670 : Fills 6 4 7 0 14 0 12 :=
  @Fills.splitC 6 4 3 4 0 0 6 8 0 0 12 (box_401) (box_167.swap13)

private theorem box_671 : Fills 6 8 7 0 28 0 24 :=
  @Fills.splitB 6 4 4 7 0 0 14 14 0 12 12 (box_670) (box_670)

private theorem box_672 : Fills 13 8 7 1 27 1 49 :=
  @Fills.splitA 6 7 8 7 0 1 27 0 1 24 25 (box_671) (box_496)

private theorem box_673 : Fills 13 8 14 2 54 2 48 :=
  @Fills.splitC 13 8 7 7 1 1 27 27 1 1 48 (box_672) (box_672)

private theorem box_674 : Fills 13 16 14 4 108 0 96 :=
  @Fills.splitB 13 8 8 14 2 2 54 54 0 48 48 (box_673) (box_673)

private theorem box_675 : Fills 13 16 18 7 135 0 93 :=
  @Fills.splitC 13 16 4 14 3 4 27 108 0 0 93 (box_669) (box_674)

private theorem box_676 : Fills 13 16 26 13 189 0 87 :=
  @Fills.splitC 13 16 8 18 6 7 54 135 0 0 87 (box_661) (box_675)

private theorem box_677 : Fills 7 6 6 0 18 0 21 :=
  @Fills.splitA 3 4 6 6 0 0 18 0 0 9 12 (box_130.swap13) (box_12)

private theorem box_678 : Fills 7 6 3 0 9 0 21 :=
  check_sound (decodeTree 16 63 2031079189446001931887222982683788551248303117881120935776364958188682068616920522238292169273561652437211895684960991433038839030647620677984961422756331330454326439416188960818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_679 : Fills 7 6 7 2 17 1 19 :=
  @Fills.splitC 7 6 3 4 0 2 9 8 0 1 19 (box_678) (box_152.swap13)

private theorem box_680 : Fills 7 6 13 2 35 1 19 :=
  @Fills.splitC 7 6 6 7 0 2 18 17 0 1 19 (box_677) (box_679)

private theorem box_681 : Fills 8 6 6 0 18 0 24 :=
  @Fills.splitA 4 4 6 6 0 0 18 0 0 12 12 (box_12) (box_12)

private theorem box_682 : Fills 3 6 7 0 19 1 9 :=
  check_sound (decodeTree 8 63 2433090205763809000965285486656359398406302048962518271627932854864520478724500612271153272332150628152389770780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_683 : Fills 5 6 4 1 9 1 14 :=
  check_sound (decodeTree 8 63 1926867435408371628260087599146386722123807288844270254881833285066800749859138587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_684 : Fills 5 6 7 1 18 1 14 :=
  @Fills.splitC 5 6 3 4 0 1 9 9 0 1 14 (box_41) (box_683)

private theorem box_685 : Fills 8 6 7 1 18 2 23 :=
  @Fills.splitA 3 5 6 7 0 1 18 1 1 9 14 (box_682) (box_684)

private theorem box_686 : Fills 8 6 13 1 36 2 23 :=
  @Fills.splitC 8 6 6 7 0 1 18 18 0 2 23 (box_681) (box_685)

private theorem box_687 : Fills 15 6 13 3 34 3 42 :=
  @Fills.splitA 7 8 6 13 2 1 34 1 2 19 23 (box_680) (box_686)

private theorem box_688 : Fills 7 5 3 0 5 2 20 :=
  check_sound (decodeTree 8 63 432623100365457334261687643837126430688310710034781266678438007788050).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_689 : Fills 7 5 3 2 7 0 10 :=
  check_sound (decodeTree 8 63 535300526410385985155168333856595670043242193119403675132031350040435062123094762047562328948826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_690 : Fills 7 10 3 2 12 0 30 :=
  @Fills.splitB 7 5 5 3 0 2 5 7 0 20 10 (box_688) (box_689)

private theorem box_691 : Fills 3 5 10 0 25 3 6 :=
  check_sound (decodeTree 16 63 45294536390515025597326726211334175607596572252401637756615848580595182273042860843636903846609047960907545489330205096034805155207786743737585728358003585787280447337608980412916365543657319870188182211779845975162724436).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_692 : Fills 7 5 10 0 25 3 16 :=
  @Fills.splitA 3 4 5 10 0 0 25 3 0 6 10 (box_691) (box_143)

private theorem box_693 : Fills 7 10 10 0 50 3 32 :=
  @Fills.splitB 7 5 5 10 0 0 25 25 3 16 16 (box_692) (box_692)

private theorem box_694 : Fills 7 10 13 2 62 3 30 :=
  @Fills.splitC 7 10 3 10 2 0 12 50 0 3 30 (box_690) (box_693)

private theorem box_695 : Fills 8 10 6 0 30 0 40 :=
  @Fills.splitB 8 5 5 6 0 0 15 15 0 20 20 (box_138) (box_138)

private theorem box_696 : Fills 8 2 7 1 6 0 7 :=
  check_sound (decodeTree 8 63 399364507018303153388156253955919950487775209741491576518272653894801442237092215070287366825620829935984860227107708192966243561872043052777506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_697 : Fills 8 8 7 0 27 1 32 :=
  @Fills.splitC 8 8 3 4 0 0 12 15 0 1 32 (box_123) (box_644)

private theorem box_698 : Fills 8 10 7 1 33 0 39 :=
  @Fills.splitB 8 2 8 7 1 0 6 27 0 7 32 (box_696) (box_697)

private theorem box_699 : Fills 8 10 13 1 63 0 39 :=
  @Fills.splitC 8 10 6 7 0 1 30 33 0 0 39 (box_695) (box_698)

private theorem box_700 : Fills 15 10 13 3 61 3 69 :=
  @Fills.splitA 7 8 10 13 2 1 61 3 0 30 39 (box_694) (box_699)

private theorem box_701 : Fills 15 16 13 6 95 0 111 :=
  @Fills.splitB 15 6 10 13 3 3 34 61 0 42 69 (box_687) (box_700)

private theorem box_702 : Fills 15 16 26 12 190 0 105 :=
  @Fills.splitC 15 16 13 13 6 6 95 95 0 0 105 (box_701) (box_701)

private theorem box_703 : Fills 28 16 26 25 177 0 192 :=
  @Fills.splitA 13 15 16 26 13 12 177 0 0 87 105 (box_676) (box_702)

private theorem box_704 : Fills 14 8 7 2 25 2 52 :=
  @Fills.splitA 6 8 8 7 1 1 25 0 2 23 29 (box_132) (box_133)

private theorem box_705 : Fills 14 8 14 4 50 4 50 :=
  @Fills.splitC 14 8 7 7 2 2 25 25 2 2 50 (box_704) (box_704)

private theorem box_706 : Fills 14 16 14 8 100 0 100 :=
  @Fills.splitB 14 8 8 14 4 4 50 50 0 50 50 (box_705) (box_705)

private theorem box_707 : Fills 8 2 7 0 6 4 8 :=
  check_sound (decodeTree 8 63 3130895791045468721108161123245620795571049181723297508324368690343387799959025527285754483810206484367495477514776416750553419192359486076372002).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_708 : Fills 14 2 7 0 6 7 14 :=
  @Fills.splitA 6 8 2 7 0 0 6 3 4 6 8 (box_407) (box_707)

private theorem box_709 : Fills 7 2 7 0 7 0 7 :=
  check_sound (decodeTree 8 63 84568723852118508125092744899580828011170870792891458456199259342124517090115317795716824956380131863507564341335266493980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_710 : Fills 14 2 7 0 7 0 14 :=
  @Fills.splitA 7 7 2 7 0 0 7 0 0 7 7 (box_709) (box_709)

private theorem box_711 : Fills 14 2 14 0 13 7 14 :=
  @Fills.splitC 14 2 7 7 0 0 6 7 7 0 14 (box_708) (box_710)

private theorem box_712 : Fills 4 6 6 1 16 1 10 :=
  check_sound (decodeTree 8 63 947215713877417661883296587855423937186492454588782959427122799377102919185766469273823028646667123292946243931610619542637965597458593062094453954080616366015366404628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_713 : Fills 8 6 6 2 15 2 20 :=
  @Fills.splitA 4 4 6 6 1 1 15 1 1 10 10 (box_712) (box_712)

private theorem box_714 : Fills 14 6 6 2 15 3 38 :=
  @Fills.splitA 6 8 6 6 0 2 15 1 2 18 20 (box_302) (box_713)

private theorem box_715 : Fills 14 8 6 3 19 2 52 :=
  @Fills.splitA 7 7 8 6 2 1 19 1 1 25 27 (box_410.swap13) (box_297)

private theorem box_716 : Fills 14 14 6 5 34 0 90 :=
  @Fills.splitB 14 6 8 6 2 3 15 19 0 38 52 (box_714) (box_715)

private theorem box_717 : Fills 7 6 8 0 24 0 21 :=
  @Fills.splitC 7 6 4 4 0 0 12 12 0 0 21 (box_151.swap13) (box_151.swap13)

private theorem box_718 : Fills 3 6 4 0 12 0 9 :=
  check_sound (decodeTree 8 63 7497538055481313452554978723392257036806838286855197166531958177137288507189275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_719 : Fills 4 6 4 1 11 0 10 :=
  check_sound (decodeTree 8 63 618087092992272548190377269211726794969274545537378730191878290642850258954064271685936965513860817984044871071315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_720 : Fills 7 6 4 1 11 0 19 :=
  @Fills.splitA 3 4 6 4 0 1 11 0 0 9 10 (box_718) (box_719)

private theorem box_721 : Fills 7 6 8 2 22 0 18 :=
  @Fills.splitC 7 6 4 4 1 1 11 11 0 0 18 (box_720) (box_720)

private theorem box_722 : Fills 14 6 8 2 22 0 39 :=
  @Fills.splitA 7 7 6 8 0 2 22 0 0 21 18 (box_717) (box_721)

private theorem box_723 : Fills 14 8 8 0 32 2 54 :=
  @Fills.splitA 7 7 8 8 0 0 32 1 1 27 27 (box_697.swap13) (box_697.swap13)

private theorem box_724 : Fills 14 14 8 2 54 0 93 :=
  @Fills.splitB 14 6 8 8 2 0 22 32 0 39 54 (box_722) (box_723)

private theorem box_725 : Fills 14 14 14 7 88 0 88 :=
  @Fills.splitC 14 14 6 8 5 2 34 54 0 0 88 (box_716) (box_724)

private theorem box_726 : Fills 14 16 14 7 101 0 102 :=
  @Fills.splitB 14 2 14 14 0 7 13 88 0 14 88 (box_711) (box_725)

private theorem box_727 : Fills 28 16 14 15 93 0 202 :=
  @Fills.splitA 14 14 16 14 8 7 93 0 0 100 102 (box_706) (box_726)

private theorem box_728 : Fills 28 16 28 30 186 0 187 :=
  @Fills.splitC 28 16 14 14 15 15 93 93 0 0 187 (box_727) (box_727)

private theorem box_729 : Fills 28 16 54 55 363 0 162 :=
  @Fills.splitC 28 16 26 28 25 30 177 186 0 0 162 (box_703) (box_728)

private theorem box_730 : Fills 55 16 54 109 309 0 317 :=
  @Fills.splitA 27 28 16 54 54 55 309 0 0 155 162 (box_659) (box_729)

private theorem box_731 : Fills 55 16 56 111 323 0 315 :=
  @Fills.splitC 55 16 2 54 2 109 14 309 0 0 315 (box_657) (box_730)

private theorem box_732 : Fills 55 16 58 113 337 0 313 :=
  @Fills.splitC 55 16 2 56 2 111 14 323 0 0 313 (box_657) (box_731)

private theorem box_733 : Fills 55 16 60 115 351 0 311 :=
  @Fills.splitC 55 16 2 58 2 113 14 337 0 0 311 (box_657) (box_732)

private theorem box_734 : Fills 55 16 62 117 365 0 309 :=
  @Fills.splitC 55 16 2 60 2 115 14 351 0 0 309 (box_657) (box_733)

private theorem box_735 : Fills 55 16 64 119 379 0 307 :=
  @Fills.splitC 55 16 2 62 2 117 14 365 0 0 307 (box_657) (box_734)

private theorem box_736 : Fills 55 16 66 121 393 0 305 :=
  @Fills.splitC 55 16 2 64 2 119 14 379 0 0 305 (box_657) (box_735)

private theorem box_737 : Fills 55 16 68 123 407 0 303 :=
  @Fills.splitC 55 16 2 66 2 121 14 393 0 0 303 (box_657) (box_736)

private theorem box_738 : Fills 109 16 68 245 285 0 599 :=
  @Fills.splitA 54 55 16 68 122 123 285 0 0 296 303 (box_653) (box_737)

private theorem box_739 : Fills 134 16 68 304 226 0 733 :=
  @Fills.splitA 25 109 16 68 59 245 226 0 0 134 599 (box_584) (box_738)

private theorem box_740 : Fills 136 16 68 306 224 0 747 :=
  @Fills.splitA 2 134 16 68 2 304 224 0 0 14 733 (box_548) (box_739)

private theorem box_741 : Fills 8 2 5 2 3 0 6 :=
  check_sound (decodeTree 8 63 17908183623231987280432020074983814992477267458760632249787739501473893789838779285210721297847955554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_742 : Fills 4 6 5 0 16 1 10 :=
  check_sound (decodeTree 8 63 140325821195324223692516448627497035912134634136872618282798749107180527798229056720049025673851670036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_743 : Fills 8 6 5 0 16 2 20 :=
  @Fills.splitA 4 4 6 5 0 0 16 1 1 10 10 (box_742) (box_742)

private theorem box_744 : Fills 8 8 5 2 19 0 26 :=
  @Fills.splitB 8 2 6 5 2 0 3 16 0 6 20 (box_741) (box_743)

private theorem box_745 : Fills 8 16 5 2 37 0 58 :=
  @Fills.splitB 8 8 8 5 0 2 18 19 0 32 26 (box_453.swap13) (box_744)

private theorem box_746 : Fills 5 5 5 0 10 1 14 :=
  check_sound (decodeTree 8 63 2385346085926576937651212788656908850793561976385494820945832164444777601896955245634295446206509501228146706).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_747 : Fills 9 5 5 0 10 1 26 :=
  @Fills.splitA 4 5 5 5 0 0 10 0 1 12 14 (box_20) (box_746)

private theorem box_748 : Fills 9 4 2 0 4 0 18 :=
  check_sound (decodeTree 16 63 162178811460720183604534068227816197867038823262663116818667436866390220463741728172702589109892548333813358176251674690).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_749 : Fills 9 5 2 0 6 0 18 :=
  check_sound (decodeTree 16 63 25635799098546381772555955863865153036583212606183756457435521545810086695471090661763772593821605200641354445768808768132569771627192853167311683650).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_750 : Fills 9 9 2 0 10 0 36 :=
  @Fills.splitB 9 4 5 2 0 0 4 6 0 18 18 (box_748) (box_749)

private theorem box_751 : Fills 9 9 1 0 5 0 36 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_752 : Fills 9 9 2 0 9 1 36 :=
  check_sound (decodeTree 32 63 9076308201697620473891291222833257141589081741546794961312242935430100710315340777042102456585187952794934863891267738596483855097171559141716915520587543041106917379171921023702522913964146862173123157107300627879244822468095772100466406559850850643751627224242402343367901053059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_753 : Fills 9 9 3 0 14 1 36 :=
  @Fills.splitC 9 9 1 2 0 0 5 9 0 1 36 (box_751) (box_752)

private theorem box_754 : Fills 9 9 5 0 24 1 36 :=
  @Fills.splitC 9 9 2 3 0 0 10 14 0 1 36 (box_750) (box_753)

private theorem box_755 : Fills 9 11 5 1 28 0 44 :=
  @Fills.splitB 9 2 9 5 1 0 4 24 0 8 36 (box_60.swap13) (box_754)

private theorem box_756 : Fills 9 16 5 1 38 0 70 :=
  @Fills.splitB 9 5 11 5 0 1 10 28 0 26 44 (box_747) (box_755)

private theorem box_757 : Fills 17 16 5 3 36 0 128 :=
  @Fills.splitA 8 9 16 5 2 1 36 0 0 58 70 (box_745) (box_756)

private theorem box_758 : Fills 34 16 5 6 33 0 256 :=
  @Fills.splitA 17 17 16 5 3 3 33 0 0 128 128 (box_757) (box_757)

private theorem box_759 : Fills 8 8 8 0 30 4 30 :=
  @Fills.splitC 8 8 4 4 0 0 15 15 2 2 30 (box_127) (box_127)

private theorem box_760 : Fills 8 8 15 1 57 5 29 :=
  @Fills.splitC 8 8 7 8 1 0 27 30 1 4 29 (box_500) (box_759)

private theorem box_761 : Fills 8 8 15 5 54 1 25 :=
  @Fills.splitC 8 8 7 8 1 4 27 27 1 0 25 (box_500) (box_248.swap13)

private theorem box_762 : Fills 8 16 15 6 111 0 54 :=
  @Fills.splitB 8 8 8 15 1 5 57 54 0 29 25 (box_760) (box_761)

private theorem box_763 : Fills 9 2 7 1 6 0 8 :=
  check_sound (decodeTree 8 63 7194522996499342087334535184828439580169010243468950797022239362996848568641035175452388979778133724925016171116631485750559380360441926102533634149345450147874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_764 : Fills 4 2 8 1 7 0 3 :=
  check_sound (decodeTree 8 63 3792192731644262200162139597778166010749767731994512786641317474700027643955236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_765 : Fills 5 2 8 1 7 0 4 :=
  check_sound (decodeTree 8 63 17908650609655490858089820512894249865026395105146911487213079791659476172137318078388484024543283236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_766 : Fills 9 2 8 2 6 0 7 :=
  @Fills.splitA 4 5 2 8 1 1 6 0 0 3 4 (box_764) (box_765)

private theorem box_767 : Fills 9 2 15 3 12 0 6 :=
  @Fills.splitC 9 2 7 8 1 2 6 6 0 0 6 (box_763) (box_766)

private theorem box_768 : Fills 9 14 5 0 34 1 62 :=
  @Fills.splitB 9 5 9 5 0 0 10 24 1 26 36 (box_747) (box_754)

private theorem box_769 : Fills 9 14 15 0 102 3 62 :=
  @Fills.splitC 9 14 5 10 0 0 34 68 1 2 62 (box_768) (box_64.swap13)

private theorem box_770 : Fills 9 16 15 3 114 0 68 :=
  @Fills.splitB 9 2 14 15 3 0 12 102 0 6 62 (box_767) (box_769)

private theorem box_771 : Fills 17 16 15 9 108 0 122 :=
  @Fills.splitA 8 9 16 15 6 3 108 0 0 54 68 (box_762) (box_770)

private theorem box_772 : Fills 17 16 30 18 216 0 113 :=
  @Fills.splitC 17 16 15 15 9 9 108 108 0 0 113 (box_771) (box_771)

private theorem box_773 : Fills 34 16 30 36 198 0 226 :=
  @Fills.splitA 17 17 16 30 18 18 198 0 0 113 113 (box_772) (box_772)

private theorem box_774 : Fills 34 16 35 42 231 0 220 :=
  @Fills.splitC 34 16 5 30 6 36 33 198 0 0 220 (box_758) (box_773)

private theorem box_775 : Fills 2 8 8 0 28 0 9 :=
  check_sound (decodeTree 16 63 3616704931118202065670662743261767405549243538246648299334695694754156894327768640009082113045420153708785543632894152257211535302937354786145105799516072969297988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_776 : Fills 4 8 8 0 28 1 17 :=
  @Fills.splitA 2 2 8 8 0 0 28 0 1 9 8 (box_775) (box_224)

private theorem box_777 : Fills 6 8 8 0 28 1 26 :=
  @Fills.splitA 2 4 8 8 0 0 28 0 1 9 17 (box_775) (box_776)

private theorem box_778 : Fills 12 8 8 0 28 2 52 :=
  @Fills.splitA 6 6 8 8 0 0 28 1 1 26 26 (box_777) (box_777)

private theorem box_779 : Fills 6 4 4 0 10 0 9 :=
  check_sound (decodeTree 8 63 6851190426462705663876547712083971033907470151698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_780 : Fills 6 8 4 0 18 0 21 :=
  @Fills.splitB 6 4 4 4 0 0 8 10 0 12 9 (box_167.swap13) (box_779)

private theorem box_781 : Fills 6 2 4 1 3 0 5 :=
  check_sound (decodeTree 8 63 803051667118078027002626178356248620970345765861088440346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_782 : Fills 6 6 4 0 13 1 15 :=
  check_sound (decodeTree 8 63 61379704505335675623191342364120795602601143865489927256468561826062312768574143094064393827465080124355958514021651213105742497137647527080182795574292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_783 : Fills 6 8 4 1 16 0 20 :=
  @Fills.splitB 6 2 6 4 1 0 3 13 0 5 15 (box_781) (box_782)

private theorem box_784 : Fills 6 8 8 1 34 0 20 :=
  @Fills.splitC 6 8 4 4 0 1 18 16 0 0 20 (box_780) (box_783)

private theorem box_785 : Fills 12 8 8 2 33 0 40 :=
  @Fills.splitA 6 6 8 8 1 1 33 0 0 20 20 (box_784) (box_784)

private theorem box_786 : Fills 12 16 8 2 61 0 92 :=
  @Fills.splitB 12 8 8 8 0 2 28 33 0 52 40 (box_778) (box_785)

private theorem box_787 : Fills 12 16 17 5 128 0 89 :=
  @Fills.splitC 12 16 8 9 2 3 61 67 0 0 89 (box_786) (box_647)

private theorem box_788 : Fills 23 16 17 11 122 0 168 :=
  @Fills.splitA 11 12 16 17 6 5 122 0 0 79 89 (box_314.swap13) (box_787)

private theorem box_789 : Fills 34 16 17 17 116 0 247 :=
  @Fills.splitA 11 23 16 17 6 11 116 0 0 79 168 (box_314.swap13) (box_788)

private theorem box_790 : Fills 7 14 4 0 26 1 49 :=
  @Fills.splitB 7 7 7 4 0 0 11 15 1 28 21 (box_481.swap13) (box_470.swap13)

private theorem box_791 : Fills 7 14 9 0 61 1 49 :=
  @Fills.splitC 7 14 4 5 0 0 26 35 1 0 49 (box_790) (box_48.swap13)

private theorem box_792 : Fills 7 16 9 1 69 0 55 :=
  @Fills.splitB 7 2 14 9 1 0 8 61 0 6 49 (box_763.swap13) (box_791)

private theorem box_793 : Fills 17 16 9 5 65 0 127 :=
  @Fills.splitA 7 10 16 9 1 4 65 0 0 55 72 (box_792) (box_459)

private theorem box_794 : Fills 17 16 18 10 130 0 122 :=
  @Fills.splitC 17 16 9 9 5 5 65 65 0 0 122 (box_793) (box_793)

private theorem box_795 : Fills 34 16 18 20 120 0 244 :=
  @Fills.splitA 17 17 16 18 10 10 120 0 0 122 122 (box_794) (box_794)

private theorem box_796 : Fills 34 16 35 37 236 0 227 :=
  @Fills.splitC 34 16 17 18 17 20 116 120 0 0 227 (box_789) (box_795)

private theorem box_797 : Fills 68 16 35 79 194 0 447 :=
  @Fills.splitA 34 34 16 35 42 37 194 0 0 220 227 (box_774) (box_796)

private theorem box_798 : Fills 68 16 70 158 388 0 368 :=
  @Fills.splitC 68 16 35 35 79 79 194 194 0 0 368 (box_797) (box_797)

private theorem box_799 : Fills 8 4 7 0 14 0 16 :=
  @Fills.splitA 4 4 4 7 0 0 14 0 0 8 8 (box_229) (box_229)

private theorem box_800 : Fills 8 8 7 0 28 0 32 :=
  @Fills.splitB 8 4 4 7 0 0 14 14 0 16 16 (box_799) (box_799)

private theorem box_801 : Fills 16 8 7 1 27 1 61 :=
  @Fills.splitA 8 8 8 7 0 1 27 0 1 32 29 (box_800) (box_500)

private theorem box_802 : Fills 16 16 7 2 54 0 122 :=
  @Fills.splitB 16 8 8 7 1 1 27 27 0 61 61 (box_801) (box_801)

private theorem box_803 : Fills 5 7 4 1 14 0 14 :=
  check_sound (decodeTree 8 63 13756943684039185223959359544927977505079966568447607618956962820319302727924332018139865534644829564052468321129413972147678438278863799732342906982345819731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_804 : Fills 5 2 5 1 4 0 4 :=
  check_sound (decodeTree 8 63 803051667128302880585477490531739258843987939385452069908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_805 : Fills 5 7 5 1 18 0 14 :=
  @Fills.splitB 5 2 5 5 1 0 4 14 0 4 10 (box_804) (box_746.swap13)

private theorem box_806 : Fills 5 7 9 2 32 0 13 :=
  @Fills.splitC 5 7 4 5 1 1 14 18 0 0 13 (box_803) (box_805)

private theorem box_807 : Fills 6 7 4 0 16 0 18 :=
  check_sound (decodeTree 16 63 2522853237115166466229092116152342577758652905763263966039654489449900806849592514726996329608013477585707059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_808 : Fills 6 7 5 1 17 1 17 :=
  check_sound (decodeTree 16 63 272025643646907032941811174765060439141606074421432162979112654686413579180031174413886318389802366312112114556678652260801620244350341075209609564235885275490301707686556007445950398500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_809 : Fills 6 7 9 1 33 1 17 :=
  @Fills.splitC 6 7 4 5 0 1 16 17 0 1 17 (box_807) (box_808)

private theorem box_810 : Fills 11 7 9 3 31 1 30 :=
  @Fills.splitA 5 6 7 9 2 1 31 0 1 13 17 (box_806) (box_809)

private theorem box_811 : Fills 16 7 9 5 29 1 43 :=
  @Fills.splitA 5 11 7 9 2 3 29 0 1 13 30 (box_806) (box_810)

private theorem box_812 : Fills 7 9 2 0 7 1 34 :=
  check_sound (decodeTree 32 63 5704175872845682688978641243497668164778092005662049719188923017596353902064901489616133271097240501373498326423391418394170397543002267579796488426179620019621249518508277270795753321353281355629484451907727787098243).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_813 : Fills 7 2 7 1 6 0 6 :=
  check_sound (decodeTree 8 63 84568723852118508125092744899580828011170870792891458456199259342124517090115317795716824956380131863507564341335266493980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_814 : Fills 7 7 7 0 21 1 27 :=
  @Fills.splitA 3 4 7 7 0 0 21 0 1 12 15 (box_465) (box_470)

private theorem box_815 : Fills 7 9 7 1 27 0 33 :=
  @Fills.splitB 7 2 7 7 1 0 6 21 0 6 27 (box_813) (box_814)

private theorem box_816 : Fills 7 9 9 1 34 1 33 :=
  @Fills.splitC 7 9 2 7 0 1 7 27 1 0 33 (box_812) (box_815)

private theorem box_817 : Fills 9 3 3 0 3 1 17 :=
  check_sound (decodeTree 16 63 140531026006489800530618004428449034142763033041646683752839183669596857908094122598215959728789913666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_818 : Fills 9 6 3 0 9 1 25 :=
  check_sound (decodeTree 16 63 1284565662753401195564819165407309593684364852143798228117275414079599182190386067552261064774527829443147585361569732695524755386649635271359625634482668305576938768567742669325062687135830003750268397420610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_819 : Fills 9 9 3 0 12 1 42 :=
  @Fills.splitB 9 3 6 3 0 0 3 9 1 17 25 (box_817) (box_818)

private theorem box_820 : Fills 9 3 6 0 9 3 12 :=
  check_sound (decodeTree 8 63 7251419881451431998065196378827196562721312182829315494255591664607071723554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_821 : Fills 3 6 6 0 14 2 9 :=
  check_sound (decodeTree 8 63 6295494745916709229019730567905441493360054996058673880604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_822 : Fills 6 6 2 0 5 0 21 :=
  check_sound (decodeTree 16 63 1897983833801681841319886181918218227449630700096479549338904686244929587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_823 : Fills 6 6 4 0 9 1 21 :=
  check_sound (decodeTree 16 63 1254673542002000975136903708577418056671614409979835556851179867485185044451611022411561597956356331960930730838673961665890263201476445199004287255378869265473174303616753559124845773589547401252).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_824 : Fills 6 6 6 0 14 1 21 :=
  @Fills.splitC 6 6 2 4 0 0 5 9 0 1 21 (box_822) (box_823)

private theorem box_825 : Fills 9 6 6 0 14 3 30 :=
  @Fills.splitA 3 6 6 6 0 0 14 2 1 9 21 (box_821) (box_824)

private theorem box_826 : Fills 9 9 6 0 23 3 42 :=
  @Fills.splitB 9 3 6 6 0 0 9 14 3 12 30 (box_820) (box_825)

private theorem box_827 : Fills 9 9 9 0 35 4 42 :=
  @Fills.splitC 9 9 3 6 0 0 12 23 1 3 42 (box_819) (box_826)

private theorem box_828 : Fills 16 9 9 1 34 5 75 :=
  @Fills.splitA 7 9 9 9 1 0 34 1 4 33 42 (box_816) (box_827)

private theorem box_829 : Fills 16 16 9 6 63 0 118 :=
  @Fills.splitB 16 7 9 9 5 1 29 34 0 43 75 (box_811) (box_828)

private theorem box_830 : Fills 16 16 16 8 117 0 116 :=
  @Fills.splitC 16 16 7 9 2 6 54 63 0 0 116 (box_802) (box_829)

private theorem box_831 : Fills 32 16 16 16 109 0 232 :=
  @Fills.splitA 16 16 16 16 8 8 109 0 0 116 116 (box_830) (box_830)

private theorem box_832 : Fills 64 16 16 32 93 0 464 :=
  @Fills.splitA 32 32 16 16 16 16 93 0 0 232 232 (box_831) (box_831)

private theorem box_833 : Fills 68 16 16 34 91 0 493 :=
  @Fills.splitA 4 64 16 16 2 32 91 0 0 29 464 (box_607) (box_832)

private theorem box_834 : Fills 4 8 12 0 44 2 16 :=
  @Fills.splitC 4 8 6 6 0 0 22 22 1 1 16 (box_76) (box_76)

private theorem box_835 : Fills 4 8 6 1 23 0 14 :=
  @Fills.splitB 4 2 6 6 1 0 5 18 0 3 11 (box_781.swap13) (box_13)

private theorem box_836 : Fills 4 8 12 2 46 0 13 :=
  @Fills.splitC 4 8 6 6 1 1 23 23 0 0 13 (box_835) (box_835)

private theorem box_837 : Fills 4 16 12 2 90 0 29 :=
  @Fills.splitB 4 8 8 12 0 2 44 46 0 16 13 (box_834) (box_836)

private theorem box_838 : Fills 4 16 26 3 201 0 28 :=
  @Fills.splitC 4 16 12 14 2 1 90 111 0 0 28 (box_837) (box_606)

private theorem box_839 : Fills 4 4 7 2 11 0 6 :=
  check_sound (decodeTree 8 63 399364506973585555515181526968659699771020744166053471091483524678600892877597137553665578245683096665724032696187620322437708529226495287725084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_840 : Fills 4 8 7 2 23 0 14 :=
  @Fills.splitB 4 4 4 7 0 2 12 11 0 8 6 (box_227) (box_839)

private theorem box_841 : Fills 4 8 14 2 49 1 14 :=
  @Fills.splitC 4 8 7 7 0 2 26 23 1 0 14 (box_495.swap13) (box_840)

private theorem box_842 : Fills 4 8 14 1 53 2 14 :=
  @Fills.splitC 4 8 6 8 1 0 23 30 0 2 14 (box_835) (box_127.swap13)

private theorem box_843 : Fills 4 16 14 3 102 0 28 :=
  @Fills.splitB 4 8 8 14 2 1 49 53 0 14 14 (box_841) (box_842)

private theorem box_844 : Fills 4 16 28 4 213 0 27 :=
  @Fills.splitC 4 16 14 14 1 3 111 102 0 0 27 (box_606) (box_843)

private theorem box_845 : Fills 4 16 54 7 414 0 24 :=
  @Fills.splitC 4 16 26 28 3 4 201 213 0 0 24 (box_838) (box_844)

private theorem box_846 : Fills 16 8 3 0 11 2 64 :=
  @Fills.splitA 8 8 8 3 0 0 11 1 1 32 32 (box_94) (box_94)

private theorem box_847 : Fills 8 3 3 0 3 1 15 :=
  check_sound (decodeTree 16 63 8376301881159760600773613786397322134502138222668307267386019680892447632271970053856158023746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_848 : Fills 8 5 3 1 8 0 14 :=
  check_sound (decodeTree 16 63 16213497145734254225653261294736070205408512961221554282412655290763532720854331632256233173429578991447139035670586577961214615724949546357298070842530440476594356286465706033218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_849 : Fills 8 8 3 1 11 0 29 :=
  @Fills.splitB 8 3 5 3 0 1 3 8 0 15 14 (box_847) (box_848)

private theorem box_850 : Fills 16 8 3 2 10 0 58 :=
  @Fills.splitA 8 8 8 3 1 1 10 0 0 29 29 (box_849) (box_849)

private theorem box_851 : Fills 16 16 3 2 21 0 122 :=
  @Fills.splitB 16 8 8 3 0 2 11 10 0 64 58 (box_846) (box_850)

private theorem box_852 : Fills 32 16 3 4 19 0 244 :=
  @Fills.splitA 16 16 16 3 2 2 19 0 0 122 122 (box_851) (box_851)

private theorem box_853 : Fills 32 16 32 32 218 0 216 :=
  @Fills.splitC 32 16 16 16 16 16 109 109 0 0 216 (box_831) (box_831)

private theorem box_854 : Fills 32 16 48 48 327 0 200 :=
  @Fills.splitC 32 16 16 32 16 32 109 218 0 0 200 (box_831) (box_853)

private theorem box_855 : Fills 32 16 51 52 346 0 196 :=
  @Fills.splitC 32 16 3 48 4 48 19 327 0 0 196 (box_852) (box_854)

private theorem box_856 : Fills 32 16 54 56 365 0 192 :=
  @Fills.splitC 32 16 3 51 4 52 19 346 0 0 192 (box_852) (box_855)

private theorem box_857 : Fills 64 16 54 112 309 0 384 :=
  @Fills.splitA 32 32 16 54 56 56 309 0 0 192 192 (box_856) (box_856)

private theorem box_858 : Fills 68 16 54 119 302 0 408 :=
  @Fills.splitA 4 64 16 54 7 112 302 0 0 24 384 (box_845) (box_857)

private theorem box_859 : Fills 68 16 70 153 393 0 374 :=
  @Fills.splitC 68 16 16 54 34 119 91 302 0 0 374 (box_833) (box_858)

private theorem box_860 : Fills 136 16 70 311 235 0 742 :=
  @Fills.splitA 68 68 16 70 158 153 235 0 0 368 374 (box_798) (box_859)

private theorem box_861 : Fills 136 16 138 617 459 0 436 :=
  @Fills.splitC 136 16 68 70 306 311 224 235 0 0 436 (box_740) (box_860)

private theorem box_862 : Fills 136 16 172 770 571 0 283 :=
  @Fills.splitC 136 16 34 138 153 617 112 459 0 0 283 (box_547) (box_861)

private theorem box_863 : Fills 190 16 172 1077 264 0 394 :=
  @Fills.splitA 54 136 16 172 307 770 264 0 0 111 283 (box_362) (box_862)

private theorem box_864 : Fills 190 16 196 1229 299 0 242 :=
  @Fills.splitC 190 16 24 172 152 1077 35 264 0 0 242 (box_199) (box_863)

private theorem box_865 : Fills 7 2 8 0 8 0 7 :=
  check_sound (decodeTree 8 63 399364507018303153388156253955919950487775225043702701883505344777348701323329515011019983452308225576455451241595770111941045214921907153733668).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_866 : Fills 14 2 8 1 7 0 13 :=
  @Fills.splitA 7 7 2 8 0 1 7 0 0 7 6 (box_865) (box_696.swap13)

private theorem box_867 : Fills 14 2 15 1 14 0 13 :=
  @Fills.splitC 14 2 7 8 0 1 7 7 0 0 13 (box_710) (box_866)

private theorem box_868 : Fills 7 6 7 0 21 0 21 :=
  @Fills.splitC 7 6 3 4 0 0 9 12 0 0 21 (box_678) (box_151.swap13)

private theorem box_869 : Fills 14 6 7 0 21 0 42 :=
  @Fills.splitA 7 7 6 7 0 0 21 0 0 21 21 (box_868) (box_868)

private theorem box_870 : Fills 7 4 3 0 6 0 14 :=
  check_sound (decodeTree 8 63 17908183623231987280432020074983821027778991284901119828602350169495636276155165540150378684576555034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_871 : Fills 7 4 7 0 14 0 14 :=
  @Fills.splitC 7 4 3 4 0 0 6 8 0 0 14 (box_870) (box_229.swap13)

private theorem box_872 : Fills 7 8 7 0 28 0 28 :=
  @Fills.splitB 7 4 4 7 0 0 14 14 0 14 14 (box_871) (box_871)

private theorem box_873 : Fills 14 8 7 0 28 0 56 :=
  @Fills.splitA 7 7 8 7 0 0 28 0 0 28 28 (box_872) (box_872)

private theorem box_874 : Fills 14 14 7 0 49 0 98 :=
  @Fills.splitB 14 6 8 7 0 0 21 28 0 42 56 (box_869) (box_873)

private theorem box_875 : Fills 4 7 4 0 14 0 14 :=
  check_sound (decodeTree 8 63 17908123852498746820152455384466557188229137466467163775075649900175069533170451290292159568964906011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_876 : Fills 8 7 4 0 14 0 28 :=
  @Fills.splitA 4 4 7 4 0 0 14 0 0 14 14 (box_875) (box_875)

private theorem box_877 : Fills 14 7 4 0 14 0 49 :=
  @Fills.splitA 6 8 7 4 0 0 14 0 0 21 28 (box_623) (box_876)

private theorem box_878 : Fills 14 14 4 0 28 0 98 :=
  @Fills.splitB 14 7 7 4 0 0 14 14 0 49 49 (box_877) (box_877)

private theorem box_879 : Fills 14 14 8 0 55 1 98 :=
  @Fills.splitC 14 14 4 4 0 0 28 27 0 1 98 (box_878) (box_605.swap13)

private theorem box_880 : Fills 14 14 15 0 104 1 98 :=
  @Fills.splitC 14 14 7 8 0 0 49 55 0 1 98 (box_874) (box_879)

private theorem box_881 : Fills 14 16 15 1 118 0 111 :=
  @Fills.splitB 14 2 14 15 1 0 14 104 0 13 98 (box_867) (box_880)

private theorem box_882 : Fills 28 16 15 2 117 0 222 :=
  @Fills.splitA 14 14 16 15 1 1 117 0 0 111 111 (box_881) (box_881)

private theorem box_883 : Fills 42 16 15 3 116 0 333 :=
  @Fills.splitA 14 28 16 15 1 2 116 0 0 111 222 (box_881) (box_882)

private theorem box_884 : Fills 84 16 15 6 113 0 666 :=
  @Fills.splitA 42 42 16 15 3 3 113 0 0 333 333 (box_883) (box_883)

private theorem box_885 : Fills 95 16 15 10 109 0 747 :=
  @Fills.splitA 11 84 16 15 4 6 109 0 0 81 666 (box_313.swap13) (box_884)

private theorem box_886 : Fills 190 16 15 20 99 0 1494 :=
  @Fills.splitA 95 95 16 15 10 10 99 0 0 747 747 (box_885) (box_885)

private theorem box_887 : Fills 10 8 10 0 40 0 40 :=
  @Fills.splitC 10 8 5 5 0 0 20 20 0 0 40 (box_74) (box_74)

private theorem box_888 : Fills 10 16 10 0 80 0 80 :=
  @Fills.splitB 10 8 8 10 0 0 40 40 0 40 40 (box_887) (box_887)

private theorem box_889 : Fills 11 8 10 0 40 0 44 :=
  @Fills.splitA 5 6 8 10 0 0 40 0 0 20 24 (box_74.swap13) (box_92.swap13)

private theorem box_890 : Fills 11 16 10 0 80 0 88 :=
  @Fills.splitB 11 8 8 10 0 0 40 40 0 44 44 (box_889) (box_889)

private theorem box_891 : Fills 21 16 10 0 80 0 168 :=
  @Fills.splitA 10 11 16 10 0 0 80 0 0 80 88 (box_888) (box_890)

private theorem box_892 : Fills 7 2 11 1 10 0 6 :=
  @Fills.splitC 7 2 5 6 0 1 5 5 0 0 6 (box_38.swap13) (box_129.swap13)

private theorem box_893 : Fills 7 14 6 0 42 0 49 :=
  @Fills.splitB 7 6 8 6 0 0 18 24 0 21 28 (box_677) (box_671.swap13)

private theorem box_894 : Fills 7 14 11 0 75 1 49 :=
  @Fills.splitC 7 14 5 6 0 0 33 42 1 0 49 (box_57.swap13) (box_893)

private theorem box_895 : Fills 7 16 11 1 85 0 55 :=
  @Fills.splitB 7 2 14 11 1 0 10 75 0 6 49 (box_892) (box_894)

private theorem box_896 : Fills 8 4 5 0 10 0 16 :=
  @Fills.splitA 4 4 4 5 0 0 10 0 0 8 8 (box_45.swap13) (box_45.swap13)

private theorem box_897 : Fills 8 8 5 0 20 0 32 :=
  @Fills.splitB 8 4 4 5 0 0 10 10 0 16 16 (box_896) (box_896)

private theorem box_898 : Fills 8 8 11 0 43 1 32 :=
  @Fills.splitC 8 8 5 6 0 0 20 23 0 1 32 (box_897) (box_124)

private theorem box_899 : Fills 14 8 11 1 42 1 55 :=
  @Fills.splitA 6 8 8 11 1 0 42 0 1 23 32 (box_304) (box_898)

private theorem box_900 : Fills 14 16 11 2 84 0 110 :=
  @Fills.splitB 14 8 8 11 1 1 42 42 0 55 55 (box_899) (box_899)

private theorem box_901 : Fills 21 16 11 3 83 0 165 :=
  @Fills.splitA 7 14 16 11 1 2 83 0 0 55 110 (box_895) (box_900)

private theorem box_902 : Fills 21 16 21 3 163 0 165 :=
  @Fills.splitC 21 16 10 11 0 3 80 83 0 0 165 (box_891) (box_901)

private theorem box_903 : Fills 10 8 7 0 28 0 40 :=
  @Fills.splitA 5 5 8 7 0 0 28 0 0 20 20 (box_47) (box_47)

private theorem box_904 : Fills 10 16 7 0 56 0 80 :=
  @Fills.splitB 10 8 8 7 0 0 28 28 0 40 40 (box_903) (box_903)

private theorem box_905 : Fills 21 16 7 1 55 0 165 :=
  @Fills.splitA 10 11 16 7 0 1 55 0 0 80 85 (box_904) (box_895.swap13)

private theorem box_906 : Fills 7 8 14 1 53 1 27 :=
  @Fills.splitC 7 8 7 7 0 1 28 25 0 1 27 (box_872) (box_496.swap13)

private theorem box_907 : Fills 7 8 14 1 55 1 26 :=
  @Fills.splitC 7 8 6 8 1 0 23 32 0 1 26 (box_132.swap13) (box_697.swap13)

private theorem box_908 : Fills 7 16 14 2 108 0 53 :=
  @Fills.splitB 7 8 8 14 1 1 53 55 0 27 26 (box_906) (box_907)

private theorem box_909 : Fills 14 6 6 0 18 1 41 :=
  @Fills.splitA 7 7 6 6 0 0 18 0 1 21 20 (box_677) (box_131.swap13)

private theorem box_910 : Fills 14 6 14 2 40 1 39 :=
  @Fills.splitC 14 6 6 8 0 2 18 22 1 0 39 (box_909) (box_722)

private theorem box_911 : Fills 7 10 7 0 35 0 35 :=
  @Fills.splitB 7 4 6 7 0 0 14 21 0 14 21 (box_871) (box_868)

private theorem box_912 : Fills 14 10 7 0 35 0 70 :=
  @Fills.splitA 7 7 10 7 0 0 35 0 0 35 35 (box_911) (box_911)

private theorem box_913 : Fills 4 10 7 1 32 0 19 :=
  @Fills.splitB 4 4 6 7 0 1 13 19 0 8 11 (box_494.swap13) (box_720.swap13)

private theorem box_914 : Fills 5 10 3 0 13 1 25 :=
  check_sound (decodeTree 16 63 661218071568188064249393858604707779699462187239308912886992623812149791320749595043126734279499736912860254166766037454931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_915 : Fills 5 10 4 0 20 0 25 :=
  @Fills.splitB 5 5 5 4 0 0 8 12 0 15 10 (box_23.swap13) (box_20.swap13)

private theorem box_916 : Fills 5 10 7 0 33 1 25 :=
  @Fills.splitC 5 10 3 4 0 0 13 20 1 0 25 (box_914) (box_915)

private theorem box_917 : Fills 10 10 7 0 33 2 50 :=
  @Fills.splitA 5 5 10 7 0 0 33 1 1 25 25 (box_916) (box_916)

private theorem box_918 : Fills 14 10 7 1 32 2 69 :=
  @Fills.splitA 4 10 10 7 1 0 32 0 2 19 50 (box_913) (box_917)

private theorem box_919 : Fills 14 10 14 1 67 2 69 :=
  @Fills.splitC 14 10 7 7 0 1 35 32 0 2 69 (box_912) (box_918)

private theorem box_920 : Fills 14 16 14 3 107 0 108 :=
  @Fills.splitB 14 6 10 14 2 1 40 67 0 39 69 (box_910) (box_919)

private theorem box_921 : Fills 21 16 14 5 105 0 161 :=
  @Fills.splitA 7 14 16 14 2 3 105 0 0 53 108 (box_908) (box_920)

private theorem box_922 : Fills 21 16 21 6 160 0 160 :=
  @Fills.splitC 21 16 7 14 1 5 55 105 0 0 160 (box_905) (box_921)

private theorem box_923 : Fills 42 16 21 9 157 0 325 :=
  @Fills.splitA 21 21 16 21 3 6 157 0 0 165 160 (box_902) (box_922)

private theorem box_924 : Fills 63 16 21 12 154 0 490 :=
  @Fills.splitA 21 42 16 21 3 9 154 0 0 165 325 (box_902) (box_923)

private theorem box_925 : Fills 15 8 7 0 28 0 60 :=
  @Fills.splitA 7 8 8 7 0 0 28 0 0 28 32 (box_872) (box_800)

private theorem box_926 : Fills 15 16 7 0 56 0 120 :=
  @Fills.splitB 15 8 8 7 0 0 28 28 0 60 60 (box_925) (box_925)

private theorem box_927 : Fills 16 8 7 0 28 0 64 :=
  @Fills.splitA 8 8 8 7 0 0 28 0 0 32 32 (box_800) (box_800)

private theorem box_928 : Fills 16 16 7 0 56 0 128 :=
  @Fills.splitB 16 8 8 7 0 0 28 28 0 64 64 (box_927) (box_927)

private theorem box_929 : Fills 31 16 7 0 56 0 248 :=
  @Fills.splitA 15 16 16 7 0 0 56 0 0 120 128 (box_926) (box_928)

private theorem box_930 : Fills 16 2 7 1 6 0 15 :=
  @Fills.splitA 8 8 2 7 0 1 6 0 0 8 7 (box_865.swap13) (box_696)

private theorem box_931 : Fills 8 14 7 0 49 0 56 :=
  @Fills.splitB 8 6 8 7 0 0 21 28 0 24 32 (box_717.swap13) (box_800)

private theorem box_932 : Fills 4 14 7 0 49 0 28 :=
  @Fills.splitB 4 6 8 7 0 0 21 28 0 12 16 (box_151) (box_497)

private theorem box_933 : Fills 8 14 7 0 49 1 54 :=
  @Fills.splitA 4 4 14 7 0 0 49 0 1 28 26 (box_932) (box_790.swap13)

private theorem box_934 : Fills 16 14 7 0 49 1 110 :=
  @Fills.splitA 8 8 14 7 0 0 49 0 1 56 54 (box_931) (box_933)

private theorem box_935 : Fills 16 16 7 1 55 0 125 :=
  @Fills.splitB 16 2 14 7 1 0 6 49 0 15 110 (box_930) (box_934)

private theorem box_936 : Fills 32 16 7 1 55 0 253 :=
  @Fills.splitA 16 16 16 7 0 1 55 0 0 128 125 (box_928) (box_935)

private theorem box_937 : Fills 63 16 7 1 55 0 501 :=
  @Fills.splitA 31 32 16 7 0 1 55 0 0 248 253 (box_929) (box_936)

private theorem box_938 : Fills 7 2 6 0 6 0 7 :=
  check_sound (decodeTree 8 63 17908183623231987280432020074983821027778991284901119463427647543556682333507778825533459023744872474).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_939 : Fills 7 2 12 1 11 0 6 :=
  @Fills.splitC 7 2 6 6 0 1 6 5 0 0 6 (box_938) (box_129.swap13)

private theorem box_940 : Fills 7 14 3 0 21 0 49 :=
  @Fills.splitB 7 7 7 3 0 0 9 12 0 28 21 (box_474.swap13) (box_465.swap13)

private theorem box_941 : Fills 7 14 6 0 40 1 49 :=
  @Fills.splitC 7 14 3 3 0 0 19 21 1 0 49 (box_56.swap13) (box_940)

private theorem box_942 : Fills 7 14 12 0 82 1 49 :=
  @Fills.splitC 7 14 6 6 0 0 40 42 1 0 49 (box_941) (box_893)

private theorem box_943 : Fills 7 16 12 1 93 0 55 :=
  @Fills.splitB 7 2 14 12 1 0 11 82 0 6 49 (box_939) (box_942)

private theorem box_944 : Fills 6 8 12 1 46 0 23 :=
  @Fills.splitC 6 8 6 6 0 1 24 22 0 0 23 (box_398) (box_303)

private theorem box_945 : Fills 8 8 12 0 47 1 32 :=
  @Fills.splitC 8 8 6 6 0 0 24 23 0 1 32 (box_184) (box_124)

private theorem box_946 : Fills 14 8 12 1 46 1 55 :=
  @Fills.splitA 6 8 8 12 1 0 46 0 1 23 32 (box_944) (box_945)

private theorem box_947 : Fills 14 16 12 2 92 0 110 :=
  @Fills.splitB 14 8 8 12 1 1 46 46 0 55 55 (box_946) (box_946)

private theorem box_948 : Fills 21 16 12 3 91 0 165 :=
  @Fills.splitA 7 14 16 12 1 2 91 0 0 55 110 (box_943) (box_947)

private theorem box_949 : Fills 10 8 12 0 48 0 40 :=
  @Fills.splitC 10 8 6 6 0 0 24 24 0 0 40 (box_92) (box_92)

private theorem box_950 : Fills 10 16 12 0 96 0 80 :=
  @Fills.splitB 10 8 8 12 0 0 48 48 0 40 40 (box_949) (box_949)

private theorem box_951 : Fills 11 8 6 0 24 0 44 :=
  @Fills.splitA 5 6 8 6 0 0 24 0 0 20 24 (box_91) (box_398)

private theorem box_952 : Fills 11 8 12 0 48 0 44 :=
  @Fills.splitC 11 8 6 6 0 0 24 24 0 0 44 (box_951) (box_951)

private theorem box_953 : Fills 11 16 12 0 96 0 88 :=
  @Fills.splitB 11 8 8 12 0 0 48 48 0 44 44 (box_952) (box_952)

private theorem box_954 : Fills 21 16 12 0 96 0 168 :=
  @Fills.splitA 10 11 16 12 0 0 96 0 0 80 88 (box_950) (box_953)

private theorem box_955 : Fills 21 16 24 3 187 0 165 :=
  @Fills.splitC 21 16 12 12 3 0 91 96 0 0 165 (box_948) (box_954)

private theorem box_956 : Fills 7 2 13 1 12 0 6 :=
  @Fills.splitC 7 2 6 7 0 1 6 6 0 0 6 (box_938) (box_813)

private theorem box_957 : Fills 7 14 7 0 49 0 49 :=
  @Fills.splitB 7 6 8 7 0 0 21 28 0 21 28 (box_868) (box_872)

private theorem box_958 : Fills 7 14 13 0 89 1 49 :=
  @Fills.splitC 7 14 6 7 0 0 40 49 1 0 49 (box_941) (box_957)

private theorem box_959 : Fills 7 16 13 1 101 0 55 :=
  @Fills.splitB 7 2 14 13 1 0 12 89 0 6 49 (box_956) (box_958)

private theorem box_960 : Fills 6 8 13 1 50 0 23 :=
  @Fills.splitC 6 8 6 7 0 1 24 26 0 0 23 (box_398) (box_132)

private theorem box_961 : Fills 8 8 13 0 51 1 32 :=
  @Fills.splitC 8 8 6 7 0 0 24 27 0 1 32 (box_184) (box_697)

private theorem box_962 : Fills 14 8 13 1 50 1 55 :=
  @Fills.splitA 6 8 8 13 1 0 50 0 1 23 32 (box_960) (box_961)

private theorem box_963 : Fills 14 16 13 2 100 0 110 :=
  @Fills.splitB 14 8 8 13 1 1 50 50 0 55 55 (box_962) (box_962)

private theorem box_964 : Fills 21 16 13 3 99 0 165 :=
  @Fills.splitA 7 14 16 13 1 2 99 0 0 55 110 (box_959) (box_963)

private theorem box_965 : Fills 21 16 25 3 195 0 165 :=
  @Fills.splitC 21 16 12 13 0 3 96 99 0 0 165 (box_954) (box_964)

private theorem box_966 : Fills 21 16 49 6 382 0 162 :=
  @Fills.splitC 21 16 24 25 3 3 187 195 0 0 162 (box_955) (box_965)

private theorem box_967 : Fills 14 2 7 1 6 0 13 :=
  @Fills.splitA 7 7 2 7 0 1 6 0 0 7 6 (box_709) (box_813)

private theorem box_968 : Fills 14 7 3 0 9 0 56 :=
  @Fills.splitA 7 7 7 3 0 0 9 0 0 28 28 (box_474.swap13) (box_474.swap13)

private theorem box_969 : Fills 14 7 3 0 12 0 42 :=
  @Fills.splitA 7 7 7 3 0 0 12 0 0 21 21 (box_465.swap13) (box_465.swap13)

private theorem box_970 : Fills 14 14 3 0 21 0 98 :=
  @Fills.splitB 14 7 7 3 0 0 9 12 0 56 42 (box_968) (box_969)

private theorem box_971 : Fills 14 14 7 0 48 1 98 :=
  @Fills.splitC 14 14 3 4 0 0 21 27 0 1 98 (box_970) (box_605.swap13)

private theorem box_972 : Fills 14 16 7 1 54 0 111 :=
  @Fills.splitB 14 2 14 7 1 0 6 48 0 13 98 (box_967) (box_971)

private theorem box_973 : Fills 28 16 7 3 52 0 219 :=
  @Fills.splitA 14 14 16 7 2 1 52 0 0 108 111 (box_908.swap13) (box_972)

private theorem box_974 : Fills 42 16 7 4 51 0 330 :=
  @Fills.splitA 14 28 16 7 1 3 51 0 0 111 219 (box_972) (box_973)

private theorem box_975 : Fills 14 8 10 0 40 0 56 :=
  @Fills.splitA 7 7 8 10 0 0 40 0 0 28 28 (box_903.swap13) (box_903.swap13)

private theorem box_976 : Fills 14 16 10 0 80 0 112 :=
  @Fills.splitB 14 8 8 10 0 0 40 40 0 56 56 (box_975) (box_975)

private theorem box_977 : Fills 7 2 11 0 11 0 7 :=
  @Fills.splitC 7 2 5 6 0 0 5 6 0 0 7 (box_38.swap13) (box_938)

private theorem box_978 : Fills 14 2 11 1 10 0 13 :=
  @Fills.splitA 7 7 2 11 0 1 10 0 0 7 6 (box_977) (box_892)

private theorem box_979 : Fills 14 6 5 0 15 0 42 :=
  @Fills.splitA 7 7 6 5 0 0 15 0 0 21 21 (box_43.swap13) (box_43.swap13)

private theorem box_980 : Fills 14 8 5 0 20 0 56 :=
  @Fills.splitA 7 7 8 5 0 0 20 0 0 28 28 (box_47.swap13) (box_47.swap13)

private theorem box_981 : Fills 14 14 5 0 35 0 98 :=
  @Fills.splitB 14 6 8 5 0 0 15 20 0 42 56 (box_979) (box_980)

private theorem box_982 : Fills 14 14 1 0 7 0 98 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_983 : Fills 14 14 3 0 20 1 98 :=
  @Fills.splitC 14 14 1 2 0 0 7 13 0 1 98 (box_982) (box_604.swap13)

private theorem box_984 : Fills 14 14 6 0 41 1 98 :=
  @Fills.splitC 14 14 3 3 0 0 20 21 1 0 98 (box_983) (box_970)

private theorem box_985 : Fills 14 14 11 0 76 1 98 :=
  @Fills.splitC 14 14 5 6 0 0 35 41 0 1 98 (box_981) (box_984)

private theorem box_986 : Fills 14 16 11 1 86 0 111 :=
  @Fills.splitB 14 2 14 11 1 0 10 76 0 13 98 (box_978) (box_985)

private theorem box_987 : Fills 14 16 21 1 166 0 111 :=
  @Fills.splitC 14 16 10 11 0 1 80 86 0 0 111 (box_976) (box_986)

private theorem box_988 : Fills 7 14 7 0 49 1 47 :=
  @Fills.splitA 3 4 14 7 0 0 49 0 1 21 26 (box_940.swap13) (box_790.swap13)

private theorem box_989 : Fills 14 14 7 0 49 1 96 :=
  @Fills.splitA 7 7 14 7 0 0 49 0 1 49 47 (box_957) (box_988)

private theorem box_990 : Fills 14 16 7 1 55 0 109 :=
  @Fills.splitB 14 2 14 7 1 0 6 49 0 13 96 (box_967) (box_989)

private theorem box_991 : Fills 14 16 21 4 163 0 106 :=
  @Fills.splitC 14 16 7 14 1 3 55 108 0 0 106 (box_990) (box_920.swap13)

private theorem box_992 : Fills 28 16 21 5 162 0 217 :=
  @Fills.splitA 14 14 16 21 1 4 162 0 0 111 106 (box_987) (box_991)

private theorem box_993 : Fills 42 16 21 6 161 0 328 :=
  @Fills.splitA 14 28 16 21 1 5 161 0 0 111 217 (box_987) (box_992)

private theorem box_994 : Fills 42 16 42 15 318 0 319 :=
  @Fills.splitC 42 16 21 21 9 6 157 161 0 0 319 (box_923) (box_993)

private theorem box_995 : Fills 42 16 49 19 369 0 315 :=
  @Fills.splitC 42 16 7 42 4 15 51 318 0 0 315 (box_974) (box_994)

private theorem box_996 : Fills 63 16 49 25 363 0 477 :=
  @Fills.splitA 21 42 16 49 6 19 363 0 0 162 315 (box_966) (box_995)

private theorem box_997 : Fills 63 16 70 37 517 0 465 :=
  @Fills.splitC 63 16 21 49 12 25 154 363 0 0 465 (box_924) (box_996)

private theorem box_998 : Fills 63 16 77 38 572 0 464 :=
  @Fills.splitC 63 16 7 70 1 37 55 517 0 0 464 (box_937) (box_997)

private theorem box_999 : Fills 63 16 154 76 1144 0 426 :=
  @Fills.splitC 63 16 77 77 38 38 572 572 0 0 426 (box_998) (box_998)

private theorem box_1000 : Fills 63 16 175 88 1298 0 414 :=
  @Fills.splitC 63 16 21 154 12 76 154 1144 0 0 414 (box_924) (box_999)

private theorem box_1001 : Fills 7 2 12 0 12 0 7 :=
  @Fills.splitC 7 2 6 6 0 0 6 6 0 0 7 (box_938) (box_938)

private theorem box_1002 : Fills 14 2 12 1 11 0 13 :=
  @Fills.splitA 7 7 2 12 0 1 11 0 0 7 6 (box_1001) (box_939)

private theorem box_1003 : Fills 14 14 6 0 42 0 98 :=
  @Fills.splitB 14 7 7 6 0 0 21 21 0 49 49 (box_625.swap13) (box_625.swap13)

private theorem box_1004 : Fills 14 14 12 0 83 1 98 :=
  @Fills.splitC 14 14 6 6 0 0 42 41 0 1 98 (box_1003) (box_984)

private theorem box_1005 : Fills 14 16 12 1 94 0 111 :=
  @Fills.splitB 14 2 14 12 1 0 11 83 0 13 98 (box_1002) (box_1004)

private theorem box_1006 : Fills 14 16 24 2 188 0 110 :=
  @Fills.splitC 14 16 12 12 1 1 94 94 0 0 110 (box_1005) (box_1005)

private theorem box_1007 : Fills 16 8 12 0 47 2 64 :=
  @Fills.splitA 8 8 8 12 0 0 47 1 1 32 32 (box_945) (box_945)

private theorem box_1008 : Fills 8 8 12 0 48 0 32 :=
  @Fills.splitC 8 8 6 6 0 0 24 24 0 0 32 (box_184) (box_184)

private theorem box_1009 : Fills 16 8 12 2 46 0 61 :=
  @Fills.splitA 8 8 8 12 0 2 46 0 0 32 29 (box_1008) (box_190)

private theorem box_1010 : Fills 16 16 12 2 93 0 125 :=
  @Fills.splitB 16 8 8 12 0 2 47 46 0 64 61 (box_1007) (box_1009)

private theorem box_1011 : Fills 16 16 24 4 186 0 123 :=
  @Fills.splitC 16 16 12 12 2 2 93 93 0 0 123 (box_1010) (box_1010)

private theorem box_1012 : Fills 30 16 24 6 184 0 233 :=
  @Fills.splitA 14 16 16 24 2 4 184 0 0 110 123 (box_1006) (box_1011)

private theorem box_1013 : Fills 32 16 24 8 182 0 246 :=
  @Fills.splitA 16 16 16 24 4 4 182 0 0 123 123 (box_1011) (box_1011)

private theorem box_1014 : Fills 62 16 24 14 176 0 479 :=
  @Fills.splitA 30 32 16 24 6 8 176 0 0 233 246 (box_1012) (box_1013)

private theorem box_1015 : Fills 14 2 5 1 4 0 13 :=
  @Fills.splitA 7 7 2 5 0 1 4 0 0 7 6 (box_38.swap13) (box_39.swap13)

private theorem box_1016 : Fills 14 14 5 0 34 1 98 :=
  @Fills.splitC 14 14 2 3 0 0 14 20 0 1 98 (box_597.swap13) (box_983)

private theorem box_1017 : Fills 14 16 5 1 38 0 111 :=
  @Fills.splitB 14 2 14 5 1 0 4 34 0 13 98 (box_1015) (box_1016)

private theorem box_1018 : Fills 23 16 5 2 37 0 181 :=
  @Fills.splitA 9 14 16 5 1 1 37 0 0 70 111 (box_756) (box_1017)

private theorem box_1019 : Fills 9 2 7 0 7 0 9 :=
  check_sound (decodeTree 8 63 7194522996499342087334535184828439580169010243468950797022239362996848568641035175452388979778133724925016171116631485750559380360441926102533634149345450147874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1020 : Fills 9 2 14 1 13 0 8 :=
  @Fills.splitC 9 2 7 7 0 1 7 6 0 0 8 (box_1019) (box_763)

private theorem box_1021 : Fills 9 14 14 0 98 1 62 :=
  @Fills.splitA 4 5 14 14 0 0 98 0 1 28 34 (box_878.swap13) (box_1016.swap13)

private theorem box_1022 : Fills 9 16 14 1 111 0 70 :=
  @Fills.splitB 9 2 14 14 1 0 13 98 0 8 62 (box_1020) (box_1021)

private theorem box_1023 : Fills 9 16 19 2 149 0 69 :=
  @Fills.splitC 9 16 5 14 1 1 38 111 0 0 69 (box_756) (box_1022)

private theorem box_1024 : Fills 7 8 9 0 36 0 28 :=
  @Fills.splitC 7 8 4 5 0 0 16 20 0 0 28 (box_497.swap13) (box_47.swap13)

private theorem box_1025 : Fills 14 8 9 0 36 0 56 :=
  @Fills.splitA 7 7 8 9 0 0 36 0 0 28 28 (box_1024) (box_1024)

private theorem box_1026 : Fills 14 16 9 0 72 0 112 :=
  @Fills.splitB 14 8 8 9 0 0 36 36 0 56 56 (box_1025) (box_1025)

private theorem box_1027 : Fills 7 2 10 0 10 0 7 :=
  @Fills.splitC 7 2 5 5 0 0 5 5 0 0 7 (box_38.swap13) (box_38.swap13)

private theorem box_1028 : Fills 14 2 10 1 9 0 13 :=
  @Fills.splitA 7 7 2 10 0 1 9 0 0 7 6 (box_1027) (box_40.swap13)

private theorem box_1029 : Fills 14 14 10 0 69 1 98 :=
  @Fills.splitC 14 14 5 5 0 0 34 35 1 0 98 (box_1016) (box_981)

private theorem box_1030 : Fills 14 16 10 1 78 0 111 :=
  @Fills.splitB 14 2 14 10 1 0 9 69 0 13 98 (box_1028) (box_1029)

private theorem box_1031 : Fills 14 16 19 1 150 0 111 :=
  @Fills.splitC 14 16 9 10 0 1 72 78 0 0 111 (box_1026) (box_1030)

private theorem box_1032 : Fills 23 16 19 3 148 0 180 :=
  @Fills.splitA 9 14 16 19 2 1 148 0 0 69 111 (box_1023) (box_1031)

private theorem box_1033 : Fills 23 16 24 5 185 0 178 :=
  @Fills.splitC 23 16 5 19 2 3 37 148 0 0 178 (box_1018) (box_1032)

private theorem box_1034 : Fills 44 16 24 8 182 0 343 :=
  @Fills.splitA 21 23 16 24 3 5 182 0 0 165 178 (box_955) (box_1033)

private theorem box_1035 : Fills 65 16 24 11 179 0 508 :=
  @Fills.splitA 21 44 16 24 3 8 179 0 0 165 343 (box_955) (box_1034)

private theorem box_1036 : Fills 127 16 24 25 165 0 987 :=
  @Fills.splitA 62 65 16 24 14 11 165 0 0 479 508 (box_1014) (box_1035)

private theorem box_1037 : Fills 7 8 12 0 48 0 28 :=
  @Fills.splitC 7 8 6 6 0 0 24 24 0 0 28 (box_671.swap13) (box_671.swap13)

private theorem box_1038 : Fills 7 16 12 0 96 0 56 :=
  @Fills.splitB 7 8 8 12 0 0 48 48 0 28 28 (box_1037) (box_1037)

private theorem box_1039 : Fills 7 16 25 1 197 0 55 :=
  @Fills.splitC 7 16 12 13 0 1 96 101 0 0 55 (box_1038) (box_959)

private theorem box_1040 : Fills 7 8 13 0 52 0 28 :=
  @Fills.splitC 7 8 6 7 0 0 24 28 0 0 28 (box_671.swap13) (box_872)

private theorem box_1041 : Fills 7 16 13 0 104 0 56 :=
  @Fills.splitB 7 8 8 13 0 0 52 52 0 28 28 (box_1040) (box_1040)

private theorem box_1042 : Fills 7 16 26 1 205 0 55 :=
  @Fills.splitC 7 16 13 13 0 1 104 101 0 0 55 (box_1041) (box_959)

private theorem box_1043 : Fills 7 16 51 2 402 0 54 :=
  @Fills.splitC 7 16 25 26 1 1 197 205 0 0 54 (box_1039) (box_1042)

private theorem box_1044 : Fills 7 16 52 2 410 0 54 :=
  @Fills.splitC 7 16 26 26 1 1 205 205 0 0 54 (box_1042) (box_1042)

private theorem box_1045 : Fills 7 16 103 4 812 0 52 :=
  @Fills.splitC 7 16 51 52 2 2 402 410 0 0 52 (box_1043) (box_1044)

private theorem box_1046 : Fills 30 16 7 0 56 0 240 :=
  @Fills.splitA 15 15 16 7 0 0 56 0 0 120 120 (box_926) (box_926)

private theorem box_1047 : Fills 15 2 7 1 6 0 14 :=
  @Fills.splitA 7 8 2 7 0 1 6 0 0 7 7 (box_709) (box_696)

private theorem box_1048 : Fills 15 14 7 0 49 1 103 :=
  @Fills.splitA 7 8 14 7 0 0 49 0 1 49 54 (box_957) (box_933)

private theorem box_1049 : Fills 15 16 7 1 55 0 117 :=
  @Fills.splitB 15 2 14 7 1 0 6 49 0 14 103 (box_1047) (box_1048)

private theorem box_1050 : Fills 30 16 7 1 55 0 237 :=
  @Fills.splitA 15 15 16 7 0 1 55 0 0 120 117 (box_926) (box_1049)

private theorem box_1051 : Fills 60 16 7 1 55 0 477 :=
  @Fills.splitA 30 30 16 7 0 1 55 0 0 240 237 (box_1046) (box_1050)

private theorem box_1052 : Fills 30 16 48 12 368 0 227 :=
  @Fills.splitC 30 16 24 24 6 6 184 184 0 0 227 (box_1012) (box_1012)

private theorem box_1053 : Fills 60 16 48 24 356 0 454 :=
  @Fills.splitA 30 30 16 48 12 12 356 0 0 227 227 (box_1052) (box_1052)

private theorem box_1054 : Fills 60 16 96 48 712 0 430 :=
  @Fills.splitC 60 16 48 48 24 24 356 356 0 0 430 (box_1053) (box_1053)

private theorem box_1055 : Fills 60 16 103 49 767 0 429 :=
  @Fills.splitC 60 16 7 96 1 48 55 712 0 0 429 (box_1051) (box_1054)

private theorem box_1056 : Fills 120 16 103 98 718 0 858 :=
  @Fills.splitA 60 60 16 103 49 49 718 0 0 429 429 (box_1055) (box_1055)

private theorem box_1057 : Fills 127 16 103 102 714 0 910 :=
  @Fills.splitA 7 120 16 103 4 98 714 0 0 52 858 (box_1045) (box_1056)

private theorem box_1058 : Fills 127 16 127 127 879 0 885 :=
  @Fills.splitC 127 16 24 103 25 102 165 714 0 0 885 (box_1036) (box_1057)

private theorem box_1059 : Fills 127 16 151 152 1044 0 860 :=
  @Fills.splitC 127 16 24 127 25 127 165 879 0 0 860 (box_1036) (box_1058)

private theorem box_1060 : Fills 127 16 175 177 1209 0 835 :=
  @Fills.splitC 127 16 24 151 25 152 165 1044 0 0 835 (box_1036) (box_1059)

private theorem box_1061 : Fills 190 16 175 265 1121 0 1249 :=
  @Fills.splitA 63 127 16 175 88 177 1121 0 0 414 835 (box_1000) (box_1060)

private theorem box_1062 : Fills 190 16 190 285 1220 0 1229 :=
  @Fills.splitC 190 16 15 175 20 265 99 1121 0 0 1229 (box_886) (box_1061)

private theorem box_1063 : Fills 7 4 9 0 18 0 14 :=
  @Fills.splitC 7 4 4 5 0 0 8 10 0 0 14 (box_229.swap13) (box_46.swap13)

private theorem box_1064 : Fills 7 4 17 0 34 0 14 :=
  @Fills.splitC 7 4 8 9 0 0 16 18 0 0 14 (box_799.swap13) (box_1063)

private theorem box_1065 : Fills 7 4 5 1 7 3 13 :=
  check_sound (decodeTree 8 63 45560530128989099782550458807297204731415798797593451229153150797907035669410417472007848707999176648969466877157602086709447581389402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1066 : Fills 7 4 9 1 15 3 13 :=
  @Fills.splitC 7 4 4 5 0 1 8 7 0 3 13 (box_229.swap13) (box_1065)

private theorem box_1067 : Fills 7 4 18 1 33 3 13 :=
  @Fills.splitC 7 4 9 9 0 1 18 15 0 3 13 (box_1063) (box_1066)

private theorem box_1068 : Fills 7 4 35 1 67 3 13 :=
  @Fills.splitC 7 4 17 18 0 1 34 33 0 3 13 (box_1064) (box_1067)

private theorem box_1069 : Fills 7 5 3 1 8 0 12 :=
  check_sound (decodeTree 8 63 36785572071427073295651031668622207307694914004082480123428521529571824328044011245385558643051833894494234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1070 : Fills 7 12 3 1 16 0 40 :=
  @Fills.splitB 7 5 7 3 1 0 8 8 0 12 28 (box_1069) (box_475.swap13)

private theorem box_1071 : Fills 3 10 5 0 25 0 15 :=
  check_sound (decodeTree 16 63 45294536390515025597326726211334175607596572252401637756615848580595182273042860843636903846609047960907545480312095146006166464532814235632260267067338911439773153003315191711952145412816863264260012067435819764340596819).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1072 : Fills 3 10 10 0 50 0 15 :=
  @Fills.splitC 3 10 5 5 0 0 25 25 0 0 15 (box_1071) (box_1071)

private theorem box_1073 : Fills 2 10 5 0 25 0 10 :=
  check_sound (decodeTree 16 63 7215842819071845084576500450350112579127738616502290837280901726480999295593633707695489039729618289394521464532549703007057975051770861718145031004816802845204563).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1074 : Fills 2 10 10 0 50 0 10 :=
  @Fills.splitC 2 10 5 5 0 0 25 25 0 0 10 (box_1073) (box_1073)

private theorem box_1075 : Fills 2 10 2 0 11 0 9 :=
  check_sound (decodeTree 8 63 85091859127876117181865833324360617003).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1076 : Fills 2 4 8 0 14 1 4 :=
  check_sound (decodeTree 8 63 3792192731752207299122410714892574414220700966059024280101472641721306060561444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1077 : Fills 2 6 8 0 25 1 5 :=
  check_sound (decodeTree 16 63 323569582757587253542687323736114500669877797972884527245727411974232028568825024125078389385223816400256873749531439172).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1078 : Fills 2 10 8 0 39 1 9 :=
  @Fills.splitB 2 4 6 8 0 0 14 25 1 4 5 (box_1076) (box_1077)

private theorem box_1079 : Fills 2 10 10 0 50 1 9 :=
  @Fills.splitC 2 10 2 8 0 0 11 39 0 1 9 (box_1075) (box_1078)

private theorem box_1080 : Fills 4 10 10 0 50 1 19 :=
  @Fills.splitA 2 2 10 10 0 0 50 0 1 10 9 (box_1074) (box_1079)

private theorem box_1081 : Fills 7 10 10 0 50 1 34 :=
  @Fills.splitA 3 4 10 10 0 0 50 0 1 15 19 (box_1072) (box_1080)

private theorem box_1082 : Fills 7 12 10 1 59 0 40 :=
  @Fills.splitB 7 2 10 10 1 0 9 50 0 6 34 (box_40.swap13) (box_1081)

private theorem box_1083 : Fills 3 12 6 0 36 0 18 :=
  @Fills.splitB 3 6 6 6 0 0 18 18 0 9 9 (box_130.swap13) (box_130.swap13)

private theorem box_1084 : Fills 3 12 12 0 72 0 18 :=
  @Fills.splitC 3 12 6 6 0 0 36 36 0 0 18 (box_1083) (box_1083)

private theorem box_1085 : Fills 2 12 6 0 36 0 12 :=
  check_sound (decodeTree 32 63 554261280439525090080153776831556569518386061562581235761395604566590853763051686352662911584268507113954756726682040977288269458794619211830236314500200699377273200679651288869764273123208398954714310271082290856798236200976809801438374567823506848671223451718479111422279875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1086 : Fills 2 12 12 0 72 0 12 :=
  @Fills.splitC 2 12 6 6 0 0 36 36 0 0 12 (box_1085) (box_1085)

private theorem box_1087 : Fills 2 12 2 0 13 0 11 :=
  check_sound (decodeTree 8 63 1238551604217131318599609395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1088 : Fills 2 4 10 0 18 1 4 :=
  check_sound (decodeTree 16 63 45649236564911473524928942618947346217327096614950597714326145651622530237744357280189875102347172535353551069494007043181158154207316).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1089 : Fills 2 12 10 0 59 1 11 :=
  @Fills.splitB 2 4 8 10 0 0 18 41 1 4 7 (box_1088) (box_32.swap13)

private theorem box_1090 : Fills 2 12 12 0 72 1 11 :=
  @Fills.splitC 2 12 2 10 0 0 13 59 0 1 11 (box_1087) (box_1089)

private theorem box_1091 : Fills 4 12 12 0 72 1 23 :=
  @Fills.splitA 2 2 12 12 0 0 72 0 1 12 11 (box_1086) (box_1090)

private theorem box_1092 : Fills 7 12 12 0 72 1 41 :=
  @Fills.splitA 3 4 12 12 0 0 72 0 1 18 23 (box_1084) (box_1091)

private theorem box_1093 : Fills 7 12 22 1 131 1 40 :=
  @Fills.splitC 7 12 10 12 1 0 59 72 0 1 40 (box_1082) (box_1092)

private theorem box_1094 : Fills 7 12 32 2 190 1 39 :=
  @Fills.splitC 7 12 10 22 1 1 59 131 0 1 39 (box_1082) (box_1093)

private theorem box_1095 : Fills 7 12 35 3 206 1 38 :=
  @Fills.splitC 7 12 3 32 1 2 16 190 0 1 38 (box_1070) (box_1094)

private theorem box_1096 : Fills 7 16 35 4 273 0 51 :=
  @Fills.splitB 7 4 12 35 1 3 67 206 0 13 38 (box_1068) (box_1095)

private theorem box_1097 : Fills 14 8 8 0 32 0 56 :=
  @Fills.splitA 7 7 8 8 0 0 32 0 0 28 28 (box_800.swap13) (box_800.swap13)

private theorem box_1098 : Fills 14 16 8 0 64 0 112 :=
  @Fills.splitB 14 8 8 8 0 0 32 32 0 56 56 (box_1097) (box_1097)

private theorem box_1099 : Fills 14 16 17 1 134 0 111 :=
  @Fills.splitC 14 16 8 9 0 1 64 70 0 0 111 (box_1098) (box_1022.swap13)

private theorem box_1100 : Fills 14 16 18 2 140 0 110 :=
  @Fills.splitC 14 16 9 9 1 1 70 70 0 0 110 (box_1022.swap13) (box_1022.swap13)

private theorem box_1101 : Fills 14 16 35 3 274 0 109 :=
  @Fills.splitC 14 16 17 18 1 2 134 140 0 0 109 (box_1099) (box_1100)

private theorem box_1102 : Fills 28 16 17 2 133 0 222 :=
  @Fills.splitA 14 14 16 17 1 1 133 0 0 111 111 (box_1099) (box_1099)

private theorem box_1103 : Fills 28 16 18 4 138 0 220 :=
  @Fills.splitA 14 14 16 18 2 2 138 0 0 110 110 (box_1100) (box_1100)

private theorem box_1104 : Fills 28 16 35 6 271 0 218 :=
  @Fills.splitC 28 16 17 18 2 4 133 138 0 0 218 (box_1102) (box_1103)

private theorem box_1105 : Fills 42 16 35 9 268 0 327 :=
  @Fills.splitA 14 28 16 35 3 6 268 0 0 109 218 (box_1101) (box_1104)

private theorem box_1106 : Fills 49 16 35 13 264 0 378 :=
  @Fills.splitA 7 42 16 35 4 9 264 0 0 51 327 (box_1096) (box_1105)

private theorem box_1107 : Fills 98 16 35 26 251 0 756 :=
  @Fills.splitA 49 49 16 35 13 13 251 0 0 378 378 (box_1106) (box_1106)

private theorem box_1108 : Fills 16 8 9 0 35 2 64 :=
  @Fills.splitA 8 8 8 9 0 0 35 1 1 32 32 (box_310.swap13) (box_310.swap13)

private theorem box_1109 : Fills 21 8 9 1 34 3 82 :=
  @Fills.splitA 5 16 8 9 1 0 34 1 2 18 64 (box_457) (box_1108)

private theorem box_1110 : Fills 11 8 12 2 46 0 41 :=
  @Fills.splitC 11 8 6 6 1 1 23 23 0 0 41 (box_304.swap13) (box_304.swap13)

private theorem box_1111 : Fills 21 8 12 2 46 0 81 :=
  @Fills.splitA 10 11 8 12 0 2 46 0 0 40 41 (box_949) (box_1110)

private theorem box_1112 : Fills 21 8 21 3 80 3 80 :=
  @Fills.splitC 21 8 9 12 1 2 34 46 3 0 80 (box_1109) (box_1111)

private theorem box_1113 : Fills 21 8 10 0 40 0 84 :=
  @Fills.splitA 10 11 8 10 0 0 40 0 0 40 44 (box_887) (box_889)

private theorem box_1114 : Fills 11 8 6 1 21 2 43 :=
  @Fills.splitA 4 7 8 6 0 1 21 1 1 16 27 (box_76) (box_297)

private theorem box_1115 : Fills 11 8 11 1 41 2 43 :=
  @Fills.splitC 11 8 5 6 0 1 20 21 0 2 43 (box_111.swap13) (box_1114)

private theorem box_1116 : Fills 21 8 11 3 39 3 81 :=
  @Fills.splitA 10 11 8 11 2 1 39 1 2 38 43 (box_80) (box_1115)

private theorem box_1117 : Fills 21 8 21 3 79 3 81 :=
  @Fills.splitC 21 8 10 11 0 3 40 39 0 3 81 (box_1113) (box_1116)

private theorem box_1118 : Fills 21 16 21 6 159 0 161 :=
  @Fills.splitB 21 8 8 21 3 3 80 79 0 80 81 (box_1112) (box_1117)

private theorem box_1119 : Fills 21 16 35 7 270 0 160 :=
  @Fills.splitC 21 16 14 21 1 6 111 159 0 0 160 (box_987.swap13) (box_1118)

private theorem box_1120 : Fills 42 16 35 14 263 0 320 :=
  @Fills.splitA 21 21 16 35 7 7 263 0 0 160 160 (box_1119) (box_1119)

private theorem box_1121 : Fills 49 16 35 18 259 0 371 :=
  @Fills.splitA 7 42 16 35 4 14 259 0 0 51 320 (box_1096) (box_1120)

private theorem box_1122 : Fills 98 16 35 31 246 0 749 :=
  @Fills.splitA 49 49 16 35 18 13 246 0 0 371 378 (box_1121) (box_1106)

private theorem box_1123 : Fills 196 16 35 57 220 0 1505 :=
  @Fills.splitA 98 98 16 35 26 31 220 0 0 756 749 (box_1107) (box_1122)

private theorem box_1124 : Fills 7 16 9 0 72 0 56 :=
  @Fills.splitB 7 8 8 9 0 0 36 36 0 28 28 (box_1024) (box_1024)

private theorem box_1125 : Fills 7 16 19 1 149 0 55 :=
  @Fills.splitC 7 16 9 10 0 1 72 77 0 0 55 (box_1124) (box_59.swap13)

private theorem box_1126 : Fills 14 16 19 2 148 0 110 :=
  @Fills.splitC 14 16 9 10 1 1 70 78 0 0 110 (box_1022.swap13) (box_1030)

private theorem box_1127 : Fills 21 16 19 3 147 0 165 :=
  @Fills.splitA 7 14 16 19 1 2 147 0 0 55 110 (box_1125) (box_1126)

private theorem box_1128 : Fills 16 8 6 0 23 2 64 :=
  @Fills.splitA 8 8 8 6 0 0 23 1 1 32 32 (box_124) (box_124)

private theorem box_1129 : Fills 16 8 6 2 22 0 60 :=
  @Fills.splitA 8 8 8 6 1 1 22 0 0 30 30 (box_174) (box_174)

private theorem box_1130 : Fills 16 16 6 2 45 0 124 :=
  @Fills.splitB 16 8 8 6 0 2 23 22 0 64 60 (box_1128) (box_1129)

private theorem box_1131 : Fills 8 2 13 2 11 0 6 :=
  @Fills.splitC 8 2 6 7 1 1 5 6 0 0 6 (box_173) (box_696)

private theorem box_1132 : Fills 8 2 6 0 6 0 8 :=
  check_sound (decodeTree 8 63 84569006111425819417295295210328781091180566329032638466585703245117697910057648675187133653889748095494081403642836828194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1133 : Fills 8 2 13 1 12 0 7 :=
  @Fills.splitC 8 2 6 7 0 1 6 6 0 0 7 (box_1132) (box_696)

private theorem box_1134 : Fills 16 2 13 3 10 0 13 :=
  @Fills.splitA 8 8 2 13 2 1 10 0 0 6 7 (box_1131) (box_1133)

private theorem box_1135 : Fills 2 7 13 0 45 2 6 :=
  check_sound (decodeTree 16 63 879124145474011591347427591124691349505857825929348071388177687545688397946325624314064342233679814518248462266808619512675607434964888027472851283070826872868).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1136 : Fills 2 14 13 0 90 2 12 :=
  @Fills.splitB 2 7 7 13 0 0 45 45 2 6 6 (box_1135) (box_1135)

private theorem box_1137 : Fills 14 14 13 0 90 1 98 :=
  @Fills.splitC 14 14 6 7 0 0 42 48 0 1 98 (box_1003) (box_971)

private theorem box_1138 : Fills 16 14 13 0 90 3 110 :=
  @Fills.splitA 2 14 14 13 0 0 90 2 1 12 98 (box_1136) (box_1137)

private theorem box_1139 : Fills 16 16 13 3 100 0 123 :=
  @Fills.splitB 16 2 14 13 3 0 10 90 0 13 110 (box_1134) (box_1138)

private theorem box_1140 : Fills 16 16 19 5 145 0 121 :=
  @Fills.splitC 16 16 6 13 2 3 45 100 0 0 121 (box_1130) (box_1139)

private theorem box_1141 : Fills 23 16 19 6 144 0 176 :=
  @Fills.splitA 7 16 16 19 1 5 144 0 0 55 121 (box_1125) (box_1140)

private theorem box_1142 : Fills 44 16 19 9 141 0 341 :=
  @Fills.splitA 21 23 16 19 3 6 141 0 0 165 176 (box_1127) (box_1141)

private theorem box_1143 : Fills 65 16 19 12 138 0 506 :=
  @Fills.splitA 21 44 16 19 3 9 138 0 0 165 341 (box_1127) (box_1142)

private theorem box_1144 : Fills 10 8 13 0 52 0 40 :=
  @Fills.splitC 10 8 6 7 0 0 24 28 0 0 40 (box_92) (box_903)

private theorem box_1145 : Fills 10 16 13 0 104 0 80 :=
  @Fills.splitB 10 8 8 13 0 0 52 52 0 40 40 (box_1144) (box_1144)

private theorem box_1146 : Fills 11 8 7 0 28 0 44 :=
  @Fills.splitA 5 6 8 7 0 0 28 0 0 20 24 (box_47) (box_671)

private theorem box_1147 : Fills 11 8 13 0 52 0 44 :=
  @Fills.splitC 11 8 6 7 0 0 24 28 0 0 44 (box_951) (box_1146)

private theorem box_1148 : Fills 11 16 13 0 104 0 88 :=
  @Fills.splitB 11 8 8 13 0 0 52 52 0 44 44 (box_1147) (box_1147)

private theorem box_1149 : Fills 21 16 13 0 104 0 168 :=
  @Fills.splitA 10 11 16 13 0 0 104 0 0 80 88 (box_1145) (box_1148)

private theorem box_1150 : Fills 21 16 26 3 203 0 165 :=
  @Fills.splitC 21 16 13 13 3 0 99 104 0 0 165 (box_964) (box_1149)

private theorem box_1151 : Fills 21 16 52 6 406 0 162 :=
  @Fills.splitC 21 16 26 26 3 3 203 203 0 0 162 (box_1150) (box_1150)

private theorem box_1152 : Fills 8 2 12 2 10 0 6 :=
  @Fills.splitC 8 2 6 6 1 1 5 5 0 0 6 (box_173) (box_173)

private theorem box_1153 : Fills 15 2 12 3 9 0 12 :=
  @Fills.splitA 7 8 2 12 1 2 9 0 0 6 6 (box_939) (box_1152)

private theorem box_1154 : Fills 8 6 12 0 36 2 23 :=
  @Fills.splitC 8 6 6 6 0 0 18 18 1 1 23 (box_14) (box_14)

private theorem box_1155 : Fills 8 14 12 0 82 2 55 :=
  @Fills.splitB 8 6 8 12 0 0 36 46 2 23 32 (box_1154) (box_165)

private theorem box_1156 : Fills 15 14 12 0 82 3 104 :=
  @Fills.splitA 7 8 14 12 0 0 82 1 2 49 55 (box_942) (box_1155)

private theorem box_1157 : Fills 15 16 12 3 91 0 116 :=
  @Fills.splitB 15 2 14 12 3 0 9 82 0 12 104 (box_1153) (box_1156)

private theorem box_1158 : Fills 22 16 12 4 90 0 171 :=
  @Fills.splitA 7 15 16 12 1 3 90 0 0 55 116 (box_943) (box_1157)

private theorem box_1159 : Fills 11 8 14 0 56 0 44 :=
  @Fills.splitC 11 8 7 7 0 0 28 28 0 0 44 (box_1146) (box_1146)

private theorem box_1160 : Fills 11 16 14 0 112 0 88 :=
  @Fills.splitB 11 8 8 14 0 0 56 56 0 44 44 (box_1159) (box_1159)

private theorem box_1161 : Fills 22 16 14 1 111 0 174 :=
  @Fills.splitA 11 11 16 14 0 1 111 0 0 88 86 (box_1160) (box_986.swap13)

private theorem box_1162 : Fills 22 16 26 5 201 0 170 :=
  @Fills.splitC 22 16 12 14 4 1 90 111 0 0 170 (box_1158) (box_1161)

private theorem box_1163 : Fills 44 16 26 10 196 0 340 :=
  @Fills.splitA 22 22 16 26 5 5 196 0 0 170 170 (box_1162) (box_1162)

private theorem box_1164 : Fills 44 16 52 20 392 0 330 :=
  @Fills.splitC 44 16 26 26 10 10 196 196 0 0 330 (box_1163) (box_1163)

private theorem box_1165 : Fills 65 16 52 26 386 0 492 :=
  @Fills.splitA 21 44 16 52 6 20 386 0 0 162 330 (box_1151) (box_1164)

private theorem box_1166 : Fills 65 16 71 38 524 0 480 :=
  @Fills.splitC 65 16 19 52 12 26 138 386 0 0 480 (box_1143) (box_1165)

private theorem box_1167 : Fills 65 16 142 76 1048 0 442 :=
  @Fills.splitC 65 16 71 71 38 38 524 524 0 0 442 (box_1166) (box_1166)

private theorem box_1168 : Fills 65 16 161 88 1186 0 430 :=
  @Fills.splitC 65 16 19 142 12 76 138 1048 0 0 430 (box_1143) (box_1167)

private theorem box_1169 : Fills 14 16 22 2 172 0 110 :=
  @Fills.splitC 14 16 11 11 1 1 86 86 0 0 110 (box_986) (box_986)

private theorem box_1170 : Fills 7 16 8 1 61 0 55 :=
  @Fills.splitB 7 2 14 8 1 0 7 54 0 6 49 (box_696.swap13) (box_933.swap13)

private theorem box_1171 : Fills 10 7 4 0 14 0 35 :=
  @Fills.splitA 4 6 7 4 0 0 14 0 0 14 21 (box_875) (box_623)

private theorem box_1172 : Fills 10 2 4 2 2 0 8 :=
  check_sound (decodeTree 8 63 17908650609655490858089820512894249865026395105146911487213079791659476172137318078388484024543297642).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1173 : Fills 10 7 4 2 11 0 33 :=
  @Fills.splitB 10 2 5 4 2 0 2 9 0 8 25 (box_1172) (box_146.swap13)

private theorem box_1174 : Fills 10 7 8 2 25 0 33 :=
  @Fills.splitC 10 7 4 4 0 2 14 11 0 0 33 (box_1171) (box_1173)

private theorem box_1175 : Fills 10 4 8 0 16 2 19 :=
  @Fills.splitA 5 5 4 8 0 0 16 0 2 10 9 (box_896.swap13) (box_441)

private theorem box_1176 : Fills 10 9 8 0 35 2 44 :=
  @Fills.splitB 10 4 5 8 0 0 16 19 2 19 25 (box_1175) (box_147.swap13)

private theorem box_1177 : Fills 10 16 8 2 60 0 77 :=
  @Fills.splitB 10 7 9 8 2 0 25 35 0 33 44 (box_1174) (box_1176)

private theorem box_1178 : Fills 17 16 8 3 59 0 132 :=
  @Fills.splitA 7 10 16 8 1 2 59 0 0 55 77 (box_1170) (box_1177)

private theorem box_1179 : Fills 17 16 22 4 170 0 131 :=
  @Fills.splitC 17 16 8 14 3 1 59 111 0 0 131 (box_1178) (box_1099.swap13)

private theorem box_1180 : Fills 31 16 22 6 168 0 241 :=
  @Fills.splitA 14 17 16 22 2 4 168 0 0 110 131 (box_1169) (box_1179)

private theorem box_1181 : Fills 34 16 22 8 166 0 262 :=
  @Fills.splitA 17 17 16 22 4 4 166 0 0 131 131 (box_1179) (box_1179)

private theorem box_1182 : Fills 65 16 22 14 160 0 503 :=
  @Fills.splitA 31 34 16 22 6 8 160 0 0 241 262 (box_1180) (box_1181)

private theorem box_1183 : Fills 3 16 8 1 61 0 22 :=
  @Fills.splitB 3 8 8 8 1 0 29 32 0 11 11 (box_849.swap13) (box_94.swap13)

private theorem box_1184 : Fills 3 2 14 1 13 0 2 :=
  check_sound (decodeTree 8 63 17908650609655490858089820512894303054289583027626444917762027241882312900845618690572109574023548476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1185 : Fills 3 16 14 1 111 0 22 :=
  @Fills.splitB 3 2 14 14 1 0 13 98 0 2 20 (box_1184) (box_983.swap13)

private theorem box_1186 : Fills 3 16 22 2 172 0 21 :=
  @Fills.splitC 3 16 8 14 1 1 61 111 0 0 21 (box_1183) (box_1185)

private theorem box_1187 : Fills 11 8 11 0 44 0 44 :=
  @Fills.splitC 11 8 5 6 0 0 20 24 0 0 44 (box_111.swap13) (box_951)

private theorem box_1188 : Fills 11 16 11 0 88 0 88 :=
  @Fills.splitB 11 8 8 11 0 0 44 44 0 44 44 (box_1187) (box_1187)

private theorem box_1189 : Fills 21 16 11 0 88 0 168 :=
  @Fills.splitA 10 11 16 11 0 0 88 0 0 80 88 (box_890.swap13) (box_1188)

private theorem box_1190 : Fills 21 16 22 3 171 0 165 :=
  @Fills.splitC 21 16 11 11 3 0 83 88 0 0 165 (box_901) (box_1189)

private theorem box_1191 : Fills 42 16 22 6 168 0 330 :=
  @Fills.splitA 21 21 16 22 3 3 168 0 0 165 165 (box_1190) (box_1190)

private theorem box_1192 : Fills 63 16 22 9 165 0 495 :=
  @Fills.splitA 21 42 16 22 3 6 165 0 0 165 330 (box_1190) (box_1191)

private theorem box_1193 : Fills 66 16 22 11 163 0 516 :=
  @Fills.splitA 3 63 16 22 2 9 163 0 0 21 495 (box_1186) (box_1192)

private theorem box_1194 : Fills 131 16 22 25 149 0 1019 :=
  @Fills.splitA 65 66 16 22 14 11 149 0 0 503 516 (box_1182) (box_1193)

private theorem box_1195 : Fills 7 16 14 0 112 0 56 :=
  @Fills.splitB 7 8 8 14 0 0 56 56 0 28 28 (box_873.swap13) (box_873.swap13)

private theorem box_1196 : Fills 7 16 29 1 229 0 55 :=
  @Fills.splitC 7 16 14 15 0 1 112 117 0 0 55 (box_1195) (box_1049.swap13)

private theorem box_1197 : Fills 7 16 58 2 458 0 54 :=
  @Fills.splitC 7 16 29 29 1 1 229 229 0 0 54 (box_1196) (box_1196)

private theorem box_1198 : Fills 7 16 30 2 234 0 54 :=
  @Fills.splitC 7 16 15 15 1 1 117 117 0 0 54 (box_1049.swap13) (box_1049.swap13)

private theorem box_1199 : Fills 7 16 59 3 463 0 53 :=
  @Fills.splitC 7 16 29 30 1 2 229 234 0 0 53 (box_1196) (box_1198)

private theorem box_1200 : Fills 7 16 117 5 921 0 51 :=
  @Fills.splitC 7 16 58 59 2 3 458 463 0 0 51 (box_1197) (box_1199)

private theorem box_1201 : Fills 6 2 11 2 9 0 4 :=
  check_sound (decodeTree 8 63 27444927202571664182826054771366270028558145819682991437215347196574928911218911550684290345032395342775692762326093098490653123608214560960105320436009068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1202 : Fills 6 14 4 0 27 1 40 :=
  @Fills.splitB 6 6 8 4 0 0 11 16 1 18 22 (box_13.swap13) (box_76.swap13)

private theorem box_1203 : Fills 6 14 11 0 76 2 40 :=
  @Fills.splitC 6 14 4 7 0 0 27 49 1 1 40 (box_1202) (box_941.swap13)

private theorem box_1204 : Fills 6 16 11 2 85 0 44 :=
  @Fills.splitB 6 2 14 11 2 0 9 76 0 4 40 (box_1201) (box_1203)

private theorem box_1205 : Fills 20 16 11 3 84 0 155 :=
  @Fills.splitA 6 14 16 11 2 1 84 0 0 44 111 (box_1204) (box_986)

private theorem box_1206 : Fills 28 16 11 2 85 0 222 :=
  @Fills.splitA 14 14 16 11 1 1 85 0 0 111 111 (box_986) (box_986)

private theorem box_1207 : Fills 42 16 11 3 84 0 333 :=
  @Fills.splitA 14 28 16 11 1 2 84 0 0 111 222 (box_986) (box_1206)

private theorem box_1208 : Fills 62 16 11 6 81 0 488 :=
  @Fills.splitA 20 42 16 11 3 3 81 0 0 155 333 (box_1205) (box_1207)

private theorem box_1209 : Fills 10 2 4 1 3 0 9 :=
  check_sound (decodeTree 8 63 17908650609655490858089820512894249865026395105146911487213079791659476172137318078388484024543301674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1210 : Fills 5 4 4 0 8 1 9 :=
  check_sound (decodeTree 8 63 7265578861285862694621477184280597501650252827412583019179792848847238742034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1211 : Fills 10 4 4 0 8 1 19 :=
  @Fills.splitA 5 5 4 4 0 0 8 0 1 10 9 (box_45) (box_1210)

private theorem box_1212 : Fills 10 14 4 0 27 1 69 :=
  @Fills.splitB 10 4 10 4 0 0 8 19 1 19 50 (box_1211) (box_1080.swap13)

private theorem box_1213 : Fills 10 16 4 1 30 0 78 :=
  @Fills.splitB 10 2 14 4 1 0 3 27 0 9 69 (box_1209) (box_1212)

private theorem box_1214 : Fills 24 16 4 2 29 0 189 :=
  @Fills.splitA 10 14 16 4 1 1 29 0 0 78 111 (box_1213) (box_606.swap13)

private theorem box_1215 : Fills 48 16 4 4 27 0 378 :=
  @Fills.splitA 24 24 16 4 2 2 27 0 0 189 189 (box_1214) (box_1214)

private theorem box_1216 : Fills 3 7 5 1 14 0 10 :=
  check_sound (decodeTree 8 63 1926867223152063376967779617720923231647551006481832283024748087452728553777014867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1217 : Fills 3 9 5 0 22 1 12 :=
  check_sound (decodeTree 16 63 204643116665105777110265797971741937627595778219793765837029484770616061769852119253040044847215468100330273023142544834239754858817948407228141707300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1218 : Fills 3 16 5 1 36 0 22 :=
  @Fills.splitB 3 7 9 5 1 0 14 22 0 10 12 (box_1216) (box_1217)

private theorem box_1219 : Fills 3 16 28 2 222 0 21 :=
  @Fills.splitC 3 16 14 14 1 1 111 111 0 0 21 (box_1185) (box_1185)

private theorem box_1220 : Fills 3 16 42 3 333 0 20 :=
  @Fills.splitC 3 16 14 28 1 2 111 222 0 0 20 (box_1185) (box_1219)

private theorem box_1221 : Fills 3 16 47 4 369 0 19 :=
  @Fills.splitC 3 16 5 42 1 3 36 333 0 0 19 (box_1218) (box_1220)

private theorem box_1222 : Fills 14 16 23 1 182 0 111 :=
  @Fills.splitC 14 16 11 12 0 1 88 94 0 0 111 (box_1160.swap13) (box_1005)

private theorem box_1223 : Fills 28 16 23 2 181 0 222 :=
  @Fills.splitA 14 14 16 23 1 1 181 0 0 111 111 (box_1222) (box_1222)

private theorem box_1224 : Fills 42 16 23 3 180 0 333 :=
  @Fills.splitA 14 28 16 23 1 2 180 0 0 111 222 (box_1222) (box_1223)

private theorem box_1225 : Fills 42 16 24 6 184 0 330 :=
  @Fills.splitA 21 21 16 24 3 3 184 0 0 165 165 (box_955) (box_955)

private theorem box_1226 : Fills 42 16 47 9 364 0 327 :=
  @Fills.splitC 42 16 23 24 3 6 180 184 0 0 327 (box_1224) (box_1225)

private theorem box_1227 : Fills 45 16 47 13 360 0 346 :=
  @Fills.splitA 3 42 16 47 4 9 360 0 0 19 327 (box_1221) (box_1226)

private theorem box_1228 : Fills 48 16 47 17 356 0 365 :=
  @Fills.splitA 3 45 16 47 4 13 356 0 0 19 346 (box_1221) (box_1227)

private theorem box_1229 : Fills 48 16 51 21 383 0 361 :=
  @Fills.splitC 48 16 4 47 4 17 27 356 0 0 361 (box_1215) (box_1228)

private theorem box_1230 : Fills 55 16 51 23 381 0 415 :=
  @Fills.splitA 7 48 16 51 2 21 381 0 0 54 361 (box_1043) (box_1229)

private theorem box_1231 : Fills 62 16 51 25 379 0 469 :=
  @Fills.splitA 7 55 16 51 2 23 379 0 0 54 415 (box_1043) (box_1230)

private theorem box_1232 : Fills 62 16 62 31 460 0 463 :=
  @Fills.splitC 62 16 11 51 6 25 81 379 0 0 463 (box_1208) (box_1231)

private theorem box_1233 : Fills 62 16 73 37 541 0 457 :=
  @Fills.splitC 62 16 11 62 6 31 81 460 0 0 457 (box_1208) (box_1232)

private theorem box_1234 : Fills 62 16 84 43 622 0 451 :=
  @Fills.splitC 62 16 11 73 6 37 81 541 0 0 451 (box_1208) (box_1233)

private theorem box_1235 : Fills 62 16 95 49 703 0 445 :=
  @Fills.splitC 62 16 11 84 6 43 81 622 0 0 445 (box_1208) (box_1234)

private theorem box_1236 : Fills 62 16 106 55 784 0 439 :=
  @Fills.splitC 62 16 11 95 6 49 81 703 0 0 439 (box_1208) (box_1235)

private theorem box_1237 : Fills 62 16 117 61 865 0 433 :=
  @Fills.splitC 62 16 11 106 6 55 81 784 0 0 433 (box_1208) (box_1236)

private theorem box_1238 : Fills 124 16 117 122 804 0 866 :=
  @Fills.splitA 62 62 16 117 61 61 804 0 0 433 433 (box_1237) (box_1237)

private theorem box_1239 : Fills 131 16 117 127 799 0 917 :=
  @Fills.splitA 7 124 16 117 5 122 799 0 0 51 866 (box_1200) (box_1238)

private theorem box_1240 : Fills 131 16 139 152 948 0 892 :=
  @Fills.splitC 131 16 22 117 25 127 149 799 0 0 892 (box_1194) (box_1239)

private theorem box_1241 : Fills 131 16 161 177 1097 0 867 :=
  @Fills.splitC 131 16 22 139 25 152 149 948 0 0 867 (box_1194) (box_1240)

private theorem box_1242 : Fills 196 16 161 265 1009 0 1297 :=
  @Fills.splitA 65 131 16 161 88 177 1009 0 0 430 867 (box_1168) (box_1241)

private theorem box_1243 : Fills 196 16 196 322 1229 0 1240 :=
  @Fills.splitC 196 16 35 161 57 265 220 1009 0 0 1240 (box_1123) (box_1242)

private theorem box_1244 : Fills 6 6 11 0 31 2 18 :=
  @Fills.splitC 6 6 5 6 0 0 14 17 1 1 18 (box_99.swap13) (box_302)

private theorem box_1245 : Fills 7 6 11 2 29 1 19 :=
  @Fills.splitC 7 6 5 6 0 2 15 14 0 1 19 (box_43.swap13) (box_409.swap13)

private theorem box_1246 : Fills 13 6 11 2 29 3 37 :=
  @Fills.splitA 6 7 6 11 0 2 29 2 1 18 19 (box_1244) (box_1245)

private theorem box_1247 : Fills 6 10 6 0 30 0 30 :=
  @Fills.splitB 6 5 5 6 0 0 15 15 0 15 15 (box_630) (box_630)

private theorem box_1248 : Fills 6 10 11 0 55 0 30 :=
  @Fills.splitC 6 10 5 6 0 0 25 30 0 0 30 (box_380) (box_1247)

private theorem box_1249 : Fills 7 5 5 0 10 2 19 :=
  check_sound (decodeTree 16 63 19672101654339592510325858844201291377579099829358595372646611289758002404142583854082853184425725069945951227927193013010283032114399683523485950315114294515853143742532010901846614467617613739981279282).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1250 : Fills 7 5 5 0 15 2 12 :=
  check_sound (decodeTree 8 63 820345962408215489450466975001563209788657680371457795874935038710489593608149821735266368671353787312599170681123389535895688339258673271196474495514).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1251 : Fills 7 10 5 0 25 2 31 :=
  @Fills.splitB 7 5 5 5 0 0 10 15 2 19 12 (box_1249) (box_1250)

private theorem box_1252 : Fills 3 5 6 3 12 0 3 :=
  check_sound (decodeTree 8 63 1900915335576399745956871985630409766404800225819907299306505632880052463234288284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1253 : Fills 7 5 6 3 12 0 13 :=
  @Fills.splitA 3 4 5 6 3 0 12 0 0 3 10 (box_1252) (box_137)

private theorem box_1254 : Fills 3 5 6 0 15 3 5 :=
  check_sound (decodeTree 8 63 7251419881451431942059694772773561541821066534960735885433572960375763737108).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1255 : Fills 7 5 6 0 15 3 15 :=
  @Fills.splitA 3 4 5 6 0 0 15 3 0 5 10 (box_1254) (box_137)

private theorem box_1256 : Fills 7 10 6 3 27 0 28 :=
  @Fills.splitB 7 5 5 6 3 0 12 15 0 13 15 (box_1253) (box_1255)

private theorem box_1257 : Fills 7 10 11 3 52 2 28 :=
  @Fills.splitC 7 10 5 6 0 3 25 27 2 0 28 (box_1251) (box_1256)

private theorem box_1258 : Fills 13 10 11 3 52 2 58 :=
  @Fills.splitA 6 7 10 11 0 3 52 0 2 30 28 (box_1248) (box_1257)

private theorem box_1259 : Fills 13 16 11 5 81 0 95 :=
  @Fills.splitB 13 6 10 11 2 3 29 52 0 37 58 (box_1246) (box_1258)

private theorem box_1260 : Fills 13 16 22 10 162 0 90 :=
  @Fills.splitC 13 16 11 11 5 5 81 81 0 0 90 (box_1259) (box_1259)

private theorem box_1261 : Fills 8 4 4 0 7 3 15 :=
  check_sound (decodeTree 8 63 215153520422910758316597547229093187631700655146275997329308770412859293178541269976951289827721527849999255551435056683079992411462560793864514715144287266).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1262 : Fills 8 4 4 2 7 1 10 :=
  check_sound (decodeTree 8 63 1228288357884420494332434865358599760079176496166974353188518079384638497429868905393733582394473150032680477218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1263 : Fills 8 8 4 2 14 1 25 :=
  @Fills.splitB 8 4 4 4 0 2 7 7 1 15 10 (box_1261) (box_1262)

private theorem box_1264 : Fills 15 8 4 2 14 1 53 :=
  @Fills.splitA 7 8 8 4 0 2 14 0 1 28 25 (box_497.swap13) (box_1263)

private theorem box_1265 : Fills 8 4 4 0 6 1 19 :=
  check_sound (decodeTree 16 63 162178658108541755494020852270881687764053181337076539335767176682493996665570165125843836448588814525068485074826690626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1266 : Fills 8 8 4 0 14 1 34 :=
  @Fills.splitB 8 4 4 4 0 0 6 8 1 19 15 (box_1265) (box_18)

private theorem box_1267 : Fills 15 8 4 1 13 2 61 :=
  @Fills.splitA 7 8 8 4 1 0 13 1 1 27 34 (box_499.swap13) (box_1266)

private theorem box_1268 : Fills 15 16 4 3 27 0 114 :=
  @Fills.splitB 15 8 8 4 2 1 14 13 0 53 61 (box_1264) (box_1267)

private theorem box_1269 : Fills 7 7 14 0 49 3 23 :=
  @Fills.splitA 3 4 7 14 0 0 49 3 0 9 14 (box_619) (box_877.swap13)

private theorem box_1270 : Fills 8 7 8 0 28 0 28 :=
  @Fills.splitC 8 7 4 4 0 0 14 14 0 0 28 (box_876) (box_876)

private theorem box_1271 : Fills 8 7 14 0 49 0 28 :=
  @Fills.splitC 8 7 6 8 0 0 21 28 0 0 28 (box_624.swap13) (box_1270)

private theorem box_1272 : Fills 15 7 14 0 49 3 51 :=
  @Fills.splitA 7 8 7 14 0 0 49 3 0 23 28 (box_1269) (box_1271)

private theorem box_1273 : Fills 7 2 14 3 11 0 4 :=
  @Fills.splitC 7 2 7 7 2 1 5 6 0 0 4 (box_478) (box_813)

private theorem box_1274 : Fills 7 9 14 3 60 0 27 :=
  @Fills.splitB 7 2 7 14 3 0 11 49 0 4 23 (box_1273) (box_1269)

private theorem box_1275 : Fills 8 4 8 0 16 0 16 :=
  @Fills.splitC 8 4 4 4 0 0 8 8 0 0 16 (box_440.swap13) (box_440.swap13)

private theorem box_1276 : Fills 8 5 4 0 10 0 20 :=
  check_sound (decodeTree 16 63 15836206491385934381407100037197203651081058634658610555754933318559536442858089617195532107451199685518159527579615915763272543404849972441628924565225799437740802114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1277 : Fills 8 5 8 0 20 0 20 :=
  @Fills.splitC 8 5 4 4 0 0 10 10 0 0 20 (box_1276) (box_1276)

private theorem box_1278 : Fills 8 9 8 0 36 0 36 :=
  @Fills.splitB 8 4 5 8 0 0 16 20 0 16 20 (box_1275) (box_1277)

private theorem box_1279 : Fills 8 9 14 0 63 0 36 :=
  @Fills.splitC 8 9 6 8 0 0 27 36 0 0 36 (box_632.swap13) (box_1278)

private theorem box_1280 : Fills 15 9 14 3 60 0 63 :=
  @Fills.splitA 7 8 9 14 3 0 60 0 0 27 36 (box_1274) (box_1279)

private theorem box_1281 : Fills 15 16 14 3 109 0 114 :=
  @Fills.splitB 15 7 9 14 0 3 49 60 0 51 63 (box_1272) (box_1280)

private theorem box_1282 : Fills 15 16 18 6 136 0 111 :=
  @Fills.splitC 15 16 4 14 3 3 27 109 0 0 111 (box_1268) (box_1281)

private theorem box_1283 : Fills 15 16 22 9 163 0 108 :=
  @Fills.splitC 15 16 4 18 3 6 27 136 0 0 108 (box_1268) (box_1282)

private theorem box_1284 : Fills 28 16 22 19 153 0 198 :=
  @Fills.splitA 13 15 16 22 10 9 153 0 0 90 108 (box_1260) (box_1283)

private theorem box_1285 : Fills 28 16 46 41 318 0 176 :=
  @Fills.splitC 28 16 22 24 19 22 153 165 0 0 176 (box_1284) (box_195)

private theorem box_1286 : Fills 28 16 48 44 330 0 173 :=
  @Fills.splitC 28 16 24 24 22 22 165 165 0 0 173 (box_195) (box_195)

private theorem box_1287 : Fills 28 16 94 85 648 0 132 :=
  @Fills.splitC 28 16 46 48 41 44 318 330 0 0 132 (box_1285) (box_1286)

private theorem box_1288 : Fills 9 16 24 6 182 0 64 :=
  @Fills.splitC 9 16 12 12 3 3 91 91 0 0 64 (box_647.swap13) (box_647.swap13)

private theorem box_1289 : Fills 10 8 6 0 23 2 39 :=
  @Fills.splitA 2 8 8 6 0 0 23 1 1 7 32 (box_423.swap13) (box_124)

private theorem box_1290 : Fills 10 8 12 0 46 4 39 :=
  @Fills.splitC 10 8 6 6 0 0 23 23 2 2 39 (box_1289) (box_1289)

private theorem box_1291 : Fills 10 8 12 4 44 0 34 :=
  @Fills.splitC 10 8 6 6 2 2 22 22 0 0 34 (box_101) (box_101)

private theorem box_1292 : Fills 10 16 12 4 90 0 73 :=
  @Fills.splitB 10 8 8 12 0 4 46 44 0 39 34 (box_1290) (box_1291)

private theorem box_1293 : Fills 19 16 12 7 87 0 140 :=
  @Fills.splitA 9 10 16 12 3 4 87 0 0 67 73 (box_647.swap13) (box_1292)

private theorem box_1294 : Fills 19 16 24 14 174 0 133 :=
  @Fills.splitC 19 16 12 12 7 7 87 87 0 0 133 (box_1293) (box_1293)

private theorem box_1295 : Fills 28 16 24 20 168 0 197 :=
  @Fills.splitA 9 19 16 24 6 14 168 0 0 64 133 (box_1288) (box_1294)

private theorem box_1296 : Fills 28 16 48 42 333 0 175 :=
  @Fills.splitC 28 16 24 24 20 22 168 165 0 0 175 (box_1295) (box_195)

private theorem box_1297 : Fills 28 16 96 86 663 0 131 :=
  @Fills.splitC 28 16 48 48 42 44 333 330 0 0 131 (box_1296) (box_1286)

private theorem box_1298 : Fills 28 16 190 171 1311 0 46 :=
  @Fills.splitC 28 16 94 96 85 86 648 663 0 0 46 (box_1287) (box_1297)

private theorem box_1299 : Fills 18 16 24 12 176 0 128 :=
  @Fills.splitC 18 16 12 12 6 6 88 88 0 0 128 (box_648.swap13) (box_648.swap13)

private theorem box_1300 : Fills 18 16 47 25 342 0 115 :=
  @Fills.splitC 18 16 23 24 13 12 166 176 0 0 115 (box_649.swap13) (box_1299)

private theorem box_1301 : Fills 19 16 23 15 164 0 132 :=
  @Fills.splitC 19 16 11 12 8 7 77 87 0 0 132 (box_315) (box_1293)

private theorem box_1302 : Fills 38 16 23 30 149 0 264 :=
  @Fills.splitA 19 19 16 23 15 15 149 0 0 132 132 (box_1301) (box_1301)

private theorem box_1303 : Fills 38 16 24 28 160 0 266 :=
  @Fills.splitA 19 19 16 24 14 14 160 0 0 133 133 (box_1294) (box_1294)

private theorem box_1304 : Fills 38 16 47 58 309 0 236 :=
  @Fills.splitC 38 16 23 24 30 28 149 160 0 0 236 (box_1302) (box_1303)

private theorem box_1305 : Fills 56 16 47 83 284 0 351 :=
  @Fills.splitA 18 38 16 47 25 58 284 0 0 115 236 (box_1300) (box_1304)

private theorem box_1306 : Fills 56 16 48 88 286 0 346 :=
  @Fills.splitA 28 28 16 48 44 44 286 0 0 173 173 (box_1286) (box_1286)

private theorem box_1307 : Fills 56 16 95 171 570 0 263 :=
  @Fills.splitC 56 16 47 48 83 88 284 286 0 0 263 (box_1305) (box_1306)

private theorem box_1308 : Fills 112 16 95 342 399 0 526 :=
  @Fills.splitA 56 56 16 95 171 171 399 0 0 263 263 (box_1307) (box_1307)

private theorem box_1309 : Fills 168 16 95 513 228 0 789 :=
  @Fills.splitA 56 112 16 95 171 342 228 0 0 263 526 (box_1307) (box_1308)

private theorem box_1310 : Fills 168 16 190 1026 456 0 276 :=
  @Fills.splitC 168 16 95 95 513 513 228 228 0 0 276 (box_1309) (box_1309)

private theorem box_1311 : Fills 196 16 190 1197 285 0 322 :=
  @Fills.splitA 28 168 16 190 171 1026 285 0 0 46 276 (box_1298) (box_1310)

private theorem box_1312 : Fills 16 386 386 3033 0 0 0 :=
  (@Fills.diag 190 196 16 196 190 1229 242 299 1197 23 43 (box_864) (box_1062) (box_1243) (box_1311)).swap12

private theorem finiteCases : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro m hm
  change m ∈ ([386] : List ℕ) at hm
  simp at hm
  rcases hm with rfl
  · exact fills_iff_spans.mp (box_1312)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3.finiteCases
