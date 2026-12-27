import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Finite tangent-span certificates for the sixteen-slice family. -/

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1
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
private theorem box_1 : Fills 8 4 4 3 3 8 8 :=
  check_sound (decodeTree 8 63 14785231194105246762374908889200496543356676100279431709157950741687002615223039174628343530322540625234048424256119469347128880720212162120051169033397319882383177890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 8 4 4 3 3 8 9 :=
  check_sound (decodeTree 8 63 14785231194105246762374908889200496543356676100279431709157950741687002615223039175478498312870055117329540481868706783839714559914379876479784494145082469124147923106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 8 8 4 6 6 5 17 :=
  @Fills.splitB 8 4 4 4 3 3 3 3 5 8 9 (box_1) (box_2)

private theorem box_4 : Fills 8 4 4 2 2 10 11 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677721804079931548226162078768364385831520011964508850801575326954628199397159272321638169605770284831696503506073688298798807586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_5 : Fills 8 4 4 3 3 9 7 :=
  check_sound (decodeTree 8 63 1882346431355359536474284449157100572118379476544621427882295850639216354684360065823406447405088264747884438766512686937385455962961300308106511049014293451925764258).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_6 : Fills 8 8 4 5 5 7 18 :=
  @Fills.splitB 8 4 4 4 2 3 2 3 7 11 7 (box_4) (box_5)

private theorem box_7 : Fills 8 8 8 11 11 12 12 :=
  @Fills.splitC 8 8 4 4 6 5 6 5 5 7 12 (box_3) (box_6)

private theorem box_8 : Fills 16 8 8 22 0 24 24 :=
  @Fills.splitA 8 8 8 8 11 11 0 12 12 12 12 (box_7) (box_7)

private theorem box_9 : Fills 8 4 4 3 3 7 10 :=
  check_sound (decodeTree 8 63 1885945562390994093580490224926879745225634715224840393633307664844038007480693101718048951252567072467421088326198687344728051026782810737607195688818866057476982946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_10 : Fills 8 4 8 5 5 17 8 :=
  @Fills.splitC 8 4 4 4 2 3 2 3 10 7 8 (box_4) (box_9)

private theorem box_11 : Fills 8 5 4 4 5 4 10 :=
  check_sound (decodeTree 8 63 1882352714575942808412108137241933055660340155828731913204716651755444066242712511809802570640592910728118385537992569691823284048336668804837261522364750195507975330).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_12 : Fills 4 5 4 2 3 6 4 :=
  check_sound (decodeTree 8 63 260107844190116107013233312026759937951310713147572937299481069479831349670607941964280339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_13 : Fills 4 5 4 1 4 5 7 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992246592763638447304044590215607315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 8 5 4 3 2 11 11 :=
  @Fills.splitA 4 4 5 4 2 1 2 6 5 4 7 (box_12) (box_13)

private theorem box_15 : Fills 8 5 8 7 7 15 7 :=
  @Fills.splitC 8 5 4 4 4 3 5 2 4 11 7 (box_11) (box_14)

private theorem box_16 : Fills 8 9 8 12 12 10 15 :=
  @Fills.splitB 8 4 5 8 5 7 5 7 10 8 7 (box_10) (box_15)

private theorem box_17 : Fills 8 4 4 2 3 9 10 :=
  check_sound (decodeTree 8 63 1882359611391448365256492497915385220607739398574652460805636559676150608608312202526373858515197050225680420282085983725154039019933159015228923308773516468936112162).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_18 : Fills 8 4 8 4 5 20 8 :=
  @Fills.splitC 8 4 4 4 2 2 2 3 11 9 8 (box_4.swap23) (box_17)

private theorem box_19 : Fills 4 5 4 1 5 5 6 :=
  check_sound (decodeTree 8 63 260101045171478820983338954419963562700447036981930585651976188935808607473607833169835027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_20 : Fills 8 5 4 3 3 11 9 :=
  @Fills.splitA 4 4 5 4 2 1 3 6 5 3 6 (box_12.swap13) (box_19)

private theorem box_21 : Fills 4 5 4 2 7 2 5 :=
  check_sound (decodeTree 8 63 3784968360144976884699460399894541928326084332056257713902353050313291316475411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_22 : Fills 4 5 4 3 6 3 2 :=
  check_sound (decodeTree 8 63 4080040824035050007010853369057839385635841275763113865729236786773779238883964321970923027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_23 : Fills 8 5 4 5 4 5 7 :=
  @Fills.splitA 4 4 5 4 2 3 4 2 3 5 2 (box_21) (box_22)

private theorem box_24 : Fills 8 5 8 8 7 16 4 :=
  @Fills.splitC 8 5 4 4 3 5 3 4 11 5 4 (box_20) (box_23)

private theorem box_25 : Fills 8 9 8 12 12 12 12 :=
  @Fills.splitB 8 4 5 8 4 8 5 7 12 8 4 (box_18) (box_24)

private theorem box_26 : Fills 16 9 8 24 0 22 27 :=
  @Fills.splitA 8 8 9 8 12 12 0 10 12 15 12 (box_16) (box_25)

private theorem box_27 : Fills 16 17 8 46 0 0 51 :=
  @Fills.splitB 16 8 9 8 22 24 0 0 0 24 27 (box_8) (box_26)

private theorem box_28 : Fills 5 5 4 2 7 5 4 :=
  check_sound (decodeTree 8 63 616882290645069864431998898329332843600117260891475579989696453051695713863191172403818968871920627250605404526163).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_29 : Fills 5 9 4 4 9 3 11 :=
  @Fills.splitB 5 4 5 4 2 2 2 7 3 7 4 (box_21.swap13.swap12) (box_28)

private theorem box_30 : Fills 5 4 5 0 4 10 8 :=
  check_sound (decodeTree 8 63 662672402868280402201047244644315010672516697949813852290452753030755051205569916078678596275533350698931613767380394139668).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_31 : Fills 5 5 5 5 5 5 2 :=
  check_sound (decodeTree 8 63 1228288433757722716833863047112861651673386321236698011185815567699068659621850278337867220050896160832103228564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_32 : Fills 5 9 5 5 9 5 10 :=
  @Fills.splitB 5 4 5 5 0 5 4 5 5 8 2 (box_30) (box_31)

private theorem box_33 : Fills 5 9 9 9 18 8 6 :=
  @Fills.splitC 5 9 4 5 4 5 9 9 3 5 6 (box_29) (box_32)

private theorem box_34 : Fills 5 4 4 1 1 7 9 :=
  check_sound (decodeTree 8 63 3785067271280851099802870734261227345025088305651634865590992101135788687377938).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_35 : Fills 5 5 4 2 6 6 4 :=
  check_sound (decodeTree 8 63 321997914851708809765630743114465668609898914749062930840158706888349515134591183937129241058630998238338333127815763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_36 : Fills 5 9 4 3 7 5 13 :=
  @Fills.splitB 5 4 5 4 1 2 1 6 5 9 4 (box_34) (box_35)

private theorem box_37 : Fills 5 4 5 1 5 7 7 :=
  check_sound (decodeTree 8 63 322613573547070056281427678271861481455885925944296437821324945270559925677421405007849322419730138250885950100561940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_38 : Fills 5 5 5 5 6 3 3 :=
  check_sound (decodeTree 8 63 167200685791575598092977170395764607327357679466581408412929335042361439117789497187247502123856738674093518072845143999700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_39 : Fills 5 9 5 6 11 2 10 :=
  @Fills.splitB 5 4 5 5 1 5 5 6 2 7 3 (box_37) (box_38)

private theorem box_40 : Fills 5 9 9 9 18 7 7 :=
  @Fills.splitC 5 9 4 5 3 6 7 11 5 2 7 (box_36) (box_39)

private theorem box_41 : Fills 6 4 4 2 4 6 6 :=
  check_sound (decodeTree 8 63 17874007592300918806873427083942729649456596656141207826303229533921742819151297941102232949962192474).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_42 : Fills 6 5 4 2 4 6 10 :=
  check_sound (decodeTree 8 63 5800598757360929981736029117171852627146474631489836553486942179340146547757368386730467848331396537720305135920286443801692636567130).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_43 : Fills 6 9 4 4 8 4 16 :=
  @Fills.splitB 6 4 5 4 2 2 4 4 4 6 10 (box_41) (box_42)

private theorem box_44 : Fills 6 4 5 2 2 8 10 :=
  check_sound (decodeTree 8 63 260107842292979448075183374597757249378531568444010935939942223571294415763215418422614106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_45 : Fills 6 5 5 3 8 7 5 :=
  check_sound (decodeTree 8 63 14778046112018916411372969885384309160520048787968367701740926094866645523325030636784553124791551695673994914821361581386003487257026263016659417349332390655589753938).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_46 : Fills 6 9 5 5 10 5 15 :=
  @Fills.splitB 6 4 5 5 2 3 2 8 5 10 5 (box_44) (box_45)

private theorem box_47 : Fills 6 9 9 9 18 9 11 :=
  @Fills.splitC 6 9 4 5 4 5 8 10 4 5 11 (box_43) (box_46)

private theorem box_48 : Fills 11 9 9 18 9 16 18 :=
  @Fills.splitA 5 6 9 9 9 9 9 7 9 7 11 (box_40) (box_47)

private theorem box_49 : Fills 16 9 9 27 0 24 24 :=
  @Fills.splitA 5 11 9 9 9 18 0 8 16 6 18 (box_33) (box_48)

private theorem box_50 : Fills 16 17 9 51 0 0 46 :=
  @Fills.splitB 16 8 9 9 24 27 0 0 0 22 24 (box_26.swap23) (box_49)

private theorem box_51 : Fills 16 17 17 97 0 0 0 :=
  @Fills.splitC 16 17 8 9 46 51 0 0 0 0 0 (box_27) (box_50)

private theorem box_52 : Fills 4 5 4 2 5 6 2 :=
  check_sound (decodeTree 8 63 17874007700286888068009779762303807202848783608593912499692523148509625164458921803930171382644220947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_53 : Fills 8 5 4 4 3 8 9 :=
  @Fills.splitA 4 4 5 4 2 2 3 2 6 7 2 (box_21.swap13) (box_52)

private theorem box_54 : Fills 8 9 4 6 5 6 20 :=
  @Fills.splitB 8 4 5 4 2 4 2 3 6 11 9 (box_4) (box_53)

private theorem box_55 : Fills 4 4 5 2 5 6 3 :=
  check_sound (decodeTree 8 63 17875009074803141455630112183153887608420661929442242760499038619123790388255649862192070469656093780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_56 : Fills 8 4 5 3 4 11 8 :=
  @Fills.splitA 4 4 4 5 2 1 4 6 5 3 5 (box_55) (box_19.swap12.swap13)

private theorem box_57 : Fills 4 5 5 3 5 5 4 :=
  check_sound (decodeTree 8 63 1230677695037739311350801021924961240702542377514428344884427834197830674988290148058142026085566288244964438612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_58 : Fills 8 5 5 4 4 10 11 :=
  @Fills.splitA 4 4 5 5 1 3 4 5 5 7 4 (box_37.swap12) (box_57)

private theorem box_59 : Fills 8 9 5 7 8 7 19 :=
  @Fills.splitB 8 4 5 5 3 4 4 4 7 8 11 (box_56) (box_58)

private theorem box_60 : Fills 8 9 9 13 13 13 13 :=
  @Fills.splitC 8 9 4 5 6 7 5 8 6 7 13 (box_54) (box_59)

private theorem box_61 : Fills 16 9 9 26 0 26 26 :=
  @Fills.splitA 8 8 9 9 13 13 0 13 13 13 13 (box_60) (box_60)

private theorem box_62 : Fills 16 18 9 52 0 0 52 :=
  @Fills.splitB 16 9 9 9 26 26 0 0 0 26 26 (box_61) (box_61)

private theorem box_63 : Fills 16 18 18 104 0 0 0 :=
  @Fills.splitC 16 18 9 9 52 52 0 0 0 0 0 (box_62) (box_62)

private theorem box_64 : Fills 4 5 4 2 5 4 5 :=
  check_sound (decodeTree 8 63 260101045171478820983338954419963562700447036981930585651971039105245180291664252813059155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_65 : Fills 4 5 4 1 6 4 7 :=
  check_sound (decodeTree 8 63 260101045171478820986796567580025546431369557897940304508207850916968943481281309313745939).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_66 : Fills 8 5 4 3 4 8 12 :=
  @Fills.splitA 4 4 5 4 2 1 4 4 4 5 7 (box_64) (box_65)

private theorem box_67 : Fills 8 9 4 5 7 6 22 :=
  @Fills.splitB 8 4 5 4 2 3 3 4 6 10 12 (box_17) (box_66)

private theorem box_68 : Fills 8 4 5 3 4 12 7 :=
  @Fills.splitA 4 4 4 5 2 1 4 7 5 2 5 (box_21.swap12.swap13) (box_19.swap12.swap13)

private theorem box_69 : Fills 8 5 5 4 2 11 13 :=
  @Fills.splitA 4 4 5 5 2 2 2 6 5 6 7 (box_35.swap13) (box_28.swap13)

private theorem box_70 : Fills 8 9 5 7 6 8 20 :=
  @Fills.splitB 8 4 5 5 3 4 4 2 8 7 13 (box_68) (box_69)

private theorem box_71 : Fills 8 9 9 12 13 14 15 :=
  @Fills.splitC 8 9 4 5 5 7 7 6 6 8 15 (box_67) (box_70)

private theorem box_72 : Fills 4 4 5 2 4 6 4 :=
  check_sound (decodeTree 8 63 140394691458467564404209304189224917159521281162499056150573193330483618461206173436017036873525994580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_73 : Fills 8 4 5 3 3 12 9 :=
  @Fills.splitA 4 4 4 5 2 1 3 6 6 4 5 (box_72) (box_19.swap23)

private theorem box_74 : Fills 8 9 5 7 7 8 19 :=
  @Fills.splitB 8 4 5 5 3 4 3 4 8 9 10 (box_73) (box_58.swap23)

private theorem box_75 : Fills 8 9 9 13 12 14 13 :=
  @Fills.splitC 8 9 4 5 6 7 5 7 6 8 13 (box_54) (box_74)

private theorem box_76 : Fills 16 9 9 25 0 28 28 :=
  @Fills.splitA 8 8 9 9 12 13 0 14 14 15 13 (box_71) (box_75)

private theorem box_77 : Fills 8 10 9 14 14 12 16 :=
  @Fills.splitB 8 5 5 9 7 7 7 7 12 8 8 (box_74.swap23) (box_74.swap23)

private theorem box_78 : Fills 4 5 4 2 5 4 6 :=
  check_sound (decodeTree 8 63 140394691328097199874577306995925838538391951161004735469913235142750961521171350628803618835184362579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_79 : Fills 8 5 4 3 4 9 11 :=
  @Fills.splitA 4 4 5 4 2 1 4 4 5 6 5 (box_78) (box_19.swap13)

private theorem box_80 : Fills 8 5 9 7 8 20 7 :=
  @Fills.splitC 8 5 4 5 3 4 4 4 9 11 7 (box_79) (box_58.swap23)

private theorem box_81 : Fills 8 10 9 14 14 13 15 :=
  @Fills.splitB 8 5 5 9 7 7 6 8 13 8 7 (box_70.swap23) (box_80)

private theorem box_82 : Fills 16 10 9 28 0 25 31 :=
  @Fills.splitA 8 8 10 9 14 14 0 12 13 16 15 (box_77) (box_81)

private theorem box_83 : Fills 16 19 9 53 0 0 59 :=
  @Fills.splitB 16 9 10 9 25 28 0 0 0 28 31 (box_76) (box_82)

private theorem box_84 : Fills 4 5 5 2 7 5 5 :=
  check_sound (decodeTree 8 63 9099339015744761037572223657720048522648667765708576268710529501414907441619575216154402952483927857236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_85 : Fills 8 5 5 4 5 10 10 :=
  @Fills.splitA 4 4 5 5 2 2 5 5 5 5 5 (box_84) (box_84)

private theorem box_86 : Fills 8 10 5 8 9 6 21 :=
  @Fills.splitB 8 5 5 5 4 4 4 5 6 11 10 (box_58) (box_85)

private theorem box_87 : Fills 8 5 5 4 2 12 12 :=
  @Fills.splitA 4 4 5 5 2 2 2 6 6 6 6 (box_35.swap13) (box_35.swap13)

private theorem box_88 : Fills 4 5 5 1 7 6 6 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334916789992659720691780560125929504650580009601003530260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_89 : Fills 4 5 5 3 5 6 3 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192694192421985677510211476351955980664161815177634358906921835687354110023240741473068628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_90 : Fills 8 5 5 4 4 12 9 :=
  @Fills.splitA 4 4 5 5 1 3 4 6 6 6 3 (box_88) (box_89)

private theorem box_91 : Fills 8 10 5 8 6 8 21 :=
  @Fills.splitB 8 5 5 5 4 4 2 4 8 12 9 (box_87) (box_90)

private theorem box_92 : Fills 8 10 10 16 15 14 13 :=
  @Fills.splitC 8 10 5 5 8 8 9 6 6 8 13 (box_86) (box_91)

private theorem box_93 : Fills 8 10 5 8 8 6 22 :=
  @Fills.splitB 8 5 5 5 4 4 4 4 6 11 11 (box_58) (box_58)

private theorem box_94 : Fills 4 5 5 2 6 6 5 :=
  check_sound (decodeTree 8 63 84409821393015303490317937642531702554724887240404756073948384637425156472075140010433404214794486963829782752474260157012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_95 : Fills 8 5 5 4 4 11 11 :=
  @Fills.splitA 4 4 5 5 2 2 4 6 5 5 6 (box_94) (box_94.swap23)

private theorem box_96 : Fills 3 5 5 3 4 4 2 :=
  check_sound (decodeTree 8 63 27662067011534939520521172251642977913896564043286130991843625178601044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_97 : Fills 5 5 5 0 7 8 10 :=
  check_sound (decodeTree 8 63 8976819801993445187808294677292492524658246300444973831306023614710769040908340643912151492213231695380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_98 : Fills 8 5 5 3 4 12 12 :=
  @Fills.splitA 3 5 5 5 3 0 4 4 8 2 10 (box_96) (box_97)

private theorem box_99 : Fills 8 10 5 7 8 8 23 :=
  @Fills.splitB 8 5 5 5 4 3 4 4 8 11 12 (box_95) (box_98)

private theorem box_100 : Fills 8 10 10 15 16 14 15 :=
  @Fills.splitC 8 10 5 5 8 7 8 8 6 8 15 (box_93) (box_99)

private theorem box_101 : Fills 16 10 10 31 0 28 28 :=
  @Fills.splitA 8 8 10 10 16 15 0 14 14 13 15 (box_92) (box_100)

private theorem box_102 : Fills 16 19 10 59 0 0 53 :=
  @Fills.splitB 16 9 10 10 28 31 0 0 0 25 28 (box_82.swap23) (box_101)

private theorem box_103 : Fills 16 19 19 112 0 0 0 :=
  @Fills.splitC 16 19 9 10 53 59 0 0 0 0 0 (box_83) (box_102)

private theorem box_104 : Fills 4 5 6 2 6 7 6 :=
  check_sound (decodeTree 8 63 322614773687974253912991603716817559818003610530251868770674113191823677850623848776354594048569506271536503769911900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_105 : Fills 8 5 6 4 4 14 12 :=
  @Fills.splitA 4 4 5 6 2 2 4 7 7 6 6 (box_104) (box_104)

private theorem box_106 : Fills 4 5 6 2 8 6 6 :=
  check_sound (decodeTree 8 63 399377745613333528179516210497927325468094380112353897097778899270987449672273285449907844634659827195384468952295068160206945365730606654797916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_107 : Fills 4 5 6 3 7 7 3 :=
  check_sound (decodeTree 8 63 163918504771211456313368137344580269099193794154821425919796643143846191582023687414817122726935524669294056649383330972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_108 : Fills 8 5 6 5 5 13 9 :=
  @Fills.splitA 4 4 5 6 2 3 5 6 7 6 3 (box_106) (box_107)

private theorem box_109 : Fills 8 10 6 9 9 9 21 :=
  @Fills.splitB 8 5 5 6 4 5 4 5 9 12 9 (box_105) (box_108)

private theorem box_110 : Fills 16 10 6 18 0 18 42 :=
  @Fills.splitA 8 8 10 6 9 9 0 9 9 21 21 (box_109) (box_109)

private theorem box_111 : Fills 4 5 6 1 6 7 8 :=
  check_sound (decodeTree 8 63 215154238421551834301866176914296193917647238064485403024537840302752754639754685645311130291768212360420645804172886273000551916010087179551160103974053396).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 4 5 6 3 4 7 5 :=
  check_sound (decodeTree 8 63 84571212626027426988003897689425849179078924566482439172829263408757368722566743659717218662151713984781837950487689275036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_113 : Fills 8 5 6 4 3 14 13 :=
  @Fills.splitA 4 4 5 6 1 3 3 7 7 8 5 (box_111) (box_112)

private theorem box_114 : Fills 4 5 6 1 10 5 7 :=
  check_sound (decodeTree 8 63 42391828542668644826547299528465761895520254583468086063500915659184859876116141440001055055113695668892497785984661949368348).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_115 : Fills 4 5 6 4 7 8 0 :=
  check_sound (decodeTree 8 63 34185586648373281103413524789836850638379648781438627328079417711415457657128732723294184246204508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_116 : Fills 8 5 6 5 6 13 7 :=
  @Fills.splitA 4 4 5 6 1 4 6 5 8 7 0 (box_114) (box_115)

private theorem box_117 : Fills 8 10 6 9 9 9 20 :=
  @Fills.splitB 8 5 5 6 4 5 3 6 9 13 7 (box_113) (box_116)

private theorem box_118 : Fills 16 10 6 18 0 18 41 :=
  @Fills.splitA 8 8 10 6 9 9 0 9 9 20 21 (box_117) (box_109)

private theorem box_119 : Fills 16 20 6 36 0 0 83 :=
  @Fills.splitB 16 10 10 6 18 18 0 0 0 42 41 (box_110) (box_118)

private theorem box_120 : Fills 4 5 7 2 8 9 5 :=
  check_sound (decodeTree 8 63 27391837132395345512766274579269552587658836065569446814893477372048359899709208674200445595866140959421899476790043139430875497945748391108147306476193372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_121 : Fills 4 5 7 3 7 7 5 :=
  check_sound (decodeTree 8 63 104491566209393860665383576404981639010901570454122292177775117274960081986955759231176035425890224855768274235754982457022189269528443306855065309788).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_122 : Fills 8 5 7 5 5 16 10 :=
  @Fills.splitA 4 4 5 7 2 3 5 9 7 5 5 (box_120) (box_121)

private theorem box_123 : Fills 8 10 7 10 10 11 20 :=
  @Fills.splitB 8 5 5 7 5 5 5 5 11 10 10 (box_122) (box_122)

private theorem box_124 : Fills 4 5 7 3 9 7 4 :=
  check_sound (decodeTree 8 63 27391837132395345513130403744859041923347752272612738676301140653764722156235174989322033188416399999931205210459717640005267496867752011747272365865289308).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_125 : Fills 8 5 7 6 6 14 8 :=
  @Fills.splitA 4 4 5 7 3 3 6 7 7 4 4 (box_124) (box_124)

private theorem box_126 : Fills 4 5 3 1 4 3 7 :=
  check_sound (decodeTree 8 63 55185496452326068581811860932200603504097247374213787841172563637267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_127 : Fills 4 5 7 2 8 8 6 :=
  @Fills.splitC 4 5 3 4 1 1 4 4 3 5 6 (box_126) (box_13)

private theorem box_128 : Fills 8 5 7 5 5 15 11 :=
  @Fills.splitA 4 4 5 7 2 3 5 8 7 6 5 (box_127) (box_121)

private theorem box_129 : Fills 8 10 7 11 11 9 19 :=
  @Fills.splitB 8 5 5 7 6 5 6 5 9 8 11 (box_125) (box_128)

private theorem box_130 : Fills 8 10 14 21 21 20 9 :=
  @Fills.splitC 8 10 7 7 10 11 10 11 11 9 9 (box_123) (box_129)

private theorem box_131 : Fills 8 5 4 2 3 10 14 :=
  @Fills.splitA 4 4 5 4 1 1 3 5 5 7 7 (box_13) (box_13)

private theorem box_132 : Fills 8 5 8 4 6 20 12 :=
  @Fills.splitC 8 5 4 4 2 2 3 3 10 10 12 (box_131) (box_131)

private theorem box_133 : Fills 8 5 8 8 6 16 5 :=
  @Fills.splitC 8 5 4 4 4 4 3 3 8 8 5 (box_53) (box_53)

private theorem box_134 : Fills 8 10 8 12 12 12 17 :=
  @Fills.splitB 8 5 5 8 4 8 6 6 12 12 5 (box_132) (box_133)

private theorem box_135 : Fills 8 10 14 21 21 21 8 :=
  @Fills.splitC 8 10 6 8 9 12 9 12 9 12 8 (box_117) (box_134)

private theorem box_136 : Fills 16 10 14 42 0 41 17 :=
  @Fills.splitA 8 8 10 14 21 21 0 20 21 9 8 (box_130) (box_135)

private theorem box_137 : Fills 4 5 3 1 2 3 9 :=
  check_sound (decodeTree 8 63 210113443246432251029655456320664743845753497061452802228306451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_138 : Fills 4 5 4 2 3 3 8 :=
  check_sound (decodeTree 8 63 17874474947451059753861343942423325576202294265666439925039113706303086636539886598409797609829577299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_139 : Fills 4 5 7 3 5 6 7 :=
  @Fills.splitC 4 5 3 4 1 2 2 3 3 3 7 (box_137) (box_138)

private theorem box_140 : Fills 4 5 7 3 5 10 4 :=
  check_sound (decodeTree 8 63 27392553152287695390168408209597476721635378901470153301744059476702877624655635554789079954674073163503523497144900515028433979237014545308951031583458908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_141 : Fills 8 5 7 6 2 16 11 :=
  @Fills.splitA 4 4 5 7 3 3 2 6 10 7 4 (box_139) (box_140)

private theorem box_142 : Fills 8 5 7 4 6 18 10 :=
  @Fills.splitA 4 4 5 7 2 2 6 9 9 5 5 (box_120) (box_120)

private theorem box_143 : Fills 8 10 7 10 8 12 21 :=
  @Fills.splitB 8 5 5 7 6 4 2 6 12 11 10 (box_141) (box_142)

private theorem box_144 : Fills 4 5 7 2 9 4 8 :=
  check_sound (decodeTree 8 63 104494297608519714916493538183608142471998737717944256407118088382352739884904351671000484330756864749447875451105127423549780730530028366426846901340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_145 : Fills 4 5 7 3 8 9 3 :=
  check_sound (decodeTree 8 63 6252644369384500830600260422163490597062716370219986207125936860942232457934922431892200835781406195485775616289473047116607653270856039381198364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_146 : Fills 8 5 7 5 6 13 11 :=
  @Fills.splitA 4 4 5 7 2 3 6 4 9 8 3 (box_144) (box_145)

private theorem box_147 : Fills 4 5 7 2 10 6 6 :=
  check_sound (decodeTree 8 63 27391837132395344210266312253107506776873781285125434160650680342927135732388530560261889197796352849651213289733166507434559770380989348534668648073775132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_148 : Fills 8 5 7 5 7 13 10 :=
  @Fills.splitA 4 4 5 7 2 3 7 6 7 6 4 (box_147) (box_124)

private theorem box_149 : Fills 8 10 7 10 13 8 21 :=
  @Fills.splitB 8 5 5 7 5 5 6 7 8 11 10 (box_146) (box_148)

private theorem box_150 : Fills 8 10 14 20 21 20 11 :=
  @Fills.splitC 8 10 7 7 10 10 8 13 12 8 11 (box_143) (box_149)

private theorem box_151 : Fills 4 5 7 2 9 7 6 :=
  check_sound (decodeTree 8 63 215154238421551834301866176914296193917647238064485403024537840302752746019161476393638317426596017188692315934736970291916019314950549088634072455057091164).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_152 : Fills 8 5 7 5 6 16 9 :=
  @Fills.splitA 4 4 5 7 2 3 6 7 9 6 3 (box_151) (box_145)

private theorem box_153 : Fills 8 10 7 10 11 11 19 :=
  @Fills.splitB 8 5 5 7 5 5 6 5 11 9 10 (box_152) (box_122)

private theorem box_154 : Fills 4 5 7 3 9 11 1 :=
  check_sound (decodeTree 8 63 104491566078537814356208501687451172204119295016334432813238097621156221323809809908559470414654387720699796557471299098477765676467223089162903738460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_155 : Fills 8 5 7 5 7 17 7 :=
  @Fills.splitA 4 4 5 7 2 3 7 6 11 6 1 (box_147) (box_154)

private theorem box_156 : Fills 8 10 7 11 9 11 18 :=
  @Fills.splitB 8 5 5 7 6 5 2 7 11 11 7 (box_141) (box_155)

private theorem box_157 : Fills 8 10 14 21 20 22 8 :=
  @Fills.splitC 8 10 7 7 10 11 11 9 11 11 8 (box_153) (box_156)

private theorem box_158 : Fills 16 10 14 41 0 42 19 :=
  @Fills.splitA 8 8 10 14 20 21 0 20 22 11 8 (box_150) (box_157)

private theorem box_159 : Fills 16 20 14 83 0 0 36 :=
  @Fills.splitB 16 10 10 14 42 41 0 0 0 17 19 (box_136) (box_158)

private theorem box_160 : Fills 16 20 20 119 0 0 0 :=
  @Fills.splitC 16 20 6 14 36 83 0 0 0 0 0 (box_119) (box_159)

private theorem box_161 : Fills 8 10 4 6 6 6 23 :=
  @Fills.splitB 8 5 5 4 2 4 3 3 6 14 9 (box_131) (box_53)

private theorem box_162 : Fills 8 10 10 15 15 15 14 :=
  @Fills.splitC 8 10 4 6 6 9 6 9 6 9 14 (box_161) (box_117)

private theorem box_163 : Fills 16 10 10 30 0 30 28 :=
  @Fills.splitA 8 8 10 10 15 15 0 15 15 14 14 (box_162) (box_162)

private theorem box_164 : Fills 8 5 5 3 4 11 13 :=
  check_sound (decodeTree 8 63 13756936317711566109587381034421782083039102529171525354931821830685144622097745115281423454453139663530061846949922742465496317608826510099917225209388218074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_165 : Fills 8 5 10 7 6 23 9 :=
  @Fills.splitC 8 5 5 5 4 3 2 4 12 11 9 (box_87) (box_164)

private theorem box_166 : Fills 4 6 5 2 8 7 4 :=
  check_sound (decodeTree 8 63 1228324565334884281192337540306364200069674838684104999183317754155686247550154361123274034276915318392611285083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_167 : Fills 8 6 5 4 6 9 14 :=
  @Fills.splitA 4 4 6 5 2 2 6 2 7 10 4 (box_44.swap12) (box_166)

private theorem box_168 : Fills 8 6 10 8 9 22 10 :=
  @Fills.splitC 8 6 5 5 4 4 3 6 13 9 10 (box_113.swap23) (box_167)

private theorem box_169 : Fills 8 11 10 15 15 15 19 :=
  @Fills.splitB 8 5 6 10 7 8 6 9 15 9 10 (box_165) (box_168)

private theorem box_170 : Fills 16 11 10 30 0 30 38 :=
  @Fills.splitA 8 8 11 10 15 15 0 15 15 19 19 (box_169) (box_169)

private theorem box_171 : Fills 16 21 10 60 0 0 66 :=
  @Fills.splitB 16 10 11 10 30 30 0 0 0 28 38 (box_163) (box_170)

private theorem box_172 : Fills 8 5 6 5 5 11 10 :=
  @Fills.splitA 4 4 5 6 2 3 5 4 7 7 3 (box_166.swap23) (box_107)

private theorem box_173 : Fills 8 10 6 10 10 6 20 :=
  @Fills.splitB 8 5 5 6 5 5 5 5 6 10 10 (box_172) (box_172)

private theorem box_174 : Fills 8 10 11 17 16 15 13 :=
  @Fills.splitC 8 10 5 6 7 10 6 10 9 6 13 (box_165.swap23) (box_173)

private theorem box_175 : Fills 8 5 5 3 4 14 10 :=
  @Fills.splitA 3 5 5 5 3 0 4 4 10 2 8 (box_96) (box_97.swap23)

private theorem box_176 : Fills 8 10 5 7 6 10 21 :=
  @Fills.splitB 8 5 5 5 4 3 2 4 10 11 10 (box_69.swap23) (box_175)

private theorem box_177 : Fills 4 4 6 2 7 5 4 :=
  check_sound (decodeTree 8 63 17908183640268541578365816917273969476472704491540409026918278699067277431010485922363565634983929948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_178 : Fills 4 4 6 2 7 8 2 :=
  check_sound (decodeTree 8 63 1230636995428871919911862659633158483655825608696760840609951473918448642912510016013410675289310129069939611676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_179 : Fills 8 4 6 4 5 13 6 :=
  @Fills.splitA 4 4 4 6 2 2 5 5 8 4 2 (box_177) (box_178)

private theorem box_180 : Fills 4 6 6 1 10 6 9 :=
  check_sound (decodeTree 8 63 1520592160646915943892869593544940133356076484449823686362185577690415935942154696853369825598173244669893060643210937994513303391748078620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_181 : Fills 4 6 6 4 7 6 4 :=
  check_sound (decodeTree 8 63 22169835962637333820343293755896791401304952260588175951608067131130333223756994243427655980648512891823614851376639622391900828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_182 : Fills 8 6 6 5 6 12 13 :=
  @Fills.splitA 4 4 6 6 1 4 6 6 6 9 4 (box_180) (box_181)

private theorem box_183 : Fills 8 10 6 9 11 8 19 :=
  @Fills.splitB 8 4 6 6 4 5 5 6 8 6 13 (box_179) (box_182)

private theorem box_184 : Fills 8 10 11 16 17 18 12 :=
  @Fills.splitC 8 10 5 6 7 9 6 11 10 8 12 (box_176) (box_183)

private theorem box_185 : Fills 16 10 11 33 0 33 25 :=
  @Fills.splitA 8 8 10 11 17 16 0 15 18 13 12 (box_174) (box_184)

private theorem box_186 : Fills 5 5 5 0 4 10 11 :=
  check_sound (decodeTree 8 63 173715594377502497755174453425932449294068281437966382215353785264085898400460404877257411278985145124885511161027455951359853587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_187 : Fills 5 6 5 5 5 5 5 :=
  check_sound (decodeTree 8 63 5800428130873922224004814481477297867595370754976292465412350339930439089024685223927177747777444661915705416929370990177405104707611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_188 : Fills 5 11 5 5 9 5 16 :=
  @Fills.splitB 5 5 6 5 0 5 4 5 5 11 5 (box_186) (box_187)

private theorem box_189 : Fills 5 5 2 1 1 3 10 :=
  check_sound (decodeTree 8 63 801519171758684452207627025419501418832140193245111607315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_190 : Fills 5 5 4 2 3 5 9 :=
  check_sound (decodeTree 8 63 9647817530505646198399614315954544693095187472223599069504892799211723431663260437410798304449881108715697411667).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_191 : Fills 5 5 6 3 4 8 8 :=
  @Fills.splitC 5 5 2 4 1 2 1 3 3 5 8 (box_189) (box_190)

private theorem box_192 : Fills 5 6 3 2 6 2 8 :=
  check_sound (decodeTree 8 63 515226891980923019998185961524082529194849032861164265301860723620965114641744651035952731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_193 : Fills 5 6 3 1 3 6 9 :=
  check_sound (decodeTree 8 63 498315498741786039776707305425167513504817459016650258066156625038585325241855308801043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_194 : Fills 5 6 6 3 9 8 7 :=
  @Fills.splitC 5 6 3 3 2 1 6 3 2 6 7 (box_192) (box_193)

private theorem box_195 : Fills 5 11 6 6 13 5 15 :=
  @Fills.splitB 5 5 6 6 3 3 4 9 5 8 7 (box_191) (box_194)

private theorem box_196 : Fills 5 11 11 11 22 10 10 :=
  @Fills.splitC 5 11 5 6 5 6 9 13 5 5 10 (box_188) (box_195)

private theorem box_197 : Fills 5 5 4 1 3 5 12 :=
  check_sound (decodeTree 8 63 68185710211022138882333762692878880942059683303289534008007202218544470832819884897609504616467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_198 : Fills 11 5 4 3 1 15 20 :=
  @Fills.splitA 5 6 5 4 1 2 1 5 10 12 8 (box_197) (box_44.swap23)

private theorem box_199 : Fills 6 6 4 2 4 8 11 :=
  check_sound (decodeTree 8 63 321997912511193472145359780100708272539103188651251330195694535067842844570134659381938511342455966427078371463492187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_200 : Fills 11 6 4 3 3 15 21 :=
  @Fills.splitA 5 6 6 4 1 2 3 7 8 10 11 (box_114.swap13.swap12) (box_199)

private theorem box_201 : Fills 11 11 4 6 4 12 41 :=
  @Fills.splitB 11 5 6 4 3 3 1 3 12 20 21 (box_198) (box_200)

private theorem box_202 : Fills 5 5 2 2 0 2 10 :=
  check_sound (decodeTree 8 63 801519171758684414096147314031835348507932651629482434579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_203 : Fills 5 5 5 0 8 5 12 :=
  check_sound (decodeTree 8 63 662833794084482896457711068837706399574052489050630554097728077787227321058435172359800688016037303604826160154237557429779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_204 : Fills 5 5 7 2 8 7 10 :=
  @Fills.splitC 5 5 2 5 2 0 0 8 2 5 10 (box_202) (box_203)

private theorem box_205 : Fills 6 5 7 5 5 13 5 :=
  @Fills.splitC 6 5 3 4 2 3 2 3 6 7 5 (box_192.swap12) (box_107.swap13)

private theorem box_206 : Fills 11 5 7 7 3 20 15 :=
  @Fills.splitA 5 6 5 7 2 5 3 7 13 10 5 (box_204) (box_205)

private theorem box_207 : Fills 5 6 3 0 3 6 13 :=
  check_sound (decodeTree 8 63 2043019415553282502609169684752044033362518684346466942678124616789363340306249256985511451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_208 : Fills 5 6 4 3 7 1 10 :=
  check_sound (decodeTree 8 63 992232681989051925657720768733595086053783555507375683684700057270216347248384107675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_209 : Fills 5 6 7 3 10 7 10 :=
  @Fills.splitC 5 6 3 4 0 3 3 7 6 1 10 (box_207) (box_208)

private theorem box_210 : Fills 6 6 3 3 3 4 9 :=
  check_sound (decodeTree 8 63 140326339616402169248344295279442105579576109296501688605637133294668638612336413674721575992304411355).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_211 : Fills 6 6 4 3 4 7 9 :=
  check_sound (decodeTree 8 63 1520592149596852446111910416454326960239265946499215470084874838180793676676589082655485659781411004933122953928199328941962570221275140763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_212 : Fills 6 6 7 6 7 11 6 :=
  @Fills.splitC 6 6 3 4 3 3 3 4 4 7 6 (box_210) (box_211)

private theorem box_213 : Fills 11 6 7 9 4 18 16 :=
  @Fills.splitA 5 6 6 7 3 6 4 7 11 10 6 (box_209) (box_212)

private theorem box_214 : Fills 11 11 7 16 7 11 31 :=
  @Fills.splitB 11 5 6 7 7 9 3 4 11 15 16 (box_206) (box_213)

private theorem box_215 : Fills 11 11 11 22 11 23 25 :=
  @Fills.splitC 11 11 4 7 6 16 4 7 12 11 25 (box_201) (box_214)

private theorem box_216 : Fills 16 11 11 33 0 33 35 :=
  @Fills.splitA 5 11 11 11 11 22 0 10 23 10 25 (box_196) (box_215)

private theorem box_217 : Fills 16 21 11 66 0 0 60 :=
  @Fills.splitB 16 10 11 11 33 33 0 0 0 25 35 (box_185) (box_216)

private theorem box_218 : Fills 16 21 21 126 0 0 0 :=
  @Fills.splitC 16 21 10 11 60 66 0 0 0 0 0 (box_171) (box_217)

private theorem box_219 : Fills 4 6 5 2 6 5 8 :=
  check_sound (decodeTree 8 63 42970574974838506845557168171484798998801525048776239899573727314504904166748223673648708179204509471392079896233237486913115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_220 : Fills 8 6 5 4 4 11 15 :=
  @Fills.splitA 4 4 6 5 2 2 4 6 5 7 8 (box_104.swap23) (box_219)

private theorem box_221 : Fills 8 11 5 8 8 7 26 :=
  @Fills.splitB 8 5 6 5 4 4 4 4 7 11 15 (box_95) (box_220)

private theorem box_222 : Fills 8 11 6 9 9 9 25 :=
  @Fills.splitB 8 5 6 6 4 5 3 6 9 13 12 (box_113) (box_182.swap23)

private theorem box_223 : Fills 8 11 11 17 17 16 17 :=
  @Fills.splitC 8 11 5 6 8 9 8 9 7 9 17 (box_221) (box_222)

private theorem box_224 : Fills 16 11 11 34 0 33 33 :=
  @Fills.splitA 8 8 11 11 17 17 0 16 17 17 16 (box_223) (box_223.swap23)

private theorem box_225 : Fills 5 5 5 0 5 10 10 :=
  check_sound (decodeTree 8 63 6252644368975587848352324361689700731047492356971666262601769841086507578124594631396582574981040891832378162017750790579589519723047722162963476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_226 : Fills 5 11 5 5 10 5 15 :=
  @Fills.splitB 5 5 6 5 0 5 5 5 5 10 5 (box_225) (box_187)

private theorem box_227 : Fills 5 5 6 3 3 9 8 :=
  check_sound (decodeTree 8 63 945376663491932238632393570326955491452189697016728914235767768006422974873718811545416121053879932716715492302189077038143444395294797949205514996655767723277994799700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_228 : Fills 5 6 6 3 9 9 6 :=
  check_sound (decodeTree 8 63 54259724723779172944888573954875351345932367218011489417015505576405131587509198254604076105842412459807320540630456385718826958908674550582300143080298140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_229 : Fills 5 11 6 6 12 6 14 :=
  @Fills.splitB 5 5 6 6 3 3 3 9 6 8 6 (box_227) (box_228)

private theorem box_230 : Fills 5 11 11 11 22 11 9 :=
  @Fills.splitC 5 11 5 6 5 6 10 12 5 6 9 (box_226) (box_229)

private theorem box_231 : Fills 16 11 11 33 0 34 34 :=
  @Fills.splitA 5 11 11 11 11 22 0 11 23 9 25 (box_230) (box_215)

private theorem box_232 : Fills 16 22 11 67 0 0 67 :=
  @Fills.splitB 16 11 11 11 34 33 0 0 0 33 34 (box_224) (box_231)

private theorem box_233 : Fills 16 22 22 134 0 0 0 :=
  @Fills.splitC 16 22 11 11 67 67 0 0 0 0 0 (box_232) (box_232)

private theorem box_234 : Fills 4 6 4 1 4 4 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338884690479095970260511707367507374675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_235 : Fills 4 6 4 1 4 6 8 :=
  check_sound (decodeTree 8 63 9645468986943556418257211617156737827407583147750852239752386163053520950315166187225212070789178508577061085779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_236 : Fills 8 6 4 2 3 10 19 :=
  @Fills.splitA 4 4 6 4 1 1 3 4 6 11 8 (box_234) (box_235)

private theorem box_237 : Fills 8 6 8 4 6 20 17 :=
  @Fills.splitC 8 6 4 4 2 2 3 3 10 10 17 (box_236) (box_236)

private theorem box_238 : Fills 4 6 4 2 4 4 8 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911852419108884918172875873694871892274730414106694729384439192611645627288554596136672947749979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_239 : Fills 4 6 4 2 4 6 5 :=
  check_sound (decodeTree 8 63 84409821391787892410648920347510640222242542758606327297556954917344919429838825959711926411276269604106068842875493958683).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_240 : Fills 8 6 4 4 2 10 13 :=
  @Fills.splitA 4 4 6 4 2 2 2 4 6 8 5 (box_238) (box_239)

private theorem box_241 : Fills 8 6 8 8 7 16 9 :=
  @Fills.splitC 8 6 4 4 4 4 5 2 6 10 9 (box_179.swap23) (box_240)

private theorem box_242 : Fills 8 12 8 12 13 12 26 :=
  @Fills.splitB 8 6 6 8 4 8 6 7 12 17 9 (box_237) (box_241)

private theorem box_243 : Fills 4 6 4 1 5 6 7 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186593311850341213837595332444735668071674670996799453606521497071786356735642047571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_244 : Fills 8 6 4 3 3 10 15 :=
  @Fills.splitA 4 4 6 4 2 1 3 4 6 8 7 (box_238) (box_243)

private theorem box_245 : Fills 8 6 8 6 6 20 12 :=
  @Fills.splitC 8 6 4 4 3 3 3 3 10 10 12 (box_244) (box_244)

private theorem box_246 : Fills 4 6 4 2 5 4 8 :=
  check_sound (decodeTree 8 63 662995184700635852867565525909370297011590141998397608894013139566800695041091939231169911633766829306059234414204369388635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_247 : Fills 4 6 4 2 5 5 7 :=
  check_sound (decodeTree 8 63 84409821391787896997786136432461999837004364685839856993294109843426875094328394749802746103614915791962306125031373685851).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_248 : Fills 8 6 4 4 3 9 15 :=
  @Fills.splitA 4 4 6 4 2 2 3 4 5 8 7 (box_246) (box_247)

private theorem box_249 : Fills 4 6 4 2 4 5 7 :=
  check_sound (decodeTree 8 63 3784968360144990026238884301403756968406511963065173148038157279460550477763611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_250 : Fills 4 6 4 1 5 5 9 :=
  check_sound (decodeTree 8 63 1228292457877155155595301807036155614030046910072847197117439634222865636716705892420742810600017000320666854427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_251 : Fills 8 6 4 3 3 10 16 :=
  @Fills.splitA 4 4 6 4 2 1 3 5 5 7 9 (box_249) (box_250)

private theorem box_252 : Fills 8 6 8 7 6 19 12 :=
  @Fills.splitC 8 6 4 4 4 3 3 3 9 10 12 (box_248) (box_251)

private theorem box_253 : Fills 8 12 8 13 12 13 24 :=
  @Fills.splitB 8 6 6 8 6 7 6 6 13 12 12 (box_245) (box_252)

private theorem box_254 : Fills 16 12 8 25 0 25 50 :=
  @Fills.splitA 8 8 12 8 12 13 0 12 13 26 24 (box_242) (box_253)

private theorem box_255 : Fills 8 6 4 4 3 9 14 :=
  @Fills.splitA 4 4 6 4 2 2 3 4 5 7 7 (box_177.swap13.swap12) (box_247)

private theorem box_256 : Fills 8 6 8 7 6 19 11 :=
  @Fills.splitC 8 6 4 4 4 3 3 3 9 10 11 (box_255) (box_244)

private theorem box_257 : Fills 8 12 8 13 12 13 23 :=
  @Fills.splitB 8 6 6 8 6 7 6 6 13 12 11 (box_245) (box_256)

private theorem box_258 : Fills 16 12 8 25 0 25 49 :=
  @Fills.splitA 8 8 12 8 12 13 0 12 13 26 23 (box_242) (box_257)

private theorem box_259 : Fills 16 24 8 50 0 0 99 :=
  @Fills.splitB 16 12 12 8 25 25 0 0 0 50 49 (box_254) (box_258)

private theorem box_260 : Fills 4 6 3 0 3 5 10 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292911227580896051369738724878918675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_261 : Fills 4 6 4 1 6 4 9 :=
  check_sound (decodeTree 8 63 662992972196502950005513368571663137642603447526078334362496339966421833017298936433958925033803264384870359222396507530323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_262 : Fills 4 6 7 1 9 9 9 :=
  @Fills.splitC 4 6 3 4 0 1 3 6 5 4 9 (box_260) (box_261)

private theorem box_263 : Fills 4 6 3 1 4 4 7 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378368625751151668202790446789370899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_264 : Fills 4 6 4 2 3 6 6 :=
  check_sound (decodeTree 8 63 84409821390735749347173510347373712663809264504179666869895048172169159587926717482700913587049375315494519308776502871067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_265 : Fills 4 6 7 3 7 10 5 :=
  @Fills.splitC 4 6 3 4 1 2 4 3 4 6 5 (box_263) (box_264)

private theorem box_266 : Fills 8 6 7 4 6 19 14 :=
  @Fills.splitA 4 4 6 7 1 3 6 9 10 9 5 (box_262) (box_265)

private theorem box_267 : Fills 4 6 3 2 5 1 8 :=
  check_sound (decodeTree 8 63 801519177444864305424239016387267656208865058489687954971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_268 : Fills 4 6 7 4 9 5 6 :=
  @Fills.splitC 4 6 3 4 2 2 5 4 1 4 6 (box_267) (box_238)

private theorem box_269 : Fills 4 6 3 2 2 5 4 :=
  check_sound (decodeTree 8 63 55079978467079096841865827318027126746434107159579771085430634979931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_270 : Fills 4 6 4 3 6 4 3 :=
  check_sound (decodeTree 8 63 84407608886450187777148423539788125219173466683042673776291918003124262918669821919639846448599159539235998216887401583699).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_271 : Fills 4 6 7 5 8 9 1 :=
  @Fills.splitC 4 6 3 4 2 3 2 6 5 4 1 (box_269) (box_270)

private theorem box_272 : Fills 8 6 7 9 4 14 7 :=
  @Fills.splitA 4 4 6 7 4 5 4 5 9 6 1 (box_268) (box_271)

private theorem box_273 : Fills 8 12 7 13 10 10 21 :=
  @Fills.splitB 8 6 6 7 4 9 6 4 10 14 7 (box_266) (box_272)

private theorem box_274 : Fills 4 6 3 1 4 2 11 :=
  check_sound (decodeTree 8 63 6295494683995942653715500067708711355288102697755480774171).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_275 : Fills 4 6 7 2 8 6 10 :=
  @Fills.splitC 4 6 3 4 1 1 4 4 2 4 10 (box_274) (box_234)

private theorem box_276 : Fills 4 6 3 2 2 3 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378367991923433702448864288395833427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_277 : Fills 4 6 7 4 6 7 6 :=
  @Fills.splitC 4 6 3 4 2 2 2 4 3 4 6 (box_276) (box_238)

private theorem box_278 : Fills 8 6 7 6 4 13 16 :=
  @Fills.splitA 4 4 6 7 2 4 4 6 7 10 6 (box_275) (box_277)

private theorem box_279 : Fills 4 6 3 0 6 3 10 :=
  check_sound (decodeTree 8 63 408030005747829701230721689137336577026654450334769319859739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_280 : Fills 4 6 7 1 12 7 9 :=
  @Fills.splitC 4 6 3 4 0 1 6 6 3 4 9 (box_279) (box_261)

private theorem box_281 : Fills 4 6 7 3 10 8 5 :=
  @Fills.splitC 4 6 3 4 1 2 4 6 4 4 5 (box_263) (box_41.swap12)

private theorem box_282 : Fills 8 6 7 4 9 15 14 :=
  @Fills.splitA 4 4 6 7 1 3 9 7 8 9 5 (box_280) (box_281)

private theorem box_283 : Fills 8 12 7 10 13 9 30 :=
  @Fills.splitB 8 6 6 7 6 4 4 9 9 16 14 (box_278) (box_282)

private theorem box_284 : Fills 16 12 7 23 0 19 51 :=
  @Fills.splitA 8 8 12 7 13 10 0 10 9 21 30 (box_273) (box_283)

private theorem box_285 : Fills 8 6 4 4 4 8 12 :=
  @Fills.splitA 4 4 6 4 2 2 4 4 4 6 6 (box_41.swap12) (box_41.swap12)

private theorem box_286 : Fills 4 6 5 4 3 6 4 :=
  check_sound (decodeTree 8 63 11264436098641926498703256781639809313144169068924730110027829668569425432843900811248157164377921229043650791139055049707614778459).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_287 : Fills 8 6 5 5 2 14 11 :=
  @Fills.splitA 4 4 6 5 1 4 2 8 6 7 4 (box_111.swap23) (box_286)

private theorem box_288 : Fills 8 6 9 9 6 22 7 :=
  @Fills.splitC 8 6 4 5 4 5 4 2 8 14 7 (box_285) (box_287)

private theorem box_289 : Fills 4 6 5 2 4 8 6 :=
  check_sound (decodeTree 8 63 5811689478589601237000072398345823791586768486516887317736210134611134674936302843900747737502171881368512832758883188804322075489371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_290 : Fills 4 6 5 1 5 7 9 :=
  check_sound (decodeTree 8 63 1520592160646915943892869593544940134475948847023915413602236109202357225200264381016112018511146068276919957365345117550428510125147441179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_291 : Fills 8 6 5 3 3 15 15 :=
  @Fills.splitA 4 4 6 5 2 1 3 8 7 6 9 (box_289) (box_290)

private theorem box_292 : Fills 8 6 9 6 6 25 12 :=
  @Fills.splitC 8 6 4 5 3 3 3 3 10 15 12 (box_244) (box_291)

private theorem box_293 : Fills 8 12 9 15 12 16 19 :=
  @Fills.splitB 8 6 6 9 9 6 6 6 16 7 12 (box_288) (box_292)

private theorem box_294 : Fills 4 6 4 1 5 4 10 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433328250866512816643277281211302728574035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_295 : Fills 8 6 4 2 4 8 20 :=
  @Fills.splitA 4 4 6 4 1 1 4 4 4 10 10 (box_294) (box_294)

private theorem box_296 : Fills 4 6 5 2 3 7 8 :=
  check_sound (decodeTree 8 63 215154238621343836790658369980319503538924867972812172665134994340133193851527320299967427442014402414256693121226006930552579496515436066643896176302764115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_297 : Fills 4 6 5 1 4 6 11 :=
  check_sound (decodeTree 8 63 35245106601927218659645186129491152148218561542402844266182180360890882977023052789464545685547027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_298 : Fills 8 6 5 3 2 13 19 :=
  @Fills.splitA 4 4 6 5 2 1 2 7 6 8 11 (box_296) (box_297)

private theorem box_299 : Fills 8 6 9 5 6 21 17 :=
  @Fills.splitC 8 6 4 5 2 3 4 2 8 13 17 (box_295) (box_298)

private theorem box_300 : Fills 8 6 9 7 9 19 11 :=
  @Fills.splitC 8 6 4 5 3 4 3 6 10 9 11 (box_244) (box_167)

private theorem box_301 : Fills 8 12 9 12 15 14 28 :=
  @Fills.splitB 8 6 6 9 5 7 6 9 14 17 11 (box_299) (box_300)

private theorem box_302 : Fills 16 12 9 27 0 30 47 :=
  @Fills.splitA 8 8 12 9 15 12 0 16 14 19 28 (box_293) (box_301)

private theorem box_303 : Fills 16 12 16 50 0 49 24 :=
  @Fills.splitC 16 12 7 9 23 27 0 0 19 30 24 (box_284) (box_302)

private theorem box_304 : Fills 8 6 4 4 3 8 14 :=
  @Fills.splitA 4 4 6 4 2 2 3 4 4 7 7 (box_177.swap13.swap12) (box_177.swap13.swap12)

private theorem box_305 : Fills 8 6 8 8 6 16 10 :=
  @Fills.splitC 8 6 4 4 4 4 3 3 8 8 10 (box_304) (box_304)

private theorem box_306 : Fills 8 12 8 12 12 12 27 :=
  @Fills.splitB 8 6 6 8 4 8 6 6 12 17 10 (box_237) (box_305)

private theorem box_307 : Fills 8 12 8 12 12 14 24 :=
  @Fills.splitB 8 6 6 8 6 6 6 6 14 12 12 (box_245) (box_245)

private theorem box_308 : Fills 16 12 8 24 0 26 51 :=
  @Fills.splitA 8 8 12 8 12 12 0 12 14 27 24 (box_306) (box_307)

private theorem box_309 : Fills 4 6 4 1 4 5 10 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911852419108884918172875873694871892275515051823618064479918666294765740829241751691371781710875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_310 : Fills 8 6 4 3 2 11 16 :=
  @Fills.splitA 4 4 6 4 2 1 2 6 5 6 10 (box_264) (box_309)

private theorem box_311 : Fills 8 6 4 3 4 8 16 :=
  @Fills.splitA 4 4 6 4 2 1 4 4 4 7 9 (box_177.swap13.swap12) (box_261)

private theorem box_312 : Fills 8 6 8 6 6 19 13 :=
  @Fills.splitC 8 6 4 4 3 3 2 4 11 8 13 (box_310) (box_311)

private theorem box_313 : Fills 8 6 8 7 6 18 11 :=
  @Fills.splitC 8 6 4 4 4 3 3 3 8 10 11 (box_304) (box_244)

private theorem box_314 : Fills 8 12 8 13 12 12 24 :=
  @Fills.splitB 8 6 6 8 6 7 6 6 12 13 11 (box_312) (box_313)

private theorem box_315 : Fills 16 12 8 25 0 24 50 :=
  @Fills.splitA 8 8 12 8 12 13 0 12 12 26 24 (box_242) (box_314)

private theorem box_316 : Fills 16 12 16 49 0 50 26 :=
  @Fills.splitC 16 12 8 8 24 25 0 0 26 24 26 (box_308) (box_315)

private theorem box_317 : Fills 16 24 16 99 0 0 50 :=
  @Fills.splitB 16 12 12 16 50 49 0 0 0 24 26 (box_303) (box_316)

private theorem box_318 : Fills 16 24 24 149 0 0 0 :=
  @Fills.splitC 16 24 8 16 50 99 0 0 0 0 0 (box_259) (box_317)

private theorem box_319 : Fills 4 6 6 2 5 8 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263344150859769168183342783337992918649013302256067134498031181027430298244993628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_320 : Fills 4 6 6 2 5 7 9 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534833859072232786387183042050415254769385327098662915952876071749545271349220401286562132737758804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_321 : Fills 8 6 6 4 3 15 17 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 7 8 9 (box_319) (box_320)

private theorem box_322 : Fills 4 6 2 0 3 3 9 :=
  check_sound (decodeTree 8 63 6295494683185264961659052139736147952397381261279546126867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_323 : Fills 4 6 4 1 7 4 8 :=
  check_sound (decodeTree 8 63 662992972358831864783138073952651789277252615630132730700929019742809885894570226320253489709559406930971032211553591632979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_324 : Fills 4 6 6 1 10 7 8 :=
  @Fills.splitC 4 6 2 4 0 1 3 7 3 4 8 (box_322) (box_323)

private theorem box_325 : Fills 4 6 2 1 2 3 6 :=
  check_sound (decodeTree 8 63 801519177433206595624008715317644366264190180966615564827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_326 : Fills 4 6 4 3 5 4 4 :=
  check_sound (decodeTree 8 63 84407924247996673035729089403124712565536652822271648554336503347570847385715373422544016725750456029696649113652850988115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_327 : Fills 4 6 6 4 7 7 3 :=
  @Fills.splitC 4 6 2 4 1 3 2 5 3 4 3 (box_325) (box_326)

private theorem box_328 : Fills 8 6 6 5 6 14 11 :=
  @Fills.splitA 4 4 6 6 1 4 6 7 7 8 3 (box_324) (box_327)

private theorem box_329 : Fills 8 12 6 9 9 10 28 :=
  @Fills.splitB 8 6 6 6 4 5 3 6 10 17 11 (box_321) (box_328)

private theorem box_330 : Fills 8 12 12 18 18 20 19 :=
  @Fills.splitC 8 12 6 6 9 9 9 9 10 10 19 (box_329) (box_329)

private theorem box_331 : Fills 16 12 12 36 0 39 39 :=
  @Fills.splitA 8 8 12 12 18 18 0 20 19 19 20 (box_330) (box_330.swap23)

private theorem box_332 : Fills 4 3 6 1 3 7 5 :=
  check_sound (decodeTree 8 63 14438885875094057389632520176723385020784385792542016094181668435876463644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_333 : Fills 4 4 6 2 5 6 5 :=
  check_sound (decodeTree 8 63 4694645373827519817823770050171988614695440784762218605032235645254974616651614436046732536039778405700636).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_334 : Fills 4 7 6 3 8 5 10 :=
  @Fills.splitB 4 3 4 6 1 2 3 5 5 5 5 (box_332) (box_333)

private theorem box_335 : Fills 4 3 6 1 4 9 3 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423762926698595053650702398145490171020828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_336 : Fills 4 7 6 3 8 7 7 :=
  @Fills.splitB 4 3 4 6 1 2 4 4 7 3 4 (box_335) (box_238.swap23)

private theorem box_337 : Fills 8 7 6 6 5 12 17 :=
  @Fills.splitA 4 4 7 6 3 3 5 5 7 10 7 (box_334) (box_336)

private theorem box_338 : Fills 4 3 6 1 2 8 5 :=
  check_sound (decodeTree 8 63 3057553014462351726683198013353172484719814002430492).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_339 : Fills 4 4 6 1 6 8 5 :=
  check_sound (decodeTree 8 63 1230641009051449835787158476544243781976840115645593823990192057745827663249199670531331774432393932601310172700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_340 : Fills 4 7 6 2 8 7 10 :=
  @Fills.splitB 4 3 4 6 1 1 2 6 7 5 5 (box_338) (box_339)

private theorem box_341 : Fills 4 3 6 1 3 9 4 :=
  check_sound (decodeTree 8 63 803054666209588592490936002755197165884712395221204558364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_342 : Fills 4 7 6 3 7 7 8 :=
  @Fills.splitB 4 3 4 6 1 2 3 4 7 4 4 (box_341) (box_238.swap23)

private theorem box_343 : Fills 8 7 6 5 5 14 18 :=
  @Fills.splitA 4 4 7 6 2 3 5 7 7 10 8 (box_340) (box_342)

private theorem box_344 : Fills 8 7 12 11 10 26 12 :=
  @Fills.splitC 8 7 6 6 6 5 5 5 12 14 12 (box_337) (box_343)

private theorem box_345 : Fills 8 13 12 20 19 17 22 :=
  @Fills.splitB 8 6 7 12 9 11 9 10 17 10 12 (box_329.swap23) (box_344)

private theorem box_346 : Fills 4 6 6 2 8 6 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263343246230608491002166997063825985922813204066812728249039833929773556878391388).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_347 : Fills 4 6 6 2 8 7 7 :=
  check_sound (decodeTree 8 63 14781638212051222572152949490533923347232184811177936972801742231416368243247338041380887519276078337965687337472201062995766061011212999934156806003606319444337203284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_348 : Fills 8 6 6 4 6 13 15 :=
  @Fills.splitA 4 4 6 6 2 2 6 6 7 8 7 (box_346) (box_347)

private theorem box_349 : Fills 8 6 12 8 9 30 11 :=
  @Fills.splitC 8 6 6 6 4 4 3 6 17 13 11 (box_321.swap23) (box_348)

private theorem box_350 : Fills 4 3 6 2 2 6 4 :=
  check_sound (decodeTree 8 63 55079978466392736013917999941724193185824191544244262673909067166300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_351 : Fills 4 7 6 4 8 4 8 :=
  @Fills.splitB 4 3 4 6 2 2 2 6 4 4 4 (box_350) (box_41.swap13)

private theorem box_352 : Fills 4 7 6 2 10 8 7 :=
  @Fills.splitB 4 3 4 6 1 1 4 6 8 3 4 (box_335) (box_261.swap23)

private theorem box_353 : Fills 8 7 6 6 6 12 15 :=
  @Fills.splitA 4 4 7 6 4 2 6 4 8 8 7 (box_351) (box_352)

private theorem box_354 : Fills 8 7 6 5 5 15 16 :=
  @Fills.splitA 4 4 7 6 1 4 5 9 6 9 7 (box_262.swap23) (box_277.swap23)

private theorem box_355 : Fills 8 7 12 11 11 27 10 :=
  @Fills.splitC 8 7 6 6 6 5 6 5 12 15 10 (box_353) (box_354)

private theorem box_356 : Fills 8 13 12 19 20 19 21 :=
  @Fills.splitB 8 6 7 12 8 11 9 11 19 11 10 (box_349) (box_355)

private theorem box_357 : Fills 16 13 12 39 0 36 43 :=
  @Fills.splitA 8 8 13 12 20 19 0 17 19 22 21 (box_345) (box_356)

private theorem box_358 : Fills 16 25 12 75 0 0 82 :=
  @Fills.splitB 16 12 13 12 36 39 0 0 0 39 43 (box_331) (box_357)

private theorem box_359 : Fills 4 6 6 3 7 7 6 :=
  check_sound (decodeTree 8 63 5800598758085654233863157373765794776282835711675655173272714556750462985086728082710546625797144344606766712366567210851820981040796).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_360 : Fills 8 6 6 5 5 14 13 :=
  @Fills.splitA 4 4 6 6 2 3 5 7 7 7 6 (box_347) (box_359)

private theorem box_361 : Fills 8 13 6 10 10 9 31 :=
  @Fills.splitB 8 6 7 6 5 5 5 5 9 13 18 (box_360) (box_343)

private theorem box_362 : Fills 4 6 7 3 8 8 7 :=
  @Fills.splitC 4 6 3 4 1 2 3 5 4 4 7 (box_341.swap23) (box_246)

private theorem box_363 : Fills 4 6 3 1 3 5 8 :=
  check_sound (decodeTree 8 63 3785067299697740460430275969673516671378550261058868031883403739185475591160859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_364 : Fills 4 6 7 3 8 9 6 :=
  @Fills.splitC 4 6 3 4 1 2 3 5 5 4 6 (box_363) (box_177.swap13.swap12)

private theorem box_365 : Fills 8 6 7 6 5 17 13 :=
  @Fills.splitA 4 4 6 7 3 3 5 8 9 7 6 (box_362) (box_364)

private theorem box_366 : Fills 4 7 3 0 4 5 11 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292951158415520991968392490810684955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_367 : Fills 4 7 4 3 5 3 8 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389029273883919912698163278572626347200158277418102345985027094514634405731082326939252000669303694298858587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_368 : Fills 4 7 7 3 9 8 8 :=
  @Fills.splitC 4 7 3 4 0 3 4 5 5 3 8 (box_366) (box_367)

private theorem box_369 : Fills 4 7 3 1 4 4 10 :=
  check_sound (decodeTree 8 63 140394691458467564404209304189224917159521281162499056150573193319995574313024637805650295649047499803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_370 : Fills 4 7 4 2 5 5 9 :=
  check_sound (decodeTree 8 63 3130897279525999684461487310881951683459170918505730911810331020875670900574338767481503024136890670893413740044811601948620415456460102613746779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_371 : Fills 4 7 7 3 9 9 8 :=
  @Fills.splitC 4 7 3 4 1 2 4 5 4 5 8 (box_369) (box_370)

private theorem box_372 : Fills 8 7 7 6 6 17 16 :=
  @Fills.splitA 4 4 7 7 3 3 6 8 9 8 8 (box_368) (box_371)

private theorem box_373 : Fills 8 13 7 12 11 11 29 :=
  @Fills.splitB 8 6 7 7 6 6 5 6 11 13 16 (box_365) (box_372)

private theorem box_374 : Fills 8 13 13 22 21 20 19 :=
  @Fills.splitC 8 13 6 7 10 12 10 11 9 11 19 (box_361) (box_373)

private theorem box_375 : Fills 4 6 6 1 7 7 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854198999809606125071790473654937375956840911195088688130775405295094710510675287563544958710804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_376 : Fills 4 6 2 1 1 3 8 :=
  check_sound (decodeTree 8 63 801519177433206595624008715317799108769101134976088891419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_377 : Fills 4 6 6 4 4 7 5 :=
  @Fills.splitC 4 6 2 4 1 3 1 3 3 4 5 (box_376) (box_270.swap13)

private theorem box_378 : Fills 8 6 6 5 3 14 15 :=
  @Fills.splitA 4 4 6 6 1 4 3 7 7 10 5 (box_375) (box_377)

private theorem box_379 : Fills 4 3 6 1 5 8 3 :=
  check_sound (decodeTree 8 63 1535547179388214104719670281085764518719862015365902876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_380 : Fills 4 7 6 2 9 7 9 :=
  @Fills.splitB 4 3 4 6 1 1 5 4 7 3 6 (box_379) (box_235.swap23)

private theorem box_381 : Fills 8 7 6 5 6 14 16 :=
  @Fills.splitA 4 4 7 6 2 3 6 7 7 9 7 (box_380) (box_336)

private theorem box_382 : Fills 8 13 6 10 9 9 31 :=
  @Fills.splitB 8 6 7 6 5 5 3 6 9 15 16 (box_378) (box_381)

private theorem box_383 : Fills 4 7 3 0 5 4 12 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211414778327058044034699862509370792865022037542427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_384 : Fills 4 7 4 1 7 4 11 :=
  check_sound (decodeTree 8 63 3130895790278892113704932041407173293988071815440125883897444269324616339212010204028785970376173809954166535341674880425508171930865243083392603).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_385 : Fills 4 7 7 1 12 8 11 :=
  @Fills.splitC 4 7 3 4 0 1 5 7 4 4 11 (box_383) (box_384)

private theorem box_386 : Fills 4 7 3 2 2 4 8 :=
  check_sound (decodeTree 8 63 68316081508154018812841649910633330447600364917605147535818888747649720891190731861921588687451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_387 : Fills 4 7 4 3 6 3 7 :=
  check_sound (decodeTree 8 63 5800446715213800820465583139954447708282230798561357553963364314005977171475508326520130237458179115325283344273492535532559190865499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_388 : Fills 4 7 7 5 8 7 5 :=
  @Fills.splitC 4 7 3 4 2 3 2 6 4 3 5 (box_386) (box_387)

private theorem box_389 : Fills 8 7 7 6 7 15 16 :=
  @Fills.splitA 4 4 7 7 1 5 7 8 7 11 5 (box_385) (box_388)

private theorem box_390 : Fills 8 13 7 11 13 10 30 :=
  @Fills.splitB 8 6 7 7 5 6 6 7 10 14 16 (box_381.swap23) (box_389)

private theorem box_391 : Fills 8 13 13 21 22 19 20 :=
  @Fills.splitC 8 13 6 7 10 11 9 13 9 10 20 (box_382) (box_390)

private theorem box_392 : Fills 16 13 13 43 0 39 39 :=
  @Fills.splitA 8 8 13 13 22 21 0 20 19 19 20 (box_374) (box_391)

private theorem box_393 : Fills 16 25 13 82 0 0 75 :=
  @Fills.splitB 16 12 13 13 39 43 0 0 0 36 39 (box_357.swap23) (box_392)

private theorem box_394 : Fills 16 25 25 157 0 0 0 :=
  @Fills.splitC 16 25 12 13 75 82 0 0 0 0 0 (box_358) (box_393)

private theorem box_395 : Fills 8 13 6 9 9 10 33 :=
  @Fills.splitB 8 6 7 6 4 5 3 6 10 17 16 (box_321) (box_381)

private theorem box_396 : Fills 4 7 4 3 4 3 9 :=
  check_sound (decodeTree 8 63 84407608886450489945169584775052018873824195119806829030463616288513747191683092430019414586000848851824841650067361907803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_397 : Fills 4 7 7 3 9 7 9 :=
  @Fills.splitC 4 7 3 4 0 3 5 4 4 3 9 (box_383) (box_396)

private theorem box_398 : Fills 8 7 7 6 6 15 17 :=
  @Fills.splitA 4 4 7 7 3 3 6 8 7 8 9 (box_368) (box_397)

private theorem box_399 : Fills 8 13 7 11 12 10 31 :=
  @Fills.splitB 8 6 7 7 5 6 6 6 10 14 17 (box_381.swap23) (box_398)

private theorem box_400 : Fills 8 13 13 20 21 20 22 :=
  @Fills.splitC 8 13 6 7 9 11 9 12 10 10 22 (box_395) (box_399)

private theorem box_401 : Fills 8 13 6 10 8 10 30 :=
  @Fills.splitB 8 6 7 6 5 5 3 5 10 14 16 (box_378.swap23) (box_354)

private theorem box_402 : Fills 4 6 3 0 3 4 12 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400880422605406901638124880403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_403 : Fills 4 6 4 1 7 2 11 :=
  check_sound (decodeTree 8 63 9647817528406496394906306362123034919211640204199582895074652371506119728180085593535486145057483008691178976339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_404 : Fills 4 6 7 1 10 6 11 :=
  @Fills.splitC 4 6 3 4 0 1 3 7 4 2 11 (box_402) (box_403)

private theorem box_405 : Fills 4 6 7 4 7 11 2 :=
  @Fills.splitC 4 6 3 4 2 2 2 5 5 6 2 (box_269) (box_239.swap13)

private theorem box_406 : Fills 8 6 7 5 6 17 13 :=
  @Fills.splitA 4 4 6 7 1 4 6 6 11 11 2 (box_404) (box_405)

private theorem box_407 : Fills 8 7 7 6 6 16 16 :=
  @Fills.splitA 4 4 7 7 3 3 6 8 8 8 8 (box_368) (box_368)

private theorem box_408 : Fills 8 13 7 11 12 11 29 :=
  @Fills.splitB 8 6 7 7 5 6 6 6 11 13 16 (box_406) (box_407)

private theorem box_409 : Fills 8 13 13 21 20 21 19 :=
  @Fills.splitC 8 13 6 7 10 11 8 12 10 11 19 (box_401) (box_408)

private theorem box_410 : Fills 16 13 13 41 0 41 41 :=
  @Fills.splitA 8 8 13 13 20 21 0 20 21 22 19 (box_400) (box_409)

private theorem box_411 : Fills 16 26 13 82 0 0 82 :=
  @Fills.splitB 16 13 13 13 41 41 0 0 0 41 41 (box_410) (box_410)

private theorem box_412 : Fills 16 26 26 164 0 0 0 :=
  @Fills.splitC 16 26 13 13 82 82 0 0 0 0 0 (box_411) (box_411)

private theorem box_413 : Fills 8 6 6 4 3 16 16 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 8 8 8 (box_319) (box_319)

private theorem box_414 : Fills 8 13 6 9 8 11 32 :=
  @Fills.splitB 8 6 7 6 4 5 3 5 11 16 16 (box_413) (box_354)

private theorem box_415 : Fills 4 6 7 2 9 8 8 :=
  @Fills.splitC 4 6 3 4 1 1 4 5 3 5 8 (box_335.swap23) (box_250)

private theorem box_416 : Fills 8 6 7 5 6 17 14 :=
  @Fills.splitA 4 4 6 7 2 3 6 8 9 8 6 (box_415) (box_364)

private theorem box_417 : Fills 8 13 7 11 12 11 30 :=
  @Fills.splitB 8 6 7 7 5 6 6 6 11 14 16 (box_416) (box_407)

private theorem box_418 : Fills 8 13 13 20 20 22 21 :=
  @Fills.splitC 8 13 6 7 9 11 8 12 11 11 21 (box_414) (box_417)

private theorem box_419 : Fills 16 13 13 40 0 43 43 :=
  @Fills.splitA 8 8 13 13 20 20 0 22 21 21 22 (box_418) (box_418.swap23)

private theorem box_420 : Fills 4 4 6 1 3 9 6 :=
  check_sound (decodeTree 8 63 9647817530768722838954426605115771002142920988926320945840482158292150687509905085179569748733912736778269860436).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_421 : Fills 4 7 6 2 6 8 10 :=
  @Fills.splitB 4 3 4 6 1 1 3 3 8 4 6 (box_341) (box_420)

private theorem box_422 : Fills 4 3 6 1 2 10 4 :=
  check_sound (decodeTree 8 63 113409928488250668160910421789403165284122493960610014827618828393629700116).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_423 : Fills 4 4 6 2 3 9 4 :=
  check_sound (decodeTree 8 63 84571212626027426988003896686943408216688548269960945497012964206504084772873248482883624690497083969783456100331761026140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_424 : Fills 4 7 6 3 5 8 8 :=
  @Fills.splitB 4 3 4 6 1 2 2 3 8 4 4 (box_422) (box_423)

private theorem box_425 : Fills 8 7 6 5 3 16 18 :=
  @Fills.splitA 4 4 7 6 2 3 3 8 8 10 8 (box_421) (box_424)

private theorem box_426 : Fills 8 7 13 11 9 31 12 :=
  @Fills.splitC 8 7 6 7 5 6 3 6 16 15 12 (box_425) (box_398)

private theorem box_427 : Fills 8 14 13 22 21 20 22 :=
  @Fills.splitB 8 7 7 13 11 11 9 12 20 12 10 (box_426) (box_399.swap23)

private theorem box_428 : Fills 4 7 4 1 5 5 11 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042014911302676391624799027969246362317138720691194767795633052118387190984527875539104287154821562954747998782555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_429 : Fills 4 7 7 1 10 9 11 :=
  @Fills.splitC 4 7 3 4 0 1 5 5 4 5 11 (box_383) (box_428)

private theorem box_430 : Fills 4 7 4 2 5 5 8 :=
  check_sound (decodeTree 8 63 22127030894066839856278166412492724650780040317441579038627988333545612217080970860470112672991634605323138112362445368753542171).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_431 : Fills 4 7 7 4 7 9 6 :=
  @Fills.splitC 4 7 3 4 2 2 2 5 4 5 6 (box_386) (box_430)

private theorem box_432 : Fills 8 7 7 5 6 18 17 :=
  @Fills.splitA 4 4 7 7 1 4 6 9 9 11 6 (box_429) (box_431)

private theorem box_433 : Fills 8 7 13 10 12 31 12 :=
  @Fills.splitC 8 7 6 7 5 5 6 6 13 18 12 (box_406.swap23) (box_432)

private theorem box_434 : Fills 4 7 6 2 7 8 9 :=
  @Fills.splitB 4 3 4 6 1 1 4 3 8 3 6 (box_335) (box_420)

private theorem box_435 : Fills 4 4 6 2 3 8 5 :=
  check_sound (decodeTree 8 63 4685826378905194713744700124435331722851189542700029817223818209856836865360570811363169431229529309434908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_436 : Fills 4 7 6 3 6 7 9 :=
  @Fills.splitB 4 3 4 6 1 2 3 3 7 4 5 (box_341) (box_435)

private theorem box_437 : Fills 8 7 6 5 4 15 18 :=
  @Fills.splitA 4 4 7 6 2 3 4 8 7 9 9 (box_434) (box_436)

private theorem box_438 : Fills 8 7 13 11 10 30 12 :=
  @Fills.splitC 8 7 6 7 5 6 4 6 15 15 12 (box_437) (box_398)

private theorem box_439 : Fills 8 14 13 21 22 20 24 :=
  @Fills.splitB 8 7 7 13 10 11 12 10 20 12 12 (box_433) (box_438)

private theorem box_440 : Fills 16 14 13 43 0 40 46 :=
  @Fills.splitA 8 8 14 13 22 21 0 20 20 22 24 (box_427) (box_439)

private theorem box_441 : Fills 16 27 13 83 0 0 89 :=
  @Fills.splitB 16 13 14 13 40 43 0 0 0 43 46 (box_419) (box_440)

private theorem box_442 : Fills 8 14 7 12 12 10 32 :=
  @Fills.splitB 8 7 7 7 6 6 6 6 10 16 16 (box_407) (box_407)

private theorem box_443 : Fills 3 7 7 1 9 7 8 :=
  check_sound (decodeTree 8 63 22127528057538307099116951903364691603599124232804949144924011743135626892022119711043992607757225193502311576741121551804250652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_444 : Fills 5 7 3 2 3 4 12 :=
  check_sound (decodeTree 8 63 505114787975246102052605167934241215325511375948991323727942112507580712262799463116891).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_445 : Fills 5 7 4 2 3 7 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685969692134895647909573537050069105656200157727376475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_446 : Fills 5 7 7 4 6 11 10 :=
  @Fills.splitC 5 7 3 4 2 2 3 3 4 7 10 (box_444) (box_445)

private theorem box_447 : Fills 8 7 7 5 5 18 18 :=
  @Fills.splitA 3 5 7 7 1 4 5 7 11 8 10 (box_443) (box_446)

private theorem box_448 : Fills 8 14 7 11 11 12 33 :=
  @Fills.splitB 8 7 7 7 6 5 6 5 12 15 18 (box_398.swap23) (box_447)

private theorem box_449 : Fills 8 14 14 23 23 22 21 :=
  @Fills.splitC 8 14 7 7 12 11 12 11 10 12 21 (box_442) (box_448)

private theorem box_450 : Fills 16 14 14 46 0 43 43 :=
  @Fills.splitA 8 8 14 14 23 23 0 22 21 21 22 (box_449) (box_449.swap23)

private theorem box_451 : Fills 16 27 14 89 0 0 83 :=
  @Fills.splitB 16 13 14 14 43 46 0 0 0 40 43 (box_440.swap23) (box_450)

private theorem box_452 : Fills 16 27 27 172 0 0 0 :=
  @Fills.splitC 16 27 13 14 83 89 0 0 0 0 0 (box_441) (box_451)

private theorem box_453 : Fills 8 6 4 3 2 10 17 :=
  @Fills.splitA 4 4 6 4 2 1 2 4 6 9 8 (box_423.swap23) (box_235)

private theorem box_454 : Fills 4 6 5 2 5 4 10 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718194572466133733706596440103970088229565656093273894302844162759100695538035518455047707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_455 : Fills 8 6 5 3 4 12 17 :=
  @Fills.splitA 4 4 6 5 2 1 4 4 8 10 7 (box_454) (box_111.swap23)

private theorem box_456 : Fills 8 6 9 6 6 22 14 :=
  @Fills.splitC 8 6 4 5 3 3 2 4 10 12 14 (box_453) (box_455)

private theorem box_457 : Fills 4 7 4 2 3 5 10 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389028154011548823796057999855654590558869492332633484798497175949545008378611036200826240235414331062903323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_458 : Fills 4 7 4 1 4 5 12 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590484387002806029991503556157802620967810526481750836315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_459 : Fills 8 7 4 3 2 10 22 :=
  @Fills.splitA 4 4 7 4 2 1 2 5 5 10 12 (box_457) (box_458)

private theorem box_460 : Fills 4 3 5 1 1 7 5 :=
  check_sound (decodeTree 8 63 210113443246432251029655456320664743845752906765642442583130132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_461 : Fills 4 7 5 2 5 6 10 :=
  @Fills.splitB 4 3 4 5 1 1 1 4 6 5 5 (box_460) (box_13.swap23)

private theorem box_462 : Fills 4 7 5 1 6 6 12 :=
  check_sound (decodeTree 8 63 215154238621343836790658369958657938921609903232799901134562394080602585510401343557895755467458037629627336181456922718103993572447759797914978953468724827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_463 : Fills 8 7 5 3 4 12 22 :=
  @Fills.splitA 4 4 7 5 2 1 4 6 6 10 12 (box_461) (box_462)

private theorem box_464 : Fills 8 7 9 6 6 22 19 :=
  @Fills.splitC 8 7 4 5 3 3 2 4 10 12 19 (box_459) (box_463)

private theorem box_465 : Fills 8 13 9 12 12 16 33 :=
  @Fills.splitB 8 6 7 9 6 6 6 6 16 14 19 (box_456) (box_464)

private theorem box_466 : Fills 8 6 9 7 6 23 11 :=
  @Fills.splitC 8 6 4 5 3 4 3 3 10 13 11 (box_244) (box_113.swap23)

private theorem box_467 : Fills 8 7 4 2 4 10 22 :=
  @Fills.splitA 4 4 7 4 1 1 4 5 5 11 11 (box_428) (box_428)

private theorem box_468 : Fills 3 7 5 1 4 5 9 :=
  check_sound (decodeTree 8 63 105522850869622396258534261947020067078612005757026051335264023643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_469 : Fills 5 5 5 0 3 12 10 :=
  check_sound (decodeTree 8 63 36785585486361408212237675253107579286292258694880805874408172877396629641277141753901007366182859816161812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_470 : Fills 5 7 5 2 3 10 12 :=
  @Fills.splitB 5 2 5 5 2 0 0 3 10 2 10 (box_202.swap23) (box_469)

private theorem box_471 : Fills 8 7 5 3 2 15 21 :=
  @Fills.splitA 3 5 7 5 1 2 2 5 10 9 12 (box_468) (box_470)

private theorem box_472 : Fills 8 7 9 5 6 25 19 :=
  @Fills.splitC 8 7 4 5 2 3 4 2 10 15 19 (box_467) (box_471)

private theorem box_473 : Fills 8 13 9 12 12 18 30 :=
  @Fills.splitB 8 6 7 9 7 5 6 6 18 11 19 (box_466) (box_472)

private theorem box_474 : Fills 16 13 9 24 0 34 63 :=
  @Fills.splitA 8 8 13 9 12 12 0 16 18 33 30 (box_465) (box_473)

private theorem box_475 : Fills 8 8 4 4 4 8 22 :=
  @Fills.splitB 8 4 4 4 2 2 2 2 8 11 11 (box_4) (box_4)

private theorem box_476 : Fills 4 4 5 1 3 8 5 :=
  check_sound (decodeTree 8 63 140394691458467564404209304189224917159521281162499056150573193319849799644757409879968563554176057876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_477 : Fills 8 4 5 3 1 13 11 :=
  @Fills.splitA 4 4 4 5 2 1 1 5 8 6 5 (box_52.swap12.swap13) (box_476)

private theorem box_478 : Fills 8 8 5 5 4 11 21 :=
  @Fills.splitB 8 4 4 5 2 3 3 1 11 10 11 (box_131.swap23) (box_477)

private theorem box_479 : Fills 8 8 9 9 8 19 17 :=
  @Fills.splitC 8 8 4 5 4 5 4 4 8 11 17 (box_475) (box_478)

private theorem box_480 : Fills 8 8 4 4 4 9 20 :=
  @Fills.splitB 8 4 4 4 2 2 2 2 9 10 10 (box_4.swap23) (box_4.swap23)

private theorem box_481 : Fills 4 4 5 0 2 8 8 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593751056203952236013814395412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_482 : Fills 4 4 5 2 0 7 6 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211313443740886408938701761143298241199397789089812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_483 : Fills 8 4 5 2 0 15 14 :=
  @Fills.splitA 4 4 4 5 0 2 0 8 7 8 6 (box_481) (box_482)

private theorem box_484 : Fills 4 4 5 0 7 8 4 :=
  check_sound (decodeTree 8 63 280379271841339306941648699784567164284634636908985441575910702176302230069011049058752644910926116372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_485 : Fills 8 4 5 2 5 15 6 :=
  @Fills.splitA 4 4 4 5 0 2 5 8 7 4 2 (box_484) (box_21.swap12.swap13)

private theorem box_486 : Fills 8 8 5 4 5 13 20 :=
  @Fills.splitB 8 4 4 5 2 2 0 5 13 14 6 (box_483) (box_485)

private theorem box_487 : Fills 8 8 9 8 9 22 16 :=
  @Fills.splitC 8 8 4 5 4 4 4 5 9 13 16 (box_480) (box_486)

private theorem box_488 : Fills 16 8 9 17 0 41 33 :=
  @Fills.splitA 8 8 8 9 9 8 0 19 22 17 16 (box_479) (box_487)

private theorem box_489 : Fills 16 16 9 34 0 24 66 :=
  @Fills.splitB 16 8 8 9 17 17 0 0 24 33 33 (box_488) (box_488)

private theorem box_490 : Fills 16 29 9 58 0 0 129 :=
  @Fills.splitB 16 13 16 9 24 34 0 0 0 63 66 (box_474) (box_489)

private theorem box_491 : Fills 4 7 5 3 4 6 8 :=
  check_sound (decodeTree 8 63 3130906241441608825562556303052690106253792589600375106458304716799949439177396129525258255918952671555534995631246932961835724109775206428783259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_492 : Fills 8 7 5 5 2 12 18 :=
  @Fills.splitA 4 4 7 5 2 3 2 6 6 10 8 (box_461) (box_491)

private theorem box_493 : Fills 4 7 5 1 7 4 14 :=
  check_sound (decodeTree 8 63 2397512033883320472763615030364549154036114552072451124659383535996358939634695972928516183031102428527096330500975325907631978247526252123999855707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_494 : Fills 4 7 5 1 7 9 7 :=
  check_sound (decodeTree 8 63 820748285756469103968292426804777808485728705669680801614497406911356464924705947707470062692142289568599262239468391165759697859953817791150900786267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_495 : Fills 8 7 5 2 6 13 21 :=
  @Fills.splitA 4 4 7 5 1 1 6 4 9 14 7 (box_493) (box_494)

private theorem box_496 : Fills 8 7 10 7 8 25 16 :=
  @Fills.splitC 8 7 5 5 5 2 2 6 12 13 16 (box_492) (box_495)

private theorem box_497 : Fills 8 14 10 14 16 18 32 :=
  @Fills.splitB 8 7 7 10 7 7 8 8 18 16 16 (box_496) (box_496)

private theorem box_498 : Fills 8 6 5 4 1 14 16 :=
  @Fills.splitA 4 4 6 5 2 2 1 7 7 8 8 (box_296) (box_296)

private theorem box_499 : Fills 8 6 10 7 5 26 13 :=
  @Fills.splitC 8 6 5 5 4 3 1 4 14 12 13 (box_498) (box_455)

private theorem box_500 : Fills 8 4 4 0 2 14 14 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272593573222053459409998455828133775649180324233422318862625273693928108134751079155060086748071352877977334303995162001324736034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_501 : Fills 8 4 4 2 2 12 9 :=
  check_sound (decodeTree 8 63 1882359611391448365256492497915385220607739408908419615903034650304198375403202104376641939142235680937660774781278907956814696058582941477205388152192873875559312418).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_502 : Fills 8 8 4 2 4 12 23 :=
  @Fills.splitB 8 4 4 4 0 2 2 2 12 14 9 (box_500) (box_501)

private theorem box_503 : Fills 8 4 6 4 1 15 10 :=
  @Fills.splitA 4 4 4 6 2 2 1 9 6 4 6 (box_423) (box_264.swap23)

private theorem box_504 : Fills 8 8 6 7 5 12 18 :=
  @Fills.splitB 8 4 4 6 4 3 1 4 12 10 8 (box_503) (box_311.swap23)

private theorem box_505 : Fills 8 8 10 9 9 24 16 :=
  @Fills.splitC 8 8 4 6 2 7 4 5 12 12 16 (box_502) (box_504)

private theorem box_506 : Fills 8 14 10 16 14 17 29 :=
  @Fills.splitB 8 6 8 10 7 9 5 9 17 13 16 (box_499) (box_505)

private theorem box_507 : Fills 16 14 10 30 0 35 61 :=
  @Fills.splitA 8 8 14 10 14 16 0 18 17 32 29 (box_497) (box_506)

private theorem box_508 : Fills 4 6 5 3 3 4 9 :=
  check_sound (decodeTree 8 63 399376259910146999011060867474711136441364315740126130333881766543936653104063039236336074219231425081476321049425576222849301652660857881637459).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_509 : Fills 8 6 5 4 2 11 18 :=
  @Fills.splitA 4 4 6 5 1 3 2 7 4 9 9 (box_290) (box_508)

private theorem box_510 : Fills 8 6 10 7 4 24 15 :=
  @Fills.splitC 8 6 5 5 4 3 2 2 11 13 15 (box_509) (box_298)

private theorem box_511 : Fills 8 4 6 3 2 14 12 :=
  @Fills.splitA 4 4 4 6 2 1 2 6 8 6 6 (box_264.swap23) (box_235.swap23)

private theorem box_512 : Fills 8 8 6 7 7 10 18 :=
  @Fills.splitB 8 4 4 6 4 3 5 2 10 6 12 (box_179) (box_511)

private theorem box_513 : Fills 8 8 10 9 11 22 16 :=
  @Fills.splitC 8 8 4 6 2 7 4 7 12 10 16 (box_502) (box_512)

private theorem box_514 : Fills 8 14 10 16 15 15 31 :=
  @Fills.splitB 8 6 8 10 7 9 4 11 15 15 16 (box_510) (box_513)

private theorem box_515 : Fills 8 6 4 2 4 10 17 :=
  @Fills.splitA 4 4 6 4 1 1 4 4 6 10 7 (box_294) (box_243)

private theorem box_516 : Fills 8 6 10 6 7 27 13 :=
  @Fills.splitC 8 6 4 6 2 4 4 3 10 17 13 (box_515) (box_321.swap23)

private theorem box_517 : Fills 8 14 10 15 16 18 29 :=
  @Fills.splitB 8 6 8 10 6 9 7 9 18 13 16 (box_516) (box_505)

private theorem box_518 : Fills 16 14 10 31 0 33 60 :=
  @Fills.splitA 8 8 14 10 16 15 0 15 18 31 29 (box_514) (box_517)

private theorem box_519 : Fills 16 14 20 61 0 68 30 :=
  @Fills.splitC 16 14 10 10 30 31 0 0 35 33 30 (box_507) (box_518)

private theorem box_520 : Fills 4 7 4 2 5 4 10 :=
  check_sound (decodeTree 8 63 5800446715213821309402883200538709455085647132799030851403241179179248288052405032969954076313897819612810638639792381657887955108955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_521 : Fills 4 7 4 1 6 5 10 :=
  check_sound (decodeTree 8 63 45560530140144237376254268723322340737086817918921948862086999671916668575732782404342545032789185470972253708079622104777113062749787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_522 : Fills 8 7 4 3 4 9 20 :=
  @Fills.splitA 4 4 7 4 2 1 4 4 5 10 10 (box_520) (box_521)

private theorem box_523 : Fills 4 7 5 2 6 5 11 :=
  check_sound (decodeTree 8 63 27444927602147477582692733403451457117525676563835554640964722204451312521433176872913173050151258013471799149569590789706644744284649369649765884308899419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_524 : Fills 4 3 5 1 3 8 3 :=
  check_sound (decodeTree 8 63 55079978473372483961282008628848587080866187436021077971349596094996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_525 : Fills 4 7 5 2 6 7 8 :=
  @Fills.splitB 4 3 4 5 1 1 3 3 7 3 5 (box_524) (box_476)

private theorem box_526 : Fills 8 7 5 4 4 12 19 :=
  @Fills.splitA 4 4 7 5 2 2 4 5 7 11 8 (box_523) (box_525)

private theorem box_527 : Fills 8 7 9 7 8 21 16 :=
  @Fills.splitC 8 7 4 5 3 4 4 4 9 12 16 (box_522) (box_526)

private theorem box_528 : Fills 8 15 9 16 16 12 33 :=
  @Fills.splitB 8 7 8 9 7 9 8 8 12 16 17 (box_527) (box_479)

private theorem box_529 : Fills 4 7 4 2 2 6 9 :=
  check_sound (decodeTree 8 63 68183923459795167810412572643652783161727140637279303871506706160573609988139393651798826144283).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_530 : Fills 4 7 4 1 3 5 13 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562373296312713169714903633677729870358517756945716306606293668443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_531 : Fills 8 7 4 3 1 11 22 :=
  @Fills.splitA 4 4 7 4 2 1 1 6 5 9 13 (box_529) (box_530)

private theorem box_532 : Fills 8 7 9 6 5 23 19 :=
  @Fills.splitC 8 7 4 5 3 3 1 4 11 12 19 (box_531) (box_463)

private theorem box_533 : Fills 8 4 4 2 3 11 8 :=
  check_sound (decodeTree 8 63 1882359611391448365256492497915385220607739398574652460805636559676150608608312202526136716316439026657455757391273453143046027186976889460356026289258583142504717346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_534 : Fills 8 8 4 4 5 9 18 :=
  @Fills.splitB 8 4 4 4 2 2 2 3 9 10 8 (box_4.swap23) (box_533)

private theorem box_535 : Fills 4 4 5 2 4 7 3 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474169666823575689080346181527383714784938552877547179470624544254744699988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_536 : Fills 8 4 5 3 3 13 8 :=
  @Fills.splitA 4 4 4 5 2 1 3 7 6 3 5 (box_535) (box_19.swap23)

private theorem box_537 : Fills 8 8 5 6 6 10 16 :=
  @Fills.splitB 8 4 4 5 3 3 3 3 10 8 8 (box_536) (box_536)

private theorem box_538 : Fills 8 8 9 10 11 19 12 :=
  @Fills.splitC 8 8 4 5 4 6 5 6 9 10 12 (box_534) (box_537)

private theorem box_539 : Fills 8 15 9 16 16 13 31 :=
  @Fills.splitB 8 7 8 9 6 10 5 11 13 19 12 (box_532) (box_538)

private theorem box_540 : Fills 16 15 9 32 0 25 64 :=
  @Fills.splitA 8 8 15 9 16 16 0 12 13 33 31 (box_528) (box_539)

private theorem box_541 : Fills 4 3 6 0 3 8 6 :=
  check_sound (decodeTree 8 63 6295515691517581007168709091357037939768289365101329851932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_542 : Fills 4 7 6 1 8 7 12 :=
  @Fills.splitB 4 3 4 6 0 1 3 5 7 6 6 (box_541) (box_243.swap23)

private theorem box_543 : Fills 8 7 6 3 6 15 21 :=
  @Fills.splitA 4 4 7 6 2 1 6 8 7 9 12 (box_434) (box_542)

private theorem box_544 : Fills 8 7 11 6 8 30 18 :=
  @Fills.splitC 8 7 5 6 3 3 2 6 15 15 18 (box_471) (box_543)

private theorem box_545 : Fills 4 4 6 2 6 9 2 :=
  check_sound (decodeTree 8 63 260597520309573579104019196356520334422421325720564686410045654806135744623437639131457052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_546 : Fills 8 4 6 4 4 15 6 :=
  @Fills.splitA 4 4 4 6 2 2 4 9 6 2 4 (box_545) (box_41.swap13)

private theorem box_547 : Fills 8 8 6 8 5 11 16 :=
  @Fills.splitB 8 4 4 6 4 4 1 4 11 10 6 (box_503) (box_546)

private theorem box_548 : Fills 8 8 11 12 10 24 12 :=
  @Fills.splitC 8 8 5 6 4 8 5 5 13 11 12 (box_486) (box_547)

private theorem box_549 : Fills 8 15 11 18 18 18 30 :=
  @Fills.splitB 8 7 8 11 6 12 8 10 18 18 12 (box_544) (box_548)

private theorem box_550 : Fills 16 15 11 36 0 36 60 :=
  @Fills.splitA 8 8 15 11 18 18 0 18 18 30 30 (box_549) (box_549)

private theorem box_551 : Fills 16 15 20 68 0 61 28 :=
  @Fills.splitC 16 15 9 11 32 36 0 0 25 36 28 (box_540) (box_550)

private theorem box_552 : Fills 16 29 20 129 0 0 58 :=
  @Fills.splitB 16 14 15 20 61 68 0 0 0 30 28 (box_519) (box_551)

private theorem box_553 : Fills 16 29 29 187 0 0 0 :=
  @Fills.splitC 16 29 9 20 58 129 0 0 0 0 0 (box_490) (box_552)

private theorem box_554 : Fills 8 7 14 11 12 34 11 :=
  @Fills.splitC 8 7 7 7 6 5 6 6 16 18 11 (box_407) (box_432)

private theorem box_555 : Fills 4 4 7 2 3 8 6 :=
  check_sound (decodeTree 8 63 4694507218663778649601799950468814796938215357932752598344121899004319409158619834261452654440649102610972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_556 : Fills 8 4 7 4 1 18 11 :=
  @Fills.splitA 4 4 4 7 2 2 1 8 10 6 5 (box_555) (box_457.swap23)

private theorem box_557 : Fills 8 4 7 2 5 20 10 :=
  @Fills.splitA 4 4 4 7 1 1 5 10 10 5 5 (box_521.swap23) (box_521.swap23)

private theorem box_558 : Fills 8 8 7 6 6 16 21 :=
  @Fills.splitB 8 4 4 7 4 2 1 5 16 11 10 (box_556) (box_557)

private theorem box_559 : Fills 8 4 7 3 2 20 11 :=
  @Fills.splitA 4 4 4 7 2 1 2 8 12 6 5 (box_555) (box_458.swap23)

private theorem box_560 : Fills 4 4 7 2 4 9 5 :=
  check_sound (decodeTree 8 63 4685563541964615216504607396466709427697250052158685575424347356930279230391134275632960676366193590391836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_561 : Fills 8 4 7 3 3 20 10 :=
  @Fills.splitA 4 4 4 7 2 1 3 9 11 5 5 (box_560) (box_428.swap23)

private theorem box_562 : Fills 8 8 7 6 5 17 21 :=
  @Fills.splitB 8 4 4 7 3 3 2 3 17 11 10 (box_559) (box_561)

private theorem box_563 : Fills 8 8 14 12 11 33 15 :=
  @Fills.splitC 8 8 7 7 6 6 6 5 16 17 15 (box_558) (box_562)

private theorem box_564 : Fills 8 15 14 23 23 22 26 :=
  @Fills.splitB 8 7 8 14 11 12 12 11 22 11 15 (box_554) (box_563)

private theorem box_565 : Fills 5 7 3 3 3 3 10 :=
  check_sound (decodeTree 8 63 68185710224640970861588327472208724670890596519815473643857013268991237192909515867910277001307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_566 : Fills 5 7 4 1 3 9 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828906319232942389513694641327371595880006761645722915867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_567 : Fills 5 7 7 4 6 12 9 :=
  @Fills.splitC 5 7 3 4 3 1 3 3 3 9 9 (box_565) (box_566)

private theorem box_568 : Fills 8 7 7 5 5 19 17 :=
  @Fills.splitA 3 5 7 7 1 4 5 7 12 8 9 (box_443) (box_567)

private theorem box_569 : Fills 8 7 14 11 11 35 11 :=
  @Fills.splitC 8 7 7 7 6 5 6 5 16 19 11 (box_407) (box_568)

private theorem box_570 : Fills 8 8 7 6 6 17 20 :=
  @Fills.splitB 8 4 4 7 3 3 3 3 17 10 10 (box_561) (box_561)

private theorem box_571 : Fills 8 8 14 12 12 34 14 :=
  @Fills.splitC 8 8 7 7 6 6 6 6 17 17 14 (box_570) (box_570)

private theorem box_572 : Fills 8 15 14 23 23 23 25 :=
  @Fills.splitB 8 7 8 14 11 12 11 12 23 11 14 (box_569) (box_571)

private theorem box_573 : Fills 16 15 14 46 0 45 51 :=
  @Fills.splitA 8 8 15 14 23 23 0 22 23 26 25 (box_564) (box_572)

private theorem box_574 : Fills 8 7 14 10 10 34 14 :=
  @Fills.splitC 8 7 7 7 5 5 5 5 17 17 14 (box_568.swap23) (box_568.swap23)

private theorem box_575 : Fills 2 4 7 0 6 4 4 :=
  check_sound (decodeTree 8 63 432623100478472316307822823534879140539199899648337610596425287705628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_576 : Fills 6 4 7 0 6 19 8 :=
  check_sound (decodeTree 16 63 361573090006822061297596776861936909411163505896643288564220394934121421800444187231310787728603151179653751933265660167756820650997011945623515588611454413734053804209227158872508191231749513503243118326626357205512298548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_577 : Fills 8 4 7 0 6 23 12 :=
  @Fills.splitA 2 6 4 7 0 0 6 4 19 4 8 (box_575) (box_576)

private theorem box_578 : Fills 8 8 7 3 8 20 23 :=
  @Fills.splitB 8 4 4 7 3 0 2 6 20 11 12 (box_559) (box_577)

private theorem box_579 : Fills 4 4 7 1 7 9 5 :=
  check_sound (decodeTree 8 63 45560530134277365653240812366340994770258307308047755006896373030917947101461753120853976740589490545160014084363695912491945495737948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_580 : Fills 8 4 7 4 4 17 8 :=
  @Fills.splitA 4 4 4 7 1 3 4 9 8 5 3 (box_579) (box_367.swap23)

private theorem box_581 : Fills 4 4 7 2 4 7 6 :=
  check_sound (decodeTree 8 63 5811518450698139429953611790095742613994434485463664511386121068809987108540362672353164533682047505948509599296916149446910132470812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_582 : Fills 8 4 7 3 3 18 11 :=
  @Fills.splitA 4 4 4 7 2 1 3 7 11 6 5 (box_581) (box_428.swap23)

private theorem box_583 : Fills 8 8 7 7 7 14 19 :=
  @Fills.splitB 8 4 4 7 4 3 4 3 14 8 11 (box_580) (box_582)

private theorem box_584 : Fills 8 8 14 10 15 34 16 :=
  @Fills.splitC 8 8 7 7 3 7 8 7 20 14 16 (box_578) (box_583)

private theorem box_585 : Fills 8 15 14 20 25 24 30 :=
  @Fills.splitB 8 7 8 14 10 10 10 15 24 14 16 (box_574) (box_584)

private theorem box_586 : Fills 4 7 3 1 1 5 11 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744883488943490582472960023674182244589595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_587 : Fills 4 7 7 2 6 10 10 :=
  @Fills.splitC 4 7 3 4 1 1 1 5 5 5 10 (box_586) (box_428)

private theorem box_588 : Fills 4 7 3 2 2 4 9 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629706761230025013020538193096001278372823643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_589 : Fills 4 7 7 4 4 10 7 :=
  @Fills.splitC 4 7 3 4 2 2 2 2 4 6 7 (box_588) (box_529)

private theorem box_590 : Fills 8 7 7 6 2 20 17 :=
  @Fills.splitA 4 4 7 7 2 4 2 10 10 10 7 (box_587) (box_589)

private theorem box_591 : Fills 8 7 14 12 8 35 11 :=
  @Fills.splitC 8 7 7 7 6 6 2 6 20 15 11 (box_590) (box_398)

private theorem box_592 : Fills 4 4 7 1 3 12 6 :=
  check_sound (decodeTree 8 63 5800446715213821309402883200537589583315304584546508090936555045430748472442145744339013983032463156074429686408881693678939815928348).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_593 : Fills 8 4 7 3 1 21 12 :=
  @Fills.splitA 4 4 4 7 2 1 1 9 12 6 6 (box_529.swap23) (box_592)

private theorem box_594 : Fills 4 4 7 2 6 12 2 :=
  check_sound (decodeTree 8 63 84407924247996673035729088802374316470365071043307956274973247816872743625501196000529633740493290031561427111298615338524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_595 : Fills 8 4 7 3 5 21 7 :=
  @Fills.splitA 4 4 4 7 1 2 5 9 12 5 2 (box_579) (box_594)

private theorem box_596 : Fills 8 8 7 6 6 18 19 :=
  @Fills.splitB 8 4 4 7 3 3 1 5 18 12 7 (box_593) (box_595)

private theorem box_597 : Fills 8 4 7 4 3 19 8 :=
  @Fills.splitA 4 4 4 7 1 3 3 10 9 5 3 (box_521.swap23) (box_396.swap23)

private theorem box_598 : Fills 8 8 7 7 6 16 18 :=
  @Fills.splitB 8 4 4 7 4 3 3 3 16 8 10 (box_597) (box_561)

private theorem box_599 : Fills 8 8 14 13 12 34 12 :=
  @Fills.splitC 8 8 7 7 6 7 6 6 18 16 12 (box_596) (box_598)

private theorem box_600 : Fills 8 15 14 25 20 22 23 :=
  @Fills.splitB 8 7 8 14 12 13 8 12 22 11 12 (box_591) (box_599)

private theorem box_601 : Fills 16 15 14 45 0 46 53 :=
  @Fills.splitA 8 8 15 14 20 25 0 24 22 30 23 (box_585) (box_600)

private theorem box_602 : Fills 16 30 14 91 0 0 104 :=
  @Fills.splitB 16 15 15 14 46 45 0 0 0 51 53 (box_573) (box_601)

private theorem box_603 : Fills 8 4 4 1 1 13 14 :=
  check_sound (decodeTree 16 63 3615826438128060139030091038294798832508905418207857019964191930920334138823259596172880384192188102738587551644467981856537926685987171576524483081855997288407106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_604 : Fills 8 8 4 3 3 11 23 :=
  @Fills.splitB 8 4 4 4 2 1 2 1 11 9 14 (box_501) (box_603)

private theorem box_605 : Fills 8 8 8 7 7 19 19 :=
  @Fills.splitC 8 8 4 4 4 3 4 3 8 11 19 (box_475) (box_604)

private theorem box_606 : Fills 8 15 8 13 13 13 36 :=
  @Fills.splitB 8 7 8 8 6 7 6 7 13 17 19 (box_570.swap23) (box_605)

private theorem box_607 : Fills 16 15 8 26 0 26 72 :=
  @Fills.splitA 8 8 15 8 13 13 0 13 13 36 36 (box_606) (box_606)

private theorem box_608 : Fills 16 15 16 52 0 52 46 :=
  @Fills.splitC 16 15 8 8 26 26 0 0 26 26 46 (box_607) (box_607)

private theorem box_609 : Fills 4 7 4 0 5 4 16 :=
  check_sound (decodeTree 8 63 45560508479901731998869744091298035984352723659788915204780288282659528793413503699204542905498012243553841296084293809198074895692827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_610 : Fills 4 7 4 0 5 8 9 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066653595569685997077650982705775678513100271869387905994235213496908417006806594826566630437089472395494427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_611 : Fills 8 7 4 0 5 12 25 :=
  @Fills.splitA 4 4 7 4 0 0 5 4 8 16 9 (box_609) (box_610)

private theorem box_612 : Fills 4 7 4 2 4 2 14 :=
  check_sound (decodeTree 8 63 5800427772572383139793048799828046665190182713063680491354200370825796650910204688134852928477852400162848527868418341294152610378779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_613 : Fills 8 7 4 4 2 8 21 :=
  @Fills.splitA 4 4 7 4 2 2 2 2 6 14 7 (box_612) (box_581.swap23)

private theorem box_614 : Fills 8 7 8 4 7 20 21 :=
  @Fills.splitC 8 7 4 4 0 4 5 2 12 8 21 (box_611) (box_613)

private theorem box_615 : Fills 8 4 4 0 2 13 15 :=
  check_sound (decodeTree 16 63 4563832981003720908994339609052330991760051682882022311939022955791423726261204879785676095000836622392017962689475726223961456484120166178232478849153015393965973598379662765740357793356472386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_616 : Fills 8 8 4 2 4 11 25 :=
  @Fills.splitB 8 4 4 4 0 2 2 2 11 15 10 (box_615) (box_4.swap23)

private theorem box_617 : Fills 8 4 4 4 1 7 9 :=
  check_sound (decodeTree 8 63 27391835153597079937845911928374220549303196177224178164025202715658232780915302330353764272241397616873560220659379358133009906411468406517473609618442402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_618 : Fills 8 8 4 6 3 5 21 :=
  @Fills.splitB 8 4 4 4 2 4 2 1 5 12 9 (box_501.swap23) (box_617)

private theorem box_619 : Fills 8 8 8 8 7 16 19 :=
  @Fills.splitC 8 8 4 4 2 6 4 3 11 5 19 (box_616) (box_618)

private theorem box_620 : Fills 8 15 8 12 14 12 40 :=
  @Fills.splitB 8 7 8 8 4 8 7 7 12 21 19 (box_614) (box_619)

private theorem box_621 : Fills 8 7 8 6 6 22 15 :=
  @Fills.splitC 8 7 4 4 3 3 3 3 11 11 15 (box_582.swap23) (box_582.swap23)

private theorem box_622 : Fills 8 4 4 2 1 12 11 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501679154747405112965129765658997996015856403505749797366361756364398625792424882160137916186040878881286257698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_623 : Fills 8 8 4 4 3 10 20 :=
  @Fills.splitB 8 4 4 4 2 2 2 1 10 9 11 (box_501) (box_622)

private theorem box_624 : Fills 8 8 8 8 6 20 16 :=
  @Fills.splitC 8 8 4 4 4 4 3 3 10 10 16 (box_623) (box_623)

private theorem box_625 : Fills 8 15 8 14 12 14 31 :=
  @Fills.splitB 8 7 8 8 6 8 6 6 14 15 16 (box_621) (box_624)

private theorem box_626 : Fills 16 15 8 26 0 26 71 :=
  @Fills.splitA 8 8 15 8 12 14 0 12 14 40 31 (box_620) (box_625)

private theorem box_627 : Fills 16 15 16 52 0 52 45 :=
  @Fills.splitC 16 15 8 8 26 26 0 0 26 26 45 (box_626) (box_626)

private theorem box_628 : Fills 16 30 16 104 0 0 91 :=
  @Fills.splitB 16 15 15 16 52 52 0 0 0 46 45 (box_608) (box_627)

private theorem box_629 : Fills 16 30 30 195 0 0 0 :=
  @Fills.splitC 16 30 14 16 91 104 0 0 0 0 0 (box_602) (box_628)

private theorem box_630 : Fills 5 7 3 0 3 6 16 :=
  check_sound (decodeTree 16 63 11093399683012235055806619226995498247330124068518827100396146287706993583493476067788416072202101807643397708481668099457245839411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_631 : Fills 5 7 4 1 2 8 15 :=
  check_sound (decodeTree 16 63 1254673606469270094629656446690547629004715301238263358143346009605919137575448116890758911970108830292648746267065097719147423884118391150263925506293331512625079062605903949250987033338813095972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_632 : Fills 5 7 7 1 5 14 15 :=
  @Fills.splitC 5 7 3 4 0 1 3 2 6 8 15 (box_630) (box_631)

private theorem box_633 : Fills 5 4 7 2 5 13 5 :=
  check_sound (decodeTree 16 63 80635624098596004750333654357372742222445186479808629519808851932938011690178371480918816254544609371437659880074921953768184915836746695436650527583952530763272749646008531658123448679513120527272521498932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_634 : Fills 5 8 7 4 10 11 10 :=
  @Fills.splitB 5 4 4 7 2 2 5 5 11 5 5 (box_633) (box_633)

private theorem box_635 : Fills 5 15 7 5 15 10 25 :=
  @Fills.splitB 5 7 8 7 1 4 5 10 10 15 10 (box_632) (box_634)

private theorem box_636 : Fills 5 7 4 1 5 7 13 :=
  check_sound (decodeTree 16 63 22696930614099063650997959459401808782386714388773705171851490316364458844103031662620563411448715518799441045953550837912296007958087488176875886944091547302122153934324394546243171182469706141966992019334068672781680691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_637 : Fills 5 7 8 3 8 14 11 :=
  @Fills.splitC 5 7 4 4 2 1 3 5 7 7 11 (box_445) (box_636)

private theorem box_638 : Fills 5 8 4 4 4 4 12 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324245225829141060887743695164903257732600625266679607821169944912167596940966278005932525737687289027520957215998485292195).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_639 : Fills 5 8 4 3 3 6 13 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817557840246365676824879226253108865904062729545477078603074620374976335554314943585444428745643168527634206055119751559508481187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_640 : Fills 5 8 8 7 7 10 9 :=
  @Fills.splitC 5 8 4 4 4 3 4 3 4 6 9 (box_638) (box_639)

private theorem box_641 : Fills 5 15 8 10 15 7 20 :=
  @Fills.splitB 5 7 8 8 3 7 8 7 7 11 9 (box_637) (box_640)

private theorem box_642 : Fills 5 15 15 15 30 17 15 :=
  @Fills.splitC 5 15 7 8 5 10 15 15 10 7 15 (box_635) (box_641)

private theorem box_643 : Fills 6 7 3 1 2 7 17 :=
  check_sound (decodeTree 16 63 8345745848069811921822369536283032460974502995580231935433304424911950818607283004520660471859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_644 : Fills 6 7 4 1 6 7 17 :=
  check_sound (decodeTree 16 63 361584101106922267624442846256070026662741969912423026184975129397225149344306539137524550340637507083070663804077460089881715137016030121525718164344093947527684846819177413964697411636869577698238729982641400788646699059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_645 : Fills 6 7 7 2 8 14 16 :=
  @Fills.splitC 6 7 3 4 1 1 2 6 7 7 16 (box_643) (box_644)

private theorem box_646 : Fills 11 7 7 6 4 26 25 :=
  @Fills.splitA 5 6 7 7 4 2 4 12 14 9 16 (box_567) (box_645)

private theorem box_647 : Fills 5 8 7 4 6 10 14 :=
  @Fills.splitB 5 4 4 7 2 2 3 3 10 7 7 (box_445.swap23) (box_445.swap23)

private theorem box_648 : Fills 6 4 7 2 3 16 8 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409815938292607388566688750939643978657012859052179397519138363411368295589468336003314268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_649 : Fills 6 8 7 4 6 14 16 :=
  @Fills.splitB 6 4 4 7 2 2 3 3 14 8 8 (box_648) (box_648)

private theorem box_650 : Fills 11 8 7 8 2 24 30 :=
  @Fills.splitA 5 6 8 7 4 4 2 10 14 14 16 (box_647) (box_649)

private theorem box_651 : Fills 11 15 7 14 6 18 55 :=
  @Fills.splitB 11 7 8 7 6 8 4 2 18 25 30 (box_646) (box_650)

private theorem box_652 : Fills 6 3 4 0 1 10 9 :=
  check_sound (decodeTree 8 63 402536012227723008972468941005880396896381214088725271307802).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_653 : Fills 6 4 4 1 2 9 9 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895368804617550556549604357747182806610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_654 : Fills 6 7 4 1 3 9 18 :=
  @Fills.splitB 6 3 4 4 0 1 1 2 9 9 9 (box_652) (box_653)

private theorem box_655 : Fills 6 7 4 3 4 5 16 :=
  check_sound (decodeTree 8 63 27391747425829765777687291215408578276080859041372644454479005485889901116006254606587681697904811369420862171948910453853753700595157716220839881117365339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_656 : Fills 6 7 8 4 7 14 15 :=
  @Fills.splitC 6 7 4 4 1 3 3 4 9 5 15 (box_654) (box_655)

private theorem box_657 : Fills 11 7 8 7 4 28 26 :=
  @Fills.splitA 5 6 7 8 3 4 4 14 14 11 15 (box_637) (box_656)

private theorem box_658 : Fills 5 4 4 0 0 8 12 :=
  check_sound (decodeTree 8 63 140395225194485940631827727696488018197682360285727524412931027384044152082077946675302202798305331218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_659 : Fills 5 8 4 1 5 7 16 :=
  @Fills.splitB 5 4 4 4 0 1 0 5 7 12 4 (box_658) (box_13.swap13.swap12)

private theorem box_660 : Fills 5 8 8 3 11 12 14 :=
  @Fills.splitC 5 8 4 4 2 1 6 5 5 7 14 (box_485.swap12.swap13) (box_659)

private theorem box_661 : Fills 6 8 4 3 4 7 16 :=
  @Fills.splitB 6 4 4 4 2 1 2 2 7 7 9 (box_178.swap13) (box_653)

private theorem box_662 : Fills 6 8 8 6 8 14 13 :=
  @Fills.splitC 6 8 4 4 3 3 4 4 7 7 13 (box_661) (box_661)

private theorem box_663 : Fills 11 8 8 9 5 26 27 :=
  @Fills.splitA 5 6 8 8 3 6 5 12 14 14 13 (box_660) (box_662)

private theorem box_664 : Fills 11 15 8 16 9 19 53 :=
  @Fills.splitB 11 7 8 8 7 9 4 5 19 26 27 (box_657) (box_663)

private theorem box_665 : Fills 11 15 15 30 15 37 39 :=
  @Fills.splitC 11 15 7 8 14 16 6 9 18 19 39 (box_651) (box_664)

private theorem box_666 : Fills 16 15 15 45 0 54 54 :=
  @Fills.splitA 5 11 15 15 15 30 0 17 37 15 39 (box_642) (box_665)

private theorem box_667 : Fills 8 8 7 3 6 22 23 :=
  @Fills.splitB 8 4 4 7 3 0 1 5 22 11 12 (box_531.swap23) (box_611.swap23)

private theorem box_668 : Fills 8 8 4 4 3 9 22 :=
  @Fills.splitB 8 4 4 4 2 2 2 1 9 10 12 (box_4.swap23) (box_622.swap23)

private theorem box_669 : Fills 8 8 8 8 7 17 18 :=
  @Fills.splitC 8 8 4 4 4 4 4 3 8 9 18 (box_475) (box_668)

private theorem box_670 : Fills 8 8 15 11 13 39 15 :=
  @Fills.splitC 8 8 7 8 3 8 6 7 22 17 15 (box_667) (box_669)

private theorem box_671 : Fills 8 4 4 3 1 9 11 :=
  check_sound (decodeTree 8 63 5800446715213821309402883200538709455085647132799030851403241179179248108024438839354098277478235557774375041785361111261746203089058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_672 : Fills 8 8 4 5 3 7 22 :=
  @Fills.splitB 8 4 4 4 2 3 2 1 7 11 11 (box_4) (box_671)

private theorem box_673 : Fills 8 8 4 2 3 12 25 :=
  @Fills.splitB 8 4 4 4 0 2 2 1 12 14 11 (box_500) (box_622)

private theorem box_674 : Fills 8 8 8 7 6 19 20 :=
  @Fills.splitC 8 8 4 4 5 2 3 3 7 12 20 (box_672) (box_673)

private theorem box_675 : Fills 8 8 15 13 11 36 14 :=
  @Fills.splitC 8 8 7 8 6 7 5 6 17 19 14 (box_562) (box_674)

private theorem box_676 : Fills 16 8 15 24 0 75 29 :=
  @Fills.splitA 8 8 8 15 11 13 0 39 36 15 14 (box_670) (box_675)

private theorem box_677 : Fills 8 5 7 4 3 20 12 :=
  @Fills.splitA 4 4 5 7 2 2 3 10 10 6 6 (box_461.swap23) (box_461.swap23)

private theorem box_678 : Fills 8 10 7 7 5 17 27 :=
  @Fills.splitB 8 5 5 7 4 3 3 2 17 12 15 (box_677) (box_471.swap23)

private theorem box_679 : Fills 8 10 8 8 10 16 26 :=
  @Fills.splitB 8 5 5 8 4 4 5 5 16 13 13 (box_486.swap23) (box_486.swap23)

private theorem box_680 : Fills 8 10 15 15 15 33 19 :=
  @Fills.splitC 8 10 7 8 7 8 5 10 17 16 19 (box_678) (box_679)

private theorem box_681 : Fills 4 5 4 0 3 4 12 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259276416456141825751232064930496274451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_682 : Fills 4 5 4 1 2 9 4 :=
  check_sound (decodeTree 8 63 17874474947673796577034773056469261490457732340143270601722993266635460076751076114516382598889611795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_683 : Fills 8 5 4 1 2 13 16 :=
  @Fills.splitA 4 4 5 4 0 1 2 4 9 12 4 (box_681) (box_682)

private theorem box_684 : Fills 8 5 8 2 4 26 15 :=
  @Fills.splitC 8 5 4 4 1 1 2 2 13 13 15 (box_683) (box_683)

private theorem box_685 : Fills 4 5 4 1 2 5 9 :=
  check_sound (decodeTree 8 63 17874474947451059753861343942423271656308966241491579212968866095184665319059817165336489542661325331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_686 : Fills 8 5 4 2 1 14 13 :=
  @Fills.splitA 4 4 5 4 1 1 1 5 9 9 4 (box_685) (box_682)

private theorem box_687 : Fills 4 5 4 2 4 2 8 :=
  check_sound (decodeTree 8 63 17874474947451059753861343930051891329664383617977112686725209938999188573865595976354590595893314579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_688 : Fills 8 5 4 4 2 8 11 :=
  @Fills.splitA 4 4 5 4 2 2 2 2 6 8 3 (box_687) (box_12.swap13)

private theorem box_689 : Fills 8 5 8 6 3 22 9 :=
  @Fills.splitC 8 5 4 4 2 4 1 2 14 8 9 (box_686) (box_688)

private theorem box_690 : Fills 8 10 8 8 7 20 24 :=
  @Fills.splitB 8 5 5 8 2 6 4 3 20 15 9 (box_684) (box_689)

private theorem box_691 : Fills 8 10 15 15 15 36 17 :=
  @Fills.splitC 8 10 7 8 7 8 8 7 16 20 17 (box_496.swap23) (box_690)

private theorem box_692 : Fills 16 10 15 30 0 69 36 :=
  @Fills.splitA 8 8 10 15 15 15 0 33 36 19 17 (box_680) (box_691)

private theorem box_693 : Fills 16 18 15 54 0 45 65 :=
  @Fills.splitB 16 8 10 15 24 30 0 0 45 29 36 (box_676) (box_692)

private theorem box_694 : Fills 16 33 15 99 0 0 119 :=
  @Fills.splitB 16 15 18 15 45 54 0 0 0 54 65 (box_666) (box_693)

private theorem box_695 : Fills 8 8 4 4 4 7 24 :=
  @Fills.splitB 8 4 4 4 2 2 2 2 7 12 12 (box_501.swap23) (box_501.swap23)

private theorem box_696 : Fills 8 8 9 6 8 22 22 :=
  @Fills.splitC 8 8 4 5 4 2 4 4 7 15 22 (box_695) (box_684.swap23)

private theorem box_697 : Fills 8 4 4 2 1 13 10 :=
  check_sound (decodeTree 8 63 27391835153596984670140843883659941137850153466823622377193551211045586882485063378334365745504921396208142715277317472064886890830732999115989965234371618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_698 : Fills 8 8 4 2 3 13 23 :=
  @Fills.splitB 8 4 4 4 0 2 2 1 13 13 10 (box_615.swap23) (box_697)

private theorem box_699 : Fills 8 4 5 3 3 14 7 :=
  @Fills.splitA 4 4 4 5 2 1 3 8 6 2 5 (box_687.swap23) (box_19.swap23)

private theorem box_700 : Fills 4 4 5 2 1 6 6 :=
  check_sound (decodeTree 8 63 17908650870396095829404710087474281214953314284245843253547632656516352519899054020118753886616535060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_701 : Fills 4 4 5 1 2 8 6 :=
  check_sound (decodeTree 8 63 2042522096055498842476104365533944165153601784755977398405270624941467270043262910053589588).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_702 : Fills 8 4 5 3 0 14 12 :=
  @Fills.splitA 4 4 4 5 2 1 0 6 8 6 6 (box_700) (box_701)

private theorem box_703 : Fills 8 8 5 6 3 11 19 :=
  @Fills.splitB 8 4 4 5 3 3 3 0 11 7 12 (box_699) (box_702)

private theorem box_704 : Fills 8 8 9 8 6 24 17 :=
  @Fills.splitC 8 8 4 5 2 6 3 3 13 11 17 (box_698) (box_703)

private theorem box_705 : Fills 16 8 9 14 0 46 39 :=
  @Fills.splitA 8 8 8 9 6 8 0 22 24 22 17 (box_696) (box_704)

private theorem box_706 : Fills 16 16 9 28 0 32 78 :=
  @Fills.splitB 16 8 8 9 14 14 0 0 32 39 39 (box_705) (box_705)

private theorem box_707 : Fills 16 7 9 11 0 48 38 :=
  @Fills.splitA 8 8 7 9 6 5 0 23 25 19 19 (box_532) (box_472)

private theorem box_708 : Fills 8 9 4 4 5 8 25 :=
  @Fills.splitB 8 4 5 4 2 2 2 3 8 11 14 (box_4) (box_131)

private theorem box_709 : Fills 8 9 5 5 4 12 24 :=
  @Fills.splitB 8 4 5 5 2 3 0 4 12 14 10 (box_483) (box_175)

private theorem box_710 : Fills 8 9 9 9 9 20 20 :=
  @Fills.splitC 8 9 4 5 4 5 5 4 8 12 20 (box_708) (box_709)

private theorem box_711 : Fills 8 9 4 3 4 11 25 :=
  @Fills.splitB 8 4 5 4 0 3 2 2 11 14 11 (box_500) (box_14)

private theorem box_712 : Fills 8 9 5 6 5 10 22 :=
  @Fills.splitB 8 4 5 5 3 3 1 4 10 11 11 (box_477) (box_164.swap23)

private theorem box_713 : Fills 8 9 9 9 9 21 19 :=
  @Fills.splitC 8 9 4 5 3 6 4 5 11 10 19 (box_711) (box_712)

private theorem box_714 : Fills 16 9 9 18 0 41 39 :=
  @Fills.splitA 8 8 9 9 9 9 0 20 21 20 19 (box_710) (box_713)

private theorem box_715 : Fills 16 16 9 29 0 30 77 :=
  @Fills.splitB 16 7 9 9 11 18 0 0 30 38 39 (box_707) (box_714)

private theorem box_716 : Fills 16 16 18 57 0 62 49 :=
  @Fills.splitC 16 16 9 9 28 29 0 0 32 30 49 (box_706) (box_715)

private theorem box_717 : Fills 8 8 4 4 3 8 24 :=
  @Fills.splitB 8 4 4 4 2 2 2 1 8 11 13 (box_4) (box_697.swap23)

private theorem box_718 : Fills 8 4 5 0 1 18 16 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366820791454045425013293962789706076428594784661047833135048290973161195951009576353950481675643682078972812218660928734767424432823339460667980180299642346028262232892218314818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_719 : Fills 8 4 5 2 2 16 10 :=
  @Fills.splitA 4 4 4 5 1 1 2 8 8 5 5 (box_476) (box_476)

private theorem box_720 : Fills 8 8 5 2 3 16 26 :=
  @Fills.splitB 8 4 4 5 0 2 1 2 16 16 10 (box_718) (box_719)

private theorem box_721 : Fills 8 8 9 6 6 24 22 :=
  @Fills.splitC 8 8 4 5 4 2 3 3 8 16 22 (box_717) (box_720)

private theorem box_722 : Fills 16 8 9 12 0 48 44 :=
  @Fills.splitA 8 8 8 9 6 6 0 24 24 22 22 (box_721) (box_721)

private theorem box_723 : Fills 16 9 9 18 0 42 38 :=
  @Fills.splitA 8 8 9 9 9 9 0 21 21 19 19 (box_713) (box_713)

private theorem box_724 : Fills 16 17 9 30 0 30 82 :=
  @Fills.splitB 16 8 9 9 12 18 0 0 30 44 38 (box_722) (box_723)

private theorem box_725 : Fills 4 4 5 1 3 7 6 :=
  check_sound (decodeTree 8 63 226488572098526280863479813522063924318769743898895850740764065474298880596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_726 : Fills 8 4 5 2 2 15 11 :=
  @Fills.splitA 4 4 4 5 1 1 2 8 7 5 6 (box_476) (box_725)

private theorem box_727 : Fills 8 8 5 4 4 13 22 :=
  @Fills.splitB 8 4 4 5 2 2 2 2 13 11 11 (box_726) (box_726)

private theorem box_728 : Fills 8 8 9 8 7 22 18 :=
  @Fills.splitC 8 8 4 5 4 4 3 4 9 13 18 (box_668) (box_727)

private theorem box_729 : Fills 8 4 5 2 2 14 12 :=
  check_sound (decodeTree 8 63 429679983848077363116809602270110988217802692525320323120411451751971836198969060548148597328274112770973653498937727086948656844444267678984141780468526690).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_730 : Fills 4 4 5 2 3 6 5 :=
  check_sound (decodeTree 8 63 260115616762823504623231014833713665870895101067674084693195943795904914873394650117939796).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_731 : Fills 8 4 5 3 2 13 10 :=
  @Fills.splitA 4 4 4 5 2 1 2 6 7 5 5 (box_730) (box_13.swap23)

private theorem box_732 : Fills 8 8 5 5 4 11 22 :=
  @Fills.splitB 8 4 4 5 2 3 2 2 11 12 10 (box_729) (box_731)

private theorem box_733 : Fills 8 8 9 7 8 22 20 :=
  @Fills.splitC 8 8 4 5 2 5 4 4 11 11 20 (box_616) (box_732)

private theorem box_734 : Fills 16 8 9 15 0 44 38 :=
  @Fills.splitA 8 8 8 9 8 7 0 22 22 18 20 (box_728) (box_733)

private theorem box_735 : Fills 8 4 4 0 1 14 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313504322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_736 : Fills 8 9 4 3 3 11 27 :=
  @Fills.splitB 8 4 5 4 0 3 1 2 11 16 11 (box_735) (box_14)

private theorem box_737 : Fills 4 4 5 1 4 6 6 :=
  check_sound (decodeTree 8 63 15564176161294535457682503037335090069928562064000833188723641986811837962763308209236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_738 : Fills 8 4 5 2 3 13 11 :=
  @Fills.splitA 4 4 4 5 1 1 3 6 7 6 5 (box_737) (box_13.swap23)

private theorem box_739 : Fills 4 5 5 1 5 6 8 :=
  check_sound (decodeTree 8 63 84571527233660029248404031561137399919009978090067473877142741850921443545824074160639933236432808017384134958751901398036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_740 : Fills 8 5 5 3 3 12 14 :=
  @Fills.splitA 4 4 5 5 2 1 3 6 6 6 8 (box_35.swap13) (box_739)

private theorem box_741 : Fills 8 9 5 5 6 10 25 :=
  @Fills.splitB 8 4 5 5 2 3 3 3 10 11 14 (box_738) (box_740)

private theorem box_742 : Fills 8 9 9 8 9 21 22 :=
  @Fills.splitC 8 9 4 5 3 5 3 6 11 10 22 (box_736) (box_741)

private theorem box_743 : Fills 8 9 4 4 4 9 25 :=
  @Fills.splitB 8 4 5 4 2 2 2 2 9 10 15 (box_4.swap23) (box_726.swap23)

private theorem box_744 : Fills 8 9 9 9 8 21 20 :=
  @Fills.splitC 8 9 4 5 4 5 4 4 9 12 20 (box_743) (box_709)

private theorem box_745 : Fills 16 9 9 17 0 42 42 :=
  @Fills.splitA 8 8 9 9 8 9 0 21 21 22 20 (box_742) (box_744)

private theorem box_746 : Fills 16 17 9 32 0 27 80 :=
  @Fills.splitB 16 8 9 9 15 17 0 0 27 38 42 (box_734) (box_745)

private theorem box_747 : Fills 16 17 18 62 0 57 50 :=
  @Fills.splitC 16 17 9 9 30 32 0 0 30 27 50 (box_724) (box_746)

private theorem box_748 : Fills 16 33 18 119 0 0 99 :=
  @Fills.splitB 16 16 17 18 57 62 0 0 0 49 50 (box_716) (box_747)

private theorem box_749 : Fills 16 33 33 218 0 0 0 :=
  @Fills.splitC 16 33 15 18 99 119 0 0 0 0 0 (box_694) (box_748)

private theorem box_750 : Fills 16 7 7 10 0 35 37 :=
  @Fills.splitA 8 8 7 7 5 5 0 18 17 18 19 (box_447) (box_568.swap23)

private theorem box_751 : Fills 4 5 7 0 8 9 9 :=
  check_sound (decodeTree 8 63 958275843549922727965429105983862193207173770351977692948623213876133421350590368025357595138756962891424591075918898579191023829611765661898623455922755523312775439892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_752 : Fills 8 5 7 3 5 19 13 :=
  @Fills.splitA 4 4 5 7 3 0 5 10 9 4 9 (box_140) (box_751)

private theorem box_753 : Fills 4 5 7 2 5 9 7 :=
  check_sound (decodeTree 8 63 56401392676779284051228407081021261458347717575176461490464447608324818112283852313804440939205286261009423218305812811125445847498780432098818257723934286398556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_754 : Fills 8 5 7 5 2 17 13 :=
  @Fills.splitA 4 4 5 7 2 3 2 9 8 7 6 (box_753) (box_491.swap23)

private theorem box_755 : Fills 8 10 7 8 7 14 26 :=
  @Fills.splitB 8 5 5 7 3 5 5 2 14 13 13 (box_752) (box_754)

private theorem box_756 : Fills 16 10 7 15 0 30 51 :=
  @Fills.splitA 8 8 10 7 8 7 0 14 16 26 25 (box_755) (box_496.swap23)

private theorem box_757 : Fills 16 17 7 25 0 20 88 :=
  @Fills.splitB 16 7 10 7 10 15 0 0 20 37 51 (box_750) (box_756)

private theorem box_758 : Fills 8 4 6 2 2 18 12 :=
  @Fills.splitA 4 4 4 6 1 1 2 9 9 6 6 (box_420) (box_420)

private theorem box_759 : Fills 8 8 6 5 4 15 22 :=
  @Fills.splitB 8 4 4 6 2 3 2 2 15 12 10 (box_758) (box_453.swap23)

private theorem box_760 : Fills 8 8 10 7 7 27 20 :=
  @Fills.splitC 8 8 4 6 2 5 3 4 12 15 20 (box_673) (box_759)

private theorem box_761 : Fills 16 8 10 14 0 54 40 :=
  @Fills.splitA 8 8 8 10 7 7 0 27 27 20 20 (box_760) (box_760)

private theorem box_762 : Fills 8 9 5 5 5 10 26 :=
  @Fills.splitB 8 4 5 5 2 3 1 4 10 14 12 (box_686.swap23) (box_98)

private theorem box_763 : Fills 3 5 5 1 3 6 5 :=
  check_sound (decodeTree 8 63 91566904194677657653490085451406110054291190292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_764 : Fills 8 5 5 1 3 16 16 :=
  @Fills.splitA 3 5 5 5 1 0 3 6 10 5 11 (box_763) (box_186)

private theorem box_765 : Fills 8 9 5 2 5 15 29 :=
  @Fills.splitB 8 4 5 5 1 1 2 3 15 13 16 (box_683.swap23) (box_764)

private theorem box_766 : Fills 8 9 10 7 10 25 24 :=
  @Fills.splitC 8 9 5 5 5 2 5 5 10 15 24 (box_762) (box_765)

private theorem box_767 : Fills 8 4 5 2 1 18 10 :=
  @Fills.splitA 4 4 4 5 1 1 1 9 9 5 5 (box_685.swap23) (box_685.swap23)

private theorem box_768 : Fills 4 5 5 1 2 9 7 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192695042339626024499826199237172177922988612079146996902843183432086377381216710369591828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_769 : Fills 8 5 5 2 1 18 14 :=
  @Fills.splitA 4 4 5 5 1 1 1 9 9 7 7 (box_768) (box_768)

private theorem box_770 : Fills 8 9 5 4 2 16 24 :=
  @Fills.splitB 8 4 5 5 2 2 1 1 16 10 14 (box_767) (box_769)

private theorem box_771 : Fills 8 9 10 10 7 26 18 :=
  @Fills.splitC 8 9 5 5 4 6 2 5 16 10 18 (box_770) (box_712)

private theorem box_772 : Fills 16 9 10 17 0 51 42 :=
  @Fills.splitA 8 8 9 10 7 10 0 25 26 24 18 (box_766) (box_771)

private theorem box_773 : Fills 16 17 10 31 0 37 82 :=
  @Fills.splitB 16 8 9 10 14 17 0 0 37 40 42 (box_761) (box_772)

private theorem box_774 : Fills 16 17 17 56 0 57 57 :=
  @Fills.splitC 16 17 7 10 25 31 0 0 20 37 57 (box_757) (box_773)

private theorem box_775 : Fills 8 4 4 2 2 11 11 :=
  check_sound (decodeTree 8 63 27391835153597079937845911947333314769323958865597559449536051686108506882186135388275791143327484819067862849188258423781478800420392331707344107722136674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_776 : Fills 8 8 4 4 3 9 23 :=
  @Fills.splitB 8 4 4 4 2 2 2 1 9 11 12 (box_775) (box_622.swap23)

private theorem box_777 : Fills 8 8 8 6 7 20 21 :=
  @Fills.splitC 8 8 4 4 2 4 4 3 11 9 21 (box_616) (box_776)

private theorem box_778 : Fills 16 8 8 13 0 40 40 :=
  @Fills.splitA 8 8 8 8 6 7 0 20 20 21 19 (box_777) (box_674.swap23)

private theorem box_779 : Fills 16 17 8 27 0 26 86 :=
  @Fills.splitB 16 8 9 8 13 14 0 0 26 40 46 (box_778) (box_705.swap23)

private theorem box_780 : Fills 8 4 4 2 2 10 12 :=
  check_sound (decodeTree 8 63 398603663104543810737172490150745067066221365029888103156351305167605547933357439740448797845423282407994330051099091880186724993197610992560738).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_781 : Fills 8 9 4 4 5 8 26 :=
  @Fills.splitB 8 4 5 4 2 2 2 3 8 12 14 (box_780) (box_131)

private theorem box_782 : Fills 8 5 5 2 1 16 16 :=
  @Fills.splitA 4 4 5 5 1 1 1 7 9 9 7 (box_768.swap23) (box_768)

private theorem box_783 : Fills 8 9 5 4 3 14 26 :=
  @Fills.splitB 8 4 5 5 2 2 2 1 14 10 16 (box_719) (box_782)

private theorem box_784 : Fills 8 9 9 8 8 22 22 :=
  @Fills.splitC 8 9 4 5 4 4 5 3 8 14 22 (box_781) (box_783)

private theorem box_785 : Fills 16 9 9 16 0 44 44 :=
  @Fills.splitA 8 8 9 9 8 8 0 22 22 22 22 (box_784) (box_784)

private theorem box_786 : Fills 16 17 9 30 0 30 83 :=
  @Fills.splitB 16 8 9 9 14 16 0 0 30 39 44 (box_705) (box_785)

private theorem box_787 : Fills 16 17 17 57 0 56 56 :=
  @Fills.splitC 16 17 8 9 27 30 0 0 26 30 56 (box_779) (box_786)

private theorem box_788 : Fills 16 34 17 113 0 0 113 :=
  @Fills.splitB 16 17 17 17 56 57 0 0 0 57 56 (box_774) (box_787)

private theorem box_789 : Fills 16 34 34 226 0 0 0 :=
  @Fills.splitC 16 34 17 17 113 113 0 0 0 0 0 (box_788) (box_788)

private theorem box_790 : Fills 2 7 6 1 3 5 5 :=
  check_sound (decodeTree 8 63 17874006465820023894136513734998087716534298797751360633439003111225502734823995404445475147707461659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_791 : Fills 6 3 6 0 2 18 7 :=
  check_sound (decodeTree 16 63 115825666235300848691116213338571458794244241947947434553561228008841703657524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_792 : Fills 6 4 6 0 2 18 10 :=
  check_sound (decodeTree 16 63 57602792187177698490000374737933640287570758947184175788528370944064497784165005549326427115358358177668809334480986023391394081962746626692959817108112039790317620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_793 : Fills 6 7 6 0 4 18 17 :=
  @Fills.splitB 6 3 4 6 0 0 2 2 18 7 10 (box_791) (box_792)

private theorem box_794 : Fills 8 7 6 1 3 23 22 :=
  @Fills.splitA 2 6 7 6 1 0 3 5 18 5 17 (box_790) (box_793)

private theorem box_795 : Fills 4 7 4 0 1 8 13 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066654715442657832333616788067326978952834393835590488646691166862605041832157194715541830281798588381683739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_796 : Fills 4 7 4 1 0 9 9 :=
  check_sound (decodeTree 8 63 105727735567959014970743936008955966202486780390482447742733234267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_797 : Fills 8 7 4 1 0 17 22 :=
  @Fills.splitA 4 4 7 4 0 1 0 8 9 13 9 (box_795) (box_796)

private theorem box_798 : Fills 8 7 8 2 0 34 21 :=
  @Fills.splitC 8 7 4 4 1 1 0 0 17 17 21 (box_797) (box_797)

private theorem box_799 : Fills 8 7 14 3 3 57 20 :=
  @Fills.splitC 8 7 6 8 1 2 3 0 23 34 20 (box_794) (box_798)

private theorem box_800 : Fills 4 4 6 0 0 15 6 :=
  check_sound (decodeTree 8 63 403319303771816310770965332065414299783656236230782994731028).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_801 : Fills 4 4 6 0 0 12 8 :=
  check_sound (decodeTree 8 63 662995185316292492681814826709769592210269414968770895876752002292951957144414598763433443586597206408591821768484985626652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_802 : Fills 8 4 6 0 0 27 14 :=
  @Fills.splitA 4 4 4 6 0 0 0 15 12 6 8 (box_800) (box_801)

private theorem box_803 : Fills 2 4 6 1 0 5 3 :=
  check_sound (decodeTree 8 63 6295515697283427527878700461421069135675083985324346028060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_804 : Fills 6 4 6 0 1 21 9 :=
  check_sound (decodeTree 16 63 57602846689917560406654087522580986522482140522606625214755727516688126898713129245579185151752908988390861444370910586360013945092554589343304883865826040400379939).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_805 : Fills 8 4 6 1 0 26 12 :=
  @Fills.splitA 2 6 4 6 1 0 0 5 21 3 9 (box_803) (box_804)

private theorem box_806 : Fills 8 8 6 1 0 26 26 :=
  @Fills.splitB 8 4 4 6 0 1 0 0 26 14 12 (box_802) (box_805)

private theorem box_807 : Fills 8 2 4 1 0 16 5 :=
  check_sound (decodeTree 16 63 115827426610096431142900015773550345683349331598500942008194349182014319722562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_808 : Fills 6 6 4 0 1 13 15 :=
  check_sound (decodeTree 16 63 14745656603114541837615892311273904546167864738181302011081935011639854906933836042721946602023922937328474616269702367033424328746899960275273204535630258945176043556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_809 : Fills 8 6 4 1 0 16 20 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 13 5 15 (box_803.swap23) (box_808)

private theorem box_810 : Fills 8 8 4 2 0 15 25 :=
  @Fills.splitB 8 2 6 4 1 1 0 0 15 5 20 (box_807) (box_809)

private theorem box_811 : Fills 8 4 4 0 0 16 16 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305490498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_812 : Fills 8 4 4 2 1 14 9 :=
  check_sound (decodeTree 8 63 27391835153596984670140843883659941137850153466823622377193551211045586882247921054130200578012160618496226596495787254266839235666561482292233754915794466).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_813 : Fills 8 8 4 2 1 14 25 :=
  @Fills.splitB 8 4 4 4 0 2 0 1 14 16 9 (box_811) (box_812)

private theorem box_814 : Fills 8 8 8 4 1 29 23 :=
  @Fills.splitC 8 8 4 4 2 2 0 1 15 14 23 (box_810) (box_813)

private theorem box_815 : Fills 8 8 14 5 1 55 22 :=
  @Fills.splitC 8 8 6 8 1 4 0 1 26 29 22 (box_806) (box_814)

private theorem box_816 : Fills 8 15 14 8 4 52 42 :=
  @Fills.splitB 8 7 8 14 3 5 3 1 52 20 22 (box_799) (box_815)

private theorem box_817 : Fills 4 7 4 0 2 8 12 :=
  check_sound (decodeTree 8 63 36803503149133050817011060381894930034849997202305566352002438386799438646294689563490226577385627079528987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_818 : Fills 4 7 7 1 3 13 11 :=
  @Fills.splitC 4 7 3 4 1 0 1 2 5 8 11 (box_586) (box_817)

private theorem box_819 : Fills 4 7 7 1 3 15 9 :=
  check_sound (decodeTree 8 63 52580859630935488981708920365861855348326772207692545196534196439031992000353419961787489059169664445274360998609103726789417795746992972454628892206620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_820 : Fills 8 7 7 2 2 28 20 :=
  @Fills.splitA 4 4 7 7 1 1 2 13 15 11 9 (box_818) (box_819)

private theorem box_821 : Fills 2 4 7 1 0 6 3 :=
  check_sound (decodeTree 8 63 432623100477687678590899488433956145911560764617815500302254185492508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_822 : Fills 6 4 7 0 1 23 10 :=
  check_sound (decodeTree 16 63 9126274125584277974274831629911631145021728968543601452388800755867138186761165031998167445572370821318562554915788188864498157082966590389115056738026386170746646207807573467287972668393459764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_823 : Fills 8 4 7 1 0 29 13 :=
  @Fills.splitA 2 6 4 7 1 0 0 6 23 3 10 (box_821) (box_822)

private theorem box_824 : Fills 8 8 7 2 0 28 26 :=
  @Fills.splitB 8 4 4 7 1 1 0 0 28 13 13 (box_823) (box_823)

private theorem box_825 : Fills 8 15 7 4 2 26 46 :=
  @Fills.splitB 8 7 8 7 2 2 2 0 26 20 26 (box_820) (box_824)

private theorem box_826 : Fills 8 7 2 2 0 6 20 :=
  check_sound (decodeTree 16 63 286475301660302777085241094675299838781925927353082872420866906842937718054714226785359024831003798801352886163935291878327937370968980602428166793028179002887920658595986358238887674270855490).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_827 : Fills 4 3 6 0 0 12 6 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753374784454159456718960498878266246012758663979036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_828 : Fills 4 4 6 0 3 12 6 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186356169651583190269367859950157925866003162363800384007369490971399827908081598996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_829 : Fills 4 7 6 0 3 12 12 :=
  @Fills.splitB 4 3 4 6 0 0 0 3 12 6 6 (box_827) (box_828)

private theorem box_830 : Fills 4 7 6 1 2 13 9 :=
  check_sound (decodeTree 8 63 11940512256622823314240962232552658046426367371163464035383331321821563999472005219581435605410996667046546631864382933835883469310842778203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_831 : Fills 8 7 6 1 2 25 21 :=
  @Fills.splitA 4 4 7 6 0 1 2 12 13 12 9 (box_829) (box_830)

private theorem box_832 : Fills 8 7 8 3 2 31 19 :=
  @Fills.splitC 8 7 2 6 2 1 0 2 6 25 19 (box_826) (box_831)

private theorem box_833 : Fills 8 8 2 0 0 9 28 :=
  check_sound (decodeTree 16 63 14749254855469480394136558748671072444132778371489807559199154328344870008934755099467900034630692172100366462003423817516623521467220068471997222863546203600222814275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_834 : Fills 8 8 2 0 1 8 28 :=
  check_sound (decodeTree 32 63 8863607305677182046705023345706442005953819615662850486558103832949689424018694711710102717696200615200760613168682016369229354872612410230324100642231740348875102989479947053465955788904094952114365744897290092402084210181208546600870894730003352011092654687642025224428322947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_835 : Fills 8 8 4 0 1 17 28 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 9 8 28 (box_833) (box_834)

private theorem box_836 : Fills 8 8 8 0 2 34 28 :=
  @Fills.splitC 8 8 4 4 0 0 1 1 17 17 28 (box_835) (box_835)

private theorem box_837 : Fills 8 15 8 3 4 31 47 :=
  @Fills.splitB 8 7 8 8 3 0 2 2 31 19 28 (box_832) (box_836)

private theorem box_838 : Fills 8 15 15 7 6 57 43 :=
  @Fills.splitC 8 15 7 8 4 3 2 4 26 31 43 (box_825) (box_837)

private theorem box_839 : Fills 8 15 29 15 10 109 35 :=
  @Fills.splitC 8 15 14 15 8 7 4 6 52 57 35 (box_816) (box_838)

private theorem box_840 : Fills 8 2 6 0 1 26 6 :=
  check_sound (decodeTree 16 63 9176794179073745703017594614688792044533594073527711816517294576348866330480029712648730105237690011340866).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_841 : Fills 2 6 6 1 0 5 5 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753340731216241300457423373836463911964738981834780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_842 : Fills 6 6 2 0 0 7 15 :=
  check_sound (decodeTree 8 63 470811753564380089357276607394752900362425109193207833251859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_843 : Fills 6 6 6 0 1 20 15 :=
  @Fills.splitC 6 6 2 4 0 0 0 1 7 13 15 (box_842) (box_808)

private theorem box_844 : Fills 8 6 6 1 0 25 20 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 20 5 15 (box_841) (box_843)

private theorem box_845 : Fills 8 8 6 1 1 25 26 :=
  @Fills.splitB 8 2 6 6 0 1 1 0 25 6 20 (box_840) (box_844)

private theorem box_846 : Fills 4 8 4 0 0 10 12 :=
  check_sound (decodeTree 8 63 1904621562026346224362065397332186813458072881172655564981122172838024782528798755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_847 : Fills 4 8 4 0 2 9 12 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383657623052039401747325303269033115495733595032911544595426051431659906064488666105537059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_848 : Fills 4 8 8 0 2 19 12 :=
  @Fills.splitC 4 8 4 4 0 0 0 2 10 9 12 (box_846) (box_847)

private theorem box_849 : Fills 4 8 4 0 1 8 15 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589277825010455119782183357085446457229168717351333122347324134949843297303307354417817552786830131267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_850 : Fills 4 8 8 0 2 16 15 :=
  @Fills.splitC 4 8 4 4 0 0 1 1 8 8 15 (box_849) (box_849)

private theorem box_851 : Fills 8 8 8 0 2 35 27 :=
  @Fills.splitA 4 4 8 8 0 0 2 19 16 12 15 (box_848) (box_850)

private theorem box_852 : Fills 8 8 14 1 3 60 26 :=
  @Fills.splitC 8 8 6 8 1 0 1 2 25 35 26 (box_845) (box_851)

private theorem box_853 : Fills 8 8 8 4 0 30 23 :=
  @Fills.splitC 8 8 4 4 2 2 0 0 15 15 23 (box_810) (box_810)

private theorem box_854 : Fills 8 8 14 5 0 56 22 :=
  @Fills.splitC 8 8 6 8 1 4 0 0 26 30 22 (box_806) (box_853)

private theorem box_855 : Fills 8 16 14 6 3 55 48 :=
  @Fills.splitB 8 8 8 14 1 5 3 0 55 26 22 (box_852) (box_854)

private theorem box_856 : Fills 8 4 3 1 0 11 13 :=
  check_sound (decodeTree 8 63 2042508477457012118437496767133531188394682412198117871466319390405263103135296761952335386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_857 : Fills 8 8 3 2 0 10 26 :=
  @Fills.splitB 8 4 4 3 1 1 0 0 10 13 13 (box_856) (box_856)

private theorem box_858 : Fills 8 8 7 2 1 27 26 :=
  @Fills.splitC 8 8 3 4 2 0 0 1 10 17 26 (box_857) (box_835)

private theorem box_859 : Fills 8 8 15 2 3 61 26 :=
  @Fills.splitC 8 8 7 8 2 0 1 2 27 34 26 (box_858) (box_836)

private theorem box_860 : Fills 4 4 7 1 2 14 5 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383657623052039401747325303089106959942952514434546971591396995001787743671893989551362652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_861 : Fills 8 4 7 2 1 28 10 :=
  @Fills.splitA 4 4 4 7 1 1 1 14 14 5 5 (box_860) (box_860)

private theorem box_862 : Fills 8 8 7 3 1 27 23 :=
  @Fills.splitB 8 4 4 7 2 1 1 0 27 10 13 (box_861) (box_823)

private theorem box_863 : Fills 8 4 4 0 0 18 14 :=
  check_sound (decodeTree 16 63 14749254855469480394136753191055495812681248819762180095695849828725395355789069318437585929407231107155692013579543841525545422412787960200662707587949985570209955906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_864 : Fills 8 4 4 0 1 18 12 :=
  check_sound (decodeTree 16 63 57602791972649702909850639956290954337611023785390195268228465634103915684111037944319450627373386551239534488678248886643107290523090432223707738112089448235044930).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_865 : Fills 8 8 4 0 1 18 26 :=
  @Fills.splitB 8 4 4 4 0 0 0 1 18 14 12 (box_863) (box_864)

private theorem box_866 : Fills 8 4 4 2 0 13 12 :=
  check_sound (decodeTree 16 63 57603670666750199627894157639593236709912179899893180581560908762993868647920054434815972721998652050090957729183086304384690314603797089586113866554598643108175938).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_867 : Fills 8 8 4 4 1 11 22 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 11 12 10 (box_866) (box_697)

private theorem box_868 : Fills 8 8 8 4 2 29 22 :=
  @Fills.splitC 8 8 4 4 0 4 1 1 18 11 22 (box_865) (box_867)

private theorem box_869 : Fills 8 8 15 7 3 56 19 :=
  @Fills.splitC 8 8 7 8 3 4 1 2 27 29 19 (box_862) (box_868)

private theorem box_870 : Fills 8 16 15 9 6 54 45 :=
  @Fills.splitB 8 8 8 15 2 7 3 3 54 26 19 (box_859) (box_869)

private theorem box_871 : Fills 8 16 29 15 9 109 39 :=
  @Fills.splitC 8 16 14 15 6 9 3 6 55 54 39 (box_855) (box_870)

private theorem box_872 : Fills 8 31 29 30 19 94 74 :=
  @Fills.splitB 8 15 16 29 15 15 10 9 94 35 39 (box_839) (box_871)

private theorem box_873 : Fills 6 2 6 0 0 21 5 :=
  check_sound (decodeTree 8 63 12572641366232339247659860212582090943372526962719830405140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_874 : Fills 6 6 6 0 1 21 14 :=
  @Fills.splitB 6 2 4 6 0 0 0 1 21 5 9 (box_873) (box_804)

private theorem box_875 : Fills 8 6 6 1 0 26 19 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 21 5 14 (box_841) (box_874)

private theorem box_876 : Fills 8 10 6 1 0 26 33 :=
  @Fills.splitB 8 4 6 6 0 1 0 0 26 14 19 (box_802) (box_875)

private theorem box_877 : Fills 8 4 2 1 0 7 12 :=
  check_sound (decodeTree 8 63 29729633084958151070308404529059211164101956740219598285246813032616974533388322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_878 : Fills 8 4 8 2 0 33 11 :=
  @Fills.splitC 8 4 2 6 1 1 0 0 7 26 11 (box_877) (box_805)

private theorem box_879 : Fills 4 6 4 0 0 10 9 :=
  check_sound (decodeTree 8 63 403319303771816310770965332065414299783656236230783263191059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_880 : Fills 8 6 4 0 0 18 21 :=
  @Fills.splitA 4 4 6 4 0 0 0 8 10 12 9 (box_801.swap23) (box_879)

private theorem box_881 : Fills 8 6 8 1 0 34 20 :=
  @Fills.splitC 8 6 4 4 0 1 0 0 18 16 20 (box_880) (box_809)

private theorem box_882 : Fills 8 10 8 3 0 32 31 :=
  @Fills.splitB 8 4 6 8 2 1 0 0 32 11 20 (box_878) (box_881)

private theorem box_883 : Fills 8 10 14 4 0 58 30 :=
  @Fills.splitC 8 10 6 8 1 3 0 0 26 32 30 (box_876) (box_882)

private theorem box_884 : Fills 4 5 7 1 3 13 7 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118320175904957027675311829337723942807225138608282129920690733460044694348747356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_885 : Fills 8 5 7 2 2 26 14 :=
  @Fills.splitA 4 4 5 7 1 1 2 13 13 7 7 (box_884) (box_884)

private theorem box_886 : Fills 8 5 3 1 0 11 17 :=
  check_sound (decodeTree 16 63 12197866345276268386621798131795847933257863484189279394912353407153524373489941904820235281469357107090912704448777606216398495645748533211186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_887 : Fills 8 5 7 1 1 27 17 :=
  @Fills.splitC 8 5 3 4 1 0 0 1 11 16 17 (box_886) (box_718.swap23)

private theorem box_888 : Fills 8 10 7 3 3 25 31 :=
  @Fills.splitB 8 5 5 7 2 1 2 1 25 14 17 (box_885) (box_887)

private theorem box_889 : Fills 8 4 8 0 1 34 14 :=
  @Fills.splitC 8 4 4 4 0 0 0 1 18 16 14 (box_863) (box_735.swap23)

private theorem box_890 : Fills 8 6 2 0 1 8 20 :=
  check_sound (decodeTree 16 63 57602795191456304943296914366508812015227057278651651272972770869360396443316578404129896836167206256941216085945274213729722214649303788682004579497033613524484162).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_891 : Fills 4 6 6 1 1 11 10 :=
  check_sound (decodeTree 8 63 56401204464290098569053453255413015435829458669147915005437129201968354096624285917836048231037109988280217888283867644689406061260952186914821858628521383800916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_892 : Fills 4 6 6 1 1 13 8 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383657623052039401747325303269083332309616778751959209746660273910359422270570135290499092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_893 : Fills 8 6 6 2 0 24 18 :=
  @Fills.splitA 4 4 6 6 1 1 0 11 13 10 8 (box_891) (box_892)

private theorem box_894 : Fills 8 6 8 2 1 32 18 :=
  @Fills.splitC 8 6 2 6 0 2 1 0 8 24 18 (box_890) (box_893)

private theorem box_895 : Fills 8 10 8 2 2 32 32 :=
  @Fills.splitB 8 4 6 8 0 2 1 1 32 14 18 (box_889) (box_894)

private theorem box_896 : Fills 8 10 15 5 5 57 29 :=
  @Fills.splitC 8 10 7 8 3 2 3 2 25 32 29 (box_888) (box_895)

private theorem box_897 : Fills 8 10 29 9 5 115 25 :=
  @Fills.splitC 8 10 14 15 4 5 0 5 58 57 25 (box_883) (box_896)

private theorem box_898 : Fills 4 4 6 0 2 13 6 :=
  check_sound (decodeTree 8 63 140360047035844129543070617614382904551189877195942086478701679039510187238502043921492604165280088596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_899 : Fills 4 4 6 1 1 11 6 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275100931562839864211702068617523284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_900 : Fills 8 4 6 1 1 24 12 :=
  @Fills.splitA 4 4 4 6 0 1 1 13 11 6 6 (box_898) (box_899)

private theorem box_901 : Fills 8 6 6 2 0 23 19 :=
  @Fills.splitA 4 4 6 6 1 1 0 13 10 8 11 (box_892) (box_891.swap23)

private theorem box_902 : Fills 8 10 6 3 1 22 31 :=
  @Fills.splitB 8 4 6 6 1 2 1 0 22 12 19 (box_900) (box_901)

private theorem box_903 : Fills 8 10 14 6 1 54 28 :=
  @Fills.splitC 8 10 6 8 3 3 1 0 22 32 28 (box_902) (box_882)

private theorem box_904 : Fills 8 11 7 3 2 27 33 :=
  @Fills.splitB 8 4 7 7 1 2 0 2 27 13 20 (box_823) (box_820)

private theorem box_905 : Fills 8 11 14 6 4 54 30 :=
  @Fills.splitC 8 11 7 7 3 3 2 2 27 27 30 (box_904) (box_904)

private theorem box_906 : Fills 8 21 14 12 5 48 58 :=
  @Fills.splitB 8 10 11 14 6 6 1 4 48 28 30 (box_903) (box_905)

private theorem box_907 : Fills 8 2 7 2 0 27 4 :=
  check_sound (decodeTree 16 63 17075272779442544977405528617377208151168916882882206565486591138180793703106817402250420207594747358527833421937285548041525829812944933424336316466470390487364625102851051270248182066).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_908 : Fills 8 10 7 4 1 25 30 :=
  @Fills.splitB 8 2 8 7 2 2 0 1 25 4 26 (box_907) (box_858)

private theorem box_909 : Fills 8 10 15 7 1 57 27 :=
  @Fills.splitC 8 10 7 8 4 3 1 0 25 32 27 (box_908) (box_882)

private theorem box_910 : Fills 8 5 4 0 2 16 16 :=
  check_sound (decodeTree 16 63 16213991859371810619661477485350965481904383287819468218587246829864634029117241203597428691354597023090418374688650000065166634877185170725689843565384956075793796481244364046402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_911 : Fills 8 5 4 1 0 17 15 :=
  check_sound (decodeTree 16 63 14749254855469480803313505773041970090109351860455268677063060614004684636651171573228142276618432113693583164778225035736223109209083798940407360945345996937651388482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_912 : Fills 8 5 8 1 2 33 15 :=
  @Fills.splitC 8 5 4 4 0 1 2 0 16 17 15 (box_910) (box_911)

private theorem box_913 : Fills 8 11 8 3 3 31 33 :=
  @Fills.splitB 8 5 6 8 1 2 2 1 31 15 18 (box_912) (box_894)

private theorem box_914 : Fills 8 11 15 6 5 58 30 :=
  @Fills.splitC 8 11 7 8 3 3 2 3 27 31 30 (box_904) (box_913)

private theorem box_915 : Fills 8 21 15 13 6 51 57 :=
  @Fills.splitB 8 10 11 15 7 6 1 5 51 27 30 (box_909) (box_914)

private theorem box_916 : Fills 8 21 29 25 11 99 45 :=
  @Fills.splitC 8 21 14 15 12 13 5 6 48 51 45 (box_906) (box_915)

private theorem box_917 : Fills 8 31 29 34 16 90 70 :=
  @Fills.splitB 8 10 21 29 9 25 5 11 90 25 45 (box_897) (box_916)

private theorem box_918 : Fills 8 31 58 64 35 184 40 :=
  @Fills.splitC 8 31 29 29 30 34 19 16 94 90 40 (box_872) (box_917)

private theorem box_919 : Fills 8 31 58 60 38 188 44 :=
  @Fills.splitC 8 31 29 29 30 30 19 19 94 94 44 (box_872) (box_872)

private theorem box_920 : Fills 8 62 58 124 73 124 84 :=
  @Fills.splitB 8 31 31 58 64 60 35 38 124 40 44 (box_918) (box_919)

private theorem box_921 : Fills 8 124 58 248 146 0 168 :=
  @Fills.splitB 8 62 62 58 124 124 73 73 0 84 84 (box_920) (box_920)

private theorem box_922 : Fills 8 6 2 0 0 7 27 :=
  check_sound (decodeTree 16 63 666221180264401287329877359321168975642981322396663700445731709111657818239845291248721238574746633487225772762510548287554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_923 : Fills 8 8 2 1 1 6 28 :=
  check_sound (decodeTree 32 63 208598020409343861819790104341804543270964623785591079158419098179847786983788986039487020755075332698034696659723097174022891348121744121659879708287462890020674130190086871844063548327457595538551414655944113254531399469108814198977069187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_924 : Fills 8 14 2 1 1 6 55 :=
  @Fills.splitB 8 6 8 2 0 1 0 1 6 27 28 (box_922) (box_923)

private theorem box_925 : Fills 8 8 2 0 1 7 32 :=
  check_sound (decodeTree 32 63 5783779151084231077905669362102777036471860067963070854154180108599137237364044430332951448948540427158142006199546469127940767257977062810991063354046416072564483949063366559933339979389600933348602619368919571859224133763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_926 : Fills 8 16 2 1 2 6 60 :=
  @Fills.splitB 8 8 8 2 0 1 1 1 6 32 28 (box_925) (box_923)

private theorem box_927 : Fills 8 30 2 2 3 5 115 :=
  @Fills.splitB 8 14 16 2 1 1 1 2 5 55 60 (box_924) (box_926)

private theorem box_928 : Fills 8 8 2 0 0 7 36 :=
  check_sound (decodeTree 32 63 5146884542184088719758976777152755252802784552719617940873387979819522692073209342257851575315342292082584332246078248804584626787456126396662472632023574980786108262687600345912702299193811483341066694819971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_929 : Fills 8 16 2 1 1 6 64 :=
  @Fills.splitB 8 8 8 2 0 1 0 1 6 36 28 (box_928) (box_923)

private theorem box_930 : Fills 8 32 2 2 3 5 124 :=
  @Fills.splitB 8 16 16 2 1 1 2 1 5 60 64 (box_926) (box_929)

private theorem box_931 : Fills 8 62 2 4 6 3 239 :=
  @Fills.splitB 8 30 32 2 2 2 3 3 3 115 124 (box_927) (box_930)

private theorem box_932 : Fills 8 2 7 0 0 28 8 :=
  check_sound (decodeTree 16 63 4563832981003721921812333641415397969544688009980368790888581334496208205028218677033665319773096881043112799460842771614797760978438569002209167481582942929740080197992567356411350873949921346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_933 : Fills 8 2 15 0 1 56 8 :=
  @Fills.splitC 8 2 7 8 0 0 0 1 28 28 8 (box_932) (box_834.swap23)

private theorem box_934 : Fills 8 2 30 0 2 112 8 :=
  @Fills.splitC 8 2 15 15 0 0 1 1 56 56 8 (box_933) (box_933)

private theorem box_935 : Fills 8 2 7 0 1 24 8 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457726361913505478406990575415932511917025940920526631283418568951427134052601741943862478845833052686945488616232058085187623608895748259344447417288795406402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_936 : Fills 8 2 15 0 2 52 8 :=
  @Fills.splitC 8 2 7 8 0 0 1 1 24 28 8 (box_935) (box_834.swap23)

private theorem box_937 : Fills 8 2 8 1 1 24 7 :=
  check_sound (decodeTree 32 63 277282780798059810278036337778523649859174310093042467291891157156695044291663611545760340687774303536180006468686532544403620092829300068872464532770957346213061698837156199812540405637304222348544998034441887018823777885617304303485041378792472916164104273931291750962299012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_938 : Fills 8 2 15 1 1 52 7 :=
  @Fills.splitC 8 2 7 8 0 1 0 1 28 24 7 (box_932) (box_937)

private theorem box_939 : Fills 8 2 30 1 3 104 7 :=
  @Fills.splitC 8 2 15 15 0 1 2 1 52 52 7 (box_936) (box_938)

private theorem box_940 : Fills 8 2 60 1 5 216 7 :=
  @Fills.splitC 8 2 30 30 0 1 2 3 112 104 7 (box_934) (box_939)

private theorem box_941 : Fills 8 30 2 2 2 5 119 :=
  @Fills.splitB 8 14 16 2 1 1 1 1 5 55 64 (box_924) (box_929)

private theorem box_942 : Fills 8 16 2 2 2 5 56 :=
  @Fills.splitB 8 8 8 2 1 1 1 1 5 28 28 (box_923) (box_923)

private theorem box_943 : Fills 8 30 2 3 3 4 111 :=
  @Fills.splitB 8 14 16 2 1 2 1 2 4 55 56 (box_924) (box_942)

private theorem box_944 : Fills 8 60 2 5 5 2 230 :=
  @Fills.splitB 8 30 30 2 2 3 2 3 2 119 111 (box_941) (box_943)

private theorem box_945 : Fills 2 7 6 0 3 6 6 :=
  check_sound (decodeTree 8 63 140360047053668691658996638453584884176311786927771257073282157070182870689989047104962213060998475803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_946 : Fills 6 3 6 0 1 16 9 :=
  check_sound (decodeTree 16 63 9176794691868085093756286941000459331057100626840688864178560158222440292689083421024374042502138895597620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_947 : Fills 6 4 6 2 0 14 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533884755132045435419988273676343490475825978695509413653821899948894392034028153494038689609893229981788).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_948 : Fills 6 7 6 2 1 14 19 :=
  @Fills.splitB 6 3 4 6 0 2 1 0 14 9 10 (box_946) (box_947)

private theorem box_949 : Fills 8 7 6 2 1 20 25 :=
  @Fills.splitA 2 6 7 6 0 2 1 6 14 6 19 (box_945) (box_948)

private theorem box_950 : Fills 8 3 6 1 0 21 11 :=
  check_sound (decodeTree 16 63 57603673885612437314160995406326035170761291766980856432418115781427607645276137277389683048565429797090244262082583163157888813526637642648997947902179549426897186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_951 : Fills 4 4 6 0 1 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033417267188709338371175337467348156976586780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_952 : Fills 8 4 6 0 1 22 16 :=
  @Fills.splitA 4 4 4 6 0 0 1 11 11 8 8 (box_951) (box_951)

private theorem box_953 : Fills 8 7 6 1 1 21 27 :=
  @Fills.splitB 8 3 4 6 1 0 0 1 21 11 16 (box_950) (box_952)

private theorem box_954 : Fills 8 14 6 3 2 19 52 :=
  @Fills.splitB 8 7 7 6 2 1 1 1 19 25 27 (box_949) (box_953)

private theorem box_955 : Fills 8 6 2 1 1 5 22 :=
  check_sound (decodeTree 16 63 12846007482415971699544377891337843177756636809772393959499398121911518634254274160953321465931953221392828078295976139999133936399961155777846976578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_956 : Fills 8 6 6 2 0 21 21 :=
  @Fills.splitA 4 4 6 6 1 1 0 10 11 11 10 (box_891.swap23) (box_891)

private theorem box_957 : Fills 8 6 8 3 1 26 20 :=
  @Fills.splitC 8 6 2 6 1 2 1 0 5 21 20 (box_955) (box_956)

private theorem box_958 : Fills 8 8 4 0 2 14 32 :=
  @Fills.splitB 8 4 4 4 0 0 1 1 14 16 16 (box_735) (box_735)

private theorem box_959 : Fills 8 8 2 0 0 8 32 :=
  check_sound (decodeTree 32 63 8863615758389680471042973662111430841404884763868874921949438065545857522747320160396434338517572796688656134989558622158178761177561620180210982035273218577959396113822833960088391902489820750609408060304180351890396295892282445732957106568199643585151445022064294628677386371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_960 : Fills 8 8 4 0 1 15 32 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 8 7 32 (box_959) (box_925)

private theorem box_961 : Fills 8 8 8 0 3 29 32 :=
  @Fills.splitC 8 8 4 4 0 0 2 1 14 15 32 (box_958) (box_960)

private theorem box_962 : Fills 8 14 8 3 4 26 52 :=
  @Fills.splitB 8 6 8 8 3 0 1 3 26 20 32 (box_957) (box_961)

private theorem box_963 : Fills 8 14 14 6 6 45 49 :=
  @Fills.splitC 8 14 6 8 3 3 2 4 19 26 49 (box_954) (box_962)

private theorem box_964 : Fills 8 14 28 12 12 90 43 :=
  @Fills.splitC 8 14 14 14 6 6 6 6 45 45 43 (box_963) (box_963)

private theorem box_965 : Fills 4 7 3 1 2 4 12 :=
  check_sound (decodeTree 8 63 85240325089858410110170805088958570506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_966 : Fills 4 7 7 1 3 12 12 :=
  @Fills.splitC 4 7 3 4 1 0 2 1 4 8 12 (box_965) (box_795)

private theorem box_967 : Fills 8 7 7 2 2 23 25 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 11 12 13 (box_966) (box_818.swap23)

private theorem box_968 : Fills 8 7 14 4 4 46 23 :=
  @Fills.splitC 8 7 7 7 2 2 2 2 23 23 23 (box_967) (box_967)

private theorem box_969 : Fills 8 4 7 0 1 26 16 :=
  @Fills.splitA 4 4 4 7 0 0 1 13 13 8 8 (box_795.swap23) (box_795.swap23)

private theorem box_970 : Fills 8 8 7 0 2 26 32 :=
  @Fills.splitB 8 4 4 7 0 0 1 1 26 16 16 (box_969) (box_969)

private theorem box_971 : Fills 8 3 7 2 0 22 10 :=
  @Fills.splitA 4 4 3 7 1 1 0 11 11 5 5 (box_586.swap23) (box_586.swap23)

private theorem box_972 : Fills 4 5 3 0 0 6 10 :=
  check_sound (decodeTree 8 63 432624544104365360557125553630661667331211493827271174758086111477779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_973 : Fills 4 5 7 1 2 11 9 :=
  @Fills.splitC 4 5 3 4 0 1 0 2 6 5 9 (box_972) (box_685)

private theorem box_974 : Fills 8 5 7 2 1 22 18 :=
  @Fills.splitA 4 4 5 7 1 1 1 11 11 9 9 (box_973) (box_973)

private theorem box_975 : Fills 8 8 7 4 1 20 28 :=
  @Fills.splitB 8 3 5 7 2 2 0 1 20 10 18 (box_971) (box_974)

private theorem box_976 : Fills 8 8 14 4 3 46 28 :=
  @Fills.splitC 8 8 7 7 0 4 2 1 26 20 28 (box_970) (box_975)

private theorem box_977 : Fills 8 15 14 8 7 42 51 :=
  @Fills.splitB 8 7 8 14 4 4 4 3 42 23 28 (box_968) (box_976)

private theorem box_978 : Fills 4 7 3 0 0 6 14 :=
  check_sound (decodeTree 8 63 140394691458467564404213009521945680839654426581893863560830806877686540734410961768941650706885599259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_979 : Fills 8 7 3 0 0 12 28 :=
  @Fills.splitA 4 4 7 3 0 0 0 6 6 14 14 (box_978) (box_978)

private theorem box_980 : Fills 4 7 4 0 2 4 19 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579001512438869400755320031519787025005100158902210694386309713148351539981769183409249496416201301617144272029272944647071684384266633836751866903285046689906884659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_981 : Fills 4 7 4 1 1 9 8 :=
  check_sound (decodeTree 8 63 7791547797833205419548999944148642995107949043950176387710370519501378246491997843547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_982 : Fills 8 7 4 1 1 13 27 :=
  @Fills.splitA 4 4 7 4 0 1 1 4 9 19 8 (box_980) (box_981)

private theorem box_983 : Fills 8 7 7 1 1 25 27 :=
  @Fills.splitC 8 7 3 4 0 1 0 1 12 13 27 (box_979) (box_982)

private theorem box_984 : Fills 8 7 14 2 2 50 26 :=
  @Fills.splitC 8 7 7 7 1 1 1 1 25 25 26 (box_983) (box_983)

private theorem box_985 : Fills 4 4 6 0 2 10 8 :=
  check_sound (decodeTree 8 63 432623100422761700464817337871344754688276877528854957605357779046940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_986 : Fills 8 4 6 1 1 21 14 :=
  @Fills.splitA 4 4 4 6 0 1 1 10 11 8 6 (box_985) (box_899)

private theorem box_987 : Fills 8 8 6 1 2 21 30 :=
  @Fills.splitB 8 4 4 6 0 1 1 1 21 16 14 (box_952) (box_986)

private theorem box_988 : Fills 8 4 4 0 1 15 15 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836121004658393211089916633865674087778869447677852061674114270203567760965698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_989 : Fills 8 4 8 0 2 30 15 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 15 15 15 (box_988) (box_988)

private theorem box_990 : Fills 8 4 8 0 1 30 16 :=
  @Fills.splitC 8 4 4 4 0 0 0 1 16 14 16 (box_811) (box_735)

private theorem box_991 : Fills 8 8 8 0 3 30 31 :=
  @Fills.splitB 8 4 4 8 0 0 2 1 30 15 16 (box_989) (box_990)

private theorem box_992 : Fills 8 8 14 1 5 51 30 :=
  @Fills.splitC 8 8 6 8 1 0 2 3 21 30 30 (box_987) (box_991)

private theorem box_993 : Fills 8 15 14 3 7 49 56 :=
  @Fills.splitB 8 7 8 14 2 1 2 5 49 26 30 (box_984) (box_992)

private theorem box_994 : Fills 8 15 28 11 14 91 48 :=
  @Fills.splitC 8 15 14 14 8 3 7 7 42 49 48 (box_977) (box_993)

private theorem box_995 : Fills 8 29 28 23 26 79 91 :=
  @Fills.splitB 8 14 15 28 12 11 12 14 79 43 48 (box_964) (box_994)

private theorem box_996 : Fills 4 6 4 3 0 4 9 :=
  check_sound (decodeTree 8 63 662992972358831864785377819829574265926462920274093468649019458225498585432602584077929208347062595023653880302791306129491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_997 : Fills 4 6 7 3 0 10 9 :=
  @Fills.splitC 4 6 3 4 0 3 0 0 6 4 9 (box_827.swap23) (box_996)

private theorem box_998 : Fills 8 6 7 3 0 22 21 :=
  @Fills.splitA 4 4 6 7 3 0 0 10 12 9 12 (box_997) (box_829.swap23)

private theorem box_999 : Fills 8 8 3 0 1 11 32 :=
  check_sound (decodeTree 32 63 6210285575298353855227919520805152290606609554047431663580747327031755702073590018642744216097448680394522534187720333734194808799539769972836111613473356574418305353086022301643429787881912512805831004372361429997422392611507798052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1000 : Fills 8 8 7 0 3 25 32 :=
  @Fills.splitC 8 8 3 4 0 0 1 2 11 14 32 (box_999) (box_958)

private theorem box_1001 : Fills 8 14 7 3 3 22 53 :=
  @Fills.splitB 8 6 8 7 3 0 0 3 22 21 32 (box_998) (box_1000)

private theorem box_1002 : Fills 8 6 4 2 0 12 22 :=
  @Fills.splitA 4 4 6 4 1 1 0 6 6 11 11 (box_899.swap23) (box_899.swap23)

private theorem box_1003 : Fills 6 6 4 0 1 11 18 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366818919291344697232277015317699598469423633854573900460355718380952871143128679276399219593798116344229571170702953236462835142665541172160156132833832054229783818488392319012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1004 : Fills 8 6 4 1 0 14 23 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 11 5 18 (box_803.swap23) (box_1003)

private theorem box_1005 : Fills 8 6 8 3 0 26 21 :=
  @Fills.splitC 8 6 4 4 2 1 0 0 12 14 21 (box_1002) (box_1004)

private theorem box_1006 : Fills 8 14 8 3 3 26 53 :=
  @Fills.splitB 8 6 8 8 3 0 0 3 26 21 32 (box_1005) (box_961)

private theorem box_1007 : Fills 8 14 15 6 6 48 50 :=
  @Fills.splitC 8 14 7 8 3 3 3 3 22 26 50 (box_1001) (box_1006)

private theorem box_1008 : Fills 4 4 7 0 3 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481451929869528123507455941118468992138656639889744432145451305994822242844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1009 : Fills 8 4 7 1 2 25 13 :=
  @Fills.splitA 4 4 4 7 0 1 2 11 14 8 5 (box_1008) (box_860)

private theorem box_1010 : Fills 8 8 7 1 3 25 29 :=
  @Fills.splitB 8 4 4 7 0 1 1 2 25 16 13 (box_969) (box_1009)

private theorem box_1011 : Fills 8 15 7 2 4 24 56 :=
  @Fills.splitB 8 7 8 7 1 1 1 3 24 27 29 (box_983) (box_1010)

private theorem box_1012 : Fills 8 7 8 2 2 26 26 :=
  @Fills.splitC 8 7 4 4 1 1 1 1 13 13 26 (box_982) (box_982)

private theorem box_1013 : Fills 8 4 4 2 0 11 14 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457712953901784668696712669932914452379786485287109766352115963417784540827077426084000913947989447043870496211432949784950655286157071414730416734681919152194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1014 : Fills 8 8 4 4 1 9 26 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 9 14 12 (box_1013) (box_622.swap23)

private theorem box_1015 : Fills 8 8 8 4 3 24 26 :=
  @Fills.splitC 8 8 4 4 0 4 2 1 15 9 26 (box_989.swap23) (box_1014)

private theorem box_1016 : Fills 8 15 8 6 5 22 52 :=
  @Fills.splitB 8 7 8 8 2 4 2 3 22 26 26 (box_1012) (box_1015)

private theorem box_1017 : Fills 8 15 15 8 9 46 50 :=
  @Fills.splitC 8 15 7 8 2 6 4 5 24 22 50 (box_1011) (box_1016)

private theorem box_1018 : Fills 8 29 15 14 15 40 100 :=
  @Fills.splitB 8 14 15 15 6 8 6 9 40 50 50 (box_1007) (box_1017)

private theorem box_1019 : Fills 8 7 7 2 2 24 24 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 12 12 12 (box_966) (box_966)

private theorem box_1020 : Fills 8 14 7 3 3 23 51 :=
  @Fills.splitB 8 7 7 7 2 1 2 1 23 24 27 (box_1019) (box_983)

private theorem box_1021 : Fills 8 7 2 0 2 6 27 :=
  check_sound (decodeTree 32 63 6210279652911832322372179198304273329574721171739141055338037778903658826475962004023000371799923654573796203395573383913889611440475695300654928197163364552496176297499032058844426299734003081237069872670421857371120683641646153858).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1022 : Fills 8 7 8 2 3 26 25 :=
  @Fills.splitC 8 7 2 6 0 2 2 1 6 20 25 (box_1021) (box_949)

private theorem box_1023 : Fills 8 14 8 4 6 24 50 :=
  @Fills.splitB 8 7 7 8 2 2 3 3 24 25 25 (box_1022) (box_1022)

private theorem box_1024 : Fills 8 14 15 7 9 47 47 :=
  @Fills.splitC 8 14 7 8 3 4 3 6 23 24 47 (box_1020) (box_1023)

private theorem box_1025 : Fills 8 15 7 1 3 25 59 :=
  @Fills.splitB 8 7 8 7 1 0 1 2 25 27 32 (box_983) (box_970)

private theorem box_1026 : Fills 8 4 8 0 2 28 16 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 14 14 16 (box_735) (box_735)

private theorem box_1027 : Fills 8 8 8 0 3 28 33 :=
  @Fills.splitB 8 4 4 8 0 0 2 1 28 16 17 (box_1026) (box_835.swap23)

private theorem box_1028 : Fills 8 15 8 2 6 26 58 :=
  @Fills.splitB 8 7 8 8 2 0 3 3 26 25 33 (box_1022) (box_1027)

private theorem box_1029 : Fills 8 15 15 3 9 51 57 :=
  @Fills.splitC 8 15 7 8 1 2 3 6 25 26 57 (box_1025) (box_1028)

private theorem box_1030 : Fills 8 29 15 10 18 44 104 :=
  @Fills.splitB 8 14 15 15 7 3 9 9 44 47 57 (box_1024) (box_1029)

private theorem box_1031 : Fills 8 29 30 24 33 84 90 :=
  @Fills.splitC 8 29 15 15 14 10 15 18 40 44 90 (box_1018) (box_1030)

private theorem box_1032 : Fills 8 29 58 47 59 163 67 :=
  @Fills.splitC 8 29 28 30 23 24 26 33 79 84 67 (box_995) (box_1031)

private theorem box_1033 : Fills 8 15 7 2 5 23 57 :=
  @Fills.splitB 8 7 8 7 2 0 2 3 23 25 32 (box_967) (box_1000)

private theorem box_1034 : Fills 8 8 4 2 1 12 29 :=
  @Fills.splitB 8 4 4 4 0 2 0 1 12 18 11 (box_863.swap23) (box_622)

private theorem box_1035 : Fills 8 8 8 4 2 24 27 :=
  @Fills.splitC 8 8 4 4 2 2 1 1 12 12 27 (box_1034) (box_1034)

private theorem box_1036 : Fills 8 15 8 6 4 22 53 :=
  @Fills.splitB 8 7 8 8 2 4 2 2 22 26 27 (box_1012) (box_1035)

private theorem box_1037 : Fills 8 15 15 8 9 45 51 :=
  @Fills.splitC 8 15 7 8 2 6 5 4 23 22 51 (box_1033) (box_1036)

private theorem box_1038 : Fills 8 15 29 11 16 94 48 :=
  @Fills.splitC 8 15 14 15 3 8 7 9 49 45 48 (box_993) (box_1037)

private theorem box_1039 : Fills 8 4 3 0 0 12 16 :=
  check_sound (decodeTree 16 63 57603673885609175911261879615800901992167644859118585072499497269752370158172424989330824416259340167232791512698187525977313211746924727617752835427989317144305730).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1040 : Fills 8 8 3 0 0 12 32 :=
  @Fills.splitB 8 4 4 3 0 0 0 0 12 16 16 (box_1039) (box_1039)

private theorem box_1041 : Fills 8 8 7 0 1 27 32 :=
  @Fills.splitC 8 8 3 4 0 0 0 1 12 15 32 (box_1040) (box_960)

private theorem box_1042 : Fills 8 8 14 4 2 47 28 :=
  @Fills.splitC 8 8 7 7 0 4 1 1 27 20 28 (box_1041) (box_975)

private theorem box_1043 : Fills 8 2 7 1 0 24 7 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457726361913505478406990575415932511917025940920526631283418568951427134052601741943862478845833052686945488616232058085187623608895748259344447417288795406402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1044 : Fills 8 6 3 0 3 9 22 :=
  check_sound (decodeTree 16 63 21552091902905733363046914380179302391651515534552665607175539123393633420287342436353200108469353538009638597335444334874191334403333635372087983124505507293506287028532417214729946956114467750925173924614519930946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1045 : Fills 8 6 7 0 4 25 22 :=
  @Fills.splitC 8 6 3 4 0 0 3 1 9 16 22 (box_1044) (box_952.swap23)

private theorem box_1046 : Fills 8 8 7 1 4 24 29 :=
  @Fills.splitB 8 2 6 7 1 0 0 4 24 7 22 (box_1043) (box_1045)

private theorem box_1047 : Fills 8 8 14 2 7 49 28 :=
  @Fills.splitC 8 8 7 7 1 1 4 3 24 25 28 (box_1046) (box_1010)

private theorem box_1048 : Fills 8 16 14 6 9 45 56 :=
  @Fills.splitB 8 8 8 14 4 2 2 7 45 28 28 (box_1042) (box_1047)

private theorem box_1049 : Fills 8 4 4 2 0 10 15 :=
  check_sound (decodeTree 16 63 361584101106900516269014995919578162568151594731490827597516244508202754301233355286327762554623929291842707782977816527856773982203593436809093928997167407742590065929472162269196477959337671768083813749290877730870149186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1050 : Fills 8 8 4 4 1 8 28 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 8 15 13 (box_1049) (box_697.swap23)

private theorem box_1051 : Fills 8 8 8 4 2 23 28 :=
  @Fills.splitC 8 8 4 4 0 4 1 1 15 8 28 (box_960) (box_1050)

private theorem box_1052 : Fills 8 8 15 4 3 50 28 :=
  @Fills.splitC 8 8 7 8 0 4 1 2 27 23 28 (box_1041) (box_1051)

private theorem box_1053 : Fills 8 8 15 5 6 49 25 :=
  @Fills.splitC 8 8 7 8 1 4 3 3 25 24 25 (box_1010) (box_1015)

private theorem box_1054 : Fills 8 16 15 9 9 45 53 :=
  @Fills.splitB 8 8 8 15 4 5 3 6 45 28 25 (box_1052) (box_1053)

private theorem box_1055 : Fills 8 16 29 15 18 90 47 :=
  @Fills.splitC 8 16 14 15 6 9 9 9 45 45 47 (box_1048) (box_1054)

private theorem box_1056 : Fills 8 31 29 26 34 79 95 :=
  @Fills.splitB 8 15 16 29 11 15 16 18 79 48 47 (box_1038) (box_1055)

private theorem box_1057 : Fills 8 31 58 52 68 158 69 :=
  @Fills.splitC 8 31 29 29 26 26 34 34 79 79 69 (box_1056) (box_1056)

private theorem box_1058 : Fills 8 60 58 99 127 111 136 :=
  @Fills.splitB 8 29 31 58 47 52 59 68 111 67 69 (box_1032) (box_1057)

private theorem box_1059 : Fills 8 60 60 104 132 113 131 :=
  @Fills.splitC 8 60 2 58 5 99 5 127 2 111 131 (box_944) (box_1058)

private theorem box_1060 : Fills 8 62 60 105 137 112 138 :=
  @Fills.splitB 8 2 60 60 1 104 5 132 112 7 131 (box_940) (box_1059)

private theorem box_1061 : Fills 8 62 62 109 143 115 134 :=
  @Fills.splitC 8 62 2 60 4 105 6 137 3 112 134 (box_931) (box_1060)

private theorem box_1062 : Fills 8 62 64 113 149 118 130 :=
  @Fills.splitC 8 62 2 62 4 109 6 143 3 115 130 (box_931) (box_1061)

private theorem box_1063 : Fills 8 62 66 117 155 121 126 :=
  @Fills.splitC 8 62 2 64 4 113 6 149 3 118 126 (box_931) (box_1062)

private theorem box_1064 : Fills 2 7 6 1 0 5 6 :=
  check_sound (decodeTree 8 63 140394691458467564404201900718384475817155977740518470771021336694148302735232835979444452137792057371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1065 : Fills 6 3 6 0 0 18 9 :=
  check_sound (decodeTree 16 63 1453899348824572977999926805302237543419913976556000747887834170565293343958724432022787571036200333666265653313464352400171120095461428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1066 : Fills 6 7 6 0 1 18 20 :=
  @Fills.splitB 6 3 4 6 0 0 0 1 18 9 11 (box_1065) (box_1003.swap23)

private theorem box_1067 : Fills 8 7 6 1 0 23 26 :=
  @Fills.splitA 2 6 7 6 1 0 0 5 18 6 20 (box_1064) (box_1066)

private theorem box_1068 : Fills 8 7 8 1 2 29 26 :=
  @Fills.splitC 8 7 2 6 0 1 2 0 6 23 26 (box_1021) (box_1067)

private theorem box_1069 : Fills 8 8 8 0 2 30 32 :=
  @Fills.splitC 8 8 4 4 0 0 1 1 15 15 32 (box_960) (box_960)

private theorem box_1070 : Fills 8 15 8 1 4 29 58 :=
  @Fills.splitB 8 7 8 8 1 0 2 2 29 26 32 (box_1068) (box_1069)

private theorem box_1071 : Fills 8 15 16 7 8 51 52 :=
  @Fills.splitC 8 15 8 8 6 1 4 4 22 29 52 (box_1036) (box_1070)

private theorem box_1072 : Fills 8 30 16 14 16 44 104 :=
  @Fills.splitB 8 15 15 16 7 7 8 8 44 52 52 (box_1071) (box_1071)

private theorem box_1073 : Fills 8 14 8 4 5 24 51 :=
  @Fills.splitB 8 7 7 8 2 2 2 3 24 26 25 (box_1012) (box_1022)

private theorem box_1074 : Fills 8 14 16 7 9 50 48 :=
  @Fills.splitC 8 14 8 8 4 3 5 4 24 26 48 (box_1073) (box_962)

private theorem box_1075 : Fills 8 2 4 1 0 14 6 :=
  check_sound (decodeTree 8 63 432623100422761695226795491323898362866551845105759048502287243299874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1076 : Fills 8 8 4 2 0 13 29 :=
  @Fills.splitB 8 2 6 4 1 1 0 0 13 6 23 (box_1075) (box_1004)

private theorem box_1077 : Fills 8 8 8 4 1 25 27 :=
  @Fills.splitC 8 8 4 4 2 2 0 1 13 12 27 (box_1076) (box_1034)

private theorem box_1078 : Fills 8 16 8 4 4 25 59 :=
  @Fills.splitB 8 8 8 8 0 4 3 1 25 32 27 (box_961) (box_1077)

private theorem box_1079 : Fills 8 16 8 4 6 24 59 :=
  @Fills.splitB 8 8 8 8 0 4 3 3 24 33 26 (box_1027) (box_1015)

private theorem box_1080 : Fills 8 16 16 8 10 49 55 :=
  @Fills.splitC 8 16 8 8 4 4 4 6 25 24 55 (box_1078) (box_1079)

private theorem box_1081 : Fills 8 30 16 15 19 42 103 :=
  @Fills.splitB 8 14 16 16 7 8 9 10 42 48 55 (box_1074) (box_1080)

private theorem box_1082 : Fills 8 30 32 29 35 86 89 :=
  @Fills.splitC 8 30 16 16 14 15 16 19 44 42 89 (box_1072) (box_1081)

private theorem box_1083 : Fills 8 16 16 8 8 50 55 :=
  @Fills.splitC 8 16 8 8 4 4 4 4 25 25 55 (box_1078) (box_1078)

private theorem box_1084 : Fills 8 8 8 4 2 25 26 :=
  @Fills.splitC 8 8 4 4 0 4 1 1 16 9 26 (box_990.swap23) (box_1014)

private theorem box_1085 : Fills 8 16 8 4 5 25 58 :=
  @Fills.splitB 8 8 8 8 0 4 3 2 25 32 26 (box_961) (box_1084)

private theorem box_1086 : Fills 8 16 16 8 10 50 54 :=
  @Fills.splitC 8 16 8 8 4 4 5 5 25 25 54 (box_1085) (box_1085)

private theorem box_1087 : Fills 8 32 16 16 18 42 109 :=
  @Fills.splitB 8 16 16 16 8 8 8 10 42 55 54 (box_1083) (box_1086)

private theorem box_1088 : Fills 8 8 8 0 4 28 32 :=
  @Fills.splitC 8 8 4 4 0 0 2 2 14 14 32 (box_958) (box_958)

private theorem box_1089 : Fills 8 16 8 4 7 24 58 :=
  @Fills.splitB 8 8 8 8 0 4 4 3 24 32 26 (box_1088) (box_1015)

private theorem box_1090 : Fills 8 16 16 8 12 49 54 :=
  @Fills.splitC 8 16 8 8 4 4 5 7 25 24 54 (box_1085) (box_1089)

private theorem box_1091 : Fills 8 32 16 16 22 41 109 :=
  @Fills.splitB 8 16 16 16 8 8 10 12 41 55 54 (box_1080) (box_1090)

private theorem box_1092 : Fills 8 32 32 32 40 83 93 :=
  @Fills.splitC 8 32 16 16 16 16 18 22 42 41 93 (box_1087) (box_1091)

private theorem box_1093 : Fills 8 62 32 61 75 54 182 :=
  @Fills.splitB 8 30 32 32 29 32 35 40 54 89 93 (box_1082) (box_1092)

private theorem box_1094 : Fills 4 7 4 0 0 8 14 :=
  check_sound (decodeTree 8 63 3130895791051147167595526327185458604811885129043030140622711077883771380958313164812934751152126777229001012146118273678915982902420236497739803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1095 : Fills 8 7 4 0 0 16 28 :=
  @Fills.splitA 4 4 7 4 0 0 0 8 8 14 14 (box_1094) (box_1094)

private theorem box_1096 : Fills 8 7 8 1 1 29 27 :=
  @Fills.splitC 8 7 4 4 0 1 0 1 16 13 27 (box_1095) (box_982)

private theorem box_1097 : Fills 8 15 8 1 3 29 59 :=
  @Fills.splitB 8 7 8 8 1 0 1 2 29 27 32 (box_1096) (box_1069)

private theorem box_1098 : Fills 8 7 9 2 2 30 26 :=
  @Fills.splitC 8 7 4 5 1 1 1 1 13 17 26 (box_982) (box_887.swap23)

private theorem box_1099 : Fills 8 8 4 0 0 16 32 :=
  @Fills.splitB 8 4 4 4 0 0 0 0 16 16 16 (box_811) (box_811)

private theorem box_1100 : Fills 8 8 5 4 1 12 28 :=
  @Fills.splitB 8 4 4 5 1 3 0 1 12 17 11 (box_911.swap23) (box_477)

private theorem box_1101 : Fills 8 8 9 4 1 28 28 :=
  @Fills.splitC 8 8 4 5 0 4 0 1 16 12 28 (box_1099) (box_1100)

private theorem box_1102 : Fills 8 15 9 6 3 26 54 :=
  @Fills.splitB 8 7 8 9 2 4 2 1 26 26 28 (box_1098) (box_1101)

private theorem box_1103 : Fills 8 15 17 7 6 55 53 :=
  @Fills.splitC 8 15 8 9 1 6 3 3 29 26 53 (box_1097) (box_1102)

private theorem box_1104 : Fills 8 15 8 1 5 29 57 :=
  @Fills.splitB 8 7 8 8 1 0 2 3 29 26 31 (box_1068) (box_991)

private theorem box_1105 : Fills 8 8 5 3 2 14 27 :=
  @Fills.splitB 8 4 4 5 2 1 0 2 14 14 13 (box_483) (box_683.swap23)

private theorem box_1106 : Fills 8 8 9 3 4 29 27 :=
  @Fills.splitC 8 8 4 5 0 3 2 2 15 14 27 (box_989.swap23) (box_1105)

private theorem box_1107 : Fills 8 15 9 5 6 27 53 :=
  @Fills.splitB 8 7 8 9 2 3 2 4 27 26 27 (box_1098) (box_1106)

private theorem box_1108 : Fills 8 15 17 6 11 56 52 :=
  @Fills.splitC 8 15 8 9 1 5 5 6 29 27 52 (box_1104) (box_1107)

private theorem box_1109 : Fills 8 30 17 13 17 49 105 :=
  @Fills.splitB 8 15 15 17 7 6 6 11 49 53 52 (box_1103) (box_1108)

private theorem box_1110 : Fills 4 7 3 0 3 3 17 :=
  check_sound (decodeTree 16 63 788040170899314789390487153823442430169971114378473492570841613981868845745703410585025797535541148494415309616775219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1111 : Fills 4 7 3 0 3 6 10 :=
  check_sound (decodeTree 8 63 29729732321230981705623416994190292644312011965604576702732066147413924348780571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1112 : Fills 8 7 3 0 3 9 27 :=
  @Fills.splitA 4 4 7 3 0 0 3 3 6 17 10 (box_1110) (box_1111)

private theorem box_1113 : Fills 8 7 9 2 4 29 25 :=
  @Fills.splitC 8 7 3 6 0 2 3 1 9 20 25 (box_1112) (box_949)

private theorem box_1114 : Fills 8 8 9 4 2 27 28 :=
  @Fills.splitC 8 8 4 5 0 4 1 1 15 12 28 (box_960) (box_1100)

private theorem box_1115 : Fills 8 15 9 6 6 25 53 :=
  @Fills.splitB 8 7 8 9 2 4 4 2 25 25 28 (box_1113) (box_1114)

private theorem box_1116 : Fills 8 15 17 7 10 54 52 :=
  @Fills.splitC 8 15 8 9 1 6 4 6 29 25 52 (box_1070) (box_1115)

private theorem box_1117 : Fills 8 30 17 14 20 47 104 :=
  @Fills.splitB 8 15 15 17 7 7 10 10 47 52 52 (box_1116) (box_1116)

private theorem box_1118 : Fills 8 30 34 27 37 96 91 :=
  @Fills.splitC 8 30 17 17 13 14 17 20 49 47 91 (box_1109) (box_1117)

private theorem box_1119 : Fills 8 8 10 3 3 33 28 :=
  @Fills.splitC 8 8 4 6 2 1 1 2 12 21 28 (box_1034) (box_987)

private theorem box_1120 : Fills 8 8 5 0 2 18 32 :=
  @Fills.splitB 8 4 4 5 0 0 1 1 18 16 16 (box_718) (box_718)

private theorem box_1121 : Fills 8 8 10 0 4 36 32 :=
  @Fills.splitC 8 8 5 5 0 0 2 2 18 18 32 (box_1120) (box_1120)

private theorem box_1122 : Fills 8 16 10 3 7 33 60 :=
  @Fills.splitB 8 8 8 10 3 0 3 4 33 28 32 (box_1119) (box_1121)

private theorem box_1123 : Fills 8 16 18 7 11 58 56 :=
  @Fills.splitC 8 16 8 10 4 3 4 7 25 33 56 (box_1078) (box_1122)

private theorem box_1124 : Fills 8 8 9 3 3 30 27 :=
  @Fills.splitC 8 8 4 5 0 3 1 2 16 14 27 (box_990.swap23) (box_1105)

private theorem box_1125 : Fills 8 8 9 0 3 33 32 :=
  @Fills.splitC 8 8 4 5 0 0 1 2 15 18 32 (box_960) (box_1120)

private theorem box_1126 : Fills 8 16 9 3 6 30 59 :=
  @Fills.splitB 8 8 8 9 3 0 3 3 30 27 32 (box_1124) (box_1125)

private theorem box_1127 : Fills 8 16 9 7 5 25 55 :=
  @Fills.splitB 8 8 8 9 4 3 1 4 25 28 27 (box_1101) (box_1106)

private theorem box_1128 : Fills 8 16 18 10 11 55 52 :=
  @Fills.splitC 8 16 9 9 3 7 6 5 30 25 52 (box_1126) (box_1127)

private theorem box_1129 : Fills 8 32 18 17 22 48 108 :=
  @Fills.splitB 8 16 16 18 7 10 11 11 48 56 52 (box_1123) (box_1128)

private theorem box_1130 : Fills 8 32 34 33 40 90 92 :=
  @Fills.splitC 8 32 16 18 16 17 18 22 42 48 92 (box_1087) (box_1129)

private theorem box_1131 : Fills 8 62 34 60 77 63 183 :=
  @Fills.splitB 8 30 32 34 27 33 37 40 63 91 92 (box_1118) (box_1130)

private theorem box_1132 : Fills 8 62 66 121 152 117 122 :=
  @Fills.splitC 8 62 32 34 61 60 75 77 54 63 122 (box_1093) (box_1131)

private theorem box_1133 : Fills 8 124 66 238 307 0 248 :=
  @Fills.splitB 8 62 62 66 117 121 155 152 0 126 122 (box_1063) (box_1132)

private theorem box_1134 : Fills 6 3 6 0 2 14 9 :=
  check_sound (decodeTree 8 63 6295515698004184868660365618030760278947578760885470851612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1135 : Fills 6 4 6 1 0 13 13 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579001512438869400755515902927294780191763286013506097913898885599182854132053480436134558312464047201483187889431775215399519827635551642995582377906936100598120484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1136 : Fills 6 7 6 1 2 13 22 :=
  @Fills.splitB 6 3 4 6 0 1 2 0 13 9 13 (box_1134) (box_1135)

private theorem box_1137 : Fills 8 7 6 1 2 19 28 :=
  @Fills.splitA 2 6 7 6 0 1 2 6 13 6 22 (box_945) (box_1136)

private theorem box_1138 : Fills 8 7 14 3 3 45 26 :=
  @Fills.splitC 8 7 6 8 1 2 2 1 19 26 26 (box_1137) (box_858.swap23)

private theorem box_1139 : Fills 8 8 14 2 3 46 32 :=
  @Fills.splitC 8 8 6 8 2 0 1 2 18 28 32 (box_894.swap23) (box_836.swap23)

private theorem box_1140 : Fills 8 15 14 5 6 43 58 :=
  @Fills.splitB 8 7 8 14 3 2 3 3 43 26 32 (box_1138) (box_1139)

private theorem box_1141 : Fills 8 7 7 2 2 21 27 :=
  @Fills.splitA 4 4 7 7 1 1 2 9 12 15 12 (box_819.swap23) (box_966)

private theorem box_1142 : Fills 4 4 7 2 1 10 6 :=
  check_sound (decodeTree 8 63 399364506973585555515181526968659699775034368657897167848506141700364675826063441061352846757141626338862936582541181816737037521322585128296476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1143 : Fills 8 4 7 2 1 21 14 :=
  @Fills.splitA 4 4 4 7 0 2 1 11 10 8 6 (box_1008) (box_1142)

private theorem box_1144 : Fills 8 8 7 3 1 20 31 :=
  @Fills.splitB 8 4 4 7 2 1 1 0 20 14 17 (box_1143) (box_797.swap23)

private theorem box_1145 : Fills 8 15 7 5 3 18 58 :=
  @Fills.splitB 8 7 8 7 2 3 2 1 18 27 31 (box_1141) (box_1144)

private theorem box_1146 : Fills 8 7 4 2 2 10 26 :=
  @Fills.splitA 4 4 7 4 1 1 2 5 5 13 13 (box_530) (box_530)

private theorem box_1147 : Fills 8 7 8 3 3 23 25 :=
  @Fills.splitC 8 7 4 4 2 1 2 1 10 13 25 (box_1146) (box_982)

private theorem box_1148 : Fills 8 4 4 0 1 13 17 :=
  check_sound (decodeTree 16 63 16213991859371810619661879719588860614439002487636086952928531098611938747233852666971752513774862891912367764803100088337406231891943988709265357413513289401603486377730683527234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1149 : Fills 8 4 8 0 2 26 17 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 13 13 17 (box_1148) (box_1148)

private theorem box_1150 : Fills 8 8 8 0 3 26 35 :=
  @Fills.splitB 8 4 4 8 0 0 2 1 26 17 18 (box_1149) (box_865.swap23)

private theorem box_1151 : Fills 8 15 8 3 6 23 60 :=
  @Fills.splitB 8 7 8 8 3 0 3 3 23 25 35 (box_1147) (box_1150)

private theorem box_1152 : Fills 8 15 15 8 9 41 55 :=
  @Fills.splitC 8 15 7 8 5 3 3 6 18 23 55 (box_1145) (box_1151)

private theorem box_1153 : Fills 8 15 29 13 15 84 50 :=
  @Fills.splitC 8 15 14 15 5 8 6 9 43 41 50 (box_1140) (box_1152)

private theorem box_1154 : Fills 8 4 6 1 1 18 16 :=
  check_sound (decodeTree 16 63 361584101106922267624442846402068126988596243701302689929232946341955801790651881045488084345422382352722806430430061534787276169392063665168700311854475121280029709276547128916629651905668437677128637526433480169356828738).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1155 : Fills 8 8 6 2 2 17 32 :=
  @Fills.splitB 8 4 4 6 1 1 1 1 17 16 16 (box_1154) (box_1154)

private theorem box_1156 : Fills 8 8 14 2 4 45 32 :=
  @Fills.splitC 8 8 6 8 2 0 2 2 17 28 32 (box_1155) (box_836.swap23)

private theorem box_1157 : Fills 8 16 14 4 8 43 64 :=
  @Fills.splitB 8 8 8 14 2 2 4 4 43 32 32 (box_1156) (box_1156)

private theorem box_1158 : Fills 8 16 15 6 8 44 62 :=
  @Fills.splitB 8 8 8 15 3 3 4 4 44 31 31 (box_837.swap23) (box_837.swap23)

private theorem box_1159 : Fills 8 16 29 10 16 87 58 :=
  @Fills.splitC 8 16 14 15 4 6 8 8 43 44 58 (box_1157) (box_1158)

private theorem box_1160 : Fills 8 31 29 23 31 74 108 :=
  @Fills.splitB 8 15 16 29 13 10 15 16 74 50 58 (box_1153) (box_1159)

private theorem box_1161 : Fills 8 4 4 1 0 12 17 :=
  check_sound (decodeTree 16 63 16213991859372785984172536684564653939187468808503089903263778954137994991041994913359242092345148059933115088340930191190831579222006700261346188577685866447694697945254476734530).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1162 : Fills 8 8 4 1 1 12 34 :=
  @Fills.splitB 8 4 4 4 0 1 1 0 12 17 17 (box_1148) (box_1161)

private theorem box_1163 : Fills 8 8 8 3 1 23 32 :=
  @Fills.splitC 8 8 4 4 2 1 0 1 11 12 32 (box_878.swap23) (box_1162)

private theorem box_1164 : Fills 8 8 14 4 1 43 31 :=
  @Fills.splitC 8 8 6 8 1 3 0 1 20 23 31 (box_881.swap23) (box_1163)

private theorem box_1165 : Fills 4 4 6 1 2 7 8 :=
  check_sound (decodeTree 8 63 140394222846497558394357501977314072975328997609742276744153475066730474865388842485720319788149477972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1166 : Fills 4 4 6 1 2 10 6 :=
  check_sound (decodeTree 8 63 140394222828418925540966264274196357859992970284673943908700707957456354144553423636103466364130927188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1167 : Fills 8 4 6 2 1 17 14 :=
  @Fills.splitA 4 4 4 6 1 1 1 7 10 8 6 (box_1165) (box_1166)

private theorem box_1168 : Fills 8 8 6 3 2 16 30 :=
  @Fills.splitB 8 4 4 6 2 1 1 1 16 14 16 (box_1167) (box_1154)

private theorem box_1169 : Fills 8 8 14 3 5 44 30 :=
  @Fills.splitC 8 8 6 8 3 0 2 3 16 28 30 (box_1168) (box_1027)

private theorem box_1170 : Fills 8 16 14 7 6 40 61 :=
  @Fills.splitB 8 8 8 14 4 3 1 5 40 31 30 (box_1164) (box_1169)

private theorem box_1171 : Fills 8 16 29 13 14 84 55 :=
  @Fills.splitC 8 16 14 15 7 6 6 8 40 44 55 (box_1170) (box_1158)

private theorem box_1172 : Fills 8 31 29 26 29 71 105 :=
  @Fills.splitB 8 15 16 29 13 13 15 14 71 50 55 (box_1153) (box_1171)

private theorem box_1173 : Fills 8 31 58 49 60 145 82 :=
  @Fills.splitC 8 31 29 29 23 26 31 29 74 71 82 (box_1160) (box_1172)

private theorem box_1174 : Fills 8 31 58 46 62 148 85 :=
  @Fills.splitC 8 31 29 29 23 23 31 31 74 74 85 (box_1160) (box_1160)

private theorem box_1175 : Fills 8 62 58 95 122 99 167 :=
  @Fills.splitB 8 31 31 58 49 46 60 62 99 82 85 (box_1173) (box_1174)

private theorem box_1176 : Fills 4 4 6 0 1 8 10 :=
  check_sound (decodeTree 8 63 29729633088786463497043697305425516448301571792325848485299945841309210364194836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1177 : Fills 8 4 6 0 1 19 18 :=
  @Fills.splitA 4 4 4 6 0 0 1 11 8 8 10 (box_951) (box_1176)

private theorem box_1178 : Fills 3 6 6 0 4 7 9 :=
  check_sound (decodeTree 8 63 535300721623373220968285889563431671375282445547760798035611966501125792759917421871848699310100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1179 : Fills 5 6 6 1 3 11 14 :=
  check_sound (decodeTree 8 63 56401204470015161327379398180962027554338809340327360354354889815048534108746623874314384048896365154066222086730883530428188916266848267200742659611532362108948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1180 : Fills 8 6 6 1 3 18 23 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 11 9 14 (box_1178) (box_1179)

private theorem box_1181 : Fills 8 10 6 1 4 18 41 :=
  @Fills.splitB 8 4 6 6 0 1 1 3 18 18 23 (box_1177) (box_1180)

private theorem box_1182 : Fills 4 6 4 0 1 6 14 :=
  check_sound (decodeTree 8 63 29729633088786463497043795379901927331590629503358159888387348377893373731295251).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1183 : Fills 8 6 4 0 1 14 25 :=
  @Fills.splitA 4 4 6 4 0 0 1 6 8 14 11 (box_1182) (box_951.swap23)

private theorem box_1184 : Fills 8 6 8 0 2 28 25 :=
  @Fills.splitC 8 6 4 4 0 0 1 1 14 14 25 (box_1183) (box_1183)

private theorem box_1185 : Fills 8 10 8 0 3 28 42 :=
  @Fills.splitB 8 4 6 8 0 0 1 2 28 17 25 (box_835.swap23) (box_1184)

private theorem box_1186 : Fills 8 10 14 1 7 46 41 :=
  @Fills.splitC 8 10 6 8 1 0 4 3 18 28 41 (box_1181) (box_1185)

private theorem box_1187 : Fills 8 10 7 2 3 21 40 :=
  @Fills.splitB 8 4 6 7 1 1 0 3 21 17 23 (box_797.swap23) (box_794.swap23)

private theorem box_1188 : Fills 4 10 7 2 2 8 22 :=
  @Fills.splitB 4 4 6 7 1 1 0 2 8 9 13 (box_796.swap23) (box_830.swap23)

private theorem box_1189 : Fills 4 5 4 0 0 8 10 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134154953116511876357997885471630966803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1190 : Fills 4 5 7 0 0 14 10 :=
  @Fills.splitC 4 5 3 4 0 0 0 0 6 8 10 (box_972) (box_1189)

private theorem box_1191 : Fills 4 10 7 1 3 13 17 :=
  @Fills.splitB 4 5 5 7 0 1 0 3 13 10 7 (box_1190) (box_884)

private theorem box_1192 : Fills 8 10 7 3 1 21 39 :=
  @Fills.splitA 4 4 10 7 2 1 1 8 13 22 17 (box_1188) (box_1191)

private theorem box_1193 : Fills 8 10 14 5 4 42 37 :=
  @Fills.splitC 8 10 7 7 2 3 3 1 21 21 37 (box_1187) (box_1192)

private theorem box_1194 : Fills 8 20 14 6 11 41 78 :=
  @Fills.splitB 8 10 10 14 1 5 7 4 41 41 37 (box_1186) (box_1193)

private theorem box_1195 : Fills 8 10 8 3 2 24 39 :=
  @Fills.splitB 8 4 6 8 2 1 1 1 24 14 25 (box_813.swap23) (box_845.swap23)

private theorem box_1196 : Fills 8 10 15 5 5 45 37 :=
  @Fills.splitC 8 10 7 8 2 3 3 2 21 24 37 (box_1187) (box_1195)

private theorem box_1197 : Fills 8 20 15 10 10 40 74 :=
  @Fills.splitB 8 10 10 15 5 5 5 5 40 37 37 (box_1196) (box_1196)

private theorem box_1198 : Fills 8 20 29 16 21 81 68 :=
  @Fills.splitC 8 20 14 15 6 10 11 10 41 40 68 (box_1194) (box_1197)

private theorem box_1199 : Fills 8 20 58 32 42 162 52 :=
  @Fills.splitC 8 20 29 29 16 16 21 21 81 81 52 (box_1198) (box_1198)

private theorem box_1200 : Fills 8 10 6 2 0 19 41 :=
  @Fills.splitB 8 4 6 6 1 1 0 0 19 16 25 (box_809.swap23) (box_844.swap23)

private theorem box_1201 : Fills 8 10 8 3 1 24 40 :=
  @Fills.splitB 8 4 6 8 2 1 0 1 24 15 25 (box_810.swap23) (box_845.swap23)

private theorem box_1202 : Fills 8 10 14 5 1 43 38 :=
  @Fills.splitC 8 10 6 8 2 3 0 1 19 24 38 (box_1200) (box_1201)

private theorem box_1203 : Fills 8 5 2 0 1 6 21 :=
  check_sound (decodeTree 16 63 43335526617043272731352779679752920911040604567735649640054514287404668856924371620703729857029340386413187627042515167701966914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1204 : Fills 8 5 4 1 0 13 20 :=
  check_sound (decodeTree 8 63 13756987257755476590783651058235941284995384626656901292103865127402467313727878552370322994502449854935678069526603814022137107606340568768217429108048119378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1205 : Fills 8 5 6 1 1 19 20 :=
  @Fills.splitC 8 5 2 4 0 1 1 0 6 13 20 (box_1203) (box_1204)

private theorem box_1206 : Fills 8 10 6 2 2 18 40 :=
  @Fills.splitB 8 5 5 6 1 1 1 1 18 20 20 (box_1205) (box_1205)

private theorem box_1207 : Fills 8 10 14 2 5 46 40 :=
  @Fills.splitC 8 10 6 8 2 0 2 3 18 28 40 (box_1206) (box_1185)

private theorem box_1208 : Fills 8 20 14 7 6 41 78 :=
  @Fills.splitB 8 10 10 14 5 2 1 5 41 38 40 (box_1202) (box_1207)

private theorem box_1209 : Fills 8 10 14 4 6 42 38 :=
  @Fills.splitC 8 10 7 7 2 2 3 3 21 21 38 (box_1187) (box_1187)

private theorem box_1210 : Fills 8 4 6 0 2 20 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594071971959569911139787601585497944309660895424868184053689259309538922610512975712173119465543342978533247614556696182803818088605426849952326169152853304188994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1211 : Fills 8 10 6 1 2 19 42 :=
  @Fills.splitB 8 4 6 6 0 1 2 0 19 16 26 (box_1210) (box_875.swap23)

private theorem box_1212 : Fills 8 6 8 2 2 24 23 :=
  @Fills.splitC 8 6 4 4 1 1 1 1 12 12 23 (box_900.swap23) (box_900.swap23)

private theorem box_1213 : Fills 8 10 8 2 3 24 41 :=
  @Fills.splitB 8 4 6 8 0 2 1 2 24 18 23 (box_865.swap23) (box_1212)

private theorem box_1214 : Fills 8 10 14 3 5 43 40 :=
  @Fills.splitC 8 10 6 8 1 2 2 3 19 24 40 (box_1211) (box_1213)

private theorem box_1215 : Fills 8 20 14 7 11 39 78 :=
  @Fills.splitB 8 10 10 14 4 3 6 5 39 38 40 (box_1209) (box_1214)

private theorem box_1216 : Fills 8 20 28 14 17 80 71 :=
  @Fills.splitC 8 20 14 14 7 7 6 11 41 39 71 (box_1208) (box_1215)

private theorem box_1217 : Fills 8 10 14 4 3 43 39 :=
  @Fills.splitC 8 10 6 8 2 2 0 3 19 24 39 (box_1200) (box_1213)

private theorem box_1218 : Fills 4 6 6 0 3 10 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 0 4 6 12 (box_402) (box_827.swap23)

private theorem box_1219 : Fills 4 6 6 0 3 11 11 :=
  check_sound (decodeTree 8 63 820745546142135551331062062751341952183130468898859035186427779291528773270318719992589441696139838143128574154651191170711667423903050118346937316372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1220 : Fills 8 6 6 0 3 21 23 :=
  @Fills.splitA 4 4 6 6 0 0 3 10 11 12 11 (box_1218) (box_1219)

private theorem box_1221 : Fills 8 12 6 1 3 20 48 :=
  @Fills.splitB 8 6 6 6 0 1 3 0 20 23 25 (box_1220) (box_844.swap23)

private theorem box_1222 : Fills 4 6 4 0 4 4 14 :=
  check_sound (decodeTree 8 63 140394222846497580753075821325781692588836532184343250745328661945688922360024953350334117129692541979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1223 : Fills 8 6 4 1 3 10 23 :=
  @Fills.splitA 4 4 6 4 0 1 3 4 6 14 9 (box_1222) (box_420.swap23)

private theorem box_1224 : Fills 8 6 8 2 3 24 22 :=
  @Fills.splitC 8 6 4 4 1 1 3 0 10 14 22 (box_1223) (box_1004)

private theorem box_1225 : Fills 8 12 8 4 5 22 45 :=
  @Fills.splitB 8 6 6 8 2 2 2 3 22 23 22 (box_1212) (box_1224)

private theorem box_1226 : Fills 8 12 14 5 8 42 44 :=
  @Fills.splitC 8 12 6 8 1 4 3 5 20 22 44 (box_1221) (box_1225)

private theorem box_1227 : Fills 8 22 14 9 11 38 83 :=
  @Fills.splitB 8 10 12 14 4 5 3 8 38 39 44 (box_1217) (box_1226)

private theorem box_1228 : Fills 8 22 28 18 22 76 74 :=
  @Fills.splitC 8 22 14 14 9 9 11 11 38 38 74 (box_1227) (box_1227)

private theorem box_1229 : Fills 8 42 28 32 39 62 145 :=
  @Fills.splitB 8 20 22 28 14 18 17 22 62 71 74 (box_1216) (box_1228)

private theorem box_1230 : Fills 3 5 7 0 0 7 10 :=
  check_sound (decodeTree 8 63 2529135535550825067448037297493412666793691837630767268830736388893883020657310674030826177428910394378402020788383772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1231 : Fills 3 5 7 1 2 6 8 :=
  check_sound (decodeTree 8 63 498317395872139125994906455748103896782008865914055145814684194340948954556611244438044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1232 : Fills 3 10 7 1 2 6 18 :=
  @Fills.splitB 3 5 5 7 0 1 0 2 6 10 8 (box_1230) (box_1231)

private theorem box_1233 : Fills 5 10 3 0 3 6 25 :=
  check_sound (decodeTree 16 63 361584142856867406527103075818596049458235820724520213266950703389121749143076670426461204077989280193338992630156779401708301516286929933293636605941468844155788524119178903511152102631761450044961695277680955437191147603).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1234 : Fills 5 10 4 0 0 10 25 :=
  check_sound (decodeTree 16 63 353159225471247690619658908512270330619905973108630633245745705285498623271517882869968209697715862113714654918187778406052533845877937011848896085323223302595688749735544536768607044618971434268448111251292227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1235 : Fills 5 10 7 0 3 16 25 :=
  @Fills.splitC 5 10 3 4 0 0 3 0 6 10 25 (box_1233) (box_1234)

private theorem box_1236 : Fills 8 10 7 1 2 22 43 :=
  @Fills.splitA 3 5 10 7 1 0 2 6 16 18 25 (box_1232) (box_1235)

private theorem box_1237 : Fills 8 4 8 0 0 28 18 :=
  @Fills.splitC 8 4 4 4 0 0 0 0 14 14 18 (box_863.swap23) (box_863.swap23)

private theorem box_1238 : Fills 8 6 8 0 1 28 26 :=
  @Fills.splitB 8 2 4 8 0 0 0 1 28 9 17 (box_833.swap23) (box_835.swap23)

private theorem box_1239 : Fills 8 10 8 0 1 28 44 :=
  @Fills.splitB 8 4 6 8 0 0 0 1 28 18 26 (box_1237) (box_1238)

private theorem box_1240 : Fills 8 10 15 1 3 50 43 :=
  @Fills.splitC 8 10 7 8 1 0 2 1 22 28 43 (box_1236) (box_1239)

private theorem box_1241 : Fills 2 5 7 3 0 4 2 :=
  check_sound (decodeTree 8 63 7793470942379768890892902457348615408452733652084904996454631030478342844991939387484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1242 : Fills 6 5 7 0 3 16 16 :=
  check_sound (decodeTree 16 63 328839129475636356076582704035300204573700855266887726384666755372785479448912070163347395584139123292151032416524837126315368369663417256028490755100874008128610197576928421038214028549680846973513467940970548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1243 : Fills 8 5 7 3 0 20 18 :=
  @Fills.splitA 2 6 5 7 3 0 0 4 16 2 16 (box_1241) (box_1242)

private theorem box_1244 : Fills 8 11 7 4 3 19 41 :=
  @Fills.splitB 8 5 6 7 3 1 0 3 19 18 23 (box_1243) (box_794.swap23)

private theorem box_1245 : Fills 8 5 4 0 0 16 20 :=
  @Fills.splitA 4 4 5 4 0 0 0 8 8 10 10 (box_1189) (box_1189)

private theorem box_1246 : Fills 8 5 8 2 1 26 18 :=
  @Fills.splitC 8 5 4 4 0 2 0 1 16 10 18 (box_1245) (box_767.swap23)

private theorem box_1247 : Fills 8 11 8 2 3 26 43 :=
  @Fills.splitB 8 5 6 8 2 0 1 2 26 18 25 (box_1246) (box_1184)

private theorem box_1248 : Fills 8 11 15 6 6 45 39 :=
  @Fills.splitC 8 11 7 8 4 2 3 3 19 26 39 (box_1244) (box_1247)

private theorem box_1249 : Fills 8 21 15 7 9 44 82 :=
  @Fills.splitB 8 10 11 15 1 6 3 6 44 43 39 (box_1240) (box_1248)

private theorem box_1250 : Fills 8 5 4 0 2 12 21 :=
  check_sound (decodeTree 16 63 21552091902905733363046379719169428940164652512463202240665739201292136452244728698994221807478903245253088474855593118580771465788003921327595610243175197539735215977262473522106467351945896122269981837191957790786).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1251 : Fills 8 5 8 1 2 25 20 :=
  @Fills.splitC 8 5 4 4 0 1 2 0 12 13 20 (box_1250) (box_1204)

private theorem box_1252 : Fills 8 10 8 2 4 24 40 :=
  @Fills.splitB 8 5 5 8 1 1 2 2 24 20 20 (box_1251) (box_1251)

private theorem box_1253 : Fills 8 10 15 4 7 45 38 :=
  @Fills.splitC 8 10 7 8 2 2 3 4 21 24 38 (box_1187) (box_1252)

private theorem box_1254 : Fills 8 11 7 3 2 20 44 :=
  @Fills.splitB 8 4 7 7 1 2 0 2 20 17 27 (box_797.swap23) (box_1141)

private theorem box_1255 : Fills 8 6 8 2 1 24 24 :=
  @Fills.splitC 8 6 2 6 0 2 1 0 6 18 24 (box_840.swap23) (box_893.swap23)

private theorem box_1256 : Fills 8 11 8 3 3 23 44 :=
  @Fills.splitB 8 5 6 8 1 2 2 1 23 20 24 (box_1251) (box_1255)

private theorem box_1257 : Fills 8 11 15 6 5 43 41 :=
  @Fills.splitC 8 11 7 8 3 3 2 3 20 23 41 (box_1254) (box_1256)

private theorem box_1258 : Fills 8 21 15 10 12 39 79 :=
  @Fills.splitB 8 10 11 15 4 6 7 5 39 38 41 (box_1253) (box_1257)

private theorem box_1259 : Fills 8 21 30 17 21 83 72 :=
  @Fills.splitC 8 21 15 15 7 10 9 12 44 39 72 (box_1249) (box_1258)

private theorem box_1260 : Fills 8 3 6 0 3 20 10 :=
  check_sound (decodeTree 16 63 16213991859371810619661477485350965481904383287818775051899476826588286319265317278561474834894769334383835915346807429147779438392646690072893249097431518426651139509712943685698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1261 : Fills 8 8 2 0 1 6 36 :=
  check_sound (decodeTree 32 63 3774091993648664628535133777655048378305837952990493584771229675562990277050104124722331581870201595337300634076296555092529686411527814522059865681474959045885851336835).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1262 : Fills 8 8 4 0 1 13 36 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 7 6 36 (box_928) (box_1261)

private theorem box_1263 : Fills 8 8 6 0 1 20 36 :=
  @Fills.splitC 8 8 2 4 0 0 0 1 7 13 36 (box_928) (box_1262)

private theorem box_1264 : Fills 8 11 6 0 4 20 46 :=
  @Fills.splitB 8 3 8 6 0 0 3 1 20 10 36 (box_1260) (box_1263)

private theorem box_1265 : Fills 3 5 5 1 3 3 8 :=
  check_sound (decodeTree 8 63 402537586682964470268735085333813598728692249947816013169748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1266 : Fills 8 5 5 1 3 13 19 :=
  @Fills.splitA 3 5 5 5 1 0 3 3 10 8 11 (box_1265) (box_186)

private theorem box_1267 : Fills 8 5 9 1 3 29 19 :=
  @Fills.splitC 8 5 4 5 0 1 0 3 16 13 19 (box_1245) (box_1266)

private theorem box_1268 : Fills 8 6 3 2 0 7 24 :=
  check_sound (decodeTree 16 63 14857228786940751754396114861837819456606398141212211353998058124780012271742150517618349247476025040212177464696008778128334983710811946565735881411469514500732567874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1269 : Fills 8 6 9 3 0 27 23 :=
  @Fills.splitC 8 6 3 6 2 1 0 0 7 20 23 (box_1268) (box_844.swap23)

private theorem box_1270 : Fills 8 11 9 4 3 26 42 :=
  @Fills.splitB 8 5 6 9 1 3 3 0 26 19 23 (box_1267) (box_1269)

private theorem box_1271 : Fills 8 11 15 4 7 46 42 :=
  @Fills.splitC 8 11 6 9 0 4 4 3 20 26 42 (box_1264) (box_1270)

private theorem box_1272 : Fills 8 21 15 9 12 41 79 :=
  @Fills.splitB 8 10 11 15 5 4 5 7 41 37 42 (box_1196) (box_1271)

private theorem box_1273 : Fills 8 21 30 18 24 82 70 :=
  @Fills.splitC 8 21 15 15 9 9 12 12 41 41 70 (box_1272) (box_1272)

private theorem box_1274 : Fills 8 42 30 35 45 65 142 :=
  @Fills.splitB 8 21 21 30 17 18 21 24 65 72 70 (box_1259) (box_1273)

private theorem box_1275 : Fills 8 42 58 67 84 127 110 :=
  @Fills.splitC 8 42 28 30 32 35 39 45 62 65 110 (box_1229) (box_1274)

private theorem box_1276 : Fills 8 62 58 99 126 95 162 :=
  @Fills.splitB 8 20 42 58 32 67 42 84 95 52 110 (box_1199) (box_1275)

private theorem box_1277 : Fills 8 124 58 194 248 0 329 :=
  @Fills.splitB 8 62 62 58 95 99 122 126 0 167 162 (box_1175) (box_1276)

private theorem box_1278 : Fills 8 2 8 1 0 32 6 :=
  check_sound (decodeTree 32 63 5783779151084231077905669361819905718179288113922887216360518156774124798524427943360830936132599337884254601785862203855413094874987330448394164924154511121047651141282712083990182679163849785184301467923834761297012981892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1279 : Fills 8 2 16 2 1 60 5 :=
  @Fills.splitC 8 2 8 8 1 1 0 1 32 28 5 (box_1278) (box_923.swap23)

private theorem box_1280 : Fills 8 2 32 3 2 124 4 :=
  @Fills.splitC 8 2 16 16 2 1 1 1 60 64 4 (box_1279) (box_929.swap23)

private theorem box_1281 : Fills 8 2 4 0 0 18 7 :=
  check_sound (decodeTree 16 63 29657280769636758539198173887030367057628553222674344058638592179170940360622146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1282 : Fills 8 2 6 1 1 19 6 :=
  check_sound (decodeTree 16 63 12849129231152358405888602319815324263873332352051242023545465642132882152553045818749885566512924976934469852254885872538220177621861848904253026370).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1283 : Fills 8 2 10 1 1 37 6 :=
  @Fills.splitC 8 2 4 6 0 1 0 1 18 19 6 (box_1281) (box_1282)

private theorem box_1284 : Fills 8 2 18 2 2 65 5 :=
  @Fills.splitC 8 2 8 10 1 1 1 1 28 37 5 (box_923.swap23) (box_1283)

private theorem box_1285 : Fills 8 2 34 3 3 129 4 :=
  @Fills.splitC 8 2 16 18 1 2 1 2 64 65 4 (box_929.swap23) (box_1284)

private theorem box_1286 : Fills 8 2 66 6 5 253 1 :=
  @Fills.splitC 8 2 32 34 3 3 2 3 124 129 1 (box_1280) (box_1285)

private theorem box_1287 : Fills 8 4 16 0 2 64 15 :=
  @Fills.splitC 8 4 8 8 0 0 1 1 32 32 15 (box_960.swap23) (box_960.swap23)

private theorem box_1288 : Fills 8 4 16 2 1 61 13 :=
  @Fills.splitC 8 4 8 8 0 2 1 0 32 29 13 (box_960.swap23) (box_1076.swap23)

private theorem box_1289 : Fills 8 4 32 2 3 125 13 :=
  @Fills.splitC 8 4 16 16 0 2 2 1 64 61 13 (box_1287) (box_1288)

private theorem box_1290 : Fills 4 4 6 2 1 8 6 :=
  check_sound (decodeTree 8 63 84571212623772821521633462087742587111028266710816464339765593690701155966751392900758587445615257543861500682652346867740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1291 : Fills 8 4 6 3 0 18 12 :=
  @Fills.splitA 4 4 4 6 2 1 0 8 10 6 6 (box_1290) (box_1166)

private theorem box_1292 : Fills 8 4 10 3 1 33 12 :=
  @Fills.splitC 8 4 4 6 0 3 1 0 15 18 12 (box_988) (box_1291)

private theorem box_1293 : Fills 8 4 18 3 2 65 12 :=
  @Fills.splitC 8 4 8 10 0 3 1 1 32 33 12 (box_960.swap23) (box_1292)

private theorem box_1294 : Fills 8 4 34 3 4 129 12 :=
  @Fills.splitC 8 4 16 18 0 3 2 2 64 65 12 (box_1287) (box_1293)

private theorem box_1295 : Fills 8 4 66 5 7 254 10 :=
  @Fills.splitC 8 4 32 34 2 3 3 4 125 129 10 (box_1289) (box_1294)

private theorem box_1296 : Fills 3 5 5 2 1 7 3 :=
  check_sound (decodeTree 8 63 27662067011534939520521172251642978225475574197465355673485490434719764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1297 : Fills 8 5 5 2 1 17 15 :=
  @Fills.splitA 3 5 5 5 2 0 1 7 10 3 12 (box_1296) (box_469.swap23)

private theorem box_1298 : Fills 2 6 5 1 0 4 5 :=
  check_sound (decodeTree 8 63 432624544104365360557125554285573292420880092987335688618897268420635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1299 : Fills 6 6 5 0 1 14 18 :=
  check_sound (decodeTree 16 63 21552091902905733363046914380179302360241837456915920513657820354786634789700683098915985887331537123792104775500949655033701055109091309173536247557464126825404908615528799847948346664753433139460023859821646577700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1300 : Fills 8 6 5 1 0 18 23 :=
  @Fills.splitA 2 6 6 5 1 0 0 4 14 5 18 (box_1298) (box_1299)

private theorem box_1301 : Fills 8 11 5 3 1 16 38 :=
  @Fills.splitB 8 5 6 5 2 1 1 0 16 15 23 (box_1297) (box_1300)

private theorem box_1302 : Fills 8 6 6 2 0 22 20 :=
  @Fills.splitA 4 4 6 6 1 1 0 11 11 10 10 (box_891) (box_891)

private theorem box_1303 : Fills 8 11 6 3 0 21 38 :=
  @Fills.splitB 8 5 6 6 1 2 0 0 21 18 20 (box_1300.swap23) (box_1302)

private theorem box_1304 : Fills 8 11 11 6 1 37 35 :=
  @Fills.splitC 8 11 5 6 3 3 1 0 16 21 35 (box_1301) (box_1303)

private theorem box_1305 : Fills 4 6 4 1 1 8 8 :=
  check_sound (decodeTree 8 63 2042507505915187787367476523131814676907231874006423262161867446413729502889334790855204947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1306 : Fills 8 6 4 2 0 14 19 :=
  @Fills.splitA 4 4 6 4 1 1 0 6 8 11 8 (box_899.swap23) (box_1305)

private theorem box_1307 : Fills 8 11 4 2 0 14 39 :=
  @Fills.splitB 8 5 6 4 0 2 0 0 14 20 19 (box_1245) (box_1306)

private theorem box_1308 : Fills 8 11 7 0 4 27 41 :=
  @Fills.splitB 8 3 8 7 0 0 3 1 27 9 32 (box_1112.swap23) (box_1041)

private theorem box_1309 : Fills 8 11 11 2 4 41 39 :=
  @Fills.splitC 8 11 4 7 2 0 0 4 14 27 39 (box_1307) (box_1308)

private theorem box_1310 : Fills 8 22 11 8 5 35 74 :=
  @Fills.splitB 8 11 11 11 6 2 1 4 35 35 39 (box_1304) (box_1309)

private theorem box_1311 : Fills 8 22 11 4 8 39 78 :=
  @Fills.splitB 8 11 11 11 2 2 4 4 39 39 39 (box_1309) (box_1309)

private theorem box_1312 : Fills 8 22 22 12 13 74 70 :=
  @Fills.splitC 8 22 11 11 8 4 5 8 35 39 70 (box_1310) (box_1311)

private theorem box_1313 : Fills 8 10 4 3 0 12 35 :=
  @Fills.splitB 8 4 6 4 2 1 0 0 12 12 23 (box_866) (box_1004)

private theorem box_1314 : Fills 8 10 6 2 0 22 36 :=
  @Fills.splitB 8 5 5 6 1 1 0 0 22 18 18 (box_1300.swap23) (box_1300.swap23)

private theorem box_1315 : Fills 8 10 10 5 0 34 33 :=
  @Fills.splitC 8 10 4 6 3 2 0 0 12 22 33 (box_1313) (box_1314)

private theorem box_1316 : Fills 8 6 6 1 3 21 20 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 14 9 11 (box_1178) (box_1179.swap23)

private theorem box_1317 : Fills 8 6 10 2 3 37 19 :=
  @Fills.splitC 8 6 4 6 1 1 0 3 16 21 19 (box_809) (box_1316)

private theorem box_1318 : Fills 8 6 10 3 1 36 19 :=
  @Fills.splitC 8 6 4 6 1 2 1 0 14 22 19 (box_986.swap23) (box_1302)

private theorem box_1319 : Fills 8 12 10 5 4 34 38 :=
  @Fills.splitB 8 6 6 10 2 3 3 1 34 19 19 (box_1317) (box_1318)

private theorem box_1320 : Fills 8 22 10 10 4 29 71 :=
  @Fills.splitB 8 10 12 10 5 5 0 4 29 33 38 (box_1315) (box_1319)

private theorem box_1321 : Fills 8 4 6 1 2 22 12 :=
  @Fills.splitA 4 4 4 6 0 1 2 12 10 6 6 (box_828) (box_1166)

private theorem box_1322 : Fills 8 10 6 3 2 20 33 :=
  @Fills.splitB 8 4 6 6 1 2 2 0 20 12 21 (box_1321) (box_956)

private theorem box_1323 : Fills 4 5 6 0 3 12 8 :=
  check_sound (decodeTree 8 63 2529117478460151424188297360792487798899020987051672555341329301781494144235194447267684202019994576473754883989291540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1324 : Fills 8 5 6 0 3 24 16 :=
  @Fills.splitA 4 4 5 6 0 0 3 12 12 8 8 (box_1323) (box_1323)

private theorem box_1325 : Fills 4 5 6 0 0 12 10 :=
  check_sound (decodeTree 8 63 3130906238574119373240790389538534136419036135933267854265176406453904362495401776005966593713896130952509476432363760226691523795380681849823260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1326 : Fills 8 5 6 0 0 24 20 :=
  @Fills.splitA 4 4 5 6 0 0 0 12 12 10 10 (box_1325) (box_1325)

private theorem box_1327 : Fills 8 10 6 0 3 24 36 :=
  @Fills.splitB 8 5 5 6 0 0 3 0 24 16 20 (box_1324) (box_1326)

private theorem box_1328 : Fills 8 10 12 3 5 44 33 :=
  @Fills.splitC 8 10 6 6 3 0 2 3 20 24 33 (box_1322) (box_1327)

private theorem box_1329 : Fills 6 6 3 0 1 8 18 :=
  check_sound (decodeTree 8 63 113409550037224443206649076047439092607586101867269628830279615838990118924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1330 : Fills 6 6 6 0 1 17 18 :=
  @Fills.splitC 6 6 3 3 0 0 0 1 9 8 18 (box_1065.swap23) (box_1329)

private theorem box_1331 : Fills 8 6 6 1 0 22 23 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 17 5 18 (box_841) (box_1330)

private theorem box_1332 : Fills 8 12 6 1 3 22 44 :=
  @Fills.splitB 8 6 6 6 0 1 3 0 22 21 23 (box_1220.swap23) (box_1331)

private theorem box_1333 : Fills 8 12 6 3 0 21 42 :=
  @Fills.splitB 8 6 6 6 2 1 0 0 21 20 22 (box_1302) (box_1331.swap23)

private theorem box_1334 : Fills 8 12 12 4 3 43 41 :=
  @Fills.splitC 8 12 6 6 1 3 3 0 22 21 41 (box_1332) (box_1333)

private theorem box_1335 : Fills 8 22 12 7 8 40 74 :=
  @Fills.splitB 8 10 12 12 3 4 5 3 40 33 41 (box_1328) (box_1334)

private theorem box_1336 : Fills 8 22 22 17 12 69 64 :=
  @Fills.splitC 8 22 10 12 10 7 4 8 29 40 64 (box_1320) (box_1335)

private theorem box_1337 : Fills 8 44 22 29 25 57 134 :=
  @Fills.splitB 8 22 22 22 12 17 13 12 57 70 64 (box_1312) (box_1336)

private theorem box_1338 : Fills 8 10 6 2 2 21 35 :=
  @Fills.splitB 8 4 6 6 1 1 2 0 21 12 23 (box_1321) (box_1331)

private theorem box_1339 : Fills 8 5 8 0 1 32 19 :=
  @Fills.splitB 8 2 3 8 0 0 0 1 32 8 11 (box_959.swap23) (box_999.swap23)

private theorem box_1340 : Fills 8 10 8 0 3 32 37 :=
  @Fills.splitB 8 5 5 8 0 0 2 1 32 18 19 (box_1120.swap23) (box_1339)

private theorem box_1341 : Fills 8 10 14 2 5 53 35 :=
  @Fills.splitC 8 10 6 8 2 0 2 3 21 32 35 (box_1338) (box_1340)

private theorem box_1342 : Fills 8 12 7 2 2 26 42 :=
  @Fills.splitB 8 6 6 7 1 1 1 1 26 21 21 (box_953.swap23) (box_953.swap23)

private theorem box_1343 : Fills 8 12 7 4 2 23 40 :=
  @Fills.splitB 8 6 6 7 2 2 1 1 23 20 20 (box_949.swap23) (box_949.swap23)

private theorem box_1344 : Fills 8 12 14 6 4 49 38 :=
  @Fills.splitC 8 12 7 7 2 4 2 2 26 23 38 (box_1342) (box_1343)

private theorem box_1345 : Fills 8 22 14 8 9 47 73 :=
  @Fills.splitB 8 10 12 14 2 6 5 4 47 35 38 (box_1341) (box_1344)

private theorem box_1346 : Fills 8 6 4 0 0 16 24 :=
  @Fills.splitA 4 4 6 4 0 0 0 8 8 12 12 (box_801.swap23) (box_801.swap23)

private theorem box_1347 : Fills 8 6 8 0 0 32 24 :=
  @Fills.splitC 8 6 4 4 0 0 0 0 16 16 24 (box_1346) (box_1346)

private theorem box_1348 : Fills 8 6 8 4 0 28 17 :=
  @Fills.splitC 8 6 4 4 2 2 0 0 14 14 17 (box_1306) (box_1306)

private theorem box_1349 : Fills 8 12 8 4 0 28 41 :=
  @Fills.splitB 8 6 6 8 0 4 0 0 28 24 17 (box_1347) (box_1348)

private theorem box_1350 : Fills 8 12 14 5 3 50 40 :=
  @Fills.splitC 8 12 6 8 1 4 3 0 22 28 40 (box_1332) (box_1349)

private theorem box_1351 : Fills 8 22 14 7 8 48 75 :=
  @Fills.splitB 8 10 12 14 2 5 5 3 48 35 40 (box_1341) (box_1350)

private theorem box_1352 : Fills 8 44 14 15 17 40 148 :=
  @Fills.splitB 8 22 22 14 8 7 9 8 40 73 75 (box_1345) (box_1351)

private theorem box_1353 : Fills 4 5 7 2 2 11 7 :=
  check_sound (decodeTree 8 63 2529117478460151424188297360792487798899021114264234917493095010126298818060009393485742204154382443846705927288074908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1354 : Fills 8 5 7 3 1 24 14 :=
  @Fills.splitA 4 4 5 7 2 1 1 11 13 7 7 (box_1353) (box_884)

private theorem box_1355 : Fills 8 11 7 4 1 23 37 :=
  @Fills.splitB 8 5 6 7 3 1 1 0 23 14 23 (box_1354) (box_1067.swap23)

private theorem box_1356 : Fills 8 6 8 0 2 32 22 :=
  @Fills.splitC 8 6 4 4 0 0 1 1 16 16 22 (box_952.swap23) (box_952.swap23)

private theorem box_1357 : Fills 8 11 8 0 3 32 41 :=
  @Fills.splitB 8 5 6 8 0 0 1 2 32 19 22 (box_1339) (box_1356)

private theorem box_1358 : Fills 8 11 15 4 4 55 37 :=
  @Fills.splitC 8 11 7 8 4 0 1 3 23 32 37 (box_1355) (box_1357)

private theorem box_1359 : Fills 8 22 15 8 8 51 74 :=
  @Fills.splitB 8 11 11 15 4 4 4 4 51 37 37 (box_1358) (box_1358)

private theorem box_1360 : Fills 8 22 30 16 16 102 66 :=
  @Fills.splitC 8 22 15 15 8 8 8 8 51 51 66 (box_1359) (box_1359)

private theorem box_1361 : Fills 8 5 7 0 0 28 20 :=
  @Fills.splitA 4 4 5 7 0 0 0 14 14 10 10 (box_1190) (box_1190)

private theorem box_1362 : Fills 8 10 7 1 1 27 37 :=
  @Fills.splitB 8 5 5 7 0 1 0 1 27 20 17 (box_1361) (box_887)

private theorem box_1363 : Fills 8 4 7 3 0 24 11 :=
  @Fills.splitA 4 4 4 7 2 1 0 10 14 6 5 (box_1142) (box_860)

private theorem box_1364 : Fills 8 10 7 4 0 23 34 :=
  @Fills.splitB 8 4 6 7 3 1 0 0 23 11 23 (box_1363) (box_1067.swap23)

private theorem box_1365 : Fills 8 10 14 5 1 50 33 :=
  @Fills.splitC 8 10 7 7 1 4 1 0 27 23 33 (box_1362) (box_1364)

private theorem box_1366 : Fills 4 6 6 1 4 10 9 :=
  check_sound (decodeTree 8 63 399376259920794072297543297608441563222270087737489120677777642062362365444961835748428942100047804051032157689099273105112555202463779437270556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1367 : Fills 4 6 6 1 4 11 8 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990632268174625082063659864189143494978461374228352094002343250251658213329582471038952284520964897399995224084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1368 : Fills 8 6 6 2 3 21 17 :=
  @Fills.splitA 4 4 6 6 1 1 3 10 11 9 8 (box_1366) (box_1367)

private theorem box_1369 : Fills 8 12 6 3 3 20 40 :=
  @Fills.splitB 8 6 6 6 2 1 3 0 20 17 23 (box_1368) (box_1331)

private theorem box_1370 : Fills 8 6 8 0 1 32 23 :=
  @Fills.splitB 8 3 3 8 0 0 0 1 32 12 11 (box_1040.swap23) (box_999.swap23)

private theorem box_1371 : Fills 8 6 3 2 0 10 18 :=
  check_sound (decodeTree 16 63 80655291395074481257243475378278773225902806518893938128184985875262907178342424986050062941293614088589457673068485107344372458148539240322713803016298358142433975460836219812829031550151242792479193911618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1372 : Fills 4 6 5 1 2 9 9 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967632021721838129482909020641069539869217666941619790744835396524439214210728946184685050642284537197518875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1373 : Fills 8 6 5 2 1 18 18 :=
  @Fills.splitA 4 4 6 5 1 1 1 9 9 9 9 (box_1372) (box_1372)

private theorem box_1374 : Fills 8 6 8 4 1 28 16 :=
  @Fills.splitC 8 6 3 5 2 2 0 1 10 18 16 (box_1371) (box_1373)

private theorem box_1375 : Fills 8 12 8 4 2 28 39 :=
  @Fills.splitB 8 6 6 8 0 4 1 1 28 23 16 (box_1370) (box_1374)

private theorem box_1376 : Fills 8 12 14 7 5 48 36 :=
  @Fills.splitC 8 12 6 8 3 4 3 2 20 28 36 (box_1369) (box_1375)

private theorem box_1377 : Fills 8 22 14 12 6 43 69 :=
  @Fills.splitB 8 10 12 14 5 7 1 5 43 33 36 (box_1365) (box_1376)

private theorem box_1378 : Fills 8 6 2 0 1 7 23 :=
  check_sound (decodeTree 16 63 727060540579609714239149688326710162698912907303012296616506607495147886942296547962388400512444441994225550425204516265163671199170626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1379 : Fills 8 6 8 1 1 30 22 :=
  @Fills.splitC 8 6 2 6 0 1 1 0 7 23 22 (box_1378) (box_1331.swap23)

private theorem box_1380 : Fills 8 10 8 3 2 28 34 :=
  @Fills.splitB 8 4 6 8 2 1 1 1 28 12 22 (box_1034.swap23) (box_1379)

private theorem box_1381 : Fills 8 10 16 3 5 60 34 :=
  @Fills.splitC 8 10 8 8 3 0 2 3 28 32 34 (box_1380) (box_1340)

private theorem box_1382 : Fills 8 12 8 4 1 28 40 :=
  @Fills.splitB 8 6 6 8 0 4 0 1 28 24 16 (box_1347) (box_1374)

private theorem box_1383 : Fills 8 12 8 2 4 29 42 :=
  @Fills.splitB 8 6 6 8 1 1 2 2 29 21 21 (box_987.swap23) (box_987.swap23)

private theorem box_1384 : Fills 8 12 16 6 5 57 38 :=
  @Fills.splitC 8 12 8 8 4 2 1 4 28 29 38 (box_1382) (box_1383)

private theorem box_1385 : Fills 8 22 16 9 10 54 72 :=
  @Fills.splitB 8 10 12 16 3 6 5 5 54 34 38 (box_1381) (box_1384)

private theorem box_1386 : Fills 8 22 30 21 16 97 60 :=
  @Fills.splitC 8 22 14 16 12 9 6 10 43 54 60 (box_1377) (box_1385)

private theorem box_1387 : Fills 8 44 30 37 32 81 126 :=
  @Fills.splitB 8 22 22 30 16 21 16 16 81 66 60 (box_1360) (box_1386)

private theorem box_1388 : Fills 8 44 44 52 49 121 111 :=
  @Fills.splitC 8 44 14 30 15 37 17 32 40 81 111 (box_1352) (box_1387)

private theorem box_1389 : Fills 8 44 66 81 74 178 82 :=
  @Fills.splitC 8 44 22 44 29 52 25 49 57 121 82 (box_1337) (box_1388)

private theorem box_1390 : Fills 8 5 4 3 0 11 15 :=
  @Fills.splitA 4 4 5 4 2 1 0 6 5 6 9 (box_700.swap23) (box_685)

private theorem box_1391 : Fills 8 5 8 3 1 27 15 :=
  @Fills.splitC 8 5 4 4 3 0 0 1 11 16 15 (box_1390) (box_718.swap23)

private theorem box_1392 : Fills 8 6 8 2 1 28 21 :=
  @Fills.splitC 8 6 2 6 0 2 1 0 7 21 21 (box_1378) (box_956)

private theorem box_1393 : Fills 8 11 8 5 2 25 36 :=
  @Fills.splitB 8 5 6 8 3 2 1 1 25 15 21 (box_1391) (box_1392)

private theorem box_1394 : Fills 8 11 16 5 5 57 36 :=
  @Fills.splitC 8 11 8 8 0 5 3 2 32 25 36 (box_1357) (box_1393)

private theorem box_1395 : Fills 8 6 8 2 2 28 20 :=
  @Fills.splitC 8 6 4 4 1 1 1 1 14 14 20 (box_986.swap23) (box_986.swap23)

private theorem box_1396 : Fills 8 12 8 4 4 26 40 :=
  @Fills.splitB 8 6 6 8 2 2 2 2 26 20 20 (box_1395) (box_1395)

private theorem box_1397 : Fills 8 12 16 8 5 54 36 :=
  @Fills.splitC 8 12 8 8 4 4 1 4 28 26 36 (box_1382) (box_1396)

private theorem box_1398 : Fills 8 23 16 13 10 49 72 :=
  @Fills.splitB 8 11 12 16 5 8 5 5 49 36 36 (box_1394) (box_1397)

private theorem box_1399 : Fills 8 5 9 4 1 31 13 :=
  @Fills.splitC 8 5 4 5 2 2 0 1 14 17 13 (box_483.swap23) (box_1297)

private theorem box_1400 : Fills 8 6 9 1 0 34 23 :=
  @Fills.splitC 8 6 4 5 0 1 0 0 16 18 23 (box_1346) (box_1300)

private theorem box_1401 : Fills 8 11 9 5 1 30 36 :=
  @Fills.splitB 8 5 6 9 4 1 1 0 30 13 23 (box_1399) (box_1400)

private theorem box_1402 : Fills 8 11 17 5 4 62 36 :=
  @Fills.splitC 8 11 8 9 0 5 3 1 32 30 36 (box_1357) (box_1401)

private theorem box_1403 : Fills 8 6 9 0 0 36 24 :=
  @Fills.splitC 8 6 4 5 0 0 0 0 16 20 24 (box_1346) (box_1326.swap23)

private theorem box_1404 : Fills 8 6 4 1 2 14 19 :=
  @Fills.splitA 4 4 6 4 0 1 2 6 8 12 7 (box_828.swap23) (box_1165.swap23)

private theorem box_1405 : Fills 8 6 9 2 3 34 18 :=
  @Fills.splitC 8 6 4 5 1 1 2 1 14 20 18 (box_1404) (box_1205.swap23)

private theorem box_1406 : Fills 8 12 9 2 3 34 42 :=
  @Fills.splitB 8 6 6 9 0 2 0 3 34 24 18 (box_1403) (box_1405)

private theorem box_1407 : Fills 8 12 17 4 7 63 40 :=
  @Fills.splitC 8 12 8 9 2 2 4 3 29 34 40 (box_1383) (box_1406)

private theorem box_1408 : Fills 8 23 17 9 11 58 76 :=
  @Fills.splitB 8 11 12 17 5 4 4 7 58 36 40 (box_1402) (box_1407)

private theorem box_1409 : Fills 8 23 33 22 21 107 63 :=
  @Fills.splitC 8 23 16 17 13 9 10 11 49 58 63 (box_1398) (box_1408)

private theorem box_1410 : Fills 8 46 33 44 42 85 126 :=
  @Fills.splitB 8 23 23 33 22 22 21 21 85 63 63 (box_1409) (box_1409)

private theorem box_1411 : Fills 8 7 8 0 0 32 28 :=
  @Fills.splitC 8 7 4 4 0 0 0 0 16 16 28 (box_1095) (box_1095)

private theorem box_1412 : Fills 8 8 4 4 1 10 24 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 10 13 11 (box_866.swap23) (box_622)

private theorem box_1413 : Fills 8 8 8 4 1 28 24 :=
  @Fills.splitC 8 8 4 4 0 4 0 1 18 10 24 (box_1237.swap23) (box_1412)

private theorem box_1414 : Fills 8 15 8 4 1 28 52 :=
  @Fills.splitB 8 7 8 8 0 4 0 1 28 28 24 (box_1411) (box_1413)

private theorem box_1415 : Fills 8 15 8 0 4 32 56 :=
  @Fills.splitB 8 7 8 8 0 0 2 2 32 26 30 (box_970.swap23) (box_1069.swap23)

private theorem box_1416 : Fills 8 15 16 4 5 60 52 :=
  @Fills.splitC 8 15 8 8 4 0 1 4 28 32 52 (box_1414) (box_1415)

private theorem box_1417 : Fills 8 7 9 1 1 33 27 :=
  @Fills.splitC 8 7 4 5 0 1 0 1 16 17 27 (box_1095) (box_887.swap23)

private theorem box_1418 : Fills 8 8 9 2 5 32 26 :=
  @Fills.splitC 8 8 4 5 0 2 2 3 16 16 26 (box_1026.swap23) (box_720)

private theorem box_1419 : Fills 8 15 9 3 6 31 53 :=
  @Fills.splitB 8 7 8 9 1 2 1 5 31 27 26 (box_1417) (box_1418)

private theorem box_1420 : Fills 8 15 17 7 7 59 49 :=
  @Fills.splitC 8 15 8 9 4 3 1 6 28 31 49 (box_1414) (box_1419)

private theorem box_1421 : Fills 8 15 33 11 12 119 45 :=
  @Fills.splitC 8 15 16 17 4 7 5 7 60 59 45 (box_1416) (box_1420)

private theorem box_1422 : Fills 8 7 11 1 2 43 25 :=
  @Fills.splitC 8 7 4 7 0 1 1 1 16 27 25 (box_969.swap23) (box_983.swap23)

private theorem box_1423 : Fills 8 8 11 1 2 43 29 :=
  @Fills.splitC 8 8 4 7 0 1 1 1 16 27 29 (box_990.swap23) (box_1096.swap23)

private theorem box_1424 : Fills 8 15 11 2 4 42 54 :=
  @Fills.splitB 8 7 8 11 1 1 2 2 42 25 29 (box_1422) (box_1423)

private theorem box_1425 : Fills 8 8 5 2 0 19 26 :=
  @Fills.splitB 8 4 4 5 1 1 0 0 19 13 13 (box_1204.swap23) (box_1204.swap23)

private theorem box_1426 : Fills 4 6 2 1 0 3 10 :=
  check_sound (decodeTree 8 63 6295515691437418190951637130792550355813140727422622720027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1427 : Fills 4 6 4 2 0 6 9 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911868938197611715245057364199333884312309671109302456712694561257530459918827466725636367343643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1428 : Fills 4 6 6 3 0 9 8 :=
  @Fills.splitC 4 6 2 4 1 2 0 0 3 6 8 (box_1426) (box_1427)

private theorem box_1429 : Fills 8 6 6 3 0 20 19 :=
  @Fills.splitA 4 4 6 6 3 0 0 9 11 8 11 (box_1428) (box_1219)

private theorem box_1430 : Fills 8 8 6 4 1 19 24 :=
  @Fills.splitB 8 2 6 6 1 3 1 0 19 5 19 (box_955.swap23) (box_1429)

private theorem box_1431 : Fills 8 8 11 6 1 38 22 :=
  @Fills.splitC 8 8 5 6 2 4 0 1 19 19 22 (box_1425) (box_1430)

private theorem box_1432 : Fills 8 16 11 7 3 37 51 :=
  @Fills.splitB 8 8 8 11 6 1 1 2 37 22 29 (box_1431) (box_1423)

private theorem box_1433 : Fills 8 31 11 9 7 35 105 :=
  @Fills.splitB 8 15 16 11 2 7 4 3 35 54 51 (box_1424) (box_1432)

private theorem box_1434 : Fills 8 3 5 0 2 18 10 :=
  check_sound (decodeTree 16 63 2582959268154822512226246650308500524874577946819610917020464682891646002285445695708651020258693003049839862346498146354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1435 : Fills 8 7 5 0 3 18 26 :=
  @Fills.splitB 8 3 4 5 0 0 2 1 18 10 16 (box_1434) (box_718)

private theorem box_1436 : Fills 4 7 6 1 1 11 12 :=
  @Fills.splitB 4 3 4 6 0 1 0 1 11 6 6 (box_827) (box_899)

private theorem box_1437 : Fills 8 7 6 2 0 22 24 :=
  @Fills.splitA 4 4 7 6 1 1 0 11 11 12 12 (box_1436) (box_1436)

private theorem box_1438 : Fills 8 7 11 2 3 40 24 :=
  @Fills.splitC 8 7 5 6 0 2 3 0 18 22 24 (box_1435) (box_1437)

private theorem box_1439 : Fills 8 2 5 2 0 17 4 :=
  check_sound (decodeTree 8 63 17908650870873527107673561488307792977391727689380158259763176641433070613601356462650428081840995426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1440 : Fills 8 8 5 3 0 16 27 :=
  @Fills.splitB 8 2 6 5 2 1 0 0 16 4 23 (box_1439) (box_1300)

private theorem box_1441 : Fills 8 8 11 5 1 37 25 :=
  @Fills.splitC 8 8 5 6 3 2 0 1 16 21 25 (box_1440) (box_1392.swap23)

private theorem box_1442 : Fills 8 15 11 7 4 35 49 :=
  @Fills.splitB 8 7 8 11 2 5 3 1 35 24 25 (box_1438) (box_1441)

private theorem box_1443 : Fills 8 15 22 9 8 77 47 :=
  @Fills.splitC 8 15 11 11 2 7 4 4 42 35 47 (box_1424) (box_1442)

private theorem box_1444 : Fills 8 4 5 1 1 18 13 :=
  check_sound (decodeTree 16 63 4807429992859034613206593714849875650033698832070496761875605833025332190195608773348703987879055262128084602085780805189024428820862243001642289190782787683593689406112453705951442397658021376852034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1445 : Fills 8 8 5 2 2 17 26 :=
  @Fills.splitB 8 4 4 5 1 1 1 1 17 13 13 (box_1444) (box_1444)

private theorem box_1446 : Fills 8 8 11 2 4 42 26 :=
  @Fills.splitC 8 8 5 6 2 0 2 2 17 25 26 (box_1445) (box_1184.swap23)

private theorem box_1447 : Fills 8 16 11 3 6 41 55 :=
  @Fills.splitB 8 8 8 11 2 1 4 2 41 26 29 (box_1446) (box_1423)

private theorem box_1448 : Fills 8 4 6 2 1 20 12 :=
  @Fills.splitA 4 4 4 6 1 1 1 10 10 6 6 (box_1166) (box_1166)

private theorem box_1449 : Fills 8 8 6 4 2 18 24 :=
  @Fills.splitB 8 4 4 6 2 2 1 1 18 12 12 (box_1448) (box_1448)

private theorem box_1450 : Fills 8 8 11 6 3 36 22 :=
  @Fills.splitC 8 8 5 6 2 4 1 2 18 18 22 (box_1246.swap23) (box_1449)

private theorem box_1451 : Fills 8 8 11 1 4 41 29 :=
  @Fills.splitC 8 8 4 7 0 1 1 3 16 25 29 (box_990.swap23) (box_1010)

private theorem box_1452 : Fills 8 16 11 7 7 35 51 :=
  @Fills.splitB 8 8 8 11 6 1 3 4 35 22 29 (box_1450) (box_1451)

private theorem box_1453 : Fills 8 16 22 10 13 76 48 :=
  @Fills.splitC 8 16 11 11 3 7 6 7 41 35 48 (box_1447) (box_1452)

private theorem box_1454 : Fills 8 31 22 19 21 67 95 :=
  @Fills.splitB 8 15 16 22 9 10 8 13 67 47 48 (box_1443) (box_1453)

private theorem box_1455 : Fills 8 31 33 28 28 102 86 :=
  @Fills.splitC 8 31 11 22 9 19 7 21 35 67 86 (box_1433) (box_1454)

private theorem box_1456 : Fills 8 46 33 39 40 91 131 :=
  @Fills.splitB 8 15 31 33 11 28 12 28 91 45 86 (box_1421) (box_1455)

private theorem box_1457 : Fills 8 46 66 83 82 176 87 :=
  @Fills.splitC 8 46 33 33 44 39 42 40 85 91 87 (box_1410) (box_1456)

private theorem box_1458 : Fills 8 90 66 164 156 95 169 :=
  @Fills.splitB 8 44 46 66 81 83 74 82 95 82 87 (box_1389) (box_1457)

private theorem box_1459 : Fills 8 94 66 169 163 90 179 :=
  @Fills.splitB 8 4 90 66 5 164 7 156 90 10 169 (box_1295) (box_1458)

private theorem box_1460 : Fills 8 96 66 175 168 84 180 :=
  @Fills.splitB 8 2 94 66 6 169 5 163 84 1 179 (box_1286) (box_1459)

private theorem box_1461 : Fills 8 98 66 181 173 78 181 :=
  @Fills.splitB 8 2 96 66 6 175 5 168 78 1 180 (box_1286) (box_1460)

private theorem box_1462 : Fills 8 100 66 187 178 72 182 :=
  @Fills.splitB 8 2 98 66 6 181 5 173 72 1 181 (box_1286) (box_1461)

private theorem box_1463 : Fills 8 102 66 193 183 66 183 :=
  @Fills.splitB 8 2 100 66 6 187 5 178 66 1 182 (box_1286) (box_1462)

private theorem box_1464 : Fills 8 104 66 199 188 60 184 :=
  @Fills.splitB 8 2 102 66 6 193 5 183 60 1 183 (box_1286) (box_1463)

private theorem box_1465 : Fills 8 106 66 205 193 54 185 :=
  @Fills.splitB 8 2 104 66 6 199 5 188 54 1 184 (box_1286) (box_1464)

private theorem box_1466 : Fills 8 108 66 211 198 48 186 :=
  @Fills.splitB 8 2 106 66 6 205 5 193 48 1 185 (box_1286) (box_1465)

private theorem box_1467 : Fills 8 110 66 217 203 42 187 :=
  @Fills.splitB 8 2 108 66 6 211 5 198 42 1 186 (box_1286) (box_1466)

private theorem box_1468 : Fills 8 112 66 223 208 36 188 :=
  @Fills.splitB 8 2 110 66 6 217 5 203 36 1 187 (box_1286) (box_1467)

private theorem box_1469 : Fills 8 114 66 229 213 30 189 :=
  @Fills.splitB 8 2 112 66 6 223 5 208 30 1 188 (box_1286) (box_1468)

private theorem box_1470 : Fills 8 116 66 235 218 24 190 :=
  @Fills.splitB 8 2 114 66 6 229 5 213 24 1 189 (box_1286) (box_1469)

private theorem box_1471 : Fills 8 118 66 241 223 18 191 :=
  @Fills.splitB 8 2 116 66 6 235 5 218 18 1 190 (box_1286) (box_1470)

private theorem box_1472 : Fills 8 120 66 247 228 12 192 :=
  @Fills.splitB 8 2 118 66 6 241 5 223 12 1 191 (box_1286) (box_1471)

private theorem box_1473 : Fills 8 122 66 253 233 6 193 :=
  @Fills.splitB 8 2 120 66 6 247 5 228 6 1 192 (box_1286) (box_1472)

private theorem box_1474 : Fills 8 124 66 259 238 0 194 :=
  @Fills.splitB 8 2 122 66 6 253 5 233 0 1 193 (box_1286) (box_1473)

private theorem box_1475 : Fills 16 124 124 939 0 0 0 :=
  (@Fills.diag 8 8 124 58 66 248 168 146 259 48 70 (box_921) (box_1133) (box_1277) (box_1474))

private theorem box_1476 : Fills 8 4 12 0 2 44 16 :=
  @Fills.splitC 8 4 6 6 0 0 1 1 22 22 16 (box_952) (box_952)

private theorem box_1477 : Fills 8 4 12 2 0 46 13 :=
  @Fills.splitC 8 4 6 6 1 1 0 0 23 23 13 (box_1004.swap23) (box_1004.swap23)

private theorem box_1478 : Fills 16 4 12 2 0 90 29 :=
  @Fills.splitA 8 8 4 12 0 2 0 44 46 16 13 (box_1476) (box_1477)

private theorem box_1479 : Fills 8 4 14 2 1 49 14 :=
  @Fills.splitC 8 4 7 7 0 2 0 1 28 21 14 (box_1095.swap23) (box_1143)

private theorem box_1480 : Fills 8 4 14 1 2 53 14 :=
  @Fills.splitC 8 4 6 8 1 0 1 1 21 32 14 (box_986) (box_960.swap23)

private theorem box_1481 : Fills 16 4 14 3 0 102 28 :=
  @Fills.splitA 8 8 4 14 2 1 0 49 53 14 14 (box_1479) (box_1480)

private theorem box_1482 : Fills 16 4 26 5 0 192 26 :=
  @Fills.splitC 16 4 12 14 2 3 0 0 90 102 26 (box_1478) (box_1481)

private theorem box_1483 : Fills 8 9 6 2 0 22 32 :=
  @Fills.splitB 8 4 5 6 1 1 0 0 22 14 18 (box_1004.swap23) (box_1300.swap23)

private theorem box_1484 : Fills 8 5 6 1 2 21 17 :=
  @Fills.splitA 4 4 5 6 1 0 2 9 12 9 8 (box_1372.swap23) (box_1323)

private theorem box_1485 : Fills 8 9 6 1 3 21 33 :=
  @Fills.splitB 8 4 5 6 0 1 1 2 21 16 17 (box_952) (box_1484)

private theorem box_1486 : Fills 8 9 12 3 3 43 31 :=
  @Fills.splitC 8 9 6 6 2 1 0 3 22 21 31 (box_1483) (box_1485)

private theorem box_1487 : Fills 16 9 12 6 0 86 62 :=
  @Fills.splitA 8 8 9 12 3 3 0 43 43 31 31 (box_1486) (box_1486)

private theorem box_1488 : Fills 16 18 12 12 0 80 124 :=
  @Fills.splitB 16 9 9 12 6 6 0 0 80 62 62 (box_1487) (box_1487)

private theorem box_1489 : Fills 8 8 14 5 3 46 26 :=
  @Fills.splitC 8 8 6 8 1 4 1 2 22 24 26 (box_1379.swap23) (box_1035)

private theorem box_1490 : Fills 8 8 6 3 2 19 26 :=
  @Fills.splitB 8 4 4 6 2 1 1 1 19 12 14 (box_1448) (box_986)

private theorem box_1491 : Fills 8 8 14 3 5 51 26 :=
  @Fills.splitC 8 8 6 8 3 0 2 3 19 32 26 (box_1490) (box_961.swap23)

private theorem box_1492 : Fills 16 8 14 8 0 97 52 :=
  @Fills.splitA 8 8 8 14 5 3 0 46 51 26 26 (box_1489) (box_1491)

private theorem box_1493 : Fills 8 10 8 2 2 28 37 :=
  @Fills.splitB 8 4 6 8 0 2 1 1 28 16 21 (box_990) (box_1392)

private theorem box_1494 : Fills 8 10 14 4 5 47 35 :=
  @Fills.splitC 8 10 6 8 2 2 3 2 19 28 35 (box_1317.swap23) (box_1493)

private theorem box_1495 : Fills 8 10 14 5 4 49 32 :=
  @Fills.splitC 8 10 6 8 2 3 2 2 21 28 32 (box_1338) (box_1380)

private theorem box_1496 : Fills 16 10 14 9 0 96 67 :=
  @Fills.splitA 8 8 10 14 4 5 0 47 49 35 32 (box_1494) (box_1495)

private theorem box_1497 : Fills 16 18 14 17 0 88 119 :=
  @Fills.splitB 16 8 10 14 8 9 0 0 88 52 67 (box_1492) (box_1496)

private theorem box_1498 : Fills 16 18 26 29 0 168 107 :=
  @Fills.splitC 16 18 12 14 12 17 0 0 80 88 107 (box_1488) (box_1497)

private theorem box_1499 : Fills 16 36 26 58 0 139 214 :=
  @Fills.splitB 16 18 18 26 29 29 0 0 139 107 107 (box_1498) (box_1498)

private theorem box_1500 : Fills 16 54 26 87 0 110 321 :=
  @Fills.splitB 16 18 36 26 29 58 0 0 110 107 214 (box_1498) (box_1499)

private theorem box_1501 : Fills 16 58 26 92 0 105 347 :=
  @Fills.splitB 16 4 54 26 5 87 0 0 105 26 321 (box_1482) (box_1500)

private theorem box_1502 : Fills 16 62 26 97 0 100 373 :=
  @Fills.splitB 16 4 58 26 5 92 0 0 100 26 347 (box_1482) (box_1501)

private theorem box_1503 : Fills 8 7 13 3 2 46 24 :=
  @Fills.splitC 8 7 6 7 1 2 0 2 23 23 24 (box_1067) (box_967)

private theorem box_1504 : Fills 8 8 13 3 4 46 27 :=
  @Fills.splitC 8 8 6 7 2 1 2 2 20 26 27 (box_1395.swap23) (box_1068.swap23)

private theorem box_1505 : Fills 8 15 13 6 6 43 51 :=
  @Fills.splitB 8 7 8 13 3 3 2 4 43 24 27 (box_1503) (box_1504)

private theorem box_1506 : Fills 16 15 13 12 0 86 102 :=
  @Fills.splitA 8 8 15 13 6 6 0 43 43 51 51 (box_1505) (box_1505)

private theorem box_1507 : Fills 2 7 6 0 0 6 7 :=
  check_sound (decodeTree 8 63 140394691458467564404201900718384475817155977740518470771021336694148302735232835979444452137792057371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1508 : Fills 2 7 7 1 4 5 6 :=
  check_sound (decodeTree 8 63 84568999667366689245034699125798024118610008307975353626203575180469746027437871883984003651424660817716287393361579323420).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1509 : Fills 2 7 13 1 4 11 6 :=
  @Fills.splitC 2 7 6 7 0 1 0 4 6 5 6 (box_1507) (box_1508)

private theorem box_1510 : Fills 2 8 6 1 0 5 7 :=
  check_sound (decodeTree 8 63 662995185316292492681762366868167374658645793235662074156084862062782799542869422645026596968432871283699202184028133146659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1511 : Fills 2 8 7 1 4 5 7 :=
  check_sound (decodeTree 8 63 399365809518986628281845805464713516427741180551508755260792148349489470045363699106530236683259938196450714204933275459207546518485749069661219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1512 : Fills 2 8 13 2 4 10 6 :=
  @Fills.splitC 2 8 6 7 1 1 0 4 5 5 6 (box_1510) (box_1511)

private theorem box_1513 : Fills 2 15 13 3 8 9 12 :=
  @Fills.splitB 2 7 8 13 1 2 4 4 9 6 6 (box_1509) (box_1512)

private theorem box_1514 : Fills 6 6 6 0 2 16 18 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366818919291344697232277015317699598469423633854573900460355718823499905019113062074634652177226929322353525118051789044078460999609060441023848207512155982337467314992293875764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1515 : Fills 6 6 7 0 2 19 18 :=
  @Fills.splitC 6 6 3 4 0 0 1 1 8 11 18 (box_1329) (box_1003)

private theorem box_1516 : Fills 6 6 13 0 4 35 18 :=
  @Fills.splitC 6 6 6 7 0 0 2 2 16 19 18 (box_1514) (box_1515)

private theorem box_1517 : Fills 8 6 13 3 1 49 19 :=
  @Fills.splitC 8 6 6 7 2 1 0 1 22 27 19 (box_1302) (box_953.swap23)

private theorem box_1518 : Fills 14 6 13 3 1 84 37 :=
  @Fills.splitA 6 8 6 13 0 3 1 35 49 18 19 (box_1516) (box_1517)

private theorem box_1519 : Fills 6 6 6 0 3 16 17 :=
  check_sound (decodeTree 16 63 4563833236027986846480198304387808591361364457334567399754462593627481843903406151899698447965259712351032878801881065139234515874157386303203692986325543628925371149428196210531961911697219635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1520 : Fills 6 9 6 0 4 16 26 :=
  @Fills.splitB 6 3 6 6 0 0 1 3 16 9 17 (box_946) (box_1519)

private theorem box_1521 : Fills 6 3 7 1 1 19 7 :=
  check_sound (decodeTree 16 63 43336185251451117649026611537913953776370821177852021008010789022361251212730779060668956702316575674653866628282683773975793716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1522 : Fills 6 9 7 1 2 19 25 :=
  @Fills.splitB 6 3 6 7 1 0 1 1 19 7 18 (box_1521) (box_1066.swap23)

private theorem box_1523 : Fills 6 9 13 1 6 35 25 :=
  @Fills.splitC 6 9 6 7 0 1 4 2 16 19 25 (box_1520) (box_1522)

private theorem box_1524 : Fills 4 5 6 1 1 11 8 :=
  check_sound (decodeTree 8 63 173799629723653356897544968168429563820005127874853889169505621989011876049270169955240846511442626155505848039333614424173424724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1525 : Fills 8 5 6 2 0 22 16 :=
  @Fills.splitA 4 4 5 6 1 1 0 11 11 8 8 (box_1524) (box_1524)

private theorem box_1526 : Fills 8 9 6 3 0 21 30 :=
  @Fills.splitB 8 4 5 6 1 2 0 0 21 14 16 (box_1004.swap23) (box_1525)

private theorem box_1527 : Fills 8 9 7 1 3 26 32 :=
  @Fills.splitB 8 3 6 7 0 1 3 0 26 9 23 (box_1112.swap23) (box_1067.swap23)

private theorem box_1528 : Fills 8 9 13 4 3 47 29 :=
  @Fills.splitC 8 9 6 7 3 1 0 3 21 26 29 (box_1526) (box_1527)

private theorem box_1529 : Fills 14 9 13 5 2 82 54 :=
  @Fills.splitA 6 8 9 13 1 4 2 35 47 25 29 (box_1523) (box_1528)

private theorem box_1530 : Fills 14 15 13 8 3 79 91 :=
  @Fills.splitB 14 6 9 13 3 5 1 2 79 37 54 (box_1518) (box_1529)

private theorem box_1531 : Fills 16 15 13 11 0 88 103 :=
  @Fills.splitA 2 14 15 13 3 8 0 9 79 12 91 (box_1513) (box_1530)

private theorem box_1532 : Fills 16 15 26 23 0 174 91 :=
  @Fills.splitC 16 15 13 13 12 11 0 0 86 88 91 (box_1506) (box_1531)

private theorem box_1533 : Fills 8 8 12 4 4 43 24 :=
  @Fills.splitC 8 8 6 6 0 4 2 2 25 18 24 (box_1184.swap23) (box_1449)

private theorem box_1534 : Fills 16 8 12 8 0 83 50 :=
  @Fills.splitA 8 8 8 12 4 4 0 43 40 24 26 (box_1533) (box_1396.swap23)

private theorem box_1535 : Fills 4 5 6 1 1 10 9 :=
  check_sound (decodeTree 8 63 42391994346339427839047667446799297819595992441512682222155201096293093538773939596907308703806496144522640950576741817638940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1536 : Fills 8 5 6 2 0 20 18 :=
  @Fills.splitA 4 4 5 6 1 1 0 10 10 9 9 (box_1535) (box_1535)

private theorem box_1537 : Fills 8 8 6 3 0 19 29 :=
  @Fills.splitB 8 3 5 6 1 2 0 0 19 11 18 (box_950) (box_1536)

private theorem box_1538 : Fills 8 8 12 3 0 43 29 :=
  @Fills.splitC 8 8 6 6 3 0 0 0 19 24 29 (box_1537) (box_1347.swap23)

private theorem box_1539 : Fills 8 8 12 0 3 45 32 :=
  @Fills.splitC 8 8 6 6 0 0 2 1 22 23 32 (box_1356.swap23) (box_1370.swap23)

private theorem box_1540 : Fills 16 8 12 3 0 88 61 :=
  @Fills.splitA 8 8 8 12 3 0 0 43 45 29 32 (box_1538) (box_1539)

private theorem box_1541 : Fills 16 16 12 11 0 80 111 :=
  @Fills.splitB 16 8 8 12 8 3 0 0 80 50 61 (box_1534) (box_1540)

private theorem box_1542 : Fills 8 7 14 3 3 49 24 :=
  @Fills.splitC 8 7 6 8 1 2 0 3 23 26 24 (box_1067) (box_1022)

private theorem box_1543 : Fills 16 7 14 6 0 100 47 :=
  @Fills.splitA 8 8 7 14 3 3 0 49 51 24 23 (box_1542) (box_1020.swap23)

private theorem box_1544 : Fills 4 5 4 1 1 6 9 :=
  check_sound (decodeTree 8 63 140395225324856179980681099987247812047056792490716417554940337110017824549823946217427901290748981331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1545 : Fills 4 5 7 1 1 12 9 :=
  @Fills.splitC 4 5 3 4 0 1 0 1 6 6 9 (box_972) (box_1544)

private theorem box_1546 : Fills 8 5 7 2 0 24 18 :=
  @Fills.splitA 4 4 5 7 1 1 0 12 12 9 9 (box_1545) (box_1545)

private theorem box_1547 : Fills 8 9 7 3 2 23 31 :=
  @Fills.splitB 8 4 5 7 1 2 2 0 23 13 18 (box_1009) (box_1546)

private theorem box_1548 : Fills 8 9 14 4 3 50 30 :=
  @Fills.splitC 8 9 7 7 1 3 1 2 27 23 30 (box_1417.swap23) (box_1547)

private theorem box_1549 : Fills 8 9 8 2 4 26 33 :=
  @Fills.splitB 8 4 5 8 0 2 2 2 26 16 17 (box_1026) (box_1445.swap23)

private theorem box_1550 : Fills 8 9 14 3 4 49 32 :=
  @Fills.splitC 8 9 6 8 1 2 0 4 23 26 32 (box_1400.swap23) (box_1549)

private theorem box_1551 : Fills 16 9 14 7 0 99 62 :=
  @Fills.splitA 8 8 9 14 4 3 0 50 49 30 32 (box_1548) (box_1550)

private theorem box_1552 : Fills 16 16 14 13 0 93 109 :=
  @Fills.splitB 16 7 9 14 6 7 0 0 93 47 62 (box_1543) (box_1551)

private theorem box_1553 : Fills 16 16 26 24 0 173 98 :=
  @Fills.splitC 16 16 12 14 11 13 0 0 80 93 98 (box_1541) (box_1552)

private theorem box_1554 : Fills 16 31 26 47 0 150 189 :=
  @Fills.splitB 16 15 16 26 23 24 0 0 150 91 98 (box_1532) (box_1553)

private theorem box_1555 : Fills 8 4 6 0 2 23 14 :=
  @Fills.splitA 4 4 4 6 0 0 2 13 10 6 8 (box_898) (box_985)

private theorem box_1556 : Fills 8 10 6 1 2 22 37 :=
  @Fills.splitB 8 4 6 6 0 1 2 0 22 14 23 (box_1555) (box_1331)

private theorem box_1557 : Fills 4 5 7 0 6 12 8 :=
  check_sound (decodeTree 8 63 11943419611520010968249146575564255940583469075652386257192924192441419541484055975653365958065702147715731600916061357256258809765531600924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1558 : Fills 4 5 7 1 5 10 8 :=
  check_sound (decodeTree 8 63 958275843549922727965429105983862193207173770351977692948623213876133421350590368025357595138756962891424591075918898579931765386888761978768599032171169348334702407764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1559 : Fills 8 5 7 1 5 22 16 :=
  @Fills.splitA 4 4 5 7 0 1 5 12 10 8 8 (box_1557) (box_1558)

private theorem box_1560 : Fills 8 10 7 4 5 19 34 :=
  @Fills.splitB 8 5 5 7 3 1 0 5 19 18 16 (box_1243) (box_1559)

private theorem box_1561 : Fills 8 10 13 5 7 41 33 :=
  @Fills.splitC 8 10 6 7 1 4 2 5 22 19 33 (box_1556) (box_1560)

private theorem box_1562 : Fills 8 5 7 4 0 22 14 :=
  @Fills.splitA 4 4 5 7 2 2 0 11 11 7 7 (box_1353) (box_1353)

private theorem box_1563 : Fills 8 10 7 4 3 22 32 :=
  @Fills.splitB 8 5 5 7 0 4 3 0 22 18 14 (box_1435.swap23) (box_1562)

private theorem box_1564 : Fills 8 10 13 7 5 42 29 :=
  @Fills.splitC 8 10 6 7 3 4 2 3 20 22 29 (box_1322) (box_1563)

private theorem box_1565 : Fills 16 10 13 12 0 83 62 :=
  @Fills.splitA 8 8 10 13 5 7 0 41 42 33 29 (box_1561) (box_1564)

private theorem box_1566 : Fills 5 10 2 0 0 5 25 :=
  check_sound (decodeTree 16 63 150373779360347294750505734558227605569499945027637526495485255508686629475857620353271266231712350275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1567 : Fills 5 10 2 0 2 4 25 :=
  check_sound (decodeTree 16 63 57601913279429927232053825489911445581311045999057111157330104254043790460277519243774957714223684202324232167552271230802165607048603690498158885844306928804495443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1568 : Fills 5 10 4 0 2 9 25 :=
  @Fills.splitC 5 10 2 2 0 0 0 2 5 4 25 (box_1566) (box_1567)

private theorem box_1569 : Fills 5 10 6 0 2 14 25 :=
  @Fills.splitC 5 10 2 4 0 0 0 2 5 9 25 (box_1566) (box_1568)

private theorem box_1570 : Fills 5 4 7 0 2 15 10 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725146276644235450412003006596997149599750627113566819356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1571 : Fills 5 6 3 0 3 5 15 :=
  check_sound (decodeTree 8 63 7251475095451413570728317718667860381971139797658857624948623816138370404883).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1572 : Fills 5 6 4 0 0 10 15 :=
  check_sound (decodeTree 8 63 152787220221256475736398985409344103557723628762573277433784006967759607747018241286982946835).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1573 : Fills 5 6 7 0 3 15 15 :=
  @Fills.splitC 5 6 3 4 0 0 3 0 5 10 15 (box_1571) (box_1572)

private theorem box_1574 : Fills 5 10 7 0 5 15 25 :=
  @Fills.splitB 5 4 6 7 0 0 2 3 15 10 15 (box_1570) (box_1573)

private theorem box_1575 : Fills 5 10 13 0 7 29 25 :=
  @Fills.splitC 5 10 6 7 0 0 2 5 14 15 25 (box_1569) (box_1574)

private theorem box_1576 : Fills 5 4 6 0 2 14 9 :=
  check_sound (decodeTree 8 63 2527894603226777674828726651658789618045089642778169602879843818507657318997599933193815871871109076381930325380319762).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1577 : Fills 5 6 6 2 0 12 13 :=
  check_sound (decodeTree 8 63 14778039199593874727711677909692640864532531015027506985856521878776938192814421856006030410421371440997021044773965677647080949815191358203634962228507583138289537044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1578 : Fills 5 10 6 2 2 12 22 :=
  @Fills.splitB 5 4 6 6 0 2 2 0 12 9 13 (box_1576) (box_1577)

private theorem box_1579 : Fills 6 4 6 2 0 17 8 :=
  check_sound (decodeTree 8 63 14781638212051222572152949490533923348602263623161103789675001031955298245190356310100057158699972877304876374127951323565257671056982586416909118610734562188701814868).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1580 : Fills 6 6 2 0 1 6 15 :=
  check_sound (decodeTree 16 63 29650045530879536945188237349413969958261960678798682485755481606626546800984115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1581 : Fills 6 6 6 0 2 19 15 :=
  @Fills.splitC 6 6 2 4 0 0 1 1 6 13 15 (box_1580) (box_808)

private theorem box_1582 : Fills 6 10 6 2 2 17 23 :=
  @Fills.splitB 6 4 6 6 2 0 0 2 17 8 15 (box_1579) (box_1581)

private theorem box_1583 : Fills 11 10 6 4 0 29 45 :=
  @Fills.splitA 5 6 10 6 2 2 0 12 17 22 23 (box_1578) (box_1582)

private theorem box_1584 : Fills 4 10 7 1 2 12 19 :=
  @Fills.splitB 4 4 6 7 0 1 1 1 12 8 11 (box_795.swap23) (box_1436.swap23)

private theorem box_1585 : Fills 7 5 3 0 0 12 15 :=
  check_sound (decodeTree 8 63 2529125918232261589724029923548296541386039972454696550012383578586398106552221953905554078666171676507758134607600666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1586 : Fills 7 5 4 1 0 14 14 :=
  check_sound (decodeTree 8 63 13756987155436656007680239454336635718040971681631498211208586330345703534752189819665609907222539882045429505198022429825676658453686639719789188140757534290).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1587 : Fills 7 5 7 1 0 26 14 :=
  @Fills.splitC 7 5 3 4 0 1 0 0 12 14 14 (box_1585) (box_1586)

private theorem box_1588 : Fills 7 5 2 0 1 7 14 :=
  check_sound (decodeTree 8 63 1649929930905105806679940473491396473761605984549813978726524442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1589 : Fills 2 5 5 1 0 4 4 :=
  check_sound (decodeTree 8 63 6295515691517581007168709141450837656818879607331963379732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1590 : Fills 5 5 5 0 1 15 9 :=
  check_sound (decodeTree 8 63 36794544173833404439906328897131518826199433367707201316459515317955626262837799768325472628294866141069331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1591 : Fills 7 5 5 1 0 19 13 :=
  @Fills.splitA 2 5 5 5 1 0 0 4 15 4 9 (box_1589) (box_1590)

private theorem box_1592 : Fills 7 5 7 1 1 26 13 :=
  @Fills.splitC 7 5 2 5 0 1 1 0 7 19 13 (box_1588) (box_1591)

private theorem box_1593 : Fills 7 10 7 2 1 25 27 :=
  @Fills.splitB 7 5 5 7 1 1 0 1 25 14 13 (box_1587) (box_1592)

private theorem box_1594 : Fills 11 10 7 3 0 37 46 :=
  @Fills.splitA 4 7 10 7 1 2 0 12 25 19 27 (box_1584) (box_1593)

private theorem box_1595 : Fills 11 10 13 7 0 66 42 :=
  @Fills.splitC 11 10 6 7 4 3 0 0 29 37 42 (box_1583) (box_1594)

private theorem box_1596 : Fills 16 10 13 7 0 95 67 :=
  @Fills.splitA 5 11 10 13 0 7 0 29 66 25 42 (box_1575) (box_1595)

private theorem box_1597 : Fills 16 10 26 19 0 178 55 :=
  @Fills.splitC 16 10 13 13 12 7 0 0 83 95 55 (box_1565) (box_1596)

private theorem box_1598 : Fills 8 10 12 4 4 42 33 :=
  @Fills.splitC 8 10 6 6 2 2 2 2 21 21 33 (box_1338) (box_1338)

private theorem box_1599 : Fills 16 10 12 8 0 84 66 :=
  @Fills.splitA 8 8 10 12 4 4 0 42 42 33 33 (box_1598) (box_1598)

private theorem box_1600 : Fills 3 6 6 0 2 8 9 :=
  check_sound (decodeTree 8 63 432412479309081648303552493204243995971466224729929973210052792266772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1601 : Fills 7 6 6 1 1 19 19 :=
  @Fills.splitA 3 4 6 6 0 1 1 8 11 9 10 (box_1600) (box_891)

private theorem box_1602 : Fills 7 12 6 2 2 18 38 :=
  @Fills.splitB 7 6 6 6 1 1 1 1 18 19 19 (box_1601) (box_1601)

private theorem box_1603 : Fills 3 6 6 0 0 9 9 :=
  check_sound (decodeTree 8 63 26135314583069377247568117854112742743060500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1604 : Fills 4 6 6 0 0 12 12 :=
  check_sound (decodeTree 8 63 14785286682049894425766085851421497795612253356950886195265728276747086132887051663570043599289362418266032880832805415477104187479760016173483198649466396080398524444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1605 : Fills 7 6 6 0 0 21 21 :=
  @Fills.splitA 3 4 6 6 0 0 0 9 12 9 12 (box_1603) (box_1604)

private theorem box_1606 : Fills 7 6 6 1 1 20 18 :=
  @Fills.splitA 3 4 6 6 0 1 1 9 11 8 10 (box_1600.swap23) (box_891)

private theorem box_1607 : Fills 7 12 6 1 1 20 39 :=
  @Fills.splitB 7 6 6 6 0 1 0 1 20 21 18 (box_1605) (box_1606)

private theorem box_1608 : Fills 7 12 12 3 3 38 37 :=
  @Fills.splitC 7 12 6 6 2 1 2 1 18 20 37 (box_1602) (box_1607)

private theorem box_1609 : Fills 5 4 6 1 1 12 9 :=
  check_sound (decodeTree 8 63 1228324556375909709599989033854943819985866515360335075304484270130997940075420901164589653439971705412634890260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1610 : Fills 9 4 6 2 0 23 15 :=
  @Fills.splitA 4 5 4 6 1 1 0 11 12 6 9 (box_899) (box_1609)

private theorem box_1611 : Fills 4 8 6 0 2 11 16 :=
  @Fills.splitB 4 4 4 6 0 0 1 1 11 8 8 (box_951) (box_951)

private theorem box_1612 : Fills 5 8 2 0 0 5 20 :=
  check_sound (decodeTree 16 63 31842886380340711773579983734647364763360449584821542825815841774180718837628995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1613 : Fills 5 8 4 1 1 8 19 :=
  check_sound (decodeTree 16 63 80635624098596004750333654875112180787696785733773735729992448905821174829635067151597717976709164613566821423863187486032776174980492171294311492886458402731841371859279907984223714643371044175839422119972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1614 : Fills 5 8 6 1 1 13 19 :=
  @Fills.splitC 5 8 2 4 0 1 0 1 5 8 19 (box_1612) (box_1613)

private theorem box_1615 : Fills 9 8 6 1 1 24 35 :=
  @Fills.splitA 4 5 8 6 0 1 1 11 13 16 19 (box_1611) (box_1614)

private theorem box_1616 : Fills 9 12 6 3 1 22 50 :=
  @Fills.splitB 9 4 8 6 2 1 0 1 22 15 35 (box_1610) (box_1615)

private theorem box_1617 : Fills 3 12 6 0 2 9 17 :=
  check_sound (decodeTree 16 63 3433341771203507806146123414954724243365194685318618648271407688968081199207864166779667298975032987550386873919317041612705911011812985963800953329986109539).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1618 : Fills 6 12 6 0 2 17 36 :=
  @Fills.splitB 6 6 6 6 0 0 1 1 17 18 18 (box_1330) (box_1330)

private theorem box_1619 : Fills 9 12 6 0 2 26 53 :=
  @Fills.splitA 3 6 12 6 0 0 2 9 17 17 36 (box_1617) (box_1618)

private theorem box_1620 : Fills 9 12 12 3 3 48 50 :=
  @Fills.splitC 9 12 6 6 3 0 1 2 22 26 50 (box_1616) (box_1619)

private theorem box_1621 : Fills 16 12 12 6 0 86 87 :=
  @Fills.splitA 7 9 12 12 3 3 0 38 48 37 50 (box_1608) (box_1620)

private theorem box_1622 : Fills 16 22 12 14 0 78 153 :=
  @Fills.splitB 16 10 12 12 8 6 0 0 78 66 87 (box_1599) (box_1621)

private theorem box_1623 : Fills 8 12 7 3 1 24 43 :=
  @Fills.splitB 8 6 6 7 2 1 1 0 24 20 23 (box_949.swap23) (box_1067.swap23)

private theorem box_1624 : Fills 8 12 7 3 4 22 43 :=
  @Fills.splitB 8 6 6 7 3 0 0 4 22 21 22 (box_998) (box_1045)

private theorem box_1625 : Fills 8 12 14 6 5 46 40 :=
  @Fills.splitC 8 12 7 7 3 3 1 4 24 22 40 (box_1623) (box_1624)

private theorem box_1626 : Fills 8 12 8 4 3 26 41 :=
  @Fills.splitB 8 6 6 8 2 2 2 1 26 20 21 (box_1395) (box_1392)

private theorem box_1627 : Fills 8 12 14 5 6 48 40 :=
  @Fills.splitC 8 12 6 8 1 4 3 3 22 26 40 (box_1332) (box_1626)

private theorem box_1628 : Fills 16 12 14 11 0 94 80 :=
  @Fills.splitA 8 8 12 14 6 5 0 46 48 40 40 (box_1625) (box_1627)

private theorem box_1629 : Fills 16 22 14 20 0 85 147 :=
  @Fills.splitB 16 10 12 14 9 11 0 0 85 67 80 (box_1496) (box_1628)

private theorem box_1630 : Fills 16 22 26 34 0 163 133 :=
  @Fills.splitC 16 22 12 14 14 20 0 0 78 85 133 (box_1622) (box_1629)

private theorem box_1631 : Fills 16 32 26 53 0 144 188 :=
  @Fills.splitB 16 10 22 26 19 34 0 0 144 55 133 (box_1597) (box_1630)

private theorem box_1632 : Fills 16 63 26 100 0 97 377 :=
  @Fills.splitB 16 31 32 26 47 53 0 0 97 189 188 (box_1554) (box_1631)

private theorem box_1633 : Fills 16 125 26 197 0 0 750 :=
  @Fills.splitB 16 62 63 26 97 100 0 0 0 373 377 (box_1502) (box_1632)

private theorem box_1634 : Fills 8 7 3 1 0 11 25 :=
  check_sound (decodeTree 16 63 361578586801251467626900348144103034233203456241223793524174767512009361488043337536749724921104479612585529142705139501561968905240159480584042374541269411894920670354279532108257916612848643195246469629973597723803070514).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1635 : Fills 8 15 3 3 0 9 51 :=
  @Fills.splitB 8 7 8 3 1 2 0 0 9 25 26 (box_1634) (box_857)

private theorem box_1636 : Fills 3 15 3 0 3 3 27 :=
  check_sound (decodeTree 16 63 878909672921382237608957749401155507924002202293912627243579785079944222120195897036412366041886381556844171066119072880005757239104003076154141811111372853363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1637 : Fills 5 15 3 0 3 8 30 :=
  check_sound (decodeTree 16 63 69634394252058601535152596821638003128988614128150239838292568714372223043705383882116753193144242387416263262023046466508131874286209063507651555447453461946541101100406654968151430271059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1638 : Fills 8 15 3 0 3 11 57 :=
  @Fills.splitA 3 5 15 3 0 0 3 3 8 27 30 (box_1636) (box_1637)

private theorem box_1639 : Fills 16 15 3 3 0 20 108 :=
  @Fills.splitA 8 8 15 3 3 0 0 9 11 51 57 (box_1635) (box_1638)

private theorem box_1640 : Fills 8 8 3 1 0 11 29 :=
  @Fills.splitB 8 4 4 3 0 1 0 0 11 16 13 (box_1039) (box_856)

private theorem box_1641 : Fills 16 8 3 1 0 22 61 :=
  @Fills.splitA 8 8 8 3 0 1 0 11 11 32 29 (box_999) (box_1640)

private theorem box_1642 : Fills 16 16 3 2 0 21 122 :=
  @Fills.splitB 16 8 8 3 1 1 0 0 21 61 61 (box_1641) (box_1641)

private theorem box_1643 : Fills 16 31 3 5 0 18 230 :=
  @Fills.splitB 16 15 16 3 3 2 0 0 18 108 122 (box_1639) (box_1642)

private theorem box_1644 : Fills 2 15 2 0 0 2 15 :=
  check_sound (decodeTree 8 63 113409550051622958816532755496031698088186514559247647390672664578396909627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1645 : Fills 2 7 4 0 0 4 7 :=
  check_sound (decodeTree 8 63 432623100477687678590899488433956145911560764617225204491894406131739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1646 : Fills 2 7 9 0 7 7 7 :=
  check_sound (decodeTree 8 63 3130906241441608825562473832131991453585752241694818660537252999109904324718184768538937009012295782736709668960055621977417908581074061597978652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1647 : Fills 2 7 13 0 7 11 7 :=
  @Fills.splitC 2 7 4 9 0 0 0 7 4 7 7 (box_1645) (box_1646)

private theorem box_1648 : Fills 2 8 6 0 4 5 8 :=
  check_sound (decodeTree 8 63 662995185316292492681779864873965638754040773253479015127007687418229945242360828815322394463161481706498984008352608961571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1649 : Fills 2 8 7 0 4 6 8 :=
  check_sound (decodeTree 8 63 3130895791045479830740743381533734033957764555383358512262554488021689741512658616711798076863815412961299278936164070492724525237862998712665123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1650 : Fills 2 8 13 0 8 11 8 :=
  @Fills.splitC 2 8 6 7 0 0 4 4 5 6 8 (box_1648) (box_1649)

private theorem box_1651 : Fills 2 15 13 0 15 11 15 :=
  @Fills.splitB 2 7 8 13 0 0 7 8 11 7 8 (box_1647) (box_1650)

private theorem box_1652 : Fills 2 15 15 0 15 13 15 :=
  @Fills.splitC 2 15 2 13 0 0 0 15 2 11 15 (box_1644) (box_1651)

private theorem box_1653 : Fills 14 6 7 1 0 46 41 :=
  @Fills.splitA 6 8 6 7 0 1 0 20 26 18 23 (box_1066.swap23) (box_1067.swap23)

private theorem box_1654 : Fills 7 4 3 0 2 7 14 :=
  check_sound (decodeTree 8 63 29729732321230981705622632142832498239558127116170553100716634233241331514861082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1655 : Fills 7 4 4 0 0 14 14 :=
  check_sound (decodeTree 8 63 140394222846752187891399312738097628567698247741573684389653065215920893188882712930441236882039401498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1656 : Fills 7 4 7 0 2 21 14 :=
  @Fills.splitC 7 4 3 4 0 0 2 0 7 14 14 (box_1654) (box_1655)

private theorem box_1657 : Fills 7 2 7 0 1 21 7 :=
  check_sound (decodeTree 8 63 2043004829418382547612408419635869048772028789687737009657338875478895138026365204216771100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1658 : Fills 7 3 7 0 2 21 10 :=
  check_sound (decodeTree 16 63 3433446327850234486335167744135453504914771475403529479652135378119842946055094483299957634962923280322476072144530101467215991350215107297113539022984314899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1659 : Fills 7 5 7 0 3 21 17 :=
  @Fills.splitB 7 2 3 7 0 0 1 2 21 7 10 (box_1657) (box_1658)

private theorem box_1660 : Fills 7 9 7 0 5 21 31 :=
  @Fills.splitB 7 4 5 7 0 0 2 3 21 14 17 (box_1656) (box_1659)

private theorem box_1661 : Fills 7 4 2 2 0 4 9 :=
  check_sound (decodeTree 8 63 11663333402813986109277692211335304287617659994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1662 : Fills 7 4 5 1 0 19 10 :=
  check_sound (decodeTree 8 63 215101146219607020781208124639105688933751915069066799656401691647726636381440422158093104943020607661062997726103009557710671812569787630052286412188432466).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1663 : Fills 7 4 7 3 0 23 8 :=
  @Fills.splitC 7 4 2 5 2 1 0 0 4 19 8 (box_1661) (box_1662)

private theorem box_1664 : Fills 7 5 3 1 0 10 14 :=
  check_sound (decodeTree 8 63 1900922558153923510499519868357374259176813306561029438567292582926964489787655250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1665 : Fills 7 5 7 2 0 24 13 :=
  @Fills.splitC 7 5 3 4 1 1 0 0 10 14 13 (box_1664) (box_1586)

private theorem box_1666 : Fills 7 9 7 5 0 21 21 :=
  @Fills.splitB 7 4 5 7 3 2 0 0 21 8 13 (box_1663) (box_1665)

private theorem box_1667 : Fills 14 9 7 5 0 42 52 :=
  @Fills.splitA 7 7 9 7 0 5 0 21 21 31 21 (box_1660) (box_1666)

private theorem box_1668 : Fills 14 15 7 6 0 41 93 :=
  @Fills.splitB 14 6 9 7 1 5 0 0 41 41 52 (box_1653) (box_1667)

private theorem box_1669 : Fills 6 7 4 0 0 12 21 :=
  check_sound (decodeTree 16 63 15836207370080038726916653787858779222656685162682784588977899111221153838360135419589312481867892532374140575521305591787467554691620625394307558943788295204159160371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1670 : Fills 6 7 4 2 1 8 19 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042015209455398896471886416270855012601910864124955490411923468617459060557063917046194756186926056132993975415387).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1671 : Fills 6 7 8 2 1 20 19 :=
  @Fills.splitC 6 7 4 4 0 2 0 1 12 8 19 (box_1669) (box_1670)

private theorem box_1672 : Fills 14 7 8 3 0 49 45 :=
  @Fills.splitA 6 8 7 8 2 1 0 20 29 19 26 (box_1671) (box_1068)

private theorem box_1673 : Fills 3 8 4 1 1 5 10 :=
  check_sound (decodeTree 8 63 801519171598620897095984847868252340348787943751239229475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1674 : Fills 4 8 4 0 2 7 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313479747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1675 : Fills 7 8 4 1 1 12 26 :=
  @Fills.splitA 3 4 8 4 1 0 1 5 7 10 16 (box_1673) (box_1674)

private theorem box_1676 : Fills 7 3 4 0 1 11 11 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470616010135301777943176046106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1677 : Fills 7 5 4 0 3 11 16 :=
  check_sound (decodeTree 16 63 4563763618704584456639784079996818466386676739991212008819100317123857247448022506433991744194195606666210633368354808237819523888032434356597497287635552762944275537372545547641721032464216114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1678 : Fills 7 8 4 0 4 11 27 :=
  @Fills.splitB 7 3 5 4 0 0 1 3 11 11 16 (box_1676) (box_1677)

private theorem box_1679 : Fills 7 8 8 1 5 23 26 :=
  @Fills.splitC 7 8 4 4 1 0 1 4 12 11 26 (box_1675) (box_1678)

private theorem box_1680 : Fills 7 8 4 0 0 16 24 :=
  check_sound (decodeTree 16 63 14749254855469480394136753191055495812681248819762182731476796223850054620496583309968422137033280221452767107951951645311756516546033527644649414296589113270284845123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1681 : Fills 7 4 4 1 1 11 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475157884094071600239846203410392357913872986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1682 : Fills 7 4 4 4 0 8 7 :=
  check_sound (decodeTree 8 63 5800446715213800820465583139954447708282214502273546878074674166501129956433862275336354648652765219460492789023514114399579153249946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1683 : Fills 7 8 4 5 1 7 19 :=
  @Fills.splitB 7 4 4 4 1 4 1 0 7 12 7 (box_1681) (box_1682)

private theorem box_1684 : Fills 7 8 8 5 1 23 19 :=
  @Fills.splitC 7 8 4 4 0 5 0 1 16 7 19 (box_1680) (box_1683)

private theorem box_1685 : Fills 14 8 8 6 0 46 45 :=
  @Fills.splitA 7 7 8 8 1 5 0 23 23 26 19 (box_1679) (box_1684)

private theorem box_1686 : Fills 14 15 8 9 0 43 90 :=
  @Fills.splitB 14 7 8 8 3 6 0 0 43 45 45 (box_1672) (box_1685)

private theorem box_1687 : Fills 14 15 15 15 0 84 84 :=
  @Fills.splitC 14 15 7 8 6 9 0 0 41 43 84 (box_1668) (box_1686)

private theorem box_1688 : Fills 16 15 15 15 0 97 99 :=
  @Fills.splitA 2 14 15 15 0 15 0 13 84 15 84 (box_1652) (box_1687)

private theorem box_1689 : Fills 16 15 28 27 0 183 87 :=
  @Fills.splitC 16 15 13 15 12 15 0 0 86 97 87 (box_1506) (box_1688)

private theorem box_1690 : Fills 8 8 14 5 2 47 26 :=
  @Fills.splitC 8 8 6 8 1 4 1 1 22 25 26 (box_1379.swap23) (box_1077)

private theorem box_1691 : Fills 8 8 14 2 5 51 28 :=
  @Fills.splitC 8 8 7 7 1 1 2 3 26 25 28 (box_1068.swap23) (box_1010)

private theorem box_1692 : Fills 16 8 14 7 0 98 54 :=
  @Fills.splitA 8 8 8 14 5 2 0 47 51 26 28 (box_1690) (box_1691)

private theorem box_1693 : Fills 16 16 14 15 0 90 106 :=
  @Fills.splitB 16 8 8 14 8 7 0 0 90 52 54 (box_1492) (box_1692)

private theorem box_1694 : Fills 16 16 28 30 0 180 91 :=
  @Fills.splitC 16 16 14 14 15 15 0 0 90 90 91 (box_1693) (box_1693)

private theorem box_1695 : Fills 16 31 28 57 0 153 178 :=
  @Fills.splitB 16 15 16 28 27 30 0 0 153 87 91 (box_1689) (box_1694)

private theorem box_1696 : Fills 16 31 31 62 0 171 173 :=
  @Fills.splitC 16 31 3 28 5 57 0 0 18 153 173 (box_1643) (box_1695)

private theorem box_1697 : Fills 16 31 34 67 0 189 168 :=
  @Fills.splitC 16 31 3 31 5 62 0 0 18 171 168 (box_1643) (box_1696)

private theorem box_1698 : Fills 16 31 37 72 0 207 163 :=
  @Fills.splitC 16 31 3 34 5 67 0 0 18 189 163 (box_1643) (box_1697)

private theorem box_1699 : Fills 16 31 40 77 0 225 158 :=
  @Fills.splitC 16 31 3 37 5 72 0 0 18 207 158 (box_1643) (box_1698)

private theorem box_1700 : Fills 16 31 43 82 0 243 153 :=
  @Fills.splitC 16 31 3 40 5 77 0 0 18 225 153 (box_1643) (box_1699)

private theorem box_1701 : Fills 16 31 46 87 0 261 148 :=
  @Fills.splitC 16 31 3 43 5 82 0 0 18 243 148 (box_1643) (box_1700)

private theorem box_1702 : Fills 16 31 49 92 0 279 143 :=
  @Fills.splitC 16 31 3 46 5 87 0 0 18 261 143 (box_1643) (box_1701)

private theorem box_1703 : Fills 16 62 49 184 0 187 286 :=
  @Fills.splitB 16 31 31 49 92 92 0 0 187 143 143 (box_1702) (box_1702)

private theorem box_1704 : Fills 8 2 14 0 1 52 8 :=
  @Fills.splitC 8 2 7 7 0 0 0 1 28 24 8 (box_932) (box_935)

private theorem box_1705 : Fills 8 2 14 1 0 52 7 :=
  @Fills.splitC 8 2 7 7 0 1 0 0 28 24 7 (box_932) (box_1043)

private theorem box_1706 : Fills 16 2 14 1 0 104 15 :=
  @Fills.splitA 8 8 2 14 0 1 0 52 52 8 7 (box_1704) (box_1705)

private theorem box_1707 : Fills 8 2 8 1 0 28 7 :=
  check_sound (decodeTree 32 63 8863615758389680470802733123589680434045807717612578702387467274204536511560926108615675118809930794928806922141640623915528112114813843747119299321190082659463394842715412603086220763116477925048082020637925862700418391999007572522613518839175832602602319083038085524454637700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1708 : Fills 8 2 15 1 0 56 7 :=
  @Fills.splitC 8 2 7 8 0 1 0 0 28 28 7 (box_932) (box_1707)

private theorem box_1709 : Fills 16 2 15 1 0 112 15 :=
  @Fills.splitA 8 8 2 15 0 1 0 56 56 8 7 (box_933) (box_1708)

private theorem box_1710 : Fills 16 2 29 2 0 216 14 :=
  @Fills.splitC 16 2 14 15 1 1 0 0 104 112 14 (box_1706) (box_1709)

private theorem box_1711 : Fills 8 7 2 1 1 7 20 :=
  check_sound (decodeTree 16 63 286475301660302777085241094675299838781925927353082872420866906842937718054714226785359024831035838606764383245398225361907698810166897388148824832716764887673762242557923567945861854916132930).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1712 : Fills 8 14 2 1 1 7 48 :=
  @Fills.splitB 8 7 7 2 0 1 0 1 7 28 20 (box_932.swap23) (box_1711)

private theorem box_1713 : Fills 16 14 2 2 0 13 103 :=
  @Fills.splitA 8 8 14 2 1 1 0 6 7 55 48 (box_924) (box_1712)

private theorem box_1714 : Fills 8 7 2 0 0 7 32 :=
  check_sound (decodeTree 16 63 3146140571858464597764100714132169171387973570699355805999737292349630024988449625328108229508754149190269447906372654714855991832448481552646210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1715 : Fills 8 15 2 1 1 6 60 :=
  @Fills.splitB 8 7 8 2 0 1 0 1 6 32 28 (box_1714) (box_923)

private theorem box_1716 : Fills 16 15 2 2 0 13 112 :=
  @Fills.splitA 8 8 15 2 1 1 0 6 7 60 52 (box_1715) (box_938.swap23)

private theorem box_1717 : Fills 16 29 2 4 0 11 215 :=
  @Fills.splitB 16 14 15 2 2 2 0 0 11 103 112 (box_1713) (box_1716)

private theorem box_1718 : Fills 8 9 2 1 1 5 37 :=
  check_sound (decodeTree 32 63 194272050849615902276496070263519282691487703562959084607241096816440805432067857000455750888444729332856848994313404285522362171647470304017375813739506322153781087598656631259687848317537005399654762383926973916651670873665699971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1719 : Fills 8 4 2 0 0 8 16 :=
  check_sound (decodeTree 16 63 9176794179074299776772181135460464135416293044360623593607205792826826456312156956983215552271650991390786).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1720 : Fills 8 5 2 1 1 7 12 :=
  check_sound (decodeTree 8 63 17874474947673796577034773042334491587596918899367200740374657593840519672553430069746433992736499746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1721 : Fills 8 9 2 1 1 7 28 :=
  @Fills.splitB 8 4 5 2 0 1 0 1 7 16 12 (box_1719) (box_1720)

private theorem box_1722 : Fills 16 9 2 2 0 12 65 :=
  @Fills.splitA 8 8 9 2 1 1 0 5 7 37 28 (box_1718) (box_1721)

private theorem box_1723 : Fills 4 9 3 0 3 5 17 :=
  check_sound (decodeTree 16 63 105338121991245666475114470738462207419002300341126756925769777170).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1724 : Fills 4 9 4 0 1 8 17 :=
  check_sound (decodeTree 16 63 21552091902905733363046379719169428940164652512463202240669386124845193217918064248247446124898161894950160108146038408524792527496466835183365656829778781109447389923066369569757586870952111534704133433588279935043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1725 : Fills 4 9 7 0 4 13 17 :=
  @Fills.splitC 4 9 3 4 0 0 3 1 5 8 17 (box_1723) (box_1724)

private theorem box_1726 : Fills 4 4 8 0 0 16 8 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305457732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1727 : Fills 4 5 8 0 2 16 9 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798062095919401196432247201763756563973022575263038173165686422476881441483504065635074826261474977783093348003840115928934769130547591416453153272279803726509694975976716898372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1728 : Fills 4 9 8 0 2 16 17 :=
  @Fills.splitB 4 4 5 8 0 0 0 2 16 8 9 (box_1726) (box_1727)

private theorem box_1729 : Fills 4 9 15 0 6 29 17 :=
  @Fills.splitC 4 9 7 8 0 0 4 2 13 16 17 (box_1725) (box_1728)

private theorem box_1730 : Fills 6 4 5 0 0 15 12 :=
  check_sound (decodeTree 16 63 4563833507962096943185586743874405247756530281077571579771201692823251976368470023224836976513580063749443713727641571782422139812707317031041827665310464647377048443431036274720869054780055602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1731 : Fills 6 5 5 1 1 14 12 :=
  check_sound (decodeTree 16 63 727049490527884429353905182171969647052989530233473213594240925988614514049944799899692787927538553703432040849174478194182042562134308).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1732 : Fills 6 9 5 1 1 14 24 :=
  @Fills.splitB 6 4 5 5 0 1 0 1 14 12 12 (box_1730) (box_1731)

private theorem box_1733 : Fills 12 9 5 2 0 28 48 :=
  @Fills.splitA 6 6 9 5 1 1 0 14 14 24 24 (box_1732) (box_1732)

private theorem box_1734 : Fills 6 9 10 2 2 28 23 :=
  @Fills.splitC 6 9 5 5 1 1 1 1 14 14 23 (box_1732) (box_1732)

private theorem box_1735 : Fills 12 9 10 4 0 56 46 :=
  @Fills.splitA 6 6 9 10 2 2 0 28 28 23 23 (box_1734) (box_1734)

private theorem box_1736 : Fills 12 9 15 6 0 84 44 :=
  @Fills.splitC 12 9 5 10 2 4 0 0 28 56 44 (box_1733) (box_1735)

private theorem box_1737 : Fills 16 9 15 6 0 113 61 :=
  @Fills.splitA 4 12 9 15 0 6 0 29 84 17 44 (box_1729) (box_1736)

private theorem box_1738 : Fills 16 9 17 8 0 125 59 :=
  @Fills.splitC 16 9 2 15 2 6 0 0 12 113 59 (box_1722) (box_1737)

private theorem box_1739 : Fills 16 9 19 10 0 137 57 :=
  @Fills.splitC 16 9 2 17 2 8 0 0 12 125 57 (box_1722) (box_1738)

private theorem box_1740 : Fills 16 9 21 12 0 149 55 :=
  @Fills.splitC 16 9 2 19 2 10 0 0 12 137 55 (box_1722) (box_1739)

private theorem box_1741 : Fills 16 9 23 14 0 161 53 :=
  @Fills.splitC 16 9 2 21 2 12 0 0 12 149 53 (box_1722) (box_1740)

private theorem box_1742 : Fills 16 9 25 16 0 173 51 :=
  @Fills.splitC 16 9 2 23 2 14 0 0 12 161 51 (box_1722) (box_1741)

private theorem box_1743 : Fills 16 9 27 18 0 185 49 :=
  @Fills.splitC 16 9 2 25 2 16 0 0 12 173 49 (box_1722) (box_1742)

private theorem box_1744 : Fills 4 4 7 2 0 11 6 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898313630537042671870310538427006431537125848120754711775360881844866259912615559706390941778881430684067282810428842012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1745 : Fills 8 4 7 2 0 23 14 :=
  @Fills.splitA 4 4 4 7 0 2 0 12 11 8 6 (box_817.swap23) (box_1744)

private theorem box_1746 : Fills 8 10 7 2 4 23 36 :=
  @Fills.splitB 8 4 6 7 2 0 0 4 23 14 22 (box_1745) (box_1045)

private theorem box_1747 : Fills 8 10 13 4 4 45 34 :=
  @Fills.splitC 8 10 6 7 2 2 0 4 22 23 34 (box_1314) (box_1746)

private theorem box_1748 : Fills 16 10 13 8 0 90 68 :=
  @Fills.splitA 8 8 10 13 4 4 0 45 45 34 34 (box_1747) (box_1747)

private theorem box_1749 : Fills 16 20 13 16 0 82 136 :=
  @Fills.splitB 16 10 10 13 8 8 0 0 82 68 68 (box_1748) (box_1748)

private theorem box_1750 : Fills 16 20 14 18 0 87 134 :=
  @Fills.splitB 16 10 10 14 9 9 0 0 87 67 67 (box_1496) (box_1496)

private theorem box_1751 : Fills 16 20 27 34 0 169 118 :=
  @Fills.splitC 16 20 13 14 16 18 0 0 82 87 118 (box_1749) (box_1750)

private theorem box_1752 : Fills 16 29 27 52 0 151 167 :=
  @Fills.splitB 16 9 20 27 18 34 0 0 151 49 118 (box_1743) (box_1751)

private theorem box_1753 : Fills 16 29 29 56 0 162 163 :=
  @Fills.splitC 16 29 2 27 4 52 0 0 11 151 163 (box_1717) (box_1752)

private theorem box_1754 : Fills 16 31 29 58 0 160 177 :=
  @Fills.splitB 16 2 29 29 2 56 0 0 160 14 163 (box_1710) (box_1753)

private theorem box_1755 : Fills 16 31 32 63 0 178 172 :=
  @Fills.splitC 16 31 3 29 5 58 0 0 18 160 172 (box_1643) (box_1754)

private theorem box_1756 : Fills 16 31 35 68 0 196 167 :=
  @Fills.splitC 16 31 3 32 5 63 0 0 18 178 167 (box_1643) (box_1755)

private theorem box_1757 : Fills 16 31 38 73 0 214 162 :=
  @Fills.splitC 16 31 3 35 5 68 0 0 18 196 162 (box_1643) (box_1756)

private theorem box_1758 : Fills 16 31 41 78 0 232 157 :=
  @Fills.splitC 16 31 3 38 5 73 0 0 18 214 157 (box_1643) (box_1757)

private theorem box_1759 : Fills 16 31 44 83 0 250 152 :=
  @Fills.splitC 16 31 3 41 5 78 0 0 18 232 152 (box_1643) (box_1758)

private theorem box_1760 : Fills 16 31 47 88 0 268 147 :=
  @Fills.splitC 16 31 3 44 5 83 0 0 18 250 147 (box_1643) (box_1759)

private theorem box_1761 : Fills 16 31 50 93 0 286 142 :=
  @Fills.splitC 16 31 3 47 5 88 0 0 18 268 142 (box_1643) (box_1760)

private theorem box_1762 : Fills 16 62 50 186 0 193 284 :=
  @Fills.splitB 16 31 31 50 93 93 0 0 193 142 142 (box_1761) (box_1761)

private theorem box_1763 : Fills 16 62 99 370 0 380 100 :=
  @Fills.splitC 16 62 49 50 184 186 0 0 187 193 100 (box_1703) (box_1762)

private theorem box_1764 : Fills 16 8 2 0 0 16 64 :=
  @Fills.splitA 8 8 8 2 0 0 0 8 8 32 32 (box_959) (box_959)

private theorem box_1765 : Fills 16 8 2 1 0 15 56 :=
  @Fills.splitA 8 8 8 2 0 1 0 8 7 28 28 (box_834) (box_1707.swap23)

private theorem box_1766 : Fills 16 16 2 1 0 15 120 :=
  @Fills.splitB 16 8 8 2 0 1 0 0 15 64 56 (box_1764) (box_1765)

private theorem box_1767 : Fills 16 16 16 16 0 105 105 :=
  @Fills.splitC 16 16 2 14 1 15 0 0 15 90 105 (box_1766) (box_1693)

private theorem box_1768 : Fills 16 32 16 32 0 89 210 :=
  @Fills.splitB 16 16 16 16 16 16 0 0 89 105 105 (box_1767) (box_1767)

private theorem box_1769 : Fills 14 6 6 2 0 38 38 :=
  @Fills.splitA 7 7 6 6 1 1 0 19 19 19 19 (box_1601) (box_1601)

private theorem box_1770 : Fills 7 3 6 1 1 19 8 :=
  check_sound (decodeTree 8 63 499285114756060685213858480900192645621339929670753594171380171179622089987638571195418).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1771 : Fills 7 9 6 2 2 18 27 :=
  @Fills.splitB 7 3 6 6 1 1 1 1 18 8 19 (box_1770) (box_1601)

private theorem box_1772 : Fills 14 9 6 4 0 36 54 :=
  @Fills.splitA 7 7 9 6 2 2 0 18 18 27 27 (box_1771) (box_1771)

private theorem box_1773 : Fills 14 15 6 6 0 34 92 :=
  @Fills.splitB 14 6 9 6 2 4 0 0 34 38 54 (box_1769) (box_1772)

private theorem box_1774 : Fills 6 3 4 1 0 11 7 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470618131362143938999235520082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1775 : Fills 6 4 4 1 0 11 10 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275106477688958367626005052350150226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1776 : Fills 6 7 4 2 0 10 17 :=
  @Fills.splitB 6 3 4 4 1 1 0 0 10 7 10 (box_1774) (box_1775)

private theorem box_1777 : Fills 6 3 5 0 0 15 9 :=
  check_sound (decodeTree 16 63 2583038226081302005711134378302482158499563716276873024466005352220626041160861738246602755693062670121498593671537467442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1778 : Fills 6 4 5 1 1 14 9 :=
  check_sound (decodeTree 8 63 1900922770468849334070691697491466181058103894595413454181958242518302273659628570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1779 : Fills 6 7 5 1 1 14 18 :=
  @Fills.splitB 6 3 4 5 0 1 0 1 14 9 9 (box_1777) (box_1778)

private theorem box_1780 : Fills 6 7 9 3 1 24 16 :=
  @Fills.splitC 6 7 4 5 2 1 0 1 10 14 16 (box_1776) (box_1779)

private theorem box_1781 : Fills 14 7 9 4 0 56 42 :=
  @Fills.splitA 6 8 7 9 3 1 0 24 32 16 26 (box_1780) (box_1527.swap23)

private theorem box_1782 : Fills 7 8 2 0 2 5 29 :=
  check_sound (decodeTree 32 63 5016628736625511930229186577079596369416965917594914312129075066894040616531763520118816154147091406009983420461458222421814553357688141638153348800622772562356822745409927953813246394723602526885828886659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1783 : Fills 7 2 7 0 0 21 8 :=
  check_sound (decodeTree 16 63 57603670666753677605415047290330125769995713597244791591766061613185612103744654038532092857825389210531457143964694420399839464089262335651519895699552534811705396).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1784 : Fills 7 4 7 0 1 21 15 :=
  @Fills.splitB 7 2 2 7 0 0 0 1 21 8 7 (box_1783) (box_1657)

private theorem box_1785 : Fills 7 8 7 0 3 21 29 :=
  @Fills.splitB 7 4 4 7 0 0 2 1 21 14 15 (box_1656) (box_1784)

private theorem box_1786 : Fills 7 8 9 0 5 26 29 :=
  @Fills.splitC 7 8 2 7 0 0 2 3 5 21 29 (box_1782) (box_1785)

private theorem box_1787 : Fills 7 4 4 4 0 10 5 :=
  check_sound (decodeTree 8 63 84407924247996673035729089403124712565536653285653793998439469546617086468686509926223052363017071793675941372512617244826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1788 : Fills 7 8 4 4 0 10 19 :=
  @Fills.splitB 7 4 4 4 0 4 0 0 10 14 5 (box_1655) (box_1787)

private theorem box_1789 : Fills 3 4 5 0 0 10 4 :=
  check_sound (decodeTree 8 63 863985335887875512141645830361695571744233214547275760204672982958100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1790 : Fills 7 4 5 0 0 20 12 :=
  @Fills.splitA 3 4 4 5 0 0 0 10 10 4 8 (box_1789) (box_1189.swap23)

private theorem box_1791 : Fills 7 8 5 1 0 19 22 :=
  @Fills.splitB 7 4 4 5 0 1 0 0 19 12 10 (box_1790) (box_1662)

private theorem box_1792 : Fills 7 8 9 5 0 29 18 :=
  @Fills.splitC 7 8 4 5 4 1 0 0 10 19 18 (box_1788) (box_1791)

private theorem box_1793 : Fills 14 8 9 5 0 55 47 :=
  @Fills.splitA 7 7 8 9 0 5 0 26 29 29 18 (box_1786) (box_1792)

private theorem box_1794 : Fills 14 15 9 9 0 51 89 :=
  @Fills.splitB 14 7 8 9 4 5 0 0 51 42 47 (box_1781) (box_1793)

private theorem box_1795 : Fills 14 15 15 15 0 85 83 :=
  @Fills.splitC 14 15 6 9 6 9 0 0 34 51 83 (box_1773) (box_1794)

private theorem box_1796 : Fills 16 15 15 15 0 98 98 :=
  @Fills.splitA 2 14 15 15 0 15 0 13 85 15 83 (box_1652) (box_1795)

private theorem box_1797 : Fills 16 15 17 16 0 113 97 :=
  @Fills.splitC 16 15 2 15 1 15 0 0 15 98 97 (box_1709.swap23) (box_1796)

private theorem box_1798 : Fills 8 5 2 0 1 8 16 :=
  check_sound (decodeTree 16 63 727049490527884267960815556887625580755445007603487624911516837974874202263186080317856289490497004564116239138625978610769859979001922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1799 : Fills 8 9 2 0 1 8 32 :=
  @Fills.splitB 8 4 5 2 0 0 0 1 8 16 16 (box_1719) (box_1798)

private theorem box_1800 : Fills 8 5 2 1 0 7 16 :=
  check_sound (decodeTree 16 63 727060581206660751220253870544362153090258753351789128177817519893196660748417302820348449388121421122428628703469824225057175875633218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1801 : Fills 8 9 2 1 0 7 32 :=
  @Fills.splitB 8 4 5 2 0 1 0 0 7 16 16 (box_1719) (box_1800)

private theorem box_1802 : Fills 16 9 2 1 0 15 64 :=
  @Fills.splitA 8 8 9 2 0 1 0 8 7 32 32 (box_1799) (box_1801)

private theorem box_1803 : Fills 16 17 2 1 0 15 128 :=
  @Fills.splitB 16 8 9 2 0 1 0 0 15 64 64 (box_1764) (box_1802)

private theorem box_1804 : Fills 16 17 17 17 0 112 112 :=
  @Fills.splitC 16 17 2 15 1 16 0 0 15 97 112 (box_1803) (box_1797.swap23)

private theorem box_1805 : Fills 16 32 17 33 0 96 209 :=
  @Fills.splitB 16 15 17 17 16 17 0 0 96 97 112 (box_1797) (box_1804)

private theorem box_1806 : Fills 16 32 33 65 0 185 177 :=
  @Fills.splitC 16 32 16 17 32 33 0 0 89 96 177 (box_1768) (box_1805)

private theorem box_1807 : Fills 16 32 49 97 0 274 145 :=
  @Fills.splitC 16 32 16 33 32 65 0 0 89 185 145 (box_1768) (box_1806)

private theorem box_1808 : Fills 16 63 49 189 0 182 288 :=
  @Fills.splitB 16 31 32 49 92 97 0 0 182 143 145 (box_1702) (box_1807)

private theorem box_1809 : Fills 16 32 34 66 0 192 176 :=
  @Fills.splitC 16 32 17 17 33 33 0 0 96 96 176 (box_1805) (box_1805)

private theorem box_1810 : Fills 16 32 50 98 0 281 144 :=
  @Fills.splitC 16 32 16 34 32 66 0 0 89 192 144 (box_1768) (box_1809)

private theorem box_1811 : Fills 16 63 50 191 0 188 286 :=
  @Fills.splitB 16 31 32 50 93 98 0 0 188 142 144 (box_1761) (box_1810)

private theorem box_1812 : Fills 16 63 99 380 0 370 97 :=
  @Fills.splitC 16 63 49 50 189 191 0 0 182 188 97 (box_1808) (box_1811)

private theorem box_1813 : Fills 16 125 99 750 0 0 197 :=
  @Fills.splitB 16 62 63 99 370 380 0 0 0 100 97 (box_1763) (box_1812)

private theorem box_1814 : Fills 16 125 125 947 0 0 0 :=
  @Fills.splitC 16 125 26 99 197 750 0 0 0 0 0 (box_1633) (box_1813)

private theorem finiteCases : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro m hm
  change m ∈ ([17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 33, 34, 124, 125] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_51)
  · exact fills_iff_spans.mp (box_63)
  · exact fills_iff_spans.mp (box_103)
  · exact fills_iff_spans.mp (box_160)
  · exact fills_iff_spans.mp (box_218)
  · exact fills_iff_spans.mp (box_233)
  · exact fills_iff_spans.mp (box_318)
  · exact fills_iff_spans.mp (box_394)
  · exact fills_iff_spans.mp (box_412)
  · exact fills_iff_spans.mp (box_452)
  · exact fills_iff_spans.mp (box_553)
  · exact fills_iff_spans.mp (box_629)
  · exact fills_iff_spans.mp (box_749)
  · exact fills_iff_spans.mp (box_789)
  · exact fills_iff_spans.mp (box_1475)
  · exact fills_iff_spans.mp (box_1814)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1.finiteCases
