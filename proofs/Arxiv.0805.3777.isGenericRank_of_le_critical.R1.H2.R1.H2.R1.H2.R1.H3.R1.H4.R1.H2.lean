import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Finite tangent-span certificates for the sixteen-slice family. -/

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2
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
private theorem box_1 : Fills 8 4 4 0 2 12 16 :=
  check_sound (decodeTree 16 63 57603670666750199628090029050003055795198045841360258102816887886466926961196733856070808904850411671533648364894928820792497354205940422680328944046102331099996226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 8 4 4 2 2 10 11 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677721804079931548226162078768364385831520011964508850801575326954628199397159272321638169605770284831696503506073688298798807586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 8 8 4 2 4 10 27 :=
  @Fills.splitB 8 4 4 4 0 2 2 2 10 16 11 (box_1) (box_2)

private theorem box_4 : Fills 8 4 4 2 1 13 10 :=
  check_sound (decodeTree 8 63 27391835153596984670140843883659941137850153466823622377193551211045586882485063378334365745504921396208142715277317472064886890830732999115989965234371618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_5 : Fills 8 8 4 4 2 11 20 :=
  @Fills.splitB 8 4 4 4 2 2 1 1 11 10 10 (box_4) (box_4)

private theorem box_6 : Fills 16 8 4 6 0 21 47 :=
  @Fills.splitA 8 8 8 4 2 4 0 10 11 27 20 (box_3) (box_5)

private theorem box_7 : Fills 4 5 4 0 3 4 12 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259276416456141825751232064930496274451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_8 : Fills 4 5 4 1 2 9 4 :=
  check_sound (decodeTree 8 63 17874474947673796577034773056469261490457732340143270601722993266635460076751076114516382598889611795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_9 : Fills 8 5 4 1 2 13 16 :=
  @Fills.splitA 4 4 5 4 0 1 2 4 9 12 4 (box_7) (box_8)

private theorem box_10 : Fills 4 5 4 2 2 6 5 :=
  check_sound (decodeTree 8 63 260107844186873940882470732276899804791516201761293747078901342695906631079205235247952403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_11 : Fills 4 5 4 1 3 5 8 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992252217963176960072053314372125203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_12 : Fills 8 5 4 3 1 11 13 :=
  @Fills.splitA 4 4 5 4 2 1 1 6 5 5 8 (box_10) (box_11)

private theorem box_13 : Fills 8 10 4 4 3 10 29 :=
  @Fills.splitB 8 5 5 4 1 3 2 1 10 16 13 (box_9) (box_12)

private theorem box_14 : Fills 8 4 4 0 2 13 15 :=
  check_sound (decodeTree 16 63 4563832981003720908994339609052330991760051682882022311939022955791423726261204879785676095000836622392017962689475726223961456484120166178232478849153015393965973598379662765740357793356472386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_15 : Fills 4 6 4 2 3 4 9 :=
  check_sound (decodeTree 8 63 84409821390736047502393855939321809540496527214523622174254907304581477995360851015542663925999862123551431518476418303067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_16 : Fills 4 6 4 1 4 6 8 :=
  check_sound (decodeTree 8 63 9645468986943556418257211617156737827407583147750852239752386163053520950315166187225212070789178508577061085779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_17 : Fills 8 6 4 3 2 10 17 :=
  @Fills.splitA 4 4 6 4 2 1 2 4 6 9 8 (box_15) (box_16)

private theorem box_18 : Fills 8 10 4 3 4 10 32 :=
  @Fills.splitB 8 4 6 4 0 3 2 2 10 15 17 (box_14) (box_17)

private theorem box_19 : Fills 16 10 4 7 0 20 61 :=
  @Fills.splitA 8 8 10 4 4 3 0 10 10 29 32 (box_13) (box_18)

private theorem box_20 : Fills 16 18 4 13 0 14 108 :=
  @Fills.splitB 16 8 10 4 6 7 0 0 14 47 61 (box_6) (box_19)

private theorem box_21 : Fills 8 4 4 2 1 12 11 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501679154747405112965129765658997996015856403505749797366361756364398625792424882160137916186040878881286257698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_22 : Fills 8 5 4 2 2 12 14 :=
  check_sound (decodeTree 8 63 215101148117288674260071566468248850393695630509948689685602485468114854105922796000701113749705001396089660139407560507646854030308334014718334736534207586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_23 : Fills 8 9 4 4 3 10 25 :=
  @Fills.splitB 8 4 5 4 2 2 1 2 10 11 14 (box_21) (box_22)

private theorem box_24 : Fills 8 4 4 1 2 12 13 :=
  check_sound (decodeTree 8 63 27391835153597079937845911947328026324410581322946346630355872063083267251925365194072133072496895581758587205015451010720185578853148234444563422783339554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_25 : Fills 4 5 4 1 3 6 7 :=
  check_sound (decodeTree 8 63 113381944063430239737340055450777702615034006202666255731286438608173146707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_26 : Fills 8 5 4 2 2 11 15 :=
  @Fills.splitA 4 4 5 4 1 1 2 6 5 7 8 (box_25) (box_11)

private theorem box_27 : Fills 8 9 4 3 4 10 28 :=
  @Fills.splitB 8 4 5 4 1 2 2 2 10 13 15 (box_24) (box_26)

private theorem box_28 : Fills 16 9 4 7 0 20 53 :=
  @Fills.splitA 8 8 9 4 4 3 0 10 10 25 28 (box_23) (box_27)

private theorem box_29 : Fills 16 19 4 14 0 13 114 :=
  @Fills.splitB 16 9 10 4 7 7 0 0 13 53 61 (box_28) (box_19)

private theorem box_30 : Fills 16 37 4 27 0 0 222 :=
  @Fills.splitB 16 18 19 4 13 14 0 0 0 108 114 (box_20) (box_29)

private theorem box_31 : Fills 8 8 8 4 8 20 25 :=
  @Fills.splitC 8 8 4 4 2 2 4 4 10 10 25 (box_3) (box_3)

private theorem box_32 : Fills 8 4 4 0 1 16 14 :=
  check_sound (decodeTree 16 63 4563832981003446368059492951039850297774238057566685493279557205099146605881151820331862649930087285808108492435183369074295631784847130509968340420570154131115836051720961243958720063092523074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_33 : Fills 8 4 4 2 1 14 9 :=
  check_sound (decodeTree 8 63 27391835153596984670140843883659941137850153466823622377193551211045586882247921054130200578012160618496226596495787254266839235666561482292233754915794466).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_34 : Fills 8 8 4 2 2 14 23 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 14 14 9 (box_32) (box_33)

private theorem box_35 : Fills 8 4 4 4 1 9 7 :=
  check_sound (decodeTree 8 63 1882359611391448365256492497915385220607739398574652460805636559676150608608312201676219075852837498922887202515069445388916864022199946441250011032672190616849500322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_36 : Fills 8 8 4 6 2 7 19 :=
  @Fills.splitB 8 4 4 4 2 4 1 1 7 12 7 (box_21.swap23) (box_35)

private theorem box_37 : Fills 8 8 8 8 4 21 17 :=
  @Fills.splitC 8 8 4 4 2 6 2 2 14 7 17 (box_34) (box_36)

private theorem box_38 : Fills 16 8 8 12 0 41 42 :=
  @Fills.splitA 8 8 8 8 4 8 0 20 21 25 17 (box_31) (box_37)

private theorem box_39 : Fills 8 8 4 4 2 10 22 :=
  @Fills.splitB 8 4 4 4 2 2 1 1 10 11 11 (box_21) (box_21)

private theorem box_40 : Fills 8 4 4 1 1 14 13 :=
  check_sound (decodeTree 8 63 398603663104543810737172510088006438692862436192525306475120372537359773887946568610924066349371945520215353536625790369950397974722294112157218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_41 : Fills 8 8 4 3 2 12 23 :=
  @Fills.splitB 8 4 4 4 2 1 1 1 12 10 13 (box_4) (box_40)

private theorem box_42 : Fills 8 8 8 7 4 22 19 :=
  @Fills.splitC 8 8 4 4 4 3 2 2 10 12 19 (box_39) (box_41)

private theorem box_43 : Fills 8 4 4 0 2 14 14 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272593573222053459409998455828133775649180324233422318862625273693928108134751079155060086748071352877977334303995162001324736034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_44 : Fills 8 8 4 0 4 14 28 :=
  @Fills.splitB 8 4 4 4 0 0 2 2 14 14 14 (box_43) (box_43)

private theorem box_45 : Fills 8 8 4 4 3 8 24 :=
  @Fills.splitB 8 4 4 4 2 2 2 1 8 11 13 (box_2) (box_4.swap23)

private theorem box_46 : Fills 8 8 8 4 7 22 24 :=
  @Fills.splitC 8 8 4 4 0 4 4 3 14 8 24 (box_44) (box_45)

private theorem box_47 : Fills 16 8 8 11 0 44 43 :=
  @Fills.splitA 8 8 8 8 7 4 0 22 22 19 24 (box_42) (box_46)

private theorem box_48 : Fills 16 8 16 23 0 85 31 :=
  @Fills.splitC 16 8 8 8 12 11 0 0 41 44 31 (box_38) (box_47)

private theorem box_49 : Fills 8 4 8 2 3 25 12 :=
  @Fills.splitC 8 4 4 4 0 2 2 1 14 11 12 (box_43) (box_21.swap23)

private theorem box_50 : Fills 4 6 4 1 3 6 9 :=
  check_sound (decodeTree 8 63 9647817530768722838954426605115771002142920988926320945840482158292150687509905085179569484437034091503480873555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_51 : Fills 8 6 4 2 2 12 18 :=
  @Fills.splitA 4 4 6 4 1 1 2 6 6 9 9 (box_50) (box_50)

private theorem box_52 : Fills 8 6 8 5 4 22 15 :=
  @Fills.splitC 8 6 4 4 2 3 2 2 12 10 15 (box_51) (box_17)

private theorem box_53 : Fills 8 10 8 7 7 20 27 :=
  @Fills.splitB 8 4 6 8 2 5 3 4 20 12 15 (box_49) (box_52)

private theorem box_54 : Fills 16 10 8 14 0 40 54 :=
  @Fills.splitA 8 8 10 8 7 7 0 20 20 27 27 (box_53) (box_53)

private theorem box_55 : Fills 16 10 16 28 0 80 40 :=
  @Fills.splitC 16 10 8 8 14 14 0 0 40 40 40 (box_54) (box_54)

private theorem box_56 : Fills 16 18 16 51 0 57 71 :=
  @Fills.splitB 16 8 10 16 23 28 0 0 57 31 40 (box_48) (box_55)

private theorem box_57 : Fills 8 2 8 2 2 24 4 :=
  check_sound (decodeTree 16 63 286475268729777614420819304069079929892902215924631005008050099406222848747088550417789149704457854483449545914989407563369263378987910105522571657415854373895227264170567773663847619693908292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_58 : Fills 16 2 8 4 0 48 8 :=
  @Fills.splitA 8 8 2 8 2 2 0 24 24 4 4 (box_57) (box_57)

private theorem box_59 : Fills 8 2 4 1 1 12 5 :=
  check_sound (decodeTree 8 63 55078354868847864092481958061748678240543327210438023113120980548642).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_60 : Fills 8 2 5 1 1 17 5 :=
  check_sound (decodeTree 8 63 17908650870873527107673561488307792977391727689382777270697273619480664735054618452785845293646760994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_61 : Fills 8 2 9 2 2 29 4 :=
  @Fills.splitC 8 2 4 5 1 1 1 1 12 17 4 (box_59) (box_60)

private theorem box_62 : Fills 16 2 9 4 0 58 8 :=
  @Fills.splitA 8 8 2 9 2 2 0 29 29 4 4 (box_61) (box_61)

private theorem box_63 : Fills 16 2 17 8 0 106 4 :=
  @Fills.splitC 16 2 8 9 4 4 0 0 48 58 4 (box_58) (box_62)

private theorem box_64 : Fills 8 8 8 8 4 20 18 :=
  @Fills.splitC 8 8 4 4 4 4 2 2 10 10 18 (box_39) (box_39)

private theorem box_65 : Fills 16 8 8 12 0 40 43 :=
  @Fills.splitA 8 8 8 8 4 8 0 20 20 25 18 (box_31) (box_64)

private theorem box_66 : Fills 16 16 8 24 0 28 86 :=
  @Fills.splitB 16 8 8 8 12 12 0 0 28 43 43 (box_65) (box_65)

private theorem box_67 : Fills 4 7 4 1 1 5 15 :=
  check_sound (decodeTree 8 63 9239293225055608872280076089578828680392289867123947232482727896151317149005738679729455556493327356507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_68 : Fills 4 7 4 1 1 9 8 :=
  check_sound (decodeTree 8 63 7791547797833205419548999944148642995107949043950176387710370519501378246491997843547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_69 : Fills 8 7 4 2 0 14 23 :=
  @Fills.splitA 4 4 7 4 1 1 0 5 9 15 8 (box_67) (box_68)

private theorem box_70 : Fills 3 7 5 1 4 5 9 :=
  check_sound (decodeTree 8 63 105522850869622396258534261947020067078612005757026051335264023643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_71 : Fills 5 2 5 1 0 10 4 :=
  check_sound (decodeTree 8 63 85095255775997291571658108486627708948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_72 : Fills 5 5 5 0 4 11 10 :=
  check_sound (decodeTree 8 63 173715015953529190631009982771095021179575036193283077122673989655993617264458677494548387101718694170842962709766093507324920852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_73 : Fills 5 7 5 1 4 10 14 :=
  @Fills.splitB 5 2 5 5 1 0 0 4 10 4 10 (box_71) (box_72)

private theorem box_74 : Fills 8 7 5 2 3 15 23 :=
  @Fills.splitA 3 5 7 5 1 1 3 5 10 9 14 (box_70) (box_73)

private theorem box_75 : Fills 8 7 9 4 3 29 21 :=
  @Fills.splitC 8 7 4 5 2 2 0 3 14 15 21 (box_69) (box_74)

private theorem box_76 : Fills 4 7 4 2 4 6 7 :=
  check_sound (decodeTree 8 63 398605152357339491711725087051751193682518399567821347485886365505650320412609617617079572946073106484911051858402762362709685550632053508817947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_77 : Fills 4 7 4 1 5 5 11 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042014911302676391624799027969246362317138720691194767795633052118387190984527875539104287154821562954747998782555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_78 : Fills 8 7 4 3 3 11 18 :=
  @Fills.splitA 4 4 7 4 2 1 3 6 5 7 11 (box_76) (box_77)

private theorem box_79 : Fills 4 3 5 1 2 9 3 :=
  check_sound (decodeTree 8 63 210515179295604705753348493554446377135561466481614466365080084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_80 : Fills 4 4 5 1 2 9 5 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744872709344935264080565519938386733416980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_81 : Fills 4 7 5 2 4 8 8 :=
  @Fills.splitB 4 3 4 5 1 1 2 2 8 3 5 (box_79) (box_80)

private theorem box_82 : Fills 4 7 5 1 5 8 10 :=
  check_sound (decodeTree 8 63 958272244418910556867613344009203226818543146927844510405475461291352287007812503239710353285123391004072667067626594786612998366180687401616033858366485851970076291155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 8 7 5 3 3 16 18 :=
  @Fills.splitA 4 4 7 5 2 1 3 8 8 8 10 (box_81) (box_82)

private theorem box_84 : Fills 8 7 9 6 6 27 15 :=
  @Fills.splitC 8 7 4 5 3 3 3 3 11 16 15 (box_78) (box_83)

private theorem box_85 : Fills 8 14 9 10 9 23 36 :=
  @Fills.splitB 8 7 7 9 4 6 3 6 23 21 15 (box_75) (box_84)

private theorem box_86 : Fills 4 7 4 2 1 6 10 :=
  check_sound (decodeTree 8 63 84407608886450191791890875028249104980264558905496241182617346992482897579316806636087955858399892303482275995895024214043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_87 : Fills 4 7 4 1 2 5 14 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919971053277710771643169017188255590379819414736134006209824079377229290168849443290853560923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_88 : Fills 8 7 4 3 0 11 24 :=
  @Fills.splitA 4 4 7 4 2 1 0 6 5 10 14 (box_86) (box_87)

private theorem box_89 : Fills 3 7 5 0 5 5 11 :=
  check_sound (decodeTree 8 63 2353237105294230357565095726643883322776453835327315277533311717487393534290201611087582693031329032806490139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_90 : Fills 5 3 5 0 2 10 7 :=
  check_sound (decodeTree 8 63 1649528194906504962365565651724554420196047206551131296667545611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_91 : Fills 5 4 5 0 3 10 9 :=
  check_sound (decodeTree 8 63 8976887150965783471617422262233886602553677430927924714569913456469479866038801766066558958321219027987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_92 : Fills 5 7 5 0 5 10 16 :=
  @Fills.splitB 5 3 4 5 0 0 2 3 10 7 9 (box_90) (box_91)

private theorem box_93 : Fills 8 7 5 0 5 15 27 :=
  @Fills.splitA 3 5 7 5 0 0 5 5 10 11 16 (box_89) (box_92)

private theorem box_94 : Fills 8 7 9 3 5 26 24 :=
  @Fills.splitC 8 7 4 5 3 0 0 5 11 15 24 (box_88) (box_93)

private theorem box_95 : Fills 4 7 4 2 2 6 9 :=
  check_sound (decodeTree 8 63 68183923459795167810412572643652783161727140637279303871506706160573609988139393651798826144283).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_96 : Fills 4 7 4 1 3 5 13 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562373296312713169714903633677729870358517756945716306606293668443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_97 : Fills 8 7 4 3 1 11 22 :=
  @Fills.splitA 4 4 7 4 2 1 1 6 5 9 13 (box_95) (box_96)

private theorem box_98 : Fills 4 3 5 1 1 7 5 :=
  check_sound (decodeTree 8 63 210113443246432251029655456320664743845752906765642442583130132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_99 : Fills 4 4 5 1 4 7 5 :=
  check_sound (decodeTree 8 63 140394691458467564404209304189224917159521281162499056150573193330483623611036736863198980453882770452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_100 : Fills 4 7 5 2 5 6 10 :=
  @Fills.splitB 4 3 4 5 1 1 1 4 6 5 5 (box_98) (box_99)

private theorem box_101 : Fills 4 7 5 1 6 6 12 :=
  check_sound (decodeTree 8 63 215154238621343836790658369958657938921609903232799901134562394080602585510401343557895755467458037629627336181456922718103993572447759797914978953468724827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_102 : Fills 8 7 5 3 4 12 22 :=
  @Fills.splitA 4 4 7 5 2 1 4 6 6 10 12 (box_100) (box_101)

private theorem box_103 : Fills 8 7 9 6 5 23 19 :=
  @Fills.splitC 8 7 4 5 3 3 1 4 11 12 19 (box_97) (box_102)

private theorem box_104 : Fills 8 14 9 9 10 20 43 :=
  @Fills.splitB 8 7 7 9 3 6 5 5 20 24 19 (box_94) (box_103)

private theorem box_105 : Fills 16 14 9 19 0 43 79 :=
  @Fills.splitA 8 8 14 9 10 9 0 23 20 36 43 (box_85) (box_104)

private theorem box_106 : Fills 16 16 9 23 0 39 87 :=
  @Fills.splitB 16 2 14 9 4 19 0 0 39 8 79 (box_62) (box_105)

private theorem box_107 : Fills 16 16 17 47 0 67 63 :=
  @Fills.splitC 16 16 8 9 24 23 0 0 28 39 63 (box_66) (box_106)

private theorem box_108 : Fills 16 18 17 55 0 59 67 :=
  @Fills.splitB 16 2 16 17 8 47 0 0 59 4 63 (box_63) (box_107)

private theorem box_109 : Fills 16 18 33 106 0 116 16 :=
  @Fills.splitC 16 18 16 17 51 55 0 0 57 59 16 (box_56) (box_108)

private theorem box_110 : Fills 4 6 3 1 1 4 11 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593753178085615812566485381203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_111 : Fills 4 6 4 1 4 4 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338884690479095970260511707367507374675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 4 6 7 2 5 8 10 :=
  @Fills.splitC 4 6 3 4 1 1 1 4 4 4 10 (box_110) (box_111)

private theorem box_113 : Fills 4 6 3 0 3 5 10 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292911227580896051369738724878918675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_114 : Fills 4 6 7 1 6 11 9 :=
  @Fills.splitC 4 6 3 4 0 1 3 3 5 6 9 (box_113) (box_50)

private theorem box_115 : Fills 8 6 7 3 4 19 19 :=
  @Fills.splitA 4 4 6 7 2 1 4 8 11 10 9 (box_112) (box_114)

private theorem box_116 : Fills 4 6 4 1 2 6 10 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717582259924782066424177812451288070894189628096838163396823106593363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_117 : Fills 8 6 4 2 1 12 20 :=
  @Fills.splitA 4 4 6 4 1 1 1 6 6 10 10 (box_116) (box_116)

private theorem box_118 : Fills 4 6 4 0 5 4 13 :=
  check_sound (decodeTree 8 63 2043011646719202136134768025309175855612412770438642876701734640382427283135063727884891163).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_119 : Fills 8 6 4 1 4 10 21 :=
  @Fills.splitA 4 4 6 4 0 1 4 4 6 13 8 (box_118) (box_16)

private theorem box_120 : Fills 8 6 8 3 5 22 19 :=
  @Fills.splitC 8 6 4 4 2 1 1 4 12 10 19 (box_117) (box_119)

private theorem box_121 : Fills 8 6 15 6 9 41 16 :=
  @Fills.splitC 8 6 7 8 3 3 4 5 19 22 16 (box_115) (box_120)

private theorem box_122 : Fills 4 6 3 1 1 5 9 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423773560523036701952845001607127201570843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_123 : Fills 4 6 7 2 4 11 8 :=
  @Fills.splitC 4 6 3 4 1 1 1 3 5 6 8 (box_122) (box_50)

private theorem box_124 : Fills 8 6 7 4 2 22 16 :=
  @Fills.splitA 4 4 6 7 2 2 2 11 11 8 8 (box_123) (box_123)

private theorem box_125 : Fills 8 6 15 9 6 44 11 :=
  @Fills.splitC 8 6 7 8 4 5 2 4 22 22 11 (box_124) (box_52)

private theorem box_126 : Fills 16 6 15 15 0 85 27 :=
  @Fills.splitA 8 8 6 15 6 9 0 41 44 16 11 (box_121) (box_125)

private theorem box_127 : Fills 4 6 3 1 4 2 11 :=
  check_sound (decodeTree 8 63 6295494683995942653715500067708711355288102697755480774171).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_128 : Fills 4 6 7 2 8 6 10 :=
  @Fills.splitC 4 6 3 4 1 1 4 4 2 4 10 (box_127) (box_111)

private theorem box_129 : Fills 4 6 3 1 4 4 7 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378368625751151668202790446789370899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_130 : Fills 4 6 4 2 3 6 6 :=
  check_sound (decodeTree 8 63 84409821390735749347173510347373712663809264504179666869895048172169159587926717482700913587049375315494519308776502871067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_131 : Fills 4 6 7 3 7 10 5 :=
  @Fills.splitC 4 6 3 4 1 2 4 3 4 6 5 (box_129) (box_130)

private theorem box_132 : Fills 8 6 7 5 5 16 15 :=
  @Fills.splitA 4 4 6 7 2 3 5 6 10 10 5 (box_128) (box_131)

private theorem box_133 : Fills 3 7 7 1 9 6 9 :=
  check_sound (decodeTree 8 63 1520552402467745280890771720364300798849211617652432112841830772327081324166698605674811618287922074100174038874741630760837710365066115100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_134 : Fills 5 7 3 1 3 5 14 :=
  check_sound (decodeTree 16 63 11134014300840794656736198002735674378070791933951812623875054356319538523438345782364735976119588102278080026475777547818530046003).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_135 : Fills 5 7 4 3 3 5 12 :=
  check_sound (decodeTree 8 63 5800447091933232149534886017387441966768981699660633223543952871986770426505079179154475879842569474999472597771476643517648897401435).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_136 : Fills 5 7 7 4 6 10 11 :=
  @Fills.splitC 5 7 3 4 1 3 3 3 5 5 11 (box_134) (box_135)

private theorem box_137 : Fills 8 7 7 5 5 16 20 :=
  @Fills.splitA 3 5 7 7 1 4 5 6 10 9 11 (box_133) (box_136)

private theorem box_138 : Fills 8 13 7 10 10 11 35 :=
  @Fills.splitB 8 6 7 7 5 5 5 5 11 15 20 (box_132) (box_137)

private theorem box_139 : Fills 4 6 4 0 2 6 13 :=
  check_sound (decodeTree 8 63 140394222846497558394357501977314072975328997609742276744153513189007567095009111778015110450354209299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_140 : Fills 4 6 4 1 1 8 8 :=
  check_sound (decodeTree 8 63 2042507505915187787367476523131814676907231874006423262161867446413729502889334790855204947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_141 : Fills 8 6 4 1 1 14 21 :=
  @Fills.splitA 4 4 6 4 0 1 1 6 8 13 8 (box_139) (box_140)

private theorem box_142 : Fills 8 6 8 2 5 24 20 :=
  @Fills.splitC 8 6 4 4 1 1 1 4 14 10 20 (box_141) (box_119)

private theorem box_143 : Fills 4 7 4 2 5 2 13 :=
  check_sound (decodeTree 8 63 5811518450698139429953611790095742613994434485472285074489585177002262585941894859168632211450885321740413778128658511201329943835675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_144 : Fills 4 7 4 2 5 6 6 :=
  check_sound (decodeTree 8 63 398605152357339491711725084214787658592016730957518827775447010242565652790833471048400189009380845455829282596788396339425276832669490802738203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_145 : Fills 8 7 4 4 3 8 19 :=
  @Fills.splitA 4 4 7 4 2 2 3 2 6 13 6 (box_143) (box_144)

private theorem box_146 : Fills 4 7 4 2 3 6 8 :=
  check_sound (decodeTree 8 63 321990677825915043013492925274371004354616749899497200006254079996555658221002616746312373832996220884371024141210139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_147 : Fills 4 7 4 1 4 5 12 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590484387002806029991503556157802620967810526481750836315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_148 : Fills 8 7 4 3 2 11 20 :=
  @Fills.splitA 4 4 7 4 2 1 2 6 5 8 12 (box_146) (box_147)

private theorem box_149 : Fills 8 7 8 7 5 19 16 :=
  @Fills.splitC 8 7 4 4 4 3 3 2 8 11 16 (box_145) (box_148)

private theorem box_150 : Fills 8 13 8 9 10 17 36 :=
  @Fills.splitB 8 6 7 8 2 7 5 5 17 20 16 (box_142) (box_149)

private theorem box_151 : Fills 8 13 15 19 20 28 26 :=
  @Fills.splitC 8 13 7 8 10 9 10 10 11 17 26 (box_138) (box_150)

private theorem box_152 : Fills 3 7 7 1 9 8 7 :=
  check_sound (decodeTree 8 63 762367101062634398568074384856330958334217508328463067145479181320467252422348214683586724304354161229851673839731549521202946240085702322196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_153 : Fills 5 7 3 1 2 7 11 :=
  check_sound (decodeTree 8 63 7791547797819098196096447200132690209822488857029008523594783785381592515343456751707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_154 : Fills 5 7 4 3 4 6 9 :=
  check_sound (decodeTree 8 63 5800447091933232149534886017387441966768981699644241954765685204737899331707382253890813335751174730162577365845533129597390284211291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_155 : Fills 5 7 7 4 6 13 8 :=
  @Fills.splitC 5 7 3 4 1 3 2 4 7 6 8 (box_153) (box_154)

private theorem box_156 : Fills 8 7 7 5 5 21 15 :=
  @Fills.splitA 3 5 7 7 1 4 5 8 13 7 8 (box_152) (box_155)

private theorem box_157 : Fills 8 13 7 9 7 17 31 :=
  @Fills.splitB 8 6 7 7 4 5 2 5 17 16 15 (box_124) (box_156)

private theorem box_158 : Fills 8 6 4 2 3 12 16 :=
  @Fills.splitA 4 4 6 4 1 1 3 6 6 8 8 (box_16) (box_16)

private theorem box_159 : Fills 4 6 4 2 4 4 8 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911852419108884918172875873694871892274730414106694729384439192611645627288554596136672947749979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_160 : Fills 4 6 4 1 5 6 7 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186593311850341213837595332444735668071674670996799453606521497071786356735642047571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_161 : Fills 8 6 4 3 3 10 15 :=
  @Fills.splitA 4 4 6 4 2 1 3 4 6 8 7 (box_159) (box_160)

private theorem box_162 : Fills 8 6 8 5 6 22 13 :=
  @Fills.splitC 8 6 4 4 2 3 3 3 12 10 13 (box_158) (box_161)

private theorem box_163 : Fills 4 7 4 2 3 5 10 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389028154011548823796057999855654590558869492332633484798497175949545008378611036200826240235414331062903323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_164 : Fills 8 7 4 4 1 11 18 :=
  @Fills.splitA 4 4 7 4 2 2 1 6 5 8 10 (box_146) (box_163)

private theorem box_165 : Fills 4 7 4 1 6 5 10 :=
  check_sound (decodeTree 8 63 45560530140144237376254268723322340737086817918921948862086999671916668575732782404342545032789185470972253708079622104777113062749787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_166 : Fills 8 7 4 2 5 10 20 :=
  @Fills.splitA 4 4 7 4 1 1 5 5 5 10 10 (box_165) (box_165)

private theorem box_167 : Fills 8 7 8 6 6 21 16 :=
  @Fills.splitC 8 7 4 4 4 2 1 5 11 10 16 (box_164) (box_166)

private theorem box_168 : Fills 8 13 8 11 12 16 29 :=
  @Fills.splitB 8 6 7 8 5 6 6 6 16 13 16 (box_162) (box_167)

private theorem box_169 : Fills 8 13 15 20 19 33 20 :=
  @Fills.splitC 8 13 7 8 9 11 7 12 17 16 20 (box_157) (box_168)

private theorem box_170 : Fills 16 13 15 39 0 61 46 :=
  @Fills.splitA 8 8 13 15 19 20 0 28 33 26 20 (box_151) (box_169)

private theorem box_171 : Fills 16 19 15 54 0 46 73 :=
  @Fills.splitB 16 6 13 15 15 39 0 0 46 27 46 (box_126) (box_170)

private theorem box_172 : Fills 16 9 18 27 0 95 35 :=
  @Fills.splitC 16 9 2 16 4 23 0 0 8 87 35 (box_62.swap23) (box_106.swap23)

private theorem box_173 : Fills 8 5 8 2 4 26 15 :=
  @Fills.splitC 8 5 4 4 1 1 2 2 13 13 15 (box_9) (box_9)

private theorem box_174 : Fills 8 5 4 2 1 14 13 :=
  @Fills.splitA 4 4 5 4 1 1 1 5 9 9 4 (box_80.swap23) (box_8)

private theorem box_175 : Fills 4 5 4 2 4 2 8 :=
  check_sound (decodeTree 8 63 17874474947451059753861343930051891329664383617977112686725209938999188573865595976354590595893314579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_176 : Fills 4 5 4 2 4 6 3 :=
  check_sound (decodeTree 8 63 17874474947673796577034773029963158565501900052852207799614876008357846088594380635806795025751876627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_177 : Fills 8 5 4 4 2 8 11 :=
  @Fills.splitA 4 4 5 4 2 2 2 2 6 8 3 (box_175) (box_176)

private theorem box_178 : Fills 8 5 8 6 3 22 9 :=
  @Fills.splitC 8 5 4 4 2 4 1 2 14 8 9 (box_174) (box_177)

private theorem box_179 : Fills 8 10 8 8 7 20 24 :=
  @Fills.splitB 8 5 5 8 2 6 4 3 20 15 9 (box_173) (box_178)

private theorem box_180 : Fills 4 6 4 1 2 8 7 :=
  check_sound (decodeTree 8 63 140360047035844129543070617614382904551189877195942086478701640927885086943563874827809531884445766227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_181 : Fills 8 6 4 2 1 14 17 :=
  @Fills.splitA 4 4 6 4 1 1 1 6 8 10 7 (box_116) (box_180)

private theorem box_182 : Fills 4 6 4 2 5 4 7 :=
  check_sound (decodeTree 8 63 1228292457877155155595301807036155614030046910072847196332801917299530541237232209300629269912861445621832893531).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_183 : Fills 4 6 4 1 6 4 9 :=
  check_sound (decodeTree 8 63 662992972196502950005513368571663137642603447526078334362496339966421833017298936433958925033803264384870359222396507530323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_184 : Fills 8 6 4 3 4 8 16 :=
  @Fills.splitA 4 4 6 4 2 1 4 4 4 7 9 (box_182) (box_183)

private theorem box_185 : Fills 8 6 8 5 5 22 14 :=
  @Fills.splitC 8 6 4 4 2 3 1 4 14 8 14 (box_181) (box_184)

private theorem box_186 : Fills 8 10 8 7 8 20 26 :=
  @Fills.splitB 8 4 6 8 2 5 3 5 20 12 14 (box_49) (box_185)

private theorem box_187 : Fills 16 10 8 15 0 40 50 :=
  @Fills.splitA 8 8 10 8 8 7 0 20 20 24 26 (box_179) (box_186)

private theorem box_188 : Fills 8 5 2 2 0 4 17 :=
  check_sound (decodeTree 16 63 45638186500752808070815468579929483815350850307191988762226305858446402551891627020557941792861870693350938079695965349549342428172610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_189 : Fills 8 5 3 0 1 11 19 :=
  check_sound (decodeTree 16 63 2349118617158897784665237468093340839338481723672405069176478200103012361858994900302518353057969627444359218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_190 : Fills 8 5 5 2 1 15 17 :=
  @Fills.splitC 8 5 2 3 2 0 0 1 4 11 17 (box_188) (box_189)

private theorem box_191 : Fills 3 5 5 3 4 4 2 :=
  check_sound (decodeTree 8 63 27662067011534939520521172251642977913896564043286130991843625178601044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_192 : Fills 5 5 5 0 7 10 8 :=
  check_sound (decodeTree 8 63 8976819801993445187808294677292492524645082257709278502339302112662028179716080777072184834566128285203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_193 : Fills 8 5 5 3 4 14 10 :=
  @Fills.splitA 3 5 5 5 3 0 4 4 10 2 8 (box_191) (box_192)

private theorem box_194 : Fills 8 10 5 5 5 12 27 :=
  @Fills.splitB 8 5 5 5 2 3 1 4 12 17 10 (box_190) (box_193)

private theorem box_195 : Fills 8 10 10 10 10 24 22 :=
  @Fills.splitC 8 10 5 5 5 5 5 5 12 12 22 (box_194) (box_194)

private theorem box_196 : Fills 4 4 6 1 5 10 4 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751227396729746654367273735231993731984038839834956419541375988599121639885630973012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_197 : Fills 8 4 6 2 4 17 10 :=
  @Fills.splitA 4 4 4 6 1 1 4 7 10 6 4 (box_160.swap23) (box_196)

private theorem box_198 : Fills 4 6 6 2 5 8 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263344150859769168183342783337992918649013302256067134498031181027430298244993628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_199 : Fills 4 6 6 2 5 7 9 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534833859072232786387183042050415254769385327098662915952876071749545271349220401286562132737758804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_200 : Fills 8 6 6 4 3 15 17 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 7 8 9 (box_198) (box_199)

private theorem box_201 : Fills 8 10 6 6 7 13 27 :=
  @Fills.splitB 8 4 6 6 2 4 4 3 13 10 17 (box_197) (box_200)

private theorem box_202 : Fills 8 10 10 10 10 23 23 :=
  @Fills.splitC 8 10 4 6 4 6 3 7 10 13 23 (box_13) (box_201)

private theorem box_203 : Fills 16 10 10 20 0 47 45 :=
  @Fills.splitA 8 8 10 10 10 10 0 24 23 22 23 (box_195) (box_202)

private theorem box_204 : Fills 16 10 18 35 0 87 30 :=
  @Fills.splitC 16 10 8 10 15 20 0 0 40 47 30 (box_187) (box_203)

private theorem box_205 : Fills 16 19 18 62 0 60 65 :=
  @Fills.splitB 16 9 10 18 27 35 0 0 60 35 30 (box_172) (box_204)

private theorem box_206 : Fills 16 19 33 116 0 106 11 :=
  @Fills.splitC 16 19 15 18 54 62 0 0 46 60 11 (box_171) (box_205)

private theorem box_207 : Fills 16 37 33 222 0 0 27 :=
  @Fills.splitB 16 18 19 33 106 116 0 0 0 16 11 (box_109) (box_206)

private theorem box_208 : Fills 16 37 37 249 0 0 0 :=
  @Fills.splitC 16 37 4 33 27 222 0 0 0 0 0 (box_30) (box_207)

private theorem box_209 : Fills 8 5 4 2 2 10 16 :=
  @Fills.splitA 4 4 5 4 1 1 2 5 5 8 8 (box_11) (box_11)

private theorem box_210 : Fills 8 9 4 4 4 8 27 :=
  @Fills.splitB 8 4 5 4 2 2 2 2 8 11 16 (box_2) (box_209)

private theorem box_211 : Fills 4 4 5 0 2 8 8 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593751056203952236013814395412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_212 : Fills 4 4 5 1 1 9 6 :=
  check_sound (decodeTree 8 63 140361049662651810070411582583217916275595879714146468266652836332708265686641588626317256520599449684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_213 : Fills 8 4 5 1 1 17 14 :=
  @Fills.splitA 4 4 4 5 0 1 1 8 9 8 6 (box_211) (box_212)

private theorem box_214 : Fills 3 5 5 1 3 6 5 :=
  check_sound (decodeTree 8 63 91566904194677657653490085451406110054291190292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_215 : Fills 8 5 5 1 3 17 15 :=
  @Fills.splitA 3 5 5 5 1 0 3 6 11 5 10 (box_214) (box_72)

private theorem box_216 : Fills 8 9 5 2 4 16 29 :=
  @Fills.splitB 8 4 5 5 1 1 1 3 16 14 15 (box_213) (box_215)

private theorem box_217 : Fills 8 9 9 6 8 24 25 :=
  @Fills.splitC 8 9 4 5 4 2 4 4 8 16 25 (box_210) (box_216)

private theorem box_218 : Fills 8 4 4 2 1 12 12 :=
  check_sound (decodeTree 8 63 398603663104543810737172490150668110064152007150497907865150366896461730383024877028465245734159140299980573180795453963898176013660826184084578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_219 : Fills 8 9 4 4 3 10 26 :=
  @Fills.splitB 8 4 5 4 2 2 1 2 10 12 14 (box_218) (box_22)

private theorem box_220 : Fills 4 5 5 1 2 7 9 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620917187392770145108793115099263374458407045772647071583861281547557642716168212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_221 : Fills 8 5 5 2 1 16 16 :=
  @Fills.splitA 4 4 5 5 1 1 1 7 9 9 7 (box_220) (box_220.swap23)

private theorem box_222 : Fills 8 9 5 4 3 14 26 :=
  @Fills.splitB 8 4 5 5 2 2 2 1 14 10 16 (box_209.swap23) (box_221)

private theorem box_223 : Fills 8 9 9 8 6 24 22 :=
  @Fills.splitC 8 9 4 5 4 4 3 3 10 14 22 (box_219) (box_222)

private theorem box_224 : Fills 16 9 9 14 0 48 47 :=
  @Fills.splitA 8 8 9 9 6 8 0 24 24 25 22 (box_217) (box_223)

private theorem box_225 : Fills 8 5 4 3 2 11 11 :=
  @Fills.splitA 4 4 5 4 2 1 2 6 5 4 7 (box_176.swap13) (box_99.swap23)

private theorem box_226 : Fills 8 9 4 3 3 11 27 :=
  @Fills.splitB 8 4 5 4 0 3 1 2 11 16 11 (box_32.swap23) (box_225)

private theorem box_227 : Fills 4 4 5 2 1 6 6 :=
  check_sound (decodeTree 8 63 17908650870396095829404710087474281214953314284245843253547632656516352519899054020118753886616535060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_228 : Fills 4 4 5 1 2 8 6 :=
  check_sound (decodeTree 8 63 2042522096055498842476104365533944165153601784755977398405270624941467270043262910053589588).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_229 : Fills 8 4 5 3 0 14 12 :=
  @Fills.splitA 4 4 4 5 2 1 0 6 8 6 6 (box_227) (box_228)

private theorem box_230 : Fills 4 5 5 2 4 7 5 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334914170991716362325277823218012265098440571235062100564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_231 : Fills 4 5 5 1 5 7 7 :=
  check_sound (decodeTree 8 63 84571527233660029248404031561137399919009741411037072796941782021887711169607089386548840115203128850200473584145615405588).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_232 : Fills 8 5 5 3 3 14 12 :=
  @Fills.splitA 4 4 5 5 2 1 3 7 7 5 7 (box_230) (box_231)

private theorem box_233 : Fills 8 9 5 6 3 11 24 :=
  @Fills.splitB 8 4 5 5 3 3 0 3 11 12 12 (box_229) (box_232)

private theorem box_234 : Fills 8 9 9 9 6 22 21 :=
  @Fills.splitC 8 9 4 5 3 6 3 3 11 11 21 (box_226) (box_233)

private theorem box_235 : Fills 8 5 5 1 3 16 16 :=
  @Fills.splitA 3 5 5 5 1 0 3 6 10 5 11 (box_214) (box_72.swap23)

private theorem box_236 : Fills 8 9 5 2 5 15 29 :=
  @Fills.splitB 8 4 5 5 1 1 2 3 15 13 16 (box_9.swap23) (box_235)

private theorem box_237 : Fills 8 9 9 6 9 23 25 :=
  @Fills.splitC 8 9 4 5 4 2 4 5 8 15 25 (box_210) (box_236)

private theorem box_238 : Fills 16 9 9 15 0 45 46 :=
  @Fills.splitA 8 8 9 9 9 6 0 22 23 21 25 (box_234) (box_237)

private theorem box_239 : Fills 16 9 18 29 0 93 32 :=
  @Fills.splitC 16 9 9 9 14 15 0 0 48 45 32 (box_224) (box_238)

private theorem box_240 : Fills 4 5 5 0 4 8 9 :=
  check_sound (decodeTree 8 63 8976888153448737902852761785353010516317173721509529920505970134423022801309700122940937269922706859540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_241 : Fills 4 5 5 2 2 7 7 :=
  check_sound (decodeTree 8 63 4685686361218381896126374874425359032628458316713558660722206081489083900461072471402938335220238903783508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_242 : Fills 8 5 5 2 2 15 16 :=
  @Fills.splitA 4 4 5 5 0 2 2 8 7 9 7 (box_240) (box_241)

private theorem box_243 : Fills 8 5 9 4 4 25 14 :=
  @Fills.splitC 8 5 4 5 2 2 2 2 10 15 14 (box_209) (box_242)

private theorem box_244 : Fills 8 10 9 8 8 21 28 :=
  @Fills.splitB 8 5 5 9 4 4 4 4 21 14 14 (box_243) (box_243)

private theorem box_245 : Fills 8 5 4 2 3 10 14 :=
  @Fills.splitA 4 4 5 4 1 1 3 5 5 7 7 (box_99.swap23) (box_99.swap23)

private theorem box_246 : Fills 8 5 5 2 1 18 14 :=
  @Fills.splitA 4 4 5 5 1 1 1 9 9 7 7 (box_220.swap23) (box_220.swap23)

private theorem box_247 : Fills 8 5 9 4 4 28 12 :=
  @Fills.splitC 8 5 4 5 2 2 3 1 10 18 12 (box_245) (box_246)

private theorem box_248 : Fills 8 10 9 8 8 24 24 :=
  @Fills.splitB 8 5 5 9 4 4 4 4 24 12 12 (box_247) (box_247)

private theorem box_249 : Fills 16 10 9 16 0 45 52 :=
  @Fills.splitA 8 8 10 9 8 8 0 21 24 28 24 (box_244) (box_248)

private theorem box_250 : Fills 16 10 18 32 0 90 36 :=
  @Fills.splitC 16 10 9 9 16 16 0 0 45 45 36 (box_249) (box_249)

private theorem box_251 : Fills 16 19 18 61 0 61 68 :=
  @Fills.splitB 16 9 10 18 29 32 0 0 61 32 36 (box_239) (box_250)

private theorem box_252 : Fills 4 5 4 0 2 4 13 :=
  check_sound (decodeTree 8 63 2043004829414677526118987899474183979165340601820837047764529356504105769970921907161817107).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_253 : Fills 4 5 4 1 1 9 5 :=
  check_sound (decodeTree 8 63 3785067298887822937296489725303756142233536840379241427420468069154491218931731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_254 : Fills 8 5 4 1 1 13 18 :=
  @Fills.splitA 4 4 5 4 0 1 1 4 9 13 5 (box_252) (box_253)

private theorem box_255 : Fills 3 5 5 1 3 4 7 :=
  check_sound (decodeTree 8 63 402537586683685231356852740847655120506608355396037777134164).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_256 : Fills 8 5 5 1 3 14 18 :=
  @Fills.splitA 3 5 5 5 1 0 3 4 10 7 11 (box_255) (box_72.swap23)

private theorem box_257 : Fills 8 5 9 2 4 27 17 :=
  @Fills.splitC 8 5 4 5 1 1 1 3 13 14 17 (box_254) (box_256)

private theorem box_258 : Fills 4 5 5 1 7 6 6 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334916789992659720691780560125929504650580009601003530260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_259 : Fills 4 5 5 1 7 5 7 :=
  check_sound (decodeTree 8 63 8976818867498898461013372758241845792108372764437328530145405346399932142414889391995304675287159652884).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_260 : Fills 8 5 5 2 6 11 13 :=
  @Fills.splitA 4 4 5 5 1 1 6 6 5 6 7 (box_258) (box_259)

private theorem box_261 : Fills 8 5 9 4 7 25 11 :=
  @Fills.splitC 8 5 4 5 2 2 1 6 14 11 11 (box_174) (box_260)

private theorem box_262 : Fills 8 10 9 6 11 23 28 :=
  @Fills.splitB 8 5 5 9 2 4 4 7 23 17 11 (box_257) (box_261)

private theorem box_263 : Fills 8 5 4 3 0 11 15 :=
  @Fills.splitA 4 4 5 4 2 1 0 6 5 6 9 (box_227.swap23) (box_80.swap23)

private theorem box_264 : Fills 8 5 9 5 1 27 13 :=
  @Fills.splitC 8 5 4 5 3 2 0 1 11 16 13 (box_263) (box_221)

private theorem box_265 : Fills 4 5 5 2 4 8 4 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192694192421985677510211476351955980666780836102465187204693932899394374907833237956576276).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_266 : Fills 8 5 5 3 3 15 11 :=
  @Fills.splitA 4 4 5 5 2 1 3 8 7 4 7 (box_265) (box_231)

private theorem box_267 : Fills 8 5 9 6 5 26 8 :=
  @Fills.splitC 8 5 4 5 3 3 2 3 11 15 8 (box_225) (box_266)

private theorem box_268 : Fills 8 10 9 11 6 21 21 :=
  @Fills.splitB 8 5 5 9 5 6 1 5 21 13 8 (box_264) (box_267)

private theorem box_269 : Fills 16 10 9 17 0 44 49 :=
  @Fills.splitA 8 8 10 9 6 11 0 23 21 28 21 (box_262) (box_268)

private theorem box_270 : Fills 16 10 18 34 0 88 32 :=
  @Fills.splitC 16 10 9 9 17 17 0 0 44 44 32 (box_269) (box_269)

private theorem box_271 : Fills 16 19 18 61 0 61 67 :=
  @Fills.splitB 16 9 10 18 27 34 0 0 61 35 32 (box_172) (box_270)

private theorem box_272 : Fills 16 38 18 122 0 0 135 :=
  @Fills.splitB 16 19 19 18 61 61 0 0 0 68 67 (box_251) (box_271)

private theorem box_273 : Fills 16 8 16 24 0 84 29 :=
  @Fills.splitC 16 8 8 8 12 12 0 0 42 42 29 (box_38.swap23) (box_38.swap23)

private theorem box_274 : Fills 16 18 16 52 0 56 69 :=
  @Fills.splitB 16 8 10 16 24 28 0 0 56 29 40 (box_273) (box_55)

private theorem box_275 : Fills 16 18 20 65 0 70 56 :=
  @Fills.splitC 16 18 4 16 13 52 0 0 14 56 56 (box_20) (box_274)

private theorem box_276 : Fills 7 5 4 2 0 12 13 :=
  check_sound (decodeTree 16 63 1017765568476308285865276169200075634873906924262615606163393814151233904457555244541844343855691174476930982669382232763321737485877950893100164365935351934510384831294351094066).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_277 : Fills 7 5 5 2 5 9 13 :=
  check_sound (decodeTree 8 63 13756936317711566109587381034421782083039102529171525354931821830685144622097745115281423454453139663530253082248140182204644426844240356186533498474738627218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_278 : Fills 7 5 9 4 5 21 11 :=
  @Fills.splitC 7 5 4 5 2 2 0 5 12 9 11 (box_276) (box_277)

private theorem box_279 : Fills 3 5 4 0 4 4 7 :=
  check_sound (decodeTree 8 63 432412479309081648302069582851517516731528419391984625537275002503187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_280 : Fills 7 5 4 1 3 9 15 :=
  @Fills.splitA 3 4 5 4 0 1 3 4 5 7 8 (box_279) (box_11)

private theorem box_281 : Fills 7 5 5 4 0 11 12 :=
  check_sound (decodeTree 8 63 200190533243017140268696676985248119247234565244485192262651440554481449833082287574408685859022569889550791694556860986007453186146786719094696538).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_282 : Fills 7 5 9 5 3 20 11 :=
  @Fills.splitC 7 5 4 5 1 4 3 0 9 11 11 (box_280) (box_281)

private theorem box_283 : Fills 7 10 9 9 8 16 22 :=
  @Fills.splitB 7 5 5 9 4 5 5 3 16 11 11 (box_278) (box_282)

private theorem box_284 : Fills 4 5 4 1 1 5 10 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740145006240391689293843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_285 : Fills 5 5 4 1 1 11 7 :=
  check_sound (decodeTree 8 63 4685686326573973523705496046691885149499783638464599401519380056910431520016948085176792416431063605788691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_286 : Fills 9 5 4 2 0 16 17 :=
  @Fills.splitA 4 5 5 4 1 1 0 5 11 10 7 (box_284) (box_285)

private theorem box_287 : Fills 5 5 5 0 6 9 10 :=
  check_sound (decodeTree 8 63 42391832955694370713625159872767880487197029854424749259645758684437369317111103711379665819736126298995849974024402935333908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_288 : Fills 9 5 5 2 4 14 17 :=
  @Fills.splitA 4 5 5 5 2 0 4 5 9 7 10 (box_230.swap23) (box_287)

private theorem box_289 : Fills 9 5 9 4 4 30 15 :=
  @Fills.splitC 9 5 4 5 2 2 0 4 16 14 15 (box_286) (box_288)

private theorem box_290 : Fills 5 5 4 1 2 10 7 :=
  check_sound (decodeTree 8 63 2353228163821878142096226998757456804869942786415550880551380828151468957836426245253275741554985687061177363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_291 : Fills 9 5 4 2 1 15 16 :=
  @Fills.splitA 4 5 5 4 1 1 1 5 10 9 7 (box_80.swap23) (box_290)

private theorem box_292 : Fills 4 5 5 2 4 6 6 :=
  check_sound (decodeTree 8 63 4694645373894269890113978154734578017663822167375855485983952209358825219602877329071402348662300479166036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_293 : Fills 9 5 5 2 4 15 16 :=
  @Fills.splitA 4 5 5 5 2 0 4 6 9 6 10 (box_292) (box_287)

private theorem box_294 : Fills 9 5 9 4 5 30 14 :=
  @Fills.splitC 9 5 4 5 2 2 1 4 15 15 14 (box_291) (box_293)

private theorem box_295 : Fills 9 10 9 8 9 26 29 :=
  @Fills.splitB 9 5 5 9 4 4 4 5 26 15 14 (box_289) (box_294)

private theorem box_296 : Fills 16 10 9 17 0 42 51 :=
  @Fills.splitA 7 9 10 9 9 8 0 16 26 22 29 (box_283) (box_295)

private theorem box_297 : Fills 16 20 9 34 0 25 102 :=
  @Fills.splitB 16 10 10 9 17 17 0 0 25 51 51 (box_296) (box_296)

private theorem box_298 : Fills 8 10 5 4 2 15 30 :=
  @Fills.splitB 8 5 5 5 2 2 1 1 15 15 15 (box_190.swap23) (box_190.swap23)

private theorem box_299 : Fills 4 6 3 2 2 3 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378367991923433702448864288395833427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_300 : Fills 4 6 6 3 3 8 7 :=
  @Fills.splitC 4 6 3 3 2 1 2 1 3 5 7 (box_299) (box_122)

private theorem box_301 : Fills 4 6 3 0 3 4 12 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400880422605406901638124880403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_302 : Fills 4 6 6 0 6 8 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 3 4 4 12 (box_301) (box_301)

private theorem box_303 : Fills 8 6 6 3 3 16 19 :=
  @Fills.splitA 4 4 6 6 3 0 3 8 8 7 12 (box_300) (box_302)

private theorem box_304 : Fills 8 10 6 5 7 14 29 :=
  @Fills.splitB 8 4 6 6 2 3 4 3 14 10 19 (box_197) (box_303)

private theorem box_305 : Fills 8 10 11 9 9 29 25 :=
  @Fills.splitC 8 10 5 6 4 5 2 7 15 14 25 (box_298) (box_304)

private theorem box_306 : Fills 16 10 11 18 0 58 50 :=
  @Fills.splitA 8 8 10 11 9 9 0 29 29 25 25 (box_305) (box_305)

private theorem box_307 : Fills 16 20 11 36 0 40 100 :=
  @Fills.splitB 16 10 10 11 18 18 0 0 40 50 50 (box_306) (box_306)

private theorem box_308 : Fills 16 20 20 70 0 65 66 :=
  @Fills.splitC 16 20 9 11 34 36 0 0 25 40 66 (box_297) (box_307)

private theorem box_309 : Fills 16 38 20 135 0 0 122 :=
  @Fills.splitB 16 18 20 20 65 70 0 0 0 56 66 (box_275) (box_308)

private theorem box_310 : Fills 16 38 38 257 0 0 0 :=
  @Fills.splitC 16 38 18 20 122 135 0 0 0 0 0 (box_272) (box_309)

private theorem box_311 : Fills 4 7 3 1 1 5 11 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744883488943490582472960023674182244589595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_312 : Fills 4 7 7 2 6 10 10 :=
  @Fills.splitC 4 7 3 4 1 1 1 5 5 5 10 (box_311) (box_77)

private theorem box_313 : Fills 8 7 7 4 4 20 20 :=
  @Fills.splitA 4 4 7 7 2 2 4 10 10 10 10 (box_312) (box_312)

private theorem box_314 : Fills 16 7 7 8 0 40 40 :=
  @Fills.splitA 8 8 7 7 4 4 0 20 20 20 20 (box_313) (box_313)

private theorem box_315 : Fills 8 14 7 8 8 16 40 :=
  @Fills.splitB 8 7 7 7 4 4 4 4 16 20 20 (box_313) (box_313)

private theorem box_316 : Fills 16 14 7 16 0 32 80 :=
  @Fills.splitA 8 8 14 7 8 8 0 16 16 40 40 (box_315) (box_315)

private theorem box_317 : Fills 16 21 7 24 0 24 120 :=
  @Fills.splitB 16 7 14 7 8 16 0 0 24 40 80 (box_314) (box_316)

private theorem box_318 : Fills 8 14 14 16 16 32 32 :=
  @Fills.splitC 8 14 7 7 8 8 8 8 16 16 32 (box_315) (box_315)

private theorem box_319 : Fills 16 14 14 32 0 64 64 :=
  @Fills.splitA 8 8 14 14 16 16 0 32 32 32 32 (box_318) (box_318)

private theorem box_320 : Fills 16 21 14 48 0 48 96 :=
  @Fills.splitB 16 7 14 14 16 32 0 0 48 32 64 (box_316.swap23) (box_319)

private theorem box_321 : Fills 16 21 21 72 0 72 72 :=
  @Fills.splitC 16 21 7 14 24 48 0 0 24 48 72 (box_317) (box_320)

private theorem box_322 : Fills 16 42 21 144 0 0 144 :=
  @Fills.splitB 16 21 21 21 72 72 0 0 0 72 72 (box_321) (box_321)

private theorem box_323 : Fills 16 42 42 288 0 0 0 :=
  @Fills.splitC 16 42 21 21 144 144 0 0 0 0 0 (box_322) (box_322)

private theorem box_324 : Fills 8 5 2 1 0 7 16 :=
  check_sound (decodeTree 16 63 727060581206660751220253870544362153090258753351789128177817519893196660748417302820348449388121421122428628703469824225057175875633218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_325 : Fills 8 5 2 1 1 7 12 :=
  check_sound (decodeTree 8 63 17874474947673796577034773042334491587596918899367200740374657593840519672553430069746433992736499746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_326 : Fills 8 10 2 2 1 6 28 :=
  @Fills.splitB 8 5 5 2 1 1 0 1 6 16 12 (box_324) (box_325)

private theorem box_327 : Fills 8 5 2 0 1 6 21 :=
  check_sound (decodeTree 16 63 43335526617043272731352779679752920911040604567735649640054514287404668856924371620703729857029340386413187627042515167701966914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_328 : Fills 8 10 2 1 2 5 38 :=
  @Fills.splitB 8 5 5 2 0 1 1 1 5 21 17 (box_327) (box_60.swap23)

private theorem box_329 : Fills 16 10 2 3 0 11 66 :=
  @Fills.splitA 8 8 10 2 2 1 0 6 5 28 38 (box_326) (box_328)

private theorem box_330 : Fills 8 5 2 1 1 6 16 :=
  check_sound (decodeTree 16 63 45638186500752808070825088219522519900212571666159721467898784417757396794491666259008904720402214897523523410993732508734122817564738).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_331 : Fills 8 6 2 1 1 6 20 :=
  check_sound (decodeTree 16 63 12846007482415971699547085579168257914104852444530015361681547141822646122957687595249424788567548132657616430037478727050375268971628206432980774978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_332 : Fills 8 11 2 2 2 5 36 :=
  @Fills.splitB 8 5 6 2 1 1 1 1 5 16 20 (box_330) (box_331)

private theorem box_333 : Fills 16 11 2 4 0 10 72 :=
  @Fills.splitA 8 8 11 2 2 2 0 5 5 36 36 (box_332) (box_332)

private theorem box_334 : Fills 16 21 2 7 0 7 138 :=
  @Fills.splitB 16 10 11 2 3 4 0 0 7 66 72 (box_329) (box_333)

private theorem box_335 : Fills 8 5 2 1 1 6 15 :=
  check_sound (decodeTree 16 63 45638186500752808070815468579929483815350850307191988762226305858850808359628124700239153434687653956985156867616274283686001265684546).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_336 : Fills 8 6 2 1 1 6 19 :=
  check_sound (decodeTree 16 63 12846007482415971699544377891337843177756636809772393959499398121911518634254274160953321465905996579368275260401872299963501703931270538784619049026).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_337 : Fills 8 11 2 2 2 5 34 :=
  @Fills.splitB 8 5 6 2 1 1 1 1 5 15 19 (box_335) (box_336)

private theorem box_338 : Fills 8 11 2 2 2 5 35 :=
  @Fills.splitB 8 5 6 2 1 1 1 1 5 16 19 (box_330) (box_336)

private theorem box_339 : Fills 16 11 2 4 0 10 69 :=
  @Fills.splitA 8 8 11 2 2 2 0 5 5 34 35 (box_337) (box_338)

private theorem box_340 : Fills 8 6 2 1 1 7 16 :=
  check_sound (decodeTree 16 63 3615829656937948349569737762010659431097399361203221643898248460061494053425426783894515868094089688334220656166338763401883492147438086638091000452937725643341890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_341 : Fills 8 11 2 2 1 6 32 :=
  @Fills.splitB 8 5 6 2 1 1 0 1 6 16 16 (box_324) (box_340)

private theorem box_342 : Fills 8 6 2 1 1 5 22 :=
  check_sound (decodeTree 16 63 12846007482415971699544377891337843177756636809772393959499398121911518634254274160953321465931953221392828078295976139999133936399961155777846976578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_343 : Fills 8 11 2 1 2 5 43 :=
  @Fills.splitB 8 5 6 2 0 1 1 1 5 21 22 (box_327) (box_342)

private theorem box_344 : Fills 16 11 2 3 0 11 75 :=
  @Fills.splitA 8 8 11 2 2 1 0 6 5 32 43 (box_341) (box_343)

private theorem box_345 : Fills 16 22 2 7 0 7 144 :=
  @Fills.splitB 16 11 11 2 4 3 0 0 7 69 75 (box_339) (box_344)

private theorem box_346 : Fills 16 43 2 14 0 0 282 :=
  @Fills.splitB 16 21 22 2 7 7 0 0 0 138 144 (box_334) (box_345)

private theorem box_347 : Fills 4 3 6 1 4 9 3 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423762926698595053650702398145490171020828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_348 : Fills 4 7 6 2 7 8 9 :=
  @Fills.splitB 4 3 4 6 1 1 4 3 8 3 6 (box_347) (box_50.swap23)

private theorem box_349 : Fills 4 3 6 1 2 10 4 :=
  check_sound (decodeTree 8 63 113409928488250668160910421789403165284122493960610014827618828393629700116).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_350 : Fills 4 7 6 2 7 9 8 :=
  @Fills.splitB 4 3 4 6 1 1 2 5 9 4 4 (box_349) (box_196)

private theorem box_351 : Fills 8 7 6 4 5 17 17 :=
  @Fills.splitA 4 4 7 6 2 2 5 8 9 9 8 (box_348) (box_350)

private theorem box_352 : Fills 4 7 6 2 3 7 13 :=
  check_sound (decodeTree 8 63 820745546247823357394804250601859846035067476088316726192706907016423515783943748049676983801989994293000989919376927267584675787062468636239192806491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_353 : Fills 4 4 6 1 1 11 6 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275100931562839864211702068617523284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_354 : Fills 4 7 6 1 4 11 10 :=
  @Fills.splitB 4 3 4 6 0 1 3 1 11 4 6 (box_301.swap23) (box_353)

private theorem box_355 : Fills 8 7 6 3 2 18 23 :=
  @Fills.splitA 4 4 7 6 2 1 2 7 11 13 10 (box_352) (box_354)

private theorem box_356 : Fills 8 14 6 7 7 14 40 :=
  @Fills.splitB 8 7 7 6 4 3 5 2 14 17 23 (box_351) (box_355)

private theorem box_357 : Fills 8 7 6 4 5 16 18 :=
  @Fills.splitA 4 4 7 6 2 2 5 8 8 9 9 (box_348) (box_348)

private theorem box_358 : Fills 4 7 6 2 3 6 14 :=
  check_sound (decodeTree 8 63 634919395836291321809252508038583317578657742218577708260817188132059475153303862565805301001263573493336442299931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_359 : Fills 8 7 6 3 2 17 24 :=
  @Fills.splitA 4 4 7 6 2 1 2 6 11 14 10 (box_358) (box_354)

private theorem box_360 : Fills 8 14 6 7 7 13 42 :=
  @Fills.splitB 8 7 7 6 4 3 5 2 13 18 24 (box_357) (box_359)

private theorem box_361 : Fills 16 14 6 14 0 27 82 :=
  @Fills.splitA 8 8 14 6 7 7 0 14 13 40 42 (box_356) (box_360)

private theorem box_362 : Fills 2 6 6 0 3 5 6 :=
  check_sound (decodeTree 8 63 7793470942479002199877128416592747752643950359477598806634629516969879250058674284060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_363 : Fills 2 8 6 1 7 4 6 :=
  check_sound (decodeTree 8 63 84571212624824968598853970345290978904186675659732948252939991552436263997485355768104190103893795574158292931777605024291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_364 : Fills 2 14 6 1 10 4 12 :=
  @Fills.splitB 2 6 8 6 0 1 3 7 4 6 6 (box_362) (box_363)

private theorem box_365 : Fills 2 7 8 1 7 5 6 :=
  check_sound (decodeTree 8 63 22169835962322116568377975202195958373859111904145497070366991301121564930714505411083979293337414715022691884206055314936406036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_366 : Fills 2 7 8 1 11 5 5 :=
  check_sound (decodeTree 8 63 1523499526653730862058930420162086032237282334630425381552079668604205165172924221270172328907218257578127650841807290409470829902565321244).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_367 : Fills 2 14 8 2 18 4 11 :=
  @Fills.splitB 2 7 7 8 1 1 7 11 4 6 5 (box_365) (box_366)

private theorem box_368 : Fills 2 14 14 3 28 8 10 :=
  @Fills.splitC 2 14 6 8 1 2 10 18 4 4 10 (box_364) (box_367)

private theorem box_369 : Fills 6 6 2 0 1 6 15 :=
  check_sound (decodeTree 16 63 29650045530879536945188237349413969958261960678798682485755481606626546800984115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_370 : Fills 6 6 4 3 1 8 12 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324535466041745393690922210403606380638733664250875356483047293359554030051556014730601213901083761700665897555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_371 : Fills 6 6 6 3 2 14 12 :=
  @Fills.splitC 6 6 2 4 0 3 1 1 6 8 12 (box_369) (box_370)

private theorem box_372 : Fills 4 6 6 1 4 10 9 :=
  check_sound (decodeTree 8 63 399376259920794072297543297608441563222270087737489120677777642062362365444961835748428942100047804051032157689099273105112555202463779437270556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_373 : Fills 8 6 6 2 3 19 19 :=
  @Fills.splitA 4 4 6 6 1 1 3 10 9 9 10 (box_372) (box_372.swap23)

private theorem box_374 : Fills 14 6 6 5 0 33 31 :=
  @Fills.splitA 6 8 6 6 3 2 0 14 19 12 19 (box_371) (box_373)

private theorem box_375 : Fills 6 4 6 3 2 15 5 :=
  check_sound (decodeTree 16 63 727060540579653451133841708735163038013501343414144720295247469204029839432723185838287531462867762006465555601682286456233106273206836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_376 : Fills 6 4 6 0 2 18 10 :=
  check_sound (decodeTree 16 63 57602792187177698490000374737933640287570758947184175788528370944064497784165005549326427115358358177668809334480986023391394081962746626692959817108112039790317620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_377 : Fills 6 8 6 3 4 15 15 :=
  @Fills.splitB 6 4 4 6 3 0 2 2 15 5 10 (box_375) (box_376)

private theorem box_378 : Fills 4 4 6 0 3 9 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033411822670838603355759923473628698946159644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_379 : Fills 8 4 6 1 2 19 14 :=
  @Fills.splitA 4 4 4 6 0 1 2 9 10 8 6 (box_378) (box_116.swap23)

private theorem box_380 : Fills 8 8 6 3 4 17 26 :=
  @Fills.splitB 8 4 4 6 2 1 2 2 17 12 14 (box_51.swap23) (box_379)

private theorem box_381 : Fills 14 8 6 6 1 32 41 :=
  @Fills.splitA 6 8 8 6 3 3 1 15 17 15 26 (box_377) (box_380)

private theorem box_382 : Fills 14 14 6 11 1 27 72 :=
  @Fills.splitB 14 6 8 6 5 6 0 1 27 31 41 (box_374) (box_381)

private theorem box_383 : Fills 7 3 4 1 1 11 8 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740127714661377153580058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_384 : Fills 7 4 4 1 1 11 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475157884094071600239846203410392357913872986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_385 : Fills 7 7 4 2 2 10 20 :=
  @Fills.splitB 7 3 4 4 1 1 1 1 10 8 12 (box_383) (box_384)

private theorem box_386 : Fills 7 7 8 4 4 20 18 :=
  @Fills.splitC 7 7 4 4 2 2 2 2 10 10 18 (box_385) (box_385)

private theorem box_387 : Fills 14 7 8 8 0 40 36 :=
  @Fills.splitA 7 7 7 8 4 4 0 20 20 18 18 (box_386) (box_386)

private theorem box_388 : Fills 7 7 3 2 3 6 18 :=
  check_sound (decodeTree 16 63 1284604853822222673408991592254166378734154519932556992264471036932242601806329572004998122081469960435443804511142263744396928793709133943509874898203461842005733478012430709606843022100483522754981971628339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_389 : Fills 7 3 5 0 0 15 12 :=
  check_sound (decodeTree 8 63 2529125918232261589724029923548296541386039972451245676838982706148953484447095932059520111772739890149348155199220250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_390 : Fills 3 4 5 1 5 5 3 :=
  check_sound (decodeTree 8 63 210515179290366683885154622565872216358523628778035864933089300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_391 : Fills 4 4 5 0 6 9 4 :=
  check_sound (decodeTree 8 63 280379271841339306941648699784567164284634636908985441575910702165668406102731722149165018749237576724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_392 : Fills 7 4 5 1 5 14 7 :=
  @Fills.splitA 3 4 4 5 1 0 5 5 9 3 4 (box_390) (box_391)

private theorem box_393 : Fills 7 7 5 1 5 14 19 :=
  @Fills.splitB 7 3 4 5 0 1 0 5 14 12 7 (box_389) (box_392)

private theorem box_394 : Fills 7 7 8 3 8 20 17 :=
  @Fills.splitC 7 7 3 5 2 1 3 5 6 14 17 (box_388) (box_393)

private theorem box_395 : Fills 7 3 4 1 0 12 9 :=
  check_sound (decodeTree 8 63 1538541045272823402344388947336476766691228048629065242).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_396 : Fills 7 4 4 2 2 11 7 :=
  check_sound (decodeTree 8 63 398605152357339491711725087051751193682518399567821347485886365505650320412609617617029355940627979086363486577662597445428374501036972202150426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_397 : Fills 7 7 4 3 2 10 16 :=
  @Fills.splitB 7 3 4 4 1 2 0 2 10 9 7 (box_395) (box_396)

private theorem box_398 : Fills 7 4 4 2 2 10 8 :=
  check_sound (decodeTree 8 63 398605152357339491711725087051751193682518399567821347485886365505650320412609617617028669382625855283183524336429903649836338676026435261061146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_399 : Fills 7 7 4 3 3 9 16 :=
  @Fills.splitB 7 3 4 4 1 2 1 2 9 8 8 (box_383) (box_398)

private theorem box_400 : Fills 7 7 8 6 5 19 13 :=
  @Fills.splitC 7 7 4 4 3 3 2 3 10 9 13 (box_397) (box_399)

private theorem box_401 : Fills 14 7 8 9 2 39 30 :=
  @Fills.splitA 7 7 7 8 3 6 2 20 19 17 13 (box_394) (box_400)

private theorem box_402 : Fills 14 14 8 17 2 31 66 :=
  @Fills.splitB 14 7 7 8 8 9 0 2 31 36 30 (box_387) (box_401)

private theorem box_403 : Fills 14 14 14 28 3 58 55 :=
  @Fills.splitC 14 14 6 8 11 17 1 2 27 31 55 (box_382) (box_402)

private theorem box_404 : Fills 16 14 14 31 0 66 65 :=
  @Fills.splitA 2 14 14 14 3 28 0 8 58 10 55 (box_368) (box_403)

private theorem box_405 : Fills 16 14 20 45 0 93 51 :=
  @Fills.splitC 16 14 6 14 14 31 0 0 27 66 51 (box_361) (box_404)

private theorem box_406 : Fills 16 14 41 93 0 189 3 :=
  @Fills.splitC 16 14 20 21 45 48 0 0 93 96 3 (box_405) (box_320.swap23)

private theorem box_407 : Fills 4 7 5 0 6 8 12 :=
  check_sound (decodeTree 8 63 11943419611520011112855139132777138685233978849188994835711512984676554798103111259638235661937538623202202326321506117550875672207153580059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_408 : Fills 8 7 5 1 5 16 22 :=
  @Fills.splitA 4 4 7 5 0 1 5 8 8 12 10 (box_407) (box_82)

private theorem box_409 : Fills 4 7 5 3 4 6 8 :=
  check_sound (decodeTree 8 63 3130906241441608825562556303052690106253792589600375106458304716799949439177396129525258255918952671555534995631246932961835724109775206428783259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_410 : Fills 8 7 5 5 2 12 18 :=
  @Fills.splitA 4 4 7 5 2 3 2 6 6 10 8 (box_100) (box_409)

private theorem box_411 : Fills 8 7 10 6 7 28 17 :=
  @Fills.splitC 8 7 5 5 1 5 5 2 16 12 17 (box_408) (box_410)

private theorem box_412 : Fills 8 3 5 0 2 18 10 :=
  check_sound (decodeTree 16 63 2582959268154822512226246650308500524874577946819610917020464682891646002285445695708651020258693003049839862346498146354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_413 : Fills 8 4 5 0 1 18 16 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366820791454045425013293962789706076428594784661047833135048290973161195951009576353950481675643682078972812218660928734767424432823339460667980180299642346028262232892218314818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_414 : Fills 8 7 5 0 3 18 26 :=
  @Fills.splitB 8 3 4 5 0 0 2 1 18 10 16 (box_412) (box_413)

private theorem box_415 : Fills 2 7 5 1 5 4 4 :=
  check_sound (decodeTree 8 63 113409928607145452998071467637176702228880251644219918386841197618666287131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_416 : Fills 6 3 5 3 0 8 6 :=
  check_sound (decodeTree 8 63 432413919125570881807955702381003574339158990364933833889472383170202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_417 : Fills 6 4 5 1 2 10 11 :=
  check_sound (decodeTree 8 63 2349225005683548291917579775652415719222173909700602718822635563086441843109954359409726564547145145246185498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_418 : Fills 6 7 5 4 2 7 17 :=
  @Fills.splitB 6 3 4 5 3 1 0 2 7 6 11 (box_416) (box_417)

private theorem box_419 : Fills 8 7 5 5 1 11 21 :=
  @Fills.splitA 2 6 7 5 1 4 1 4 7 4 17 (box_415) (box_418)

private theorem box_420 : Fills 8 7 10 5 4 29 21 :=
  @Fills.splitC 8 7 5 5 0 5 3 1 18 11 21 (box_414) (box_419)

private theorem box_421 : Fills 8 14 10 11 11 23 38 :=
  @Fills.splitB 8 7 7 10 6 5 7 4 23 17 21 (box_411) (box_420)

private theorem box_422 : Fills 16 14 10 22 0 46 76 :=
  @Fills.splitA 8 8 14 10 11 11 0 23 23 38 38 (box_421) (box_421)

private theorem box_423 : Fills 16 14 19 41 0 89 57 :=
  @Fills.splitC 16 14 9 10 19 22 0 0 43 46 57 (box_105) (box_422)

private theorem box_424 : Fills 8 7 4 2 3 10 24 :=
  @Fills.splitA 4 4 7 4 1 1 3 5 5 12 12 (box_147) (box_147)

private theorem box_425 : Fills 4 7 4 0 3 4 18 :=
  check_sound (decodeTree 16 63 4563832964007336543635519498433495769127981498585411939607797446985568635999119748075617145030809993436154413635157321520855979254935308527925151435968654723506134034402002729153962609488756787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_426 : Fills 4 7 4 1 2 9 7 :=
  check_sound (decodeTree 8 63 662831581656077217616527171369578481448540748025563080106278156200514323507008519252076669194653818614262922374277392638555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_427 : Fills 8 7 4 1 2 13 25 :=
  @Fills.splitA 4 4 7 4 0 1 2 4 9 18 7 (box_425) (box_426)

private theorem box_428 : Fills 8 7 8 3 5 23 23 :=
  @Fills.splitC 8 7 4 4 2 1 3 2 10 13 23 (box_424) (box_427)

private theorem box_429 : Fills 8 4 4 0 1 15 15 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836121004658393211089916633865674087778869447677852061674114270203567760965698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_430 : Fills 8 8 4 2 2 13 25 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 13 15 10 (box_429) (box_4)

private theorem box_431 : Fills 8 4 4 2 2 9 12 :=
  check_sound (decodeTree 16 63 22696910409630686978653620982904240980820247997767210653490273607910748414516767533829536414669468356784932475045925950408189675321652668256275188445411934912922898238732055577352838844249799013797713878267187248723673154).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_432 : Fills 8 8 4 6 3 5 21 :=
  @Fills.splitB 8 4 4 4 2 4 2 1 5 12 9 (box_431) (box_35.swap23)

private theorem box_433 : Fills 8 8 8 8 5 18 19 :=
  @Fills.splitC 8 8 4 4 2 6 2 3 13 5 19 (box_430) (box_432)

private theorem box_434 : Fills 8 15 8 11 10 15 42 :=
  @Fills.splitB 8 7 8 8 3 8 5 5 15 23 19 (box_428) (box_433)

private theorem box_435 : Fills 8 7 4 4 0 12 18 :=
  @Fills.splitA 4 4 7 4 2 2 0 6 6 9 9 (box_95) (box_95)

private theorem box_436 : Fills 8 7 8 6 5 22 16 :=
  @Fills.splitC 8 7 4 4 4 2 0 5 12 10 16 (box_435) (box_166)

private theorem box_437 : Fills 8 8 8 4 6 24 23 :=
  @Fills.splitC 8 8 4 4 2 2 3 3 12 12 23 (box_49.swap23) (box_49.swap23)

private theorem box_438 : Fills 8 15 8 10 11 18 39 :=
  @Fills.splitB 8 7 8 8 6 4 5 6 18 16 23 (box_436) (box_437)

private theorem box_439 : Fills 16 15 8 21 0 33 81 :=
  @Fills.splitA 8 8 15 8 11 10 0 15 18 42 39 (box_434) (box_438)

private theorem box_440 : Fills 4 4 6 2 1 8 6 :=
  check_sound (decodeTree 8 63 84571212623772821521633462087742587111028266710816464339765593690701155966751392900758587445615257543861500682652346867740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_441 : Fills 4 7 6 4 3 6 9 :=
  @Fills.splitB 4 3 4 6 2 2 2 1 6 3 6 (box_299.swap23) (box_440)

private theorem box_442 : Fills 8 7 6 5 2 15 20 :=
  @Fills.splitA 4 4 7 6 1 4 2 9 6 11 9 (box_114.swap23) (box_441)

private theorem box_443 : Fills 8 7 11 8 6 27 17 :=
  @Fills.splitC 8 7 5 6 3 5 4 2 12 15 17 (box_102) (box_442)

private theorem box_444 : Fills 4 4 5 0 4 6 8 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211414778327068532090177671284614891015937681105940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_445 : Fills 8 4 5 1 3 14 13 :=
  @Fills.splitA 4 4 4 5 0 1 3 6 8 8 5 (box_444) (box_11.swap23)

private theorem box_446 : Fills 8 8 5 3 4 12 27 :=
  @Fills.splitB 8 4 4 5 2 1 1 3 12 14 13 (box_174.swap23) (box_445)

private theorem box_447 : Fills 8 8 6 2 4 18 28 :=
  @Fills.splitB 8 4 4 6 1 1 2 2 18 14 14 (box_379) (box_379)

private theorem box_448 : Fills 8 8 11 5 8 30 25 :=
  @Fills.splitC 8 8 5 6 3 2 4 4 12 18 25 (box_446) (box_447)

private theorem box_449 : Fills 8 15 11 13 14 22 42 :=
  @Fills.splitB 8 7 8 11 8 5 6 8 22 17 25 (box_443) (box_448)

private theorem box_450 : Fills 4 7 6 3 5 7 9 :=
  @Fills.splitB 4 3 4 6 1 2 1 4 7 5 4 (box_122.swap23) (box_159.swap23)

private theorem box_451 : Fills 4 7 6 1 7 11 8 :=
  @Fills.splitB 4 3 4 6 0 1 3 4 11 4 4 (box_301.swap23) (box_111.swap23)

private theorem box_452 : Fills 8 7 6 4 4 18 17 :=
  @Fills.splitA 4 4 7 6 3 1 4 7 11 9 8 (box_450) (box_451)

private theorem box_453 : Fills 8 7 11 7 7 34 14 :=
  @Fills.splitC 8 7 5 6 3 4 3 4 16 18 14 (box_83) (box_452)

private theorem box_454 : Fills 4 4 5 0 0 10 8 :=
  check_sound (decodeTree 8 63 140394691458467564404213009521945680839654426581893863560830806877540771849799597384700678128781606932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_455 : Fills 8 4 5 0 0 20 16 :=
  @Fills.splitA 4 4 4 5 0 0 0 10 10 8 8 (box_454) (box_454)

private theorem box_456 : Fills 4 4 5 0 4 11 4 :=
  check_sound (decodeTree 8 63 2042507505915188112757257093446802713305854941366310465548729442285145903985956270071464980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_457 : Fills 8 4 5 1 3 19 9 :=
  @Fills.splitA 4 4 4 5 0 1 3 11 8 4 5 (box_456) (box_11.swap23)

private theorem box_458 : Fills 8 8 5 1 3 19 25 :=
  @Fills.splitB 8 4 4 5 0 1 0 3 19 16 9 (box_455) (box_457)

private theorem box_459 : Fills 8 4 6 3 3 18 8 :=
  @Fills.splitA 4 4 4 6 2 1 3 8 10 4 4 (box_159.swap23) (box_196)

private theorem box_460 : Fills 8 4 6 3 0 18 12 :=
  @Fills.splitA 4 4 4 6 2 1 0 8 10 6 6 (box_440) (box_116.swap23)

private theorem box_461 : Fills 8 8 6 6 3 15 20 :=
  @Fills.splitB 8 4 4 6 3 3 3 0 15 8 12 (box_459) (box_460)

private theorem box_462 : Fills 8 8 11 7 6 34 19 :=
  @Fills.splitC 8 8 5 6 1 6 3 3 19 15 19 (box_458) (box_461)

private theorem box_463 : Fills 8 15 11 14 13 27 33 :=
  @Fills.splitB 8 7 8 11 7 7 7 6 27 14 19 (box_453) (box_462)

private theorem box_464 : Fills 16 15 11 27 0 49 75 :=
  @Fills.splitA 8 8 15 11 13 14 0 22 27 42 33 (box_449) (box_463)

private theorem box_465 : Fills 16 15 19 48 0 82 54 :=
  @Fills.splitC 16 15 8 11 21 27 0 0 33 49 54 (box_439) (box_464)

private theorem box_466 : Fills 16 29 19 89 0 41 111 :=
  @Fills.splitB 16 14 15 19 41 48 0 0 41 57 54 (box_423) (box_465)

private theorem box_467 : Fills 4 7 6 3 2 7 11 :=
  @Fills.splitB 4 3 4 6 1 2 1 1 7 5 6 (box_122.swap23) (box_440)

private theorem box_468 : Fills 8 7 6 4 1 18 21 :=
  @Fills.splitA 4 4 7 6 3 1 1 7 11 11 10 (box_467) (box_354)

private theorem box_469 : Fills 8 7 11 6 4 33 19 :=
  @Fills.splitC 8 7 5 6 2 4 3 1 15 18 19 (box_74) (box_468)

private theorem box_470 : Fills 3 7 5 2 3 5 7 :=
  check_sound (decodeTree 8 63 105342873722819074805423659633169152616595615388763800233013032475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_471 : Fills 5 2 5 2 0 10 2 :=
  check_sound (decodeTree 8 63 801519171758706714851979709186077836364415833626083155988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_472 : Fills 5 5 5 0 3 12 10 :=
  check_sound (decodeTree 8 63 36785585486361408212237675253107579286292258694880805874408172877396629641277141753901007366182859816161812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_473 : Fills 5 7 5 2 3 10 12 :=
  @Fills.splitB 5 2 5 5 2 0 0 3 10 2 10 (box_471) (box_472)

private theorem box_474 : Fills 8 7 5 4 1 15 19 :=
  @Fills.splitA 3 5 7 5 2 2 1 5 10 7 12 (box_470) (box_473)

private theorem box_475 : Fills 4 7 6 2 6 6 12 :=
  @Fills.splitB 4 3 4 6 1 1 4 2 6 4 8 (box_129.swap23) (box_180.swap23)

private theorem box_476 : Fills 8 7 6 3 5 17 20 :=
  @Fills.splitA 4 4 7 6 2 1 5 6 11 12 8 (box_475) (box_451)

private theorem box_477 : Fills 8 7 11 7 6 32 16 :=
  @Fills.splitC 8 7 5 6 4 3 1 5 15 17 16 (box_474) (box_476)

private theorem box_478 : Fills 8 14 11 13 10 26 35 :=
  @Fills.splitB 8 7 7 11 6 7 4 6 26 19 16 (box_469) (box_477)

private theorem box_479 : Fills 8 7 11 7 5 30 18 :=
  @Fills.splitC 8 7 5 6 2 5 3 2 15 15 18 (box_74) (box_442)

private theorem box_480 : Fills 3 7 5 1 2 8 6 :=
  check_sound (decodeTree 8 63 498315498741786039830627404347202910567295587344820064488699204832979275823428703760923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_481 : Fills 5 7 5 0 3 10 18 :=
  check_sound (decodeTree 16 63 247391080634319717598410458286690828123169913234717546084914447624635408500283125764811229418720716218984393109209471287136824540916773238688840502294754008080278166758232115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_482 : Fills 8 7 5 1 2 18 24 :=
  @Fills.splitA 3 5 7 5 1 0 2 8 10 6 18 (box_480) (box_481)

private theorem box_483 : Fills 4 4 6 0 5 10 6 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186593311850341213837595332444735668071674709119058377867739295453941765450985223188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_484 : Fills 4 7 6 0 8 10 11 :=
  @Fills.splitB 4 3 4 6 0 0 3 5 10 5 6 (box_113.swap23) (box_483)

private theorem box_485 : Fills 8 7 6 2 6 16 23 :=
  @Fills.splitA 4 4 7 6 2 0 6 6 10 12 11 (box_475) (box_484)

private theorem box_486 : Fills 8 7 11 3 8 34 22 :=
  @Fills.splitC 8 7 5 6 1 2 2 6 18 16 22 (box_482) (box_485)

private theorem box_487 : Fills 8 14 11 10 13 27 40 :=
  @Fills.splitB 8 7 7 11 7 3 5 8 27 18 22 (box_479) (box_486)

private theorem box_488 : Fills 16 14 11 23 0 53 75 :=
  @Fills.splitA 8 8 14 11 13 10 0 26 27 35 40 (box_478) (box_487)

private theorem box_489 : Fills 16 14 22 46 0 106 52 :=
  @Fills.splitC 16 14 11 11 23 23 0 0 53 53 52 (box_488) (box_488)

private theorem box_490 : Fills 16 15 22 54 0 98 48 :=
  @Fills.splitC 16 15 11 11 27 27 0 0 49 49 48 (box_464) (box_464)

private theorem box_491 : Fills 16 29 22 100 0 52 100 :=
  @Fills.splitB 16 14 15 22 46 54 0 0 52 52 48 (box_489) (box_490)

private theorem box_492 : Fills 16 29 41 189 0 93 11 :=
  @Fills.splitC 16 29 19 22 89 100 0 0 41 52 11 (box_466) (box_491)

private theorem box_493 : Fills 16 43 41 282 0 0 14 :=
  @Fills.splitB 16 14 29 41 93 189 0 0 0 3 11 (box_406) (box_492)

private theorem box_494 : Fills 16 43 43 296 0 0 0 :=
  @Fills.splitC 16 43 2 41 14 282 0 0 0 0 0 (box_346) (box_493)

private theorem box_495 : Fills 4 5 6 1 2 9 9 :=
  check_sound (decodeTree 8 63 1520592160646915943892869593544940134475953118997987262221745720145674780181929261939973145723446644009952323014835760294243018517697388572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_496 : Fills 4 5 6 0 3 12 8 :=
  check_sound (decodeTree 8 63 2529117478460151424188297360792487798899020987051672555341329301781494144235194447267684202019994576473754883989291540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_497 : Fills 8 5 6 1 2 21 17 :=
  @Fills.splitA 4 4 5 6 1 0 2 9 12 9 8 (box_495) (box_496)

private theorem box_498 : Fills 3 6 6 0 4 7 9 :=
  check_sound (decodeTree 8 63 535300721623373220968285889563431671375282445547760798035611966501125792759917421871848699310100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_499 : Fills 5 6 3 0 0 9 12 :=
  check_sound (decodeTree 8 63 4080055391858125927111074572949585115582803021148832747166873476758324341176185112048001051).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_500 : Fills 5 6 3 1 3 5 11 :=
  check_sound (decodeTree 8 63 1900930007446865860179901007174637154766692899902262494638522147045724812716099099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_501 : Fills 5 6 6 1 3 14 11 :=
  @Fills.splitC 5 6 3 3 0 1 0 3 9 5 11 (box_499) (box_500)

private theorem box_502 : Fills 8 6 6 1 3 21 20 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 14 9 11 (box_498) (box_501)

private theorem box_503 : Fills 8 11 6 2 5 20 37 :=
  @Fills.splitB 8 5 6 6 1 1 2 3 20 17 20 (box_497) (box_502)

private theorem box_504 : Fills 4 5 6 1 3 7 10 :=
  check_sound (decodeTree 8 63 22127528218653110436467534971357576440183921630124080411251383188681614784307607241134230210517312421587577382431634851833160724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_505 : Fills 4 5 6 2 2 10 6 :=
  check_sound (decodeTree 8 63 5811689478589601237000072398345823795858758854654288864089775650118131222685858662127598881636436327617560747379013916090247594758748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_506 : Fills 8 5 6 3 1 17 16 :=
  @Fills.splitA 4 4 5 6 1 2 1 7 10 10 6 (box_504) (box_505)

private theorem box_507 : Fills 8 6 6 4 3 16 16 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 8 8 8 (box_198) (box_198)

private theorem box_508 : Fills 8 11 6 7 4 13 32 :=
  @Fills.splitB 8 5 6 6 3 4 1 3 13 16 16 (box_506) (box_507)

private theorem box_509 : Fills 8 11 12 9 9 33 30 :=
  @Fills.splitC 8 11 6 6 2 7 5 4 20 13 30 (box_503) (box_508)

private theorem box_510 : Fills 16 11 12 18 0 66 60 :=
  @Fills.splitA 8 8 11 12 9 9 0 33 33 30 30 (box_509) (box_509)

private theorem box_511 : Fills 3 6 6 0 6 6 9 :=
  check_sound (decodeTree 8 63 1900930007446865833851778657810812856192938468199986602191469262727160776058844700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_512 : Fills 4 6 6 3 3 9 6 :=
  check_sound (decodeTree 8 63 7180793453553305620360307201696720937716384766746991867132394727460799152037726926874302987913664751856878626201516591821425025213432617119228323257068542603860).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_513 : Fills 7 6 6 3 3 15 15 :=
  @Fills.splitA 3 4 6 6 0 3 3 6 9 9 6 (box_511) (box_512)

private theorem box_514 : Fills 7 6 12 6 6 30 12 :=
  @Fills.splitC 7 6 6 6 3 3 3 3 15 15 12 (box_513) (box_513)

private theorem box_515 : Fills 7 3 6 1 1 17 9 :=
  check_sound (decodeTree 8 63 535561457933116628803124483056947018861575012139857772272236043136119300372439971380859633556506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_516 : Fills 3 4 6 1 3 7 4 :=
  check_sound (decodeTree 8 63 55079978066129420667670980712090865848671599974768659040885761745940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_517 : Fills 7 4 6 2 2 16 10 :=
  @Fills.splitA 3 4 4 6 1 1 2 7 9 4 6 (box_516) (box_50.swap23)

private theorem box_518 : Fills 7 7 6 3 3 15 19 :=
  @Fills.splitB 7 3 4 6 1 2 1 2 15 9 10 (box_515) (box_517)

private theorem box_519 : Fills 7 7 12 6 6 30 16 :=
  @Fills.splitC 7 7 6 6 3 3 3 3 15 15 16 (box_518) (box_518)

private theorem box_520 : Fills 7 13 12 12 12 24 28 :=
  @Fills.splitB 7 6 7 12 6 6 6 6 24 12 16 (box_514) (box_519)

private theorem box_521 : Fills 4 6 2 0 2 3 11 :=
  check_sound (decodeTree 8 63 91611504950346247537435683694195814908000023059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_522 : Fills 4 6 4 0 4 6 11 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469080017627723808011211513931489040174563859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_523 : Fills 4 6 6 0 6 9 11 :=
  @Fills.splitC 4 6 2 4 0 0 2 4 3 6 11 (box_521) (box_522)

private theorem box_524 : Fills 5 6 6 3 3 12 8 :=
  check_sound (decodeTree 8 63 215101864171825591300054520860319385653421185628020149516048605532951355814686191644785583171390326046500297439095059562513008365390883193930061829674747548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_525 : Fills 9 6 6 3 3 21 19 :=
  @Fills.splitA 4 5 6 6 0 3 3 9 12 11 8 (box_523) (box_524)

private theorem box_526 : Fills 9 6 12 6 6 42 16 :=
  @Fills.splitC 9 6 6 6 3 3 3 3 21 21 16 (box_525) (box_525)

private theorem box_527 : Fills 4 7 6 1 5 7 14 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583694963175918991131947040607786643562860678217320139107109183266878816485177298947085529739177656355974570602050527416703924006970907).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_528 : Fills 5 3 6 1 3 15 3 :=
  check_sound (decodeTree 8 63 260107842296684794930777598159326322008177070269885311411247707701363268804656644867310612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_529 : Fills 5 4 6 1 1 15 7 :=
  check_sound (decodeTree 16 63 14745656555048535047926265942869796390042612259045653571068341364977603419546927561385886581577569059517987147548982128962335466274729984081621797906221466628026597428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_530 : Fills 5 7 6 2 4 14 10 :=
  @Fills.splitB 5 3 4 6 1 1 3 1 14 3 7 (box_528) (box_529)

private theorem box_531 : Fills 9 7 6 3 3 21 24 :=
  @Fills.splitA 4 5 7 6 1 2 3 7 14 14 10 (box_527) (box_530)

private theorem box_532 : Fills 9 7 12 6 6 42 21 :=
  @Fills.splitC 9 7 6 6 3 3 3 3 21 21 21 (box_531) (box_531)

private theorem box_533 : Fills 9 13 12 12 12 36 37 :=
  @Fills.splitB 9 6 7 12 6 6 6 6 36 16 21 (box_526) (box_532)

private theorem box_534 : Fills 16 13 12 24 0 60 65 :=
  @Fills.splitA 7 9 13 12 12 12 0 24 36 28 37 (box_520) (box_533)

private theorem box_535 : Fills 16 24 12 42 0 42 125 :=
  @Fills.splitB 16 11 13 12 18 24 0 0 42 60 65 (box_510) (box_534)

private theorem box_536 : Fills 16 24 24 84 0 84 83 :=
  @Fills.splitC 16 24 12 12 42 42 0 0 42 42 83 (box_535) (box_535)

private theorem box_537 : Fills 16 11 24 36 0 132 42 :=
  @Fills.splitC 16 11 12 12 18 18 0 0 66 66 42 (box_510) (box_510)

private theorem box_538 : Fills 3 7 6 0 4 6 12 :=
  check_sound (decodeTree 8 63 130630900835473409973776836983543053906699933918653063207950295126231033225875046023226610715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_539 : Fills 5 7 6 0 4 16 13 :=
  check_sound (decodeTree 16 63 1168271273395945602613186709837534252303717840768628254218839496515865090404422665753191305540070673690038330659825247315004633454201705876530053452605842845652957440061459328841170965227326611491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_540 : Fills 8 7 6 0 4 22 25 :=
  @Fills.splitA 3 5 7 6 0 0 4 6 16 12 13 (box_538) (box_539)

private theorem box_541 : Fills 8 7 12 5 6 37 20 :=
  @Fills.splitC 8 7 6 6 0 5 4 2 22 15 20 (box_540) (box_442)

private theorem box_542 : Fills 4 4 6 2 2 10 4 :=
  check_sound (decodeTree 8 63 84571212626027426988003896686943408216688548269960945497012784229443128140108234111309864540753098826765490532183693709916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_543 : Fills 4 7 6 3 3 9 8 :=
  @Fills.splitB 4 3 4 6 1 2 1 2 9 4 4 (box_110.swap23) (box_542)

private theorem box_544 : Fills 8 7 6 5 1 17 19 :=
  @Fills.splitA 4 4 7 6 2 3 1 8 9 11 8 (box_123.swap23) (box_543)

private theorem box_545 : Fills 8 7 6 2 5 18 22 :=
  @Fills.splitA 4 4 7 6 1 1 5 9 9 11 11 (box_114.swap23) (box_114.swap23)

private theorem box_546 : Fills 8 7 12 7 6 35 17 :=
  @Fills.splitC 8 7 6 6 5 2 1 5 17 18 17 (box_544) (box_545)

private theorem box_547 : Fills 8 14 12 12 12 30 37 :=
  @Fills.splitB 8 7 7 12 5 7 6 6 30 20 17 (box_541) (box_546)

private theorem box_548 : Fills 16 14 12 24 0 60 74 :=
  @Fills.splitA 8 8 14 12 12 12 0 30 30 37 37 (box_547) (box_547)

private theorem box_549 : Fills 16 14 24 48 0 120 50 :=
  @Fills.splitC 16 14 12 12 24 24 0 0 60 60 50 (box_548) (box_548)

private theorem box_550 : Fills 16 25 24 84 0 84 92 :=
  @Fills.splitB 16 11 14 24 36 48 0 0 84 42 50 (box_537) (box_549)

private theorem box_551 : Fills 16 49 24 168 0 0 175 :=
  @Fills.splitB 16 24 25 24 84 84 0 0 0 83 92 (box_536) (box_550)

private theorem box_552 : Fills 16 7 12 12 0 72 37 :=
  @Fills.splitA 7 9 7 12 6 6 0 30 42 16 21 (box_519) (box_532)

private theorem box_553 : Fills 4 7 6 0 5 10 13 :=
  check_sound (decodeTree 8 63 11943419611520011112855139132777138685233978849188994835711427628380399049464582526181474663138564118090344855378008021613039591017736197659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_554 : Fills 8 7 6 0 5 20 26 :=
  @Fills.splitA 4 4 7 6 0 0 5 10 10 13 13 (box_553) (box_553)

private theorem box_555 : Fills 4 7 7 2 6 9 11 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402533375000955564376064752813010150171390607260828237776709002929195736496386790551318047045026495242847306043977020489276449965148).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_556 : Fills 8 7 7 4 4 18 22 :=
  @Fills.splitA 4 4 7 7 2 2 4 9 9 11 11 (box_555) (box_555)

private theorem box_557 : Fills 8 7 13 4 9 38 22 :=
  @Fills.splitC 8 7 6 7 0 4 5 4 20 18 22 (box_554) (box_556)

private theorem box_558 : Fills 4 4 6 3 0 9 4 :=
  check_sound (decodeTree 8 63 662992972273457644816383434337681571838332199923902167683389511543111246194976004647785259122873671937720508284044948648020).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_559 : Fills 4 7 6 4 1 8 8 :=
  @Fills.splitB 4 3 4 6 1 3 1 0 8 4 4 (box_110.swap23) (box_558)

private theorem box_560 : Fills 8 7 6 5 0 19 18 :=
  @Fills.splitA 4 4 7 6 1 4 0 11 8 10 8 (box_354) (box_559)

private theorem box_561 : Fills 8 7 7 4 4 21 19 :=
  @Fills.splitA 4 4 7 7 2 2 4 10 11 10 9 (box_312) (box_555.swap23)

private theorem box_562 : Fills 8 7 13 9 4 40 14 :=
  @Fills.splitC 8 7 6 7 5 4 0 4 19 21 14 (box_560) (box_561)

private theorem box_563 : Fills 16 7 13 13 0 78 36 :=
  @Fills.splitA 8 8 7 13 4 9 0 38 40 22 14 (box_557) (box_562)

private theorem box_564 : Fills 16 7 25 25 0 150 24 :=
  @Fills.splitC 16 7 12 13 12 13 0 0 72 78 24 (box_552) (box_563)

private theorem box_565 : Fills 8 5 6 2 1 18 18 :=
  @Fills.splitA 4 4 5 6 1 1 1 9 9 9 9 (box_495) (box_495)

private theorem box_566 : Fills 4 5 6 1 5 9 7 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967633141598481194493899987950148036931869806873518869837976036177377053198779547433949125864319887941945372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_567 : Fills 8 5 6 2 4 18 14 :=
  @Fills.splitA 4 4 5 6 1 1 4 9 9 7 7 (box_566) (box_566)

private theorem box_568 : Fills 8 10 6 4 5 16 32 :=
  @Fills.splitB 8 5 5 6 2 2 1 4 16 18 14 (box_565) (box_567)

private theorem box_569 : Fills 8 10 12 8 10 32 28 :=
  @Fills.splitC 8 10 6 6 4 4 5 5 16 16 28 (box_568) (box_568)

private theorem box_570 : Fills 4 5 6 0 4 10 9 :=
  check_sound (decodeTree 8 63 173799629723653356897544968168429563820005127874853889169505621989011876049270169214499289234446309285530271790919789402246456852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_571 : Fills 8 5 6 2 2 20 15 :=
  @Fills.splitA 4 4 5 6 0 2 2 10 10 9 6 (box_570) (box_505)

private theorem box_572 : Fills 4 5 6 2 3 8 7 :=
  check_sound (decodeTree 8 63 215154238421551834301866176914296193917647238064485403024537840302752754639754685645311130291768212360420646544914443549996868785985663427964985125901021268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_573 : Fills 4 5 6 1 4 11 6 :=
  check_sound (decodeTree 8 63 34310611828110202572558861084559990442104173486961204683323327221117357883371772258776431228200980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_574 : Fills 8 5 6 3 2 19 13 :=
  @Fills.splitA 4 4 5 6 2 1 2 8 11 7 6 (box_572) (box_573)

private theorem box_575 : Fills 8 10 6 5 4 17 28 :=
  @Fills.splitB 8 5 5 6 2 3 2 2 17 15 13 (box_571) (box_574)

private theorem box_576 : Fills 8 10 12 10 8 34 23 :=
  @Fills.splitC 8 10 6 6 5 5 4 4 17 17 23 (box_575) (box_575)

private theorem box_577 : Fills 16 10 12 18 0 66 51 :=
  @Fills.splitA 8 8 10 12 8 10 0 32 34 28 23 (box_569) (box_576)

private theorem box_578 : Fills 16 21 12 36 0 48 111 :=
  @Fills.splitB 16 10 11 12 18 18 0 0 48 51 60 (box_577) (box_510)

private theorem box_579 : Fills 7 3 4 2 0 8 9 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740127716701603239446106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_580 : Fills 7 7 4 4 2 6 19 :=
  @Fills.splitB 7 3 4 4 2 2 0 2 6 9 10 (box_579) (box_398.swap23)

private theorem box_581 : Fills 7 3 4 0 0 16 9 :=
  check_sound (decodeTree 16 63 727060581206660751222716495940810802504986481314764082917516443308656206940561378536745729613601746244338219763557031543897270325051442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_582 : Fills 7 3 5 0 3 13 9 :=
  check_sound (decodeTree 8 63 505116918488525317078065521365810557224076262260430936715344649305645761552720992026138).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_583 : Fills 7 3 9 0 3 29 9 :=
  @Fills.splitC 7 3 4 5 0 0 0 3 16 13 9 (box_581) (box_582)

private theorem box_584 : Fills 7 4 4 0 0 14 14 :=
  check_sound (decodeTree 8 63 140394222846752187891399312738097628567698247741573684389653065215920893188882712930441236882039401498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_585 : Fills 7 4 9 2 0 27 12 :=
  @Fills.splitC 7 4 4 5 0 2 0 0 14 13 12 (box_584) (box_276.swap23)

private theorem box_586 : Fills 7 7 9 2 3 27 21 :=
  @Fills.splitB 7 3 4 9 0 2 3 0 27 9 12 (box_583) (box_585)

private theorem box_587 : Fills 7 7 13 6 5 33 17 :=
  @Fills.splitC 7 7 4 9 4 2 2 3 6 27 17 (box_580) (box_586)

private theorem box_588 : Fills 7 3 4 0 2 14 7 :=
  check_sound (decodeTree 8 63 29722495288046650892159728422998270356738789227626317361146491618623269494209562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_589 : Fills 7 7 4 0 2 14 21 :=
  @Fills.splitB 7 3 4 4 0 0 2 0 14 7 14 (box_588) (box_584)

private theorem box_590 : Fills 7 7 3 0 2 10 21 :=
  check_sound (decodeTree 16 63 3433446327850234486335167744135453504914771475401182047982721625277303057215738107283686222750490020864515409953046687185462720660637970293900998532860739604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_591 : Fills 7 3 6 3 0 12 8 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911868938197611715245057364199333884312309671109211112816809230973330049062430099766334297368090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_592 : Fills 7 4 6 4 4 11 6 :=
  check_sound (decodeTree 8 63 7194335398780993813530261471611489017350716047908689300919268833039970342351777973376012042810728103138808195819088476008764268264247537080395343454470637759130).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_593 : Fills 7 7 6 7 4 8 14 :=
  @Fills.splitB 7 3 4 6 3 4 0 4 8 8 6 (box_591) (box_592)

private theorem box_594 : Fills 7 7 9 7 6 18 14 :=
  @Fills.splitC 7 7 3 6 0 7 2 4 10 8 14 (box_590) (box_593)

private theorem box_595 : Fills 7 7 13 7 8 32 14 :=
  @Fills.splitC 7 7 4 9 0 7 2 6 14 18 14 (box_589) (box_594)

private theorem box_596 : Fills 7 14 13 13 13 26 31 :=
  @Fills.splitB 7 7 7 13 6 7 5 8 26 17 14 (box_587) (box_595)

private theorem box_597 : Fills 4 7 5 2 2 7 11 :=
  check_sound (decodeTree 8 63 2529117478460151454809807377384849577943352559372565356485411556177395458823157280610390821020717196753653464467583643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_598 : Fills 5 7 5 1 3 10 15 :=
  check_sound (decodeTree 16 63 328839149066385386689636355338130449992614680485787975579440664546386237724931294790506560661976194201646195681786290680898422908640080136182378092962350837707124035627572310796561258420047314775198117617991972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_599 : Fills 9 7 5 3 1 17 26 :=
  @Fills.splitA 4 5 7 5 2 1 1 7 10 11 15 (box_597) (box_598)

private theorem box_600 : Fills 4 7 4 0 1 8 13 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066654715442657832333616788067326978952834393835590488646691166862605041832157194715541830281798588381683739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_601 : Fills 4 7 8 1 5 13 12 :=
  @Fills.splitC 4 7 4 4 0 1 1 4 8 5 12 (box_600) (box_147)

private theorem box_602 : Fills 5 7 4 1 2 8 15 :=
  check_sound (decodeTree 16 63 1254673606469270094629656446690547629004715301238263358143346009605919137575448116890758911970108830292648746267065097719147423884118391150263925506293331512625079062605903949250987033338813095972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_603 : Fills 5 7 8 2 4 16 14 :=
  @Fills.splitC 5 7 4 4 1 1 2 2 8 8 14 (box_602) (box_602)

private theorem box_604 : Fills 9 7 8 3 3 29 26 :=
  @Fills.splitA 4 5 7 8 1 2 3 13 16 12 14 (box_601) (box_603)

private theorem box_605 : Fills 9 7 13 6 4 46 23 :=
  @Fills.splitC 9 7 5 8 3 3 1 3 17 29 23 (box_599) (box_604)

private theorem box_606 : Fills 5 3 6 0 3 15 5 :=
  check_sound (decodeTree 8 63 7251447488452862773748917833381381002676175098648014984768926249006551093780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_607 : Fills 5 4 6 2 0 13 7 :=
  check_sound (decodeTree 8 63 2527894603226777674828726651658789618045089642778169602879843818507657318997594488675945136855693662388211416956807314).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_608 : Fills 5 7 6 2 3 13 12 :=
  @Fills.splitB 5 3 4 6 0 2 3 0 13 5 7 (box_606) (box_607)

private theorem box_609 : Fills 9 7 6 3 2 24 22 :=
  @Fills.splitA 4 5 7 6 1 2 2 11 13 10 12 (box_354) (box_608)

private theorem box_610 : Fills 4 7 3 0 5 4 12 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211414778327058044034699862509370792865022037542427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_611 : Fills 4 7 7 1 10 9 11 :=
  @Fills.splitC 4 7 3 4 0 1 5 5 4 5 11 (box_610) (box_77)

private theorem box_612 : Fills 5 7 3 0 2 8 13 :=
  check_sound (decodeTree 8 63 27662063921946151975127866438668195902963828216321247130381701345784339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_613 : Fills 5 7 4 3 6 4 10 :=
  check_sound (decodeTree 8 63 27391747425829765777687291215408578276080859041376658061710062343055214432267434879105786032031108683794617595417012296525011639498587501518616939838650459).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_614 : Fills 5 7 7 3 8 12 10 :=
  @Fills.splitC 5 7 3 4 0 3 2 6 8 4 10 (box_612) (box_613)

private theorem box_615 : Fills 9 7 7 4 7 21 21 :=
  @Fills.splitA 4 5 7 7 1 3 7 9 12 11 10 (box_611) (box_614)

private theorem box_616 : Fills 9 7 13 7 9 45 18 :=
  @Fills.splitC 9 7 6 7 3 4 2 7 24 21 18 (box_609) (box_615)

private theorem box_617 : Fills 9 14 13 13 13 39 41 :=
  @Fills.splitB 9 7 7 13 6 7 4 9 39 23 18 (box_605) (box_616)

private theorem box_618 : Fills 16 14 13 26 0 65 72 :=
  @Fills.splitA 7 9 14 13 13 13 0 26 39 31 41 (box_596) (box_617)

private theorem box_619 : Fills 16 21 13 39 0 52 108 :=
  @Fills.splitB 16 7 14 13 13 26 0 0 52 36 72 (box_563) (box_618)

private theorem box_620 : Fills 16 21 25 75 0 100 72 :=
  @Fills.splitC 16 21 12 13 36 39 0 0 48 52 72 (box_578) (box_619)

private theorem box_621 : Fills 16 42 25 150 0 25 144 :=
  @Fills.splitB 16 21 21 25 75 75 0 0 25 72 72 (box_620) (box_620)

private theorem box_622 : Fills 16 49 25 175 0 0 168 :=
  @Fills.splitB 16 7 42 25 25 150 0 0 0 24 144 (box_564) (box_621)

private theorem box_623 : Fills 16 49 49 343 0 0 0 :=
  @Fills.splitC 16 49 24 25 168 175 0 0 0 0 0 (box_551) (box_622)

private theorem box_624 : Fills 2 6 8 1 3 6 5 :=
  check_sound (decodeTree 8 63 662995184700636145861978790981011045661019020160017819598034532258224585114993333103435012021315827957020658585830987249188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_625 : Fills 2 12 8 2 10 5 9 :=
  @Fills.splitB 2 6 6 8 1 1 3 7 5 5 4 (box_624) (box_363.swap23)

private theorem box_626 : Fills 2 7 8 1 8 6 5 :=
  check_sound (decodeTree 8 63 399365808752398911246034465338152776458048458146731894467487034099887978441403233171607804527106662605749266426924112372371346824326118579749924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_627 : Fills 2 13 8 2 15 5 9 :=
  @Fills.splitB 2 6 7 8 1 1 7 8 5 4 5 (box_363.swap23) (box_626)

private theorem box_628 : Fills 2 25 8 4 25 3 18 :=
  @Fills.splitB 2 12 13 8 2 2 10 15 3 9 9 (box_625) (box_627)

private theorem box_629 : Fills 2 5 8 0 3 7 5 :=
  check_sound (decodeTree 8 63 140394691328097261918557656235451458205248072327142140458796532741686304466949986905848480765313660452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_630 : Fills 2 11 8 1 10 6 9 :=
  @Fills.splitB 2 5 6 8 0 1 3 7 6 5 4 (box_629) (box_363.swap23)

private theorem box_631 : Fills 2 5 9 1 3 7 4 :=
  check_sound (decodeTree 8 63 1230677695037739311367097388204030450537851833394928883414871724364746948997823312401205138849728072305802330148).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_632 : Fills 2 6 9 1 8 7 4 :=
  check_sound (decodeTree 8 63 45560682171695507324195792815271608117606017607410098305654553425638523794038699613522614033148689831863542140609476430671180831767076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_633 : Fills 2 11 9 2 11 6 8 :=
  @Fills.splitB 2 5 6 9 1 1 3 8 6 4 4 (box_631) (box_632)

private theorem box_634 : Fills 2 11 17 3 21 12 7 :=
  @Fills.splitC 2 11 8 9 1 2 10 11 6 6 7 (box_630) (box_633)

private theorem box_635 : Fills 2 8 8 1 8 6 6 :=
  check_sound (decodeTree 8 63 1885951709656457419656921832852878847582305611245646127564850911723748717169712544726725461922283374434004940468547201040095732929294620246297978398680492920429200420).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_636 : Fills 2 14 8 2 15 5 10 :=
  @Fills.splitB 2 6 8 8 1 1 7 8 5 4 6 (box_363.swap23) (box_635)

private theorem box_637 : Fills 2 7 9 1 8 7 5 :=
  check_sound (decodeTree 8 63 7194523101337348314658597148274520929624765942291556820121564226533406855820411939363247930096849675066970674594732917968034249820210070624095286478768194831396).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_638 : Fills 2 14 9 2 16 6 10 :=
  @Fills.splitB 2 7 7 9 1 1 8 8 6 5 5 (box_637) (box_637)

private theorem box_639 : Fills 2 14 17 4 31 11 8 :=
  @Fills.splitC 2 14 8 9 2 2 15 16 5 6 8 (box_636) (box_638)

private theorem box_640 : Fills 2 25 17 7 52 8 15 :=
  @Fills.splitB 2 11 14 17 3 4 21 31 8 7 8 (box_634) (box_639)

private theorem box_641 : Fills 2 25 25 11 77 11 11 :=
  @Fills.splitC 2 25 8 17 4 7 25 52 3 8 11 (box_628) (box_640)

private theorem box_642 : Fills 2 50 25 22 154 0 22 :=
  @Fills.splitB 2 25 25 25 11 11 77 77 0 11 11 (box_641) (box_641)

private theorem box_643 : Fills 2 4 9 1 2 7 3 :=
  check_sound (decodeTree 8 63 260605169323664400717032277995214479711860621533798133239750399829127527313736470324985892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_644 : Fills 2 11 9 2 10 6 8 :=
  @Fills.splitB 2 4 7 9 1 1 2 8 6 3 5 (box_643) (box_637)

private theorem box_645 : Fills 2 11 17 3 20 12 7 :=
  @Fills.splitC 2 11 8 9 1 2 10 10 6 6 7 (box_630) (box_644)

private theorem box_646 : Fills 2 25 17 7 51 8 15 :=
  @Fills.splitB 2 11 14 17 3 4 20 31 8 7 8 (box_645) (box_639)

private theorem box_647 : Fills 2 25 25 11 76 11 11 :=
  @Fills.splitC 2 25 8 17 4 7 25 51 3 8 11 (box_628) (box_646)

private theorem box_648 : Fills 2 50 25 22 153 0 22 :=
  @Fills.splitB 2 25 25 25 11 11 76 77 0 11 11 (box_647) (box_641)

private theorem box_649 : Fills 2 50 50 44 307 0 0 :=
  @Fills.splitC 2 50 25 25 22 22 154 153 0 0 0 (box_642) (box_648)

private theorem box_650 : Fills 6 6 4 1 2 9 16 :=
  check_sound (decodeTree 16 63 186116362740177857092034889855279544839337395678257979492110896604870608648522577003712941029804004904288449771115792447536861569129975859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_651 : Fills 6 6 4 1 1 10 16 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534892281291884160894932228848558103780967348868680380424455768329665254890796024666341992437469715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_652 : Fills 6 6 8 2 3 19 15 :=
  @Fills.splitC 6 6 4 4 1 1 2 1 9 10 15 (box_650) (box_651)

private theorem box_653 : Fills 6 6 4 3 2 7 12 :=
  check_sound (decodeTree 8 63 8976888153448006899010515153419713411114261447912577220845562441630698165913483289118169548164264972955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_654 : Fills 6 2 4 0 1 11 5 :=
  check_sound (decodeTree 8 63 91611504950346246428241413216861571469204399634).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_655 : Fills 6 4 4 0 2 11 10 :=
  check_sound (decodeTree 8 63 662992972358834213327960593654472683968463865045608425855754529643780518661743328308677166836450526714100162081083078883346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_656 : Fills 6 6 4 0 3 11 15 :=
  @Fills.splitB 6 2 4 4 0 0 1 2 11 5 10 (box_654) (box_655)

private theorem box_657 : Fills 6 6 8 3 5 18 12 :=
  @Fills.splitC 6 6 4 4 3 0 2 3 7 11 12 (box_653) (box_656)

private theorem box_658 : Fills 6 12 8 5 8 16 27 :=
  @Fills.splitB 6 6 6 8 2 3 3 5 16 15 12 (box_652) (box_657)

private theorem box_659 : Fills 4 6 4 0 2 8 10 :=
  check_sound (decodeTree 8 63 432623100422761695226795491978048823785163343993547026542374636868123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_660 : Fills 8 6 4 0 2 14 23 :=
  @Fills.splitA 4 4 6 4 0 0 2 6 8 13 10 (box_139) (box_659)

private theorem box_661 : Fills 4 6 4 0 3 6 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789600230756916723147178918419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_662 : Fills 8 6 4 1 2 12 22 :=
  @Fills.splitA 4 4 6 4 0 1 2 6 6 12 10 (box_661) (box_116)

private theorem box_663 : Fills 8 6 8 1 4 26 22 :=
  @Fills.splitC 8 6 4 4 0 1 2 2 14 12 22 (box_660) (box_662)

private theorem box_664 : Fills 8 6 4 2 3 10 19 :=
  @Fills.splitA 4 4 6 4 1 1 3 4 6 11 8 (box_111) (box_16)

private theorem box_665 : Fills 8 6 8 5 3 22 16 :=
  @Fills.splitC 8 6 4 4 2 3 3 0 10 12 16 (box_664) (box_460.swap23)

private theorem box_666 : Fills 8 12 8 6 7 21 38 :=
  @Fills.splitB 8 6 6 8 1 5 4 3 21 22 16 (box_663) (box_665)

private theorem box_667 : Fills 14 12 8 11 2 37 65 :=
  @Fills.splitA 6 8 12 8 5 6 2 16 21 27 38 (box_658) (box_666)

private theorem box_668 : Fills 14 12 16 22 4 74 54 :=
  @Fills.splitC 14 12 8 8 11 11 2 2 37 37 54 (box_667) (box_667)

private theorem box_669 : Fills 7 6 5 2 0 13 20 :=
  check_sound (decodeTree 16 63 92559991825012804538951619347579587461717407160190241370449443603713146212713099040463247084394365687684080599516416222064486474345381566372989046028777217101149274266189701954680885655567893611531456216530320887756704985634).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_670 : Fills 7 3 5 1 0 14 10 :=
  check_sound (decodeTree 8 63 1900929795162951729099165582007303017364246769248039528357437019801181655749240914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_671 : Fills 7 4 5 2 5 13 5 :=
  check_sound (decodeTree 8 63 399364537835129418630619434053781519805368706372829430652417208654442261290759557230408820993130988064413686522769061017988386705454090855005210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_672 : Fills 7 7 5 3 5 12 15 :=
  @Fills.splitB 7 3 4 5 1 2 0 5 12 10 5 (box_670) (box_671)

private theorem box_673 : Fills 7 13 5 5 5 10 35 :=
  @Fills.splitB 7 6 7 5 2 3 0 5 10 20 15 (box_669) (box_672)

private theorem box_674 : Fills 14 13 5 10 0 20 70 :=
  @Fills.splitA 7 7 13 5 5 5 0 10 10 35 35 (box_673) (box_673)

private theorem box_675 : Fills 4 6 6 1 4 8 11 :=
  check_sound (decodeTree 8 63 56401204464290099251935945729692509546902793922373299078744165736038464227616105394404174313510886515533092125235776534375795032513503993451012731992985578358300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_676 : Fills 4 6 11 1 7 16 11 :=
  @Fills.splitC 4 6 5 6 0 1 3 4 8 8 11 (box_496.swap23) (box_675)

private theorem box_677 : Fills 4 7 11 3 10 14 10 :=
  @Fills.splitC 4 7 5 6 1 2 6 4 6 8 10 (box_101) (box_123.swap23)

private theorem box_678 : Fills 4 13 11 4 17 13 21 :=
  @Fills.splitB 4 6 7 11 1 3 7 10 13 11 10 (box_676) (box_677)

private theorem box_679 : Fills 5 6 5 0 3 10 15 :=
  check_sound (decodeTree 8 63 616886987732490477209826765441870061775374883433926311077247559243041810393672989905184363233420671023534961980443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_680 : Fills 5 6 5 2 1 12 9 :=
  check_sound (decodeTree 8 63 45549591492338905490506560360636193792402475117817454629827508935964161632269984873336008835773435098634366607261819122809252308734043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_681 : Fills 10 6 5 2 1 22 24 :=
  @Fills.splitA 5 5 6 5 0 2 1 10 12 15 9 (box_679) (box_680)

private theorem box_682 : Fills 5 6 6 3 3 11 9 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708985809482628099354614424982420097716762579038976111408979037936262231159070876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_683 : Fills 5 6 2 0 4 2 14 :=
  check_sound (decodeTree 8 63 432412479309081645684541563202949886312422670503004974613360468915227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_684 : Fills 5 6 4 0 2 9 14 :=
  check_sound (decodeTree 8 63 2527886186050152036933463386279330933010353719590225003059346869855324829125121620734447786425607066714190074453284882).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_685 : Fills 5 6 6 0 6 11 14 :=
  @Fills.splitC 5 6 2 4 0 0 4 2 2 9 14 (box_683) (box_684)

private theorem box_686 : Fills 10 6 6 3 3 22 23 :=
  @Fills.splitA 5 5 6 6 3 0 3 11 11 9 14 (box_682) (box_685)

private theorem box_687 : Fills 10 6 11 5 4 44 21 :=
  @Fills.splitC 10 6 5 6 2 3 1 3 22 22 21 (box_681) (box_686)

private theorem box_688 : Fills 10 7 5 3 2 20 26 :=
  @Fills.splitA 5 5 7 5 2 1 2 10 10 12 14 (box_473) (box_73)

private theorem box_689 : Fills 5 3 6 0 3 13 6 :=
  check_sound (decodeTree 8 63 4080055391858125927111074572949585115582803009728020066735661626460234648724639512061888028).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_690 : Fills 5 4 6 3 1 10 6 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870683350691215488200706240789931268134624268886234177684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_691 : Fills 5 7 6 3 4 10 12 :=
  @Fills.splitB 5 3 4 6 0 3 3 1 10 6 6 (box_689) (box_690)

private theorem box_692 : Fills 5 4 6 0 4 13 8 :=
  check_sound (decodeTree 16 63 4563694001381471871451704270926814970583964690839062698052120555322896338805744799175220384137468826587171056594482622663148818960975275003294515014394583495717905437590198566400351791898755124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_693 : Fills 5 7 6 0 7 13 14 :=
  @Fills.splitB 5 3 4 6 0 0 3 4 13 6 8 (box_689) (box_692)

private theorem box_694 : Fills 10 7 6 3 4 23 26 :=
  @Fills.splitA 5 5 7 6 3 0 4 10 13 12 14 (box_691) (box_693)

private theorem box_695 : Fills 10 7 11 6 6 43 23 :=
  @Fills.splitC 10 7 5 6 3 3 2 4 20 23 23 (box_688) (box_694)

private theorem box_696 : Fills 10 13 11 11 10 38 44 :=
  @Fills.splitB 10 6 7 11 5 6 4 6 38 21 23 (box_687) (box_695)

private theorem box_697 : Fills 14 13 11 15 6 51 65 :=
  @Fills.splitA 4 10 13 11 4 11 6 13 38 21 44 (box_678) (box_696)

private theorem box_698 : Fills 14 13 16 25 6 71 55 :=
  @Fills.splitC 14 13 5 11 10 15 0 6 20 51 55 (box_674) (box_697)

private theorem box_699 : Fills 14 25 16 47 10 49 109 :=
  @Fills.splitB 14 12 13 16 22 25 4 6 49 54 55 (box_668) (box_698)

private theorem box_700 : Fills 7 6 4 2 0 11 18 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534892281291884282074595794198603151782399074581626884554022215723432020945641217848415462976256602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_701 : Fills 3 6 4 0 4 4 9 :=
  check_sound (decodeTree 8 63 29715159312236517684018604599418082533328757974131528631667851586613304391000091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_702 : Fills 7 6 4 0 4 10 20 :=
  @Fills.splitA 3 4 6 4 0 0 4 4 6 9 11 (box_701) (box_522)

private theorem box_703 : Fills 7 6 8 2 4 21 18 :=
  @Fills.splitC 7 6 4 4 2 0 0 4 11 10 18 (box_700) (box_702)

private theorem box_704 : Fills 4 6 4 2 2 6 7 :=
  check_sound (decodeTree 8 63 68185710706523882358694407641995622427267223194512588034251513579675747897627177188836143125019).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_705 : Fills 7 6 4 3 1 10 14 :=
  @Fills.splitA 3 4 6 4 1 2 1 4 6 7 7 (box_516.swap23) (box_704)

private theorem box_706 : Fills 3 6 4 0 6 3 9 :=
  check_sound (decodeTree 8 63 402534476737543879520753730678174649782526313736462406410779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_707 : Fills 7 6 4 1 5 9 16 :=
  @Fills.splitA 3 4 6 4 0 1 5 3 6 9 7 (box_706) (box_160)

private theorem box_708 : Fills 7 6 8 4 6 19 13 :=
  @Fills.splitC 7 6 4 4 3 1 1 5 10 9 13 (box_705) (box_707)

private theorem box_709 : Fills 7 12 8 6 10 17 31 :=
  @Fills.splitB 7 6 6 8 2 4 4 6 17 18 13 (box_703) (box_708)

private theorem box_710 : Fills 7 6 4 2 0 13 15 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990922393648146275116091466569568864521671904159490428732258972657495082836095453530282602775556979068043393626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_711 : Fills 7 6 8 3 5 22 14 :=
  @Fills.splitC 7 6 4 4 2 1 0 5 13 9 14 (box_710) (box_707)

private theorem box_712 : Fills 7 12 8 6 10 19 28 :=
  @Fills.splitB 7 6 6 8 3 3 5 5 19 14 14 (box_711) (box_711)

private theorem box_713 : Fills 14 12 8 12 4 36 59 :=
  @Fills.splitA 7 7 12 8 6 6 4 17 19 31 28 (box_709) (box_712)

private theorem box_714 : Fills 14 12 16 24 8 72 47 :=
  @Fills.splitC 14 12 8 8 12 12 4 4 36 36 47 (box_713) (box_713)

private theorem box_715 : Fills 14 25 16 49 14 47 102 :=
  @Fills.splitB 14 12 13 16 24 25 8 6 47 47 55 (box_714) (box_698)

private theorem box_716 : Fills 14 50 16 96 24 0 211 :=
  @Fills.splitB 14 25 25 16 47 49 10 14 0 109 102 (box_699) (box_715)

private theorem box_717 : Fills 3 6 5 1 3 4 9 :=
  check_sound (decodeTree 8 63 2042016998404901376464710542029018504364047180929815788939643151913858660149661632958193691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_718 : Fills 7 6 5 2 2 14 16 :=
  @Fills.splitA 3 4 6 5 1 1 2 4 10 9 7 (box_717) (box_504.swap23)

private theorem box_719 : Fills 7 12 5 4 4 12 32 :=
  @Fills.splitB 7 6 6 5 2 2 2 2 12 16 16 (box_718) (box_718)

private theorem box_720 : Fills 3 6 5 0 6 7 6 :=
  check_sound (decodeTree 8 63 432412479309081693262975206671715487998364288844265161166234464171547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_721 : Fills 7 6 5 1 5 14 15 :=
  @Fills.splitA 3 4 6 5 0 1 5 7 7 6 9 (box_720) (box_566.swap23)

private theorem box_722 : Fills 7 12 5 3 5 12 35 :=
  @Fills.splitB 7 6 6 5 2 1 0 5 12 20 15 (box_669) (box_721)

private theorem box_723 : Fills 14 12 5 7 1 24 67 :=
  @Fills.splitA 7 7 12 5 4 3 1 12 12 32 35 (box_719) (box_722)

private theorem box_724 : Fills 6 6 5 1 3 12 15 :=
  check_sound (decodeTree 16 63 4563694001381471871453576420721296894676186081037388104753607615595745910766927587575437765742238038032281610252134841076434161727596432938233813889420256589759940893025549584909075065896243251).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_725 : Fills 6 6 6 0 4 16 16 :=
  check_sound (decodeTree 16 63 14745656555048538321261463564381295878352620386289821708219001173032091355235357579949251103866195428607029071296067997903606160751976974629141734120749089708710567988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_726 : Fills 6 6 11 1 7 28 15 :=
  @Fills.splitC 6 6 5 6 1 0 3 4 12 16 15 (box_724) (box_725)

private theorem box_727 : Fills 6 4 5 1 0 13 11 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321481059739885447591211472895746265909139440398506801234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_728 : Fills 6 6 5 1 2 13 15 :=
  @Fills.splitB 6 2 4 5 0 1 2 0 13 4 11 (box_683.swap13.swap12) (box_727)

private theorem box_729 : Fills 6 6 3 3 2 3 13 :=
  check_sound (decodeTree 8 63 130630915423743105269141758482265256730960670913913830359329330729562661362994153897769644763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_730 : Fills 6 6 3 0 1 9 16 :=
  check_sound (decodeTree 16 63 9176654707813355281665143746488616654407613341200681023300735045018420123354435146659941204961792604307507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_731 : Fills 6 6 6 3 3 12 13 :=
  @Fills.splitC 6 6 3 3 3 0 2 1 3 9 13 (box_729) (box_730)

private theorem box_732 : Fills 6 6 11 4 5 25 12 :=
  @Fills.splitC 6 6 5 6 1 3 2 3 13 12 12 (box_728) (box_731)

private theorem box_733 : Fills 6 12 11 5 12 24 27 :=
  @Fills.splitB 6 6 6 11 1 4 7 5 24 15 12 (box_726) (box_732)

private theorem box_734 : Fills 8 6 6 3 3 18 17 :=
  @Fills.splitA 4 4 6 6 3 0 3 9 9 6 11 (box_512) (box_523)

private theorem box_735 : Fills 8 6 11 6 4 34 14 :=
  @Fills.splitC 8 6 5 6 3 3 1 3 16 18 14 (box_506.swap23) (box_734)

private theorem box_736 : Fills 4 6 2 1 0 3 10 :=
  check_sound (decodeTree 8 63 6295515691437418190951637130792550355813140727422622720027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_737 : Fills 4 6 4 2 0 6 9 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911868938197611715245057364199333884312309671109302456712694561257530459918827466725636367343643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_738 : Fills 4 6 6 3 0 9 8 :=
  @Fills.splitC 4 6 2 4 1 2 0 0 3 6 8 (box_736) (box_737)

private theorem box_739 : Fills 4 6 6 0 3 11 11 :=
  check_sound (decodeTree 8 63 820745546142135551331062062751341952183130468898859035186427779291528773270318719992589441696139838143128574154651191170711667423903050118346937316372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_740 : Fills 8 6 6 3 0 20 19 :=
  @Fills.splitA 4 4 6 6 3 0 0 9 11 8 11 (box_738) (box_739)

private theorem box_741 : Fills 8 6 11 5 2 35 17 :=
  @Fills.splitC 8 6 5 6 2 3 2 0 15 20 17 (box_571.swap23) (box_740)

private theorem box_742 : Fills 8 12 11 11 6 29 31 :=
  @Fills.splitB 8 6 6 11 6 5 4 2 29 14 17 (box_735) (box_741)

private theorem box_743 : Fills 14 12 11 16 1 53 58 :=
  @Fills.splitA 6 8 12 11 5 11 1 24 29 27 31 (box_733) (box_742)

private theorem box_744 : Fills 14 12 16 23 2 77 51 :=
  @Fills.splitC 14 12 5 11 7 16 1 1 24 53 51 (box_723) (box_743)

private theorem box_745 : Fills 14 24 16 46 4 54 102 :=
  @Fills.splitB 14 12 12 16 23 23 2 2 54 51 51 (box_744) (box_744)

private theorem box_746 : Fills 6 6 8 2 2 20 15 :=
  @Fills.splitC 6 6 4 4 1 1 1 1 10 10 15 (box_651) (box_651)

private theorem box_747 : Fills 6 6 4 0 2 12 15 :=
  check_sound (decodeTree 16 63 14745656603114541811999017339997092076518848043384726951393293431996564857181633319149824711557609851948492173725203795543274950431860635305376484654344781746064130099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_748 : Fills 6 6 8 3 4 19 12 :=
  @Fills.splitC 6 6 4 4 3 0 2 2 7 12 12 (box_653) (box_747)

private theorem box_749 : Fills 6 12 8 5 6 17 27 :=
  @Fills.splitB 6 6 6 8 2 3 2 4 17 15 12 (box_746) (box_748)

private theorem box_750 : Fills 8 6 8 3 2 26 19 :=
  @Fills.splitC 8 6 4 4 2 1 1 1 12 14 19 (box_117) (box_141)

private theorem box_751 : Fills 2 6 4 1 0 3 5 :=
  check_sound (decodeTree 8 63 6295515691437420978544455289158604135663152423014614315035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_752 : Fills 6 6 4 0 1 13 15 :=
  check_sound (decodeTree 16 63 14745656603114541837615892311273904546167864738181302011081935011639854906933836042721946602023922937328474616269702367033424328746899960275273204535630258945176043556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_753 : Fills 8 6 4 1 0 16 20 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 13 5 15 (box_751) (box_752)

private theorem box_754 : Fills 8 6 8 3 3 26 18 :=
  @Fills.splitC 8 6 4 4 2 1 3 0 10 16 18 (box_664) (box_753)

private theorem box_755 : Fills 8 12 8 6 5 23 37 :=
  @Fills.splitB 8 6 6 8 3 3 2 3 23 19 18 (box_750) (box_754)

private theorem box_756 : Fills 14 12 8 11 0 40 64 :=
  @Fills.splitA 6 8 12 8 5 6 0 17 23 27 37 (box_749) (box_755)

private theorem box_757 : Fills 6 6 5 1 4 11 15 :=
  check_sound (decodeTree 8 63 104494296847676567742054676296806892742649569601930346245036662533766930952828783998902452492398256682637291136282236412581508098109109740239537922579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_758 : Fills 6 6 10 2 7 23 14 :=
  @Fills.splitC 6 6 5 5 1 1 4 3 11 12 14 (box_757) (box_724)

private theorem box_759 : Fills 6 6 10 4 4 21 13 :=
  @Fills.splitC 6 6 4 6 1 3 2 2 9 12 13 (box_650) (box_371.swap23)

private theorem box_760 : Fills 6 12 10 6 11 19 27 :=
  @Fills.splitB 6 6 6 10 2 4 7 4 19 14 13 (box_758) (box_759)

private theorem box_761 : Fills 4 6 4 1 3 4 12 :=
  check_sound (decodeTree 8 63 140394222846497558394357038833693845230425741091890635046777962944624879968031097132845398699878786131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_762 : Fills 8 6 4 2 2 10 21 :=
  @Fills.splitA 4 4 6 4 1 1 2 4 6 12 9 (box_761) (box_50)

private theorem box_763 : Fills 4 6 6 1 1 10 11 :=
  check_sound (decodeTree 8 63 820745546142135561268310204172921796953637297299767656349928667420149784121237351755354853306003356070929468111357743427531686584580535151482752589852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_764 : Fills 8 6 6 2 0 21 21 :=
  @Fills.splitA 4 4 6 6 1 1 0 10 11 11 10 (box_763) (box_763.swap23)

private theorem box_765 : Fills 8 6 10 4 2 31 19 :=
  @Fills.splitC 8 6 4 6 2 2 2 0 10 21 19 (box_762) (box_764)

private theorem box_766 : Fills 8 6 6 2 3 21 17 :=
  @Fills.splitA 4 4 6 6 1 1 3 10 11 9 8 (box_372) (box_675.swap23)

private theorem box_767 : Fills 8 6 10 4 7 31 15 :=
  @Fills.splitC 8 6 4 6 2 2 4 3 10 21 15 (box_197.swap23) (box_766)

private theorem box_768 : Fills 8 12 10 8 9 27 34 :=
  @Fills.splitB 8 6 6 10 4 4 2 7 27 19 15 (box_765) (box_767)

private theorem box_769 : Fills 14 12 10 14 3 46 61 :=
  @Fills.splitA 6 8 12 10 6 8 3 19 27 27 34 (box_760) (box_768)

private theorem box_770 : Fills 14 12 18 25 3 86 50 :=
  @Fills.splitC 14 12 8 10 11 14 0 3 40 46 50 (box_756) (box_769)

private theorem box_771 : Fills 3 6 4 1 3 2 10 :=
  check_sound (decodeTree 8 63 24015486516126356231227365932161492348919607787520076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_772 : Fills 7 6 4 2 2 8 19 :=
  @Fills.splitA 3 4 6 4 1 1 2 2 6 10 9 (box_771) (box_50)

private theorem box_773 : Fills 3 6 4 0 2 5 9 :=
  check_sound (decodeTree 8 63 24003714533209577392167260634594727395999881598971924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_774 : Fills 7 6 4 1 1 11 20 :=
  @Fills.splitA 3 4 6 4 0 1 1 5 6 9 11 (box_773) (box_353.swap23)

private theorem box_775 : Fills 7 6 8 3 3 19 18 :=
  @Fills.splitC 7 6 4 4 2 1 2 1 8 11 18 (box_772) (box_774)

private theorem box_776 : Fills 7 6 4 1 3 10 18 :=
  @Fills.splitA 3 4 6 4 0 1 3 4 6 9 9 (box_701) (box_50)

private theorem box_777 : Fills 7 6 8 2 6 20 17 :=
  @Fills.splitC 7 6 4 4 1 1 3 3 10 10 17 (box_776) (box_776)

private theorem box_778 : Fills 7 12 8 5 9 17 35 :=
  @Fills.splitB 7 6 6 8 3 2 3 6 17 18 17 (box_775) (box_777)

private theorem box_779 : Fills 4 6 4 1 3 8 6 :=
  check_sound (decodeTree 8 63 19267447949827807637145023363169593700680243268978111055224791668531194369858160840480123856606326384231306633299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_780 : Fills 7 6 4 1 3 12 15 :=
  @Fills.splitA 3 4 6 4 0 1 3 4 8 9 6 (box_701) (box_779)

private theorem box_781 : Fills 7 6 4 4 0 10 12 :=
  check_sound (decodeTree 8 63 1520592160646910572805912587579373158687988604269034259671936586228051392613893375282287819598274452220579997703089928255333389255876401306).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_782 : Fills 7 6 8 5 3 22 11 :=
  @Fills.splitC 7 6 4 4 1 4 3 0 12 10 11 (box_780) (box_781)

private theorem box_783 : Fills 4 6 4 0 4 8 8 :=
  check_sound (decodeTree 8 63 662833794083255420507337376963602453667655432744315390642813746368944511357931804436047923967415142398962075645198885078043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_784 : Fills 7 6 4 0 4 12 17 :=
  @Fills.splitA 3 4 6 4 0 0 4 4 8 9 8 (box_701) (box_783)

private theorem box_785 : Fills 7 6 8 2 4 25 15 :=
  @Fills.splitC 7 6 4 4 2 0 0 4 13 12 15 (box_710) (box_784)

private theorem box_786 : Fills 7 12 8 7 7 20 26 :=
  @Fills.splitB 7 6 6 8 5 2 3 4 20 11 15 (box_782) (box_785)

private theorem box_787 : Fills 14 12 8 12 2 37 61 :=
  @Fills.splitA 7 7 12 8 5 7 2 17 20 35 26 (box_778) (box_786)

private theorem box_788 : Fills 6 6 10 4 3 22 13 :=
  @Fills.splitC 6 6 4 6 1 3 1 2 10 12 13 (box_651) (box_371.swap23)

private theorem box_789 : Fills 6 6 4 3 3 6 12 :=
  check_sound (decodeTree 8 63 1882346549987696474856110756560126959577973578148778361173510909798911228832712492917510947985019452703770160788380801498773746406450949986427291729812229292714443347).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_790 : Fills 6 6 6 3 4 12 12 :=
  @Fills.splitC 6 6 2 4 0 3 1 3 6 6 12 (box_369) (box_789)

private theorem box_791 : Fills 6 6 10 3 7 23 12 :=
  @Fills.splitC 6 6 4 6 0 3 3 4 11 12 12 (box_656) (box_790)

private theorem box_792 : Fills 6 12 10 7 10 19 25 :=
  @Fills.splitB 6 6 6 10 4 3 3 7 19 13 12 (box_788) (box_791)

private theorem box_793 : Fills 8 6 4 2 0 14 19 :=
  @Fills.splitA 4 4 6 4 1 1 0 6 8 11 8 (box_353.swap23) (box_140)

private theorem box_794 : Fills 8 6 10 5 3 31 16 :=
  @Fills.splitC 8 6 4 6 2 3 0 3 14 17 16 (box_793) (box_734.swap23)

private theorem box_795 : Fills 8 12 10 9 8 27 32 :=
  @Fills.splitB 8 6 6 10 4 5 5 3 27 16 16 (box_568.swap23) (box_794)

private theorem box_796 : Fills 14 12 10 16 1 46 57 :=
  @Fills.splitA 6 8 12 10 7 9 1 19 27 25 32 (box_792) (box_795)

private theorem box_797 : Fills 14 12 18 28 3 83 45 :=
  @Fills.splitC 14 12 8 10 12 16 2 1 37 46 45 (box_787) (box_796)

private theorem box_798 : Fills 14 24 18 53 6 58 95 :=
  @Fills.splitB 14 12 12 18 25 28 3 3 58 50 45 (box_770) (box_797)

private theorem box_799 : Fills 14 24 34 99 10 112 49 :=
  @Fills.splitC 14 24 16 18 46 53 4 6 54 58 49 (box_745) (box_798)

private theorem box_800 : Fills 3 6 5 1 6 5 6 :=
  check_sound (decodeTree 8 63 29715258255672253675120817509489194169391001931028221393060938585457445516752923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_801 : Fills 4 6 5 1 6 8 7 :=
  check_sound (decodeTree 8 63 215154238621343836790658369980319503538924867972812172665134994340133193851527320299967427442014402414259686287997242161358566573286092285112902409276499475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_802 : Fills 7 6 5 2 5 13 13 :=
  @Fills.splitA 3 4 6 5 1 1 5 5 8 6 7 (box_800) (box_801)

private theorem box_803 : Fills 7 12 5 4 5 11 33 :=
  @Fills.splitB 7 6 6 5 2 2 0 5 11 20 13 (box_669) (box_802)

private theorem box_804 : Fills 14 12 5 8 1 22 66 :=
  @Fills.splitA 7 7 12 5 4 4 1 11 11 33 33 (box_803) (box_803)

private theorem box_805 : Fills 14 12 16 24 2 75 50 :=
  @Fills.splitC 14 12 5 11 8 16 1 1 22 53 50 (box_804) (box_743)

private theorem box_806 : Fills 6 6 4 2 3 7 14 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854199027659707601161928114226742006206754706781192649619137961049636682904014717600285108027987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_807 : Fills 14 6 4 4 1 19 30 :=
  @Fills.splitA 6 8 6 4 2 2 1 7 12 14 16 (box_806) (box_158)

private theorem box_808 : Fills 6 4 4 0 2 9 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789754973261827394582834988562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_809 : Fills 6 4 4 1 2 8 10 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433328269039551976257605104802763251525202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_810 : Fills 6 8 4 1 4 8 22 :=
  @Fills.splitB 6 4 4 4 0 1 2 2 8 12 10 (box_808) (box_809)

private theorem box_811 : Fills 8 4 4 2 0 12 13 :=
  check_sound (decodeTree 16 63 4563832981003446368044087637976746754959989768807062622080612891695600688975786488350401879856996868305991782934939866022037864938699557341007590405336817175368737945587612283415034474887929922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_812 : Fills 8 8 4 4 1 10 24 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 10 13 11 (box_811) (box_21)

private theorem box_813 : Fills 14 8 4 5 0 18 46 :=
  @Fills.splitA 6 8 8 4 1 4 0 8 10 22 24 (box_810) (box_812)

private theorem box_814 : Fills 14 14 4 9 1 14 76 :=
  @Fills.splitB 14 6 8 4 4 5 1 0 14 30 46 (box_807) (box_813)

private theorem box_815 : Fills 6 6 6 0 3 17 16 :=
  check_sound (decodeTree 16 63 4563763618704842851629616019002552357655123453306010823181552748420588484283959831204314701352301104281893853134807170428866363687300207581813779346632319960026024990833039710865909240378695732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_816 : Fills 6 6 12 3 6 29 13 :=
  @Fills.splitC 6 6 6 6 3 0 3 3 12 17 13 (box_731) (box_815)

private theorem box_817 : Fills 4 6 6 0 3 12 10 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118319850320730652107287925492177156955126767857886358307093100429947174661243412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_818 : Fills 8 6 6 3 0 21 18 :=
  @Fills.splitA 4 4 6 6 3 0 0 9 12 8 10 (box_738) (box_817)

private theorem box_819 : Fills 8 6 12 6 3 38 15 :=
  @Fills.splitC 8 6 6 6 3 3 3 0 17 21 15 (box_734.swap23) (box_818)

private theorem box_820 : Fills 14 6 12 9 0 67 28 :=
  @Fills.splitA 6 8 6 12 3 6 0 29 38 13 15 (box_816) (box_819)

private theorem box_821 : Fills 14 14 12 20 2 56 65 :=
  @Fills.splitB 14 6 8 12 9 11 0 2 56 28 37 (box_820) (box_667.swap23)

private theorem box_822 : Fills 14 14 16 29 3 70 56 :=
  @Fills.splitC 14 14 4 12 9 20 1 2 14 56 56 (box_814) (box_821)

private theorem box_823 : Fills 14 26 16 53 5 46 106 :=
  @Fills.splitB 14 12 14 16 24 29 2 3 46 50 56 (box_805) (box_822)

private theorem box_824 : Fills 7 6 9 4 4 24 14 :=
  @Fills.splitC 7 6 4 5 2 2 2 2 10 14 14 (box_517.swap23) (box_718)

private theorem box_825 : Fills 7 3 5 1 1 15 8 :=
  check_sound (decodeTree 16 63 12846007482415929112036289766744091878843094676896304115523008525140393824731690165279954355206016101259826418906416839084904157295177292187724939300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_826 : Fills 7 3 9 2 2 26 7 :=
  @Fills.splitC 7 3 4 5 1 1 1 1 11 15 7 (box_383) (box_825)

private theorem box_827 : Fills 7 4 5 0 2 14 14 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710275181667590834135940163263977972998210646764956817189914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_828 : Fills 7 4 9 0 2 28 14 :=
  @Fills.splitC 7 4 4 5 0 0 0 2 14 14 14 (box_584) (box_827)

private theorem box_829 : Fills 7 7 9 2 4 26 21 :=
  @Fills.splitB 7 3 4 9 2 0 2 2 26 7 14 (box_826) (box_828)

private theorem box_830 : Fills 7 13 9 6 8 22 35 :=
  @Fills.splitB 7 6 7 9 4 2 4 4 22 14 21 (box_824) (box_829)

private theorem box_831 : Fills 7 6 3 1 1 8 19 :=
  check_sound (decodeTree 16 63 765867783495927085477955158396600210887808534777304484319722350195317358988100616044297068494597756279029870815293731497031231965190139031602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_832 : Fills 3 6 6 0 2 8 9 :=
  check_sound (decodeTree 8 63 432412479309081648303552493204243995971466224729929973210052792266772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_833 : Fills 7 6 6 1 1 19 19 :=
  @Fills.splitA 3 4 6 6 0 1 1 8 11 9 10 (box_832) (box_763.swap23)

private theorem box_834 : Fills 7 6 9 2 2 27 18 :=
  @Fills.splitC 7 6 3 6 1 1 1 1 8 19 18 (box_831) (box_833)

private theorem box_835 : Fills 7 4 4 3 3 7 6 :=
  check_sound (decodeTree 8 63 5800446715213800820465583099244862585155112756743592116538064891522314806262928951555638222618165738322200971333281422415600076600922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_836 : Fills 7 7 4 5 3 5 15 :=
  @Fills.splitB 7 3 4 4 2 3 0 3 5 9 6 (box_579) (box_835)

private theorem box_837 : Fills 7 2 5 0 1 19 5 :=
  check_sound (decodeTree 8 63 6293962187644400075485535189216351914485671299594320493594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_838 : Fills 2 5 5 1 0 4 4 :=
  check_sound (decodeTree 8 63 6295515691517581007168709141450837656818879607331963379732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_839 : Fills 5 5 5 0 1 14 10 :=
  check_sound (decodeTree 8 63 2353228146319533640798705680901238962176448422839400874504607011433388835411678560092554406937554254434000916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_840 : Fills 7 5 5 1 0 18 14 :=
  @Fills.splitA 2 5 5 5 1 0 0 4 14 4 10 (box_838) (box_839)

private theorem box_841 : Fills 7 7 5 1 1 18 19 :=
  @Fills.splitB 7 2 5 5 0 1 1 0 18 5 14 (box_837) (box_840)

private theorem box_842 : Fills 7 7 9 6 4 23 14 :=
  @Fills.splitC 7 7 4 5 5 1 3 1 5 18 14 (box_836) (box_841)

private theorem box_843 : Fills 7 13 9 8 6 21 32 :=
  @Fills.splitB 7 6 7 9 2 6 2 4 21 18 14 (box_834) (box_842)

private theorem box_844 : Fills 14 13 9 14 0 43 67 :=
  @Fills.splitA 7 7 13 9 6 8 0 22 21 35 32 (box_830) (box_843)

private theorem box_845 : Fills 3 6 5 1 5 3 9 :=
  check_sound (decodeTree 8 63 432413919125570881807955698983613934560221460501637728529210646618651).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_846 : Fills 7 6 5 2 4 10 18 :=
  @Fills.splitA 3 4 6 5 1 1 4 3 7 9 9 (box_845) (box_566.swap23)

private theorem box_847 : Fills 7 6 9 4 4 21 16 :=
  @Fills.splitC 7 6 4 5 2 2 0 4 11 10 16 (box_700) (box_846)

private theorem box_848 : Fills 7 7 3 1 2 7 23 :=
  check_sound (decodeTree 16 63 966429225168932117203586084818176069144548049576400811419175587223336612932265570983164692821517385973028511930147618345417109902277773844093157763761458632554663142494515).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_849 : Fills 7 3 6 0 3 17 9 :=
  check_sound (decodeTree 8 63 1324053674612064523912982245790458478694027949840214692090890853427466261517295661874623900731121346225759602950749431937042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_850 : Fills 7 7 6 2 3 15 22 :=
  @Fills.splitB 7 3 4 6 0 2 3 0 15 9 13 (box_849) (box_710.swap23)

private theorem box_851 : Fills 7 7 9 3 5 22 21 :=
  @Fills.splitC 7 7 3 6 1 2 2 3 7 15 21 (box_848) (box_850)

private theorem box_852 : Fills 7 13 9 7 9 18 37 :=
  @Fills.splitB 7 6 7 9 4 3 4 5 18 16 21 (box_847) (box_851)

private theorem box_853 : Fills 7 6 4 1 1 13 17 :=
  check_sound (decodeTree 16 63 76567243725420605179115183685334624010683647042571558506713609513434678119099286462006830753470601713511196286878807932162007695569229717047799040018615571180775475442949019763409981471402448741027890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_854 : Fills 7 6 9 3 3 27 15 :=
  @Fills.splitC 7 6 4 5 1 2 1 2 13 14 15 (box_853) (box_718)

private theorem box_855 : Fills 7 3 5 1 2 16 6 :=
  check_sound (decodeTree 8 63 17908650870873527107673561686456977898456328696967460237745187960957258314801558720102309286348733978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_856 : Fills 7 4 5 1 1 16 11 :=
  check_sound (decodeTree 8 63 1230673116894139486074038674806701721051483011542018291904619747685380732098664474499095836738185928789845503002).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_857 : Fills 7 7 5 2 3 15 17 :=
  @Fills.splitB 7 3 4 5 1 1 2 1 15 6 11 (box_855) (box_856)

private theorem box_858 : Fills 7 7 9 5 5 25 14 :=
  @Fills.splitC 7 7 4 5 3 2 2 3 10 15 14 (box_397) (box_857)

private theorem box_859 : Fills 7 13 9 8 8 22 29 :=
  @Fills.splitB 7 6 7 9 3 5 3 5 22 15 14 (box_854) (box_858)

private theorem box_860 : Fills 14 13 9 15 1 40 66 :=
  @Fills.splitA 7 7 13 9 7 8 1 18 22 37 29 (box_852) (box_859)

private theorem box_861 : Fills 14 13 18 29 1 83 52 :=
  @Fills.splitC 14 13 9 9 14 15 0 1 43 40 52 (box_844) (box_860)

private theorem box_862 : Fills 4 6 5 2 4 8 6 :=
  check_sound (decodeTree 8 63 5811689478589601237000072398345823791586768486516887317736210134611134674936302843900747737502171881368512832758883188804322075489371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_863 : Fills 7 6 5 3 3 11 15 :=
  @Fills.splitA 3 4 6 5 1 2 3 3 8 9 6 (box_845) (box_862)

private theorem box_864 : Fills 7 6 9 5 5 21 13 :=
  @Fills.splitC 7 6 4 5 2 3 2 3 10 11 13 (box_517.swap23) (box_863)

private theorem box_865 : Fills 7 7 3 1 1 8 23 :=
  check_sound (decodeTree 16 63 4807429992859034613206593714849875650033698832070496761875605833025332190195608763266715614818320394798105857901083264103232315144848561840455285765395769106416675228093912869176607500579678689427507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_866 : Fills 7 7 9 3 4 23 21 :=
  @Fills.splitC 7 7 3 6 1 2 1 3 8 15 21 (box_865) (box_850)

private theorem box_867 : Fills 7 13 9 8 9 18 34 :=
  @Fills.splitB 7 6 7 9 5 3 5 4 18 13 21 (box_864) (box_866)

private theorem box_868 : Fills 7 4 4 1 1 13 10 :=
  check_sound (decodeTree 8 63 45560530140144398766871649153963284828318332731658331799560104291582397719265684500292339883341421738829664342097380495921229064715354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_869 : Fills 7 7 4 1 3 13 17 :=
  @Fills.splitB 7 3 4 4 0 1 2 1 13 7 10 (box_588) (box_868)

private theorem box_870 : Fills 7 4 5 2 3 14 7 :=
  check_sound (decodeTree 8 63 14785286695591230505392628757986246901290217135109537579959359362976147057110312030700749143415918004468540476514902860684007716648963341323114029885193727047813967450).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_871 : Fills 7 7 5 3 4 13 15 :=
  @Fills.splitB 7 3 4 5 1 2 1 3 13 8 7 (box_825) (box_870)

private theorem box_872 : Fills 7 7 9 4 7 26 14 :=
  @Fills.splitC 7 7 4 5 1 3 3 4 13 13 14 (box_869) (box_871)

private theorem box_873 : Fills 7 13 9 7 10 23 29 :=
  @Fills.splitB 7 6 7 9 3 4 3 7 23 15 14 (box_854) (box_872)

private theorem box_874 : Fills 14 13 9 15 2 41 63 :=
  @Fills.splitA 7 7 13 9 8 7 2 18 23 34 29 (box_867) (box_873)

private theorem box_875 : Fills 14 13 18 30 4 82 48 :=
  @Fills.splitC 14 13 9 9 15 15 2 2 41 41 48 (box_874) (box_874)

private theorem box_876 : Fills 14 26 18 59 5 53 100 :=
  @Fills.splitB 14 13 13 18 29 30 1 4 53 52 48 (box_861) (box_875)

private theorem box_877 : Fills 14 26 34 112 10 99 47 :=
  @Fills.splitC 14 26 16 18 53 59 5 5 46 53 47 (box_823) (box_876)

private theorem box_878 : Fills 14 50 34 211 20 0 96 :=
  @Fills.splitB 14 24 26 34 99 112 10 10 0 49 47 (box_799) (box_877)

private theorem box_879 : Fills 14 50 50 307 44 0 0 :=
  @Fills.splitC 14 50 16 34 96 211 24 20 0 0 0 (box_716) (box_878)

private theorem box_880 : Fills 16 50 50 351 0 0 0 :=
  @Fills.splitA 2 14 50 50 44 307 0 0 0 0 0 (box_649) (box_879)

private theorem box_881 : Fills 4 7 6 1 3 10 12 :=
  check_sound (decodeTree 8 63 14785237343086863599285948427830879053372306986830369235679485187788110778353153122180311088578349170078873448053860569963481408116484314122355741877488706854643982875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_882 : Fills 4 7 6 1 3 9 13 :=
  check_sound (decodeTree 8 63 820745546142135561268310204172921796952582036243559183079895592917834482595007168899191521569990532956525594647097886331697265162666499972196260008539).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_883 : Fills 8 7 6 2 2 19 25 :=
  @Fills.splitA 4 4 7 6 1 1 2 10 9 12 13 (box_881) (box_882)

private theorem box_884 : Fills 4 7 6 2 4 9 10 :=
  @Fills.splitB 4 3 4 6 1 1 2 2 9 4 6 (box_349) (box_116.swap23)

private theorem box_885 : Fills 4 7 6 1 5 9 12 :=
  check_sound (decodeTree 8 63 215153520475590168346545732454653407945771957357967817507014820233280388866102735095530334162683234433822085017853338175869378459389518374433074667276100635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_886 : Fills 8 7 6 3 3 18 22 :=
  @Fills.splitA 4 4 7 6 2 1 3 9 9 10 12 (box_884) (box_885)

private theorem box_887 : Fills 8 14 6 5 5 16 47 :=
  @Fills.splitB 8 7 7 6 2 3 2 3 16 25 22 (box_883) (box_886)

private theorem box_888 : Fills 2 7 6 0 3 6 6 :=
  check_sound (decodeTree 8 63 140360047053668691658996638453584884176311786927771257073282157070182870689989047104962213060998475803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_889 : Fills 6 4 6 2 0 14 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533884755132045435419988273676343490475825978695509413653821899948894392034028153494038689609893229981788).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_890 : Fills 6 7 6 2 1 14 19 :=
  @Fills.splitB 6 3 4 6 0 2 1 0 14 9 10 (box_730.swap23) (box_889)

private theorem box_891 : Fills 8 7 6 2 1 20 25 :=
  @Fills.splitA 2 6 7 6 0 2 1 6 14 6 19 (box_888) (box_890)

private theorem box_892 : Fills 8 14 6 5 5 17 44 :=
  @Fills.splitB 8 7 7 6 2 3 1 4 17 25 19 (box_891) (box_115.swap23)

private theorem box_893 : Fills 16 14 6 10 0 33 91 :=
  @Fills.splitA 8 8 14 6 5 5 0 16 17 47 44 (box_887) (box_892)

private theorem box_894 : Fills 8 15 6 6 5 15 49 :=
  @Fills.splitB 8 7 8 6 3 3 2 3 15 23 26 (box_355) (box_754.swap23)

private theorem box_895 : Fills 4 7 6 0 6 12 10 :=
  @Fills.splitB 4 3 4 6 0 0 3 3 12 4 6 (box_301.swap23) (box_661.swap23)

private theorem box_896 : Fills 8 7 6 2 4 20 21 :=
  @Fills.splitA 4 4 7 6 2 0 4 8 12 11 10 (box_123.swap23) (box_895)

private theorem box_897 : Fills 8 15 6 5 6 17 47 :=
  @Fills.splitB 8 7 8 6 2 3 4 2 17 21 26 (box_896) (box_750.swap23)

private theorem box_898 : Fills 16 15 6 11 0 32 96 :=
  @Fills.splitA 8 8 15 6 6 5 0 15 17 49 47 (box_894) (box_897)

private theorem box_899 : Fills 16 29 6 21 0 22 187 :=
  @Fills.splitB 16 14 15 6 10 11 0 0 22 91 96 (box_893) (box_898)

private theorem box_900 : Fills 16 30 6 22 0 21 192 :=
  @Fills.splitB 16 15 15 6 11 11 0 0 21 96 96 (box_898) (box_898)

private theorem box_901 : Fills 16 59 6 43 0 0 379 :=
  @Fills.splitB 16 29 30 6 21 22 0 0 0 187 192 (box_899) (box_900)

private theorem box_902 : Fills 7 2 13 2 2 38 4 :=
  check_sound (decodeTree 32 63 277274328085561639634094929243438342915085784673566733697895313021480851077917358178932087943673451930301844052339290012022110624294240068463673857676975101367262738847884264685749992459994282425014992073334232557470513095078465515962801468645255153852431471706099545887769796).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_903 : Fills 9 2 6 1 1 21 7 :=
  check_sound (decodeTree 16 63 1017765568461677834736055580320560381054734099760814880043709962821811965157673482529249876093784655141168425444930677814584662442539532506082986962987930473402142141074953764930).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_904 : Fills 9 2 7 1 1 26 7 :=
  check_sound (decodeTree 16 63 1352842486745068068311264041966430214893181384737769685927097842700909525108214474506236479429659287204974329209826732244348855560851599854940907754175314350194977985098305916693046475060621009442624487035804885058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_905 : Fills 9 2 13 2 2 47 6 :=
  @Fills.splitC 9 2 6 7 1 1 1 1 21 26 6 (box_903) (box_904)

private theorem box_906 : Fills 16 2 13 4 0 85 10 :=
  @Fills.splitA 7 9 2 13 2 2 0 38 47 4 6 (box_902) (box_905)

private theorem box_907 : Fills 2 2 13 0 3 10 2 :=
  check_sound (decodeTree 8 63 1650326158438450664850045680930752178742988458845834952722764340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_908 : Fills 12 2 6 1 0 36 9 :=
  check_sound (decodeTree 32 63 6668243361181743812709858241668401743217724635635507687275589603960812883238263355649649222213791571335493024242820246297238414236969915921998064888904309953220683423888726143469891620575176606161653538946165018220158280146867154121815294146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_909 : Fills 5 2 7 1 1 16 3 :=
  check_sound (decodeTree 16 63 9664261904628568890020137143117083693246286907276383492034435744293857839859812864030706785418319018981656690740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_910 : Fills 7 2 7 1 1 21 5 :=
  check_sound (decodeTree 16 63 45638143335290426401840364575029428327385723470572464459695654337971711923100195667759134469097943917417125868556633366103176281587764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_911 : Fills 12 2 7 2 0 37 8 :=
  @Fills.splitA 5 7 2 7 1 1 0 16 21 3 5 (box_909) (box_910)

private theorem box_912 : Fills 12 2 13 3 0 73 7 :=
  @Fills.splitC 12 2 6 7 1 2 0 0 36 37 7 (box_908) (box_911)

private theorem box_913 : Fills 14 2 13 3 0 83 9 :=
  @Fills.splitA 2 12 2 13 0 3 0 10 73 2 7 (box_907) (box_912)

private theorem box_914 : Fills 16 2 13 3 0 93 11 :=
  @Fills.splitA 2 14 2 13 0 3 0 10 83 2 9 (box_907) (box_913)

private theorem box_915 : Fills 16 2 26 7 0 178 7 :=
  @Fills.splitC 16 2 13 13 4 3 0 0 85 93 7 (box_906) (box_914)

private theorem box_916 : Fills 8 2 8 1 1 28 6 :=
  check_sound (decodeTree 32 63 180929941191800414252875413284091633384220694538688369714611003298992455374431689735800757857057455453058630432564746191308165121009284383880180313126828120771638489239825446753152963069034031921747432927661245781860417668).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_917 : Fills 8 2 14 2 2 47 5 :=
  @Fills.splitC 8 2 6 8 1 1 1 1 19 28 5 (box_336.swap23) (box_916)

private theorem box_918 : Fills 16 2 14 4 0 94 10 :=
  @Fills.splitA 8 8 2 14 2 2 0 47 47 5 5 (box_917) (box_917)

private theorem box_919 : Fills 16 2 27 7 0 187 7 :=
  @Fills.splitC 16 2 13 14 3 4 0 0 93 94 7 (box_914) (box_918)

private theorem box_920 : Fills 16 2 53 14 0 365 0 :=
  @Fills.splitC 16 2 26 27 7 7 0 0 178 187 0 (box_915) (box_919)

private theorem box_921 : Fills 5 2 12 1 1 25 4 :=
  check_sound (decodeTree 16 63 11090861228092085426437730341926394990624830898515544250490371246051146728656194060408445699860661477096797940088754898091465703524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_922 : Fills 11 2 6 0 0 36 10 :=
  check_sound (decodeTree 16 63 24392383417489169040335959781074852193471768265499048531166705515559302124433855439987678379859460982222234747091443622162872499139046873100370).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_923 : Fills 11 2 6 1 1 25 9 :=
  check_sound (decodeTree 16 63 3615829656885586886722047518431340115559568697378469388050703555551341683918053579506138732341804377284046138119579682402865838597620844986944412149319153899380818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_924 : Fills 11 2 12 1 1 61 9 :=
  @Fills.splitC 11 2 6 6 0 1 0 1 36 25 9 (box_922) (box_923)

private theorem box_925 : Fills 16 2 12 2 0 86 13 :=
  @Fills.splitA 5 11 2 12 1 1 0 25 61 4 9 (box_921) (box_924)

private theorem box_926 : Fills 2 2 14 0 3 11 2 :=
  check_sound (decodeTree 8 63 432623100477689211086450375286804099905006612429357089625762566132796).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_927 : Fills 14 2 6 1 0 38 12 :=
  check_sound (decodeTree 16 63 361584121312005782262337222808083596322183499140805443941562609433011642641729593824934110778998914532603451029996339463883041743426233313689669070576835821271185373536364204261569893685769066197005513693516690714322727010).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_928 : Fills 7 2 8 1 1 21 6 :=
  check_sound (decodeTree 16 63 12849117080968769106112519707635076615400570431592509289767953856014419945020140940462342464930358645177638991667391627877049572817120013257649553476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_929 : Fills 7 2 8 1 1 25 5 :=
  check_sound (decodeTree 32 63 88820199198136937293593901219507970157659486929678523444305461449851700034839235797822372946286685467959630026732038170978409250948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_930 : Fills 14 2 8 2 0 46 11 :=
  @Fills.splitA 7 7 2 8 1 1 0 21 25 6 5 (box_928) (box_929)

private theorem box_931 : Fills 14 2 14 3 0 84 10 :=
  @Fills.splitC 14 2 6 8 1 2 0 0 38 46 10 (box_927) (box_930)

private theorem box_932 : Fills 16 2 14 3 0 95 12 :=
  @Fills.splitA 2 14 2 14 0 3 0 11 84 2 10 (box_926) (box_931)

private theorem box_933 : Fills 16 2 26 5 0 181 10 :=
  @Fills.splitC 16 2 12 14 2 3 0 0 86 95 10 (box_925) (box_932)

private theorem box_934 : Fills 8 12 6 3 6 18 40 :=
  @Fills.splitB 8 6 6 6 2 1 3 3 18 19 21 (box_373) (box_502.swap23)

private theorem box_935 : Fills 4 6 6 3 3 10 5 :=
  check_sound (decodeTree 8 63 618085034575723363442152179313167824841936737015362754143866905880261028424904208563072796511160141823771436230228).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_936 : Fills 4 6 6 0 6 10 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533902253204593294387805454526110179005854440657631191602598115088129369050165231443276940838371232175644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_937 : Fills 8 6 6 3 3 20 15 :=
  @Fills.splitA 4 4 6 6 3 0 3 10 10 5 10 (box_935) (box_936)

private theorem box_938 : Fills 8 12 6 6 3 17 34 :=
  @Fills.splitB 8 6 6 6 3 3 3 0 17 15 19 (box_937) (box_740)

private theorem box_939 : Fills 16 12 6 9 0 35 74 :=
  @Fills.splitA 8 8 12 6 3 6 0 18 17 40 34 (box_934) (box_938)

private theorem box_940 : Fills 8 6 6 2 0 20 22 :=
  @Fills.splitA 4 4 6 6 1 1 0 10 10 11 11 (box_763) (box_763)

private theorem box_941 : Fills 8 12 6 3 3 19 42 :=
  @Fills.splitB 8 6 6 6 2 1 0 3 19 22 20 (box_940) (box_502)

private theorem box_942 : Fills 16 12 6 6 0 38 84 :=
  @Fills.splitA 8 8 12 6 3 3 0 19 19 42 42 (box_941) (box_941)

private theorem box_943 : Fills 16 24 6 15 0 29 158 :=
  @Fills.splitB 16 12 12 6 9 6 0 0 29 74 84 (box_939) (box_942)

private theorem box_944 : Fills 8 5 4 1 0 13 20 :=
  check_sound (decodeTree 8 63 13756987257755476590783651058235941284995384626656901292103865127402467313727878552370322994502449854935678069526603814022137107606340568768217429108048119378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_945 : Fills 8 5 6 1 1 19 20 :=
  @Fills.splitC 8 5 2 4 0 1 1 0 6 13 20 (box_327) (box_944)

private theorem box_946 : Fills 8 6 6 2 3 18 20 :=
  @Fills.splitA 4 4 6 6 1 1 3 9 9 10 10 (box_372.swap23) (box_372.swap23)

private theorem box_947 : Fills 8 11 6 3 4 17 40 :=
  @Fills.splitB 8 5 6 6 1 2 1 3 17 20 20 (box_945) (box_946)

private theorem box_948 : Fills 4 5 6 1 1 11 8 :=
  check_sound (decodeTree 8 63 173799629723653356897544968168429563820005127874853889169505621989011876049270169955240846511442626155505848039333614424173424724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_949 : Fills 8 5 6 2 0 22 16 :=
  @Fills.splitA 4 4 5 6 1 1 0 11 11 8 8 (box_948) (box_948)

private theorem box_950 : Fills 8 6 6 2 3 22 16 :=
  @Fills.splitA 4 4 6 6 1 1 3 11 11 8 8 (box_675.swap23) (box_675.swap23)

private theorem box_951 : Fills 8 11 6 4 3 20 32 :=
  @Fills.splitB 8 5 6 6 2 2 0 3 20 16 16 (box_949) (box_950)

private theorem box_952 : Fills 16 11 6 7 0 37 72 :=
  @Fills.splitA 8 8 11 6 3 4 0 17 20 40 32 (box_947) (box_951)

private theorem box_953 : Fills 4 5 3 0 0 6 10 :=
  check_sound (decodeTree 8 63 432624544104365360557125553630661667331211493827271174758086111477779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_954 : Fills 4 5 7 1 2 11 9 :=
  @Fills.splitC 4 5 3 4 0 1 0 2 6 5 9 (box_953) (box_80.swap23)

private theorem box_955 : Fills 8 5 7 2 1 22 18 :=
  @Fills.splitA 4 4 5 7 1 1 1 11 11 9 9 (box_954) (box_954)

private theorem box_956 : Fills 8 11 7 4 6 20 36 :=
  @Fills.splitB 8 5 6 7 2 2 1 5 20 18 18 (box_955) (box_545.swap23)

private theorem box_957 : Fills 8 11 14 8 12 40 32 :=
  @Fills.splitC 8 11 7 7 4 4 6 6 20 20 32 (box_956) (box_956)

private theorem box_958 : Fills 8 11 14 12 8 38 27 :=
  @Fills.splitC 8 11 7 7 6 6 4 4 19 19 27 (box_469.swap23) (box_469.swap23)

private theorem box_959 : Fills 16 11 14 20 0 78 59 :=
  @Fills.splitA 8 8 11 14 8 12 0 40 38 32 27 (box_957) (box_958)

private theorem box_960 : Fills 16 11 20 27 0 115 52 :=
  @Fills.splitC 16 11 6 14 7 20 0 0 37 78 52 (box_952) (box_959)

private theorem box_961 : Fills 8 6 9 2 3 31 20 :=
  @Fills.splitC 8 6 4 5 1 1 1 2 14 17 20 (box_141) (box_497.swap23)

private theorem box_962 : Fills 8 13 9 6 6 27 41 :=
  @Fills.splitB 8 6 7 9 2 4 3 3 27 20 21 (box_961) (box_75)

private theorem box_963 : Fills 16 13 9 12 0 54 82 :=
  @Fills.splitA 8 8 13 9 6 6 0 27 27 41 41 (box_962) (box_962)

private theorem box_964 : Fills 3 6 11 0 5 14 9 :=
  check_sound (decodeTree 8 63 2527886186050152036933463386279330933010353719590225018280673607568788471032551558680687531171301915812311071124481580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_965 : Fills 3 7 6 2 7 5 7 :=
  check_sound (decodeTree 8 63 140325872369237564228157995955710750943752009051302949787121956133493352736084446842067457404276974163).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_966 : Fills 3 7 11 4 10 10 5 :=
  @Fills.splitC 3 7 5 6 2 2 3 7 5 5 5 (box_470) (box_965)

private theorem box_967 : Fills 3 13 11 4 15 10 14 :=
  @Fills.splitB 3 6 7 11 0 4 5 10 10 9 5 (box_964) (box_966)

private theorem box_968 : Fills 6 6 5 0 2 13 18 :=
  check_sound (decodeTree 16 63 1168271273922912555262138095247241908686620478712575964594671007461794354988667419056248805642208174241526097183969916382771387025937538956832860993295256763074075259788072494552086119056360935475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_969 : Fills 6 6 6 3 3 10 15 :=
  check_sound (decodeTree 8 63 56401204464290099251935945644398239072268569652351228595972318843267418545621599729611848774411320712618229332170775804164600380762315003430307983580711296541916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_970 : Fills 6 6 11 3 5 23 15 :=
  @Fills.splitC 6 6 5 6 0 3 2 3 13 10 15 (box_968) (box_969)

private theorem box_971 : Fills 4 6 6 2 2 11 7 :=
  check_sound (decodeTree 8 63 215101146198157549546928923381113030316224665485222122365303236175609311046968185712924150881136444264184628693623786235712979688924449240804296985987101268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_972 : Fills 7 6 6 2 2 18 16 :=
  @Fills.splitA 3 4 6 6 0 2 2 7 11 9 7 (box_498) (box_971)

private theorem box_973 : Fills 7 6 11 4 4 32 14 :=
  @Fills.splitC 7 6 5 6 2 2 2 2 14 18 14 (box_718) (box_972)

private theorem box_974 : Fills 13 6 11 7 1 55 29 :=
  @Fills.splitA 6 7 6 11 3 4 1 23 32 15 14 (box_970) (box_973)

private theorem box_975 : Fills 6 7 5 2 3 10 18 :=
  check_sound (decodeTree 8 63 2913167801969367361686018066587823445730875716940105091724919024574098761030794278967643287320701561449065632410444409359005234030797467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_976 : Fills 6 3 6 0 2 14 9 :=
  check_sound (decodeTree 8 63 6295515698004184868660365618030760278947578760885470851612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_977 : Fills 6 4 6 1 3 13 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854199027659707601161928114226742006206754709400924319801674513334699451034364706113040320909844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_978 : Fills 6 7 6 1 5 13 19 :=
  @Fills.splitB 6 3 4 6 0 1 2 3 13 9 10 (box_976) (box_977)

private theorem box_979 : Fills 6 7 11 3 8 23 17 :=
  @Fills.splitC 6 7 5 6 2 1 3 5 10 13 17 (box_975) (box_978)

private theorem box_980 : Fills 7 4 5 0 3 16 11 :=
  check_sound (decodeTree 8 63 11943419611520011112855139132777138684116294195797040005878455618507762136190013013826177078565100507050169395920921741993686450357203194900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_981 : Fills 7 7 5 1 4 15 19 :=
  @Fills.splitB 7 3 4 5 1 0 1 3 15 8 11 (box_825) (box_980)

private theorem box_982 : Fills 7 3 6 2 2 18 5 :=
  check_sound (decodeTree 16 63 3616708351090832104218241762107216470671635254879577156158774873553651266602603520923544872190862962085346497793547179363260164074617484114911718628790422233907250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_983 : Fills 7 7 6 4 2 16 16 :=
  @Fills.splitB 7 3 4 6 2 2 2 0 16 5 11 (box_982) (box_700.swap23)

private theorem box_984 : Fills 7 7 11 5 6 31 15 :=
  @Fills.splitC 7 7 5 6 1 4 4 2 15 16 15 (box_981) (box_983)

private theorem box_985 : Fills 13 7 11 8 3 54 32 :=
  @Fills.splitA 6 7 7 11 3 5 3 23 31 17 15 (box_979) (box_984)

private theorem box_986 : Fills 13 13 11 15 4 47 61 :=
  @Fills.splitB 13 6 7 11 7 8 1 3 47 29 32 (box_974) (box_985)

private theorem box_987 : Fills 16 13 11 19 0 57 75 :=
  @Fills.splitA 3 13 13 11 4 15 0 10 47 14 61 (box_967) (box_986)

private theorem box_988 : Fills 16 13 20 31 0 111 63 :=
  @Fills.splitC 16 13 9 11 12 19 0 0 54 57 63 (box_963) (box_987)

private theorem box_989 : Fills 16 24 20 58 0 84 115 :=
  @Fills.splitB 16 11 13 20 27 31 0 0 84 52 63 (box_960) (box_988)

private theorem box_990 : Fills 16 24 26 73 0 113 100 :=
  @Fills.splitC 16 24 6 20 15 58 0 0 29 84 100 (box_943) (box_989)

private theorem box_991 : Fills 8 9 6 3 3 19 29 :=
  @Fills.splitB 8 4 5 6 1 2 1 2 19 14 15 (box_141.swap23) (box_571)

private theorem box_992 : Fills 8 9 12 6 6 38 26 :=
  @Fills.splitC 8 9 6 6 3 3 3 3 19 19 26 (box_991) (box_991)

private theorem box_993 : Fills 16 9 12 12 0 76 52 :=
  @Fills.splitA 8 8 9 12 6 6 0 38 38 26 26 (box_992) (box_992)

private theorem box_994 : Fills 7 6 4 0 2 13 19 :=
  check_sound (decodeTree 16 63 966429225168932117203562109789309828394912677277294887220099379412212015933825945678545196763983112972964785626196807957267418741282971700652251806439819626569462962540594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_995 : Fills 7 9 4 1 2 12 28 :=
  @Fills.splitB 7 3 6 4 1 0 0 2 12 9 19 (box_395) (box_994)

private theorem box_996 : Fills 7 9 7 1 5 21 28 :=
  @Fills.splitC 7 9 3 4 0 1 3 2 9 12 28 (box_583.swap23) (box_995)

private theorem box_997 : Fills 7 9 7 5 6 14 24 :=
  @Fills.splitB 7 4 5 7 3 2 3 3 14 9 15 (box_399.swap23) (box_857.swap23)

private theorem box_998 : Fills 7 9 14 6 11 35 23 :=
  @Fills.splitC 7 9 7 7 1 5 5 6 21 14 23 (box_996) (box_997)

private theorem box_999 : Fills 5 4 6 2 2 12 6 :=
  check_sound (decodeTree 8 63 8976853977785801908296091778376281760254464936856007896921966715519610337298710967439791237086218642012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1000 : Fills 9 4 6 4 0 19 12 :=
  @Fills.splitA 4 5 4 6 2 2 0 7 12 6 6 (box_704.swap23) (box_999)

private theorem box_1001 : Fills 4 5 6 0 5 8 10 :=
  check_sound (decodeTree 8 63 42970595148771534382100355886418840928531429325655509075692631445542769260277269830702529119909009904847376276339412404133916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1002 : Fills 5 5 6 2 3 13 7 :=
  check_sound (decodeTree 8 63 42391994346311751438979849337957960485505696180871149974257144966534663994629251601755600993129665976218516828611097462924380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1003 : Fills 9 5 6 2 3 21 17 :=
  @Fills.splitA 4 5 5 6 0 2 3 8 13 10 7 (box_1001) (box_1002)

private theorem box_1004 : Fills 9 9 6 6 3 17 29 :=
  @Fills.splitB 9 4 5 6 4 2 0 3 17 12 17 (box_1000) (box_1003)

private theorem box_1005 : Fills 4 4 8 0 4 14 7 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272593573222053459409998455828133775649180324233422318862625273693928108134751079155060086748071352877977334303995162001324733476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1006 : Fills 5 4 8 2 2 18 6 :=
  check_sound (decodeTree 16 63 22696930614099143916760832065103869121211440124363695303536014063124733051452655504489798940121846336208029909488743415434347375483778298397869836247561061963300472661908434540865457190447884265058370038542350533349937476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1007 : Fills 9 4 8 2 2 32 13 :=
  @Fills.splitA 4 5 4 8 0 2 2 14 18 7 6 (box_1005) (box_1006)

private theorem box_1008 : Fills 2 5 8 0 4 8 4 :=
  check_sound (decodeTree 8 63 140360515535522465191838490011678070066886964973699698738331768687519122491932191968568765594297025572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1009 : Fills 7 3 8 2 0 24 8 :=
  check_sound (decodeTree 16 63 52399879477141129780596549540768977311900716494409093390555144539121446316916817958229198352701588405165831752597412636281259876039740000395774118330692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1010 : Fills 7 5 8 3 1 23 13 :=
  @Fills.splitB 7 2 3 8 1 2 1 0 23 5 8 (box_929) (box_1009)

private theorem box_1011 : Fills 9 5 8 3 1 31 17 :=
  @Fills.splitA 2 7 5 8 0 3 1 8 23 4 13 (box_1008) (box_1010)

private theorem box_1012 : Fills 9 9 8 5 3 29 30 :=
  @Fills.splitB 9 4 5 8 2 3 2 1 29 13 17 (box_1007) (box_1011)

private theorem box_1013 : Fills 9 9 14 11 6 46 24 :=
  @Fills.splitC 9 9 6 8 6 5 3 3 17 29 24 (box_1004) (box_1012)

private theorem box_1014 : Fills 16 9 14 17 0 81 47 :=
  @Fills.splitA 7 9 9 14 6 11 0 35 46 23 24 (box_998) (box_1013)

private theorem box_1015 : Fills 16 9 26 29 0 157 35 :=
  @Fills.splitC 16 9 12 14 12 17 0 0 76 81 35 (box_993) (box_1014)

private theorem box_1016 : Fills 8 3 6 1 3 17 9 :=
  check_sound (decodeTree 8 63 2913155669274013930414390280152587067329774514639587881730497214795421924091044355576938684558865449812364491239332446797789570637122586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1017 : Fills 8 3 7 2 1 24 8 :=
  check_sound (decodeTree 16 63 2349118758202542360839267019624437158585438002558148022946628328080463934375868658315346442322600764683632962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1018 : Fills 8 3 13 3 4 41 7 :=
  @Fills.splitC 8 3 6 7 1 2 3 1 17 24 7 (box_1016) (box_1017)

private theorem box_1019 : Fills 8 3 6 2 0 24 7 :=
  check_sound (decodeTree 16 63 14749254855469480803313505773030380420165888794951548733473050767862878056494640887833285288308914215773762893494061245701221769633698539078313603911241725615844667714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1020 : Fills 4 3 7 2 3 9 3 :=
  check_sound (decodeTree 8 63 2043011646719201231508639484408504644802133196753582156958873613291133400650630005963437596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1021 : Fills 8 3 7 2 3 21 7 :=
  @Fills.splitA 4 4 3 7 2 0 3 9 12 3 4 (box_1020) (box_610.swap23)

private theorem box_1022 : Fills 8 3 13 4 3 45 5 :=
  @Fills.splitC 8 3 6 7 2 2 0 3 24 21 5 (box_1019) (box_1021)

private theorem box_1023 : Fills 16 3 13 7 0 86 12 :=
  @Fills.splitA 8 8 3 13 3 4 0 41 45 7 5 (box_1018) (box_1022)

private theorem box_1024 : Fills 5 7 2 1 0 4 15 :=
  check_sound (decodeTree 8 63 1796004297528088774757652373111131330898244754213523547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1025 : Fills 5 7 6 2 2 12 14 :=
  @Fills.splitC 5 7 2 4 1 1 0 2 4 8 14 (box_1024) (box_602)

private theorem box_1026 : Fills 5 7 3 0 3 6 16 :=
  check_sound (decodeTree 16 63 11093399683012235055806619226995498247330124068518827100396146287706993583493476067788416072202101807643397708481668099457245839411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1027 : Fills 5 7 4 2 0 8 14 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725145948536961367649302144589170639719487519592681128091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1028 : Fills 5 7 7 2 3 14 14 :=
  @Fills.splitC 5 7 3 4 0 2 3 0 6 8 14 (box_1026) (box_1027)

private theorem box_1029 : Fills 5 7 13 4 5 26 12 :=
  @Fills.splitC 5 7 6 7 2 2 2 3 12 14 12 (box_1025) (box_1028)

private theorem box_1030 : Fills 5 4 6 0 0 15 10 :=
  check_sound (decodeTree 8 63 152787220221256475736398985409344103557723628762573277433784006967604865242107568751781695508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1031 : Fills 5 4 6 1 3 14 6 :=
  check_sound (decodeTree 8 63 9645473574920104345331043847486985440049824490097874201243815854576810159430223466397149551412783131830994429468).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1032 : Fills 5 8 6 1 3 14 16 :=
  @Fills.splitB 5 4 4 6 0 1 0 3 14 10 6 (box_1030) (box_1031)

private theorem box_1033 : Fills 5 4 7 0 2 15 10 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725146276644235450412003006596997149599750627113566819356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1034 : Fills 5 8 7 2 7 13 15 :=
  @Fills.splitB 5 4 4 7 0 2 2 5 13 10 5 (box_1033) (box_671.swap13)

private theorem box_1035 : Fills 5 8 13 3 10 27 14 :=
  @Fills.splitC 5 8 6 7 1 2 3 7 14 13 14 (box_1032) (box_1034)

private theorem box_1036 : Fills 5 15 13 7 15 23 26 :=
  @Fills.splitB 5 7 8 13 4 3 5 10 23 12 14 (box_1029) (box_1035)

private theorem box_1037 : Fills 5 4 6 1 1 12 9 :=
  check_sound (decodeTree 8 63 1228324556375909709599989033854943819985866515360335075304484270130997940075420901164589653439971705412634890260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1038 : Fills 5 7 6 1 4 12 15 :=
  @Fills.splitB 5 3 4 6 0 1 3 1 12 6 9 (box_689) (box_1037)

private theorem box_1039 : Fills 6 7 6 2 3 14 17 :=
  check_sound (decodeTree 16 63 92559986351111144098513875159156458284838507134990140412575877506831563985878158654401588171115452476885361789778360682569477734321604796970373016169850295211145682314659968404502304113284383277202921218234784187313266692147).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1040 : Fills 11 7 6 3 2 26 32 :=
  @Fills.splitA 5 6 7 6 1 2 2 12 14 15 17 (box_1038) (box_1039)

private theorem box_1041 : Fills 5 7 5 0 4 10 17 :=
  check_sound (decodeTree 8 63 52478965709667878513680430313949875234964878789488945927415193923967028721438003092840685628841316867847610236140201785929426099691930017780058682684443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1042 : Fills 5 7 7 1 5 13 16 :=
  @Fills.splitC 5 7 2 5 1 0 1 4 3 10 16 (box_909.swap23) (box_1041)

private theorem box_1043 : Fills 6 7 3 1 2 7 17 :=
  check_sound (decodeTree 16 63 8345745848069811921822369536283032460974502995580231935433304424911950818607283004520660471859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1044 : Fills 6 7 4 3 0 9 15 :=
  check_sound (decodeTree 8 63 104494296849165133449412127546820349011025210047306670963836707117080852855419404939602380509281052235498095486653701590216935915884827627759998693467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1045 : Fills 6 7 7 4 2 16 14 :=
  @Fills.splitC 6 7 3 4 1 3 2 0 7 9 14 (box_1043) (box_1044)

private theorem box_1046 : Fills 11 7 7 5 1 29 30 :=
  @Fills.splitA 5 6 7 7 1 4 1 13 16 16 14 (box_1042) (box_1045)

private theorem box_1047 : Fills 11 7 13 8 3 55 27 :=
  @Fills.splitC 11 7 6 7 3 5 2 1 26 29 27 (box_1040) (box_1046)

private theorem box_1048 : Fills 5 8 6 2 0 13 17 :=
  @Fills.splitB 5 4 4 6 0 2 0 0 13 10 7 (box_1030) (box_607)

private theorem box_1049 : Fills 6 4 6 0 1 18 11 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918311849899733633894572348848941157276381030129816355551199122306454414406077623775603865586800938759668108924763185683734461358428581992948689793393097048099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1050 : Fills 6 8 6 0 2 18 22 :=
  @Fills.splitB 6 4 4 6 0 0 1 1 18 11 11 (box_1049) (box_1049)

private theorem box_1051 : Fills 11 8 6 2 0 31 39 :=
  @Fills.splitA 5 6 8 6 2 0 0 13 18 17 22 (box_1048) (box_1050)

private theorem box_1052 : Fills 5 4 7 0 5 13 9 :=
  check_sound (decodeTree 8 63 13757039529711356429620892874096624095707797872061078724277782284440530727808328705654762022231611935206314453195900992276954710053664022499617041722200634388).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1053 : Fills 5 4 7 1 3 12 9 :=
  check_sound (decodeTree 8 63 5800598715115321976190914239755633711520336942861467953357111924568190896788354476656928529421049364414870381426265077518900912542748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1054 : Fills 5 8 7 1 8 12 18 :=
  @Fills.splitB 5 4 4 7 0 1 5 3 12 9 9 (box_1052) (box_1053)

private theorem box_1055 : Fills 6 4 3 0 0 9 12 :=
  check_sound (decodeTree 16 63 18350789702623908523216865444116885809411085967974851080348387413488307547218997188931992133350696423010354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1056 : Fills 6 4 4 1 2 7 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338902863597483747176386573133859664978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1057 : Fills 6 4 7 1 2 16 11 :=
  @Fills.splitC 6 4 3 4 0 1 0 2 9 7 11 (box_1055) (box_1056)

private theorem box_1058 : Fills 6 4 7 3 3 14 7 :=
  check_sound (decodeTree 8 63 27391747425829765777687291215408578276080859041376655822001498160518694622918155697953057067716428030744575674013647417491382353699499350154950983136670300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1059 : Fills 6 8 7 4 5 13 18 :=
  @Fills.splitB 6 4 4 7 1 3 2 3 13 11 7 (box_1057) (box_1058)

private theorem box_1060 : Fills 11 8 7 5 4 25 36 :=
  @Fills.splitA 5 6 8 7 1 4 4 12 13 18 18 (box_1054) (box_1059)

private theorem box_1061 : Fills 11 8 13 7 4 56 34 :=
  @Fills.splitC 11 8 6 7 2 5 0 4 31 25 34 (box_1051) (box_1060)

private theorem box_1062 : Fills 11 15 13 15 7 48 61 :=
  @Fills.splitB 11 7 8 13 8 7 3 4 48 27 34 (box_1047) (box_1061)

private theorem box_1063 : Fills 16 15 13 22 0 71 87 :=
  @Fills.splitA 5 11 15 13 7 15 0 23 48 26 61 (box_1036) (box_1062)

private theorem box_1064 : Fills 16 18 13 29 0 64 99 :=
  @Fills.splitB 16 3 15 13 7 22 0 0 64 12 87 (box_1023) (box_1063)

private theorem box_1065 : Fills 16 18 26 58 0 128 70 :=
  @Fills.splitC 16 18 13 13 29 29 0 0 64 64 70 (box_1064) (box_1064)

private theorem box_1066 : Fills 16 27 26 87 0 99 105 :=
  @Fills.splitB 16 9 18 26 29 58 0 0 99 35 70 (box_1015) (box_1065)

private theorem box_1067 : Fills 16 51 26 160 0 26 205 :=
  @Fills.splitB 16 24 27 26 73 87 0 0 26 100 105 (box_990) (box_1066)

private theorem box_1068 : Fills 16 53 26 165 0 21 215 :=
  @Fills.splitB 16 2 51 26 5 160 0 0 21 10 205 (box_933) (box_1067)

private theorem box_1069 : Fills 4 3 6 0 0 12 6 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753374784454159456718960498878266246012758663979036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1070 : Fills 4 7 6 3 0 9 10 :=
  @Fills.splitB 4 3 4 6 0 3 0 0 9 6 4 (box_1069) (box_558)

private theorem box_1071 : Fills 4 7 6 0 3 12 12 :=
  @Fills.splitB 4 3 4 6 0 0 0 3 12 6 6 (box_1069) (box_661.swap23)

private theorem box_1072 : Fills 8 7 6 3 0 21 22 :=
  @Fills.splitA 4 4 7 6 3 0 0 9 12 10 12 (box_1070) (box_1071)

private theorem box_1073 : Fills 8 7 13 7 4 40 18 :=
  @Fills.splitC 8 7 6 7 3 4 0 4 21 19 18 (box_1072) (box_561.swap23)

private theorem box_1074 : Fills 8 7 6 1 4 21 23 :=
  @Fills.splitA 4 4 7 6 0 1 4 10 11 13 10 (box_553) (box_354)

private theorem box_1075 : Fills 3 7 7 2 4 8 7 :=
  check_sound (decodeTree 8 63 582836991200471788897147093618389514038383152936900164945678323747410559961934271980700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1076 : Fills 5 7 7 1 5 15 14 :=
  @Fills.splitC 5 7 3 4 1 0 3 2 5 10 14 (box_134) (box_1033.swap23)

private theorem box_1077 : Fills 8 7 7 3 3 23 21 :=
  @Fills.splitA 3 5 7 7 2 1 3 8 15 7 14 (box_1075) (box_1076)

private theorem box_1078 : Fills 8 7 13 4 7 44 20 :=
  @Fills.splitC 8 7 6 7 1 3 4 3 21 23 20 (box_1074) (box_1077)

private theorem box_1079 : Fills 16 7 13 11 0 84 38 :=
  @Fills.splitA 8 8 7 13 7 4 0 40 44 18 20 (box_1073) (box_1078)

private theorem box_1080 : Fills 8 10 6 3 2 20 33 :=
  @Fills.splitB 8 4 6 6 1 2 2 0 20 12 21 (box_662.swap23) (box_764)

private theorem box_1081 : Fills 8 10 7 3 5 22 33 :=
  @Fills.splitB 8 5 5 7 2 1 3 2 22 15 18 (box_74.swap23) (box_482.swap23)

private theorem box_1082 : Fills 8 10 13 6 7 42 30 :=
  @Fills.splitC 8 10 6 7 3 3 2 5 20 22 30 (box_1080) (box_1081)

private theorem box_1083 : Fills 2 6 6 1 0 5 5 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753340731216241300457423373836463911964738981834780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1084 : Fills 6 6 3 0 0 9 18 :=
  check_sound (decodeTree 16 63 1453899348824572977999926805302237543419913976556000747887834170565293343958724432022787571036200333666265653313464352400171120095461427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1085 : Fills 6 6 3 0 1 8 18 :=
  check_sound (decodeTree 8 63 113409550037224443206649076047439092607586101867269628830279615838990118924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1086 : Fills 6 6 6 0 1 17 18 :=
  @Fills.splitC 6 6 3 3 0 0 0 1 9 8 18 (box_1084) (box_1085)

private theorem box_1087 : Fills 8 6 6 1 0 22 23 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 17 5 18 (box_1083) (box_1086)

private theorem box_1088 : Fills 8 10 6 2 2 21 35 :=
  @Fills.splitB 8 4 6 6 1 1 2 0 21 12 23 (box_662.swap23) (box_1087)

private theorem box_1089 : Fills 4 5 7 1 3 9 10 :=
  check_sound (decodeTree 8 63 398614111360625133195852401995539651105537575622425690928416748911310333720956835902245797941716669820002189162643894802948834229193583524168732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1090 : Fills 4 5 7 1 3 13 7 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118320175904957027675311829337723942807225138608282129920690733460044694348747356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1091 : Fills 8 5 7 2 2 22 17 :=
  @Fills.splitA 4 4 5 7 1 1 2 9 13 10 7 (box_1089) (box_1090)

private theorem box_1092 : Fills 4 5 7 1 4 8 10 :=
  check_sound (decodeTree 8 63 398614111360625133195852401995539651105537575622425690928416748911310333720956849066282256481421270871254560854242612090259791670116364700988956).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1093 : Fills 4 5 7 2 3 13 5 :=
  check_sound (decodeTree 8 63 2357807291319745496529206006291075991982560117989774961296363554298669283468932885125820779115529717513045596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1094 : Fills 8 5 7 3 2 21 15 :=
  @Fills.splitA 4 4 5 7 1 2 2 8 13 10 5 (box_1092) (box_1093)

private theorem box_1095 : Fills 8 10 7 5 4 19 32 :=
  @Fills.splitB 8 5 5 7 2 3 2 2 19 17 15 (box_1091) (box_1094)

private theorem box_1096 : Fills 8 10 13 7 6 40 30 :=
  @Fills.splitC 8 10 6 7 2 5 2 4 21 19 30 (box_1088) (box_1095)

private theorem box_1097 : Fills 16 10 13 13 0 82 60 :=
  @Fills.splitA 8 8 10 13 6 7 0 42 40 30 30 (box_1082) (box_1096)

private theorem box_1098 : Fills 16 17 13 24 0 71 98 :=
  @Fills.splitB 16 7 10 13 11 13 0 0 71 38 60 (box_1079) (box_1097)

private theorem box_1099 : Fills 8 8 7 2 4 24 26 :=
  @Fills.splitB 8 4 4 7 1 1 2 2 24 13 13 (box_427.swap23) (box_427.swap23)

private theorem box_1100 : Fills 4 4 7 0 4 10 8 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590675949036758466881123514104859717138562595566610138140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1101 : Fills 8 4 7 1 3 23 13 :=
  @Fills.splitA 4 4 4 7 0 1 3 10 13 8 5 (box_1100) (box_96.swap23)

private theorem box_1102 : Fills 4 4 7 3 2 11 3 :=
  check_sound (decodeTree 8 63 84407608886450191791890875028249104980264558905496241182617167015422132508494400805514512032461845856933677252093971911260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1103 : Fills 8 4 7 5 0 19 9 :=
  @Fills.splitA 4 4 4 7 2 3 0 8 11 6 3 (box_146.swap23) (box_1102)

private theorem box_1104 : Fills 8 8 7 6 3 18 22 :=
  @Fills.splitB 8 4 4 7 1 5 3 0 18 13 9 (box_1101) (box_1103)

private theorem box_1105 : Fills 8 8 14 8 7 42 20 :=
  @Fills.splitC 8 8 7 7 2 6 4 3 24 18 20 (box_1099) (box_1104)

private theorem box_1106 : Fills 8 8 4 2 2 12 27 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 12 16 11 (box_32.swap23) (box_21)

private theorem box_1107 : Fills 8 8 4 2 3 11 27 :=
  @Fills.splitB 8 4 4 4 0 2 2 1 11 15 12 (box_14) (box_21.swap23)

private theorem box_1108 : Fills 8 8 8 4 5 23 25 :=
  @Fills.splitC 8 8 4 4 2 2 2 3 12 11 25 (box_1106) (box_1107)

private theorem box_1109 : Fills 8 8 14 7 8 41 22 :=
  @Fills.splitC 8 8 6 8 3 4 3 5 18 23 22 (box_754.swap23) (box_1108)

private theorem box_1110 : Fills 16 8 14 15 0 83 42 :=
  @Fills.splitA 8 8 8 14 8 7 0 42 41 20 22 (box_1105) (box_1109)

private theorem box_1111 : Fills 4 4 7 0 3 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481451929869528123507455941118468992138656639889744432145451305994822242844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1112 : Fills 8 4 7 2 1 21 14 :=
  @Fills.splitA 4 4 4 7 0 2 1 11 10 8 6 (box_1111) (box_86.swap23)

private theorem box_1113 : Fills 8 9 7 3 6 20 30 :=
  @Fills.splitB 8 4 5 7 2 1 1 5 20 14 16 (box_1112) (box_408.swap23)

private theorem box_1114 : Fills 8 9 14 7 9 41 26 :=
  @Fills.splitC 8 9 7 7 4 3 3 6 21 20 26 (box_75.swap23) (box_1113)

private theorem box_1115 : Fills 8 9 7 4 5 20 28 :=
  @Fills.splitB 8 4 5 7 1 3 3 2 20 13 15 (box_1101) (box_1094)

private theorem box_1116 : Fills 8 5 7 4 0 22 14 :=
  @Fills.splitA 4 4 5 7 2 2 0 11 11 7 7 (box_597.swap23) (box_597.swap23)

private theorem box_1117 : Fills 8 9 7 5 2 21 27 :=
  @Fills.splitB 8 4 5 7 1 4 2 0 21 13 14 (box_427.swap23) (box_1116)

private theorem box_1118 : Fills 8 9 14 9 7 41 23 :=
  @Fills.splitC 8 9 7 7 4 5 5 2 20 21 23 (box_1115) (box_1117)

private theorem box_1119 : Fills 16 9 14 16 0 82 49 :=
  @Fills.splitA 8 8 9 14 7 9 0 41 41 26 23 (box_1114) (box_1118)

private theorem box_1120 : Fills 16 17 14 31 0 67 91 :=
  @Fills.splitB 16 8 9 14 15 16 0 0 67 42 49 (box_1110) (box_1119)

private theorem box_1121 : Fills 16 17 27 55 0 138 67 :=
  @Fills.splitC 16 17 13 14 24 31 0 0 71 67 67 (box_1098) (box_1120)

private theorem box_1122 : Fills 8 8 3 0 1 11 32 :=
  check_sound (decodeTree 32 63 6210285575298353855227919520805152290606609554047431663580747327031755702073590018642744216097448680394522534187720333734194808799539769972836111613473356574418305353086022301643429787881912512805831004372361429997422392611507798052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1123 : Fills 8 4 3 0 0 12 16 :=
  check_sound (decodeTree 16 63 57603673885609175911261879615800901992167644859118585072499497269752370158172424989330824416259340167232791512698187525977313211746924727617752835427989317144305730).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1124 : Fills 8 4 3 1 0 11 13 :=
  check_sound (decodeTree 8 63 2042508477457012118437496767133531188394682412198117871466319390405263103135296761952335386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1125 : Fills 8 8 3 1 0 11 29 :=
  @Fills.splitB 8 4 4 3 0 1 0 0 11 16 13 (box_1123) (box_1124)

private theorem box_1126 : Fills 16 8 3 1 0 22 61 :=
  @Fills.splitA 8 8 8 3 0 1 0 11 11 32 29 (box_1122) (box_1125)

private theorem box_1127 : Fills 8 9 3 3 0 10 24 :=
  check_sound (decodeTree 16 63 328839129619180227498317783343229513964869708787647377684532853849101994634953412250614908002470502124469739111444181096125920511538095236589546003562458909072294332156450236656193076095743990483093440411730227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1128 : Fills 8 9 3 0 3 10 34 :=
  check_sound (decodeTree 32 63 8863598852964942927914023510436142218516674189123915789830964875686544212499704275637171296249316820943855753920166485382112877186813455246486700170572038416266735334741050705383273694415828928412026713108909760830811196677899988445916495534028750114917689103121228423948697731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1129 : Fills 16 9 3 3 0 20 58 :=
  @Fills.splitA 8 8 9 3 3 0 0 10 10 24 34 (box_1127) (box_1128)

private theorem box_1130 : Fills 16 17 3 4 0 19 119 :=
  @Fills.splitB 16 8 9 3 1 3 0 0 19 61 58 (box_1126) (box_1129)

private theorem box_1131 : Fills 8 8 10 5 6 29 24 :=
  @Fills.splitC 8 8 4 6 2 3 2 4 12 17 24 (box_1106) (box_380)

private theorem box_1132 : Fills 8 4 5 0 2 21 12 :=
  check_sound (decodeTree 16 63 21551763144411886589642831097889369908466325027986232198622577787230691677950284943336954659288995900027915728059498059246486485862034255009805876527125578585058581978207558899838802573175702364643147218919090585666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1133 : Fills 8 8 5 1 2 20 25 :=
  @Fills.splitB 8 4 4 5 0 1 2 0 20 12 13 (box_1132) (box_944.swap23)

private theorem box_1134 : Fills 4 4 5 2 0 7 6 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211313443740886408938701761143298241199397789089812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1135 : Fills 8 4 5 2 0 15 14 :=
  @Fills.splitA 4 4 4 5 0 2 0 8 7 8 6 (box_211) (box_1134)

private theorem box_1136 : Fills 4 4 5 1 5 6 5 :=
  check_sound (decodeTree 8 63 260598370227213913725657285500695717586098245978690509623732546272735410326010529661432852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1137 : Fills 8 4 5 3 3 14 7 :=
  @Fills.splitA 4 4 4 5 2 1 3 8 6 2 5 (box_175.swap23) (box_1136)

private theorem box_1138 : Fills 8 8 5 5 3 12 21 :=
  @Fills.splitB 8 4 4 5 2 3 0 3 12 14 7 (box_1135) (box_1137)

private theorem box_1139 : Fills 8 8 10 6 5 32 20 :=
  @Fills.splitC 8 8 5 5 1 5 2 3 20 12 20 (box_1133) (box_1138)

private theorem box_1140 : Fills 16 8 10 11 0 61 44 :=
  @Fills.splitA 8 8 8 10 5 6 0 29 32 24 20 (box_1131) (box_1139)

private theorem box_1141 : Fills 8 9 5 2 2 16 32 :=
  @Fills.splitB 8 4 5 5 0 2 1 1 16 16 16 (box_413) (box_221)

private theorem box_1142 : Fills 8 9 10 4 4 32 30 :=
  @Fills.splitC 8 9 5 5 2 2 2 2 16 16 30 (box_1141) (box_1141)

private theorem box_1143 : Fills 16 9 10 8 0 64 60 :=
  @Fills.splitA 8 8 9 10 4 4 0 32 32 30 30 (box_1142) (box_1142)

private theorem box_1144 : Fills 16 17 10 19 0 53 104 :=
  @Fills.splitB 16 8 9 10 11 8 0 0 53 44 60 (box_1140) (box_1143)

private theorem box_1145 : Fills 4 3 6 0 3 8 6 :=
  check_sound (decodeTree 8 63 6295515691517581007168709091357037939768289365101329851932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1146 : Fills 4 7 6 1 8 7 12 :=
  @Fills.splitB 4 3 4 6 0 1 3 5 7 6 6 (box_1145) (box_160.swap23)

private theorem box_1147 : Fills 8 7 6 3 6 15 21 :=
  @Fills.splitA 4 4 7 6 2 1 6 8 7 9 12 (box_348) (box_1146)

private theorem box_1148 : Fills 8 7 11 5 7 33 19 :=
  @Fills.splitC 8 7 5 6 2 3 1 6 18 15 19 (box_955.swap23) (box_1147)

private theorem box_1149 : Fills 16 7 11 12 0 63 37 :=
  @Fills.splitA 8 8 7 11 5 7 0 33 30 19 18 (box_1148) (box_479)

private theorem box_1150 : Fills 4 5 5 1 2 4 12 :=
  check_sound (decodeTree 8 63 36803503153872261808933478107476363095129663045041263416699264014654949023004310838184928054962459937186324).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1151 : Fills 8 5 5 2 1 13 19 :=
  @Fills.splitA 4 4 5 5 1 1 1 4 9 12 7 (box_1150) (box_220.swap23)

private theorem box_1152 : Fills 8 10 5 3 4 12 37 :=
  @Fills.splitB 8 5 5 5 2 1 1 3 12 19 18 (box_1151) (box_256)

private theorem box_1153 : Fills 8 4 6 1 1 18 16 :=
  check_sound (decodeTree 16 63 361584101106922267624442846402068126988596243701302689929232946341955801790651881045488084345422382352722806430430061534787276169392063665168700311854475121280029709276547128916629651905668437677128637526433480169356828738).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1154 : Fills 8 10 6 3 4 16 37 :=
  @Fills.splitB 8 4 6 6 1 2 1 3 16 16 21 (box_1153) (box_766.swap23)

private theorem box_1155 : Fills 8 10 11 6 8 28 34 :=
  @Fills.splitC 8 10 5 6 3 3 4 4 12 16 34 (box_1152) (box_1154)

private theorem box_1156 : Fills 8 10 6 4 4 18 30 :=
  @Fills.splitB 8 5 5 6 2 2 2 2 18 15 15 (box_571) (box_571)

private theorem box_1157 : Fills 8 10 11 8 6 33 26 :=
  @Fills.splitC 8 10 5 6 4 4 2 4 15 18 26 (box_298) (box_1156)

private theorem box_1158 : Fills 16 10 11 14 0 61 60 :=
  @Fills.splitA 8 8 10 11 6 8 0 28 33 34 26 (box_1155) (box_1157)

private theorem box_1159 : Fills 16 17 11 26 0 49 97 :=
  @Fills.splitB 16 7 10 11 12 14 0 0 49 37 60 (box_1149) (box_1158)

private theorem box_1160 : Fills 16 17 21 45 0 102 78 :=
  @Fills.splitC 16 17 10 11 19 26 0 0 53 49 78 (box_1144) (box_1159)

private theorem box_1161 : Fills 16 17 24 49 0 121 74 :=
  @Fills.splitC 16 17 3 21 4 45 0 0 19 102 74 (box_1130) (box_1160)

private theorem box_1162 : Fills 16 17 27 53 0 140 70 :=
  @Fills.splitC 16 17 3 24 4 49 0 0 19 121 70 (box_1130) (box_1161)

private theorem box_1163 : Fills 8 10 3 0 2 11 38 :=
  check_sound (decodeTree 32 63 9076308209861679345706040445753672836303004273165652019852198914471422745081079149238960749020838421562478664669103731631542355065800822251911085723660520312091607873144407183880774058360263983132737008800958137328509156933795626762176211218695016622323373996695016746813557342371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1164 : Fills 8 5 3 1 0 11 17 :=
  check_sound (decodeTree 16 63 12197866345276268386621798131795847933257863484189279394912353407153524373489941904820235281469357107090912704448777606216398495645748533211186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1165 : Fills 8 10 3 2 0 10 34 :=
  @Fills.splitB 8 5 5 3 1 1 0 0 10 17 17 (box_1164) (box_1164)

private theorem box_1166 : Fills 16 10 3 2 0 21 72 :=
  @Fills.splitA 8 8 10 3 0 2 0 11 10 38 34 (box_1163) (box_1165)

private theorem box_1167 : Fills 16 19 3 5 0 18 130 :=
  @Fills.splitB 16 9 10 3 3 2 0 0 18 58 72 (box_1129) (box_1166)

private theorem box_1168 : Fills 8 9 7 5 4 20 26 :=
  @Fills.splitB 8 4 5 7 2 3 0 4 20 14 12 (box_69.swap23) (box_102.swap23)

private theorem box_1169 : Fills 16 9 7 9 0 40 54 :=
  @Fills.splitA 8 8 9 7 4 5 0 20 20 28 26 (box_1115) (box_1168)

private theorem box_1170 : Fills 2 5 7 3 0 4 2 :=
  check_sound (decodeTree 8 63 7793470942379768890892902457348615408452733652084904996454631030478342844991939387484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1171 : Fills 6 5 7 0 3 16 16 :=
  check_sound (decodeTree 16 63 328839129475636356076582704035300204573700855266887726384666755372785479448912070163347395584139123292151032416524837126315368369663417256028490755100874008128610197576928421038214028549680846973513467940970548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1172 : Fills 8 5 7 3 0 20 18 :=
  @Fills.splitA 2 6 5 7 3 0 0 4 16 2 16 (box_1170) (box_1171)

private theorem box_1173 : Fills 8 10 7 4 5 19 34 :=
  @Fills.splitB 8 5 5 7 3 1 0 5 19 18 16 (box_1172) (box_408.swap23)

private theorem box_1174 : Fills 16 10 7 9 0 40 63 :=
  @Fills.splitA 8 8 10 7 4 5 0 19 21 34 29 (box_1173) (box_420.swap23)

private theorem box_1175 : Fills 16 19 7 18 0 31 117 :=
  @Fills.splitB 16 9 10 7 9 9 0 0 31 54 63 (box_1169) (box_1174)

private theorem box_1176 : Fills 8 10 8 7 6 20 28 :=
  @Fills.splitB 8 4 6 8 2 5 2 4 20 13 15 (box_430.swap23) (box_52)

private theorem box_1177 : Fills 8 10 14 11 8 39 24 :=
  @Fills.splitC 8 10 6 8 4 7 2 6 19 20 24 (box_765.swap23) (box_1176)

private theorem box_1178 : Fills 4 5 4 0 3 8 7 :=
  check_sound (decodeTree 8 63 2042514323482791444866484102160307607148149647156674124400619230987595175885886009870266899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1179 : Fills 8 5 4 0 3 12 19 :=
  @Fills.splitA 4 4 5 4 0 0 3 4 8 12 7 (box_7) (box_1178)

private theorem box_1180 : Fills 8 5 7 0 4 23 19 :=
  @Fills.splitC 8 5 3 4 0 0 1 3 11 12 19 (box_189) (box_1179)

private theorem box_1181 : Fills 8 10 7 5 6 18 31 :=
  @Fills.splitB 8 5 5 7 0 5 4 2 18 19 12 (box_1180) (box_410.swap23)

private theorem box_1182 : Fills 8 10 14 8 11 40 28 :=
  @Fills.splitC 8 10 7 7 3 5 5 6 22 18 28 (box_1081) (box_1181)

private theorem box_1183 : Fills 16 10 14 19 0 79 52 :=
  @Fills.splitA 8 8 10 14 11 8 0 39 40 24 28 (box_1177) (box_1182)

private theorem box_1184 : Fills 16 19 14 36 0 62 99 :=
  @Fills.splitB 16 9 10 14 17 19 0 0 62 47 52 (box_1014) (box_1183)

private theorem box_1185 : Fills 16 19 21 54 0 93 81 :=
  @Fills.splitC 16 19 7 14 18 36 0 0 31 62 81 (box_1175) (box_1184)

private theorem box_1186 : Fills 16 19 24 59 0 111 76 :=
  @Fills.splitC 16 19 3 21 5 54 0 0 18 93 76 (box_1167) (box_1185)

private theorem box_1187 : Fills 16 19 27 64 0 129 71 :=
  @Fills.splitC 16 19 3 24 5 59 0 0 18 111 71 (box_1167) (box_1186)

private theorem box_1188 : Fills 16 36 27 117 0 76 141 :=
  @Fills.splitB 16 17 19 27 53 64 0 0 76 70 71 (box_1162) (box_1187)

private theorem box_1189 : Fills 16 53 27 172 0 21 208 :=
  @Fills.splitB 16 17 36 27 55 117 0 0 21 67 141 (box_1121) (box_1188)

private theorem box_1190 : Fills 16 53 53 337 0 42 43 :=
  @Fills.splitC 16 53 26 27 165 172 0 0 21 21 43 (box_1068) (box_1189)

private theorem box_1191 : Fills 16 55 53 351 0 28 43 :=
  @Fills.splitB 16 2 53 53 14 337 0 0 28 0 43 (box_920) (box_1190)

private theorem box_1192 : Fills 16 57 53 365 0 14 43 :=
  @Fills.splitB 16 2 55 53 14 351 0 0 14 0 43 (box_920) (box_1191)

private theorem box_1193 : Fills 16 59 53 379 0 0 43 :=
  @Fills.splitB 16 2 57 53 14 365 0 0 0 0 43 (box_920) (box_1192)

private theorem box_1194 : Fills 16 59 59 422 0 0 0 :=
  @Fills.splitC 16 59 6 53 43 379 0 0 0 0 0 (box_901) (box_1193)

private theorem box_1195 : Fills 7 2 7 0 1 21 7 :=
  check_sound (decodeTree 8 63 2043004829418382547612408419635869048772028789687737009657338875478895138026365204216771100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1196 : Fills 7 5 7 0 3 21 17 :=
  @Fills.splitB 7 2 3 7 0 0 1 2 21 7 10 (box_1195) (box_590.swap23)

private theorem box_1197 : Fills 7 7 3 2 1 8 18 :=
  check_sound (decodeTree 8 63 11937604997512418072664599671222025121195233978050674417794089050277364973508667904403094383069299880000012480675477777098250947172162687507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1198 : Fills 7 3 4 1 2 10 7 :=
  check_sound (decodeTree 8 63 2043011646719201231508639484408453741429920511793677051970233983198459288595723846966458906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1199 : Fills 7 4 4 4 0 7 8 :=
  check_sound (decodeTree 8 63 1228292369144772091315383801339369076214267917673086471484034500615430290790154231446783466601335019415840372378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1200 : Fills 7 7 4 5 2 6 15 :=
  @Fills.splitB 7 3 4 4 1 4 2 0 6 7 8 (box_1198) (box_1199)

private theorem box_1201 : Fills 7 7 7 7 3 14 13 :=
  @Fills.splitC 7 7 3 4 2 5 1 2 8 6 13 (box_1197) (box_1200)

private theorem box_1202 : Fills 7 10 7 7 5 14 23 :=
  @Fills.splitB 7 3 7 7 0 7 2 3 14 10 13 (box_590.swap23) (box_1201)

private theorem box_1203 : Fills 7 15 7 7 8 14 40 :=
  @Fills.splitB 7 5 10 7 0 7 3 5 14 17 23 (box_1196) (box_1202)

private theorem box_1204 : Fills 3 7 8 0 4 12 9 :=
  check_sound (decodeTree 8 63 2223346676637541919315899252389486366418871276477290512351090093138074826726827044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1205 : Fills 4 7 4 0 0 8 14 :=
  check_sound (decodeTree 8 63 3130895791051147167595526327185458604811885129043030140622711077883771380958313164812934751152126777229001012146118273678915982902420236497739803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1206 : Fills 4 7 8 1 3 13 13 :=
  @Fills.splitC 4 7 4 4 0 1 0 3 8 5 13 (box_1205) (box_96)

private theorem box_1207 : Fills 7 7 8 1 3 25 22 :=
  @Fills.splitA 3 4 7 8 0 1 3 12 13 9 13 (box_1204) (box_1206)

private theorem box_1208 : Fills 7 8 4 2 2 11 22 :=
  @Fills.splitB 7 4 4 4 1 1 1 1 11 11 11 (box_384.swap23) (box_384.swap23)

private theorem box_1209 : Fills 7 8 8 4 4 22 20 :=
  @Fills.splitC 7 8 4 4 2 2 2 2 11 11 20 (box_1208) (box_1208)

private theorem box_1210 : Fills 7 15 8 5 7 21 42 :=
  @Fills.splitB 7 7 8 8 1 4 3 4 21 22 20 (box_1207) (box_1209)

private theorem box_1211 : Fills 7 15 15 12 15 35 35 :=
  @Fills.splitC 7 15 7 8 7 5 8 7 14 21 35 (box_1203) (box_1210)

private theorem box_1212 : Fills 2 5 7 2 0 5 3 :=
  check_sound (decodeTree 8 63 7793470942379768890892902457348615408452733995089530852760602201559947136214296535132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1213 : Fills 7 3 7 0 1 21 11 :=
  check_sound (decodeTree 8 63 535561458003052474561307192757025255921294715043902130659613442173539487062783480094201243254795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1214 : Fills 7 5 7 0 2 21 18 :=
  @Fills.splitB 7 2 3 7 0 0 1 1 21 7 11 (box_1195) (box_1213)

private theorem box_1215 : Fills 9 5 7 2 0 26 21 :=
  @Fills.splitA 2 7 5 7 2 0 0 5 21 3 18 (box_1212) (box_1214)

private theorem box_1216 : Fills 9 3 7 1 0 27 13 :=
  check_sound (decodeTree 8 63 820745546249311923102161653513704861204447229273011650002880381480714076199211761227882378073056826805422144520696151533862120394712801744341162667090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1217 : Fills 6 7 3 0 3 9 15 :=
  check_sound (decodeTree 8 63 432517788130310032445666547825967651594348672895604657137307022619163).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1218 : Fills 6 7 4 2 5 8 13 :=
  check_sound (decodeTree 8 63 14781638212051222572103001488237100246139763334634967327683838618359208787046191436412320202533338539069099864804242252251130991645759762479925676204666307957115155035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1219 : Fills 6 7 7 2 8 17 13 :=
  @Fills.splitC 6 7 3 4 0 2 3 5 9 8 13 (box_1217) (box_1218)

private theorem box_1220 : Fills 9 7 7 3 7 25 20 :=
  @Fills.splitA 3 6 7 7 1 2 7 8 17 7 13 (box_152) (box_1219)

private theorem box_1221 : Fills 9 10 7 4 7 24 33 :=
  @Fills.splitB 9 3 7 7 1 3 0 7 24 13 20 (box_1216) (box_1220)

private theorem box_1222 : Fills 9 15 7 6 7 22 54 :=
  @Fills.splitB 9 5 10 7 2 4 0 7 22 21 33 (box_1215) (box_1221)

private theorem box_1223 : Fills 5 7 4 2 1 7 15 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324539480768848814336220860400159449194175102664862081623368484790802995335116808537972747014400739541370105947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1224 : Fills 5 7 4 1 0 9 16 :=
  check_sound (decodeTree 8 63 2752369872221698302163502640988533702381735441823735429491902079898742896865178662515112247323302494315569243).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1225 : Fills 5 7 8 3 1 16 14 :=
  @Fills.splitC 5 7 4 4 2 1 1 0 7 9 14 (box_1223) (box_1224)

private theorem box_1226 : Fills 9 7 8 4 0 29 27 :=
  @Fills.splitA 4 5 7 8 1 3 0 13 16 13 14 (box_1206) (box_1225)

private theorem box_1227 : Fills 4 8 4 0 5 6 15 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457726361913505478406990532814688676334822851668062373720866128853744234721201396266157492113292296317091745189165719693967438788543234718520557250979979337795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1228 : Fills 4 8 8 0 10 12 15 :=
  @Fills.splitC 4 8 4 4 0 0 5 5 6 6 15 (box_1227) (box_1227)

private theorem box_1229 : Fills 5 4 4 1 1 10 6 :=
  check_sound (decodeTree 8 63 260101043274348482063009039017875662639606812547919546077886475382487864411338643616708626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1230 : Fills 5 8 4 2 2 9 12 :=
  @Fills.splitB 5 4 4 4 1 1 1 1 9 6 6 (box_1229) (box_1229)

private theorem box_1231 : Fills 5 4 4 1 1 9 7 :=
  check_sound (decodeTree 8 63 3785067271334770993137173546346832969605895544450369498136325451928213943629842).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1232 : Fills 5 8 4 3 3 7 11 :=
  @Fills.splitB 5 4 4 4 2 1 2 1 7 4 7 (box_175.swap13.swap12) (box_1231)

private theorem box_1233 : Fills 5 8 8 5 5 16 9 :=
  @Fills.splitC 5 8 4 4 2 3 2 3 9 7 9 (box_1230) (box_1232)

private theorem box_1234 : Fills 9 8 8 5 5 28 24 :=
  @Fills.splitA 4 5 8 8 0 5 5 12 16 15 9 (box_1228) (box_1233)

private theorem box_1235 : Fills 9 15 8 9 5 24 51 :=
  @Fills.splitB 9 7 8 8 4 5 0 5 24 27 24 (box_1226) (box_1234)

private theorem box_1236 : Fills 9 15 15 15 12 46 45 :=
  @Fills.splitC 9 15 7 8 6 9 7 5 22 24 45 (box_1222) (box_1235)

private theorem box_1237 : Fills 16 15 15 27 0 81 80 :=
  @Fills.splitA 7 9 15 15 12 15 0 35 46 35 45 (box_1211) (box_1236)

private theorem box_1238 : Fills 16 30 15 54 0 54 160 :=
  @Fills.splitB 16 15 15 15 27 27 0 0 54 80 80 (box_1237) (box_1237)

private theorem box_1239 : Fills 4 7 3 1 2 4 12 :=
  check_sound (decodeTree 8 63 85240325089858410110170805088958570506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1240 : Fills 4 7 7 1 3 12 12 :=
  @Fills.splitC 4 7 3 4 1 0 2 1 4 8 12 (box_1239) (box_600)

private theorem box_1241 : Fills 4 7 3 0 0 6 14 :=
  check_sound (decodeTree 8 63 140394691458467564404213009521945680839654426581893863560830806877686540734410961768941650706885599259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1242 : Fills 4 7 7 1 3 11 13 :=
  @Fills.splitC 4 7 3 4 0 1 0 3 6 5 13 (box_1241) (box_96)

private theorem box_1243 : Fills 8 7 7 2 2 23 25 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 11 12 13 (box_1240) (box_1242)

private theorem box_1244 : Fills 8 4 3 0 2 11 12 :=
  check_sound (decodeTree 8 63 9647849733538059702285642978734850885155529758062798473295468892852238843408193785771395652178390975577202478626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1245 : Fills 8 4 4 0 3 14 12 :=
  check_sound (decodeTree 8 63 14781638212051222572152949490533923347232184811177936972801742231416368243247338042230805564773467416263257101292479313324893853571097337046031991453120452136251584034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1246 : Fills 8 4 7 0 5 25 12 :=
  @Fills.splitC 8 4 3 4 0 0 2 3 11 14 12 (box_1244) (box_1245)

private theorem box_1247 : Fills 8 8 7 3 6 22 23 :=
  @Fills.splitB 8 4 4 7 3 0 1 5 22 11 12 (box_97.swap23) (box_1246)

private theorem box_1248 : Fills 8 15 7 5 8 20 48 :=
  @Fills.splitB 8 7 8 7 2 3 2 6 20 25 23 (box_1243) (box_1247)

private theorem box_1249 : Fills 4 7 4 2 2 5 11 :=
  check_sound (decodeTree 8 63 5800446715213821309402883200538709455085647132799030851403239412231083709667045188159375361914537850785815356814489227841088432792091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1250 : Fills 8 7 4 4 0 11 20 :=
  @Fills.splitA 4 4 7 4 2 2 0 6 5 9 11 (box_95) (box_1249)

private theorem box_1251 : Fills 8 7 8 5 3 24 19 :=
  @Fills.splitC 8 7 4 4 1 4 3 0 13 11 19 (box_1101.swap23) (box_1250)

private theorem box_1252 : Fills 8 8 4 2 1 13 27 :=
  @Fills.splitB 8 4 4 4 0 2 1 0 13 15 12 (box_429) (box_811.swap23)

private theorem box_1253 : Fills 8 8 8 4 3 25 25 :=
  @Fills.splitC 8 8 4 4 2 2 2 1 12 13 25 (box_1106) (box_1252)

private theorem box_1254 : Fills 8 15 8 9 6 20 44 :=
  @Fills.splitB 8 7 8 8 5 4 3 3 20 19 25 (box_1251) (box_1253)

private theorem box_1255 : Fills 8 15 15 14 14 40 39 :=
  @Fills.splitC 8 15 7 8 5 9 8 6 20 20 39 (box_1248) (box_1254)

private theorem box_1256 : Fills 16 15 15 28 0 79 79 :=
  @Fills.splitA 8 8 15 15 14 14 0 40 39 39 40 (box_1255) (box_1255.swap23)

private theorem box_1257 : Fills 16 30 15 56 0 51 158 :=
  @Fills.splitB 16 15 15 15 28 28 0 0 51 79 79 (box_1256) (box_1256)

private theorem box_1258 : Fills 16 30 30 110 0 105 104 :=
  @Fills.splitC 16 30 15 15 54 56 0 0 54 51 104 (box_1238) (box_1257)

private theorem box_1259 : Fills 4 7 6 2 2 10 10 :=
  @Fills.splitB 4 3 4 6 1 1 1 1 10 4 6 (box_110.swap23) (box_353)

private theorem box_1260 : Fills 8 7 6 3 1 19 23 :=
  @Fills.splitA 4 4 7 6 2 1 1 10 9 10 13 (box_1259) (box_882)

private theorem box_1261 : Fills 8 14 6 6 5 16 42 :=
  @Fills.splitB 8 7 7 6 3 3 1 4 16 23 19 (box_1260) (box_115.swap23)

private theorem box_1262 : Fills 8 14 6 5 6 16 45 :=
  @Fills.splitB 8 6 8 6 2 3 3 3 16 19 26 (box_373) (box_754.swap23)

private theorem box_1263 : Fills 16 14 6 11 0 32 87 :=
  @Fills.splitA 8 8 14 6 6 5 0 16 16 42 45 (box_1261) (box_1262)

private theorem box_1264 : Fills 8 4 6 1 3 20 12 :=
  @Fills.splitA 4 4 4 6 0 1 3 11 9 6 6 (box_522.swap23) (box_50.swap23)

private theorem box_1265 : Fills 8 8 6 2 3 19 28 :=
  @Fills.splitB 8 4 4 6 1 1 3 0 19 12 16 (box_1264) (box_753.swap23)

private theorem box_1266 : Fills 16 8 6 5 0 38 54 :=
  @Fills.splitA 8 8 8 6 2 3 0 19 19 28 26 (box_1265) (box_750.swap23)

private theorem box_1267 : Fills 16 16 6 10 0 33 108 :=
  @Fills.splitB 16 8 8 6 5 5 0 0 33 54 54 (box_1266) (box_1266)

private theorem box_1268 : Fills 16 30 6 21 0 22 195 :=
  @Fills.splitB 16 14 16 6 11 10 0 0 22 87 108 (box_1263) (box_1267)

private theorem box_1269 : Fills 8 7 12 3 6 39 23 :=
  @Fills.splitC 8 7 6 6 3 0 1 5 19 20 23 (box_1260) (box_554)

private theorem box_1270 : Fills 8 8 12 6 6 36 23 :=
  @Fills.splitC 8 8 6 6 3 3 3 3 18 18 23 (box_754.swap23) (box_754.swap23)

private theorem box_1271 : Fills 8 15 12 9 12 33 46 :=
  @Fills.splitB 8 7 8 12 3 6 6 6 33 23 23 (box_1269) (box_1270)

private theorem box_1272 : Fills 8 7 6 4 0 20 20 :=
  @Fills.splitA 4 4 7 6 2 2 0 10 10 10 10 (box_1259) (box_1259)

private theorem box_1273 : Fills 8 7 12 6 5 38 18 :=
  @Fills.splitC 8 7 6 6 4 2 0 5 20 18 18 (box_1272) (box_545)

private theorem box_1274 : Fills 8 8 12 6 4 38 23 :=
  @Fills.splitC 8 8 6 6 3 3 2 2 19 19 23 (box_750.swap23) (box_750.swap23)

private theorem box_1275 : Fills 8 15 12 12 9 32 41 :=
  @Fills.splitB 8 7 8 12 6 6 5 4 32 18 23 (box_1273) (box_1274)

private theorem box_1276 : Fills 16 15 12 21 0 65 87 :=
  @Fills.splitA 8 8 15 12 9 12 0 33 32 46 41 (box_1271) (box_1275)

private theorem box_1277 : Fills 16 15 24 42 0 130 66 :=
  @Fills.splitC 16 15 12 12 21 21 0 0 65 65 66 (box_1276) (box_1276)

private theorem box_1278 : Fills 16 30 24 84 0 88 132 :=
  @Fills.splitB 16 15 15 24 42 42 0 0 88 66 66 (box_1277) (box_1277)

private theorem box_1279 : Fills 16 30 30 105 0 110 111 :=
  @Fills.splitC 16 30 6 24 21 84 0 0 22 88 111 (box_1268) (box_1278)

private theorem box_1280 : Fills 16 60 30 215 0 0 215 :=
  @Fills.splitB 16 30 30 30 110 105 0 0 0 104 111 (box_1258) (box_1279)

private theorem box_1281 : Fills 16 60 60 430 0 0 0 :=
  @Fills.splitC 16 60 30 30 215 215 0 0 0 0 0 (box_1280) (box_1280)

private theorem box_1282 : Fills 8 6 4 0 3 12 24 :=
  @Fills.splitA 4 4 6 4 0 0 3 6 6 12 12 (box_661) (box_661)

private theorem box_1283 : Fills 8 6 4 1 0 14 23 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 11 5 18 (box_751) (box_1049.swap23)

private theorem box_1284 : Fills 8 6 8 1 3 26 23 :=
  @Fills.splitC 8 6 4 4 0 1 3 0 12 14 23 (box_1282) (box_1283)

private theorem box_1285 : Fills 8 12 8 6 6 21 39 :=
  @Fills.splitB 8 6 6 8 1 5 3 3 21 23 16 (box_1284) (box_665)

private theorem box_1286 : Fills 16 12 8 12 0 44 75 :=
  @Fills.splitA 8 8 12 8 6 6 0 21 23 39 36 (box_1285) (box_1270.swap23)

private theorem box_1287 : Fills 8 6 2 1 0 7 20 :=
  check_sound (decodeTree 16 63 57603673885556801661340432049811094433558867766370069616065173360683172192844053304104568523801210923124253179873132323279550966263767752412412588972654876251799618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1288 : Fills 8 12 2 2 1 6 36 :=
  @Fills.splitB 8 6 6 2 1 1 0 1 6 20 16 (box_1287) (box_340)

private theorem box_1289 : Fills 8 6 2 0 1 6 26 :=
  check_sound (decodeTree 16 63 9176794179073745703017822271199597981120826069593830206446289762328555056420215718063204949713766041071682).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1290 : Fills 8 12 2 1 2 5 48 :=
  @Fills.splitB 8 6 6 2 0 1 1 1 5 26 22 (box_1289) (box_342)

private theorem box_1291 : Fills 16 12 2 3 0 11 84 :=
  @Fills.splitA 8 8 12 2 2 1 0 6 5 36 48 (box_1288) (box_1290)

private theorem box_1292 : Fills 8 6 7 1 5 24 19 :=
  @Fills.splitA 4 4 6 7 0 1 5 10 14 12 7 (box_895.swap23) (box_527.swap23)

private theorem box_1293 : Fills 8 12 7 4 5 21 40 :=
  @Fills.splitB 8 6 6 7 3 1 0 5 21 21 19 (box_1072.swap23) (box_1292)

private theorem box_1294 : Fills 8 12 7 4 2 23 40 :=
  @Fills.splitB 8 6 6 7 2 2 1 1 23 20 20 (box_891.swap23) (box_891.swap23)

private theorem box_1295 : Fills 8 12 14 8 7 44 36 :=
  @Fills.splitC 8 12 7 7 4 4 5 2 21 23 36 (box_1293) (box_1294)

private theorem box_1296 : Fills 8 12 6 3 3 20 40 :=
  @Fills.splitB 8 6 6 6 2 1 3 0 20 17 23 (box_766) (box_1087)

private theorem box_1297 : Fills 8 6 8 2 2 28 20 :=
  @Fills.splitC 8 6 4 4 1 1 1 1 14 14 20 (box_141) (box_141)

private theorem box_1298 : Fills 8 12 8 4 5 26 39 :=
  @Fills.splitB 8 6 6 8 2 2 2 3 26 20 19 (box_1297) (box_1265.swap23)

private theorem box_1299 : Fills 8 12 14 7 8 46 36 :=
  @Fills.splitC 8 12 6 8 3 4 3 5 20 26 36 (box_1296) (box_1298)

private theorem box_1300 : Fills 16 12 14 15 0 90 72 :=
  @Fills.splitA 8 8 12 14 8 7 0 44 46 36 36 (box_1295) (box_1299)

private theorem box_1301 : Fills 16 12 16 18 0 101 69 :=
  @Fills.splitC 16 12 2 14 3 15 0 0 11 90 69 (box_1291) (box_1300)

private theorem box_1302 : Fills 16 12 24 30 0 145 57 :=
  @Fills.splitC 16 12 8 16 12 18 0 0 44 101 57 (box_1286) (box_1301)

private theorem box_1303 : Fills 16 24 2 6 0 8 168 :=
  @Fills.splitB 16 12 12 2 3 3 0 0 8 84 84 (box_1291) (box_1291)

private theorem box_1304 : Fills 8 6 6 1 3 18 23 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 11 9 14 (box_498) (box_501.swap23)

private theorem box_1305 : Fills 8 12 6 3 6 16 44 :=
  @Fills.splitB 8 6 6 6 2 1 3 3 16 21 23 (box_766.swap23) (box_1304)

private theorem box_1306 : Fills 16 12 6 9 0 33 78 :=
  @Fills.splitA 8 8 12 6 3 6 0 16 17 44 34 (box_1305) (box_938)

private theorem box_1307 : Fills 16 12 20 24 0 123 63 :=
  @Fills.splitC 16 12 6 14 9 15 0 0 33 90 63 (box_1306) (box_1300)

private theorem box_1308 : Fills 16 12 22 27 0 134 60 :=
  @Fills.splitC 16 12 2 20 3 24 0 0 11 123 60 (box_1291) (box_1307)

private theorem box_1309 : Fills 16 24 22 54 0 107 120 :=
  @Fills.splitB 16 12 12 22 27 27 0 0 107 60 60 (box_1308) (box_1308)

private theorem box_1310 : Fills 16 24 24 60 0 115 114 :=
  @Fills.splitC 16 24 2 22 6 54 0 0 8 107 114 (box_1303) (box_1309)

private theorem box_1311 : Fills 16 36 24 90 0 85 171 :=
  @Fills.splitB 16 12 24 24 30 60 0 0 85 57 114 (box_1302) (box_1310)

private theorem box_1312 : Fills 8 11 6 4 4 16 38 :=
  @Fills.splitB 8 5 6 6 2 2 1 3 16 18 20 (box_565) (box_946)

private theorem box_1313 : Fills 8 11 6 3 2 19 39 :=
  @Fills.splitB 8 5 6 6 1 2 2 0 19 17 22 (box_497) (box_940)

private theorem box_1314 : Fills 8 11 12 7 6 35 35 :=
  @Fills.splitC 8 11 6 6 4 3 4 2 16 19 35 (box_1312) (box_1313)

private theorem box_1315 : Fills 8 5 6 0 2 22 19 :=
  check_sound (decodeTree 16 63 92559986309360520889557230474689703035077644588973934739034374306608186126764667772609051098736546080857274875059816809935236984427282033644072712191117441626290142694532116937541050746766720352830029421403880993028859060274).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1316 : Fills 8 11 6 1 5 21 39 :=
  @Fills.splitB 8 5 6 6 0 1 2 3 21 19 20 (box_1315) (box_502)

private theorem box_1317 : Fills 8 11 12 6 7 38 34 :=
  @Fills.splitC 8 11 6 6 1 5 5 2 21 17 34 (box_1316) (box_741.swap23)

private theorem box_1318 : Fills 16 11 12 13 0 73 69 :=
  @Fills.splitA 8 8 11 12 7 6 0 35 38 35 34 (box_1314) (box_1317)

private theorem box_1319 : Fills 3 5 6 0 3 9 6 :=
  check_sound (decodeTree 8 63 22345247773060773143034724135459879400354324).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1320 : Fills 7 5 6 1 2 18 15 :=
  @Fills.splitA 3 4 5 6 0 1 2 9 9 6 9 (box_1319) (box_495)

private theorem box_1321 : Fills 7 5 12 3 4 34 13 :=
  @Fills.splitC 7 5 6 6 2 1 2 2 16 18 13 (box_718.swap23) (box_1320)

private theorem box_1322 : Fills 7 8 6 3 3 15 23 :=
  @Fills.splitB 7 4 4 6 2 1 2 1 15 10 13 (box_517) (box_853.swap23)

private theorem box_1323 : Fills 7 8 6 0 4 19 26 :=
  @Fills.splitB 7 4 4 6 0 0 2 2 19 13 13 (box_994.swap23) (box_994.swap23)

private theorem box_1324 : Fills 7 8 12 3 7 34 23 :=
  @Fills.splitC 7 8 6 6 3 0 3 4 15 19 23 (box_1322) (box_1323)

private theorem box_1325 : Fills 7 13 12 6 11 31 36 :=
  @Fills.splitB 7 5 8 12 3 3 4 7 31 13 23 (box_1321) (box_1324)

private theorem box_1326 : Fills 4 6 6 2 2 10 8 :=
  check_sound (decodeTree 8 63 27444927602537697453897728709956024441068262491385062503469637225885445633393742994027911823892049842738566304329040551156435199576100255341225396268814940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1327 : Fills 5 6 2 0 2 4 13 :=
  check_sound (decodeTree 16 63 32601527561557760868916548203381662217736522319025852130085049579683770548402919826573033523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1328 : Fills 5 6 6 1 3 13 12 :=
  @Fills.splitC 5 6 2 4 0 1 2 1 4 9 12 (box_1327) (box_1037.swap23)

private theorem box_1329 : Fills 9 6 6 3 1 23 20 :=
  @Fills.splitA 4 5 6 6 2 1 1 10 13 8 12 (box_1326) (box_1328)

private theorem box_1330 : Fills 9 6 6 3 3 20 20 :=
  @Fills.splitA 4 5 6 6 0 3 3 9 11 11 9 (box_523) (box_682)

private theorem box_1331 : Fills 9 6 12 6 4 43 17 :=
  @Fills.splitC 9 6 6 6 3 3 1 3 23 20 17 (box_1329) (box_1330)

private theorem box_1332 : Fills 3 7 6 0 3 9 9 :=
  check_sound (decodeTree 8 63 32353952361700676869850886825903737850540447339491918599995105488025115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1333 : Fills 9 7 6 2 1 23 28 :=
  @Fills.splitA 3 6 7 6 0 2 1 9 14 9 19 (box_1332) (box_890)

private theorem box_1334 : Fills 9 7 6 3 1 21 27 :=
  @Fills.splitA 4 5 7 6 1 2 1 9 12 13 14 (box_882) (box_1025)

private theorem box_1335 : Fills 9 7 12 5 2 44 25 :=
  @Fills.splitC 9 7 6 6 2 3 1 1 23 21 25 (box_1333) (box_1334)

private theorem box_1336 : Fills 9 13 12 11 6 38 42 :=
  @Fills.splitB 9 6 7 12 6 5 4 2 38 17 25 (box_1331) (box_1335)

private theorem box_1337 : Fills 16 13 12 17 0 69 78 :=
  @Fills.splitA 7 9 13 12 6 11 0 31 38 36 42 (box_1325) (box_1336)

private theorem box_1338 : Fills 16 24 12 30 0 56 147 :=
  @Fills.splitB 16 11 13 12 13 17 0 0 56 69 78 (box_1318) (box_1337)

private theorem box_1339 : Fills 8 12 12 6 6 38 39 :=
  @Fills.splitC 8 12 6 6 3 3 3 3 19 19 39 (box_941) (box_941)

private theorem box_1340 : Fills 16 12 12 12 0 77 77 :=
  @Fills.splitA 8 8 12 12 6 6 0 38 39 39 38 (box_1339) (box_1339.swap23)

private theorem box_1341 : Fills 8 6 6 0 3 22 22 :=
  @Fills.splitA 4 4 6 6 0 0 3 11 11 11 11 (box_739) (box_739)

private theorem box_1342 : Fills 8 12 6 2 3 20 44 :=
  @Fills.splitB 8 6 6 6 0 2 3 0 20 22 22 (box_1341) (box_940)

private theorem box_1343 : Fills 8 6 6 1 3 19 22 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 12 9 13 (box_498) (box_1328.swap23)

private theorem box_1344 : Fills 8 12 6 2 6 18 44 :=
  @Fills.splitB 8 6 6 6 1 1 3 3 18 22 22 (box_1343) (box_1343)

private theorem box_1345 : Fills 8 12 12 4 9 38 42 :=
  @Fills.splitC 8 12 6 6 2 2 3 6 20 18 42 (box_1342) (box_1344)

private theorem box_1346 : Fills 8 12 6 4 3 19 38 :=
  @Fills.splitB 8 6 6 6 2 2 3 0 19 17 21 (box_766) (box_764)

private theorem box_1347 : Fills 4 6 6 1 3 11 9 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192695042339625132278292654010078147814202679877958018525157552584428330076001979908088860).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1348 : Fills 8 6 6 3 1 21 17 :=
  @Fills.splitA 4 4 6 6 2 1 1 10 11 8 9 (box_1326) (box_1347)

private theorem box_1349 : Fills 8 12 6 5 1 19 37 :=
  @Fills.splitB 8 6 6 6 2 3 0 1 19 20 17 (box_940.swap23) (box_1348)

private theorem box_1350 : Fills 8 12 12 9 4 38 33 :=
  @Fills.splitC 8 12 6 6 4 5 3 1 19 19 33 (box_1346) (box_1349)

private theorem box_1351 : Fills 16 12 12 13 0 76 75 :=
  @Fills.splitA 8 8 12 12 4 9 0 38 38 42 33 (box_1345) (box_1350)

private theorem box_1352 : Fills 16 24 12 25 0 64 152 :=
  @Fills.splitB 16 12 12 12 12 13 0 0 64 77 75 (box_1340) (box_1351)

private theorem box_1353 : Fills 16 24 24 55 0 120 122 :=
  @Fills.splitC 16 24 12 12 30 25 0 0 56 64 122 (box_1338) (box_1352)

private theorem box_1354 : Fills 16 36 24 85 0 90 179 :=
  @Fills.splitB 16 12 24 24 30 55 0 0 90 57 122 (box_1302) (box_1353)

private theorem box_1355 : Fills 16 72 24 175 0 0 350 :=
  @Fills.splitB 16 36 36 24 90 85 0 0 0 171 179 (box_1311) (box_1354)

private theorem box_1356 : Fills 8 11 12 6 8 34 37 :=
  @Fills.splitC 8 11 6 6 3 3 4 4 17 17 37 (box_947) (box_947)

private theorem box_1357 : Fills 4 5 6 2 1 11 6 :=
  check_sound (decodeTree 8 63 22127528218653032276865452696501934532541615834183674591941767521028696179438079290157306293819258132634394013009875880477577236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1358 : Fills 8 5 6 2 1 23 14 :=
  @Fills.splitA 4 4 5 6 0 2 1 12 11 8 6 (box_496) (box_1357)

private theorem box_1359 : Fills 4 6 6 1 1 13 8 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383657623052039401747325303269083332309616778751959209746660273910359422270570135290499092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1360 : Fills 8 6 6 2 0 23 19 :=
  @Fills.splitA 4 4 6 6 1 1 0 13 10 8 11 (box_1359) (box_763)

private theorem box_1361 : Fills 8 11 6 4 1 21 33 :=
  @Fills.splitB 8 5 6 6 2 2 1 0 21 14 19 (box_1358) (box_1360)

private theorem box_1362 : Fills 8 11 6 4 5 18 33 :=
  @Fills.splitB 8 5 6 6 2 2 2 3 18 15 18 (box_571) (box_946.swap23)

private theorem box_1363 : Fills 8 11 12 8 6 39 29 :=
  @Fills.splitC 8 11 6 6 4 4 1 5 21 18 29 (box_1361) (box_1362)

private theorem box_1364 : Fills 16 11 12 14 0 73 66 :=
  @Fills.splitA 8 8 11 12 6 8 0 34 39 37 29 (box_1356) (box_1363)

private theorem box_1365 : Fills 16 11 24 28 0 146 52 :=
  @Fills.splitC 16 11 12 12 14 14 0 0 73 73 52 (box_1364) (box_1364)

private theorem box_1366 : Fills 16 35 24 88 0 86 167 :=
  @Fills.splitB 16 11 24 24 28 60 0 0 86 52 115 (box_1365) (box_1310.swap23)

private theorem box_1367 : Fills 8 8 12 4 4 40 26 :=
  @Fills.splitC 8 8 6 6 2 2 2 2 20 20 26 (box_1297.swap23) (box_1297.swap23)

private theorem box_1368 : Fills 16 8 12 8 0 80 52 :=
  @Fills.splitA 8 8 8 12 4 4 0 40 40 26 26 (box_1367) (box_1367)

private theorem box_1369 : Fills 16 17 12 20 0 68 104 :=
  @Fills.splitB 16 8 9 12 8 12 0 0 68 52 52 (box_1368) (box_993)

private theorem box_1370 : Fills 16 17 24 40 0 136 84 :=
  @Fills.splitC 16 17 12 12 20 20 0 0 68 68 84 (box_1369) (box_1369)

private theorem box_1371 : Fills 8 8 12 4 6 38 26 :=
  @Fills.splitC 8 8 6 6 2 2 3 3 19 19 26 (box_1265) (box_1265)

private theorem box_1372 : Fills 16 8 12 10 0 76 49 :=
  @Fills.splitA 8 8 8 12 4 6 0 38 38 26 23 (box_1371) (box_1274)

private theorem box_1373 : Fills 8 10 12 7 7 36 29 :=
  @Fills.splitC 8 10 6 6 4 3 5 2 16 20 29 (box_568) (box_1080)

private theorem box_1374 : Fills 16 10 12 14 0 72 58 :=
  @Fills.splitA 8 8 10 12 7 7 0 36 36 29 29 (box_1373) (box_1373)

private theorem box_1375 : Fills 16 18 12 24 0 62 107 :=
  @Fills.splitB 16 8 10 12 10 14 0 0 62 49 58 (box_1372) (box_1374)

private theorem box_1376 : Fills 2 5 6 1 0 5 4 :=
  check_sound (decodeTree 8 63 432624544104365360557125557073081371645477751063434629048085588324380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1377 : Fills 6 5 6 0 1 18 14 :=
  check_sound (decodeTree 16 63 21552091902905733363046379719169428908755237283761428092261127409518314161524266037166915816248215104822525408499018004425845693708135097180202821037122196734996700501346887025145285483493192795543913488387901095971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1378 : Fills 8 5 6 1 0 23 18 :=
  @Fills.splitA 2 6 5 6 1 0 0 5 18 4 14 (box_1376) (box_1377)

private theorem box_1379 : Fills 8 9 6 2 0 22 32 :=
  @Fills.splitB 8 4 5 6 1 1 0 0 22 14 18 (box_1283.swap23) (box_1378)

private theorem box_1380 : Fills 4 5 6 1 5 8 8 :=
  check_sound (decodeTree 8 63 140394222846497580753072655135877735974773608481208131434735591807202166068638073570675068215260471836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1381 : Fills 8 5 6 2 4 17 15 :=
  @Fills.splitA 4 4 5 6 1 1 4 8 9 8 7 (box_1380) (box_566)

private theorem box_1382 : Fills 8 9 6 3 5 16 31 :=
  @Fills.splitB 8 4 5 6 1 2 1 4 16 16 15 (box_1153) (box_1381)

private theorem box_1383 : Fills 8 9 12 5 5 38 29 :=
  @Fills.splitC 8 9 6 6 2 3 0 5 22 16 29 (box_1379) (box_1382)

private theorem box_1384 : Fills 4 4 6 0 1 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033417267188709338371175337467348156976586780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1385 : Fills 4 4 6 0 1 14 6 :=
  check_sound (decodeTree 8 63 29722396079380818808094431342496168172616044088593091323301014717051188820955156).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1386 : Fills 8 4 6 0 1 25 14 :=
  @Fills.splitA 4 4 4 6 0 0 1 11 14 8 6 (box_1384) (box_1385)

private theorem box_1387 : Fills 4 5 6 0 2 13 8 :=
  check_sound (decodeTree 8 63 2528501822113331653707618482167935881262294967801672925282693322073148891547091873531084966665469865693692561155801620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1388 : Fills 8 5 6 1 1 24 16 :=
  @Fills.splitA 4 4 5 6 0 1 1 13 11 8 8 (box_1387) (box_948)

private theorem box_1389 : Fills 8 9 6 1 2 24 30 :=
  @Fills.splitB 8 4 5 6 0 1 1 1 24 14 16 (box_1386) (box_1388)

private theorem box_1390 : Fills 8 9 6 4 3 18 27 :=
  @Fills.splitB 8 4 5 6 2 2 1 2 18 12 15 (box_117.swap23) (box_571)

private theorem box_1391 : Fills 8 9 12 5 5 42 26 :=
  @Fills.splitC 8 9 6 6 1 4 2 3 24 18 26 (box_1389) (box_1390)

private theorem box_1392 : Fills 16 9 12 10 0 80 55 :=
  @Fills.splitA 8 8 9 12 5 5 0 38 42 29 26 (box_1383) (box_1391)

private theorem box_1393 : Fills 8 9 6 3 3 17 32 :=
  @Fills.splitB 8 4 5 6 1 2 2 1 17 14 18 (box_379) (box_565)

private theorem box_1394 : Fills 8 4 6 0 1 22 16 :=
  @Fills.splitA 4 4 4 6 0 0 1 11 11 8 8 (box_1384) (box_1384)

private theorem box_1395 : Fills 8 9 6 0 3 22 35 :=
  @Fills.splitB 8 4 5 6 0 0 1 2 22 16 19 (box_1394) (box_1315)

private theorem box_1396 : Fills 8 9 12 3 6 39 32 :=
  @Fills.splitC 8 9 6 6 3 0 3 3 17 22 32 (box_1393) (box_1395)

private theorem box_1397 : Fills 4 4 6 0 0 12 8 :=
  check_sound (decodeTree 8 63 662995185316292492681814826709769592210269414968770895876752002292951957144414598763433443586597206408591821768484985626652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1398 : Fills 8 4 6 0 0 24 16 :=
  @Fills.splitA 4 4 4 6 0 0 0 12 12 8 8 (box_1397) (box_1397)

private theorem box_1399 : Fills 4 5 6 1 3 13 5 :=
  check_sound (decodeTree 8 63 5800598757422883213960059449085996660592923158288015198099227523709112111391952545016385133314684123348472495494597436282333618095124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1400 : Fills 8 5 6 1 3 23 14 :=
  @Fills.splitA 4 4 5 6 0 1 3 10 13 9 5 (box_570) (box_1399)

private theorem box_1401 : Fills 8 9 6 1 3 23 30 :=
  @Fills.splitB 8 4 5 6 0 1 0 3 23 16 14 (box_1398) (box_1400)

private theorem box_1402 : Fills 8 4 6 2 0 22 12 :=
  @Fills.splitA 4 4 4 6 1 1 0 11 11 6 6 (box_353) (box_353)

private theorem box_1403 : Fills 4 5 6 2 1 12 5 :=
  check_sound (decodeTree 8 63 34310611828110202572558861084559990442104173484342203739964960718380449966132220119338065286771284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1404 : Fills 8 5 6 3 0 21 14 :=
  @Fills.splitA 4 4 5 6 1 2 0 9 12 9 5 (box_495) (box_1403)

private theorem box_1405 : Fills 8 9 6 5 0 19 26 :=
  @Fills.splitB 8 4 5 6 2 3 0 0 19 12 14 (box_1402) (box_1404)

private theorem box_1406 : Fills 8 9 12 6 3 42 25 :=
  @Fills.splitC 8 9 6 6 1 5 3 0 23 19 25 (box_1401) (box_1405)

private theorem box_1407 : Fills 16 9 12 9 0 81 57 :=
  @Fills.splitA 8 8 9 12 3 6 0 39 42 32 25 (box_1396) (box_1406)

private theorem box_1408 : Fills 16 18 12 19 0 71 112 :=
  @Fills.splitB 16 9 9 12 10 9 0 0 71 55 57 (box_1392) (box_1407)

private theorem box_1409 : Fills 16 18 24 43 0 133 88 :=
  @Fills.splitC 16 18 12 12 24 19 0 0 62 71 88 (box_1375) (box_1408)

private theorem box_1410 : Fills 16 35 24 83 0 93 172 :=
  @Fills.splitB 16 17 18 24 40 43 0 0 93 84 88 (box_1370) (box_1409)

private theorem box_1411 : Fills 16 35 48 171 0 179 84 :=
  @Fills.splitC 16 35 24 24 88 83 0 0 86 93 84 (box_1366) (box_1410)

private theorem box_1412 : Fills 4 5 5 0 0 10 10 :=
  check_sound (decodeTree 8 63 662995184709077982176616100278644648545102062539163972406446280824952742250858903398766935664264348135804283099644317777940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1413 : Fills 8 5 5 0 0 20 20 :=
  @Fills.splitA 4 4 5 5 0 0 0 10 10 10 10 (box_1412) (box_1412)

private theorem box_1414 : Fills 8 5 11 2 1 38 18 :=
  @Fills.splitC 8 5 5 6 0 2 0 1 20 18 18 (box_1413) (box_565)

private theorem box_1415 : Fills 8 5 7 1 1 27 17 :=
  @Fills.splitC 8 5 3 4 1 0 0 1 11 16 17 (box_1164) (box_413.swap23)

private theorem box_1416 : Fills 8 5 11 1 2 43 17 :=
  @Fills.splitC 8 5 4 7 0 1 1 1 16 27 17 (box_413.swap23) (box_1415)

private theorem box_1417 : Fills 16 5 11 3 0 81 35 :=
  @Fills.splitA 8 8 5 11 2 1 0 38 43 18 17 (box_1414) (box_1416)

private theorem box_1418 : Fills 8 5 6 2 3 16 17 :=
  @Fills.splitA 4 4 5 6 0 2 3 8 8 10 7 (box_1001) (box_572)

private theorem box_1419 : Fills 8 5 12 3 3 39 16 :=
  @Fills.splitC 8 5 6 6 2 1 3 0 16 23 16 (box_1418) (box_1378)

private theorem box_1420 : Fills 16 5 12 6 0 78 32 :=
  @Fills.splitA 8 8 5 12 3 3 0 39 39 16 16 (box_1419) (box_1419)

private theorem box_1421 : Fills 16 5 23 9 0 159 29 :=
  @Fills.splitC 16 5 11 12 3 6 0 0 81 78 29 (box_1417) (box_1420)

private theorem box_1422 : Fills 4 4 7 0 2 12 8 :=
  check_sound (decodeTree 8 63 36803503149133051262612678307926171341883945722070020699668467230460056631870813979211982592150252762321436).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1423 : Fills 8 4 7 0 2 24 16 :=
  @Fills.splitA 4 4 4 7 0 0 2 12 12 8 8 (box_1422) (box_1422)

private theorem box_1424 : Fills 8 8 7 5 2 19 25 :=
  @Fills.splitB 8 4 4 7 0 5 2 0 19 16 9 (box_1423) (box_1103)

private theorem box_1425 : Fills 8 8 7 2 5 23 26 :=
  @Fills.splitB 8 4 4 7 2 0 0 5 23 14 12 (box_69.swap23) (box_1246)

private theorem box_1426 : Fills 16 8 7 7 0 42 51 :=
  @Fills.splitA 8 8 8 7 5 2 0 19 23 25 26 (box_1424) (box_1425)

private theorem box_1427 : Fills 16 16 7 14 0 35 102 :=
  @Fills.splitB 16 8 8 7 7 7 0 0 35 51 51 (box_1426) (box_1426)

private theorem box_1428 : Fills 8 8 5 2 3 16 26 :=
  @Fills.splitB 8 4 4 5 0 2 1 2 16 16 10 (box_413) (box_209.swap23)

private theorem box_1429 : Fills 8 8 5 3 2 14 27 :=
  @Fills.splitB 8 4 4 5 2 1 0 2 14 14 13 (box_1135) (box_9.swap23)

private theorem box_1430 : Fills 16 8 5 5 0 30 53 :=
  @Fills.splitA 8 8 8 5 2 3 0 16 14 26 27 (box_1428) (box_1429)

private theorem box_1431 : Fills 16 16 5 10 0 25 106 :=
  @Fills.splitB 16 8 8 5 5 5 0 0 25 53 53 (box_1430) (box_1430)

private theorem box_1432 : Fills 8 8 5 3 1 15 27 :=
  @Fills.splitB 8 4 4 5 3 0 0 1 15 11 16 (box_263.swap23) (box_413)

private theorem box_1433 : Fills 8 2 6 0 1 23 7 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677372634772423543051272824020881552647366814446077843001131890569709560157243749506458226857779418775146562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1434 : Fills 8 8 6 2 1 21 28 :=
  @Fills.splitB 8 2 6 6 0 2 1 0 21 7 21 (box_1433) (box_764)

private theorem box_1435 : Fills 8 8 11 5 2 36 25 :=
  @Fills.splitC 8 8 5 6 3 2 1 1 15 21 25 (box_1432) (box_1434)

private theorem box_1436 : Fills 8 8 5 2 2 17 26 :=
  @Fills.splitB 8 4 4 5 1 1 1 1 17 13 13 (box_254.swap23) (box_254.swap23)

private theorem box_1437 : Fills 8 8 6 0 3 24 28 :=
  @Fills.splitB 8 4 4 6 0 0 3 0 24 12 16 (box_1282.swap23) (box_1398)

private theorem box_1438 : Fills 8 8 11 2 5 41 26 :=
  @Fills.splitC 8 8 5 6 2 0 2 3 17 24 26 (box_1436) (box_1437)

private theorem box_1439 : Fills 16 8 11 7 0 77 51 :=
  @Fills.splitA 8 8 8 11 5 2 0 36 41 25 26 (box_1435) (box_1438)

private theorem box_1440 : Fills 16 16 11 14 0 70 102 :=
  @Fills.splitB 16 8 8 11 7 7 0 0 70 51 51 (box_1439) (box_1439)

private theorem box_1441 : Fills 16 16 16 24 0 95 92 :=
  @Fills.splitC 16 16 5 11 10 14 0 0 25 70 92 (box_1431) (box_1440)

private theorem box_1442 : Fills 16 16 23 38 0 130 78 :=
  @Fills.splitC 16 16 7 16 14 24 0 0 35 95 78 (box_1427) (box_1441)

private theorem box_1443 : Fills 16 32 23 76 0 92 156 :=
  @Fills.splitB 16 16 16 23 38 38 0 0 92 78 78 (box_1442) (box_1442)

private theorem box_1444 : Fills 16 37 23 85 0 83 185 :=
  @Fills.splitB 16 5 32 23 9 76 0 0 83 29 156 (box_1421) (box_1443)

private theorem box_1445 : Fills 8 8 6 0 2 25 28 :=
  @Fills.splitB 8 4 4 6 0 0 1 1 25 14 14 (box_1386) (box_1386)

private theorem box_1446 : Fills 8 8 6 4 2 18 24 :=
  @Fills.splitB 8 4 4 6 2 2 1 1 18 12 12 (box_117.swap23) (box_117.swap23)

private theorem box_1447 : Fills 8 8 12 4 4 43 24 :=
  @Fills.splitC 8 8 6 6 0 4 2 2 25 18 24 (box_1445) (box_1446)

private theorem box_1448 : Fills 16 8 12 8 0 83 50 :=
  @Fills.splitA 8 8 8 12 4 4 0 43 40 24 26 (box_1447) (box_1367)

private theorem box_1449 : Fills 8 8 7 5 3 18 25 :=
  @Fills.splitB 8 4 4 7 2 3 1 2 18 14 11 (box_1112) (box_148.swap23)

private theorem box_1450 : Fills 8 8 13 7 6 37 23 :=
  @Fills.splitC 8 8 6 7 2 5 3 3 19 18 23 (box_1265) (box_1449)

private theorem box_1451 : Fills 8 8 6 4 3 17 24 :=
  @Fills.splitB 8 4 4 6 2 2 3 0 17 10 14 (box_664.swap23) (box_793.swap23)

private theorem box_1452 : Fills 8 8 13 6 7 41 22 :=
  @Fills.splitC 8 8 6 7 4 2 3 4 17 24 22 (box_1451) (box_1099)

private theorem box_1453 : Fills 16 8 13 13 0 78 45 :=
  @Fills.splitA 8 8 8 13 7 6 0 37 41 23 22 (box_1450) (box_1452)

private theorem box_1454 : Fills 16 8 25 21 0 161 37 :=
  @Fills.splitC 16 8 12 13 8 13 0 0 83 78 37 (box_1448) (box_1453)

private theorem box_1455 : Fills 8 7 2 0 2 6 27 :=
  check_sound (decodeTree 32 63 6210279652911832322372179198304273329574721171739141055338037778903658826475962004023000371799923654573796203395573383913889611440475695300654928197163364552496176297499032058844426299734003081237069872670421857371120683641646153858).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1456 : Fills 8 7 8 2 3 26 25 :=
  @Fills.splitC 8 7 2 6 0 2 2 1 6 20 25 (box_1455) (box_891)

private theorem box_1457 : Fills 8 13 8 6 6 22 42 :=
  @Fills.splitB 8 6 7 8 4 2 3 3 22 17 25 (box_1451.swap23) (box_1456)

private theorem box_1458 : Fills 16 13 8 12 0 44 84 :=
  @Fills.splitA 8 8 13 8 6 6 0 22 22 42 42 (box_1457) (box_1457)

private theorem box_1459 : Fills 4 6 7 1 1 12 11 :=
  @Fills.splitC 4 6 3 4 0 1 0 1 6 6 11 (box_1069.swap23) (box_353.swap23)

private theorem box_1460 : Fills 8 6 7 2 0 24 22 :=
  @Fills.splitA 4 4 6 7 1 1 0 12 12 11 11 (box_1459) (box_1459)

private theorem box_1461 : Fills 8 13 7 5 3 21 43 :=
  @Fills.splitB 8 6 7 7 2 3 0 3 21 22 21 (box_1460) (box_1077)

private theorem box_1462 : Fills 8 7 4 0 1 16 26 :=
  @Fills.splitA 4 4 7 4 0 0 1 8 8 13 13 (box_600) (box_600)

private theorem box_1463 : Fills 8 7 8 1 3 29 25 :=
  @Fills.splitC 8 7 4 4 0 1 1 2 16 13 25 (box_1462) (box_427)

private theorem box_1464 : Fills 8 13 8 3 5 27 45 :=
  @Fills.splitB 8 6 7 8 2 1 2 3 27 20 25 (box_1297) (box_1463)

private theorem box_1465 : Fills 8 13 15 8 8 48 40 :=
  @Fills.splitC 8 13 7 8 5 3 3 5 21 27 40 (box_1461) (box_1464)

private theorem box_1466 : Fills 16 13 15 16 0 96 80 :=
  @Fills.splitA 8 8 13 15 8 8 0 48 48 40 40 (box_1465) (box_1465)

private theorem box_1467 : Fills 16 13 17 19 0 107 77 :=
  @Fills.splitC 16 13 2 15 3 16 0 0 11 96 77 (box_914.swap23) (box_1466)

private theorem box_1468 : Fills 16 13 25 31 0 151 65 :=
  @Fills.splitC 16 13 8 17 12 19 0 0 44 107 65 (box_1458) (box_1467)

private theorem box_1469 : Fills 16 8 2 2 0 12 56 :=
  @Fills.splitA 8 8 8 2 1 1 0 6 6 28 28 (box_916.swap23) (box_916.swap23)

private theorem box_1470 : Fills 16 16 2 4 0 10 112 :=
  @Fills.splitB 16 8 8 2 2 2 0 0 10 56 56 (box_1469) (box_1469)

private theorem box_1471 : Fills 16 16 25 42 0 140 74 :=
  @Fills.splitC 16 16 2 23 4 38 0 0 10 130 74 (box_1470) (box_1442)

private theorem box_1472 : Fills 16 29 25 73 0 109 139 :=
  @Fills.splitB 16 13 16 25 31 42 0 0 109 65 74 (box_1468) (box_1471)

private theorem box_1473 : Fills 16 37 25 94 0 88 176 :=
  @Fills.splitB 16 8 29 25 21 73 0 0 88 37 139 (box_1454) (box_1472)

private theorem box_1474 : Fills 16 37 48 179 0 171 91 :=
  @Fills.splitC 16 37 23 25 85 94 0 0 83 88 91 (box_1444) (box_1473)

private theorem box_1475 : Fills 16 72 48 350 0 0 175 :=
  @Fills.splitB 16 35 37 48 171 179 0 0 0 84 91 (box_1411) (box_1474)

private theorem box_1476 : Fills 16 72 72 525 0 0 0 :=
  @Fills.splitC 16 72 24 48 175 350 0 0 0 0 0 (box_1355) (box_1475)

private theorem box_1477 : Fills 8 5 3 1 1 11 15 :=
  check_sound (decodeTree 16 63 215572616522957808030738935596180943886735165487723407168003273772427703332755293623474027607202945022289239139974348828814719930978806540951329034225606722).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1478 : Fills 8 9 3 2 1 10 28 :=
  @Fills.splitB 8 4 5 3 1 1 0 1 10 13 15 (box_1124) (box_1477)

private theorem box_1479 : Fills 8 4 3 0 1 10 16 :=
  check_sound (decodeTree 16 63 32602522207532109998658932678948466885187132857385063153337132723911899287524473868556718146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1480 : Fills 8 5 3 1 1 9 18 :=
  check_sound (decodeTree 16 63 60678297215254725832203953183093385887215692282784640092095515097400051783340798226151882028610113469087496987734026849815153866251198316616517158386480035040892590702658).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1481 : Fills 8 9 3 1 2 9 34 :=
  @Fills.splitB 8 4 5 3 0 1 1 1 9 16 18 (box_1479) (box_1480)

private theorem box_1482 : Fills 16 9 3 3 0 19 62 :=
  @Fills.splitA 8 8 9 3 2 1 0 10 9 28 34 (box_1478) (box_1481)

private theorem box_1483 : Fills 16 18 3 6 0 16 124 :=
  @Fills.splitB 16 9 9 3 3 3 0 0 16 62 62 (box_1482) (box_1482)

private theorem box_1484 : Fills 8 9 3 0 2 10 37 :=
  check_sound (decodeTree 32 63 6668243361181743806745182599307031666364160771540128819269583041658470434699954678483050078978816711756507522296982237525447271976309728464371341362687967736001465123255586863386169199277410511057838534373855966880340670553853881232427876483).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1485 : Fills 8 9 3 2 0 10 30 :=
  @Fills.splitB 8 4 5 3 1 1 0 0 10 13 17 (box_1124) (box_1164)

private theorem box_1486 : Fills 16 9 3 2 0 20 67 :=
  @Fills.splitA 8 8 9 3 0 2 0 10 10 37 30 (box_1484) (box_1485)

private theorem box_1487 : Fills 8 4 3 0 0 9 20 :=
  check_sound (decodeTree 16 63 57603673885609175911261879615800901992167644859118585072499497269752370158172424867914011415145695902504208363041692812123653830507956601672617419474883157388177474).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1488 : Fills 8 5 3 0 3 9 17 :=
  check_sound (decodeTree 16 63 52578896148425886650326017260295221984271334232692388666088245953022660902125378435997146928811277037276370719538507372178618591358086434864103855697986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1489 : Fills 8 9 3 0 3 9 37 :=
  @Fills.splitB 8 4 5 3 0 0 0 3 9 20 17 (box_1487) (box_1488)

private theorem box_1490 : Fills 16 9 3 3 0 19 61 :=
  @Fills.splitA 8 8 9 3 3 0 0 10 9 24 37 (box_1127) (box_1489)

private theorem box_1491 : Fills 16 18 3 5 0 17 128 :=
  @Fills.splitB 16 9 9 3 2 3 0 0 17 67 61 (box_1486) (box_1490)

private theorem box_1492 : Fills 16 36 3 11 0 11 252 :=
  @Fills.splitB 16 18 18 3 6 5 0 0 11 124 128 (box_1483) (box_1491)

private theorem box_1493 : Fills 8 5 3 1 0 10 19 :=
  check_sound (decodeTree 16 63 11093399026960119117218655607771981023245832403515214016702801705253441548575454868169869471614819751124351584850919723860762374194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1494 : Fills 8 5 3 1 1 10 16 :=
  check_sound (decodeTree 16 63 39411670467473382179046323897509228911125349172234752908585167242529423554136409785764406416493266203268264207331378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1495 : Fills 8 10 3 2 1 9 35 :=
  @Fills.splitB 8 5 5 3 1 1 0 1 9 19 16 (box_1493) (box_1494)

private theorem box_1496 : Fills 8 10 3 1 2 10 35 :=
  @Fills.splitB 8 5 5 3 0 1 1 1 10 19 16 (box_189) (box_1494)

private theorem box_1497 : Fills 16 10 3 3 0 19 70 :=
  @Fills.splitA 8 8 10 3 2 1 0 9 10 35 35 (box_1495) (box_1496)

private theorem box_1498 : Fills 16 19 3 6 0 16 131 :=
  @Fills.splitB 16 9 10 3 3 3 0 0 16 61 70 (box_1490) (box_1497)

private theorem box_1499 : Fills 16 37 3 11 0 11 259 :=
  @Fills.splitB 16 18 19 3 5 6 0 0 11 128 131 (box_1491) (box_1498)

private theorem box_1500 : Fills 16 73 3 22 0 0 511 :=
  @Fills.splitB 16 36 37 3 11 11 0 0 0 252 259 (box_1492) (box_1499)

private theorem box_1501 : Fills 8 3 6 1 0 21 11 :=
  check_sound (decodeTree 16 63 57603673885612437314160995406326035170761291766980856432418115781427607645276137277389683048565429797090244262082583163157888813526637642648997947902179549426897186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1502 : Fills 8 9 6 3 0 19 33 :=
  @Fills.splitB 8 3 6 6 1 2 0 0 19 11 22 (box_1501) (box_940)

private theorem box_1503 : Fills 16 9 6 3 0 41 68 :=
  @Fills.splitA 8 8 9 6 3 0 0 19 22 33 35 (box_1502) (box_1395)

private theorem box_1504 : Fills 16 9 6 6 0 38 58 :=
  @Fills.splitA 8 8 9 6 3 3 0 19 19 29 29 (box_991) (box_991)

private theorem box_1505 : Fills 16 18 6 9 0 35 126 :=
  @Fills.splitB 16 9 9 6 3 6 0 0 35 68 58 (box_1503) (box_1504)

private theorem box_1506 : Fills 16 18 6 12 0 32 116 :=
  @Fills.splitB 16 9 9 6 6 6 0 0 32 58 58 (box_1504) (box_1504)

private theorem box_1507 : Fills 16 36 6 21 0 23 242 :=
  @Fills.splitB 16 18 18 6 9 12 0 0 23 126 116 (box_1505) (box_1506)

private theorem box_1508 : Fills 8 2 8 1 1 24 7 :=
  check_sound (decodeTree 32 63 277282780798059810278036337778523649859174310093042467291891157156695044291663611545760340687774303536180006468686532544403620092829300068872464532770957346213061698837156199812540405637304222348544998034441887018823777885617304303485041378792472916164104273931291750962299012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1509 : Fills 16 2 8 2 0 52 13 :=
  @Fills.splitA 8 8 2 8 1 1 0 24 28 7 6 (box_1508) (box_916)

private theorem box_1510 : Fills 8 2 8 0 1 28 8 :=
  check_sound (decodeTree 32 63 8863615758389680470802733123589680434045807717612578702387467274204536511560926108615675118809930794928806922141640623915528112114813843747119299321190082659463394842715412603086220763116477925048082020637925862700418391999007572522613518839175832602602319083038085524454637700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1511 : Fills 8 2 8 1 0 32 6 :=
  check_sound (decodeTree 32 63 5783779151084231077905669361819905718179288113922887216360518156774124798524427943360830936132599337884254601785862203855413094874987330448394164924154511121047651141282712083990182679163849785184301467923834761297012981892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1512 : Fills 16 2 8 1 0 60 14 :=
  @Fills.splitA 8 8 2 8 0 1 0 28 32 8 6 (box_1510) (box_1511)

private theorem box_1513 : Fills 16 2 16 3 0 112 12 :=
  @Fills.splitC 16 2 8 8 2 1 0 0 52 60 12 (box_1509) (box_1512)

private theorem box_1514 : Fills 8 2 5 0 0 20 8 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677946009426421059018871751246758372529911771874903490336471793807342750049708636703402645312228742897377346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1515 : Fills 8 2 10 1 1 32 7 :=
  @Fills.splitC 8 2 5 5 0 1 0 1 20 12 7 (box_1514) (box_325.swap23)

private theorem box_1516 : Fills 8 2 4 0 0 18 7 :=
  check_sound (decodeTree 16 63 29657280769636758539198173887030367057628553222674344058638592179170940360622146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1517 : Fills 8 2 10 1 1 37 6 :=
  @Fills.splitC 8 2 4 6 0 1 0 1 18 19 6 (box_1516) (box_336.swap23)

private theorem box_1518 : Fills 16 2 10 2 0 69 13 :=
  @Fills.splitA 8 8 2 10 1 1 0 32 37 7 6 (box_1515) (box_1517)

private theorem box_1519 : Fills 16 2 18 3 0 129 12 :=
  @Fills.splitC 16 2 8 10 1 2 0 0 60 69 12 (box_1512) (box_1518)

private theorem box_1520 : Fills 16 2 34 6 0 241 9 :=
  @Fills.splitC 16 2 16 18 3 3 0 0 112 129 9 (box_1513) (box_1519)

private theorem box_1521 : Fills 8 8 3 1 1 10 29 :=
  check_sound (decodeTree 16 63 4150533333543455692240750600197196193277157195100202550786290688181749092336980326473416378771598183693733513491864398617367959331952237172502475941886621736934894200321041643471155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1522 : Fills 16 8 3 2 0 20 58 :=
  @Fills.splitA 8 8 8 3 1 1 0 10 10 29 29 (box_1521) (box_1521)

private theorem box_1523 : Fills 16 17 3 5 0 17 119 :=
  @Fills.splitB 16 8 9 3 2 3 0 0 17 58 61 (box_1522) (box_1490)

private theorem box_1524 : Fills 16 34 3 10 0 12 238 :=
  @Fills.splitB 16 17 17 3 5 5 0 0 12 119 119 (box_1523) (box_1523)

private theorem box_1525 : Fills 8 4 8 0 3 26 16 :=
  @Fills.splitC 8 4 4 4 0 0 2 1 12 14 16 (box_1) (box_32.swap23)

private theorem box_1526 : Fills 8 4 15 0 5 50 16 :=
  @Fills.splitC 8 4 7 8 0 0 2 3 24 26 16 (box_1423) (box_1525)

private theorem box_1527 : Fills 2 4 7 1 0 6 3 :=
  check_sound (decodeTree 8 63 432623100477687678590899488433956145911560764617815500302254185492508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1528 : Fills 6 4 7 0 1 23 10 :=
  check_sound (decodeTree 16 63 9126274125584277974274831629911631145021728968543601452388800755867138186761165031998167445572370821318562554915788188864498157082966590389115056738026386170746646207807573467287972668393459764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1529 : Fills 8 4 7 1 0 29 13 :=
  @Fills.splitA 2 6 4 7 1 0 0 6 23 3 10 (box_1527) (box_1528)

private theorem box_1530 : Fills 8 4 8 4 0 26 10 :=
  @Fills.splitC 8 4 4 4 2 2 0 0 13 13 10 (box_811.swap23) (box_811.swap23)

private theorem box_1531 : Fills 8 4 15 5 0 55 9 :=
  @Fills.splitC 8 4 7 8 1 4 0 0 29 26 9 (box_1529) (box_1530)

private theorem box_1532 : Fills 16 4 15 5 0 105 25 :=
  @Fills.splitA 8 8 4 15 0 5 0 50 55 16 9 (box_1526) (box_1531)

private theorem box_1533 : Fills 8 4 8 0 2 30 15 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 15 15 15 (box_429) (box_429)

private theorem box_1534 : Fills 8 4 2 1 0 6 14 :=
  check_sound (decodeTree 16 63 32602522207532109998548073389361686900361710049981019189872201941945550016726031291458793538).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1535 : Fills 8 4 8 2 0 29 13 :=
  @Fills.splitC 8 4 2 6 1 1 0 0 6 23 13 (box_1534) (box_1283.swap23)

private theorem box_1536 : Fills 16 4 8 2 0 59 28 :=
  @Fills.splitA 8 8 4 8 0 2 0 30 29 15 13 (box_1533) (box_1535)

private theorem box_1537 : Fills 16 4 8 4 0 50 26 :=
  @Fills.splitA 8 8 4 8 2 2 0 25 25 13 13 (box_430.swap23) (box_430.swap23)

private theorem box_1538 : Fills 16 4 16 6 0 109 24 :=
  @Fills.splitC 16 4 8 8 2 4 0 0 59 50 24 (box_1536) (box_1537)

private theorem box_1539 : Fills 16 4 31 11 0 214 19 :=
  @Fills.splitC 16 4 15 16 5 6 0 0 105 109 19 (box_1532) (box_1538)

private theorem box_1540 : Fills 8 13 7 4 3 23 43 :=
  @Fills.splitB 8 6 7 7 2 2 1 2 23 20 23 (box_891.swap23) (box_1243.swap23)

private theorem box_1541 : Fills 8 13 15 10 10 45 37 :=
  @Fills.splitC 8 13 7 8 4 6 3 7 23 22 37 (box_1540) (box_1452.swap23)

private theorem box_1542 : Fills 16 13 15 20 0 90 74 :=
  @Fills.splitA 8 8 13 15 10 10 0 45 45 37 37 (box_1541) (box_1541)

private theorem box_1543 : Fills 16 26 15 40 0 70 148 :=
  @Fills.splitB 16 13 13 15 20 20 0 0 70 74 74 (box_1542) (box_1542)

private theorem box_1544 : Fills 16 30 15 45 0 65 173 :=
  @Fills.splitB 16 4 26 15 5 40 0 0 65 25 148 (box_1532) (box_1543)

private theorem box_1545 : Fills 8 8 4 0 2 14 32 :=
  @Fills.splitB 8 4 4 4 0 0 1 1 14 16 16 (box_32.swap23) (box_32.swap23)

private theorem box_1546 : Fills 8 8 8 0 4 28 32 :=
  @Fills.splitC 8 8 4 4 0 0 2 2 14 14 32 (box_1545) (box_1545)

private theorem box_1547 : Fills 8 4 4 0 0 18 14 :=
  check_sound (decodeTree 16 63 14749254855469480394136753191055495812681248819762180095695849828725395355789069318437585929407231107155692013579543841525545422412787960200662707587949985570209955906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1548 : Fills 8 8 4 0 0 18 28 :=
  @Fills.splitB 8 4 4 4 0 0 0 0 18 14 14 (box_1547) (box_1547)

private theorem box_1549 : Fills 8 8 4 4 0 11 24 :=
  @Fills.splitB 8 4 4 4 2 2 0 0 11 12 12 (box_811.swap23) (box_811.swap23)

private theorem box_1550 : Fills 8 8 8 4 0 29 24 :=
  @Fills.splitC 8 8 4 4 0 4 0 0 18 11 24 (box_1548) (box_1549)

private theorem box_1551 : Fills 16 8 8 4 0 57 56 :=
  @Fills.splitA 8 8 8 8 0 4 0 28 29 32 24 (box_1546) (box_1550)

private theorem box_1552 : Fills 8 8 4 4 2 8 26 :=
  @Fills.splitB 8 4 4 4 2 2 1 1 8 13 13 (box_4.swap23) (box_4.swap23)

private theorem box_1553 : Fills 8 8 8 4 4 23 26 :=
  @Fills.splitC 8 8 4 4 0 4 2 2 15 8 26 (box_1533.swap23) (box_1552)

private theorem box_1554 : Fills 16 8 8 8 0 46 52 :=
  @Fills.splitA 8 8 8 8 4 4 0 23 23 26 26 (box_1553) (box_1553)

private theorem box_1555 : Fills 16 8 16 12 0 103 48 :=
  @Fills.splitC 16 8 8 8 4 8 0 0 57 46 48 (box_1551) (box_1554)

private theorem box_1556 : Fills 8 4 4 0 1 13 17 :=
  check_sound (decodeTree 16 63 16213991859371810619661879719588860614439002487636086952928531098611938747233852666971752513774862891912367764803100088337406231891943988709265357413513289401603486377730683527234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1557 : Fills 8 8 4 2 2 11 29 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 11 17 12 (box_1556) (box_21.swap23)

private theorem box_1558 : Fills 16 8 4 4 0 23 56 :=
  @Fills.splitA 8 8 8 4 2 2 0 12 11 27 29 (box_1106) (box_1557)

private theorem box_1559 : Fills 16 16 4 10 0 17 103 :=
  @Fills.splitB 16 8 8 4 4 6 0 0 17 56 47 (box_1558) (box_6)

private theorem box_1560 : Fills 7 3 6 3 0 16 6 :=
  check_sound (decodeTree 8 63 535561457933116628803124483056947018810671639927172812367131054496974494699897887981392009764058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1561 : Fills 7 7 6 3 2 16 19 :=
  @Fills.splitB 7 3 4 6 3 0 0 2 16 6 13 (box_1560) (box_994.swap23)

private theorem box_1562 : Fills 7 7 12 6 4 32 16 :=
  @Fills.splitC 7 7 6 6 3 3 2 2 16 16 16 (box_1561) (box_1561)

private theorem box_1563 : Fills 9 7 6 2 3 23 25 :=
  @Fills.splitA 4 5 7 6 1 1 3 11 12 10 15 (box_354) (box_1038)

private theorem box_1564 : Fills 9 7 12 4 6 46 23 :=
  @Fills.splitC 9 7 6 6 2 2 3 3 23 23 23 (box_1563) (box_1563)

private theorem box_1565 : Fills 16 7 12 10 0 78 39 :=
  @Fills.splitA 7 9 7 12 6 4 0 32 46 16 23 (box_1562) (box_1564)

private theorem box_1566 : Fills 16 16 12 22 0 66 91 :=
  @Fills.splitB 16 7 9 12 10 12 0 0 66 39 52 (box_1565) (box_993)

private theorem box_1567 : Fills 16 16 16 32 0 83 81 :=
  @Fills.splitC 16 16 4 12 10 22 0 0 17 66 81 (box_1559) (box_1566)

private theorem box_1568 : Fills 16 18 16 35 0 80 93 :=
  @Fills.splitB 16 2 16 16 3 32 0 0 80 12 81 (box_1513) (box_1567)

private theorem box_1569 : Fills 16 26 16 47 0 68 141 :=
  @Fills.splitB 16 8 18 16 12 35 0 0 68 48 93 (box_1555) (box_1568)

private theorem box_1570 : Fills 16 28 16 50 0 65 153 :=
  @Fills.splitB 16 2 26 16 3 47 0 0 65 12 141 (box_1513) (box_1569)

private theorem box_1571 : Fills 16 30 16 53 0 62 165 :=
  @Fills.splitB 16 2 28 16 3 50 0 0 62 12 153 (box_1513) (box_1570)

private theorem box_1572 : Fills 16 30 31 98 0 127 120 :=
  @Fills.splitC 16 30 15 16 45 53 0 0 65 62 120 (box_1544) (box_1571)

private theorem box_1573 : Fills 16 34 31 109 0 116 139 :=
  @Fills.splitB 16 4 30 31 11 98 0 0 116 19 120 (box_1539) (box_1572)

private theorem box_1574 : Fills 16 34 34 119 0 128 129 :=
  @Fills.splitC 16 34 3 31 10 109 0 0 12 116 129 (box_1524) (box_1573)

private theorem box_1575 : Fills 16 36 34 125 0 122 138 :=
  @Fills.splitB 16 2 34 34 6 119 0 0 122 9 129 (box_1520) (box_1574)

private theorem box_1576 : Fills 16 36 40 146 0 145 117 :=
  @Fills.splitC 16 36 6 34 21 125 0 0 23 122 117 (box_1507) (box_1575)

private theorem box_1577 : Fills 16 36 46 167 0 168 96 :=
  @Fills.splitC 16 36 6 40 21 146 0 0 23 145 96 (box_1507) (box_1576)

private theorem box_1578 : Fills 16 36 52 188 0 191 75 :=
  @Fills.splitC 16 36 6 46 21 167 0 0 23 168 75 (box_1507) (box_1577)

private theorem box_1579 : Fills 16 36 58 209 0 214 54 :=
  @Fills.splitC 16 36 6 52 21 188 0 0 23 191 54 (box_1507) (box_1578)

private theorem box_1580 : Fills 16 36 64 230 0 237 33 :=
  @Fills.splitC 16 36 6 58 21 209 0 0 23 214 33 (box_1507) (box_1579)

private theorem box_1581 : Fills 16 36 70 251 0 260 12 :=
  @Fills.splitC 16 36 6 64 21 230 0 0 23 237 12 (box_1507) (box_1580)

private theorem box_1582 : Fills 8 4 4 0 0 16 16 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305490498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1583 : Fills 8 4 8 0 1 30 16 :=
  @Fills.splitC 8 4 4 4 0 0 0 1 16 14 16 (box_1582) (box_32.swap23)

private theorem box_1584 : Fills 8 9 8 3 3 27 30 :=
  @Fills.splitB 8 4 5 8 0 3 1 2 27 16 14 (box_1583) (box_1429.swap23)

private theorem box_1585 : Fills 16 9 8 6 0 54 60 :=
  @Fills.splitA 8 8 9 8 3 3 0 27 27 30 30 (box_1584) (box_1584)

private theorem box_1586 : Fills 2 9 2 0 0 2 9 :=
  check_sound (decodeTree 8 63 349471323626139398120986104266065829281827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1587 : Fills 2 9 7 0 9 5 9 :=
  check_sound (decodeTree 8 63 820748285092622584552078983068039737108223191757466860181696213263537518846085863108495708885915269427662905506497466733232280867042383425898734831651).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1588 : Fills 2 9 9 0 9 7 9 :=
  @Fills.splitC 2 9 2 7 0 0 0 9 2 5 9 (box_1586) (box_1587)

private theorem box_1589 : Fills 8 4 4 2 0 14 11 :=
  check_sound (decodeTree 8 63 3130895790642300385179247448414500428070492762989132008405213395738860948121973437461875782215068481940200502157264572898153122773948348565650978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1590 : Fills 8 9 4 4 0 12 26 :=
  @Fills.splitB 8 4 5 4 2 2 0 0 12 11 15 (box_1589) (box_1135.swap23)

private theorem box_1591 : Fills 4 5 5 0 5 7 9 :=
  check_sound (decodeTree 8 63 625304164349136584743623480284297852811558563704853536973256722949084049486666247165067250321900519684235240032274).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1592 : Fills 4 5 5 5 0 8 0 :=
  check_sound (decodeTree 8 63 1324048946996599213456719916921434314673674426989508399660362577070096610369534326690940665804666479166156894379855349145620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1593 : Fills 8 5 5 5 0 15 9 :=
  @Fills.splitA 4 4 5 5 0 5 0 7 8 9 0 (box_1591) (box_1592)

private theorem box_1594 : Fills 8 9 5 5 0 15 25 :=
  @Fills.splitB 8 4 5 5 0 5 0 0 15 16 9 (box_455) (box_1593)

private theorem box_1595 : Fills 8 9 9 9 0 27 21 :=
  @Fills.splitC 8 9 4 5 4 5 0 0 12 15 21 (box_1590) (box_1594)

private theorem box_1596 : Fills 10 9 9 9 0 34 30 :=
  @Fills.splitA 2 8 9 9 0 9 0 7 27 9 21 (box_1588) (box_1595)

private theorem box_1597 : Fills 12 9 9 9 0 41 39 :=
  @Fills.splitA 2 10 9 9 0 9 0 7 34 9 30 (box_1588) (box_1596)

private theorem box_1598 : Fills 14 9 9 9 0 48 48 :=
  @Fills.splitA 2 12 9 9 0 9 0 7 41 9 39 (box_1588) (box_1597)

private theorem box_1599 : Fills 16 9 9 9 0 55 57 :=
  @Fills.splitA 2 14 9 9 0 9 0 7 48 9 48 (box_1588) (box_1598)

private theorem box_1600 : Fills 16 9 17 15 0 109 51 :=
  @Fills.splitC 16 9 8 9 6 9 0 0 54 55 51 (box_1585) (box_1599)

private theorem box_1601 : Fills 16 18 17 30 0 94 102 :=
  @Fills.splitB 16 9 9 17 15 15 0 0 94 51 51 (box_1600) (box_1600)

private theorem box_1602 : Fills 16 18 34 60 0 188 72 :=
  @Fills.splitC 16 18 17 17 30 30 0 0 94 94 72 (box_1601) (box_1601)

private theorem box_1603 : Fills 8 4 8 3 1 25 12 :=
  @Fills.splitC 8 4 4 4 2 1 0 1 12 13 12 (box_811) (box_40.swap23)

private theorem box_1604 : Fills 8 9 8 5 3 23 29 :=
  @Fills.splitB 8 4 5 8 3 2 1 2 23 12 17 (box_1603) (box_1436.swap23)

private theorem box_1605 : Fills 8 5 4 1 0 17 15 :=
  check_sound (decodeTree 16 63 14749254855469480803313505773041970090109351860455268677063060614004684636651171573228142276618432113693583164778225035736223109209083798940407360945345996937651388482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1606 : Fills 8 5 8 3 3 27 13 :=
  @Fills.splitC 8 5 4 4 2 1 3 0 10 17 13 (box_245) (box_1605)

private theorem box_1607 : Fills 8 9 8 3 5 27 28 :=
  @Fills.splitB 8 4 5 8 0 3 2 3 27 15 13 (box_1533) (box_1606)

private theorem box_1608 : Fills 16 9 8 8 0 50 57 :=
  @Fills.splitA 8 8 9 8 5 3 0 23 27 29 28 (box_1604) (box_1607)

private theorem box_1609 : Fills 8 3 3 2 0 9 7 :=
  check_sound (decodeTree 8 63 55079978467079096841865827318027126746434106895203196845603368097378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1610 : Fills 8 6 3 3 0 8 17 :=
  check_sound (decodeTree 8 63 11943419611520011112855139132777143272264064904563996873071292626765310753798312859825376235895663876470542552046836020603075909159234696930).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1611 : Fills 8 9 3 5 0 6 24 :=
  @Fills.splitB 8 3 6 3 2 3 0 0 6 7 17 (box_1609) (box_1610)

private theorem box_1612 : Fills 8 6 6 2 0 24 18 :=
  @Fills.splitA 4 4 6 6 1 1 0 11 13 10 8 (box_763.swap23) (box_1359)

private theorem box_1613 : Fills 8 9 6 4 0 22 25 :=
  @Fills.splitB 8 3 6 6 2 2 0 0 22 7 18 (box_1019) (box_1612)

private theorem box_1614 : Fills 8 9 9 9 0 28 20 :=
  @Fills.splitC 8 9 3 6 5 4 0 0 6 22 20 (box_1611) (box_1613)

private theorem box_1615 : Fills 10 9 9 9 0 35 29 :=
  @Fills.splitA 2 8 9 9 0 9 0 7 28 9 20 (box_1588) (box_1614)

private theorem box_1616 : Fills 12 9 9 9 0 42 38 :=
  @Fills.splitA 2 10 9 9 0 9 0 7 35 9 29 (box_1588) (box_1615)

private theorem box_1617 : Fills 14 9 9 9 0 49 47 :=
  @Fills.splitA 2 12 9 9 0 9 0 7 42 9 38 (box_1588) (box_1616)

private theorem box_1618 : Fills 16 9 9 9 0 56 56 :=
  @Fills.splitA 2 14 9 9 0 9 0 7 49 9 47 (box_1588) (box_1617)

private theorem box_1619 : Fills 16 9 17 17 0 106 48 :=
  @Fills.splitC 16 9 8 9 8 9 0 0 50 56 48 (box_1608) (box_1618)

private theorem box_1620 : Fills 8 5 4 0 2 13 20 :=
  check_sound (decodeTree 16 63 21551763144411886589629427623234434822461365855836698281645542558814464583520632138952706501234600063851089467845088177417278328654501159746852928639660771095086503437027135908670535186932441061969418262082519646274).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1621 : Fills 8 5 8 0 2 29 20 :=
  @Fills.splitC 8 5 4 4 0 0 0 2 16 13 20 (box_455.swap23) (box_1620)

private theorem box_1622 : Fills 8 5 8 4 1 25 14 :=
  @Fills.splitC 8 5 4 4 1 3 1 0 14 11 14 (box_213.swap23) (box_263)

private theorem box_1623 : Fills 8 10 8 4 3 25 34 :=
  @Fills.splitB 8 5 5 8 0 4 2 1 25 20 14 (box_1621) (box_1622)

private theorem box_1624 : Fills 8 6 8 1 2 30 21 :=
  @Fills.splitC 8 6 4 4 0 1 1 1 16 14 21 (box_1394.swap23) (box_141)

private theorem box_1625 : Fills 8 10 8 3 4 28 32 :=
  @Fills.splitB 8 4 6 8 2 1 2 2 28 11 21 (box_1557.swap23) (box_1624)

private theorem box_1626 : Fills 16 10 8 7 0 53 66 :=
  @Fills.splitA 8 8 10 8 4 3 0 25 28 34 32 (box_1623) (box_1625)

private theorem box_1627 : Fills 8 5 9 2 1 30 18 :=
  @Fills.splitC 8 5 4 5 0 2 0 1 16 14 18 (box_455.swap23) (box_246.swap23)

private theorem box_1628 : Fills 8 10 9 6 5 26 30 :=
  @Fills.splitB 8 5 5 9 2 4 1 4 26 18 12 (box_1627) (box_247)

private theorem box_1629 : Fills 8 5 9 3 2 28 16 :=
  @Fills.splitC 8 5 4 5 1 2 1 1 13 15 16 (box_254) (box_190)

private theorem box_1630 : Fills 8 10 9 5 6 26 32 :=
  @Fills.splitB 8 5 5 9 2 3 4 2 26 16 16 (box_216.swap23) (box_1629)

private theorem box_1631 : Fills 16 10 9 11 0 52 62 :=
  @Fills.splitA 8 8 10 9 6 5 0 26 26 30 32 (box_1628) (box_1630)

private theorem box_1632 : Fills 16 10 17 18 0 105 55 :=
  @Fills.splitC 16 10 8 9 7 11 0 0 53 52 55 (box_1626) (box_1631)

private theorem box_1633 : Fills 16 19 17 35 0 88 103 :=
  @Fills.splitB 16 9 10 17 17 18 0 0 88 48 55 (box_1619) (box_1632)

private theorem box_1634 : Fills 16 6 8 6 0 52 36 :=
  @Fills.splitA 8 8 6 8 3 3 0 26 26 18 18 (box_754) (box_754)

private theorem box_1635 : Fills 16 6 9 6 0 61 36 :=
  @Fills.splitA 8 8 6 9 3 3 0 29 32 19 17 (box_991.swap23) (box_1393.swap23)

private theorem box_1636 : Fills 16 6 17 12 0 113 30 :=
  @Fills.splitC 16 6 8 9 6 6 0 0 52 61 30 (box_1634) (box_1635)

private theorem box_1637 : Fills 8 7 7 2 2 22 26 :=
  @Fills.splitA 4 4 7 7 1 1 2 11 11 13 13 (box_1242) (box_1242)

private theorem box_1638 : Fills 8 13 7 3 6 21 47 :=
  @Fills.splitB 8 6 7 7 1 2 4 2 21 21 26 (box_1074.swap23) (box_1637)

private theorem box_1639 : Fills 1 7 4 0 1 0 7 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1640 : Fills 7 7 2 0 0 8 21 :=
  check_sound (decodeTree 16 63 2349691860547947571335857918343058112173957377146672083702529587512106891794222763872364982627950993468882995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1641 : Fills 7 7 4 0 1 15 21 :=
  @Fills.splitC 7 7 2 2 0 0 0 1 8 7 21 (box_1640) (box_1195.swap23)

private theorem box_1642 : Fills 8 7 4 0 1 15 28 :=
  @Fills.splitA 1 7 7 4 0 0 1 0 15 7 21 (box_1639) (box_1641)

private theorem box_1643 : Fills 4 7 4 0 2 4 19 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579001512438869400755320031519787025005100158902210694386309713148351539981769183409249496416201301617144272029272944647071684384266633836751866903285046689906884659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1644 : Fills 8 7 4 1 1 13 27 :=
  @Fills.splitA 4 4 7 4 0 1 1 4 9 19 8 (box_1643) (box_68)

private theorem box_1645 : Fills 8 7 8 1 2 28 27 :=
  @Fills.splitC 8 7 4 4 0 1 1 1 15 13 27 (box_1642) (box_1644)

private theorem box_1646 : Fills 8 13 8 4 4 25 46 :=
  @Fills.splitB 8 6 7 8 3 1 2 2 25 19 27 (box_750) (box_1645)

private theorem box_1647 : Fills 8 13 15 7 10 46 43 :=
  @Fills.splitC 8 13 7 8 3 4 6 4 21 25 43 (box_1638) (box_1646)

private theorem box_1648 : Fills 8 13 7 6 4 20 40 :=
  @Fills.splitB 8 6 7 7 3 3 1 3 20 19 21 (box_1260.swap23) (box_1077)

private theorem box_1649 : Fills 8 3 8 0 0 32 12 :=
  @Fills.splitC 8 3 4 4 0 0 0 0 16 16 12 (box_1123.swap23) (box_1123.swap23)

private theorem box_1650 : Fills 8 6 8 0 1 32 23 :=
  @Fills.splitB 8 3 3 8 0 0 0 1 32 12 11 (box_1649) (box_1122.swap23)

private theorem box_1651 : Fills 8 7 8 4 2 28 19 :=
  @Fills.splitC 8 7 4 4 2 2 1 1 14 14 19 (box_1112.swap23) (box_1112.swap23)

private theorem box_1652 : Fills 8 13 8 4 3 28 42 :=
  @Fills.splitB 8 6 7 8 0 4 1 2 28 23 19 (box_1650) (box_1651)

private theorem box_1653 : Fills 8 13 15 10 7 48 36 :=
  @Fills.splitC 8 13 7 8 6 4 4 3 20 28 36 (box_1648) (box_1652)

private theorem box_1654 : Fills 16 13 15 17 0 94 79 :=
  @Fills.splitA 8 8 13 15 7 10 0 46 48 43 36 (box_1647) (box_1653)

private theorem box_1655 : Fills 16 13 17 20 0 105 76 :=
  @Fills.splitC 16 13 2 15 3 17 0 0 11 94 76 (box_914.swap23) (box_1654)

private theorem box_1656 : Fills 16 19 17 32 0 93 106 :=
  @Fills.splitB 16 6 13 17 12 20 0 0 93 30 76 (box_1636) (box_1655)

private theorem box_1657 : Fills 16 19 34 67 0 181 71 :=
  @Fills.splitC 16 19 17 17 35 32 0 0 88 93 71 (box_1633) (box_1656)

private theorem box_1658 : Fills 16 37 34 127 0 121 143 :=
  @Fills.splitB 16 18 19 34 60 67 0 0 121 72 71 (box_1602) (box_1657)

private theorem box_1659 : Fills 16 18 9 18 0 46 114 :=
  @Fills.splitB 16 9 9 9 9 9 0 0 46 57 57 (box_1599) (box_1599)

private theorem box_1660 : Fills 8 8 10 2 3 36 28 :=
  @Fills.splitC 8 8 4 6 0 2 1 2 16 20 28 (box_1583.swap23) (box_1297.swap23)

private theorem box_1661 : Fills 8 8 4 2 1 12 29 :=
  @Fills.splitB 8 4 4 4 0 2 0 1 12 18 11 (box_1547.swap23) (box_21)

private theorem box_1662 : Fills 8 8 6 1 1 22 30 :=
  @Fills.splitB 8 2 6 6 0 1 1 0 22 7 23 (box_1433) (box_1087)

private theorem box_1663 : Fills 8 8 10 3 2 34 28 :=
  @Fills.splitC 8 8 4 6 2 1 1 1 12 22 28 (box_1661) (box_1662)

private theorem box_1664 : Fills 16 8 10 5 0 70 56 :=
  @Fills.splitA 8 8 8 10 2 3 0 36 34 28 28 (box_1660) (box_1663)

private theorem box_1665 : Fills 8 10 5 2 1 18 34 :=
  @Fills.splitB 8 5 5 5 0 2 0 1 18 20 14 (box_1413) (box_246)

private theorem box_1666 : Fills 8 10 5 3 4 14 33 :=
  @Fills.splitB 8 5 5 5 2 1 1 3 14 17 16 (box_190) (box_235)

private theorem box_1667 : Fills 8 10 10 5 5 32 31 :=
  @Fills.splitC 8 10 5 5 2 3 1 4 18 14 31 (box_1665) (box_1666)

private theorem box_1668 : Fills 8 10 4 2 1 14 33 :=
  @Fills.splitB 8 5 5 4 0 2 0 1 14 20 13 (box_455.swap23) (box_174)

private theorem box_1669 : Fills 8 10 6 3 4 19 32 :=
  @Fills.splitB 8 5 5 6 2 1 2 2 19 15 17 (box_571) (box_497)

private theorem box_1670 : Fills 8 10 10 5 5 33 30 :=
  @Fills.splitC 8 10 4 6 2 3 1 4 14 19 30 (box_1668) (box_1669)

private theorem box_1671 : Fills 16 10 10 10 0 65 61 :=
  @Fills.splitA 8 8 10 10 5 5 0 32 33 31 30 (box_1667) (box_1670)

private theorem box_1672 : Fills 16 18 10 15 0 60 117 :=
  @Fills.splitB 16 8 10 10 5 10 0 0 60 56 61 (box_1664) (box_1671)

private theorem box_1673 : Fills 16 18 19 33 0 106 99 :=
  @Fills.splitC 16 18 9 10 18 15 0 0 46 60 99 (box_1659) (box_1672)

private theorem box_1674 : Fills 16 18 36 63 0 200 69 :=
  @Fills.splitC 16 18 17 19 30 33 0 0 94 106 69 (box_1601) (box_1673)

private theorem box_1675 : Fills 8 8 9 3 2 31 27 :=
  @Fills.splitC 8 8 4 5 0 3 1 1 16 15 27 (box_1583.swap23) (box_1432)

private theorem box_1676 : Fills 8 8 2 0 0 9 28 :=
  check_sound (decodeTree 16 63 14749254855469480394136558748671072444132778371489807559199154328344870008934755099467900034630692172100366462003423817516623521467220068471997222863546203600222814275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1677 : Fills 8 8 4 0 1 17 28 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 9 8 28 (box_1676) (box_1510.swap23)

private theorem box_1678 : Fills 8 8 9 2 3 34 26 :=
  @Fills.splitC 8 8 4 5 0 2 1 2 17 17 26 (box_1677) (box_1436)

private theorem box_1679 : Fills 16 8 9 5 0 65 53 :=
  @Fills.splitA 8 8 8 9 3 2 0 31 34 27 26 (box_1675) (box_1678)

private theorem box_1680 : Fills 8 8 4 0 3 14 30 :=
  @Fills.splitB 8 4 4 4 0 0 2 1 14 14 16 (box_43) (box_32.swap23)

private theorem box_1681 : Fills 8 8 9 3 6 27 27 :=
  @Fills.splitC 8 8 4 5 0 3 3 3 14 13 27 (box_1680) (box_1606.swap23)

private theorem box_1682 : Fills 8 8 9 6 3 27 22 :=
  @Fills.splitC 8 8 4 5 4 2 1 2 10 17 22 (box_812) (box_1436)

private theorem box_1683 : Fills 16 8 9 9 0 54 49 :=
  @Fills.splitA 8 8 8 9 3 6 0 27 27 27 22 (box_1681) (box_1682)

private theorem box_1684 : Fills 16 8 18 14 0 119 44 :=
  @Fills.splitC 16 8 9 9 5 9 0 0 65 54 44 (box_1679) (box_1683)

private theorem box_1685 : Fills 8 2 8 0 0 32 8 :=
  check_sound (decodeTree 32 63 8863615758389680471042973662111430841404884763868874921949443581198120624734618889124641769431368404801765220101911519427575069440559891475021204816235385662773385991773930257216412767123739623104810810437226900820413952939642939809692061849362173100857585795349692675048603780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1686 : Fills 8 5 8 0 1 32 19 :=
  @Fills.splitB 8 2 3 8 0 0 0 1 32 8 11 (box_1685) (box_1122.swap23)

private theorem box_1687 : Fills 8 6 8 4 2 28 15 :=
  @Fills.splitC 8 6 4 4 2 2 1 1 14 14 15 (box_181) (box_181)

private theorem box_1688 : Fills 8 11 8 4 3 28 34 :=
  @Fills.splitB 8 5 6 8 0 4 1 2 28 19 15 (box_1686) (box_1687)

private theorem box_1689 : Fills 8 11 8 3 4 26 39 :=
  @Fills.splitB 8 5 6 8 0 3 2 2 26 20 19 (box_1621) (box_750)

private theorem box_1690 : Fills 16 11 8 7 0 54 73 :=
  @Fills.splitA 8 8 11 8 4 3 0 28 26 34 39 (box_1688) (box_1689)

private theorem box_1691 : Fills 8 11 10 6 6 30 34 :=
  @Fills.splitB 8 5 6 10 3 3 4 2 30 14 20 (box_1666.swap23) (box_1080.swap23)

private theorem box_1692 : Fills 16 11 10 12 0 60 68 :=
  @Fills.splitA 8 8 11 10 6 6 0 30 30 34 34 (box_1691) (box_1691)

private theorem box_1693 : Fills 16 11 18 19 0 114 61 :=
  @Fills.splitC 16 11 8 10 7 12 0 0 54 60 61 (box_1690) (box_1692)

private theorem box_1694 : Fills 16 19 18 33 0 100 105 :=
  @Fills.splitB 16 8 11 18 14 19 0 0 100 44 61 (box_1684) (box_1693)

private theorem box_1695 : Fills 16 9 18 18 0 112 47 :=
  @Fills.splitC 16 9 9 9 9 9 0 0 56 56 47 (box_1618) (box_1618)

private theorem box_1696 : Fills 8 10 8 4 5 24 33 :=
  @Fills.splitB 8 5 5 8 2 2 2 3 24 17 16 (box_1436.swap23) (box_1428.swap23)

private theorem box_1697 : Fills 8 10 8 5 4 24 31 :=
  @Fills.splitB 8 4 6 8 2 3 2 2 24 12 19 (box_1106.swap23) (box_750)

private theorem box_1698 : Fills 16 10 8 9 0 48 64 :=
  @Fills.splitA 8 8 10 8 4 5 0 24 24 33 31 (box_1696) (box_1697)

private theorem box_1699 : Fills 16 10 10 10 0 63 63 :=
  @Fills.splitA 8 8 10 10 5 5 0 32 31 31 32 (box_1667) (box_1667.swap23)

private theorem box_1700 : Fills 16 10 18 19 0 111 54 :=
  @Fills.splitC 16 10 8 10 9 10 0 0 48 63 54 (box_1698) (box_1699)

private theorem box_1701 : Fills 16 19 18 37 0 93 101 :=
  @Fills.splitB 16 9 10 18 18 19 0 0 93 47 54 (box_1695) (box_1700)

private theorem box_1702 : Fills 16 19 36 70 0 193 68 :=
  @Fills.splitC 16 19 18 18 33 37 0 0 100 93 68 (box_1694) (box_1701)

private theorem box_1703 : Fills 16 37 36 133 0 130 137 :=
  @Fills.splitB 16 18 19 36 63 70 0 0 130 69 68 (box_1674) (box_1702)

private theorem box_1704 : Fills 16 37 70 260 0 251 10 :=
  @Fills.splitC 16 37 34 36 127 133 0 0 121 130 10 (box_1658) (box_1703)

private theorem box_1705 : Fills 16 73 70 511 0 0 22 :=
  @Fills.splitB 16 36 37 70 251 260 0 0 0 12 10 (box_1581) (box_1704)

private theorem box_1706 : Fills 16 73 73 533 0 0 0 :=
  @Fills.splitC 16 73 3 70 22 511 0 0 0 0 0 (box_1500) (box_1705)

private theorem box_1707 : Fills 8 7 7 2 2 24 24 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 12 12 12 (box_1240) (box_1240)

private theorem box_1708 : Fills 16 7 7 4 0 48 48 :=
  @Fills.splitA 8 8 7 7 2 2 0 24 24 24 24 (box_1707) (box_1707)

private theorem box_1709 : Fills 8 14 7 4 4 22 48 :=
  @Fills.splitB 8 7 7 7 2 2 2 2 22 24 24 (box_1707) (box_1707)

private theorem box_1710 : Fills 16 14 7 8 0 44 96 :=
  @Fills.splitA 8 8 14 7 4 4 0 22 22 48 48 (box_1709) (box_1709)

private theorem box_1711 : Fills 16 21 7 12 0 40 144 :=
  @Fills.splitB 16 7 14 7 4 8 0 0 40 48 96 (box_1708) (box_1710)

private theorem box_1712 : Fills 16 42 7 24 0 28 288 :=
  @Fills.splitB 16 21 21 7 12 12 0 0 28 144 144 (box_1711) (box_1711)

private theorem box_1713 : Fills 16 84 7 48 0 4 576 :=
  @Fills.splitB 16 42 42 7 24 24 0 0 4 288 288 (box_1712) (box_1712)

private theorem box_1714 : Fills 16 91 7 52 0 0 624 :=
  @Fills.splitB 16 7 84 7 4 48 0 0 0 48 576 (box_1708) (box_1713)

private theorem box_1715 : Fills 8 14 14 8 8 44 44 :=
  @Fills.splitC 8 14 7 7 4 4 4 4 22 22 44 (box_1709) (box_1709)

private theorem box_1716 : Fills 16 14 14 16 0 88 88 :=
  @Fills.splitA 8 8 14 14 8 8 0 44 44 44 44 (box_1715) (box_1715)

private theorem box_1717 : Fills 16 21 14 24 0 80 132 :=
  @Fills.splitB 16 7 14 14 8 16 0 0 80 44 88 (box_1710.swap23) (box_1716)

private theorem box_1718 : Fills 16 21 21 36 0 120 120 :=
  @Fills.splitC 16 21 7 14 12 24 0 0 40 80 120 (box_1711) (box_1717)

private theorem box_1719 : Fills 16 42 21 72 0 84 240 :=
  @Fills.splitB 16 21 21 21 36 36 0 0 84 120 120 (box_1718) (box_1718)

private theorem box_1720 : Fills 16 42 42 144 0 168 168 :=
  @Fills.splitC 16 42 21 21 72 72 0 0 84 84 168 (box_1719) (box_1719)

private theorem box_1721 : Fills 16 84 42 288 0 24 336 :=
  @Fills.splitB 16 42 42 42 144 144 0 0 24 168 168 (box_1720) (box_1720)

private theorem box_1722 : Fills 16 84 84 576 0 48 48 :=
  @Fills.splitC 16 84 42 42 288 288 0 0 24 24 48 (box_1721) (box_1721)

private theorem box_1723 : Fills 16 91 84 624 0 0 52 :=
  @Fills.splitB 16 7 84 84 48 576 0 0 0 4 48 (box_1713.swap23) (box_1722)

private theorem box_1724 : Fills 16 91 91 676 0 0 0 :=
  @Fills.splitC 16 91 7 84 52 624 0 0 0 0 0 (box_1714) (box_1723)

private theorem box_1725 : Fills 8 10 2 0 1 7 41 :=
  check_sound (decodeTree 32 63 8863615758389680217348965212477973061463361950016530707126321332363268351524402668707500655680950854106021115423751898553953614019823881722523484246330739544387586483004119488679916690359362130687291767608669700182919821881121842512104908877811492731167633699669802228549419139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1726 : Fills 8 10 2 1 0 7 36 :=
  @Fills.splitB 8 5 5 2 0 1 0 0 7 20 16 (box_1514.swap23) (box_324)

private theorem box_1727 : Fills 16 10 2 1 0 14 77 :=
  @Fills.splitA 8 8 10 2 0 1 0 7 7 41 36 (box_1725) (box_1726)

private theorem box_1728 : Fills 16 22 2 3 0 12 163 :=
  @Fills.splitB 16 10 12 2 1 2 0 0 12 77 86 (box_1727) (box_925.swap23)

private theorem box_1729 : Fills 16 24 2 4 0 11 172 :=
  @Fills.splitB 16 12 12 2 2 2 0 0 11 86 86 (box_925.swap23) (box_925.swap23)

private theorem box_1730 : Fills 16 46 2 7 0 8 335 :=
  @Fills.splitB 16 22 24 2 3 4 0 0 8 163 172 (box_1728) (box_1729)

private theorem box_1731 : Fills 8 11 4 2 1 14 37 :=
  @Fills.splitB 8 5 6 4 0 2 0 1 14 20 17 (box_455.swap23) (box_181)

private theorem box_1732 : Fills 8 11 4 1 2 13 43 :=
  @Fills.splitB 8 5 6 4 1 0 1 1 13 18 25 (box_254) (box_1386.swap23)

private theorem box_1733 : Fills 16 11 4 3 0 27 80 :=
  @Fills.splitA 8 8 11 4 2 1 0 14 13 37 43 (box_1731) (box_1732)

private theorem box_1734 : Fills 8 12 4 2 2 13 42 :=
  @Fills.splitB 8 6 6 4 1 1 1 1 13 21 21 (box_141) (box_141)

private theorem box_1735 : Fills 16 12 4 4 0 26 84 :=
  @Fills.splitA 8 8 12 4 2 2 0 13 13 42 42 (box_1734) (box_1734)

private theorem box_1736 : Fills 16 23 4 7 0 23 164 :=
  @Fills.splitB 16 11 12 4 3 4 0 0 23 80 84 (box_1733) (box_1735)

private theorem box_1737 : Fills 16 10 10 10 0 60 66 :=
  @Fills.splitA 8 8 10 10 5 5 0 30 30 33 33 (box_1670.swap23) (box_1670.swap23)

private theorem box_1738 : Fills 8 10 4 0 2 14 41 :=
  @Fills.splitB 8 4 6 4 0 0 1 1 14 16 25 (box_32.swap23) (box_1386.swap23)

private theorem box_1739 : Fills 4 4 6 0 0 9 10 :=
  check_sound (decodeTree 8 63 414304237046947558082523671800445454545290690503229122916372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1740 : Fills 8 4 6 0 0 21 18 :=
  @Fills.splitA 4 4 4 6 0 0 0 9 12 10 8 (box_1739) (box_1397)

private theorem box_1741 : Fills 8 6 6 0 3 21 23 :=
  @Fills.splitA 4 4 6 6 0 0 3 10 11 12 11 (box_817.swap23) (box_739)

private theorem box_1742 : Fills 8 10 6 0 3 21 41 :=
  @Fills.splitB 8 4 6 6 0 0 0 3 21 18 23 (box_1740) (box_1741)

private theorem box_1743 : Fills 8 10 10 0 5 35 41 :=
  @Fills.splitC 8 10 4 6 0 0 2 3 14 21 41 (box_1738) (box_1742)

private theorem box_1744 : Fills 8 10 4 0 0 18 35 :=
  @Fills.splitB 8 4 6 4 0 0 0 0 18 14 21 (box_1547) (box_1740.swap23)

private theorem box_1745 : Fills 8 10 6 5 0 19 30 :=
  @Fills.splitB 8 5 5 6 2 3 0 0 19 16 14 (box_949) (box_1404)

private theorem box_1746 : Fills 8 10 10 5 0 37 30 :=
  @Fills.splitC 8 10 4 6 0 5 0 0 18 19 30 (box_1744) (box_1745)

private theorem box_1747 : Fills 16 10 10 5 0 72 71 :=
  @Fills.splitA 8 8 10 10 0 5 0 35 37 41 30 (box_1743) (box_1746)

private theorem box_1748 : Fills 16 10 20 15 0 132 61 :=
  @Fills.splitC 16 10 10 10 10 5 0 0 60 72 61 (box_1737) (box_1747)

private theorem box_1749 : Fills 8 7 10 4 3 32 22 :=
  @Fills.splitC 8 7 5 5 0 4 3 0 18 14 22 (box_414) (box_1116.swap23)

private theorem box_1750 : Fills 8 13 10 7 5 29 42 :=
  @Fills.splitB 8 6 7 10 3 4 2 3 29 20 22 (box_1080.swap23) (box_1749)

private theorem box_1751 : Fills 8 6 10 1 2 37 22 :=
  @Fills.splitC 8 6 4 6 0 1 2 0 14 23 22 (box_660) (box_1087.swap23)

private theorem box_1752 : Fills 8 13 10 5 7 33 41 :=
  @Fills.splitB 8 6 7 10 1 4 2 5 33 22 19 (box_1751) (box_1173.swap23)

private theorem box_1753 : Fills 16 13 10 12 0 62 83 :=
  @Fills.splitA 8 8 13 10 7 5 0 29 33 42 41 (box_1750) (box_1752)

private theorem box_1754 : Fills 16 13 20 25 0 122 70 :=
  @Fills.splitC 16 13 10 10 12 13 0 0 62 60 70 (box_1753) (box_1097.swap23)

private theorem box_1755 : Fills 16 23 20 40 0 107 131 :=
  @Fills.splitB 16 10 13 20 15 25 0 0 107 61 70 (box_1748) (box_1754)

private theorem box_1756 : Fills 8 11 8 2 4 26 42 :=
  @Fills.splitB 8 5 6 8 2 0 2 2 26 17 25 (box_1436.swap23) (box_1445.swap23)

private theorem box_1757 : Fills 8 6 3 2 0 10 18 :=
  check_sound (decodeTree 16 63 80655291395074481257243475378278773225902806518893938128184985875262907178342424986050062941293614088589457673068485107344372458148539240322713803016298358142433975460836219812829031550151242792479193911618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1758 : Fills 8 6 8 4 1 28 16 :=
  @Fills.splitC 8 6 3 5 2 2 0 1 10 18 16 (box_1757) (box_565.swap23)

private theorem box_1759 : Fills 8 11 8 4 2 28 35 :=
  @Fills.splitB 8 5 6 8 0 4 1 1 28 19 16 (box_1686) (box_1758)

private theorem box_1760 : Fills 16 11 8 6 0 54 77 :=
  @Fills.splitA 8 8 11 8 2 4 0 26 28 42 35 (box_1756) (box_1759)

private theorem box_1761 : Fills 16 11 16 12 0 108 71 :=
  @Fills.splitC 16 11 8 8 6 6 0 0 54 54 71 (box_1760) (box_1760)

private theorem box_1762 : Fills 16 11 20 15 0 135 68 :=
  @Fills.splitC 16 11 4 16 3 12 0 0 27 108 68 (box_1733) (box_1761)

private theorem box_1763 : Fills 8 6 10 2 1 33 23 :=
  @Fills.splitC 8 6 4 6 0 2 1 0 14 19 23 (box_1386.swap23) (box_1360.swap23)

private theorem box_1764 : Fills 8 12 10 5 5 30 42 :=
  @Fills.splitB 8 6 6 10 2 3 1 4 30 23 19 (box_1763) (box_1669.swap23)

private theorem box_1765 : Fills 8 6 10 2 1 38 20 :=
  @Fills.splitC 8 6 4 6 0 2 1 0 16 22 20 (box_1394.swap23) (box_940.swap23)

private theorem box_1766 : Fills 8 12 10 5 5 35 36 :=
  @Fills.splitB 8 6 6 10 2 3 1 4 35 20 16 (box_1765) (box_1154.swap23)

private theorem box_1767 : Fills 16 12 10 10 0 65 78 :=
  @Fills.splitA 8 8 12 10 5 5 0 30 35 42 36 (box_1764) (box_1766)

private theorem box_1768 : Fills 16 12 20 20 0 130 68 :=
  @Fills.splitC 16 12 10 10 10 10 0 0 65 65 68 (box_1767) (box_1767)

private theorem box_1769 : Fills 16 23 20 35 0 115 136 :=
  @Fills.splitB 16 11 12 20 15 20 0 0 115 68 68 (box_1762) (box_1768)

private theorem box_1770 : Fills 16 23 40 75 0 222 96 :=
  @Fills.splitC 16 23 20 20 40 35 0 0 107 115 96 (box_1755) (box_1769)

private theorem box_1771 : Fills 16 23 44 82 0 245 89 :=
  @Fills.splitC 16 23 4 40 7 75 0 0 23 222 89 (box_1736) (box_1770)

private theorem box_1772 : Fills 16 46 44 164 0 163 178 :=
  @Fills.splitB 16 23 23 44 82 82 0 0 163 89 89 (box_1771) (box_1771)

private theorem box_1773 : Fills 16 46 46 171 0 171 171 :=
  @Fills.splitC 16 46 2 44 7 164 0 0 8 163 171 (box_1730) (box_1772)

private theorem box_1774 : Fills 16 92 46 342 0 0 342 :=
  @Fills.splitB 16 46 46 46 171 171 0 0 0 171 171 (box_1773) (box_1773)

private theorem box_1775 : Fills 16 92 92 684 0 0 0 :=
  @Fills.splitC 16 92 46 46 342 342 0 0 0 0 0 (box_1774) (box_1774)

private theorem box_1776 : Fills 8 11 4 2 0 14 39 :=
  @Fills.splitB 8 5 6 4 0 2 0 0 14 20 19 (box_455.swap23) (box_793)

private theorem box_1777 : Fills 8 6 8 0 2 32 22 :=
  @Fills.splitC 8 6 4 4 0 0 1 1 16 16 22 (box_1394.swap23) (box_1394.swap23)

private theorem box_1778 : Fills 8 11 8 0 3 32 41 :=
  @Fills.splitB 8 5 6 8 0 0 1 2 32 19 22 (box_1686) (box_1777)

private theorem box_1779 : Fills 8 11 12 2 3 46 39 :=
  @Fills.splitC 8 11 4 8 2 0 0 3 14 32 39 (box_1776) (box_1778)

private theorem box_1780 : Fills 8 11 6 2 0 22 40 :=
  @Fills.splitB 8 5 6 6 1 1 0 0 22 18 22 (box_1378) (box_1087.swap23)

private theorem box_1781 : Fills 8 11 12 4 0 44 38 :=
  @Fills.splitC 8 11 6 6 2 2 0 0 22 22 38 (box_1780) (box_1780)

private theorem box_1782 : Fills 8 22 12 6 3 42 77 :=
  @Fills.splitB 8 11 11 12 2 4 3 0 42 39 38 (box_1779) (box_1781)

private theorem box_1783 : Fills 8 8 2 0 1 7 32 :=
  check_sound (decodeTree 32 63 5783779151084231077905669362102777036471860067963070854154180108599137237364044430332951448948540427158142006199546469127940767257977062810991063354046416072564483949063366559933339979389600933348602619368919571859224133763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1784 : Fills 8 8 4 0 1 15 32 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 8 7 32 (box_1685.swap23) (box_1783)

private theorem box_1785 : Fills 8 8 7 0 1 27 32 :=
  @Fills.splitC 8 8 3 4 0 0 0 1 12 15 32 (box_1649.swap23) (box_1784)

private theorem box_1786 : Fills 8 10 7 0 3 27 38 :=
  @Fills.splitB 8 2 8 7 0 0 2 1 27 6 32 (box_1455.swap23) (box_1785)

private theorem box_1787 : Fills 4 5 7 0 0 14 10 :=
  @Fills.splitC 4 5 3 4 0 0 0 0 6 8 10 (box_953) (box_454.swap23)

private theorem box_1788 : Fills 8 5 7 0 0 28 20 :=
  @Fills.splitA 4 4 5 7 0 0 0 14 14 10 10 (box_1787) (box_1787)

private theorem box_1789 : Fills 8 10 7 1 1 27 37 :=
  @Fills.splitB 8 5 5 7 0 1 0 1 27 20 17 (box_1788) (box_1415)

private theorem box_1790 : Fills 8 10 14 1 4 54 37 :=
  @Fills.splitC 8 10 7 7 0 1 3 1 27 27 37 (box_1786) (box_1789)

private theorem box_1791 : Fills 8 12 6 1 3 22 44 :=
  @Fills.splitB 8 6 6 6 0 1 3 0 22 21 23 (box_1741.swap23) (box_1087)

private theorem box_1792 : Fills 8 6 8 0 0 32 24 :=
  @Fills.splitC 8 6 4 4 0 0 0 0 16 16 24 (box_1398.swap23) (box_1398.swap23)

private theorem box_1793 : Fills 8 6 8 4 0 28 17 :=
  @Fills.splitC 8 6 4 4 2 2 0 0 14 14 17 (box_793) (box_793)

private theorem box_1794 : Fills 8 12 8 4 0 28 41 :=
  @Fills.splitB 8 6 6 8 0 4 0 0 28 24 17 (box_1792) (box_1793)

private theorem box_1795 : Fills 8 12 14 5 3 50 40 :=
  @Fills.splitC 8 12 6 8 1 4 3 0 22 28 40 (box_1791) (box_1794)

private theorem box_1796 : Fills 8 22 14 6 7 49 77 :=
  @Fills.splitB 8 10 12 14 1 5 4 3 49 37 40 (box_1790) (box_1795)

private theorem box_1797 : Fills 8 22 26 12 10 91 71 :=
  @Fills.splitC 8 22 12 14 6 6 3 7 42 49 71 (box_1782) (box_1796)

private theorem box_1798 : Fills 8 12 6 0 3 23 46 :=
  @Fills.splitB 8 4 8 6 0 0 2 1 23 14 32 (box_660.swap23) (box_1650.swap23)

private theorem box_1799 : Fills 8 12 6 2 0 22 44 :=
  @Fills.splitB 8 6 6 6 1 1 0 0 22 22 22 (box_1087.swap23) (box_1087.swap23)

private theorem box_1800 : Fills 8 12 12 2 3 45 44 :=
  @Fills.splitC 8 12 6 6 0 2 3 0 23 22 44 (box_1798) (box_1799)

private theorem box_1801 : Fills 8 12 6 3 0 21 42 :=
  @Fills.splitB 8 6 6 6 2 1 0 0 21 20 22 (box_940.swap23) (box_1087.swap23)

private theorem box_1802 : Fills 8 12 12 4 3 43 41 :=
  @Fills.splitC 8 12 6 6 1 3 3 0 22 21 41 (box_1791) (box_1801)

private theorem box_1803 : Fills 8 24 12 6 6 41 85 :=
  @Fills.splitB 8 12 12 12 2 4 3 3 41 44 41 (box_1800) (box_1802)

private theorem box_1804 : Fills 4 6 7 0 0 14 12 :=
  @Fills.splitC 4 6 3 4 0 0 0 0 6 8 12 (box_1069.swap23) (box_1397.swap23)

private theorem box_1805 : Fills 8 6 7 0 0 28 24 :=
  @Fills.splitA 4 4 6 7 0 0 0 14 14 12 12 (box_1804) (box_1804)

private theorem box_1806 : Fills 8 6 7 1 1 27 21 :=
  @Fills.splitC 8 6 3 4 1 0 0 1 11 16 21 (box_1501.swap23) (box_1394.swap23)

private theorem box_1807 : Fills 8 12 7 1 1 27 45 :=
  @Fills.splitB 8 6 6 7 0 1 0 1 27 24 21 (box_1805) (box_1806)

private theorem box_1808 : Fills 8 12 14 2 2 54 44 :=
  @Fills.splitC 8 12 7 7 1 1 1 1 27 27 44 (box_1807) (box_1807)

private theorem box_1809 : Fills 8 12 8 0 3 32 45 :=
  @Fills.splitB 8 6 6 8 0 0 2 1 32 22 23 (box_1777) (box_1650)

private theorem box_1810 : Fills 8 12 14 3 3 53 42 :=
  @Fills.splitC 8 12 6 8 3 0 0 3 21 32 42 (box_1801) (box_1809)

private theorem box_1811 : Fills 8 24 14 5 5 51 86 :=
  @Fills.splitB 8 12 12 14 2 3 2 3 51 44 42 (box_1808) (box_1810)

private theorem box_1812 : Fills 8 24 26 11 11 92 80 :=
  @Fills.splitC 8 24 12 14 6 5 6 5 41 51 80 (box_1803) (box_1811)

private theorem box_1813 : Fills 8 46 26 23 21 80 151 :=
  @Fills.splitB 8 22 24 26 12 11 10 11 80 71 80 (box_1797) (box_1812)

private theorem box_1814 : Fills 8 10 13 2 3 49 36 :=
  @Fills.splitC 8 10 6 7 1 1 2 1 22 27 36 (box_1751.swap23) (box_1789)

private theorem box_1815 : Fills 2 6 7 1 0 6 5 :=
  check_sound (decodeTree 8 63 140394691328097261918557656235451505509826479570519670934774895500596398970474646262447877108009906204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1816 : Fills 6 6 7 0 1 20 18 :=
  @Fills.splitC 6 6 3 4 0 0 0 1 9 11 18 (box_1084) (box_1049.swap23)

private theorem box_1817 : Fills 8 6 7 1 0 26 23 :=
  @Fills.splitA 2 6 6 7 1 0 0 6 20 5 18 (box_1815) (box_1816)

private theorem box_1818 : Fills 8 12 7 3 1 24 43 :=
  @Fills.splitB 8 6 6 7 2 1 1 0 24 20 23 (box_891.swap23) (box_1817)

private theorem box_1819 : Fills 8 12 13 5 1 46 41 :=
  @Fills.splitC 8 12 6 7 2 3 0 1 22 24 41 (box_1799) (box_1818)

private theorem box_1820 : Fills 8 22 13 7 4 44 77 :=
  @Fills.splitB 8 10 12 13 2 5 3 1 44 36 41 (box_1814) (box_1819)

private theorem box_1821 : Fills 8 12 14 4 2 51 42 :=
  @Fills.splitC 8 12 7 7 1 3 1 1 27 24 42 (box_1807) (box_1818)

private theorem box_1822 : Fills 8 22 14 5 6 50 79 :=
  @Fills.splitB 8 10 12 14 1 4 4 2 50 37 42 (box_1790) (box_1821)

private theorem box_1823 : Fills 8 22 27 12 10 94 72 :=
  @Fills.splitC 8 22 13 14 7 5 4 6 44 50 72 (box_1820) (box_1822)

private theorem box_1824 : Fills 8 12 13 3 1 49 43 :=
  @Fills.splitC 8 12 6 7 2 1 0 1 22 27 43 (box_1799) (box_1807)

private theorem box_1825 : Fills 8 6 6 0 3 24 20 :=
  @Fills.splitA 4 4 6 6 0 0 3 12 12 10 10 (box_817) (box_817)

private theorem box_1826 : Fills 4 6 6 0 0 12 12 :=
  check_sound (decodeTree 8 63 14785286682049894425766085851421497795612253356950886195265728276747086132887051663570043599289362418266032880832805415477104187479760016173483198649466396080398524444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1827 : Fills 8 6 6 0 0 24 24 :=
  @Fills.splitA 4 4 6 6 0 0 0 12 12 12 12 (box_1826) (box_1826)

private theorem box_1828 : Fills 8 12 6 0 3 24 44 :=
  @Fills.splitB 8 6 6 6 0 0 3 0 24 20 24 (box_1825) (box_1827)

private theorem box_1829 : Fills 8 12 7 2 2 26 42 :=
  @Fills.splitB 8 6 6 7 1 1 1 1 26 21 21 (box_1806) (box_1806)

private theorem box_1830 : Fills 8 12 13 2 5 50 42 :=
  @Fills.splitC 8 12 6 7 0 2 3 2 24 26 42 (box_1828) (box_1829)

private theorem box_1831 : Fills 8 24 13 5 6 47 85 :=
  @Fills.splitB 8 12 12 13 3 2 1 5 47 43 42 (box_1824) (box_1830)

private theorem box_1832 : Fills 8 12 14 6 2 48 40 :=
  @Fills.splitC 8 12 7 7 3 3 1 1 24 24 40 (box_1818) (box_1818)

private theorem box_1833 : Fills 8 12 7 2 5 24 42 :=
  @Fills.splitB 8 6 6 7 2 0 0 5 24 22 20 (box_1460) (box_554.swap23)

private theorem box_1834 : Fills 8 12 14 4 7 50 40 :=
  @Fills.splitC 8 12 7 7 2 2 5 2 24 26 40 (box_1833) (box_1829)

private theorem box_1835 : Fills 8 24 14 10 9 44 80 :=
  @Fills.splitB 8 12 12 14 6 4 2 7 44 40 40 (box_1832) (box_1834)

private theorem box_1836 : Fills 8 24 27 15 15 91 75 :=
  @Fills.splitC 8 24 13 14 5 10 6 9 47 44 75 (box_1831) (box_1835)

private theorem box_1837 : Fills 8 46 27 27 25 79 147 :=
  @Fills.splitB 8 22 24 27 12 15 10 15 79 72 75 (box_1823) (box_1836)

private theorem box_1838 : Fills 8 46 53 50 46 159 124 :=
  @Fills.splitC 8 46 26 27 23 27 21 25 80 79 124 (box_1813) (box_1837)

private theorem box_1839 : Fills 8 12 8 2 2 29 44 :=
  @Fills.splitB 8 6 6 8 1 1 1 1 29 22 22 (box_1662.swap23) (box_1662.swap23)

private theorem box_1840 : Fills 4 6 5 0 0 10 12 :=
  check_sound (decodeTree 8 63 3130906238574119373240790389538534136419036135928995880193327665531193001928824853455932099069640954832492099343716463709330200833953805814620187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1841 : Fills 8 6 5 0 0 20 24 :=
  @Fills.splitA 4 4 6 5 0 0 0 10 10 12 12 (box_1840) (box_1840)

private theorem box_1842 : Fills 8 6 9 0 0 36 24 :=
  @Fills.splitC 8 6 4 5 0 0 0 0 16 20 24 (box_1398.swap23) (box_1841)

private theorem box_1843 : Fills 8 12 9 3 0 33 43 :=
  @Fills.splitB 8 6 6 9 3 0 0 0 33 19 24 (box_1502.swap23) (box_1842)

private theorem box_1844 : Fills 8 12 17 5 2 62 41 :=
  @Fills.splitC 8 12 8 9 2 3 2 0 29 33 41 (box_1839) (box_1843)

private theorem box_1845 : Fills 8 12 8 2 4 29 42 :=
  @Fills.splitB 8 6 6 8 1 1 2 2 29 21 21 (box_1624) (box_1624)

private theorem box_1846 : Fills 8 6 9 2 3 34 18 :=
  @Fills.splitC 8 6 4 5 1 1 2 1 14 20 18 (box_379.swap23) (box_945.swap23)

private theorem box_1847 : Fills 8 12 9 2 3 34 42 :=
  @Fills.splitB 8 6 6 9 0 2 0 3 34 24 18 (box_1842) (box_1846)

private theorem box_1848 : Fills 8 12 17 4 7 63 40 :=
  @Fills.splitC 8 12 8 9 2 2 4 3 29 34 40 (box_1845) (box_1847)

private theorem box_1849 : Fills 8 24 17 9 9 58 81 :=
  @Fills.splitB 8 12 12 17 5 4 2 7 58 41 40 (box_1844) (box_1848)

private theorem box_1850 : Fills 8 7 8 0 2 32 26 :=
  @Fills.splitC 8 7 4 4 0 0 1 1 16 16 26 (box_1462) (box_1462)

private theorem box_1851 : Fills 8 13 8 0 3 32 49 :=
  @Fills.splitB 8 6 7 8 0 0 1 2 32 23 26 (box_1650) (box_1850)

private theorem box_1852 : Fills 8 6 9 1 0 34 23 :=
  @Fills.splitC 8 6 4 5 0 1 0 0 16 18 23 (box_1398.swap23) (box_1378.swap23)

private theorem box_1853 : Fills 8 7 9 3 2 32 22 :=
  @Fills.splitC 8 7 4 5 2 1 0 2 14 18 22 (box_69) (box_482)

private theorem box_1854 : Fills 8 13 9 4 2 31 45 :=
  @Fills.splitB 8 6 7 9 1 3 0 2 31 23 22 (box_1852) (box_1853)

private theorem box_1855 : Fills 8 13 17 4 5 63 45 :=
  @Fills.splitC 8 13 8 9 0 4 3 2 32 31 45 (box_1851) (box_1854)

private theorem box_1856 : Fills 8 25 17 9 7 58 86 :=
  @Fills.splitB 8 12 13 17 5 4 2 5 58 41 45 (box_1844) (box_1855)

private theorem box_1857 : Fills 8 49 17 18 16 49 167 :=
  @Fills.splitB 8 24 25 17 9 9 9 7 49 81 86 (box_1849) (box_1856)

private theorem box_1858 : Fills 8 12 9 1 3 34 45 :=
  @Fills.splitB 8 6 6 9 0 1 3 0 34 22 23 (box_1395.swap23) (box_1852)

private theorem box_1859 : Fills 8 12 18 4 3 67 42 :=
  @Fills.splitC 8 12 9 9 1 3 3 0 34 33 42 (box_1858) (box_1843)

private theorem box_1860 : Fills 8 6 10 2 3 37 19 :=
  @Fills.splitC 8 6 4 6 1 1 0 3 16 21 19 (box_753) (box_502)

private theorem box_1861 : Fills 8 6 10 1 0 38 23 :=
  @Fills.splitC 8 6 5 5 0 1 0 0 20 18 23 (box_1841) (box_1378.swap23)

private theorem box_1862 : Fills 8 12 10 3 3 36 42 :=
  @Fills.splitB 8 6 6 10 2 1 3 0 36 19 23 (box_1860) (box_1861)

private theorem box_1863 : Fills 8 12 18 3 6 68 42 :=
  @Fills.splitC 8 12 8 10 0 3 3 3 32 36 42 (box_1809) (box_1862)

private theorem box_1864 : Fills 8 24 18 7 9 64 84 :=
  @Fills.splitB 8 12 12 18 4 3 3 6 64 42 42 (box_1859) (box_1863)

private theorem box_1865 : Fills 8 12 8 2 3 29 43 :=
  @Fills.splitB 8 6 6 8 1 1 2 1 29 21 22 (box_1624) (box_1662.swap23)

private theorem box_1866 : Fills 8 6 10 0 0 40 24 :=
  @Fills.splitC 8 6 5 5 0 0 0 0 20 20 24 (box_1841) (box_1841)

private theorem box_1867 : Fills 8 6 10 5 0 35 16 :=
  @Fills.splitC 8 6 4 6 2 3 0 0 14 21 16 (box_793) (box_818)

private theorem box_1868 : Fills 8 12 10 5 0 35 40 :=
  @Fills.splitB 8 6 6 10 0 5 0 0 35 24 16 (box_1866) (box_1867)

private theorem box_1869 : Fills 8 12 18 7 3 64 38 :=
  @Fills.splitC 8 12 8 10 2 5 3 0 29 35 38 (box_1865) (box_1868)

private theorem box_1870 : Fills 8 24 18 11 6 60 80 :=
  @Fills.splitB 8 12 12 18 7 4 3 3 60 38 42 (box_1869) (box_1859)

private theorem box_1871 : Fills 8 24 36 18 15 124 73 :=
  @Fills.splitC 8 24 18 18 7 11 9 6 64 60 73 (box_1864) (box_1870)

private theorem box_1872 : Fills 8 12 4 2 0 14 43 :=
  @Fills.splitB 8 6 6 4 0 2 0 0 14 24 19 (box_1398.swap23) (box_793)

private theorem box_1873 : Fills 8 12 12 2 3 46 43 :=
  @Fills.splitC 8 12 4 8 2 0 0 3 14 32 43 (box_1872) (box_1809)

private theorem box_1874 : Fills 8 6 12 0 0 48 24 :=
  @Fills.splitC 8 6 6 6 0 0 0 0 24 24 24 (box_1827) (box_1827)

private theorem box_1875 : Fills 8 7 8 0 3 32 25 :=
  @Fills.splitB 8 3 4 8 0 0 1 2 32 11 14 (box_1122.swap23) (box_1545.swap23)

private theorem box_1876 : Fills 8 7 12 2 3 46 23 :=
  @Fills.splitC 8 7 4 8 2 0 0 3 14 32 23 (box_69) (box_1875)

private theorem box_1877 : Fills 8 13 12 2 3 46 47 :=
  @Fills.splitB 8 6 7 12 0 2 0 3 46 24 23 (box_1874) (box_1876)

private theorem box_1878 : Fills 8 25 12 4 6 44 90 :=
  @Fills.splitB 8 12 13 12 2 2 3 3 44 43 47 (box_1873) (box_1877)

private theorem box_1879 : Fills 8 12 24 8 6 86 37 :=
  @Fills.splitC 8 12 12 12 4 4 3 3 43 43 37 (box_1802) (box_1802)

private theorem box_1880 : Fills 8 13 12 5 4 41 44 :=
  @Fills.splitB 8 6 7 12 2 3 3 1 41 20 24 (box_1342.swap23) (box_1818.swap23)

private theorem box_1881 : Fills 8 13 24 7 7 87 42 :=
  @Fills.splitC 8 13 12 12 5 2 4 3 41 46 42 (box_1880) (box_1877)

private theorem box_1882 : Fills 8 25 24 15 13 79 79 :=
  @Fills.splitB 8 12 13 24 8 7 6 7 79 37 42 (box_1879) (box_1881)

private theorem box_1883 : Fills 8 25 36 19 19 123 75 :=
  @Fills.splitC 8 25 12 24 4 15 6 13 44 79 75 (box_1878) (box_1882)

private theorem box_1884 : Fills 8 49 36 37 34 105 148 :=
  @Fills.splitB 8 24 25 36 18 19 15 19 105 73 75 (box_1871) (box_1883)

private theorem box_1885 : Fills 8 49 53 55 50 154 130 :=
  @Fills.splitC 8 49 17 36 18 37 16 34 49 105 130 (box_1857) (box_1884)

private theorem box_1886 : Fills 8 95 53 105 96 104 254 :=
  @Fills.splitB 8 46 49 53 50 55 46 50 104 124 130 (box_1838) (box_1885)

private theorem box_1887 : Fills 8 11 6 1 0 23 42 :=
  @Fills.splitB 8 5 6 6 0 1 0 0 23 20 22 (box_1841.swap23) (box_1087.swap23)

private theorem box_1888 : Fills 8 3 3 1 0 10 10 :=
  check_sound (decodeTree 8 63 5857670536981744384475384569798071350696052381210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1889 : Fills 8 3 6 1 0 23 10 :=
  check_sound (decodeTree 8 63 2529117478460151424188297356968319920125297791820117992656476529988661242535815738563308439752020960757253364241017426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1890 : Fills 8 3 9 2 0 33 9 :=
  @Fills.splitC 8 3 3 6 1 1 0 0 10 23 9 (box_1888) (box_1889)

private theorem box_1891 : Fills 8 8 4 0 0 16 32 :=
  @Fills.splitB 8 4 4 4 0 0 0 0 16 16 16 (box_1582) (box_1582)

private theorem box_1892 : Fills 8 8 9 0 1 35 32 :=
  @Fills.splitC 8 8 4 5 0 0 0 1 16 19 32 (box_1891) (box_1686.swap23)

private theorem box_1893 : Fills 8 11 9 2 1 33 41 :=
  @Fills.splitB 8 3 8 9 2 0 0 1 33 9 32 (box_1890) (box_1892)

private theorem box_1894 : Fills 8 11 15 3 1 56 40 :=
  @Fills.splitC 8 11 6 9 1 2 0 1 23 33 40 (box_1887) (box_1893)

private theorem box_1895 : Fills 8 5 7 3 1 24 14 :=
  @Fills.splitA 4 4 5 7 2 1 1 11 13 7 7 (box_597.swap23) (box_1090)

private theorem box_1896 : Fills 8 11 7 4 1 23 37 :=
  @Fills.splitB 8 5 6 7 3 1 1 0 23 14 23 (box_1895) (box_1817)

private theorem box_1897 : Fills 8 11 15 4 4 55 37 :=
  @Fills.splitC 8 11 7 8 4 0 1 3 23 32 37 (box_1896) (box_1778)

private theorem box_1898 : Fills 8 22 15 7 5 52 77 :=
  @Fills.splitB 8 11 11 15 3 4 1 4 52 40 37 (box_1894) (box_1897)

private theorem box_1899 : Fills 8 22 29 12 11 102 72 :=
  @Fills.splitC 8 22 14 15 5 7 6 5 50 52 72 (box_1822) (box_1898)

private theorem box_1900 : Fills 8 24 14 6 6 50 84 :=
  @Fills.splitB 8 12 12 14 3 3 3 3 50 42 42 (box_1810) (box_1810)

private theorem box_1901 : Fills 8 12 8 4 2 26 42 :=
  @Fills.splitB 8 6 6 8 2 2 1 1 26 21 21 (box_1434.swap23) (box_1434.swap23)

private theorem box_1902 : Fills 8 12 15 5 3 53 41 :=
  @Fills.splitC 8 12 7 8 1 4 1 2 27 26 41 (box_1807) (box_1901)

private theorem box_1903 : Fills 8 12 15 6 6 52 38 :=
  @Fills.splitC 8 12 7 8 2 4 2 4 26 26 38 (box_1829) (box_1367.swap23)

private theorem box_1904 : Fills 8 24 15 11 9 47 79 :=
  @Fills.splitB 8 12 12 15 5 6 3 6 47 41 38 (box_1902) (box_1903)

private theorem box_1905 : Fills 8 24 29 17 15 97 73 :=
  @Fills.splitC 8 24 14 15 6 11 6 9 50 47 73 (box_1900) (box_1904)

private theorem box_1906 : Fills 8 46 29 29 26 85 145 :=
  @Fills.splitB 8 22 24 29 12 17 11 15 85 72 73 (box_1899) (box_1905)

private theorem box_1907 : Fills 8 46 55 52 47 165 122 :=
  @Fills.splitC 8 46 26 29 23 29 21 26 80 85 122 (box_1813) (box_1906)

private theorem box_1908 : Fills 8 6 2 0 0 8 24 :=
  check_sound (decodeTree 16 63 57603673885556801661535541334932682672315824483781466318062465278953374250460068674364497130085882622033323511263727680121087188771953090370268736757405693807181890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1909 : Fills 8 12 2 0 0 8 48 :=
  @Fills.splitB 8 6 6 2 0 0 0 0 8 24 24 (box_1908) (box_1908)

private theorem box_1910 : Fills 8 6 2 0 1 8 20 :=
  check_sound (decodeTree 16 63 57602795191456304943296914366508812015227057278651651272972770869360396443316578404129896836167206256941216085945274213729722214649303788682004579497033613524484162).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1911 : Fills 8 12 2 0 1 8 44 :=
  @Fills.splitB 8 6 6 2 0 0 0 1 8 24 20 (box_1908) (box_1910)

private theorem box_1912 : Fills 8 24 2 0 1 8 92 :=
  @Fills.splitB 8 12 12 2 0 0 0 1 8 48 44 (box_1909) (box_1911)

private theorem box_1913 : Fills 8 7 2 1 1 7 20 :=
  check_sound (decodeTree 16 63 286475301660302777085241094675299838781925927353082872420866906842937718054714226785359024831035838606764383245398225361907698810166897388148824832716764887673762242557923567945861854916132930).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1914 : Fills 8 13 2 1 1 7 44 :=
  @Fills.splitB 8 6 7 2 0 1 0 1 7 24 20 (box_1908) (box_1913)

private theorem box_1915 : Fills 8 25 2 1 1 7 92 :=
  @Fills.splitB 8 12 13 2 0 1 0 1 7 48 44 (box_1909) (box_1914)

private theorem box_1916 : Fills 8 49 2 1 2 7 184 :=
  @Fills.splitB 8 24 25 2 0 1 1 1 7 92 92 (box_1912) (box_1915)

private theorem box_1917 : Fills 8 49 55 56 52 161 129 :=
  @Fills.splitC 8 49 2 53 1 55 2 50 7 154 129 (box_1916) (box_1885)

private theorem box_1918 : Fills 8 95 55 108 99 109 251 :=
  @Fills.splitB 8 46 49 55 52 56 47 52 109 122 129 (box_1907) (box_1917)

private theorem box_1919 : Fills 8 95 108 213 195 213 146 :=
  @Fills.splitC 8 95 53 55 105 108 96 99 104 109 146 (box_1886) (box_1918)

private theorem box_1920 : Fills 8 190 108 426 390 0 292 :=
  @Fills.splitB 8 95 95 108 213 213 195 195 0 146 146 (box_1919) (box_1919)

private theorem box_1921 : Fills 8 15 12 3 3 43 56 :=
  @Fills.splitB 8 7 8 12 1 2 1 2 43 27 29 (box_1807.swap23) (box_1839.swap23)

private theorem box_1922 : Fills 8 15 6 2 3 20 57 :=
  @Fills.splitB 8 7 8 6 1 1 1 2 20 27 30 (box_1806.swap23) (box_1624.swap23)

private theorem box_1923 : Fills 8 9 9 3 0 32 32 :=
  @Fills.splitC 8 9 3 6 2 1 0 0 9 23 32 (box_1890.swap23) (box_1852.swap23)

private theorem box_1924 : Fills 8 15 9 4 0 31 55 :=
  @Fills.splitB 8 6 9 9 1 3 0 0 31 23 32 (box_1852) (box_1923)

private theorem box_1925 : Fills 8 15 15 6 3 51 53 :=
  @Fills.splitC 8 15 6 9 2 4 3 0 20 31 53 (box_1922) (box_1924)

private theorem box_1926 : Fills 8 15 27 9 6 94 50 :=
  @Fills.splitC 8 15 12 15 3 6 3 3 43 51 50 (box_1921) (box_1925)

private theorem box_1927 : Fills 8 8 7 1 2 26 29 :=
  @Fills.splitB 8 2 6 7 0 1 2 0 26 6 23 (box_1455.swap23) (box_1817)

private theorem box_1928 : Fills 8 8 13 3 3 47 27 :=
  @Fills.splitC 8 8 6 7 2 1 1 2 21 26 27 (box_1434) (box_1927)

private theorem box_1929 : Fills 8 8 13 0 2 50 32 :=
  @Fills.splitC 8 8 6 7 0 0 1 1 23 27 32 (box_1650.swap23) (box_1785)

private theorem box_1930 : Fills 8 16 13 3 5 47 59 :=
  @Fills.splitB 8 8 8 13 3 0 3 2 47 27 32 (box_1928) (box_1929)

private theorem box_1931 : Fills 8 4 7 0 0 28 16 :=
  @Fills.splitA 4 4 4 7 0 0 0 14 14 8 8 (box_1205.swap23) (box_1205.swap23)

private theorem box_1932 : Fills 8 8 7 0 0 28 32 :=
  @Fills.splitB 8 4 4 7 0 0 0 0 28 16 16 (box_1931) (box_1931)

private theorem box_1933 : Fills 8 8 7 4 0 21 28 :=
  @Fills.splitB 8 4 4 7 2 2 0 0 21 14 14 (box_69.swap23) (box_69.swap23)

private theorem box_1934 : Fills 8 8 14 4 0 49 28 :=
  @Fills.splitC 8 8 7 7 0 4 0 0 28 21 28 (box_1932) (box_1933)

private theorem box_1935 : Fills 8 8 14 2 5 51 28 :=
  @Fills.splitC 8 8 7 7 1 1 2 3 26 25 28 (box_1927) (box_1463.swap23)

private theorem box_1936 : Fills 8 16 14 6 5 47 56 :=
  @Fills.splitB 8 8 8 14 4 2 0 5 47 28 28 (box_1934) (box_1935)

private theorem box_1937 : Fills 8 16 27 9 10 94 53 :=
  @Fills.splitC 8 16 13 14 3 6 5 5 47 47 53 (box_1930) (box_1936)

private theorem box_1938 : Fills 8 31 27 18 16 85 103 :=
  @Fills.splitB 8 15 16 27 9 9 6 10 85 50 53 (box_1926) (box_1937)

private theorem box_1939 : Fills 8 32 27 18 20 85 106 :=
  @Fills.splitB 8 16 16 27 9 9 10 10 85 53 53 (box_1937) (box_1937)

private theorem box_1940 : Fills 8 63 27 36 36 67 209 :=
  @Fills.splitB 8 31 32 27 18 18 16 20 67 103 106 (box_1938) (box_1939)

private theorem box_1941 : Fills 8 7 3 0 0 12 28 :=
  @Fills.splitA 4 4 7 3 0 0 0 6 6 14 14 (box_1241) (box_1241)

private theorem box_1942 : Fills 8 7 7 0 1 27 28 :=
  @Fills.splitC 8 7 3 4 0 0 0 1 12 15 28 (box_1941) (box_1642)

private theorem box_1943 : Fills 8 7 13 0 1 51 28 :=
  @Fills.splitC 8 7 6 7 0 0 0 1 24 27 28 (box_1805.swap23) (box_1942)

private theorem box_1944 : Fills 8 8 7 1 1 27 29 :=
  @Fills.splitB 8 4 4 7 0 1 0 1 27 16 13 (box_1931) (box_1644.swap23)

private theorem box_1945 : Fills 8 8 13 3 2 48 27 :=
  @Fills.splitC 8 8 6 7 2 1 1 1 21 27 27 (box_1434) (box_1944)

private theorem box_1946 : Fills 8 15 13 3 3 48 55 :=
  @Fills.splitB 8 7 8 13 0 3 1 2 48 28 27 (box_1943) (box_1945)

private theorem box_1947 : Fills 8 7 7 1 1 25 27 :=
  @Fills.splitC 8 7 3 4 0 1 0 1 12 13 27 (box_1941) (box_1644)

private theorem box_1948 : Fills 8 7 14 2 2 50 26 :=
  @Fills.splitC 8 7 7 7 1 1 1 1 25 25 26 (box_1947) (box_1947)

private theorem box_1949 : Fills 8 8 14 2 6 50 28 :=
  @Fills.splitC 8 8 7 7 1 1 3 3 25 25 28 (box_1463.swap23) (box_1463.swap23)

private theorem box_1950 : Fills 8 15 14 4 8 48 54 :=
  @Fills.splitB 8 7 8 14 2 2 2 6 48 26 28 (box_1948) (box_1949)

private theorem box_1951 : Fills 8 15 27 7 11 96 51 :=
  @Fills.splitC 8 15 13 14 3 4 3 8 48 48 51 (box_1946) (box_1950)

private theorem box_1952 : Fills 8 30 27 16 17 87 101 :=
  @Fills.splitB 8 15 15 27 9 7 6 11 87 50 51 (box_1926) (box_1951)

private theorem box_1953 : Fills 8 14 6 2 1 21 53 :=
  @Fills.splitB 8 6 8 6 1 1 0 1 21 23 30 (box_1087) (box_1662)

private theorem box_1954 : Fills 8 14 8 2 3 28 53 :=
  @Fills.splitB 8 7 7 8 1 1 2 1 28 26 27 (box_1927.swap23) (box_1944.swap23)

private theorem box_1955 : Fills 8 14 14 4 4 49 51 :=
  @Fills.splitC 8 14 6 8 2 2 1 3 21 28 51 (box_1953) (box_1954)

private theorem box_1956 : Fills 8 14 6 1 0 23 54 :=
  @Fills.splitB 8 7 7 6 0 1 0 0 23 28 26 (box_1805.swap23) (box_1817.swap23)

private theorem box_1957 : Fills 8 14 14 3 3 51 52 :=
  @Fills.splitC 8 14 6 8 1 2 0 3 23 28 52 (box_1956) (box_1954)

private theorem box_1958 : Fills 8 14 28 7 7 100 48 :=
  @Fills.splitC 8 14 14 14 4 3 4 3 49 51 48 (box_1955) (box_1957)

private theorem box_1959 : Fills 4 8 4 0 1 8 15 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589277825010455119782183357085446457229168717351333122347324134949843297303307354417817552786830131267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1960 : Fills 4 8 8 0 2 16 15 :=
  @Fills.splitC 4 8 4 4 0 0 1 1 8 8 15 (box_1959) (box_1959)

private theorem box_1961 : Fills 8 8 8 0 2 31 31 :=
  @Fills.splitA 4 4 8 8 0 0 2 16 15 15 16 (box_1960) (box_1960.swap23)

private theorem box_1962 : Fills 8 8 14 1 3 53 30 :=
  @Fills.splitC 8 8 6 8 1 0 1 2 22 31 30 (box_1662) (box_1961)

private theorem box_1963 : Fills 8 16 14 2 6 52 60 :=
  @Fills.splitB 8 8 8 14 1 1 3 3 52 30 30 (box_1962) (box_1962)

private theorem box_1964 : Fills 8 16 28 8 11 99 54 :=
  @Fills.splitC 8 16 14 14 2 6 6 5 52 47 54 (box_1963) (box_1936)

private theorem box_1965 : Fills 8 30 28 15 18 92 102 :=
  @Fills.splitB 8 14 16 28 7 8 7 11 92 48 54 (box_1958) (box_1964)

private theorem box_1966 : Fills 8 30 55 31 35 179 86 :=
  @Fills.splitC 8 30 27 28 16 15 17 18 87 92 86 (box_1952) (box_1965)

private theorem box_1967 : Fills 8 8 13 0 1 51 32 :=
  @Fills.splitC 8 8 6 7 0 0 0 1 24 27 32 (box_1792.swap23) (box_1785)

private theorem box_1968 : Fills 8 16 13 3 3 48 59 :=
  @Fills.splitB 8 8 8 13 3 0 2 1 48 27 32 (box_1945) (box_1967)

private theorem box_1969 : Fills 8 16 27 9 8 95 53 :=
  @Fills.splitC 8 16 13 14 3 6 3 5 48 47 53 (box_1968) (box_1936)

private theorem box_1970 : Fills 8 9 6 1 3 21 33 :=
  @Fills.splitB 8 4 5 6 0 1 1 2 21 16 17 (box_1394) (box_497)

private theorem box_1971 : Fills 8 9 7 1 1 27 33 :=
  @Fills.splitB 8 4 5 7 0 1 0 1 27 16 17 (box_1931) (box_1415)

private theorem box_1972 : Fills 8 9 13 2 4 48 32 :=
  @Fills.splitC 8 9 6 7 1 1 3 1 21 27 32 (box_1970) (box_1971)

private theorem box_1973 : Fills 8 17 13 2 6 48 64 :=
  @Fills.splitB 8 8 9 13 0 2 2 4 48 32 32 (box_1929) (box_1972)

private theorem box_1974 : Fills 8 5 8 3 0 27 16 :=
  @Fills.splitC 8 5 2 6 2 1 0 0 4 23 16 (box_188) (box_1378)

private theorem box_1975 : Fills 8 9 8 3 1 27 32 :=
  @Fills.splitB 8 4 5 8 0 3 1 0 27 16 16 (box_1583) (box_1974)

private theorem box_1976 : Fills 8 9 14 4 1 50 31 :=
  @Fills.splitC 8 9 6 8 1 3 0 1 23 27 31 (box_1852.swap23) (box_1975)

private theorem box_1977 : Fills 8 17 14 5 4 49 61 :=
  @Fills.splitB 8 8 9 14 1 4 3 1 49 30 31 (box_1962) (box_1976)

private theorem box_1978 : Fills 8 17 27 7 10 97 59 :=
  @Fills.splitC 8 17 13 14 2 5 6 4 48 49 59 (box_1973) (box_1977)

private theorem box_1979 : Fills 8 33 27 16 18 88 112 :=
  @Fills.splitB 8 16 17 27 9 7 8 10 88 53 59 (box_1969) (box_1978)

private theorem box_1980 : Fills 8 16 28 12 10 94 50 :=
  @Fills.splitC 8 16 14 14 6 6 5 5 47 47 50 (box_1936) (box_1936)

private theorem box_1981 : Fills 8 8 8 0 3 30 31 :=
  @Fills.splitB 8 4 4 8 0 0 2 1 30 15 16 (box_1533) (box_1583)

private theorem box_1982 : Fills 8 8 14 1 5 51 30 :=
  @Fills.splitC 8 8 6 8 1 0 2 3 21 30 30 (box_1624.swap23) (box_1981)

private theorem box_1983 : Fills 8 4 8 0 2 28 16 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 14 14 16 (box_32.swap23) (box_32.swap23)

private theorem box_1984 : Fills 8 9 8 2 4 26 33 :=
  @Fills.splitB 8 4 5 8 0 2 2 2 26 16 17 (box_1983) (box_1436.swap23)

private theorem box_1985 : Fills 8 9 14 3 4 49 32 :=
  @Fills.splitC 8 9 6 8 1 2 0 4 23 26 32 (box_1852.swap23) (box_1984)

private theorem box_1986 : Fills 8 17 14 4 9 48 62 :=
  @Fills.splitB 8 8 9 14 1 3 5 4 48 30 32 (box_1982) (box_1985)

private theorem box_1987 : Fills 8 17 28 9 13 97 57 :=
  @Fills.splitC 8 17 14 14 5 4 4 9 49 48 57 (box_1977) (box_1986)

private theorem box_1988 : Fills 8 33 28 21 23 85 107 :=
  @Fills.splitB 8 16 17 28 12 9 10 13 85 50 57 (box_1980) (box_1987)

private theorem box_1989 : Fills 8 33 55 37 41 173 91 :=
  @Fills.splitC 8 33 27 28 16 21 18 23 88 85 91 (box_1979) (box_1988)

private theorem box_1990 : Fills 8 63 55 68 76 142 177 :=
  @Fills.splitB 8 30 33 55 31 37 35 41 142 86 91 (box_1966) (box_1989)

private theorem box_1991 : Fills 8 63 82 104 112 209 141 :=
  @Fills.splitC 8 63 27 55 36 68 36 76 67 142 141 (box_1940) (box_1990)

private theorem box_1992 : Fills 8 16 2 0 0 8 64 :=
  @Fills.splitB 8 8 8 2 0 0 0 0 8 32 32 (box_1685.swap23) (box_1685.swap23)

private theorem box_1993 : Fills 8 32 2 0 0 8 128 :=
  @Fills.splitB 8 16 16 2 0 0 0 0 8 64 64 (box_1992) (box_1992)

private theorem box_1994 : Fills 8 16 2 1 1 7 56 :=
  @Fills.splitB 8 8 8 2 0 1 0 1 7 32 24 (box_1685.swap23) (box_1508.swap23)

private theorem box_1995 : Fills 8 32 2 1 1 7 120 :=
  @Fills.splitB 8 16 16 2 0 1 0 1 7 64 56 (box_1992) (box_1994)

private theorem box_1996 : Fills 8 64 2 1 1 7 248 :=
  @Fills.splitB 8 32 32 2 0 1 0 1 7 128 120 (box_1993) (box_1995)

private theorem box_1997 : Fills 8 8 12 0 2 46 32 :=
  @Fills.splitC 8 8 6 6 0 0 1 1 23 23 32 (box_1650.swap23) (box_1650.swap23)

private theorem box_1998 : Fills 8 16 12 2 4 44 61 :=
  @Fills.splitB 8 8 8 12 0 2 2 2 44 32 29 (box_1997) (box_1839.swap23)

private theorem box_1999 : Fills 8 8 14 0 3 53 32 :=
  @Fills.splitC 8 8 7 7 0 0 2 1 26 27 32 (box_1850.swap23) (box_1785)

private theorem box_2000 : Fills 8 8 6 1 0 23 30 :=
  @Fills.splitB 8 4 4 6 0 1 0 0 23 16 14 (box_1398) (box_1283.swap23)

private theorem box_2001 : Fills 8 8 8 4 1 25 27 :=
  @Fills.splitC 8 8 4 4 2 2 0 1 13 12 27 (box_1535.swap23) (box_1661)

private theorem box_2002 : Fills 8 8 14 5 1 48 26 :=
  @Fills.splitC 8 8 6 8 1 4 0 1 23 25 26 (box_2000) (box_2001)

private theorem box_2003 : Fills 8 16 14 5 4 48 58 :=
  @Fills.splitB 8 8 8 14 0 5 3 1 48 32 26 (box_1999) (box_2002)

private theorem box_2004 : Fills 8 16 26 7 8 92 56 :=
  @Fills.splitC 8 16 12 14 2 5 4 4 44 48 56 (box_1998) (box_2003)

private theorem box_2005 : Fills 8 3 7 2 0 22 10 :=
  @Fills.splitA 4 4 3 7 1 1 0 11 11 5 5 (box_311.swap23) (box_311.swap23)

private theorem box_2006 : Fills 8 8 7 4 1 20 28 :=
  @Fills.splitB 8 3 5 7 2 2 0 1 20 10 18 (box_2005) (box_955)

private theorem box_2007 : Fills 8 8 13 4 1 44 28 :=
  @Fills.splitC 8 8 6 7 0 4 0 1 24 20 28 (box_1792.swap23) (box_2006)

private theorem box_2008 : Fills 8 16 13 7 6 41 55 :=
  @Fills.splitB 8 8 8 13 4 3 1 5 41 28 27 (box_2007) (box_1464.swap23)

private theorem box_2009 : Fills 8 16 26 10 9 89 52 :=
  @Fills.splitC 8 16 13 13 3 7 3 6 48 41 52 (box_1968) (box_2008)

private theorem box_2010 : Fills 8 32 26 17 17 82 108 :=
  @Fills.splitB 8 16 16 26 7 10 8 9 82 56 52 (box_2004) (box_2009)

private theorem box_2011 : Fills 8 8 12 0 1 47 32 :=
  @Fills.splitC 8 8 6 6 0 0 0 1 24 23 32 (box_1792.swap23) (box_1650.swap23)

private theorem box_2012 : Fills 8 8 8 0 3 32 29 :=
  @Fills.splitB 8 4 4 8 0 0 2 1 32 14 15 (box_1545.swap23) (box_1784.swap23)

private theorem box_2013 : Fills 8 8 12 2 4 45 27 :=
  @Fills.splitC 8 8 4 8 2 0 1 3 13 32 27 (box_1252) (box_2012)

private theorem box_2014 : Fills 8 16 12 2 5 45 59 :=
  @Fills.splitB 8 8 8 12 0 2 1 4 45 32 27 (box_2011) (box_2013)

private theorem box_2015 : Fills 8 8 14 5 2 47 26 :=
  @Fills.splitC 8 8 6 8 1 4 1 1 22 25 26 (box_1662) (box_2001)

private theorem box_2016 : Fills 8 16 14 7 8 45 54 :=
  @Fills.splitB 8 8 8 14 5 2 2 6 45 26 28 (box_2015) (box_1949)

private theorem box_2017 : Fills 8 16 26 9 13 90 52 :=
  @Fills.splitC 8 16 12 14 2 7 5 8 45 45 52 (box_2014) (box_2016)

private theorem box_2018 : Fills 8 32 26 16 21 83 108 :=
  @Fills.splitB 8 16 16 26 7 9 8 13 83 56 52 (box_2004) (box_2017)

private theorem box_2019 : Fills 8 64 26 33 38 66 216 :=
  @Fills.splitB 8 32 32 26 17 16 17 21 66 108 108 (box_2010) (box_2018)

private theorem box_2020 : Fills 8 32 52 34 34 164 91 :=
  @Fills.splitC 8 32 26 26 17 17 17 17 82 82 91 (box_2010) (box_2010)

private theorem box_2021 : Fills 8 32 26 20 18 79 104 :=
  @Fills.splitB 8 16 16 26 10 10 9 9 79 52 52 (box_2009) (box_2009)

private theorem box_2022 : Fills 8 32 52 36 39 162 88 :=
  @Fills.splitC 8 32 26 26 16 20 21 18 83 79 88 (box_2018) (box_2021)

private theorem box_2023 : Fills 8 64 52 70 73 128 179 :=
  @Fills.splitB 8 32 32 52 34 36 34 39 128 91 88 (box_2020) (box_2022)

private theorem box_2024 : Fills 8 64 78 103 111 194 146 :=
  @Fills.splitC 8 64 26 52 33 70 38 73 66 128 146 (box_2019) (box_2023)

private theorem box_2025 : Fills 8 64 80 104 112 201 145 :=
  @Fills.splitC 8 64 2 78 1 103 1 111 7 194 145 (box_1996) (box_2024)

private theorem box_2026 : Fills 8 64 82 105 113 208 144 :=
  @Fills.splitC 8 64 2 80 1 104 1 112 7 201 144 (box_1996) (box_2025)

private theorem box_2027 : Fills 8 127 82 209 225 104 285 :=
  @Fills.splitB 8 63 64 82 104 105 112 113 104 141 144 (box_1991) (box_2026)

private theorem box_2028 : Fills 8 190 82 313 337 0 426 :=
  @Fills.splitB 8 63 127 82 104 209 112 225 0 141 285 (box_1991) (box_2027)

private theorem box_2029 : Fills 8 11 7 4 2 21 39 :=
  @Fills.splitB 8 4 7 7 2 2 0 2 21 14 25 (box_69.swap23) (box_1243)

private theorem box_2030 : Fills 8 11 13 5 2 44 38 :=
  @Fills.splitC 8 11 6 7 1 4 0 2 23 21 38 (box_1887) (box_2029)

private theorem box_2031 : Fills 8 23 13 7 5 42 84 :=
  @Fills.splitB 8 11 12 13 5 2 2 3 42 38 46 (box_2030) (box_1877.swap23)

private theorem box_2032 : Fills 8 23 26 14 10 84 77 :=
  @Fills.splitC 8 23 13 13 7 7 5 5 42 42 77 (box_2031) (box_2031)

private theorem box_2033 : Fills 8 24 26 14 14 84 80 :=
  @Fills.splitC 8 24 13 13 7 7 7 7 42 42 80 (box_1881.swap23) (box_1881.swap23)

private theorem box_2034 : Fills 8 47 26 28 24 70 157 :=
  @Fills.splitB 8 23 24 26 14 14 10 14 70 77 80 (box_2032) (box_2033)

private theorem box_2035 : Fills 8 5 8 0 0 32 20 :=
  @Fills.splitC 8 5 4 4 0 0 0 0 16 16 20 (box_455.swap23) (box_455.swap23)

private theorem box_2036 : Fills 8 11 8 0 1 32 43 :=
  @Fills.splitB 8 5 6 8 0 0 0 1 32 20 23 (box_2035) (box_1650)

private theorem box_2037 : Fills 8 11 15 4 3 53 39 :=
  @Fills.splitC 8 11 7 8 4 0 2 1 21 32 39 (box_2029) (box_2036)

private theorem box_2038 : Fills 8 12 7 0 0 28 48 :=
  @Fills.splitB 8 6 6 7 0 0 0 0 28 24 24 (box_1805) (box_1805)

private theorem box_2039 : Fills 8 4 8 2 0 27 14 :=
  @Fills.splitC 8 4 4 4 0 2 0 0 16 11 14 (box_1582) (box_1589.swap23)

private theorem box_2040 : Fills 8 12 8 2 3 27 46 :=
  @Fills.splitB 8 4 8 8 2 0 0 3 27 14 32 (box_2039) (box_2012.swap23)

private theorem box_2041 : Fills 8 12 15 2 3 55 46 :=
  @Fills.splitC 8 12 7 8 0 2 0 3 28 27 46 (box_2038) (box_2040)

private theorem box_2042 : Fills 8 23 15 6 6 51 85 :=
  @Fills.splitB 8 11 12 15 4 2 3 3 51 39 46 (box_2037) (box_2041)

private theorem box_2043 : Fills 8 23 28 13 11 93 78 :=
  @Fills.splitC 8 23 13 15 7 6 5 6 42 51 78 (box_2031) (box_2042)

private theorem box_2044 : Fills 8 12 6 1 3 21 46 :=
  @Fills.splitB 8 5 7 6 0 1 2 1 21 19 27 (box_1315) (box_1806.swap23)

private theorem box_2045 : Fills 8 12 8 2 1 29 45 :=
  @Fills.splitB 8 6 6 8 1 1 0 1 29 23 22 (box_2000.swap23) (box_1662.swap23)

private theorem box_2046 : Fills 8 12 14 3 4 50 44 :=
  @Fills.splitC 8 12 6 8 1 2 3 1 21 29 44 (box_2044) (box_2045)

private theorem box_2047 : Fills 8 24 14 6 8 47 88 :=
  @Fills.splitB 8 12 12 14 3 3 4 4 47 44 44 (box_2046) (box_2046)

private theorem box_2048 : Fills 8 24 28 12 16 94 82 :=
  @Fills.splitC 8 24 14 14 6 6 8 8 47 47 82 (box_2047) (box_2047)

private theorem box_2049 : Fills 8 47 28 25 27 81 160 :=
  @Fills.splitB 8 23 24 28 13 12 11 16 81 78 82 (box_2043) (box_2048)

private theorem box_2050 : Fills 8 47 54 53 51 151 132 :=
  @Fills.splitC 8 47 26 28 28 25 24 27 70 81 132 (box_2034) (box_2049)

private theorem box_2051 : Fills 8 24 12 6 6 39 89 :=
  @Fills.splitB 8 12 12 12 2 4 3 3 39 46 43 (box_1873.swap23) (box_1802.swap23)

private theorem box_2052 : Fills 8 12 7 0 3 26 48 :=
  @Fills.splitB 8 4 8 7 0 0 1 2 26 16 32 (box_1462.swap23) (box_1850.swap23)

private theorem box_2053 : Fills 8 12 7 2 0 25 46 :=
  @Fills.splitB 8 6 6 7 1 1 0 0 25 23 23 (box_1817) (box_1817)

private theorem box_2054 : Fills 8 12 14 2 3 51 46 :=
  @Fills.splitC 8 12 7 7 0 2 3 0 26 25 46 (box_2052) (box_2053)

private theorem box_2055 : Fills 8 24 14 5 7 48 90 :=
  @Fills.splitB 8 12 12 14 2 3 3 4 48 46 44 (box_2054) (box_2046)

private theorem box_2056 : Fills 8 24 26 11 13 87 84 :=
  @Fills.splitC 8 24 12 14 6 5 6 7 39 48 84 (box_2051) (box_2055)

private theorem box_2057 : Fills 8 48 26 25 27 73 164 :=
  @Fills.splitB 8 24 24 26 11 14 13 14 73 84 80 (box_2056) (box_2033)

private theorem box_2058 : Fills 8 12 14 1 4 53 46 :=
  @Fills.splitC 8 12 6 8 1 0 3 1 21 32 46 (box_2044) (box_2011.swap23)

private theorem box_2059 : Fills 8 13 6 1 0 23 50 :=
  @Fills.splitB 8 6 7 6 0 1 0 0 23 24 26 (box_1827) (box_1817.swap23)

private theorem box_2060 : Fills 8 13 14 4 2 50 47 :=
  @Fills.splitC 8 13 6 8 1 3 0 2 23 27 47 (box_2059) (box_1945.swap23)

private theorem box_2061 : Fills 8 25 14 5 6 49 93 :=
  @Fills.splitB 8 12 13 14 1 4 4 2 49 46 47 (box_2058) (box_2060)

private theorem box_2062 : Fills 8 12 14 4 3 48 44 :=
  @Fills.splitC 8 12 7 7 2 2 3 0 23 25 44 (box_1876.swap23) (box_2053)

private theorem box_2063 : Fills 8 13 7 0 5 26 50 :=
  @Fills.splitB 8 5 8 7 0 0 3 2 26 18 32 (box_414.swap23) (box_1850.swap23)

private theorem box_2064 : Fills 8 13 7 4 2 22 46 :=
  @Fills.splitB 8 6 7 7 2 2 0 2 22 22 24 (box_1460) (box_1707)

private theorem box_2065 : Fills 8 13 14 4 7 48 46 :=
  @Fills.splitC 8 13 7 7 0 4 5 2 26 22 46 (box_2063) (box_2064)

private theorem box_2066 : Fills 8 25 14 8 10 44 90 :=
  @Fills.splitB 8 12 13 14 4 4 3 7 44 44 46 (box_2062) (box_2065)

private theorem box_2067 : Fills 8 25 28 13 16 93 85 :=
  @Fills.splitC 8 25 14 14 5 8 6 10 49 44 85 (box_2061) (box_2066)

private theorem box_2068 : Fills 8 48 28 26 27 80 163 :=
  @Fills.splitB 8 23 25 28 13 13 11 16 80 78 85 (box_2043) (box_2067)

private theorem box_2069 : Fills 8 48 54 51 54 153 138 :=
  @Fills.splitC 8 48 26 28 25 26 27 27 73 80 138 (box_2057) (box_2068)

private theorem box_2070 : Fills 8 95 54 104 105 100 270 :=
  @Fills.splitB 8 47 48 54 53 51 51 54 100 132 138 (box_2050) (box_2069)

private theorem box_2071 : Fills 8 11 6 0 0 24 44 :=
  @Fills.splitB 8 5 6 6 0 0 0 0 24 20 24 (box_1841.swap23) (box_1827)

private theorem box_2072 : Fills 8 11 7 1 2 25 43 :=
  @Fills.splitB 8 4 7 7 0 1 1 1 25 16 27 (box_1462.swap23) (box_1947)

private theorem box_2073 : Fills 8 11 13 1 2 49 43 :=
  @Fills.splitC 8 11 6 7 0 1 0 2 24 25 43 (box_2071) (box_2072)

private theorem box_2074 : Fills 8 12 13 3 4 47 43 :=
  @Fills.splitC 8 12 6 7 0 3 3 1 23 24 43 (box_1798) (box_1818)

private theorem box_2075 : Fills 8 23 13 4 6 46 86 :=
  @Fills.splitB 8 11 12 13 1 3 2 4 46 43 43 (box_2073) (box_2074)

private theorem box_2076 : Fills 8 11 7 3 5 21 39 :=
  @Fills.splitB 8 5 6 7 2 1 1 4 21 18 21 (box_955) (box_1074.swap23)

private theorem box_2077 : Fills 8 11 13 5 5 43 37 :=
  @Fills.splitC 8 11 6 7 2 3 0 5 22 21 37 (box_1780) (box_2076)

private theorem box_2078 : Fills 8 12 6 2 0 21 46 :=
  @Fills.splitB 8 6 6 6 1 1 0 0 21 23 23 (box_1087) (box_1087)

private theorem box_2079 : Fills 8 12 13 4 3 44 44 :=
  @Fills.splitC 8 12 6 7 2 2 0 3 21 23 44 (box_2078) (box_1876.swap23)

private theorem box_2080 : Fills 8 23 13 9 8 39 81 :=
  @Fills.splitB 8 11 12 13 5 4 5 3 39 37 44 (box_2077) (box_2079)

private theorem box_2081 : Fills 8 23 26 13 14 85 77 :=
  @Fills.splitC 8 23 13 13 4 9 6 8 46 39 77 (box_2075) (box_2080)

private theorem box_2082 : Fills 8 47 26 24 27 74 161 :=
  @Fills.splitB 8 23 24 26 13 11 14 13 74 77 84 (box_2081) (box_2056)

private theorem box_2083 : Fills 8 47 54 49 54 155 136 :=
  @Fills.splitC 8 47 26 28 24 25 27 27 74 81 136 (box_2082) (box_2049)

private theorem box_2084 : Fills 8 95 54 100 108 104 274 :=
  @Fills.splitB 8 47 48 54 49 51 54 54 104 136 138 (box_2083) (box_2069)

private theorem box_2085 : Fills 8 95 108 204 213 204 170 :=
  @Fills.splitC 8 95 54 54 104 100 105 108 100 104 170 (box_2070) (box_2084)

private theorem box_2086 : Fills 8 190 108 408 426 0 340 :=
  @Fills.splitB 8 95 95 108 204 204 213 213 0 170 170 (box_2085) (box_2085)

private theorem box_2087 : Fills 8 11 3 1 1 10 42 :=
  @Fills.splitB 8 3 8 3 1 0 0 1 10 10 32 (box_1888) (box_1122)

private theorem box_2088 : Fills 8 11 11 1 2 42 42 :=
  @Fills.splitC 8 11 3 8 1 0 1 1 10 32 42 (box_2087) (box_2036)

private theorem box_2089 : Fills 8 11 20 3 3 75 40 :=
  @Fills.splitC 8 11 9 11 2 1 1 2 33 42 40 (box_1893) (box_2088)

private theorem box_2090 : Fills 8 12 20 6 6 72 39 :=
  @Fills.splitC 8 12 10 10 3 3 3 3 36 36 39 (box_1862) (box_1862)

private theorem box_2091 : Fills 8 23 20 9 9 69 79 :=
  @Fills.splitB 8 11 12 20 3 6 3 6 69 40 39 (box_2089) (box_2090)

private theorem box_2092 : Fills 8 5 10 0 0 40 20 :=
  @Fills.splitC 8 5 5 5 0 0 0 0 20 20 20 (box_1413) (box_1413)

private theorem box_2093 : Fills 8 11 10 2 1 38 40 :=
  @Fills.splitB 8 5 6 10 0 2 0 1 38 20 20 (box_2092) (box_1765)

private theorem box_2094 : Fills 8 11 4 1 3 13 41 :=
  @Fills.splitB 8 5 6 4 1 0 1 2 13 18 23 (box_254) (box_660)

private theorem box_2095 : Fills 8 11 7 1 1 27 41 :=
  @Fills.splitB 8 5 6 7 0 1 0 1 27 20 21 (box_1788) (box_1806)

private theorem box_2096 : Fills 8 11 11 2 4 40 40 :=
  @Fills.splitC 8 11 4 7 1 1 3 1 13 27 40 (box_2094) (box_2095)

private theorem box_2097 : Fills 8 11 21 4 5 78 38 :=
  @Fills.splitC 8 11 10 11 2 2 1 4 38 40 38 (box_2093) (box_2096)

private theorem box_2098 : Fills 8 12 10 2 1 38 44 :=
  @Fills.splitB 8 6 6 10 0 2 0 1 38 24 20 (box_1866) (box_1765)

private theorem box_2099 : Fills 8 12 11 5 2 37 41 :=
  @Fills.splitB 8 6 6 11 2 3 0 2 37 22 19 (box_1780.swap23) (box_1313.swap23)

private theorem box_2100 : Fills 8 12 21 7 3 75 39 :=
  @Fills.splitC 8 12 10 11 2 5 1 2 38 37 39 (box_2098) (box_2099)

private theorem box_2101 : Fills 8 23 21 11 8 71 77 :=
  @Fills.splitB 8 11 12 21 4 7 5 3 71 38 39 (box_2097) (box_2100)

private theorem box_2102 : Fills 8 23 41 20 17 140 68 :=
  @Fills.splitC 8 23 20 21 9 11 9 8 69 71 68 (box_2091) (box_2101)

private theorem box_2103 : Fills 8 12 10 2 4 36 44 :=
  @Fills.splitB 8 6 6 10 1 1 2 2 36 22 22 (box_1751) (box_1751)

private theorem box_2104 : Fills 8 12 20 4 5 74 42 :=
  @Fills.splitC 8 12 10 10 2 2 1 4 38 36 42 (box_2098) (box_2103)

private theorem box_2105 : Fills 8 24 20 8 10 70 84 :=
  @Fills.splitB 8 12 12 20 4 4 5 5 70 42 42 (box_2104) (box_2104)

private theorem box_2106 : Fills 8 6 10 0 2 39 23 :=
  @Fills.splitC 8 6 2 8 0 0 1 1 7 32 23 (box_1433.swap23) (box_1650)

private theorem box_2107 : Fills 8 12 10 0 4 39 46 :=
  @Fills.splitB 8 6 6 10 0 0 2 2 39 23 23 (box_2106) (box_2106)

private theorem box_2108 : Fills 8 6 11 2 2 41 20 :=
  @Fills.splitC 8 6 4 7 1 1 1 1 14 27 20 (box_141) (box_1806)

private theorem box_2109 : Fills 8 12 11 3 2 40 43 :=
  @Fills.splitB 8 6 6 11 2 1 2 0 40 20 23 (box_2108) (box_1887.swap23)

private theorem box_2110 : Fills 8 12 21 3 6 79 43 :=
  @Fills.splitC 8 12 10 11 0 3 4 2 39 40 43 (box_2107) (box_2109)

private theorem box_2111 : Fills 8 24 21 10 9 72 82 :=
  @Fills.splitB 8 12 12 21 7 3 3 6 72 39 43 (box_2100) (box_2110)

private theorem box_2112 : Fills 8 24 41 18 19 142 74 :=
  @Fills.splitC 8 24 20 21 8 10 10 9 70 72 74 (box_2105) (box_2111)

private theorem box_2113 : Fills 8 47 41 38 36 122 142 :=
  @Fills.splitB 8 23 24 41 20 18 17 19 122 68 74 (box_2102) (box_2112)

private theorem box_2114 : Fills 8 5 10 2 1 36 17 :=
  @Fills.splitC 8 5 4 6 1 1 1 0 13 23 17 (box_254) (box_1378)

private theorem box_2115 : Fills 8 6 10 2 0 36 22 :=
  @Fills.splitC 8 6 5 5 1 1 0 0 18 18 22 (box_1378.swap23) (box_1378.swap23)

private theorem box_2116 : Fills 8 11 10 4 1 34 39 :=
  @Fills.splitB 8 5 6 10 2 2 1 0 34 17 22 (box_2114) (box_2115)

private theorem box_2117 : Fills 8 11 21 5 3 76 38 :=
  @Fills.splitC 8 11 10 11 4 1 1 2 34 42 38 (box_2116) (box_2088)

private theorem box_2118 : Fills 3 6 5 0 2 9 6 :=
  check_sound (decodeTree 8 63 27662067011536410913741877347909767127503430095076587134415493111886363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2119 : Fills 5 6 5 0 2 11 15 :=
  check_sound (decodeTree 16 63 272017344619943816611649910334950775650963402309998902142436433132532618358351177629749725175502485683962154987523657652791683047763459692506934591882597811971799518741624833988883709988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2120 : Fills 8 6 5 0 2 20 21 :=
  @Fills.splitA 3 5 6 5 0 0 2 9 11 6 15 (box_2118) (box_2119)

private theorem box_2121 : Fills 8 6 11 1 5 41 20 :=
  @Fills.splitC 8 6 5 6 0 1 2 3 20 21 20 (box_2120) (box_502)

private theorem box_2122 : Fills 8 12 11 3 5 39 42 :=
  @Fills.splitB 8 6 6 11 2 1 0 5 39 22 20 (box_1780.swap23) (box_2121)

private theorem box_2123 : Fills 8 12 21 6 8 75 39 :=
  @Fills.splitC 8 12 10 11 3 3 3 5 36 39 39 (box_1862) (box_2122)

private theorem box_2124 : Fills 8 23 21 11 11 70 77 :=
  @Fills.splitB 8 11 12 21 5 6 3 8 70 38 39 (box_2117) (box_2123)

private theorem box_2125 : Fills 8 23 41 20 20 139 68 :=
  @Fills.splitC 8 23 20 21 9 11 9 11 69 70 68 (box_2091) (box_2124)

private theorem box_2126 : Fills 8 12 10 4 4 33 42 :=
  @Fills.splitB 8 6 6 10 2 2 2 2 33 21 21 (box_1088.swap23) (box_1088.swap23)

private theorem box_2127 : Fills 8 12 20 6 5 71 40 :=
  @Fills.splitC 8 12 10 10 2 4 1 4 38 33 40 (box_2098) (box_2126)

private theorem box_2128 : Fills 8 24 20 12 10 65 80 :=
  @Fills.splitB 8 12 12 20 6 6 5 5 65 40 40 (box_2127) (box_2127)

private theorem box_2129 : Fills 8 24 41 22 19 137 70 :=
  @Fills.splitC 8 24 20 21 12 10 10 9 65 72 70 (box_2128) (box_2111)

private theorem box_2130 : Fills 8 47 41 42 39 117 138 :=
  @Fills.splitB 8 23 24 41 20 22 20 19 117 68 70 (box_2125) (box_2129)

private theorem box_2131 : Fills 8 47 82 80 75 239 100 :=
  @Fills.splitC 8 47 41 41 38 42 36 39 122 117 100 (box_2113) (box_2130)

private theorem box_2132 : Fills 2 5 7 1 0 6 4 :=
  check_sound (decodeTree 8 63 7793470942379768890892902457348615408452733995089530852760602201559947136214296539164).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2133 : Fills 6 5 3 0 0 9 15 :=
  check_sound (decodeTree 16 63 5165288104168201421373136402702680378503115912401491629902666352498887109967931344305737251926447005279295051562347016242).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2134 : Fills 6 5 4 0 1 11 15 :=
  check_sound (decodeTree 8 63 2353228146319533640798705680901238962175261079406882508426634213944102088585795817206199989986157352201506826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2135 : Fills 6 5 7 0 1 20 15 :=
  @Fills.splitC 6 5 3 4 0 0 0 1 9 11 15 (box_2133) (box_2134)

private theorem box_2136 : Fills 8 5 7 1 0 26 19 :=
  @Fills.splitA 2 6 5 7 1 0 0 6 20 4 15 (box_2132) (box_2135)

private theorem box_2137 : Fills 8 11 7 2 0 25 42 :=
  @Fills.splitB 8 5 6 7 1 1 0 0 25 19 23 (box_2136) (box_1817)

private theorem box_2138 : Fills 8 11 13 2 0 49 42 :=
  @Fills.splitC 8 11 6 7 0 2 0 0 24 25 42 (box_2071) (box_2137)

private theorem box_2139 : Fills 8 12 6 2 3 21 42 :=
  @Fills.splitB 8 6 6 6 1 1 3 0 21 19 23 (box_1343.swap23) (box_1087)

private theorem box_2140 : Fills 8 12 13 4 5 47 40 :=
  @Fills.splitC 8 12 6 7 2 2 3 2 21 26 40 (box_2139) (box_1829)

private theorem box_2141 : Fills 8 23 13 6 5 45 82 :=
  @Fills.splitB 8 11 12 13 2 4 0 5 45 42 40 (box_2138) (box_2140)

private theorem box_2142 : Fills 8 11 8 1 3 29 42 :=
  @Fills.splitB 8 4 7 8 0 1 1 2 29 16 26 (box_1583) (box_1927.swap23)

private theorem box_2143 : Fills 8 11 14 2 3 52 41 :=
  @Fills.splitC 8 11 6 8 1 1 0 3 23 29 41 (box_1887) (box_2142)

private theorem box_2144 : Fills 8 12 14 3 6 51 42 :=
  @Fills.splitC 8 12 6 8 1 2 3 3 22 29 42 (box_1791) (box_1865)

private theorem box_2145 : Fills 8 23 14 5 9 49 83 :=
  @Fills.splitB 8 11 12 14 2 3 3 6 49 41 42 (box_2143) (box_2144)

private theorem box_2146 : Fills 8 23 27 11 14 94 77 :=
  @Fills.splitC 8 23 13 14 6 5 5 9 45 49 77 (box_2141) (box_2145)

private theorem box_2147 : Fills 8 12 13 2 0 49 46 :=
  @Fills.splitC 8 12 6 7 0 2 0 0 24 25 46 (box_1874.swap23) (box_2053)

private theorem box_2148 : Fills 8 24 13 6 5 45 86 :=
  @Fills.splitB 8 12 12 13 2 4 0 5 45 46 40 (box_2147) (box_2140)

private theorem box_2149 : Fills 8 12 7 1 4 25 45 :=
  @Fills.splitB 8 5 7 7 0 1 3 1 25 18 27 (box_414.swap23) (box_1947)

private theorem box_2150 : Fills 8 12 14 2 5 52 44 :=
  @Fills.splitC 8 12 7 7 1 1 1 4 27 25 44 (box_1807) (box_2149)

private theorem box_2151 : Fills 8 24 14 8 7 46 84 :=
  @Fills.splitB 8 12 12 14 2 6 5 2 46 44 40 (box_2150) (box_1832)

private theorem box_2152 : Fills 8 24 27 14 12 91 78 :=
  @Fills.splitC 8 24 13 14 6 8 5 7 45 46 78 (box_2148) (box_2151)

private theorem box_2153 : Fills 8 47 27 25 26 80 155 :=
  @Fills.splitB 8 23 24 27 11 14 14 12 80 77 78 (box_2146) (box_2152)

private theorem box_2154 : Fills 8 11 18 4 2 66 39 :=
  @Fills.splitC 8 11 9 9 2 2 1 1 33 33 39 (box_1893) (box_1893)

private theorem box_2155 : Fills 8 12 18 5 6 65 40 :=
  @Fills.splitC 8 12 8 10 2 3 3 3 29 36 40 (box_1865) (box_1862)

private theorem box_2156 : Fills 8 23 18 9 8 61 79 :=
  @Fills.splitB 8 11 12 18 4 5 2 6 61 39 40 (box_2154) (box_2155)

private theorem box_2157 : Fills 8 12 10 3 2 35 44 :=
  @Fills.splitB 8 6 6 10 2 1 0 2 35 22 22 (box_2115) (box_1751)

private theorem box_2158 : Fills 8 12 18 3 3 67 44 :=
  @Fills.splitC 8 12 8 10 0 3 1 2 32 35 44 (box_2011.swap23) (box_2157)

private theorem box_2159 : Fills 8 24 18 8 9 62 84 :=
  @Fills.splitB 8 12 12 18 3 5 3 6 62 44 40 (box_2158) (box_2155)

private theorem box_2160 : Fills 8 47 18 17 17 53 163 :=
  @Fills.splitB 8 23 24 18 9 8 8 9 53 79 84 (box_2156) (box_2159)

private theorem box_2161 : Fills 8 11 8 1 4 29 41 :=
  @Fills.splitB 8 4 7 8 0 1 1 3 29 16 25 (box_1583) (box_1463)

private theorem box_2162 : Fills 8 11 4 0 1 16 42 :=
  @Fills.splitB 8 5 6 4 0 0 0 1 16 20 22 (box_455.swap23) (box_1394.swap23)

private theorem box_2163 : Fills 8 11 11 1 2 43 41 :=
  @Fills.splitC 8 11 4 7 0 1 1 1 16 27 41 (box_2162) (box_2095)

private theorem box_2164 : Fills 8 11 19 2 6 72 40 :=
  @Fills.splitC 8 11 8 11 1 1 4 2 29 43 40 (box_2161) (box_2163)

private theorem box_2165 : Fills 8 6 10 3 1 36 19 :=
  @Fills.splitC 8 6 4 6 1 2 1 0 14 22 19 (box_141) (box_940.swap23)

private theorem box_2166 : Fills 8 12 10 4 1 35 42 :=
  @Fills.splitB 8 6 6 10 1 3 0 1 35 23 19 (box_1861) (box_2165)

private theorem box_2167 : Fills 8 12 19 5 4 69 41 :=
  @Fills.splitC 8 12 9 10 1 4 3 1 34 35 41 (box_1858) (box_2166)

private theorem box_2168 : Fills 8 23 19 7 10 67 81 :=
  @Fills.splitB 8 11 12 19 2 5 6 4 67 40 41 (box_2164) (box_2167)

private theorem box_2169 : Fills 8 23 37 16 18 128 72 :=
  @Fills.splitC 8 23 18 19 9 7 8 10 61 67 72 (box_2156) (box_2168)

private theorem box_2170 : Fills 8 24 19 10 8 64 82 :=
  @Fills.splitB 8 12 12 19 5 5 4 4 64 41 41 (box_2167) (box_2167)

private theorem box_2171 : Fills 8 24 37 18 17 126 74 :=
  @Fills.splitC 8 24 18 19 8 10 9 8 62 64 74 (box_2159) (box_2170)

private theorem box_2172 : Fills 8 47 37 34 35 110 146 :=
  @Fills.splitB 8 23 24 37 16 18 18 17 110 72 74 (box_2169) (box_2171)

private theorem box_2173 : Fills 8 47 55 51 52 163 129 :=
  @Fills.splitC 8 47 18 37 17 34 17 35 53 110 129 (box_2160) (box_2172)

private theorem box_2174 : Fills 8 47 82 76 78 243 104 :=
  @Fills.splitC 8 47 27 55 25 51 26 52 80 163 104 (box_2153) (box_2173)

private theorem box_2175 : Fills 8 94 82 156 153 163 204 :=
  @Fills.splitB 8 47 47 82 80 76 75 78 163 100 104 (box_2131) (box_2174)

private theorem box_2176 : Fills 8 4 10 1 1 38 14 :=
  @Fills.splitC 8 4 4 6 0 1 1 0 15 23 14 (box_429) (box_1283.swap23)

private theorem box_2177 : Fills 8 4 20 2 2 76 13 :=
  @Fills.splitC 8 4 10 10 1 1 1 1 38 38 13 (box_2176) (box_2176)

private theorem box_2178 : Fills 8 4 40 4 4 152 11 :=
  @Fills.splitC 8 4 20 20 2 2 2 2 76 76 11 (box_2177) (box_2177)

private theorem box_2179 : Fills 8 4 12 2 1 44 13 :=
  @Fills.splitC 8 4 6 6 1 1 0 1 23 21 13 (box_1283.swap23) (box_141.swap23)

private theorem box_2180 : Fills 8 4 22 3 2 82 12 :=
  @Fills.splitC 8 4 10 12 1 2 1 1 38 44 12 (box_2176) (box_2179)

private theorem box_2181 : Fills 8 4 42 5 4 158 10 :=
  @Fills.splitC 8 4 20 22 2 3 2 2 76 82 10 (box_2177) (box_2180)

private theorem box_2182 : Fills 8 4 82 9 8 310 6 :=
  @Fills.splitC 8 4 40 42 4 5 4 4 152 158 6 (box_2178) (box_2181)

private theorem box_2183 : Fills 8 23 21 7 11 75 81 :=
  @Fills.splitB 8 11 12 21 4 3 5 6 75 38 43 (box_2097) (box_2110)

private theorem box_2184 : Fills 8 23 41 16 20 144 72 :=
  @Fills.splitC 8 23 20 21 9 7 9 11 69 75 72 (box_2091) (box_2183)

private theorem box_2185 : Fills 8 46 41 36 37 124 140 :=
  @Fills.splitB 8 23 23 41 20 16 17 20 124 68 72 (box_2102) (box_2184)

private theorem box_2186 : Fills 8 5 10 1 3 37 17 :=
  @Fills.splitC 8 5 4 6 0 1 1 2 16 21 17 (box_413.swap23) (box_497)

private theorem box_2187 : Fills 8 11 10 3 3 35 39 :=
  @Fills.splitB 8 5 6 10 1 2 3 0 35 17 22 (box_2186) (box_2115)

private theorem box_2188 : Fills 8 11 20 5 4 73 37 :=
  @Fills.splitC 8 11 10 10 2 3 1 3 38 35 37 (box_2093) (box_2187)

private theorem box_2189 : Fills 8 22 20 10 8 68 74 :=
  @Fills.splitB 8 11 11 20 5 5 4 4 68 37 37 (box_2188) (box_2188)

private theorem box_2190 : Fills 8 10 4 0 1 16 38 :=
  @Fills.splitB 8 5 5 4 0 0 0 1 16 20 18 (box_455.swap23) (box_413.swap23)

private theorem box_2191 : Fills 8 10 10 2 1 38 36 :=
  @Fills.splitC 8 10 4 6 0 2 1 0 16 22 36 (box_2190) (box_2115.swap23)

private theorem box_2192 : Fills 8 10 11 2 5 39 36 :=
  @Fills.splitC 8 10 5 6 1 1 3 2 17 22 36 (box_2186.swap23) (box_1751.swap23)

private theorem box_2193 : Fills 8 10 21 4 6 77 34 :=
  @Fills.splitC 8 10 10 11 2 2 1 5 38 39 34 (box_2191) (box_2192)

private theorem box_2194 : Fills 8 12 21 5 6 76 41 :=
  @Fills.splitC 8 12 10 11 2 3 4 2 36 40 41 (box_2103) (box_2109)

private theorem box_2195 : Fills 8 22 21 9 12 72 75 :=
  @Fills.splitB 8 10 12 21 4 5 6 6 72 34 41 (box_2193) (box_2194)

private theorem box_2196 : Fills 8 22 41 19 20 140 65 :=
  @Fills.splitC 8 22 20 21 10 9 8 12 68 72 65 (box_2189) (box_2195)

private theorem box_2197 : Fills 8 46 41 41 39 118 135 :=
  @Fills.splitB 8 22 24 41 19 22 20 19 118 65 70 (box_2196) (box_2129)

private theorem box_2198 : Fills 8 46 82 77 76 242 99 :=
  @Fills.splitC 8 46 41 41 36 41 37 39 124 118 99 (box_2185) (box_2197)

private theorem box_2199 : Fills 8 92 82 154 152 165 198 :=
  @Fills.splitB 8 46 46 82 77 77 76 76 165 99 99 (box_2198) (box_2198)

private theorem box_2200 : Fills 8 96 82 163 160 156 204 :=
  @Fills.splitB 8 4 92 82 9 154 8 152 156 6 198 (box_2182) (box_2199)

private theorem box_2201 : Fills 8 190 82 319 313 0 408 :=
  @Fills.splitB 8 94 96 82 156 163 153 160 0 204 204 (box_2175) (box_2200)

private theorem box_2202 : Fills 16 190 190 1466 0 0 0 :=
  (@Fills.diag 8 8 190 108 82 426 292 390 319 18 21 (box_1920) (box_2028) (box_2086) (box_2201))

private theorem finiteCases : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro m hm
  change m ∈ ([37, 38, 42, 43, 49, 50, 59, 60, 72, 73, 91, 92, 190] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_208)
  · exact fills_iff_spans.mp (box_310)
  · exact fills_iff_spans.mp (box_323)
  · exact fills_iff_spans.mp (box_494)
  · exact fills_iff_spans.mp (box_623)
  · exact fills_iff_spans.mp (box_880)
  · exact fills_iff_spans.mp (box_1194)
  · exact fills_iff_spans.mp (box_1281)
  · exact fills_iff_spans.mp (box_1476)
  · exact fills_iff_spans.mp (box_1706)
  · exact fills_iff_spans.mp (box_1724)
  · exact fills_iff_spans.mp (box_1775)
  · exact fills_iff_spans.mp (box_2202)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2.finiteCases
