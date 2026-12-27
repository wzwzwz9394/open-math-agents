import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2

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

private theorem box_1 : Fills 9 5 3 0 1 11 24 :=
  check_sound (decodeTree 16 63 43336185251450954038120578096063192585544756594854125626736978060757478360383980080285188931876911201816504115274737961563414594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 9 6 3 3 2 8 16 :=
  check_sound (decodeTree 8 63 945376663491955152366648843442159805194388023952310811741328774726993092221742147091127525223948133803418520281024049103457960237079915807417140399975507702914476537954).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 9 11 3 3 3 8 40 :=
  @Fills.splitB 9 5 6 3 0 3 1 2 8 24 16 (box_1) (box_2)

private theorem box_4 : Fills 9 5 3 0 1 12 22 :=
  check_sound (decodeTree 16 63 12197866345276271094307207684818483914051768794465510534684716371350999242950958695993924236702512017290165374701368699693085145236915084668978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_5 : Fills 4 6 3 1 4 4 7 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378368625751151668202790446789370899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_6 : Fills 5 6 3 2 3 5 7 :=
  check_sound (decodeTree 8 63 29715159312236520773658982508758279963377235946421959287055675893596042585257499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_7 : Fills 9 6 3 3 2 9 14 :=
  @Fills.splitA 4 5 6 3 1 2 2 4 5 7 7 (box_5) (box_6)

private theorem box_8 : Fills 9 11 3 3 3 9 36 :=
  @Fills.splitB 9 5 6 3 0 3 1 2 9 22 14 (box_4) (box_7)

private theorem box_9 : Fills 18 11 3 6 0 17 76 :=
  @Fills.splitA 9 9 11 3 3 3 0 8 9 40 36 (box_3) (box_8)

private theorem box_10 : Fills 9 5 3 2 1 9 17 :=
  check_sound (decodeTree 16 63 966399741102264246036845599937434309330860006943563906364214480510551813100318469167882704898018377580297815998475623936816882578854326068873553635462276117534069317251394).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_11 : Fills 9 6 3 0 2 11 26 :=
  check_sound (decodeTree 16 63 661218108353622053314783569452337563950228017524980873103805177688635407141897215258260631834246180827769398640904421126194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_12 : Fills 9 11 3 2 3 9 43 :=
  @Fills.splitB 9 5 6 3 2 0 1 2 9 17 26 (box_10) (box_11)

private theorem box_13 : Fills 9 6 3 3 1 9 17 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708984904860327886127609765761165951488249957161725047970121918092581827502794914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 9 11 3 3 2 9 39 :=
  @Fills.splitB 9 5 6 3 0 3 1 1 9 22 17 (box_4) (box_13)

private theorem box_15 : Fills 18 11 3 5 0 18 82 :=
  @Fills.splitA 9 9 11 3 2 3 0 9 9 43 39 (box_12) (box_14)

private theorem box_16 : Fills 18 22 3 11 0 12 158 :=
  @Fills.splitB 18 11 11 3 6 5 0 0 12 76 82 (box_9) (box_15)

private theorem box_17 : Fills 9 5 3 1 1 11 19 :=
  check_sound (decodeTree 16 63 14745656555048535059858369339303468276944276283220688186038870967256078912633654163239374243053050080653903489964821572660384452878408488152817244168788433264289988674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_18 : Fills 9 6 3 2 2 10 18 :=
  check_sound (decodeTree 16 63 19600339509199871255887924779465220279586027609641731171302570413830556034085595754796663052559848226611824402650372463285024517325482033266007408270991744571919701822928220190520069404185502135579394370).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 9 11 3 3 3 9 37 :=
  @Fills.splitB 9 5 6 3 1 2 1 2 9 19 18 (box_17) (box_18)

private theorem box_20 : Fills 18 11 3 6 0 17 77 :=
  @Fills.splitA 9 9 11 3 3 3 0 8 9 40 37 (box_3) (box_19)

private theorem box_21 : Fills 9 6 3 0 1 11 29 :=
  check_sound (decodeTree 16 63 3433446327850234486346842589974585520934939654193065824729739812322593225169092044239323772491070337079011893096080991182406703022457820008400257982050021426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_22 : Fills 9 12 3 3 3 8 45 :=
  @Fills.splitB 9 6 6 3 3 0 2 1 8 16 29 (box_2) (box_21)

private theorem box_23 : Fills 9 6 3 0 1 12 27 :=
  check_sound (decodeTree 16 63 57602795191459566346586248727231694251066142190679845924280247589644475711079453945173073238302998216085760279879739120296458247050068701800375915142464186347106354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_24 : Fills 9 12 3 3 3 9 41 :=
  @Fills.splitB 9 6 6 3 3 0 2 1 9 14 27 (box_7) (box_23)

private theorem box_25 : Fills 18 12 3 6 0 17 86 :=
  @Fills.splitA 9 9 12 3 3 3 0 8 9 45 41 (box_22) (box_24)

private theorem box_26 : Fills 18 23 3 12 0 11 163 :=
  @Fills.splitB 18 11 12 3 6 6 0 0 11 77 86 (box_20) (box_25)

private theorem box_27 : Fills 18 45 3 23 0 0 321 :=
  @Fills.splitB 18 22 23 3 11 12 0 0 0 158 163 (box_16) (box_26)

private theorem box_28 : Fills 9 5 2 1 0 6 23 :=
  check_sound (decodeTree 16 63 39402652046178282935655081088003416369017882369116443928229703625492683062211367977610731946264088396853066770227266).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_29 : Fills 9 6 2 1 1 6 24 :=
  check_sound (decodeTree 16 63 3615829656885970542594184978747945262609561662200326845388961596295678539312266294223380958451397678072241873161288795979640544148183321129955746058449131641974850).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_30 : Fills 9 11 2 2 1 5 47 :=
  @Fills.splitB 9 5 6 2 1 1 0 1 5 23 24 (box_28) (box_29)

private theorem box_31 : Fills 9 5 2 0 1 9 18 :=
  check_sound (decodeTree 16 63 661218108055369182120774548424932876637960226568056896250996598880348126765605780971248808301716833359418777875745426915394).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_32 : Fills 9 6 2 1 1 8 18 :=
  check_sound (decodeTree 16 63 52375108207951973464654523777177325517536456635327206652107767190483353130944562576468429657757696011699209066751232357096846315699504169596175911501890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_33 : Fills 9 11 2 1 2 8 36 :=
  @Fills.splitB 9 5 6 2 0 1 1 1 8 18 18 (box_31) (box_32)

private theorem box_34 : Fills 18 11 2 3 0 13 83 :=
  @Fills.splitA 9 9 11 2 2 1 0 5 8 47 36 (box_30) (box_33)

private theorem box_35 : Fills 4 5 4 2 0 6 7 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231821269659028135537481099759797228184174492213244828446256839737775636499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_36 : Fills 4 5 4 1 3 5 8 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992252217963176960072053314372125203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_37 : Fills 4 5 8 3 3 11 6 :=
  @Fills.splitC 4 5 4 4 2 1 0 3 6 5 6 (box_35) (box_36)

private theorem box_38 : Fills 5 5 4 0 3 9 10 :=
  check_sound (decodeTree 8 63 8976852975156912387080023501973110054684475451659435058682660560785921207858242447698464014209466876948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_39 : Fills 5 5 8 0 6 18 10 :=
  @Fills.splitC 5 5 4 4 0 0 3 3 9 9 10 (box_38) (box_38)

private theorem box_40 : Fills 9 5 8 3 3 29 16 :=
  @Fills.splitA 4 5 5 8 3 0 3 11 18 6 10 (box_37) (box_39)

private theorem box_41 : Fills 4 6 4 0 2 8 10 :=
  check_sound (decodeTree 8 63 432623100422761695226795491978048823785163343993547026542374636868123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_42 : Fills 4 6 4 1 3 6 9 :=
  check_sound (decodeTree 8 63 9647817530768722838954426605115771002142920988926320945840482158292150687509905085179569484437034091503480873555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_43 : Fills 4 6 8 1 5 14 9 :=
  @Fills.splitC 4 6 4 4 0 1 2 3 8 6 9 (box_41) (box_42)

private theorem box_44 : Fills 5 6 4 0 2 9 14 :=
  check_sound (decodeTree 8 63 2527886186050152036933463386279330933010353719590225003059346869855324829125121620734447786425607066714190074453284882).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_45 : Fills 5 6 4 2 2 6 12 :=
  check_sound (decodeTree 8 63 8976888153448006837695002255885657952316794134782293539595265412020044185462379143739185775036051579483).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_46 : Fills 5 6 8 2 4 15 12 :=
  @Fills.splitC 5 6 4 4 0 2 2 2 9 6 12 (box_44) (box_45)

private theorem box_47 : Fills 9 6 8 3 3 29 21 :=
  @Fills.splitA 4 5 6 8 1 2 3 14 15 9 12 (box_43) (box_46)

private theorem box_48 : Fills 9 11 8 6 6 26 37 :=
  @Fills.splitB 9 5 6 8 3 3 3 3 26 16 21 (box_40) (box_47)

private theorem box_49 : Fills 18 11 8 12 0 52 74 :=
  @Fills.splitA 9 9 11 8 6 6 0 26 26 37 37 (box_48) (box_48)

private theorem box_50 : Fills 9 2 5 1 0 18 8 :=
  check_sound (decodeTree 16 63 661066843753581370498998781557464300444797314791472027713930425232635906476748959092630280983420061345921249994764955451458).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_51 : Fills 9 3 5 0 2 19 12 :=
  check_sound (decodeTree 8 63 535432874876388608281853389567839085479946156122559015636851398394222166807140978169355135185428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_52 : Fills 9 5 5 1 2 18 20 :=
  @Fills.splitB 9 2 3 5 1 0 0 2 18 8 12 (box_50) (box_51)

private theorem box_53 : Fills 4 6 5 2 4 8 6 :=
  check_sound (decodeTree 8 63 5811689478589601237000072398345823791586768486516887317736210134611134674936302843900747737502171881368512832758883188804322075489371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_54 : Fills 5 6 5 2 4 7 12 :=
  check_sound (decodeTree 8 63 662672402868280471094458422280261867989874426304669669582877686643453150057460906273466219000975093864847684127498584024155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_55 : Fills 9 6 5 4 2 15 18 :=
  @Fills.splitA 4 5 6 5 2 2 2 8 7 6 12 (box_53) (box_54)

private theorem box_56 : Fills 9 11 5 5 4 14 38 :=
  @Fills.splitB 9 5 6 5 1 4 2 2 14 20 18 (box_52) (box_55)

private theorem box_57 : Fills 4 5 6 0 5 8 10 :=
  check_sound (decodeTree 8 63 42970595148771534382100355886418840928531429325655509075692631445542769260277269830702529119909009904847376276339412404133916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_58 : Fills 5 5 6 3 2 10 8 :=
  check_sound (decodeTree 8 63 943761159894593871714532329724316004941959864301736485718962822260098958987643059045321952739035450032623089592754530194548309914798558584483637620327550816917213786708).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_59 : Fills 9 5 6 3 2 18 18 :=
  @Fills.splitA 4 5 5 6 0 3 2 8 10 10 8 (box_57) (box_58)

private theorem box_60 : Fills 4 6 6 1 7 8 9 :=
  check_sound (decodeTree 8 63 398614111360625133195852406730244786318495313939614580437728776078076395108169327678535383594638828007332886502611127362483598041859752070862364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_61 : Fills 5 6 6 2 6 10 10 :=
  check_sound (decodeTree 8 63 945376663491955152366648843442159815131638920572375187465405518234580618986956741771537132731163871648993524131744652141589040810952822362564265619569037975203181614684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_62 : Fills 9 6 6 3 5 18 19 :=
  @Fills.splitA 4 5 6 6 1 2 5 8 10 9 10 (box_60) (box_61)

private theorem box_63 : Fills 9 11 6 6 7 15 37 :=
  @Fills.splitB 9 5 6 6 3 3 2 5 15 18 19 (box_59) (box_62)

private theorem box_64 : Fills 9 11 11 11 11 29 32 :=
  @Fills.splitC 9 11 5 6 5 6 4 7 14 15 32 (box_56) (box_63)

private theorem box_65 : Fills 18 11 11 22 0 58 64 :=
  @Fills.splitA 9 9 11 11 11 11 0 29 29 32 32 (box_64) (box_64)

private theorem box_66 : Fills 18 11 19 34 0 110 52 :=
  @Fills.splitC 18 11 8 11 12 22 0 0 52 58 52 (box_49) (box_65)

private theorem box_67 : Fills 18 11 21 37 0 123 49 :=
  @Fills.splitC 18 11 2 19 3 34 0 0 13 110 49 (box_34) (box_66)

private theorem box_68 : Fills 4 5 5 1 2 7 9 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620917187392770145108793115099263374458407045772647071583861281547557642716168212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_69 : Fills 5 5 5 0 3 12 10 :=
  check_sound (decodeTree 8 63 36785585486361408212237675253107579286292258694880805874408172877396629641277141753901007366182859816161812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_70 : Fills 9 5 5 1 2 19 19 :=
  @Fills.splitA 4 5 5 5 1 0 2 7 12 9 10 (box_68) (box_69)

private theorem box_71 : Fills 4 5 5 3 1 6 6 :=
  check_sound (decodeTree 8 63 130630418102166689941125709588801363974868901489367323458974340205743626376440578223356096596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_72 : Fills 5 5 5 0 4 10 11 :=
  check_sound (decodeTree 8 63 173715594377502497755174453425932449294068281437966382215353785264085898400460404877257411278985145124885511161027455951359853587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_73 : Fills 9 5 5 3 1 16 17 :=
  @Fills.splitA 4 5 5 5 3 0 1 6 10 6 11 (box_71) (box_72)

private theorem box_74 : Fills 9 5 10 4 3 35 16 :=
  @Fills.splitC 9 5 5 5 1 3 2 1 19 16 16 (box_70) (box_73)

private theorem box_75 : Fills 4 6 5 1 6 8 7 :=
  check_sound (decodeTree 8 63 215154238621343836790658369980319503538924867972812172665134994340133193851527320299967427442014402414259686287997242161358566573286092285112902409276499475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_76 : Fills 5 6 5 2 5 7 11 :=
  check_sound (decodeTree 8 63 11489943637497425057935630983776670753715282158944297398449460513447447781944545978412139851343725242101028737365110619260615242900571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_77 : Fills 9 6 5 3 4 15 18 :=
  @Fills.splitA 4 5 6 5 1 2 4 8 7 7 11 (box_75) (box_76)

private theorem box_78 : Fills 9 6 10 6 6 33 15 :=
  @Fills.splitC 9 6 5 5 3 3 2 4 18 15 15 (box_59.swap23) (box_77)

private theorem box_79 : Fills 9 11 10 10 9 29 31 :=
  @Fills.splitB 9 5 6 10 4 6 3 6 29 16 15 (box_74) (box_78)

private theorem box_80 : Fills 9 5 5 1 2 21 17 :=
  @Fills.splitA 4 5 5 5 1 0 2 9 12 7 10 (box_68.swap23) (box_69)

private theorem box_81 : Fills 4 5 5 4 3 4 4 :=
  check_sound (decodeTree 8 63 4685686360624610608116228202098785153066779847824998825237421262382109014140232081447534109902700433481876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_82 : Fills 5 5 5 0 7 8 10 :=
  check_sound (decodeTree 8 63 8976819801993445187808294677292492524658246300444973831306023614710769040908340643912151492213231695380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 9 5 5 4 3 12 14 :=
  @Fills.splitA 4 5 5 5 4 0 3 4 8 4 10 (box_81) (box_82)

private theorem box_84 : Fills 9 5 10 5 5 33 13 :=
  @Fills.splitC 9 5 5 5 1 4 2 3 21 12 13 (box_80) (box_83)

private theorem box_85 : Fills 4 6 5 0 3 8 12 :=
  check_sound (decodeTree 8 63 2529117478460151454809807377384849577943352432160014789310262510956114860719345247073367474299837811269050512934846995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_86 : Fills 5 6 5 1 2 12 11 :=
  check_sound (decodeTree 8 63 945373064374626147021323789071514002690148633787620019745078024152881999292057248966216066247986857797565405929285610615703082404960560468768844287822485897350327452179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_87 : Fills 9 6 5 1 2 20 23 :=
  @Fills.splitA 4 5 6 5 0 1 2 8 12 12 11 (box_85) (box_86)

private theorem box_88 : Fills 4 6 5 1 5 7 9 :=
  check_sound (decodeTree 8 63 1520592160646915943892869593544940134475948847023915413602236109202357225200264381016112018511146068276919957365345117550428510125147441179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_89 : Fills 9 6 5 3 3 14 21 :=
  @Fills.splitA 4 5 6 5 1 2 3 7 7 9 12 (box_88) (box_54)

private theorem box_90 : Fills 9 6 10 4 5 34 20 :=
  @Fills.splitC 9 6 5 5 1 3 2 3 20 14 20 (box_87) (box_89)

private theorem box_91 : Fills 9 11 10 9 10 29 33 :=
  @Fills.splitB 9 5 6 10 5 4 5 5 29 13 20 (box_84) (box_90)

private theorem box_92 : Fills 18 11 10 19 0 58 64 :=
  @Fills.splitA 9 9 11 10 10 9 0 29 29 31 33 (box_79) (box_91)

private theorem box_93 : Fills 4 5 5 3 1 5 7 :=
  check_sound (decodeTree 8 63 625304164349134665424533846790318563218018867123969879131381980759253488395644225763192237060207108285391046295572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_94 : Fills 9 5 5 3 1 15 18 :=
  @Fills.splitA 4 5 5 5 3 0 1 5 10 7 11 (box_93) (box_72)

private theorem box_95 : Fills 9 11 5 6 5 12 36 :=
  @Fills.splitB 9 5 6 5 3 3 1 4 12 18 18 (box_94) (box_77)

private theorem box_96 : Fills 5 5 6 2 3 13 7 :=
  check_sound (decodeTree 8 63 42391994346311751438979849337957960485505696180871149974257144966534663994629251601755600993129665976218516828611097462924380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_97 : Fills 9 5 6 2 3 21 17 :=
  @Fills.splitA 4 5 5 6 0 2 3 8 13 10 7 (box_57) (box_96)

private theorem box_98 : Fills 4 6 2 0 2 3 11 :=
  check_sound (decodeTree 8 63 91611504950346247537435683694195814908000023059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_99 : Fills 4 6 4 0 4 6 11 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469080017627723808011211513931489040174563859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_100 : Fills 4 6 6 0 6 9 11 :=
  @Fills.splitC 4 6 2 4 0 0 2 4 3 6 11 (box_98) (box_99)

private theorem box_101 : Fills 5 6 6 3 3 11 9 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708985809482628099354614424982420097716762579038976111408979037936262231159070876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_102 : Fills 9 6 6 3 3 20 20 :=
  @Fills.splitA 4 5 6 6 0 3 3 9 11 11 9 (box_100) (box_101)

private theorem box_103 : Fills 9 11 6 5 6 18 37 :=
  @Fills.splitB 9 5 6 6 2 3 3 3 18 17 20 (box_97) (box_102)

private theorem box_104 : Fills 9 11 11 11 11 30 31 :=
  @Fills.splitC 9 11 5 6 6 5 5 6 12 18 31 (box_95) (box_103)

private theorem box_105 : Fills 18 11 11 22 0 61 61 :=
  @Fills.splitA 9 9 11 11 11 11 0 30 31 31 30 (box_104) (box_104.swap23)

private theorem box_106 : Fills 18 11 21 41 0 119 42 :=
  @Fills.splitC 18 11 10 11 19 22 0 0 58 61 42 (box_92) (box_105)

private theorem box_107 : Fills 18 22 21 78 0 82 91 :=
  @Fills.splitB 18 11 11 21 37 41 0 0 82 49 42 (box_67) (box_106)

private theorem box_108 : Fills 4 6 5 1 4 7 10 :=
  check_sound (decodeTree 8 63 1228324565319577923254020525810987177356400614803592594666286841893113164215064846760448116508179193043316528667).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_109 : Fills 5 6 5 1 4 11 10 :=
  check_sound (decodeTree 16 63 16213745434983850858597670558829717199430488368706713678524150701306116195954709388840297790402007226881911036977378031545885045539436471006842732417675237603389160248391989674020).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_110 : Fills 9 6 5 2 3 18 20 :=
  @Fills.splitA 4 5 6 5 1 1 3 7 11 10 10 (box_108) (box_109)

private theorem box_111 : Fills 5 6 5 2 4 9 10 :=
  check_sound (decodeTree 8 63 1882401905784885252679064196584863198007250450261774567006817914393456768196486117658128685069985219995818136445245767997477811689925055200362284094521416904923042907).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 9 6 5 3 3 16 19 :=
  @Fills.splitA 4 5 6 5 1 2 3 7 9 9 10 (box_88) (box_111)

private theorem box_113 : Fills 9 6 10 5 6 34 17 :=
  @Fills.splitC 9 6 5 5 2 3 3 3 18 16 17 (box_110) (box_112)

private theorem box_114 : Fills 9 11 10 9 9 30 33 :=
  @Fills.splitB 9 5 6 10 4 5 3 6 30 16 17 (box_74) (box_113)

private theorem box_115 : Fills 4 5 5 0 5 7 9 :=
  check_sound (decodeTree 8 63 625304164349136584743623480284297852811558563704853536973256722949084049486666247165067250321900519684235240032274).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_116 : Fills 5 5 5 2 3 9 8 :=
  check_sound (decodeTree 8 63 1228324556516219361903468390852523339347847729475310339180570914429233801231276402596993195118134525671972131348).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_117 : Fills 9 5 5 2 3 16 17 :=
  @Fills.splitA 4 5 5 5 0 2 3 7 9 9 8 (box_115) (box_116)

private theorem box_118 : Fills 9 5 10 5 4 33 14 :=
  @Fills.splitC 9 5 5 5 2 3 3 1 16 17 14 (box_117) (box_73.swap23)

private theorem box_119 : Fills 9 11 10 9 9 29 34 :=
  @Fills.splitB 9 5 6 10 5 4 4 5 29 14 20 (box_118) (box_90)

private theorem box_120 : Fills 18 11 10 18 0 59 67 :=
  @Fills.splitA 9 9 11 10 9 9 0 30 29 33 34 (box_114) (box_119)

private theorem box_121 : Fills 8 5 5 2 1 16 16 :=
  @Fills.splitA 4 4 5 5 1 1 1 7 9 9 7 (box_68) (box_68.swap23)

private theorem box_122 : Fills 4 6 5 1 3 6 12 :=
  check_sound (decodeTree 8 63 35245106601927218659645186129491152148218561539408948171375976791231467189202108451221737113794067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_123 : Fills 4 6 5 1 3 10 7 :=
  check_sound (decodeTree 8 63 22169835962637333820343293493102092803555602797680642096372376897320835105883899576324407164770499405285718997408110186085360659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_124 : Fills 8 6 5 2 2 16 19 :=
  @Fills.splitA 4 4 6 5 1 1 2 6 10 12 7 (box_122) (box_123)

private theorem box_125 : Fills 8 11 5 4 3 14 35 :=
  @Fills.splitB 8 5 6 5 2 2 1 2 14 16 19 (box_121) (box_124)

private theorem box_126 : Fills 4 5 6 2 3 8 7 :=
  check_sound (decodeTree 8 63 215154238421551834301866176914296193917647238064485403024537840302752754639754685645311130291768212360420646544914443549996868785985663427964985125901021268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_127 : Fills 8 5 6 2 3 16 17 :=
  @Fills.splitA 4 4 5 6 0 2 3 8 8 10 7 (box_57) (box_126)

private theorem box_128 : Fills 8 6 6 2 6 16 18 :=
  @Fills.splitA 4 4 6 6 1 1 6 8 8 9 9 (box_60) (box_60)

private theorem box_129 : Fills 8 11 6 4 9 14 35 :=
  @Fills.splitB 8 5 6 6 2 2 3 6 14 17 18 (box_127) (box_128)

private theorem box_130 : Fills 8 11 11 8 12 28 31 :=
  @Fills.splitC 8 11 5 6 4 4 3 9 14 14 31 (box_125) (box_129)

private theorem box_131 : Fills 5 5 5 0 6 9 10 :=
  check_sound (decodeTree 8 63 42391832955694370713625159872767880487197029854424749259645758684437369317111103711379665819736126298995849974024402935333908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_132 : Fills 5 5 5 5 1 8 3 :=
  check_sound (decodeTree 8 63 42391994346311751438979849337957960262705738209592768084545032849319361491388743445809576273658650784023870747394189323509972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_133 : Fills 10 5 5 5 1 17 13 :=
  @Fills.splitA 5 5 5 5 0 5 1 9 8 10 3 (box_131) (box_132)

private theorem box_134 : Fills 6 2 5 0 2 14 4 :=
  check_sound (decodeTree 8 63 432413919125570839847535599253087179610978612014557029337648320884250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_135 : Fills 6 4 5 1 0 13 11 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321481059739885447591211472895746265909139440398506801234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_136 : Fills 6 6 5 1 2 13 15 :=
  @Fills.splitB 6 2 4 5 0 1 2 0 13 4 11 (box_134) (box_135)

private theorem box_137 : Fills 10 6 5 1 2 21 27 :=
  @Fills.splitA 4 6 6 5 0 1 2 8 13 12 15 (box_85) (box_136)

private theorem box_138 : Fills 10 11 5 6 3 16 40 :=
  @Fills.splitB 10 5 6 5 5 1 1 2 16 13 27 (box_133) (box_137)

private theorem box_139 : Fills 10 5 6 3 2 23 18 :=
  @Fills.splitA 5 5 5 6 2 1 2 13 10 7 11 (box_96) (box_109.swap23)

private theorem box_140 : Fills 5 6 6 3 3 12 8 :=
  check_sound (decodeTree 8 63 215101864171825591300054520860319385653421185628020149516048605532951355814686191644785583171390326046500297439095059562513008365390883193930061829674747548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_141 : Fills 5 6 6 0 6 11 14 :=
  @Fills.splitC 5 6 2 4 0 0 4 2 2 9 14 (box_134.swap12.swap13) (box_44)

private theorem box_142 : Fills 10 6 6 3 3 23 22 :=
  @Fills.splitA 5 5 6 6 3 0 3 12 11 8 14 (box_140) (box_141)

private theorem box_143 : Fills 10 11 6 6 5 20 40 :=
  @Fills.splitB 10 5 6 6 3 3 2 3 20 18 22 (box_139) (box_142)

private theorem box_144 : Fills 10 11 11 12 8 36 34 :=
  @Fills.splitC 10 11 5 6 6 6 3 5 16 20 34 (box_138) (box_143)

private theorem box_145 : Fills 18 11 11 20 0 64 65 :=
  @Fills.splitA 8 10 11 11 8 12 0 28 36 31 34 (box_130) (box_144)

private theorem box_146 : Fills 18 11 21 38 0 123 47 :=
  @Fills.splitC 18 11 10 11 18 20 0 0 59 64 47 (box_120) (box_145)

private theorem box_147 : Fills 9 5 10 4 3 33 17 :=
  @Fills.splitC 9 5 5 5 1 3 2 1 18 15 17 (box_52) (box_94)

private theorem box_148 : Fills 4 6 5 0 4 9 10 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321484052906656682822017460130818504651226450382912366099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_149 : Fills 5 6 5 1 3 11 11 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708984931363087751523379107550824393258057599872820192277532641091732090641047572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_150 : Fills 9 6 5 1 3 20 21 :=
  @Fills.splitA 4 5 6 5 0 1 3 9 11 10 11 (box_148) (box_149)

private theorem box_151 : Fills 4 6 5 2 6 5 8 :=
  check_sound (decodeTree 8 63 42970574974838506845557168171484798998801525048776239899573727314504904166748223673648708179204509471392079896233237486913115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_152 : Fills 5 6 5 2 6 7 10 :=
  check_sound (decodeTree 8 63 789582914494955518528711045575121719279468917889248499392613024225602492415678466194363540785283738258160214399234978796674468446245586467444315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_153 : Fills 9 6 5 4 4 12 18 :=
  @Fills.splitA 4 5 6 5 2 2 4 5 7 8 10 (box_151) (box_152)

private theorem box_154 : Fills 9 6 10 5 7 32 17 :=
  @Fills.splitC 9 6 5 5 1 4 3 4 20 12 17 (box_150) (box_153)

private theorem box_155 : Fills 9 11 10 9 10 28 34 :=
  @Fills.splitB 9 5 6 10 4 5 3 7 28 17 17 (box_147) (box_154)

private theorem box_156 : Fills 18 11 10 19 0 57 65 :=
  @Fills.splitA 9 9 11 10 10 9 0 29 28 31 34 (box_79) (box_155)

private theorem box_157 : Fills 18 11 21 39 0 122 45 :=
  @Fills.splitC 18 11 10 11 19 20 0 0 57 65 45 (box_156) (box_145.swap23)

private theorem box_158 : Fills 18 22 21 77 0 84 92 :=
  @Fills.splitB 18 11 11 21 38 39 0 0 84 47 45 (box_146) (box_157)

private theorem box_159 : Fills 18 22 42 155 0 166 14 :=
  @Fills.splitC 18 22 21 21 78 77 0 0 82 84 14 (box_107) (box_158)

private theorem box_160 : Fills 4 6 2 1 1 3 8 :=
  check_sound (decodeTree 8 63 801519177433206595624008715317799108769101134976088891419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_161 : Fills 4 6 4 1 4 6 8 :=
  check_sound (decodeTree 8 63 9645468986943556418257211617156737827407583147750852239752386163053520950315166187225212070789178508577061085779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_162 : Fills 4 6 6 2 5 9 7 :=
  @Fills.splitC 4 6 2 4 1 1 1 4 3 6 7 (box_160) (box_161)

private theorem box_163 : Fills 5 6 3 1 2 6 11 :=
  check_sound (decodeTree 8 63 498315498741786039776707305425167513504817459016650258106800672408401777501440936854035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_164 : Fills 5 6 3 1 3 5 11 :=
  check_sound (decodeTree 8 63 1900930007446865860179901007174637154766692899902262494638522147045724812716099099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_165 : Fills 5 6 6 2 5 11 10 :=
  @Fills.splitC 5 6 3 3 1 1 2 3 6 5 10 (box_163) (box_164)

private theorem box_166 : Fills 9 6 6 4 3 20 17 :=
  @Fills.splitA 4 5 6 6 2 2 3 9 11 7 10 (box_162) (box_165)

private theorem box_167 : Fills 9 11 6 7 6 17 31 :=
  @Fills.splitB 9 5 6 6 3 4 3 3 17 14 17 (box_89.swap23) (box_166)

private theorem box_168 : Fills 18 11 6 13 0 32 68 :=
  @Fills.splitA 9 9 11 6 6 7 0 15 17 37 31 (box_63) (box_167)

private theorem box_169 : Fills 4 6 3 0 3 4 12 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400880422605406901638124880403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_170 : Fills 4 6 6 0 6 8 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 3 4 4 12 (box_169) (box_169)

private theorem box_171 : Fills 9 6 6 3 3 19 21 :=
  @Fills.splitA 4 5 6 6 0 3 3 8 11 12 9 (box_170) (box_101)

private theorem box_172 : Fills 9 12 6 6 6 16 42 :=
  @Fills.splitB 9 6 6 6 3 3 3 3 16 21 21 (box_171) (box_171)

private theorem box_173 : Fills 9 12 6 6 6 17 40 :=
  @Fills.splitB 9 6 6 6 3 3 3 3 17 20 20 (box_102) (box_102)

private theorem box_174 : Fills 18 12 6 12 0 33 82 :=
  @Fills.splitA 9 9 12 6 6 6 0 16 17 42 40 (box_172) (box_173)

private theorem box_175 : Fills 18 23 6 25 0 20 150 :=
  @Fills.splitB 18 11 12 6 13 12 0 0 20 68 82 (box_168) (box_174)

private theorem box_176 : Fills 3 5 6 0 2 6 9 :=
  check_sound (decodeTree 8 63 27662172323425560322146904364743988880437719703478090056351382376133148).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_177 : Fills 6 5 6 0 2 18 13 :=
  check_sound (decodeTree 16 63 4563763618704585469720627046287277647402923293761342901315135510202711893144361888233954234001148443865559036413274838093354463907894984647102912143069905670523392658754926513081641920044273716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_178 : Fills 9 5 6 0 2 24 22 :=
  @Fills.splitA 3 6 5 6 0 0 2 6 18 9 13 (box_176) (box_177)

private theorem box_179 : Fills 9 11 6 3 5 21 41 :=
  @Fills.splitB 9 5 6 6 0 3 2 3 21 22 19 (box_178) (box_171.swap23)

private theorem box_180 : Fills 5 5 2 1 1 3 10 :=
  check_sound (decodeTree 8 63 801519171758684452207627025419501418832140193245111607315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_181 : Fills 5 5 4 2 3 5 9 :=
  check_sound (decodeTree 8 63 9647817530505646198399614315954544693095187472223599069504892799211723431663260437410798304449881108715697411667).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_182 : Fills 5 5 6 3 4 8 8 :=
  @Fills.splitC 5 5 2 4 1 2 1 3 3 5 8 (box_180) (box_181)

private theorem box_183 : Fills 9 5 6 4 3 15 16 :=
  @Fills.splitA 4 5 5 6 1 3 3 7 8 8 8 (box_75.swap23) (box_182)

private theorem box_184 : Fills 4 6 6 1 7 7 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854198999809606125071790473654937375956840911195088688130775405295094710510675287563544958710804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_185 : Fills 5 6 6 2 6 9 11 :=
  check_sound (decodeTree 8 63 14785286695591230505361008502562285174298464989100678093816872481840245994745146000045906427353396351277773585590571634928300006959035865050662059699069588831269152284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_186 : Fills 9 6 6 3 5 16 21 :=
  @Fills.splitA 4 5 6 6 1 2 5 7 9 10 11 (box_184) (box_185)

private theorem box_187 : Fills 9 11 6 7 8 12 37 :=
  @Fills.splitB 9 5 6 6 4 3 3 5 12 16 21 (box_183) (box_186)

private theorem box_188 : Fills 9 11 12 10 13 33 34 :=
  @Fills.splitC 9 11 6 6 3 7 5 8 21 12 34 (box_179) (box_187)

private theorem box_189 : Fills 9 11 6 6 6 18 33 :=
  @Fills.splitB 9 5 6 6 3 3 3 3 18 14 19 (box_89.swap23) (box_171.swap23)

private theorem box_190 : Fills 9 5 6 4 1 21 14 :=
  @Fills.splitA 4 5 5 6 2 2 1 8 13 7 7 (box_126) (box_96)

private theorem box_191 : Fills 4 6 6 0 6 10 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533902253204593294387805454526110179005854440657631191602598115088129369050165231443276940838371232175644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_192 : Fills 9 6 6 3 3 22 18 :=
  @Fills.splitA 4 5 6 6 0 3 3 10 12 10 8 (box_191) (box_140)

private theorem box_193 : Fills 9 11 6 7 4 18 32 :=
  @Fills.splitB 9 5 6 6 4 3 1 3 18 14 18 (box_190) (box_192)

private theorem box_194 : Fills 9 11 12 13 10 36 26 :=
  @Fills.splitC 9 11 6 6 6 7 6 4 18 18 26 (box_189) (box_193)

private theorem box_195 : Fills 18 11 12 23 0 69 60 :=
  @Fills.splitA 9 9 11 12 10 13 0 33 36 34 26 (box_188) (box_194)

private theorem box_196 : Fills 9 12 12 12 12 34 34 :=
  @Fills.splitC 9 12 6 6 6 6 6 6 17 17 34 (box_173) (box_173)

private theorem box_197 : Fills 18 12 12 24 0 68 68 :=
  @Fills.splitA 9 9 12 12 12 12 0 34 34 34 34 (box_196) (box_196)

private theorem box_198 : Fills 18 23 12 47 0 45 128 :=
  @Fills.splitB 18 11 12 12 23 24 0 0 45 60 68 (box_195) (box_197)

private theorem box_199 : Fills 18 23 24 94 0 90 81 :=
  @Fills.splitC 18 23 12 12 47 47 0 0 45 45 81 (box_198) (box_198)

private theorem box_200 : Fills 18 23 36 141 0 135 34 :=
  @Fills.splitC 18 23 12 24 47 94 0 0 45 90 34 (box_198) (box_199)

private theorem box_201 : Fills 18 23 42 166 0 155 9 :=
  @Fills.splitC 18 23 6 36 25 141 0 0 20 135 9 (box_175) (box_200)

private theorem box_202 : Fills 18 45 42 321 0 0 23 :=
  @Fills.splitB 18 22 23 42 155 166 0 0 0 14 9 (box_159) (box_201)

private theorem box_203 : Fills 18 45 45 344 0 0 0 :=
  @Fills.splitC 18 45 3 42 23 321 0 0 0 0 0 (box_27) (box_202)

private theorem box_204 : Fills 4 6 6 1 5 9 10 :=
  check_sound (decodeTree 8 63 399377745613333528179516210497927325468095499980511588962426002017889966437884705237328279205564437779787668412351753328318588638292833368662556).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_205 : Fills 5 6 6 2 4 11 11 :=
  check_sound (decodeTree 8 63 27392552955966335979087501101775864858320272746308702416504902005345880312640723436815644045854985584796199088790786252271738540507760236560898621773837340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_206 : Fills 9 6 6 3 3 20 21 :=
  @Fills.splitA 4 5 6 6 1 2 3 9 11 10 11 (box_204) (box_205)

private theorem box_207 : Fills 9 11 6 5 6 18 38 :=
  @Fills.splitB 9 5 6 6 2 3 3 3 18 17 21 (box_97) (box_206)

private theorem box_208 : Fills 9 11 11 10 10 32 33 :=
  @Fills.splitC 9 11 5 6 5 5 4 6 14 18 33 (box_56) (box_207)

private theorem box_209 : Fills 18 11 11 20 0 65 65 :=
  @Fills.splitA 9 9 11 11 10 10 0 32 33 33 32 (box_208) (box_208.swap23)

private theorem box_210 : Fills 18 11 22 40 0 129 45 :=
  @Fills.splitC 18 11 11 11 20 20 0 0 64 65 45 (box_145) (box_209)

private theorem box_211 : Fills 4 6 5 1 3 7 11 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620916282767072977136199097878608537073537199157821740571667511938048862555104283).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_212 : Fills 9 6 5 2 2 18 22 :=
  @Fills.splitA 4 5 6 5 1 1 2 7 11 11 11 (box_211) (box_149)

private theorem box_213 : Fills 9 6 11 5 5 37 19 :=
  @Fills.splitC 9 6 5 6 2 3 2 3 18 19 19 (box_212) (box_171)

private theorem box_214 : Fills 9 12 11 10 11 32 37 :=
  @Fills.splitB 9 6 6 11 5 5 6 5 32 18 19 (box_103.swap23) (box_213)

private theorem box_215 : Fills 5 6 5 2 2 12 8 :=
  check_sound (decodeTree 8 63 662833794083255714074862194838878259068623812604600310876072277870007608592463445658511225953897254710617088448348398699099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_216 : Fills 9 6 5 3 1 18 20 :=
  @Fills.splitA 4 5 6 5 1 2 1 6 12 12 8 (box_122) (box_215)

private theorem box_217 : Fills 9 6 11 6 4 38 17 :=
  @Fills.splitC 9 6 5 6 3 3 1 3 18 20 17 (box_216) (box_102)

private theorem box_218 : Fills 9 6 11 5 6 39 17 :=
  @Fills.splitC 9 6 5 6 2 3 3 3 18 21 17 (box_110) (box_171.swap23)

private theorem box_219 : Fills 9 12 11 11 10 33 34 :=
  @Fills.splitB 9 6 6 11 6 5 4 6 33 17 17 (box_217) (box_218)

private theorem box_220 : Fills 18 12 11 21 0 65 71 :=
  @Fills.splitA 9 9 12 11 10 11 0 32 33 37 34 (box_214) (box_219)

private theorem box_221 : Fills 18 12 22 44 0 125 48 :=
  @Fills.splitC 18 12 11 11 21 23 0 0 65 60 48 (box_220) (box_195.swap23)

private theorem box_222 : Fills 18 23 22 84 0 85 93 :=
  @Fills.splitB 18 11 12 22 40 44 0 0 85 45 48 (box_210) (box_221)

private theorem box_223 : Fills 4 5 5 0 4 8 9 :=
  check_sound (decodeTree 8 63 8976888153448737902852761785353010516317173721509529920505970134423022801309700122940937269922706859540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_224 : Fills 5 5 5 2 2 9 9 :=
  check_sound (decodeTree 8 63 161712624917261969005807582409877032082600842407023973311653962895369301768051519407767620757226701397008898881586049620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_225 : Fills 9 5 5 2 2 17 18 :=
  @Fills.splitA 4 5 5 5 0 2 2 8 9 9 9 (box_223) (box_224)

private theorem box_226 : Fills 9 11 5 5 5 14 37 :=
  @Fills.splitB 9 5 6 5 2 3 2 3 14 18 19 (box_225) (box_112)

private theorem box_227 : Fills 9 11 11 10 11 32 32 :=
  @Fills.splitC 9 11 5 6 5 5 5 6 14 18 32 (box_226) (box_103)

private theorem box_228 : Fills 5 6 5 2 4 8 11 :=
  check_sound (decodeTree 8 63 1520592149900515696084537675814817276847178598141738650227399657356510282692669433562710575335989204182150002759878540608705325123192091675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_229 : Fills 9 6 5 3 3 15 20 :=
  @Fills.splitA 4 5 6 5 1 2 3 7 8 9 11 (box_88) (box_228)

private theorem box_230 : Fills 9 11 5 5 6 13 37 :=
  @Fills.splitB 9 5 6 5 2 3 3 3 13 17 20 (box_117) (box_229)

private theorem box_231 : Fills 5 5 6 2 2 14 7 :=
  check_sound (decodeTree 8 63 42391994346311751438979849337957960485505696180871149974257157950645749994377758037891585571926363017496955940112805690733148).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_232 : Fills 9 5 6 3 1 21 17 :=
  @Fills.splitA 4 5 5 6 1 2 1 7 14 10 7 (box_123.swap23) (box_231)

private theorem box_233 : Fills 9 11 6 6 4 18 36 :=
  @Fills.splitB 9 5 6 6 3 3 1 3 18 17 19 (box_232) (box_171.swap23)

private theorem box_234 : Fills 9 11 11 11 10 31 31 :=
  @Fills.splitC 9 11 5 6 5 6 6 4 13 18 31 (box_230) (box_233)

private theorem box_235 : Fills 18 11 11 21 0 63 63 :=
  @Fills.splitA 9 9 11 11 10 11 0 32 31 32 31 (box_227) (box_234)

private theorem box_236 : Fills 18 11 22 41 0 128 43 :=
  @Fills.splitC 18 11 11 11 20 21 0 0 65 63 43 (box_145.swap23) (box_235)

private theorem box_237 : Fills 18 23 22 85 0 84 91 :=
  @Fills.splitB 18 11 12 22 41 44 0 0 84 43 48 (box_236) (box_221)

private theorem box_238 : Fills 18 46 22 169 0 0 184 :=
  @Fills.splitB 18 23 23 22 84 85 0 0 0 93 91 (box_222) (box_237)

private theorem box_239 : Fills 4 5 5 2 4 9 3 :=
  check_sound (decodeTree 8 63 1228324565334884281192337540306360493818159807022766301204118108066669437362804296572852317726994129137596740692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_240 : Fills 9 5 5 2 4 19 12 :=
  @Fills.splitA 4 5 5 5 2 0 4 9 10 3 9 (box_239) (box_131.swap23)

private theorem box_241 : Fills 9 11 5 5 6 16 30 :=
  @Fills.splitB 9 5 6 5 2 3 4 2 16 12 18 (box_240) (box_59.swap23)

private theorem box_242 : Fills 18 11 5 11 0 28 66 :=
  @Fills.splitA 9 9 11 5 6 5 0 12 16 36 30 (box_95) (box_241)

private theorem box_243 : Fills 4 6 5 1 2 9 9 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967632021721838129482909020641069539869217666941619790744835396524439214210728946184685050642284537197518875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_244 : Fills 5 6 5 0 3 10 15 :=
  check_sound (decodeTree 8 63 616886987732490477209826765441870061775374883433926311077247559243041810393672989905184363233420671023534961980443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_245 : Fills 9 6 5 1 2 19 24 :=
  @Fills.splitA 4 5 6 5 1 0 2 9 10 9 15 (box_243) (box_244)

private theorem box_246 : Fills 9 12 5 4 3 16 45 :=
  @Fills.splitB 9 6 6 5 1 3 2 1 16 24 21 (box_245) (box_232.swap23)

private theorem box_247 : Fills 4 6 5 1 1 8 11 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321481059739885447591211473054047848432757444149938630739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_248 : Fills 5 6 5 0 2 10 16 :=
  check_sound (decodeTree 16 63 661218147457375525299173933071448851921808820990270635304891091467864846641149385558824377972489005407759110731083646767155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_249 : Fills 9 6 5 1 1 18 27 :=
  @Fills.splitA 4 5 6 5 1 0 1 8 10 11 16 (box_247) (box_248)

private theorem box_250 : Fills 9 12 5 3 4 16 48 :=
  @Fills.splitB 9 6 6 5 2 1 3 1 16 21 27 (box_97.swap23) (box_249)

private theorem box_251 : Fills 18 12 5 7 0 32 93 :=
  @Fills.splitA 9 9 12 5 4 3 0 16 16 45 48 (box_246) (box_250)

private theorem box_252 : Fills 18 23 5 18 0 21 159 :=
  @Fills.splitB 18 11 12 5 11 7 0 0 21 66 93 (box_242) (box_251)

private theorem box_253 : Fills 8 2 4 1 1 12 5 :=
  check_sound (decodeTree 8 63 55078354868847864092481958061748678240543327210438023113120980548642).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_254 : Fills 8 2 5 1 1 17 5 :=
  check_sound (decodeTree 8 63 17908650870873527107673561488307792977391727689382777270697273619480664735054618452785845293646760994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_255 : Fills 8 2 9 2 2 29 4 :=
  @Fills.splitC 8 2 4 5 1 1 1 1 12 17 4 (box_253) (box_254)

private theorem box_256 : Fills 5 2 9 1 3 17 3 :=
  check_sound (decodeTree 16 63 12846007482231309444798958241638892078041931886838000384716245014292582338714702369825515353941908974437683992923831299153343202518148512090054983748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_257 : Fills 10 2 9 2 2 34 6 :=
  @Fills.splitA 5 5 2 9 1 1 2 17 17 3 3 (box_256) (box_256)

private theorem box_258 : Fills 18 2 9 4 0 63 10 :=
  @Fills.splitA 8 10 2 9 2 2 0 29 34 4 6 (box_255) (box_257)

private theorem box_259 : Fills 9 2 5 1 2 14 6 :=
  check_sound (decodeTree 8 63 130407104529164420132426501760532822229497737198501500642277688239398480150504863253054244898).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_260 : Fills 9 2 10 2 2 37 5 :=
  @Fills.splitC 9 2 5 5 1 1 0 2 23 14 5 (box_28.swap23) (box_259)

private theorem box_261 : Fills 18 2 10 4 0 74 10 :=
  @Fills.splitA 9 9 2 10 2 2 0 37 37 5 5 (box_260) (box_260)

private theorem box_262 : Fills 18 2 19 8 0 137 6 :=
  @Fills.splitC 18 2 9 10 4 4 0 0 63 74 6 (box_258) (box_261)

private theorem box_263 : Fills 4 7 3 0 3 3 17 :=
  check_sound (decodeTree 16 63 788040170899314789390487153823442430169971114378473492570841613981868845745703410585025797535541148494415309616775219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_264 : Fills 5 7 3 1 2 7 11 :=
  check_sound (decodeTree 8 63 7791547797819098196096447200132690209822488857029008523594783785381592515343456751707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_265 : Fills 9 7 3 1 2 10 28 :=
  @Fills.splitA 4 5 7 3 0 1 2 3 7 17 11 (box_263) (box_264)

private theorem box_266 : Fills 4 3 6 0 3 10 5 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470461273236040138945601283092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_267 : Fills 4 7 6 1 6 9 11 :=
  @Fills.splitB 4 3 4 6 0 1 3 3 9 5 6 (box_266) (box_42.swap23)

private theorem box_268 : Fills 5 3 6 1 0 10 8 :=
  check_sound (decodeTree 8 63 29729732321230981705559051252939528342273152042862827760549953147843922362982428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_269 : Fills 5 4 6 1 5 10 7 :=
  check_sound (decodeTree 16 63 17079422295505973554437505544086552079256363160326641389412921207414853257133938063155187533186457980046714127348760026232330074232939817866976302683788212187330896518359792017897750580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_270 : Fills 5 7 6 2 5 9 15 :=
  @Fills.splitB 5 3 4 6 1 1 0 5 9 8 7 (box_268) (box_269)

private theorem box_271 : Fills 9 7 6 3 4 18 26 :=
  @Fills.splitA 4 5 7 6 1 2 4 9 9 11 15 (box_267) (box_270)

private theorem box_272 : Fills 9 7 9 4 6 28 25 :=
  @Fills.splitC 9 7 3 6 1 3 2 4 10 18 25 (box_265) (box_271)

private theorem box_273 : Fills 9 4 4 0 0 18 18 :=
  check_sound (decodeTree 16 63 1254673611126291954390619695346736970335776011284532079222293906488156605659575440825157211025157013310513512486837399523112363500640603699032993723081456983915604883172984201014786164555996758082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_274 : Fills 4 4 5 0 4 6 8 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211414778327068532090177671284614891015937681105940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_275 : Fills 5 4 5 1 3 7 9 :=
  check_sound (decodeTree 8 63 68185710210050804436220870550539255093651284474638706248150008934509841323515774660773719658516).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_276 : Fills 9 4 5 1 3 13 17 :=
  @Fills.splitA 4 5 4 5 0 1 3 6 7 8 9 (box_274) (box_275)

private theorem box_277 : Fills 9 4 9 1 3 31 17 :=
  @Fills.splitC 9 4 4 5 0 1 0 3 18 13 17 (box_273) (box_276)

private theorem box_278 : Fills 4 6 4 2 4 4 8 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911852419108884918172875873694871892274730414106694729384439192611645627288554596136672947749979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_279 : Fills 5 6 4 2 4 5 11 :=
  check_sound (decodeTree 16 63 14745655669703173253937309135751647601761301843664651961936037569945451883088461457359069874256438462625654518580814303686825404079706260227729296139228537544484847923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_280 : Fills 9 6 4 4 2 9 19 :=
  @Fills.splitA 4 5 6 4 2 2 2 4 5 8 11 (box_278) (box_279)

private theorem box_281 : Fills 9 6 9 6 5 26 17 :=
  @Fills.splitC 9 6 4 5 4 2 2 3 9 17 17 (box_280) (box_97.swap23)

private theorem box_282 : Fills 9 10 9 7 8 25 34 :=
  @Fills.splitB 9 4 6 9 1 6 3 5 25 17 17 (box_277) (box_281)

private theorem box_283 : Fills 9 17 9 11 14 21 59 :=
  @Fills.splitB 9 7 10 9 4 7 6 8 21 25 34 (box_272) (box_282)

private theorem box_284 : Fills 4 8 4 0 4 6 16 :=
  check_sound (decodeTree 16 63 57603670666750199628090029050003055795198045841360258102816887886466926961196733856070808904850411671533648364894928820792497354205940422680328944046102331099979843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_285 : Fills 5 8 4 2 2 8 14 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817552551798575952829854520473576491893375138146649027279555202084220613417273958538713960384845564497157025857045397417161749091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_286 : Fills 9 8 4 2 2 14 30 :=
  @Fills.splitA 4 5 8 4 0 2 2 6 8 16 14 (box_284) (box_285)

private theorem box_287 : Fills 9 8 9 5 5 30 27 :=
  @Fills.splitC 9 8 4 5 2 3 2 3 14 16 27 (box_286) (box_40.swap23)

private theorem box_288 : Fills 9 4 4 1 1 15 15 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817557840246365676824879226253108865904062730395631853335824550854808287178418470178406466955235454716261169004047024106601283106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_289 : Fills 9 5 4 2 2 14 15 :=
  @Fills.splitA 4 5 5 4 1 1 2 5 9 8 7 (box_36) (box_275.swap23)

private theorem box_290 : Fills 9 9 4 3 3 13 30 :=
  @Fills.splitB 9 4 5 4 1 2 1 2 13 15 15 (box_288) (box_289)

private theorem box_291 : Fills 4 4 5 1 4 7 5 :=
  check_sound (decodeTree 8 63 140394691458467564404209304189224917159521281162499056150573193330483623611036736863198980453882770452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_292 : Fills 9 4 5 3 2 16 10 :=
  @Fills.splitA 4 5 4 5 1 2 2 7 9 5 5 (box_291) (box_181.swap23)

private theorem box_293 : Fills 9 9 5 6 3 13 27 :=
  @Fills.splitB 9 4 5 5 3 3 2 1 13 10 17 (box_292) (box_73)

private theorem box_294 : Fills 9 9 9 9 6 26 24 :=
  @Fills.splitC 9 9 4 5 3 6 3 3 13 13 24 (box_290) (box_293)

private theorem box_295 : Fills 9 17 9 14 11 21 51 :=
  @Fills.splitB 9 8 9 9 5 9 5 6 21 27 24 (box_287) (box_294)

private theorem box_296 : Fills 18 17 9 25 0 42 110 :=
  @Fills.splitA 9 9 17 9 11 14 0 21 21 59 51 (box_283) (box_295)

private theorem box_297 : Fills 18 19 9 29 0 38 120 :=
  @Fills.splitB 18 2 17 9 4 25 0 0 38 10 110 (box_258) (box_296)

private theorem box_298 : Fills 9 4 4 1 1 14 16 :=
  check_sound (decodeTree 16 63 286475539679627936675647673207918833409004523218822121387789977094802968359477989047865333569191480159104738571734541093150706527917313684586360097352678846630415047198244061153781643620147266).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_299 : Fills 4 5 4 0 3 4 12 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259276416456141825751232064930496274451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_300 : Fills 5 5 4 1 2 10 7 :=
  check_sound (decodeTree 8 63 2353228163821878142096226998757456804869942786415550880551380828151468957836426245253275741554985687061177363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_301 : Fills 9 5 4 1 2 14 19 :=
  @Fills.splitA 4 5 5 4 0 1 2 4 10 12 7 (box_299) (box_300)

private theorem box_302 : Fills 9 9 4 2 3 13 35 :=
  @Fills.splitB 9 4 5 4 1 1 1 2 13 16 19 (box_298) (box_301)

private theorem box_303 : Fills 5 4 6 1 3 11 8 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685968961408032664342483523901342095817534079698023444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_304 : Fills 9 4 6 2 2 20 14 :=
  @Fills.splitA 4 5 4 6 1 1 2 9 11 6 8 (box_42.swap23) (box_303)

private theorem box_305 : Fills 9 9 6 3 5 19 34 :=
  @Fills.splitB 9 4 5 6 2 1 2 3 19 14 20 (box_304) (box_150.swap23)

private theorem box_306 : Fills 9 9 10 5 8 32 32 :=
  @Fills.splitC 9 9 4 6 2 3 3 5 13 19 32 (box_302) (box_305)

private theorem box_307 : Fills 4 4 5 0 2 8 8 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593751056203952236013814395412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_308 : Fills 5 4 5 1 1 12 7 :=
  check_sound (decodeTree 8 63 8976853977785801908296091778376281760254464936855821947876391083666143712701992173569623642098610298900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_309 : Fills 9 4 5 1 1 20 15 :=
  @Fills.splitA 4 5 4 5 0 1 1 8 12 8 7 (box_307) (box_308)

private theorem box_310 : Fills 9 9 5 4 2 17 30 :=
  @Fills.splitB 9 4 5 5 1 3 1 1 17 15 15 (box_309) (box_94.swap23)

private theorem box_311 : Fills 9 9 5 4 3 16 30 :=
  @Fills.splitB 9 4 5 5 1 3 2 1 16 14 16 (box_301.swap23) (box_73.swap23)

private theorem box_312 : Fills 9 9 10 8 5 33 26 :=
  @Fills.splitC 9 9 5 5 4 4 2 3 17 16 26 (box_310) (box_311)

private theorem box_313 : Fills 18 9 10 13 0 65 58 :=
  @Fills.splitA 9 9 9 10 5 8 0 32 33 32 26 (box_306) (box_312)

private theorem box_314 : Fills 3 5 5 1 3 5 6 :=
  check_sound (decodeTree 8 63 91567209087678743331669331556876235478657507412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_315 : Fills 8 5 5 1 3 15 17 :=
  @Fills.splitA 3 5 5 5 1 0 3 5 10 6 11 (box_314) (box_72)

private theorem box_316 : Fills 8 10 5 2 6 14 34 :=
  @Fills.splitB 8 5 5 5 1 1 3 3 14 17 17 (box_315) (box_315)

private theorem box_317 : Fills 8 5 2 2 0 4 17 :=
  check_sound (decodeTree 16 63 45638186500752808070815468579929483815350850307191988762226305858446402551891627020557941792861870693350938079695965349549342428172610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_318 : Fills 8 5 3 0 1 11 19 :=
  check_sound (decodeTree 16 63 2349118617158897784665237468093340839338481723672405069176478200103012361858994900302518353057969627444359218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_319 : Fills 8 5 5 2 1 15 17 :=
  @Fills.splitC 8 5 2 3 2 0 0 1 4 11 17 (box_317) (box_318)

private theorem box_320 : Fills 8 5 5 1 3 16 16 :=
  @Fills.splitA 3 5 5 5 1 0 3 6 10 5 11 (box_314.swap23) (box_72)

private theorem box_321 : Fills 8 10 5 3 4 14 33 :=
  @Fills.splitB 8 5 5 5 2 1 1 3 14 17 16 (box_319) (box_320)

private theorem box_322 : Fills 8 10 10 5 10 28 31 :=
  @Fills.splitC 8 10 5 5 2 3 6 4 14 14 31 (box_316) (box_321)

private theorem box_323 : Fills 10 5 2 0 0 10 25 :=
  check_sound (decodeTree 16 63 115189773888056363032730921646418109379127751661275301331237558648767355734078577707420834091753631802737909458621273954598003634387824743537762695365529564795060306).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_324 : Fills 10 5 3 0 1 13 25 :=
  check_sound (decodeTree 16 63 661218108055369182120774548424932876637960226568056916526857680065036303288417376853549866895807783091157782430288492580946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_325 : Fills 10 5 5 0 1 23 25 :=
  @Fills.splitC 10 5 2 3 0 0 0 1 10 13 25 (box_323) (box_324)

private theorem box_326 : Fills 5 5 5 5 1 9 2 :=
  check_sound (decodeTree 8 63 9645469073015683039324490266455632180829061753444226021692039064600926019533688009577504385411881301428419539604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_327 : Fills 10 5 5 5 1 18 12 :=
  @Fills.splitA 5 5 5 5 0 5 1 9 9 10 2 (box_131) (box_326)

private theorem box_328 : Fills 10 10 5 5 2 18 37 :=
  @Fills.splitB 10 5 5 5 0 5 1 1 18 25 12 (box_325) (box_327)

private theorem box_329 : Fills 10 5 5 0 3 22 22 :=
  @Fills.splitA 5 5 5 5 0 0 3 10 12 12 10 (box_69.swap23) (box_69)

private theorem box_330 : Fills 5 5 5 0 5 8 12 :=
  check_sound (decodeTree 8 63 662672402868280471094460340988876112746193453262643374315895739861159019697710156422189423313975310668747752491480097904146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_331 : Fills 5 5 5 5 0 9 3 :=
  check_sound (decodeTree 8 63 9645501181996306900325903477479910151765551970212252586860355934404142212341313913005968078595633395093085987028).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_332 : Fills 10 5 5 5 0 17 15 :=
  @Fills.splitA 5 5 5 5 0 5 0 8 9 12 3 (box_330) (box_331)

private theorem box_333 : Fills 10 10 5 5 3 17 37 :=
  @Fills.splitB 10 5 5 5 0 5 3 0 17 22 15 (box_329) (box_332)

private theorem box_334 : Fills 10 10 10 10 5 35 32 :=
  @Fills.splitC 10 10 5 5 5 5 2 3 18 17 32 (box_328) (box_333)

private theorem box_335 : Fills 18 10 10 15 0 63 63 :=
  @Fills.splitA 8 10 10 10 5 10 0 28 35 31 32 (box_322) (box_334)

private theorem box_336 : Fills 18 19 10 28 0 50 121 :=
  @Fills.splitB 18 9 10 10 13 15 0 0 50 58 63 (box_313) (box_335)

private theorem box_337 : Fills 18 19 19 57 0 88 92 :=
  @Fills.splitC 18 19 9 10 29 28 0 0 38 50 92 (box_297) (box_336)

private theorem box_338 : Fills 18 21 19 65 0 80 98 :=
  @Fills.splitB 18 2 19 19 8 57 0 0 80 6 92 (box_262) (box_337)

private theorem box_339 : Fills 18 23 19 73 0 72 104 :=
  @Fills.splitB 18 2 21 19 8 65 0 0 72 6 98 (box_262) (box_338)

private theorem box_340 : Fills 18 23 24 91 0 93 86 :=
  @Fills.splitC 18 23 5 19 18 73 0 0 21 72 86 (box_252) (box_339)

private theorem box_341 : Fills 9 11 6 4 5 20 39 :=
  @Fills.splitB 9 5 6 6 1 3 2 3 20 20 19 (box_87.swap23) (box_171.swap23)

private theorem box_342 : Fills 9 11 6 6 6 16 37 :=
  @Fills.splitB 9 5 6 6 3 3 3 3 16 16 21 (box_112.swap23) (box_171)

private theorem box_343 : Fills 9 11 12 10 11 36 33 :=
  @Fills.splitC 9 11 6 6 4 6 5 6 20 16 33 (box_341) (box_342)

private theorem box_344 : Fills 9 11 12 11 10 36 31 :=
  @Fills.splitC 9 11 6 6 6 5 4 6 18 18 31 (box_233) (box_103)

private theorem box_345 : Fills 18 11 12 21 0 72 64 :=
  @Fills.splitA 9 9 11 12 10 11 0 36 36 33 31 (box_343) (box_344)

private theorem box_346 : Fills 4 6 6 2 2 10 8 :=
  check_sound (decodeTree 8 63 27444927602537697453897728709956024441068262491385062503469637225885445633393742994027911823892049842738566304329040551156435199576100255341225396268814940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_347 : Fills 5 6 2 1 1 3 13 :=
  check_sound (decodeTree 16 63 2046487061028965823153022246484674269853571847444017329641184476919078341672649147080572979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_348 : Fills 5 6 6 1 3 12 13 :=
  @Fills.splitC 5 6 2 4 1 0 1 2 3 9 13 (box_347) (box_44)

private theorem box_349 : Fills 9 6 6 3 1 22 21 :=
  @Fills.splitA 4 5 6 6 2 1 1 10 12 8 13 (box_346) (box_348)

private theorem box_350 : Fills 9 12 6 6 4 19 39 :=
  @Fills.splitB 9 6 6 6 3 3 1 3 19 21 18 (box_349) (box_192)

private theorem box_351 : Fills 9 12 6 6 8 16 39 :=
  @Fills.splitB 9 6 6 6 3 3 3 5 16 21 18 (box_171) (box_62.swap23)

private theorem box_352 : Fills 9 12 12 12 12 35 33 :=
  @Fills.splitC 9 12 6 6 6 6 4 8 19 16 33 (box_350) (box_351)

private theorem box_353 : Fills 18 12 12 24 0 69 67 :=
  @Fills.splitA 9 9 12 12 12 12 0 34 35 34 33 (box_196) (box_352)

private theorem box_354 : Fills 18 23 12 45 0 48 131 :=
  @Fills.splitB 18 11 12 12 21 24 0 0 48 64 67 (box_345) (box_353)

private theorem box_355 : Fills 5 5 6 2 1 14 8 :=
  check_sound (decodeTree 16 63 361573069807902687864690009949414498069520823844217184958457067446192837577536952011836628577520303802553669402166275953458176380896645216418369789431280261849227615063914056409481287407937930930410393935855575041954086964).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_356 : Fills 9 5 6 3 0 23 17 :=
  @Fills.splitA 4 5 5 6 1 2 0 9 14 9 8 (box_243.swap23) (box_355)

private theorem box_357 : Fills 5 6 6 3 3 13 7 :=
  check_sound (decodeTree 8 63 3606312043665413463673873096738868723641008887434462373252532655826591418596925485725410670513361270508356051289495800458213846551376801640447755954989782849679516).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_358 : Fills 9 6 6 3 3 23 17 :=
  @Fills.splitA 4 5 6 6 0 3 3 10 13 10 7 (box_191) (box_357)

private theorem box_359 : Fills 9 11 6 6 3 20 34 :=
  @Fills.splitB 9 5 6 6 3 3 0 3 20 17 17 (box_356) (box_358)

private theorem box_360 : Fills 9 11 6 7 7 15 33 :=
  @Fills.splitB 9 5 6 6 4 3 2 5 15 15 18 (box_55.swap23) (box_62.swap23)

private theorem box_361 : Fills 9 11 12 13 10 35 27 :=
  @Fills.splitC 9 11 6 6 6 7 3 7 20 15 27 (box_359) (box_360)

private theorem box_362 : Fills 18 11 12 23 0 68 61 :=
  @Fills.splitA 9 9 11 12 13 10 0 35 33 27 34 (box_361) (box_188)

private theorem box_363 : Fills 4 6 6 1 4 9 10 :=
  check_sound (decodeTree 8 63 215153520447883984573119909837339879635376967306975518186734617705872149000920358707464579246036743501535229907552587592211907516881126227570410252149568532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_364 : Fills 5 6 3 0 2 6 15 :=
  check_sound (decodeTree 16 63 2582959123860366226463008688408789366216361884333133267904399681181232769625345513477848450108871666731227313075607109683).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_365 : Fills 5 6 3 0 3 5 15 :=
  check_sound (decodeTree 8 63 7251475095451413570728317718667860381971139797658857624948623816138370404883).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_366 : Fills 5 6 6 0 5 11 15 :=
  @Fills.splitC 5 6 3 3 0 0 2 3 6 5 15 (box_364) (box_365)

private theorem box_367 : Fills 9 6 6 1 4 20 25 :=
  @Fills.splitA 4 5 6 6 1 0 4 9 11 10 15 (box_363) (box_366)

private theorem box_368 : Fills 9 12 6 4 9 17 44 :=
  @Fills.splitB 9 6 6 6 1 3 4 5 17 25 19 (box_367) (box_62)

private theorem box_369 : Fills 9 12 12 10 15 33 38 :=
  @Fills.splitC 9 12 6 6 4 6 9 6 17 16 38 (box_368) (box_172)

private theorem box_370 : Fills 4 6 6 2 5 8 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263344150859769168183342783337992918649013302256067134498031181027430298244993628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_371 : Fills 9 6 6 4 3 19 18 :=
  @Fills.splitA 4 5 6 6 2 2 3 8 11 8 10 (box_370) (box_165)

private theorem box_372 : Fills 9 12 6 8 6 15 36 :=
  @Fills.splitB 9 6 6 6 4 4 3 3 15 18 18 (box_371) (box_371)

private theorem box_373 : Fills 5 6 6 3 2 12 9 :=
  check_sound (decodeTree 8 63 3606312043665413463673873096738868723641008887434462373546673853327309746229827212253529412623707016148783647625560974103349286934726936506203848230427420644991132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_374 : Fills 9 6 6 4 1 21 19 :=
  @Fills.splitA 4 5 6 6 1 3 1 9 12 10 9 (box_363) (box_373)

private theorem box_375 : Fills 9 12 6 7 4 18 37 :=
  @Fills.splitB 9 6 6 6 4 3 1 3 18 19 18 (box_374) (box_192)

private theorem box_376 : Fills 9 12 12 15 10 33 29 :=
  @Fills.splitC 9 12 6 6 8 7 6 4 15 18 29 (box_372) (box_375)

private theorem box_377 : Fills 18 12 12 25 0 66 67 :=
  @Fills.splitA 9 9 12 12 10 15 0 33 33 38 29 (box_369) (box_376)

private theorem box_378 : Fills 18 23 12 48 0 43 128 :=
  @Fills.splitB 18 11 12 12 23 25 0 0 43 61 67 (box_362) (box_377)

private theorem box_379 : Fills 18 23 24 93 0 91 83 :=
  @Fills.splitC 18 23 12 12 45 48 0 0 48 43 83 (box_354) (box_378)

private theorem box_380 : Fills 18 46 24 184 0 0 169 :=
  @Fills.splitB 18 23 23 24 91 93 0 0 0 86 83 (box_340) (box_379)

private theorem box_381 : Fills 18 46 46 353 0 0 0 :=
  @Fills.splitC 18 46 22 24 169 184 0 0 0 0 0 (box_238) (box_380)

private theorem box_382 : Fills 8 6 2 0 1 7 23 :=
  check_sound (decodeTree 16 63 727060540579609714239149688326710162698912907303012296616506607495147886942296547962388400512444441994225550425204516265163671199170626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_383 : Fills 8 6 2 1 1 6 19 :=
  check_sound (decodeTree 16 63 12846007482415971699544377891337843177756636809772393959499398121911518634254274160953321465905996579368275260401872299963501703931270538784619049026).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_384 : Fills 8 12 2 1 2 6 42 :=
  @Fills.splitB 8 6 6 2 0 1 1 1 6 23 19 (box_382) (box_383)

private theorem box_385 : Fills 10 6 2 1 0 8 28 :=
  check_sound (decodeTree 16 63 186073764049676343972040993985116726648051212668723644298679390669781389832884551961619314310978316465178072522372512118313379911859777602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_386 : Fills 10 6 2 1 1 8 23 :=
  check_sound (decodeTree 16 63 14742282363051369638746586582969942297186491153544154371184165489915186650928892449149622232528911246422922846998041069240388918042654279998805738931382723122774753362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_387 : Fills 10 12 2 2 1 7 51 :=
  @Fills.splitB 10 6 6 2 1 1 0 1 7 28 23 (box_385) (box_386)

private theorem box_388 : Fills 18 12 2 3 0 13 93 :=
  @Fills.splitA 8 10 12 2 1 2 0 6 7 42 51 (box_384) (box_387)

private theorem box_389 : Fills 9 6 2 1 1 7 21 :=
  check_sound (decodeTree 16 63 186073763359047367290537962166671539128289426782200190232102582365610576903202575298470714074725830172639807032596139899760981750266409026).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_390 : Fills 9 7 2 1 1 7 26 :=
  check_sound (decodeTree 16 63 4806257730638742730041364125914107608061837299691065295338180596071364786070118725821134352018860772744757979812622225019162978585050836956716921591479379903674065434878555023241019277254866721456194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_391 : Fills 9 13 2 2 2 6 47 :=
  @Fills.splitB 9 6 7 2 1 1 1 1 6 21 26 (box_389) (box_390)

private theorem box_392 : Fills 18 13 2 4 0 12 94 :=
  @Fills.splitA 9 9 13 2 2 2 0 6 6 47 47 (box_391) (box_391)

private theorem box_393 : Fills 18 25 2 7 0 9 187 :=
  @Fills.splitB 18 12 13 2 3 4 0 0 9 93 94 (box_388) (box_392)

private theorem box_394 : Fills 18 12 11 21 0 63 73 :=
  @Fills.splitA 9 9 12 11 10 11 0 32 31 37 36 (box_214) (box_344.swap23)

private theorem box_395 : Fills 6 6 6 3 3 14 11 :=
  check_sound (decodeTree 8 63 45549591497555050559508725803187855502623408005354601888591240489787254087748900506907272268289715393123506248329844730758458896143068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_396 : Fills 6 6 6 0 3 17 16 :=
  check_sound (decodeTree 16 63 4563763618704842851629616019002552357655123453306010823181552748420588484283959831204314701352301104281893853134807170428866363687300207581813779346632319960026024990833039710865909240378695732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_397 : Fills 6 12 6 3 6 14 27 :=
  @Fills.splitB 6 6 6 6 3 0 3 3 14 11 16 (box_395) (box_396)

private theorem box_398 : Fills 6 6 6 3 3 13 12 :=
  check_sound (decodeTree 16 63 92559991866763078442026922647710093473478516574603583657037705580631917269751967153114945882875178645218505986560961418161824074988608663053278788394507355754027242014364728712223333554252181371593455073745368111640045031460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_399 : Fills 6 12 6 6 6 10 24 :=
  @Fills.splitB 6 6 6 6 3 3 3 3 10 12 12 (box_398) (box_398)

private theorem box_400 : Fills 6 12 12 9 12 24 21 :=
  @Fills.splitC 6 12 6 6 3 6 6 6 14 10 21 (box_397) (box_399)

private theorem box_401 : Fills 6 6 2 0 1 6 15 :=
  check_sound (decodeTree 16 63 29650045530879536945188237349413969958261960678798682485755481606626546800984115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_402 : Fills 6 6 4 3 1 8 12 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324535466041745393690922210403606380638733664250875356483047293359554030051556014730601213901083761700665897555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_403 : Fills 6 6 6 3 2 14 12 :=
  @Fills.splitC 6 6 2 4 0 3 1 1 6 8 12 (box_401) (box_402)

private theorem box_404 : Fills 6 6 6 0 5 14 17 :=
  check_sound (decodeTree 16 63 1168271273922912812644047084219960782575747316450847538193195474439915998936104525529920396140815380496043113067233873979531527379925257086914563669939943235783396402098629847529253619513818685491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_405 : Fills 12 6 6 3 2 28 29 :=
  @Fills.splitA 6 6 6 6 3 0 2 14 14 12 17 (box_403) (box_404)

private theorem box_406 : Fills 12 12 6 6 4 25 58 :=
  @Fills.splitB 12 6 6 6 3 3 2 2 25 29 29 (box_405) (box_405)

private theorem box_407 : Fills 6 6 6 0 5 13 18 :=
  check_sound (decodeTree 16 63 1168271343540227657607775362668707679413051546634125652464491469600558085482070232958734143540176477697192281810021247347920245269289773590911938430190397168475338736032158425717039985132895150132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_408 : Fills 12 6 6 3 2 27 30 :=
  @Fills.splitA 6 6 6 6 3 0 2 14 13 12 18 (box_403) (box_407)

private theorem box_409 : Fills 3 6 6 0 6 4 11 :=
  check_sound (decodeTree 8 63 140394691458467564404205606065240069938888107120591149621802836633813852747584487967089721656811529756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_410 : Fills 3 6 6 0 6 9 6 :=
  check_sound (decodeTree 8 63 29715159312236520773658982123014675716441724727985476871421303896768024958325788).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_411 : Fills 6 6 6 0 6 13 17 :=
  @Fills.splitA 3 3 6 6 0 0 6 4 9 11 6 (box_409) (box_410)

private theorem box_412 : Fills 12 6 6 3 3 27 28 :=
  @Fills.splitA 6 6 6 6 3 0 3 14 13 11 17 (box_395) (box_411)

private theorem box_413 : Fills 12 12 6 6 5 24 58 :=
  @Fills.splitB 12 6 6 6 3 3 2 3 24 30 28 (box_408) (box_412)

private theorem box_414 : Fills 12 12 12 12 9 49 52 :=
  @Fills.splitC 12 12 6 6 6 6 4 5 25 24 52 (box_406) (box_413)

private theorem box_415 : Fills 18 12 12 21 0 73 73 :=
  @Fills.splitA 6 12 12 12 9 12 0 24 49 21 52 (box_400) (box_414)

private theorem box_416 : Fills 18 12 23 42 0 136 52 :=
  @Fills.splitC 18 12 11 12 21 21 0 0 63 73 52 (box_394) (box_415)

private theorem box_417 : Fills 9 6 10 5 3 33 20 :=
  @Fills.splitC 9 6 5 5 1 4 2 1 19 14 20 (box_245) (box_190.swap23)

private theorem box_418 : Fills 4 7 5 1 6 6 12 :=
  check_sound (decodeTree 8 63 215154238621343836790658369958657938921609903232799901134562394080602585510401343557895755467458037629627336181456922718103993572447759797914978953468724827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_419 : Fills 5 2 5 2 0 10 2 :=
  check_sound (decodeTree 8 63 801519171758706714851979709186077836364415833626083155988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_420 : Fills 5 7 5 2 5 10 10 :=
  @Fills.splitB 5 2 5 5 2 0 0 5 10 2 8 (box_419) (box_330.swap23)

private theorem box_421 : Fills 9 7 5 3 4 16 22 :=
  @Fills.splitA 4 5 7 5 1 2 4 6 10 12 10 (box_418) (box_420)

private theorem box_422 : Fills 9 7 10 6 8 32 19 :=
  @Fills.splitC 9 7 5 5 3 3 4 4 16 16 19 (box_421) (box_421)

private theorem box_423 : Fills 9 13 10 11 11 27 39 :=
  @Fills.splitB 9 6 7 10 5 6 3 8 27 20 19 (box_417) (box_422)

private theorem box_424 : Fills 18 13 10 22 0 54 78 :=
  @Fills.splitA 9 9 13 10 11 11 0 27 27 39 39 (box_423) (box_423)

private theorem box_425 : Fills 5 3 6 0 3 13 6 :=
  check_sound (decodeTree 8 63 4080055391858125927111074572949585115582803009728020066735661626460234648724639512061888028).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_426 : Fills 5 4 6 3 1 10 6 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870683350691215488200706240789931268134624268886234177684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_427 : Fills 5 7 6 3 4 10 12 :=
  @Fills.splitB 5 3 4 6 0 3 3 1 10 6 6 (box_425) (box_426)

private theorem box_428 : Fills 9 7 6 4 3 19 23 :=
  @Fills.splitA 4 5 7 6 1 3 3 9 10 11 12 (box_267) (box_427)

private theorem box_429 : Fills 9 13 6 7 6 16 43 :=
  @Fills.splitB 9 6 7 6 3 4 3 3 16 20 23 (box_102) (box_428)

private theorem box_430 : Fills 4 4 7 0 2 12 8 :=
  check_sound (decodeTree 8 63 36803503149133051262612678307926171341883945722070020699668467230460056631870813979211982592150252762321436).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_431 : Fills 5 4 7 2 0 14 8 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725145949267712534753263511836342059325251430343049298076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_432 : Fills 9 4 7 2 0 26 16 :=
  @Fills.splitA 4 5 4 7 0 2 0 12 14 8 8 (box_430) (box_431)

private theorem box_433 : Fills 9 3 7 1 0 27 13 :=
  check_sound (decodeTree 8 63 820745546249311923102161653513704861204447229273011650002880381480714076199211761227882378073056826805422144520696151533862120394712801744341162667090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_434 : Fills 4 6 4 1 6 4 9 :=
  check_sound (decodeTree 8 63 662992972196502950005513368571663137642603447526078334362496339966421833017298936433958925033803264384870359222396507530323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_435 : Fills 4 6 7 1 9 9 9 :=
  @Fills.splitC 4 6 3 4 0 1 3 6 5 4 9 (box_266.swap23) (box_434)

private theorem box_436 : Fills 5 6 3 1 3 7 7 :=
  check_sound (decodeTree 8 63 402536054193269610885654829508891934516839213151146352387611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_437 : Fills 5 6 4 1 5 9 7 :=
  check_sound (decodeTree 8 63 321997912511193472145359780100708272776246265499045543603956338074484561814303762641810555439837717740544745785611291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_438 : Fills 5 6 7 2 8 16 6 :=
  @Fills.splitC 5 6 3 4 1 1 3 5 7 9 6 (box_436) (box_437)

private theorem box_439 : Fills 9 6 7 3 7 25 15 :=
  @Fills.splitA 4 5 6 7 1 2 7 9 16 9 6 (box_435) (box_438)

private theorem box_440 : Fills 9 9 7 4 7 24 28 :=
  @Fills.splitB 9 3 6 7 1 3 0 7 24 13 15 (box_433) (box_439)

private theorem box_441 : Fills 9 13 7 6 7 22 44 :=
  @Fills.splitB 9 4 9 7 2 4 0 7 22 16 28 (box_432) (box_440)

private theorem box_442 : Fills 9 13 13 13 13 38 37 :=
  @Fills.splitC 9 13 6 7 7 6 6 7 16 22 37 (box_429) (box_441)

private theorem box_443 : Fills 18 13 13 26 0 76 74 :=
  @Fills.splitA 9 9 13 13 13 13 0 38 38 37 37 (box_442) (box_442)

private theorem box_444 : Fills 18 13 23 48 0 130 52 :=
  @Fills.splitC 18 13 10 13 22 26 0 0 54 76 52 (box_424) (box_443)

private theorem box_445 : Fills 18 25 23 90 0 88 104 :=
  @Fills.splitB 18 12 13 23 42 48 0 0 88 52 52 (box_416) (box_444)

private theorem box_446 : Fills 18 25 25 97 0 97 97 :=
  @Fills.splitC 18 25 2 23 7 90 0 0 9 88 97 (box_393) (box_445)

private theorem box_447 : Fills 18 50 25 194 0 0 194 :=
  @Fills.splitB 18 25 25 25 97 97 0 0 0 97 97 (box_446) (box_446)

private theorem box_448 : Fills 18 50 50 388 0 0 0 :=
  @Fills.splitC 18 50 25 25 194 194 0 0 0 0 0 (box_447) (box_447)

private theorem box_449 : Fills 4 5 7 2 2 11 7 :=
  check_sound (decodeTree 8 63 2529117478460151424188297360792487798899021114264234917493095010126298818060009393485742204154382443846705927288074908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_450 : Fills 5 5 7 1 3 15 10 :=
  check_sound (decodeTree 16 63 328839129470852143792936102607668998818075453038556853924658219359799508819759948335075102703447488423560455906576047534279825211720293210689238525668647743223336858465418762688756298140601404197075524232937763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_451 : Fills 9 5 7 3 1 26 17 :=
  @Fills.splitA 4 5 5 7 2 1 1 11 15 7 10 (box_449) (box_450)

private theorem box_452 : Fills 4 6 4 0 3 6 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789600230756916723147178918419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_453 : Fills 4 6 7 0 6 10 12 :=
  @Fills.splitC 4 6 3 4 0 0 3 3 4 6 12 (box_169) (box_452)

private theorem box_454 : Fills 5 6 3 1 3 6 9 :=
  check_sound (decodeTree 8 63 498315498741786039776707305425167513504817459016650258066156625038585325241855308801043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_455 : Fills 5 6 4 1 1 11 9 :=
  check_sound (decodeTree 8 63 22127528057853523148688115418655977642686384975243058407070691206193172374979065475819091372284330473841728807850694355228123163).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_456 : Fills 5 6 7 2 4 17 8 :=
  @Fills.splitC 5 6 3 4 1 1 3 1 6 11 8 (box_454) (box_455)

private theorem box_457 : Fills 9 6 7 2 4 27 20 :=
  @Fills.splitA 4 5 6 7 0 2 4 10 17 12 8 (box_453) (box_456)

private theorem box_458 : Fills 9 11 7 5 5 24 37 :=
  @Fills.splitB 9 5 6 7 3 2 1 4 24 17 20 (box_451) (box_457)

private theorem box_459 : Fills 9 11 13 10 11 42 32 :=
  @Fills.splitC 9 11 6 7 5 5 6 5 18 24 32 (box_103) (box_458)

private theorem box_460 : Fills 9 11 6 7 5 15 36 :=
  @Fills.splitB 9 5 6 6 4 3 2 3 15 15 21 (box_55.swap23) (box_171)

private theorem box_461 : Fills 4 6 7 0 5 13 10 :=
  check_sound (decodeTree 8 63 11943419611520010968249146575564255940583469075652386257192838842477616066025869517167994117658629231889778744164071594665109424006696130076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_462 : Fills 5 6 4 1 1 9 12 :=
  check_sound (decodeTree 8 63 1228324556393407715398253626573397382551198637028174730685955493405678324397378418805211803159147440476613333011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_463 : Fills 5 6 7 1 4 15 12 :=
  @Fills.splitC 5 6 3 4 0 1 3 1 6 9 12 (box_425.swap23) (box_462)

private theorem box_464 : Fills 9 6 7 1 4 28 22 :=
  @Fills.splitA 4 5 6 7 0 1 4 13 15 10 12 (box_461) (box_463)

private theorem box_465 : Fills 9 11 7 4 5 25 39 :=
  @Fills.splitB 9 5 6 7 3 1 1 4 25 17 22 (box_451) (box_464)

private theorem box_466 : Fills 9 11 13 11 10 40 32 :=
  @Fills.splitC 9 11 6 7 7 4 5 5 15 25 32 (box_460) (box_465)

private theorem box_467 : Fills 18 11 13 21 0 82 64 :=
  @Fills.splitA 9 9 11 13 10 11 0 42 40 32 32 (box_459) (box_466)

private theorem box_468 : Fills 18 11 24 41 0 146 44 :=
  @Fills.splitC 18 11 11 13 20 21 0 0 64 82 44 (box_145) (box_467)

private theorem box_469 : Fills 5 3 6 0 2 13 7 :=
  check_sound (decodeTree 8 63 432413919125570836854358842205681593927872598914139762633617076662284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_470 : Fills 5 4 6 2 3 11 6 :=
  check_sound (decodeTree 8 63 8976853977785801908296091778376281760254464936855816335698685827793485770063521173527979928500625298524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_471 : Fills 5 7 6 2 5 11 13 :=
  @Fills.splitB 5 3 4 6 0 2 2 3 11 7 6 (box_469) (box_470)

private theorem box_472 : Fills 9 7 6 3 4 20 24 :=
  @Fills.splitA 4 5 7 6 1 2 4 9 11 11 13 (box_267) (box_471)

private theorem box_473 : Fills 4 7 6 1 5 7 14 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583694963175918991131947040607786643562860678217320139107109183266878816485177298947085529739177656355974570602050527416703924006970907).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_474 : Fills 5 3 6 1 3 15 3 :=
  check_sound (decodeTree 8 63 260107842296684794930777598159326322008177070269885311411247707701363268804656644867310612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_475 : Fills 5 4 6 1 1 15 7 :=
  check_sound (decodeTree 16 63 14745656555048535047926265942869796390042612259045653571068341364977603419546927561385886581577569059517987147548982128962335466274729984081621797906221466628026597428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_476 : Fills 5 7 6 2 4 14 10 :=
  @Fills.splitB 5 3 4 6 1 1 3 1 14 3 7 (box_474) (box_475)

private theorem box_477 : Fills 9 7 6 3 3 21 24 :=
  @Fills.splitA 4 5 7 6 1 2 3 7 14 14 10 (box_473) (box_476)

private theorem box_478 : Fills 9 7 12 6 7 41 21 :=
  @Fills.splitC 9 7 6 6 3 3 4 3 20 21 21 (box_472) (box_477)

private theorem box_479 : Fills 9 7 12 7 6 40 20 :=
  @Fills.splitC 9 7 6 6 4 3 3 3 19 21 20 (box_428) (box_477)

private theorem box_480 : Fills 9 14 12 13 13 34 41 :=
  @Fills.splitB 9 7 7 12 6 7 7 6 34 21 20 (box_478) (box_479)

private theorem box_481 : Fills 4 7 4 1 4 5 12 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590484387002806029991503556157802620967810526481750836315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_482 : Fills 4 7 8 2 8 10 11 :=
  @Fills.splitC 4 7 4 4 1 1 4 4 5 5 11 (box_481) (box_481)

private theorem box_483 : Fills 5 7 4 0 2 10 15 :=
  check_sound (decodeTree 8 63 721517247783684879722349236319298178877157655661441300428725146275913484283308041639349825729993986716363198649371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_484 : Fills 5 7 4 1 7 5 14 :=
  check_sound (decodeTree 16 63 286475284733697338702759986821081178556074982849852366654661935047478535275112575252332249869427760456508948579123774727037900752040996404409707786906677063557476385921040844779127869001965619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_485 : Fills 5 7 8 1 9 15 14 :=
  @Fills.splitC 5 7 4 4 0 1 2 7 10 5 14 (box_483) (box_484)

private theorem box_486 : Fills 9 7 8 3 7 25 25 :=
  @Fills.splitA 4 5 7 8 2 1 7 10 15 11 14 (box_482) (box_485)

private theorem box_487 : Fills 9 7 12 5 7 41 23 :=
  @Fills.splitC 9 7 4 8 2 3 0 7 16 25 23 (box_432.swap23) (box_486)

private theorem box_488 : Fills 9 7 12 8 6 38 19 :=
  @Fills.splitC 9 7 6 6 4 4 3 3 19 19 19 (box_428) (box_428)

private theorem box_489 : Fills 9 14 12 13 13 33 42 :=
  @Fills.splitB 9 7 7 12 5 8 7 6 33 23 19 (box_487) (box_488)

private theorem box_490 : Fills 18 14 12 26 0 67 83 :=
  @Fills.splitA 9 9 14 12 13 13 0 34 33 41 42 (box_480) (box_489)

private theorem box_491 : Fills 8 6 6 2 3 20 18 :=
  @Fills.splitA 4 4 6 6 1 1 3 10 10 9 9 (box_363.swap23) (box_363.swap23)

private theorem box_492 : Fills 4 6 6 3 3 9 6 :=
  check_sound (decodeTree 8 63 7180793453553305620360307201696720937716384766746991867132394727460799152037726926874302987913664751856878626201516591821425025213432617119228323257068542603860).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_493 : Fills 8 6 6 3 3 18 17 :=
  @Fills.splitA 4 4 6 6 3 0 3 9 9 6 11 (box_492) (box_100)

private theorem box_494 : Fills 8 6 12 5 6 38 15 :=
  @Fills.splitC 8 6 6 6 2 3 3 3 20 18 15 (box_491) (box_493)

private theorem box_495 : Fills 4 4 6 0 2 13 6 :=
  check_sound (decodeTree 8 63 140360047035844129543070617614382904551189877195942086478701679039510187238502043921492604165280088596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_496 : Fills 8 4 6 0 2 23 14 :=
  @Fills.splitA 4 4 4 6 0 0 2 13 10 6 8 (box_495) (box_41.swap23)

private theorem box_497 : Fills 4 4 6 1 2 10 6 :=
  check_sound (decodeTree 8 63 140394222828418925540966264274196357859992970284673943908700707957456354144553423636103466364130927188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_498 : Fills 8 4 6 1 2 22 12 :=
  @Fills.splitA 4 4 4 6 0 1 2 12 10 6 6 (box_452.swap23) (box_497)

private theorem box_499 : Fills 8 8 6 1 4 22 26 :=
  @Fills.splitB 8 4 4 6 0 1 2 2 22 14 12 (box_496) (box_498)

private theorem box_500 : Fills 8 4 6 2 2 18 12 :=
  @Fills.splitA 4 4 4 6 1 1 2 9 9 6 6 (box_42.swap23) (box_42.swap23)

private theorem box_501 : Fills 4 4 6 2 3 9 4 :=
  check_sound (decodeTree 8 63 84571212626027426988003896686943408216688548269960945497012964206504084772873248482883624690497083969783456100331761026140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_502 : Fills 8 4 6 3 2 17 10 :=
  @Fills.splitA 4 4 4 6 2 1 2 9 8 4 6 (box_501) (box_161.swap23)

private theorem box_503 : Fills 8 8 6 5 4 15 22 :=
  @Fills.splitB 8 4 4 6 2 3 2 2 15 12 10 (box_500) (box_502)

private theorem box_504 : Fills 8 8 12 6 8 37 21 :=
  @Fills.splitC 8 8 6 6 1 5 4 4 22 15 21 (box_499) (box_503)

private theorem box_505 : Fills 8 14 12 11 14 32 36 :=
  @Fills.splitB 8 6 8 12 5 6 6 8 32 15 21 (box_494) (box_504)

private theorem box_506 : Fills 5 6 6 3 3 10 10 :=
  check_sound (decodeTree 8 63 215155056575272525751512401138801670982444040367016714892078199054656676617955852747876637186527401397077852924845855210138897228245972560656806222255177948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_507 : Fills 5 6 6 0 6 10 15 :=
  check_sound (decodeTree 8 63 13757045986995176345090242724220076093594633185391740349762324221649356587838370258855911930443456515217032048377440310754916586450659200001276134474010711580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_508 : Fills 10 6 6 3 3 20 25 :=
  @Fills.splitA 5 5 6 6 3 0 3 10 10 10 15 (box_506) (box_507)

private theorem box_509 : Fills 4 6 3 0 0 6 12 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753374784454159456718960498878266246012758663979035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_510 : Fills 4 6 6 0 3 10 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 0 4 6 12 (box_169) (box_509)

private theorem box_511 : Fills 6 6 2 1 0 5 15 :=
  check_sound (decodeTree 16 63 29643260838150787949362637487011117151161183140634680108956294638813583141044275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_512 : Fills 6 6 4 2 0 10 14 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578089984409759951317244087992472720593545163272399420976972549957124530247081332079770551703924827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_513 : Fills 6 6 6 3 0 15 13 :=
  @Fills.splitC 6 6 2 4 1 2 0 0 5 10 13 (box_511) (box_512)

private theorem box_514 : Fills 10 6 6 3 0 25 25 :=
  @Fills.splitA 4 6 6 6 0 3 0 10 15 12 13 (box_510) (box_513)

private theorem box_515 : Fills 10 6 12 6 3 45 22 :=
  @Fills.splitC 10 6 6 6 3 3 3 0 20 25 22 (box_508) (box_514)

private theorem box_516 : Fills 10 8 6 4 2 24 30 :=
  @Fills.splitA 5 5 8 6 2 2 2 12 12 15 15 (box_46.swap23) (box_46.swap23)

private theorem box_517 : Fills 5 4 6 0 4 13 8 :=
  check_sound (decodeTree 16 63 4563694001381471871451704270926814970583964690839062698052120555322896338805744799175220384137468826587171056594482622663148818960975275003294515014394583495717905437590198566400351791898755124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_518 : Fills 5 8 6 2 8 11 13 :=
  @Fills.splitB 5 4 4 6 0 2 4 4 11 8 5 (box_517) (box_279.swap23)

private theorem box_519 : Fills 5 4 6 0 4 10 10 :=
  check_sound (decodeTree 8 63 8976891364540079594516620371606925955900564392411617132242775889903258730853482360965612268226085475356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_520 : Fills 5 4 6 2 4 8 7 :=
  check_sound (decodeTree 8 63 140394222846498078074411927344823679444557376319461056980566207113915472633655805380979050056021263452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_521 : Fills 5 8 6 2 8 8 17 :=
  @Fills.splitB 5 4 4 6 0 2 4 4 8 10 7 (box_519) (box_520)

private theorem box_522 : Fills 10 8 6 4 6 19 30 :=
  @Fills.splitA 5 5 8 6 2 2 6 11 8 13 17 (box_518) (box_521)

private theorem box_523 : Fills 10 8 12 8 8 43 26 :=
  @Fills.splitC 10 8 6 6 4 4 2 6 24 19 26 (box_516) (box_522)

private theorem box_524 : Fills 10 14 12 14 11 37 48 :=
  @Fills.splitB 10 6 8 12 6 8 3 8 37 22 26 (box_515) (box_523)

private theorem box_525 : Fills 18 14 12 25 0 69 84 :=
  @Fills.splitA 8 10 14 12 11 14 0 32 37 36 48 (box_505) (box_524)

private theorem box_526 : Fills 18 14 24 51 0 136 58 :=
  @Fills.splitC 18 14 12 12 26 25 0 0 67 69 58 (box_490) (box_525)

private theorem box_527 : Fills 18 25 24 92 0 95 102 :=
  @Fills.splitB 18 11 14 24 41 51 0 0 95 44 58 (box_468) (box_526)

private theorem box_528 : Fills 5 6 6 2 3 12 11 :=
  check_sound (decodeTree 8 63 215048773673972409803696069245056013286125604792299461526726359010310738349763918880270954784993716928588160484342518391987693030367895478822411564797522972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_529 : Fills 9 6 6 3 2 22 20 :=
  @Fills.splitA 4 5 6 6 1 2 2 10 12 9 11 (box_363.swap23) (box_528)

private theorem box_530 : Fills 9 6 12 6 5 42 17 :=
  @Fills.splitC 9 6 6 6 3 3 2 3 22 20 17 (box_529) (box_102)

private theorem box_531 : Fills 9 7 12 6 6 42 21 :=
  @Fills.splitC 9 7 6 6 3 3 3 3 21 21 21 (box_477) (box_477)

private theorem box_532 : Fills 9 13 12 12 11 36 38 :=
  @Fills.splitB 9 6 7 12 6 6 5 6 36 17 21 (box_530) (box_531)

private theorem box_533 : Fills 4 6 6 1 3 10 10 :=
  check_sound (decodeTree 8 63 11943459478155551244974351131640205788626833303834438730081054129726581001547087523170129568304247230500951119274657047734175209113288303132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_534 : Fills 9 6 6 2 2 23 22 :=
  @Fills.splitA 4 5 6 6 1 1 2 10 13 10 12 (box_533) (box_348.swap23)

private theorem box_535 : Fills 9 6 12 5 5 42 19 :=
  @Fills.splitC 9 6 6 6 2 3 2 3 23 19 19 (box_534) (box_171)

private theorem box_536 : Fills 9 13 12 11 12 36 40 :=
  @Fills.splitB 9 6 7 12 5 6 5 7 36 19 21 (box_535) (box_478)

private theorem box_537 : Fills 18 13 12 23 0 72 78 :=
  @Fills.splitA 9 9 13 12 12 11 0 36 36 38 40 (box_532) (box_536)

private theorem box_538 : Fills 8 6 12 6 6 34 15 :=
  @Fills.splitC 8 6 6 6 3 3 3 3 17 17 15 (box_493.swap23) (box_493.swap23)

private theorem box_539 : Fills 3 7 6 0 6 6 11 :=
  check_sound (decodeTree 8 63 27662182218366293412241342890435538160077649137003007401129738035418139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_540 : Fills 5 3 6 1 3 13 4 :=
  check_sound (decodeTree 8 63 432519231807188248148054450817845392934888834495260327906540316612124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_541 : Fills 5 7 6 1 5 13 13 :=
  @Fills.splitB 5 3 4 6 1 0 3 2 13 4 9 (box_540) (box_44.swap23)

private theorem box_542 : Fills 8 7 6 1 5 19 24 :=
  @Fills.splitA 3 5 7 6 0 1 5 6 13 11 13 (box_539) (box_541)

private theorem box_543 : Fills 4 3 6 2 2 8 3 :=
  check_sound (decodeTree 8 63 2043011646719201231508639484408453741429920511793677051970193973133253466593471633530892372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_544 : Fills 4 4 6 2 1 8 6 :=
  check_sound (decodeTree 8 63 84571212623772821521633462087742587111028266710816464339765593690701155966751392900758587445615257543861500682652346867740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_545 : Fills 4 7 6 4 3 6 9 :=
  @Fills.splitB 4 3 4 6 2 2 2 1 6 3 6 (box_543) (box_544)

private theorem box_546 : Fills 8 7 6 5 2 15 20 :=
  @Fills.splitA 4 4 7 6 1 4 2 9 6 11 9 (box_267) (box_545)

private theorem box_547 : Fills 8 7 12 6 7 34 19 :=
  @Fills.splitC 8 7 6 6 1 5 5 2 19 15 19 (box_542) (box_546)

private theorem box_548 : Fills 8 13 12 12 13 28 34 :=
  @Fills.splitB 8 6 7 12 6 6 6 7 28 15 19 (box_538) (box_547)

private theorem box_549 : Fills 10 6 12 6 6 46 19 :=
  @Fills.splitC 10 6 6 6 3 3 3 3 23 23 19 (box_142) (box_142)

private theorem box_550 : Fills 5 7 6 2 6 10 13 :=
  @Fills.splitB 5 3 4 6 1 1 3 3 10 5 8 (box_164.swap23) (box_303)

private theorem box_551 : Fills 10 7 6 4 4 20 26 :=
  @Fills.splitA 5 5 7 6 2 2 4 10 10 13 13 (box_550) (box_550)

private theorem box_552 : Fills 5 4 6 2 0 13 7 :=
  check_sound (decodeTree 8 63 2527894603226777674828726651658789618045089642778169602879843818507657318997594488675945136855693662388211416956807314).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_553 : Fills 5 7 6 2 3 13 12 :=
  @Fills.splitB 5 3 4 6 0 2 3 0 13 5 7 (box_365.swap23) (box_552)

private theorem box_554 : Fills 10 7 6 3 2 25 27 :=
  @Fills.splitA 5 5 7 6 2 1 2 13 12 12 15 (box_553) (box_463.swap23)

private theorem box_555 : Fills 10 7 12 7 6 45 23 :=
  @Fills.splitC 10 7 6 6 4 3 4 2 20 25 23 (box_551) (box_554)

private theorem box_556 : Fills 10 13 12 13 12 39 42 :=
  @Fills.splitB 10 6 7 12 6 7 6 6 39 19 23 (box_549) (box_555)

private theorem box_557 : Fills 18 13 12 25 0 67 76 :=
  @Fills.splitA 8 10 13 12 12 13 0 28 39 34 42 (box_548) (box_556)

private theorem box_558 : Fills 18 13 24 48 0 139 53 :=
  @Fills.splitC 18 13 12 12 23 25 0 0 72 67 53 (box_537) (box_557)

private theorem box_559 : Fills 9 6 12 6 6 39 18 :=
  @Fills.splitC 9 6 6 6 3 3 3 3 20 19 18 (box_206) (box_171)

private theorem box_560 : Fills 4 7 6 1 4 8 14 :=
  check_sound (decodeTree 8 63 215153520475589406200903565469773947479016728451695699871060959432913326121666149888734523254952902307352317612570487883683671820128834123693719065612674587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_561 : Fills 9 7 6 3 2 21 26 :=
  @Fills.splitA 4 5 7 6 1 2 2 8 13 14 12 (box_560) (box_553)

private theorem box_562 : Fills 9 7 12 6 6 39 23 :=
  @Fills.splitC 9 7 6 6 3 3 2 4 21 18 23 (box_561) (box_271)

private theorem box_563 : Fills 9 13 12 12 12 33 41 :=
  @Fills.splitB 9 6 7 12 6 6 6 6 33 18 23 (box_559) (box_562)

private theorem box_564 : Fills 9 13 12 12 12 36 37 :=
  @Fills.splitB 9 6 7 12 6 6 6 6 36 16 21 (box_172.swap23) (box_531)

private theorem box_565 : Fills 18 13 12 24 0 69 78 :=
  @Fills.splitA 9 9 13 12 12 12 0 33 36 41 37 (box_563) (box_564)

private theorem box_566 : Fills 5 6 6 2 4 12 10 :=
  @Fills.splitC 5 6 3 3 1 1 2 2 6 6 10 (box_163) (box_163)

private theorem box_567 : Fills 9 6 6 2 4 21 21 :=
  @Fills.splitA 4 5 6 6 0 2 4 9 12 11 10 (box_100) (box_566)

private theorem box_568 : Fills 9 6 12 5 7 41 18 :=
  @Fills.splitC 9 6 6 6 2 3 4 3 21 20 18 (box_567) (box_102)

private theorem box_569 : Fills 4 7 6 1 3 10 12 :=
  check_sound (decodeTree 8 63 14785237343086863599285948427830879053372306986830369235679485187788110778353153122180311088578349170078873448053860569963481408116484314122355741877488706854643982875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_570 : Fills 5 7 2 1 0 4 15 :=
  check_sound (decodeTree 8 63 1796004297528088774757652373111131330898244754213523547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_571 : Fills 5 7 4 1 2 8 15 :=
  check_sound (decodeTree 16 63 1254673606469270094629656446690547629004715301238263358143346009605919137575448116890758911970108830292648746267065097719147423884118391150263925506293331512625079062605903949250987033338813095972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_572 : Fills 5 7 6 2 2 12 14 :=
  @Fills.splitC 5 7 2 4 1 1 0 2 4 8 14 (box_570) (box_571)

private theorem box_573 : Fills 9 7 6 3 1 22 26 :=
  @Fills.splitA 4 5 7 6 1 2 1 10 12 12 14 (box_569) (box_572)

private theorem box_574 : Fills 9 7 12 6 5 40 23 :=
  @Fills.splitC 9 7 6 6 3 3 1 4 22 18 23 (box_573) (box_271)

private theorem box_575 : Fills 9 13 12 11 12 35 41 :=
  @Fills.splitB 9 6 7 12 5 6 7 5 35 18 23 (box_568) (box_574)

private theorem box_576 : Fills 18 13 12 23 0 71 79 :=
  @Fills.splitA 9 9 13 12 12 11 0 36 35 38 41 (box_532) (box_575)

private theorem box_577 : Fills 18 13 24 47 0 140 55 :=
  @Fills.splitC 18 13 12 12 24 23 0 0 69 71 55 (box_565) (box_576)

private theorem box_578 : Fills 18 26 24 95 0 92 108 :=
  @Fills.splitB 18 13 13 24 48 47 0 0 92 53 55 (box_558) (box_577)

private theorem box_579 : Fills 18 51 24 187 0 0 210 :=
  @Fills.splitB 18 25 26 24 92 95 0 0 0 102 108 (box_527) (box_578)

private theorem box_580 : Fills 18 25 27 104 0 106 90 :=
  @Fills.splitC 18 25 2 25 7 97 0 0 9 97 90 (box_393) (box_446)

private theorem box_581 : Fills 18 26 12 46 0 48 157 :=
  @Fills.splitB 18 12 14 12 21 25 0 0 48 73 84 (box_415) (box_525)

private theorem box_582 : Fills 4 4 7 1 5 11 5 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990632268174625082063659864189143494978461374228532122054497668935810789393452023365584595421303198560729810012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_583 : Fills 4 8 7 1 7 11 13 :=
  @Fills.splitB 4 4 4 7 0 1 2 5 11 8 5 (box_430) (box_582)

private theorem box_584 : Fills 5 4 7 3 3 12 5 :=
  check_sound (decodeTree 8 63 5800447091933232149534886017387441966768981699660633223543952871986770426505079179153745131811486539537802990463835310479657872745052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_585 : Fills 5 8 7 3 5 12 15 :=
  @Fills.splitB 5 4 4 7 3 0 3 2 12 5 10 (box_584) (box_483.swap23)

private theorem box_586 : Fills 9 8 7 4 4 23 28 :=
  @Fills.splitA 4 5 8 7 1 3 4 11 12 13 15 (box_583) (box_585)

private theorem box_587 : Fills 4 8 4 0 6 5 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071576028879794880534109565169182931433057275041658491204527152237380994506174817031198880245667532109098361087910004471277080358410105142128707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_588 : Fills 4 8 8 0 10 11 16 :=
  @Fills.splitC 4 8 4 4 0 0 4 6 6 5 16 (box_284) (box_587)

private theorem box_589 : Fills 5 8 4 3 3 6 13 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817557840246365676824879226253108865904062729545477078603074620374976335554314943585444428745643168527634206055119751559508481187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_590 : Fills 5 8 8 5 5 14 11 :=
  @Fills.splitC 5 8 4 4 2 3 2 3 8 6 11 (box_285) (box_589)

private theorem box_591 : Fills 9 8 8 5 5 25 27 :=
  @Fills.splitA 4 5 8 8 0 5 5 11 14 16 11 (box_588) (box_590)

private theorem box_592 : Fills 9 8 15 9 9 48 23 :=
  @Fills.splitC 9 8 7 8 4 5 4 5 23 25 23 (box_586) (box_591)

private theorem box_593 : Fills 4 4 7 1 3 13 5 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990632267054752710974757758910426523221820085443266675347716789328896232942865719289975648460789147509117801052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_594 : Fills 4 8 7 2 6 12 10 :=
  @Fills.splitB 4 4 4 7 1 1 3 3 12 5 5 (box_593) (box_593)

private theorem box_595 : Fills 5 4 7 1 1 13 10 :=
  check_sound (decodeTree 8 63 11943419611520010968249146557505133725000094799263639291121363570611821010061865007935039500855148166709238649868667344185637725747987173468).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_596 : Fills 5 4 3 0 0 9 8 :=
  check_sound (decodeTree 8 63 863985335887875512141645830361695571743599386830489444969483187373586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_597 : Fills 5 4 7 1 5 13 7 :=
  @Fills.splitC 5 4 3 4 0 1 0 5 9 4 7 (box_596) (box_291.swap12.swap13)

private theorem box_598 : Fills 5 8 7 2 6 12 17 :=
  @Fills.splitB 5 4 4 7 1 1 1 5 12 10 7 (box_595) (box_597)

private theorem box_599 : Fills 9 8 7 4 4 24 27 :=
  @Fills.splitA 4 5 8 7 2 2 4 12 12 10 17 (box_594) (box_598)

private theorem box_600 : Fills 4 8 4 0 5 6 15 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457726361913505478406990532814688676334822851668062373720866128853744234721201396266157492113292296317091745189165719693967438788543234718520557250979979337795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_601 : Fills 4 8 8 0 10 12 15 :=
  @Fills.splitC 4 8 4 4 0 0 5 5 6 6 15 (box_600) (box_600)

private theorem box_602 : Fills 9 8 8 5 5 26 26 :=
  @Fills.splitA 4 5 8 8 0 5 5 12 14 15 11 (box_601) (box_590)

private theorem box_603 : Fills 9 8 15 9 9 50 22 :=
  @Fills.splitC 9 8 7 8 4 5 4 5 24 26 22 (box_599) (box_602)

private theorem box_604 : Fills 18 8 15 18 0 98 45 :=
  @Fills.splitA 9 9 8 15 9 9 0 48 50 23 22 (box_592) (box_603)

private theorem box_605 : Fills 9 4 2 0 0 8 20 :=
  check_sound (decodeTree 16 63 2583038226081284228611665013439743993367106147942369941395703452059740490436487598138578321693246830483014930940149907522).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_606 : Fills 9 5 2 0 2 8 16 :=
  check_sound (decodeTree 8 63 9643120521736724994388833141550633264425797863310833975140787165364557574452012217973206524529189024493113829410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_607 : Fills 9 9 2 0 2 8 36 :=
  @Fills.splitB 9 4 5 2 0 0 0 2 8 20 16 (box_605) (box_606)

private theorem box_608 : Fills 9 9 1 0 0 5 36 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_609 : Fills 9 9 3 0 2 13 36 :=
  @Fills.splitC 9 9 1 2 0 0 0 2 5 8 36 (box_608) (box_607)

private theorem box_610 : Fills 4 4 8 2 4 9 6 :=
  check_sound (decodeTree 8 63 5811518450698139429953611790095742613994434485463664511386121068809987108539674082384666334406160858835424985289257909839850474464292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_611 : Fills 9 4 8 5 1 22 12 :=
  @Fills.splitA 4 5 4 8 2 3 1 9 13 6 6 (box_610) (box_589.swap23)

private theorem box_612 : Fills 4 5 4 2 5 2 7 :=
  check_sound (decodeTree 8 63 260100195253838472226823247226221056358346702491070348761775349761710249913968979117491219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_613 : Fills 4 5 8 4 5 8 5 :=
  @Fills.splitC 4 5 4 4 2 2 0 5 6 2 5 (box_35) (box_612)

private theorem box_614 : Fills 5 5 4 0 4 8 10 :=
  check_sound (decodeTree 8 63 662670196355931055567613272429751736275588540009790617631112388146617796821049024646911759796139405354444518907753462849555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_615 : Fills 5 5 4 0 5 7 10 :=
  check_sound (decodeTree 8 63 8976852975140393220720969661645064348151024420697848422052413801340834667470123089533600980995981001747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_616 : Fills 5 5 8 0 9 15 10 :=
  @Fills.splitC 5 5 4 4 0 0 4 5 8 7 10 (box_614) (box_615)

private theorem box_617 : Fills 9 5 8 4 5 23 15 :=
  @Fills.splitA 4 5 5 8 4 0 5 8 15 5 10 (box_613) (box_616)

private theorem box_618 : Fills 9 9 8 9 6 18 27 :=
  @Fills.splitB 9 4 5 8 5 4 1 5 18 12 15 (box_611) (box_617)

private theorem box_619 : Fills 9 9 11 9 8 31 27 :=
  @Fills.splitC 9 9 3 8 0 9 2 6 13 18 27 (box_609) (box_618)

private theorem box_620 : Fills 9 9 13 9 10 39 27 :=
  @Fills.splitC 9 9 2 11 0 9 2 8 8 31 27 (box_607) (box_619)

private theorem box_621 : Fills 9 9 15 9 12 47 27 :=
  @Fills.splitC 9 9 2 13 0 9 2 10 8 39 27 (box_607) (box_620)

private theorem box_622 : Fills 5 4 6 1 3 14 6 :=
  check_sound (decodeTree 8 63 9645473574920104345331043847486985440049824490097874201243815854576810159430223466397149551412783131830994429468).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_623 : Fills 9 4 6 2 2 23 12 :=
  @Fills.splitA 4 5 4 6 1 1 2 9 14 6 6 (box_42.swap23) (box_622)

private theorem box_624 : Fills 9 9 6 3 4 22 31 :=
  @Fills.splitB 9 4 5 6 2 1 2 2 22 12 19 (box_623) (box_245.swap23)

private theorem box_625 : Fills 9 4 4 2 2 13 11 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324239906558304510937071908305409067802945315270479342764263001749741541668999990789490790606166582157828233196383014382626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_626 : Fills 4 5 4 1 2 5 9 :=
  check_sound (decodeTree 8 63 17874474947451059753861343942423271656308966241491579212968866095184665319059817165336489542661325331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_627 : Fills 5 5 4 2 1 7 9 :=
  check_sound (decodeTree 8 63 8961548029595961715328987786925442944891984924096459080515117272390456494672845547995238549500950328914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_628 : Fills 9 5 4 3 0 12 18 :=
  @Fills.splitA 4 5 5 4 1 2 0 5 7 9 9 (box_626) (box_627)

private theorem box_629 : Fills 9 9 4 5 2 10 29 :=
  @Fills.splitB 9 4 5 4 2 3 2 0 10 11 18 (box_625) (box_628)

private theorem box_630 : Fills 9 9 9 9 5 26 25 :=
  @Fills.splitC 9 9 4 5 5 4 2 3 10 16 25 (box_629) (box_311)

private theorem box_631 : Fills 9 9 15 12 9 48 22 :=
  @Fills.splitC 9 9 6 9 3 9 4 5 22 26 22 (box_624) (box_630)

private theorem box_632 : Fills 18 9 15 21 0 95 49 :=
  @Fills.splitA 9 9 9 15 9 12 0 47 48 27 22 (box_621) (box_631)

private theorem box_633 : Fills 18 18 15 42 0 74 98 :=
  @Fills.splitB 18 9 9 15 21 21 0 0 74 49 49 (box_632) (box_632)

private theorem box_634 : Fills 18 26 15 60 0 56 143 :=
  @Fills.splitB 18 8 18 15 18 42 0 0 56 45 98 (box_604) (box_633)

private theorem box_635 : Fills 18 26 27 106 0 104 97 :=
  @Fills.splitC 18 26 12 15 46 60 0 0 48 56 97 (box_581) (box_634)

private theorem box_636 : Fills 18 51 27 210 0 0 187 :=
  @Fills.splitB 18 25 26 27 104 106 0 0 0 90 97 (box_580) (box_635)

private theorem box_637 : Fills 18 51 51 397 0 0 0 :=
  @Fills.splitC 18 51 24 27 187 210 0 0 0 0 0 (box_579) (box_636)

private theorem box_638 : Fills 8 4 4 0 1 16 14 :=
  check_sound (decodeTree 16 63 4563832981003446368059492951039850297774238057566685493279557205099146605881151820331862649930087285808108492435183369074295631784847130509968340420570154131115836051720961243958720063092523074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_639 : Fills 8 8 4 0 2 16 28 :=
  @Fills.splitB 8 4 4 4 0 0 1 1 16 14 14 (box_638) (box_638)

private theorem box_640 : Fills 8 4 4 2 2 10 11 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677721804079931548226162078768364385831520011964508850801575326954628199397159272321638169605770284831696503506073688298798807586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_641 : Fills 8 4 4 2 1 10 13 :=
  check_sound (decodeTree 16 63 286475284663383513497968851967083165755574943464578352953313937539883900455428074867296338137100155051607477563165017154932464218263336268268617277071249373958270089571685739929772951895298114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_642 : Fills 8 8 4 4 3 8 24 :=
  @Fills.splitB 8 4 4 4 2 2 2 1 8 11 13 (box_640) (box_641)

private theorem box_643 : Fills 8 8 8 4 5 24 24 :=
  @Fills.splitC 8 8 4 4 0 4 2 3 16 8 24 (box_639) (box_642)

private theorem box_644 : Fills 4 8 4 0 4 7 14 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272593573222053459409998455828133775649180324233422318862625273693928108134751079155060086748071352877977334303995162001324733475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_645 : Fills 4 8 4 2 3 5 12 :=
  check_sound (decodeTree 8 63 27391835153597079937845911947333314769323958865597559449536043341931717509177267714402292040361055062958060635207195797421976238745369758640994793548248099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_646 : Fills 4 8 8 2 7 12 12 :=
  @Fills.splitC 4 8 4 4 0 2 4 3 7 5 12 (box_644) (box_645)

private theorem box_647 : Fills 6 4 4 1 0 10 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260246825067366323506293890673661721085705142665312652438197040210433253455442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_648 : Fills 6 4 4 1 2 10 8 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186593311850341213837595332444735668071674670996799464302478179002382642882150016594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_649 : Fills 6 8 4 2 2 9 19 :=
  @Fills.splitB 6 4 4 4 1 1 0 2 9 11 8 (box_647) (box_648)

private theorem box_650 : Fills 6 4 4 0 2 10 11 :=
  check_sound (decodeTree 8 63 662992972358834213327960593654472683968463865045608425855754529643780518661743328308687800660496034203671443851453687023122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_651 : Fills 6 4 4 1 2 9 9 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895368804617550556549604357747182806610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_652 : Fills 6 8 4 1 4 9 20 :=
  @Fills.splitB 6 4 4 4 0 1 2 2 9 11 9 (box_650) (box_651)

private theorem box_653 : Fills 6 8 8 3 6 18 18 :=
  @Fills.splitC 6 8 4 4 2 1 2 4 9 9 18 (box_649) (box_652)

private theorem box_654 : Fills 10 8 8 5 4 30 30 :=
  @Fills.splitA 4 6 8 8 2 3 4 12 18 12 18 (box_646) (box_653)

private theorem box_655 : Fills 18 8 8 9 0 54 54 :=
  @Fills.splitA 8 10 8 8 4 5 0 24 30 24 30 (box_643) (box_654)

private theorem box_656 : Fills 4 8 8 0 8 12 16 :=
  @Fills.splitC 4 8 4 4 0 0 4 4 6 6 16 (box_284) (box_284)

private theorem box_657 : Fills 5 8 4 4 0 6 13 :=
  check_sound (decodeTree 16 63 286475284733697338702703378302712219275007692395747254957504818878566865384448924065917013241510297258999465765626674589042163004345412168383936583751750943010380080024265323273078460658614339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_658 : Fills 5 2 4 0 2 9 3 :=
  check_sound (decodeTree 8 63 91567209085349178008530611976214094298087036946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_659 : Fills 5 8 4 0 4 9 17 :=
  @Fills.splitB 5 2 6 4 0 0 2 2 9 3 14 (box_658) (box_44)

private theorem box_660 : Fills 5 8 8 4 4 15 13 :=
  @Fills.splitC 5 8 4 4 4 0 0 4 6 9 13 (box_657) (box_659)

private theorem box_661 : Fills 9 8 8 4 4 27 29 :=
  @Fills.splitA 4 5 8 8 0 4 4 12 15 16 13 (box_656) (box_660)

private theorem box_662 : Fills 9 16 8 9 9 22 55 :=
  @Fills.splitB 9 8 8 8 4 5 4 5 22 29 26 (box_661) (box_602)

private theorem box_663 : Fills 5 8 8 4 4 16 12 :=
  @Fills.splitC 5 8 4 4 2 2 2 2 8 8 12 (box_285) (box_285)

private theorem box_664 : Fills 9 8 8 4 4 28 28 :=
  @Fills.splitA 4 5 8 8 0 4 4 12 16 16 12 (box_656) (box_663)

private theorem box_665 : Fills 9 16 8 9 9 23 53 :=
  @Fills.splitB 9 8 8 8 4 5 4 5 23 28 25 (box_664) (box_591.swap23)

private theorem box_666 : Fills 18 16 8 18 0 45 108 :=
  @Fills.splitA 9 9 16 8 9 9 0 22 23 55 53 (box_662) (box_665)

private theorem box_667 : Fills 18 24 8 27 0 36 162 :=
  @Fills.splitB 18 8 16 8 9 18 0 0 36 54 108 (box_655) (box_666)

private theorem box_668 : Fills 18 48 8 54 0 9 324 :=
  @Fills.splitB 18 24 24 8 27 27 0 0 9 162 162 (box_667) (box_667)

private theorem box_669 : Fills 18 56 8 63 0 0 378 :=
  @Fills.splitB 18 8 48 8 9 54 0 0 0 54 324 (box_655) (box_668)

private theorem box_670 : Fills 2 5 7 2 0 5 3 :=
  check_sound (decodeTree 8 63 7793470942379768890892902457348615408452733995089530852760602201559947136214296535132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_671 : Fills 7 2 7 0 1 21 7 :=
  check_sound (decodeTree 8 63 2043004829418382547612408419635869048772028789687737009657338875478895138026365204216771100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_672 : Fills 7 3 7 0 1 21 11 :=
  check_sound (decodeTree 8 63 535561458003052474561307192757025255921294715043902130659613442173539487062783480094201243254795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_673 : Fills 7 5 7 0 2 21 18 :=
  @Fills.splitB 7 2 3 7 0 0 1 1 21 7 11 (box_671) (box_672)

private theorem box_674 : Fills 9 5 7 2 0 26 21 :=
  @Fills.splitA 2 7 5 7 2 0 0 5 21 3 18 (box_670) (box_673)

private theorem box_675 : Fills 2 3 7 2 0 5 1 :=
  check_sound (decodeTree 8 63 91611810660650676851865941559060653317592326236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_676 : Fills 7 3 7 0 2 21 10 :=
  check_sound (decodeTree 16 63 3433446327850234486335167744135453504914771475403529479652135378119842946055094483299957634962923280322476072144530101467215991350215107297113539022984314899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_677 : Fills 9 3 7 2 0 26 11 :=
  @Fills.splitA 2 7 3 7 2 0 0 5 21 1 10 (box_675) (box_676)

private theorem box_678 : Fills 4 3 7 0 5 12 4 :=
  check_sound (decodeTree 8 63 140360515535522465191842180884519105952021096983229676038881523177358207141247619076730556706521171484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_679 : Fills 4 5 7 0 6 12 8 :=
  check_sound (decodeTree 8 63 11943419611520010968249146575564255940583469075652386257192924192441419541484055975653365958065702147715731600916061357256258809765531600924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_680 : Fills 4 8 7 0 11 12 12 :=
  @Fills.splitB 4 3 5 7 0 0 5 6 12 4 8 (box_678) (box_679)

private theorem box_681 : Fills 5 4 7 3 5 13 3 :=
  check_sound (decodeTree 8 63 104491223877935916144559355172090458236159843263364476825753875350723786641661395386976758960787435570942118715907101596233813529985890347469188453980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_682 : Fills 5 8 7 4 7 12 11 :=
  @Fills.splitB 5 4 4 7 1 3 2 5 12 8 3 (box_571.swap23) (box_681)

private theorem box_683 : Fills 9 8 7 4 7 24 23 :=
  @Fills.splitA 4 5 8 7 0 4 7 12 12 12 11 (box_680) (box_682)

private theorem box_684 : Fills 9 11 7 6 7 22 34 :=
  @Fills.splitB 9 3 8 7 2 4 0 7 22 11 23 (box_677) (box_683)

private theorem box_685 : Fills 9 16 7 8 7 20 55 :=
  @Fills.splitB 9 5 11 7 2 6 0 7 20 21 34 (box_674) (box_684)

private theorem box_686 : Fills 9 8 4 0 4 16 31 :=
  @Fills.splitA 4 5 8 4 0 0 4 7 9 14 17 (box_644) (box_659)

private theorem box_687 : Fills 4 8 5 2 5 5 14 :=
  check_sound (decodeTree 16 63 17079407099541739282056778203573696234694599917774909694747661065341195404924929909564559826501325220389713595094113278552878216954622484393155939369649413423141481449420124457525641539).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_688 : Fills 5 3 5 3 1 9 2 :=
  check_sound (decodeTree 8 63 55078358271124212560545347008884836938196499121306349645477435757076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_689 : Fills 5 8 5 3 4 9 12 :=
  @Fills.splitB 5 3 5 5 3 0 1 3 9 2 10 (box_688) (box_69)

private theorem box_690 : Fills 9 8 5 5 2 14 26 :=
  @Fills.splitA 4 5 8 5 2 3 2 5 9 14 12 (box_687) (box_689)

private theorem box_691 : Fills 9 8 9 5 6 30 26 :=
  @Fills.splitC 9 8 4 5 0 5 4 2 16 14 26 (box_686) (box_690)

private theorem box_692 : Fills 9 16 9 10 11 25 53 :=
  @Fills.splitB 9 8 8 9 5 5 6 5 25 26 27 (box_691) (box_287)

private theorem box_693 : Fills 9 16 16 18 18 45 45 :=
  @Fills.splitC 9 16 7 9 8 10 7 11 20 25 45 (box_685) (box_692)

private theorem box_694 : Fills 18 16 16 36 0 90 90 :=
  @Fills.splitA 9 9 16 16 18 18 0 45 45 45 45 (box_693) (box_693)

private theorem box_695 : Fills 18 24 16 54 0 72 135 :=
  @Fills.splitB 18 8 16 16 18 36 0 0 72 45 90 (box_666.swap23) (box_694)

private theorem box_696 : Fills 18 24 24 81 0 108 108 :=
  @Fills.splitC 18 24 8 16 27 54 0 0 36 72 108 (box_667) (box_695)

private theorem box_697 : Fills 18 48 24 162 0 27 216 :=
  @Fills.splitB 18 24 24 24 81 81 0 0 27 108 108 (box_696) (box_696)

private theorem box_698 : Fills 18 48 48 324 0 54 54 :=
  @Fills.splitC 18 48 24 24 162 162 0 0 27 27 54 (box_697) (box_697)

private theorem box_699 : Fills 18 56 48 378 0 0 63 :=
  @Fills.splitB 18 8 48 48 54 324 0 0 0 9 54 (box_668.swap23) (box_698)

private theorem box_700 : Fills 18 56 56 441 0 0 0 :=
  @Fills.splitC 18 56 8 48 63 378 0 0 0 0 0 (box_669) (box_699)

private theorem box_701 : Fills 9 14 7 7 7 20 49 :=
  @Fills.splitB 9 6 8 7 3 4 3 4 20 21 28 (box_477.swap23) (box_586)

private theorem box_702 : Fills 9 14 14 14 14 40 42 :=
  @Fills.splitC 9 14 7 7 7 7 7 7 20 20 42 (box_701) (box_701)

private theorem box_703 : Fills 3 7 7 1 9 8 7 :=
  check_sound (decodeTree 8 63 762367101062634398568074384856330958334217508328463067145479181320467252422348214683586724304354161229851673839731549521202946240085702322196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_704 : Fills 6 7 3 0 3 9 15 :=
  check_sound (decodeTree 8 63 432517788130310032445666547825967651594348672895604657137307022619163).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_705 : Fills 6 7 4 2 5 8 13 :=
  check_sound (decodeTree 8 63 14781638212051222572103001488237100246139763334634967327683838618359208787046191436412320202533338539069099864804242252251130991645759762479925676204666307957115155035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_706 : Fills 6 7 7 2 8 17 13 :=
  @Fills.splitC 6 7 3 4 0 2 3 5 9 8 13 (box_704) (box_705)

private theorem box_707 : Fills 9 7 7 3 7 25 20 :=
  @Fills.splitA 3 6 7 7 1 2 7 8 17 7 13 (box_703) (box_706)

private theorem box_708 : Fills 9 10 7 4 7 24 33 :=
  @Fills.splitB 9 3 7 7 1 3 0 7 24 13 20 (box_433) (box_707)

private theorem box_709 : Fills 9 14 7 6 7 22 49 :=
  @Fills.splitB 9 4 10 7 2 4 0 7 22 16 33 (box_432) (box_708)

private theorem box_710 : Fills 4 4 7 0 4 10 8 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590675949036758466881123514104859717138562595566610138140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_711 : Fills 4 4 7 2 3 8 6 :=
  check_sound (decodeTree 8 63 4694507218663778649601799950468814796938215357932752598344121899004319409158619834261452654440649102610972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_712 : Fills 4 8 7 2 7 8 14 :=
  @Fills.splitB 4 4 4 7 0 2 4 3 8 8 6 (box_710) (box_711)

private theorem box_713 : Fills 5 4 7 2 2 15 6 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828906319164285576951350675375900778189167650402491523676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_714 : Fills 5 4 7 1 4 16 6 :=
  check_sound (decodeTree 8 63 398603688992504640585971974718209513490799638889278438307013236920727691822750187282961521380979545117854082727776842871811418542186687357347356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_715 : Fills 5 8 7 3 6 14 12 :=
  @Fills.splitB 5 4 4 7 2 1 2 4 14 6 6 (box_713) (box_714)

private theorem box_716 : Fills 9 8 7 5 4 22 26 :=
  @Fills.splitA 4 5 8 7 2 3 4 8 14 14 12 (box_712) (box_715)

private theorem box_717 : Fills 9 14 7 8 7 19 47 :=
  @Fills.splitB 9 6 8 7 3 5 3 4 19 21 26 (box_477.swap23) (box_716)

private theorem box_718 : Fills 9 14 14 14 14 41 41 :=
  @Fills.splitC 9 14 7 7 6 8 7 7 22 19 41 (box_709) (box_717)

private theorem box_719 : Fills 18 14 14 28 0 81 83 :=
  @Fills.splitA 9 9 14 14 14 14 0 40 41 42 41 (box_702) (box_718)

private theorem box_720 : Fills 18 28 14 56 0 53 166 :=
  @Fills.splitB 18 14 14 14 28 28 0 0 53 83 83 (box_719) (box_719)

private theorem box_721 : Fills 18 14 14 28 0 84 80 :=
  @Fills.splitA 9 9 14 14 14 14 0 42 42 40 40 (box_702.swap23) (box_702.swap23)

private theorem box_722 : Fills 4 4 7 0 3 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481451929869528123507455941118468992138656639889744432145451305994822242844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_723 : Fills 4 4 7 2 2 9 6 :=
  check_sound (decodeTree 8 63 322604079599949601917164387359967670731688254319302982603154222044918726649797902444159080536021083687310646374191644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_724 : Fills 4 8 7 2 5 9 14 :=
  @Fills.splitB 4 4 4 7 0 2 3 2 9 8 6 (box_722) (box_723)

private theorem box_725 : Fills 5 4 4 0 4 7 8 :=
  check_sound (decodeTree 8 63 140325872365413383582589964335458822706314561344580592108973919111068044617451550114725386437696042514).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_726 : Fills 5 4 7 0 4 16 8 :=
  @Fills.splitC 5 4 3 4 0 0 0 4 9 7 8 (box_596) (box_725)

private theorem box_727 : Fills 5 8 7 1 6 15 16 :=
  @Fills.splitB 5 4 4 7 0 1 4 2 15 8 8 (box_726) (box_571.swap23)

private theorem box_728 : Fills 9 8 7 3 4 24 30 :=
  @Fills.splitA 4 5 8 7 2 1 4 9 15 14 16 (box_724) (box_727)

private theorem box_729 : Fills 9 14 7 6 7 21 51 :=
  @Fills.splitB 9 6 8 7 3 3 3 4 21 21 30 (box_477.swap23) (box_728)

private theorem box_730 : Fills 4 7 7 1 3 9 15 :=
  check_sound (decodeTree 8 63 54012968704796363492717962841881287931187423647623880492108529096827938674269226868941841277611871084940289916399072033573547532964742420950370231412251).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_731 : Fills 5 7 3 0 0 9 14 :=
  check_sound (decodeTree 8 63 5050863932120080713510870373383603738575348860796845370042020359165911547881317454349744165712230885865650684724600859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_732 : Fills 5 7 4 3 1 7 11 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828905991856419473854955146566716505605507564875205394587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_733 : Fills 5 7 7 3 1 16 11 :=
  @Fills.splitC 5 7 3 4 0 3 0 1 9 7 11 (box_731) (box_732)

private theorem box_734 : Fills 9 7 7 4 0 25 26 :=
  @Fills.splitA 4 5 7 7 1 3 0 9 16 15 11 (box_730) (box_733)

private theorem box_735 : Fills 4 7 3 1 1 5 11 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744883488943490582472960023674182244589595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_736 : Fills 4 7 4 0 4 7 12 :=
  check_sound (decodeTree 8 63 173799629746034236018644901862958087266228991438515975187530915418939200284064043056149867323865393898979396596714418889219003419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_737 : Fills 4 7 7 1 5 12 11 :=
  @Fills.splitC 4 7 3 4 1 0 1 4 5 7 11 (box_735) (box_736)

private theorem box_738 : Fills 5 7 3 1 3 5 14 :=
  check_sound (decodeTree 16 63 11134014300840794656736198002735674378070791933951812623875054356319538523438345782364735976119588102278080026475777547818530046003).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_739 : Fills 5 7 7 1 5 15 14 :=
  @Fills.splitC 5 7 3 4 1 0 3 2 5 10 14 (box_738) (box_483)

private theorem box_740 : Fills 9 7 7 2 4 27 25 :=
  @Fills.splitA 4 5 7 7 1 1 4 12 15 11 14 (box_737) (box_739)

private theorem box_741 : Fills 9 14 7 6 4 23 51 :=
  @Fills.splitB 9 7 7 7 4 2 0 4 23 26 25 (box_734) (box_740)

private theorem box_742 : Fills 9 14 14 12 11 44 45 :=
  @Fills.splitC 9 14 7 7 6 6 7 4 21 23 45 (box_729) (box_741)

private theorem box_743 : Fills 4 7 3 0 1 6 13 :=
  check_sound (decodeTree 8 63 140361049662651810070411582583217916275595879714146468266652836332854040275680654037590535833867870235).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_744 : Fills 4 7 4 2 0 6 11 :=
  check_sound (decodeTree 8 63 3130895790642300385179247451251463962874882578468506128882241913014759544063918759556908786057465497123340841882879570952860438643535683133267995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_745 : Fills 4 7 7 2 1 12 11 :=
  @Fills.splitC 4 7 3 4 0 2 1 0 6 6 11 (box_743) (box_744)

private theorem box_746 : Fills 5 7 2 0 0 5 18 :=
  check_sound (decodeTree 16 63 1897983931323332296227215751090488717750781265007916198967196334724481075).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_747 : Fills 5 7 5 0 3 10 18 :=
  check_sound (decodeTree 16 63 247391080634319717598410458286690828123169913234717546084914447624635408500283125764811229418720716218984393109209471287136824540916773238688840502294754008080278166758232115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_748 : Fills 5 7 7 0 3 15 18 :=
  @Fills.splitC 5 7 2 5 0 0 0 3 5 10 18 (box_746) (box_747)

private theorem box_749 : Fills 9 7 7 2 1 27 29 :=
  @Fills.splitA 4 5 7 7 2 0 1 12 15 11 18 (box_745) (box_748)

private theorem box_750 : Fills 4 7 2 0 1 4 12 :=
  check_sound (decodeTree 8 63 432517788131092948724027247844732019728124405748909264314756657405979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_751 : Fills 4 7 7 0 7 12 12 :=
  @Fills.splitC 4 7 2 5 0 0 1 6 4 8 12 (box_750) (box_679.swap23)

private theorem box_752 : Fills 5 7 3 1 1 7 13 :=
  check_sound (decodeTree 8 63 113409550037224443206649076218945887219023830127250107882079082925676646491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_753 : Fills 5 7 4 2 3 7 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685969692134895647909573537050069105656200157727376475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_754 : Fills 5 7 7 3 4 14 11 :=
  @Fills.splitC 5 7 3 4 1 2 1 3 7 7 11 (box_752) (box_753)

private theorem box_755 : Fills 9 7 7 3 4 26 23 :=
  @Fills.splitA 4 5 7 7 0 3 4 12 14 12 11 (box_751) (box_754)

private theorem box_756 : Fills 9 14 7 5 5 24 52 :=
  @Fills.splitB 9 7 7 7 2 3 1 4 24 29 23 (box_749) (box_755)

private theorem box_757 : Fills 9 14 14 11 12 45 46 :=
  @Fills.splitC 9 14 7 7 6 5 7 5 21 24 46 (box_729) (box_756)

private theorem box_758 : Fills 18 14 14 23 0 89 91 :=
  @Fills.splitA 9 9 14 14 12 11 0 44 45 45 46 (box_742) (box_757)

private theorem box_759 : Fills 18 28 14 51 0 61 171 :=
  @Fills.splitB 18 14 14 14 28 23 0 0 61 80 91 (box_721) (box_758)

private theorem box_760 : Fills 18 28 28 107 0 114 115 :=
  @Fills.splitC 18 28 14 14 56 51 0 0 53 61 115 (box_720) (box_759)

private theorem box_761 : Fills 9 9 2 0 1 9 36 :=
  check_sound (decodeTree 32 63 9076308209861679345706040445753672836303004273165652019852198914455431752471775853202856007926142414643374556579880595665682020395944320109985114511907830489815883353602077388353198017509763431140519422139012393350757581373741456271291476044069851670459610646123156117803661000835).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_762 : Fills 9 9 10 9 7 27 27 :=
  @Fills.splitC 9 9 2 8 0 9 1 6 9 18 27 (box_761) (box_618)

private theorem box_763 : Fills 9 9 12 9 9 35 27 :=
  @Fills.splitC 9 9 2 10 0 9 2 7 8 27 27 (box_607) (box_762)

private theorem box_764 : Fills 9 9 14 9 11 43 27 :=
  @Fills.splitC 9 9 2 12 0 9 2 9 8 35 27 (box_607) (box_763)

private theorem box_765 : Fills 9 9 6 6 4 16 29 :=
  @Fills.splitB 9 4 5 6 2 4 2 2 16 14 15 (box_304) (box_55.swap23)

private theorem box_766 : Fills 9 9 14 11 9 43 24 :=
  @Fills.splitC 9 9 6 8 6 5 4 5 16 27 24 (box_765) (box_287.swap23)

private theorem box_767 : Fills 18 9 14 20 0 86 51 :=
  @Fills.splitA 9 9 9 14 9 11 0 43 43 27 24 (box_764) (box_766)

private theorem box_768 : Fills 4 4 6 0 0 12 8 :=
  check_sound (decodeTree 8 63 662995185316292492681814826709769592210269414968770895876752002292951957144414598763433443586597206408591821768484985626652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_769 : Fills 5 4 6 0 0 12 12 :=
  check_sound (decodeTree 8 63 3130918144192423335281740199284784965071758965092288102601260113137871789159132414837135167818163794156322881306172186730103380223441065850003484).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_770 : Fills 9 4 6 0 0 24 20 :=
  @Fills.splitA 4 5 4 6 0 0 0 12 12 8 12 (box_768) (box_769)

private theorem box_771 : Fills 9 9 6 3 3 21 34 :=
  @Fills.splitB 9 4 5 6 0 3 0 3 21 20 14 (box_770) (box_89.swap23)

private theorem box_772 : Fills 4 4 8 2 2 11 6 :=
  check_sound (decodeTree 8 63 27444119946155422348731153437339766839791218730586811968645704976931329823145348220475696781872446178072325094265364716963570155118118514430501412603064868).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_773 : Fills 5 4 8 2 2 16 7 :=
  check_sound (decodeTree 16 63 22696930614099143916760832065103869121211440124363695304457391608260587478582208582293736721661050758620769638389397493028037892859206382436416777132054721702377672431879216076265744387746882229231356339050264064327946564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_774 : Fills 9 4 8 4 0 27 13 :=
  @Fills.splitA 4 5 4 8 2 2 0 11 16 6 7 (box_772) (box_773)

private theorem box_775 : Fills 4 5 4 0 0 8 10 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134154953116511876357997885471630966803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_776 : Fills 4 5 4 0 5 4 10 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259297184455153527347925229954409317395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_777 : Fills 4 5 8 0 5 12 10 :=
  @Fills.splitC 4 5 4 4 0 0 0 5 8 4 10 (box_775) (box_776)

private theorem box_778 : Fills 5 5 4 0 2 10 10 :=
  check_sound (decodeTree 8 63 1900923450412987258961636316513928741565543245059992134410086760588422236481343507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_779 : Fills 5 5 8 0 5 19 10 :=
  @Fills.splitC 5 5 4 4 0 0 2 3 10 9 10 (box_778) (box_38)

private theorem box_780 : Fills 9 5 8 0 5 31 20 :=
  @Fills.splitA 4 5 5 8 0 0 5 12 19 10 10 (box_777) (box_779)

private theorem box_781 : Fills 9 9 8 4 5 27 33 :=
  @Fills.splitB 9 4 5 8 4 0 0 5 27 13 20 (box_774) (box_780)

private theorem box_782 : Fills 9 9 14 7 8 48 30 :=
  @Fills.splitC 9 9 6 8 3 4 3 5 21 27 30 (box_771) (box_781)

private theorem box_783 : Fills 5 4 7 1 1 18 7 :=
  check_sound (decodeTree 16 63 80635695859495882291273119566823869494994312832018917815219133384817713233348454709278737127397982704508301055053197748682795959134379966156414937383355755553130045124806607262930368837266131256367160819764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_784 : Fills 9 4 7 1 1 30 15 :=
  @Fills.splitA 4 5 4 7 0 1 1 12 18 8 7 (box_430) (box_783)

private theorem box_785 : Fills 4 5 7 1 3 13 7 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118320175904957027675311829337723942807225138608282129920690733460044694348747356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_786 : Fills 5 5 7 0 4 17 10 :=
  check_sound (decodeTree 8 63 52478765917665392992260258947661139019979251931875908693804210508439890036808386809901994854114261639380707173370288013508678140055873508068251220210716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_787 : Fills 9 5 7 1 3 30 17 :=
  @Fills.splitA 4 5 5 7 1 0 3 13 17 7 10 (box_785) (box_786)

private theorem box_788 : Fills 9 9 7 2 4 29 32 :=
  @Fills.splitB 9 4 5 7 1 1 1 3 29 15 17 (box_784) (box_787)

private theorem box_789 : Fills 5 4 7 2 3 14 6 :=
  check_sound (decodeTree 8 63 3130145579044656680595950495056901179344922320364037410234446997550599774889795431005401178816547902444730575650028311020906077710863628738585180).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_790 : Fills 9 4 7 3 2 26 11 :=
  @Fills.splitA 4 5 4 7 1 2 2 12 14 5 6 (box_481.swap23) (box_789)

private theorem box_791 : Fills 9 9 7 6 3 23 28 :=
  @Fills.splitB 9 4 5 7 3 3 2 1 23 11 17 (box_790) (box_451)

private theorem box_792 : Fills 9 9 14 8 7 52 26 :=
  @Fills.splitC 9 9 7 7 2 6 4 3 29 23 26 (box_788) (box_791)

private theorem box_793 : Fills 18 9 14 15 0 100 56 :=
  @Fills.splitA 9 9 9 14 7 8 0 48 52 30 26 (box_782) (box_792)

private theorem box_794 : Fills 18 9 28 35 0 186 36 :=
  @Fills.splitC 18 9 14 14 20 15 0 0 86 100 36 (box_767) (box_793)

private theorem box_795 : Fills 18 4 4 2 0 29 31 :=
  @Fills.splitA 9 9 4 4 1 1 0 14 15 16 15 (box_298) (box_288)

private theorem box_796 : Fills 9 8 4 2 2 13 32 :=
  @Fills.splitA 4 5 8 4 0 2 2 6 7 16 16 (box_284) (box_773.swap23)

private theorem box_797 : Fills 5 4 4 2 2 8 4 :=
  check_sound (decodeTree 8 63 68183705003732934622592592136720828285367413099007386265401255194838022629462679656287829636626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_798 : Fills 5 4 4 1 1 9 7 :=
  check_sound (decodeTree 8 63 3785067271334770993137173546346832969605895544450369498136325451928213943629842).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_799 : Fills 5 8 4 3 3 7 11 :=
  @Fills.splitB 5 4 4 4 2 1 2 1 7 4 7 (box_797) (box_798)

private theorem box_800 : Fills 9 8 4 3 3 12 27 :=
  @Fills.splitA 4 5 8 4 0 3 3 5 7 16 11 (box_587) (box_799)

private theorem box_801 : Fills 9 16 4 5 5 10 59 :=
  @Fills.splitB 9 8 8 4 2 3 2 3 10 32 27 (box_796) (box_800)

private theorem box_802 : Fills 4 8 4 0 6 6 14 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409816788447389937844577039682195220756708875329286696902827020666783798706447068506486307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_803 : Fills 9 8 4 3 3 13 25 :=
  @Fills.splitA 4 5 8 4 0 3 3 6 7 14 11 (box_802) (box_799)

private theorem box_804 : Fills 9 16 4 5 5 11 55 :=
  @Fills.splitB 9 8 8 4 2 3 2 3 11 30 25 (box_286) (box_803)

private theorem box_805 : Fills 18 16 4 10 0 21 114 :=
  @Fills.splitA 9 9 16 4 5 5 0 10 11 59 55 (box_801) (box_804)

private theorem box_806 : Fills 18 20 4 12 0 19 145 :=
  @Fills.splitB 18 4 16 4 2 10 0 0 19 31 114 (box_795) (box_805)

private theorem box_807 : Fills 9 4 6 1 1 25 15 :=
  @Fills.splitA 4 5 4 6 0 1 1 10 15 8 7 (box_41.swap23) (box_475)

private theorem box_808 : Fills 9 4 12 3 3 45 13 :=
  @Fills.splitC 9 4 6 6 2 1 2 1 20 25 13 (box_304) (box_807)

private theorem box_809 : Fills 4 4 6 1 1 11 6 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275100931562839864211702068617523284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_810 : Fills 9 4 6 2 0 23 15 :=
  @Fills.splitA 4 5 4 6 1 1 0 11 12 6 9 (box_809) (box_462.swap23)

private theorem box_811 : Fills 4 4 6 0 4 8 8 :=
  check_sound (decodeTree 8 63 662995185316292492681797328703971328114874434950952188112684291887476507736756479848661079955246009211915063299616698647580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_812 : Fills 9 4 6 1 3 19 16 :=
  @Fills.splitA 4 5 4 6 0 1 3 8 11 8 8 (box_811) (box_303)

private theorem box_813 : Fills 9 4 12 3 3 42 14 :=
  @Fills.splitC 9 4 6 6 2 1 0 3 23 19 14 (box_810) (box_812)

private theorem box_814 : Fills 18 4 12 6 0 87 27 :=
  @Fills.splitA 9 9 4 12 3 3 0 45 42 13 14 (box_808) (box_813)

private theorem box_815 : Fills 4 8 6 2 6 8 12 :=
  @Fills.splitB 4 4 4 6 1 1 3 3 8 6 6 (box_42.swap23) (box_42.swap23)

private theorem box_816 : Fills 5 8 6 2 6 13 12 :=
  @Fills.splitB 5 4 4 6 1 1 3 3 13 6 6 (box_622) (box_622)

private theorem box_817 : Fills 9 8 6 4 4 21 24 :=
  @Fills.splitA 4 5 8 6 2 2 4 8 13 12 12 (box_815) (box_816)

private theorem box_818 : Fills 4 8 6 2 8 7 12 :=
  @Fills.splitB 4 4 4 6 1 1 4 4 7 6 6 (box_161.swap23) (box_161.swap23)

private theorem box_819 : Fills 5 4 6 1 5 13 5 :=
  check_sound (decodeTree 16 63 186797762872294993567709048910664999946559339566967293982278543947713862821414349967468164989578238151830827601549099744167910194924757044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_820 : Fills 5 8 6 3 7 11 11 :=
  @Fills.splitB 5 4 4 6 2 1 2 5 11 6 5 (box_45.swap23) (box_819)

private theorem box_821 : Fills 9 8 6 5 5 18 23 :=
  @Fills.splitA 4 5 8 6 2 3 5 7 11 12 11 (box_818) (box_820)

private theorem box_822 : Fills 9 8 12 9 9 39 19 :=
  @Fills.splitC 9 8 6 6 4 5 4 5 21 18 19 (box_817) (box_821)

private theorem box_823 : Fills 9 8 12 6 6 42 26 :=
  @Fills.splitC 9 8 6 6 3 3 3 3 21 21 26 (box_47.swap23) (box_47.swap23)

private theorem box_824 : Fills 9 16 12 15 15 33 45 :=
  @Fills.splitB 9 8 8 12 9 6 9 6 33 19 26 (box_822) (box_823)

private theorem box_825 : Fills 4 8 6 3 5 8 10 :=
  @Fills.splitB 4 4 4 6 2 1 3 2 8 4 6 (box_501) (box_497)

private theorem box_826 : Fills 5 8 6 3 5 10 14 :=
  @Fills.splitB 5 4 4 6 1 2 1 4 10 9 5 (box_462.swap23) (box_279.swap23)

private theorem box_827 : Fills 9 8 6 6 2 18 24 :=
  @Fills.splitA 4 5 8 6 3 3 2 8 10 10 14 (box_825) (box_826)

private theorem box_828 : Fills 4 4 6 1 5 7 6 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895350631578390942221780805319456822356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_829 : Fills 4 8 6 1 9 7 14 :=
  @Fills.splitB 4 4 4 6 0 1 4 5 7 8 6 (box_811) (box_828)

private theorem box_830 : Fills 9 8 6 3 7 18 27 :=
  @Fills.splitA 4 5 8 6 1 2 7 7 11 14 13 (box_829) (box_518)

private theorem box_831 : Fills 9 8 12 9 9 36 21 :=
  @Fills.splitC 9 8 6 6 6 3 2 7 18 18 21 (box_827) (box_830)

private theorem box_832 : Fills 4 8 6 2 4 9 12 :=
  @Fills.splitB 4 4 4 6 1 1 2 2 9 6 6 (box_497) (box_497)

private theorem box_833 : Fills 5 4 6 2 0 10 9 :=
  check_sound (decodeTree 8 63 42392151002225198528501625530293208306576233304503450732566497987553353325160122742234451803658325886535977948176473093918812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_834 : Fills 5 8 6 3 3 9 17 :=
  @Fills.splitB 5 4 4 6 2 1 0 3 9 9 8 (box_833) (box_303)

private theorem box_835 : Fills 9 8 6 5 1 18 29 :=
  @Fills.splitA 4 5 8 6 2 3 1 9 9 12 17 (box_832) (box_834)

private theorem box_836 : Fills 4 4 6 0 3 9 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033411822670838603355759923473628698946159644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_837 : Fills 4 8 6 0 6 9 16 :=
  @Fills.splitB 4 4 4 6 0 0 3 3 9 8 8 (box_836) (box_836)

private theorem box_838 : Fills 5 8 6 1 5 12 17 :=
  @Fills.splitB 5 4 4 6 1 0 1 4 12 9 8 (box_462.swap23) (box_517)

private theorem box_839 : Fills 9 8 6 1 5 21 33 :=
  @Fills.splitA 4 5 8 6 0 1 5 9 12 16 17 (box_837) (box_838)

private theorem box_840 : Fills 9 8 12 6 6 39 28 :=
  @Fills.splitC 9 8 6 6 5 1 1 5 18 21 28 (box_835) (box_839)

private theorem box_841 : Fills 9 16 12 15 15 30 49 :=
  @Fills.splitB 9 8 8 12 9 6 9 6 30 21 28 (box_831) (box_840)

private theorem box_842 : Fills 18 16 12 30 0 63 94 :=
  @Fills.splitA 9 9 16 12 15 15 0 33 30 45 49 (box_824) (box_841)

private theorem box_843 : Fills 18 20 12 36 0 57 121 :=
  @Fills.splitB 18 4 16 12 6 30 0 0 57 27 94 (box_814) (box_842)

private theorem box_844 : Fills 8 4 6 1 2 19 14 :=
  @Fills.splitA 4 4 4 6 0 1 2 9 10 8 6 (box_836) (box_497)

private theorem box_845 : Fills 8 4 6 1 1 21 14 :=
  @Fills.splitA 4 4 4 6 0 1 1 10 11 8 6 (box_41.swap23) (box_809)

private theorem box_846 : Fills 8 4 12 2 3 40 13 :=
  @Fills.splitC 8 4 6 6 1 1 2 1 19 21 13 (box_844) (box_845)

private theorem box_847 : Fills 10 4 6 2 0 27 16 :=
  @Fills.splitA 5 5 4 6 1 1 0 15 12 7 9 (box_475) (box_462.swap23)

private theorem box_848 : Fills 6 4 6 1 2 16 9 :=
  check_sound (decodeTree 16 63 186116351649499741664704839784172149615068512491573586322664355175435628676229261147517346482885713357172716272138321843713572310555889716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_849 : Fills 10 4 6 1 2 25 17 :=
  @Fills.splitA 4 6 4 6 0 1 2 9 16 8 9 (box_836) (box_848)

private theorem box_850 : Fills 10 4 12 3 2 52 15 :=
  @Fills.splitC 10 4 6 6 2 1 0 2 27 25 15 (box_847) (box_849)

private theorem box_851 : Fills 18 4 12 5 0 92 28 :=
  @Fills.splitA 8 10 4 12 2 3 0 40 52 13 15 (box_846) (box_850)

private theorem box_852 : Fills 4 4 6 0 1 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033417267188709338371175337467348156976586780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_853 : Fills 4 8 6 1 3 10 14 :=
  @Fills.splitB 4 4 4 6 0 1 1 2 10 8 6 (box_852) (box_497)

private theorem box_854 : Fills 5 4 6 0 0 15 10 :=
  check_sound (decodeTree 8 63 152787220221256475736398985409344103557723628762573277433784006967604865242107568751781695508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_855 : Fills 5 8 6 1 3 14 16 :=
  @Fills.splitB 5 4 4 6 0 1 0 3 14 10 6 (box_854) (box_622)

private theorem box_856 : Fills 9 8 6 2 2 24 30 :=
  @Fills.splitA 4 5 8 6 1 1 2 10 14 14 16 (box_853) (box_855)

private theorem box_857 : Fills 9 8 12 5 5 45 27 :=
  @Fills.splitC 9 8 6 6 2 3 2 3 24 21 27 (box_856) (box_47.swap23)

private theorem box_858 : Fills 9 8 12 8 8 42 20 :=
  @Fills.splitC 9 8 6 6 4 4 4 4 21 21 20 (box_817) (box_817)

private theorem box_859 : Fills 9 16 12 13 13 37 47 :=
  @Fills.splitB 9 8 8 12 5 8 5 8 37 27 20 (box_857) (box_858)

private theorem box_860 : Fills 4 8 6 2 2 10 12 :=
  @Fills.splitB 4 4 4 6 1 1 1 1 10 6 6 (box_809) (box_809)

private theorem box_861 : Fills 5 8 6 2 2 11 18 :=
  @Fills.splitB 5 4 4 6 1 1 1 1 11 9 9 (box_462.swap23) (box_462.swap23)

private theorem box_862 : Fills 9 8 6 4 0 21 30 :=
  @Fills.splitA 4 5 8 6 2 2 0 10 11 12 18 (box_860) (box_861)

private theorem box_863 : Fills 9 8 12 5 5 42 29 :=
  @Fills.splitC 9 8 6 6 4 1 0 5 21 21 29 (box_862) (box_839)

private theorem box_864 : Fills 4 8 6 1 7 8 14 :=
  @Fills.splitB 4 4 4 6 0 1 3 4 8 8 6 (box_836) (box_161.swap23)

private theorem box_865 : Fills 5 8 6 1 7 13 14 :=
  @Fills.splitB 5 4 4 6 0 1 2 5 13 9 5 (box_44.swap23) (box_819)

private theorem box_866 : Fills 9 8 6 2 6 21 28 :=
  @Fills.splitA 4 5 8 6 1 1 6 8 13 14 14 (box_864) (box_865)

private theorem box_867 : Fills 9 8 12 8 8 39 22 :=
  @Fills.splitC 9 8 6 6 6 2 2 6 18 21 22 (box_827) (box_866)

private theorem box_868 : Fills 9 16 12 13 13 34 51 :=
  @Fills.splitB 9 8 8 12 5 8 5 8 34 29 22 (box_863) (box_867)

private theorem box_869 : Fills 18 16 12 26 0 71 98 :=
  @Fills.splitA 9 9 16 12 13 13 0 37 34 47 51 (box_859) (box_868)

private theorem box_870 : Fills 18 20 12 31 0 66 126 :=
  @Fills.splitB 18 4 16 12 5 26 0 0 66 28 98 (box_851) (box_869)

private theorem box_871 : Fills 18 20 24 67 0 123 90 :=
  @Fills.splitC 18 20 12 12 36 31 0 0 57 66 90 (box_843) (box_870)

private theorem box_872 : Fills 18 20 28 79 0 142 78 :=
  @Fills.splitC 18 20 4 24 12 67 0 0 19 123 78 (box_806) (box_871)

private theorem box_873 : Fills 18 29 28 114 0 107 114 :=
  @Fills.splitB 18 9 20 28 35 79 0 0 107 36 78 (box_794) (box_872)

private theorem box_874 : Fills 18 57 28 221 0 0 229 :=
  @Fills.splitB 18 28 29 28 107 114 0 0 0 115 114 (box_760) (box_873)

private theorem box_875 : Fills 4 7 3 0 2 5 14 :=
  check_sound (decodeTree 8 63 24015406353703566714453539902649217457262030255120923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_876 : Fills 4 7 4 1 2 6 13 :=
  check_sound (decodeTree 8 63 45560530128906306395757342601150529762964901147540996500021516453529558955839349846231422424616064036012189644531835619139917804364315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_877 : Fills 4 7 7 1 4 11 13 :=
  @Fills.splitC 4 7 3 4 0 1 2 2 5 6 13 (box_875) (box_876)

private theorem box_878 : Fills 5 7 3 0 3 6 16 :=
  check_sound (decodeTree 16 63 11093399683012235055806619226995498247330124068518827100396146287706993583493476067788416072202101807643397708481668099457245839411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_879 : Fills 5 7 7 2 3 14 14 :=
  @Fills.splitC 5 7 3 4 0 2 3 0 6 8 14 (box_878) (box_431.swap23)

private theorem box_880 : Fills 9 7 7 3 2 25 27 :=
  @Fills.splitA 4 5 7 7 1 2 2 11 14 13 14 (box_877) (box_879)

private theorem box_881 : Fills 4 7 7 0 7 11 13 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402533375000955564376064752812994798373932973575849728860879682109739429396840713207309280179212908715814365921566114666975016671259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_882 : Fills 9 7 7 3 4 25 24 :=
  @Fills.splitA 4 5 7 7 0 3 4 11 14 13 11 (box_881) (box_754)

private theorem box_883 : Fills 9 14 7 6 6 22 51 :=
  @Fills.splitB 9 7 7 7 3 3 2 4 22 27 24 (box_880) (box_882)

private theorem box_884 : Fills 9 14 14 12 13 43 45 :=
  @Fills.splitC 9 14 7 7 6 6 6 7 22 21 45 (box_883) (box_729)

private theorem box_885 : Fills 4 7 3 1 2 4 12 :=
  check_sound (decodeTree 8 63 85240325089858410110170805088958570506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_886 : Fills 4 7 4 0 1 8 13 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066654715442657832333616788067326978952834393835590488646691166862605041832157194715541830281798588381683739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_887 : Fills 4 7 7 1 3 12 12 :=
  @Fills.splitC 4 7 3 4 1 0 2 1 4 8 12 (box_885) (box_886)

private theorem box_888 : Fills 5 7 3 1 2 5 16 :=
  check_sound (decodeTree 16 63 2720908950500085307020854600942794084467201335580802363527175563886357658721378141558676490642471716109528061722889393514545203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_889 : Fills 5 7 4 1 0 9 16 :=
  check_sound (decodeTree 8 63 2752369872221698302163502640988533702381735441823735429491902079898742896865178662515112247323302494315569243).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_890 : Fills 5 7 7 2 2 14 15 :=
  @Fills.splitC 5 7 3 4 1 1 2 0 5 9 15 (box_888) (box_889)

private theorem box_891 : Fills 9 7 7 3 1 26 27 :=
  @Fills.splitA 4 5 7 7 1 2 1 12 14 12 15 (box_887) (box_890)

private theorem box_892 : Fills 9 14 7 6 5 23 50 :=
  @Fills.splitB 9 7 7 7 3 3 1 4 23 27 23 (box_891) (box_755)

private theorem box_893 : Fills 9 14 14 13 12 43 43 :=
  @Fills.splitC 9 14 7 7 6 7 5 7 23 20 43 (box_892) (box_701)

private theorem box_894 : Fills 18 14 14 25 0 86 88 :=
  @Fills.splitA 9 9 14 14 12 13 0 43 43 45 43 (box_884) (box_893)

private theorem box_895 : Fills 18 28 14 53 0 58 169 :=
  @Fills.splitB 18 14 14 14 25 28 0 0 58 88 81 (box_894) (box_719.swap23)

private theorem box_896 : Fills 9 2 7 1 2 25 6 :=
  check_sound (decodeTree 16 63 12846007482229946414243384532594447897572610577074469700054889581966493760090155159853576072501474710412605269976582002753840684616331593225890652210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_897 : Fills 4 3 7 0 4 11 5 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479780035435217363703001817736099356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_898 : Fills 9 3 7 1 3 25 10 :=
  @Fills.splitA 4 5 3 7 0 1 3 11 14 5 5 (box_897) (box_738.swap23)

private theorem box_899 : Fills 3 7 7 1 2 6 12 :=
  check_sound (decodeTree 8 63 2913166434586413614512348888563248238183881557497709197026076008217480721044000479498516603338359676511794975173796475966567054700294684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_900 : Fills 6 7 3 0 0 9 21 :=
  check_sound (decodeTree 16 63 32423038922446453010451284890621927227340168238722132200266636299113241217765067492161929210664855788984671731950162427371775593263444007400672898195939577006082309684814026440755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_901 : Fills 6 7 4 2 1 8 19 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042015209455398896471886416270855012601910864124955490411923468617459060557063917046194756186926056132993975415387).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_902 : Fills 6 7 7 2 1 17 19 :=
  @Fills.splitC 6 7 3 4 0 2 0 1 9 8 19 (box_900) (box_901)

private theorem box_903 : Fills 9 7 7 3 0 23 31 :=
  @Fills.splitA 3 6 7 7 1 2 0 6 17 12 19 (box_899) (box_902)

private theorem box_904 : Fills 9 10 7 4 3 22 41 :=
  @Fills.splitB 9 3 7 7 1 3 3 0 22 10 31 (box_898) (box_903)

private theorem box_905 : Fills 9 12 7 5 5 21 47 :=
  @Fills.splitB 9 2 10 7 1 4 2 3 21 6 41 (box_896) (box_904)

private theorem box_906 : Fills 9 14 7 6 7 20 53 :=
  @Fills.splitB 9 2 12 7 1 5 2 5 20 6 47 (box_896) (box_905)

private theorem box_907 : Fills 4 7 4 1 1 5 15 :=
  check_sound (decodeTree 8 63 9239293225055608872280076089578828680392289867123947232482727896151317149005738679729455556493327356507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_908 : Fills 4 7 4 0 5 4 16 :=
  check_sound (decodeTree 8 63 45560508479901731998869744091298035984352723659788915204780288282659528793413503699204542905498012243553841296084293809198074895692827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_909 : Fills 4 7 8 1 6 9 15 :=
  @Fills.splitC 4 7 4 4 1 0 1 5 5 4 15 (box_907) (box_908)

private theorem box_910 : Fills 5 7 4 4 1 5 11 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324539480768848814336220860400159449194175102664682054247517880168247060443715203640710438283986494686537265371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_911 : Fills 5 7 8 4 3 15 11 :=
  @Fills.splitC 5 7 4 4 0 4 2 1 10 5 11 (box_483) (box_910)

private theorem box_912 : Fills 9 7 8 5 2 24 26 :=
  @Fills.splitA 4 5 7 8 1 4 2 9 15 15 11 (box_909) (box_911)

private theorem box_913 : Fills 4 3 8 0 3 12 6 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134300721444901306795900256237839336996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_914 : Fills 4 4 8 0 6 12 7 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409816788447389937844577039682195220756708875329286696902827020666783798706447068506482212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_915 : Fills 4 7 8 0 9 12 13 :=
  @Fills.splitB 4 3 4 8 0 0 3 6 12 6 7 (box_913) (box_914)

private theorem box_916 : Fills 5 7 4 2 5 5 13 :=
  check_sound (decodeTree 16 63 80635695859495597129999422703156883977679265700451001819187589761257816401795563816194712948513626350460096919614980682138503245919906121708794734032090091320051829224419691938353467554833944694233825280307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_917 : Fills 5 7 8 2 7 15 13 :=
  @Fills.splitC 5 7 4 4 0 2 2 5 10 5 13 (box_483) (box_916)

private theorem box_918 : Fills 9 7 8 2 7 27 26 :=
  @Fills.splitA 4 5 7 8 0 2 7 12 15 13 13 (box_915) (box_917)

private theorem box_919 : Fills 9 14 8 7 9 22 52 :=
  @Fills.splitB 9 7 7 8 5 2 2 7 22 26 26 (box_912) (box_918)

private theorem box_920 : Fills 9 14 15 13 16 42 46 :=
  @Fills.splitC 9 14 7 8 6 7 7 9 20 22 46 (box_906) (box_919)

private theorem box_921 : Fills 5 3 7 2 2 16 3 :=
  check_sound (decodeTree 16 63 153958709587280650408430550558139418337396214631954144237936033869472196370895140448125580540543373313035643388212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_922 : Fills 5 8 7 2 5 16 13 :=
  @Fills.splitB 5 3 5 7 2 0 2 3 16 3 10 (box_921) (box_747.swap23)

private theorem box_923 : Fills 9 8 7 4 3 25 27 :=
  @Fills.splitA 4 5 8 7 2 2 3 9 16 14 13 (box_724) (box_922)

private theorem box_924 : Fills 9 14 7 7 7 22 45 :=
  @Fills.splitB 9 6 8 7 3 4 4 3 22 18 27 (box_271.swap23) (box_923)

private theorem box_925 : Fills 4 7 8 1 5 13 12 :=
  @Fills.splitC 4 7 4 4 0 1 1 4 8 5 12 (box_886) (box_481)

private theorem box_926 : Fills 5 3 4 0 0 12 6 :=
  check_sound (decodeTree 8 63 863985335881596877910718283665437305964028290944490529165065197336594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_927 : Fills 5 4 4 0 0 12 8 :=
  check_sound (decodeTree 8 63 280379271580853333288650395457244611917532293434068643406900930801569085877250206248225652746679371794).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_928 : Fills 5 7 4 0 0 12 14 :=
  @Fills.splitB 5 3 4 4 0 0 0 0 12 6 8 (box_926) (box_927)

private theorem box_929 : Fills 5 7 8 1 5 19 13 :=
  @Fills.splitC 5 7 4 4 0 1 0 5 12 7 13 (box_928) (box_597.swap23)

private theorem box_930 : Fills 9 7 8 2 4 32 25 :=
  @Fills.splitA 4 5 7 8 1 1 4 13 19 12 13 (box_925) (box_929)

private theorem box_931 : Fills 4 7 4 2 1 6 10 :=
  check_sound (decodeTree 8 63 84407608886450191791890875028249104980264558905496241182617346992482897579316806636087955858399892303482275995895024214043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_932 : Fills 4 7 8 3 6 11 9 :=
  @Fills.splitC 4 7 4 4 2 1 1 5 6 5 9 (box_931) (box_582.swap23)

private theorem box_933 : Fills 5 7 4 2 1 9 11 :=
  check_sound (decodeTree 8 63 27391836932604201927119742524595978817904883934688970521065207360218002894404458930531117317723340324932332166868552253352882105321471338021817828000747611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_934 : Fills 5 7 4 2 4 7 11 :=
  check_sound (decodeTree 8 63 3130145579044656680595950495056901179344922320364037410234446997550599774889795431005401178627604949332349850563826693989498825967915805788685403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_935 : Fills 5 7 8 4 5 16 9 :=
  @Fills.splitC 5 7 4 4 2 2 1 4 9 7 9 (box_933) (box_934)

private theorem box_936 : Fills 9 7 8 7 2 27 18 :=
  @Fills.splitA 4 5 7 8 3 4 2 11 16 9 9 (box_932) (box_935)

private theorem box_937 : Fills 9 14 8 9 6 25 43 :=
  @Fills.splitB 9 7 7 8 2 7 4 2 25 25 18 (box_930) (box_936)

private theorem box_938 : Fills 9 14 15 16 13 47 36 :=
  @Fills.splitC 9 14 7 8 7 9 7 6 22 25 36 (box_924) (box_937)

private theorem box_939 : Fills 18 14 15 29 0 89 82 :=
  @Fills.splitA 9 9 14 15 13 16 0 42 47 46 36 (box_920) (box_938)

private theorem box_940 : Fills 18 28 15 58 0 60 164 :=
  @Fills.splitB 18 14 14 15 29 29 0 0 60 82 82 (box_939) (box_939)

private theorem box_941 : Fills 18 28 29 111 0 118 111 :=
  @Fills.splitC 18 28 14 15 53 58 0 0 58 60 111 (box_895) (box_940)

private theorem box_942 : Fills 18 14 14 28 0 82 82 :=
  @Fills.splitA 9 9 14 14 14 14 0 41 41 41 41 (box_718) (box_718)

private theorem box_943 : Fills 9 8 14 9 8 46 22 :=
  @Fills.splitC 9 8 7 7 4 5 4 4 24 22 22 (box_599) (box_716)

private theorem box_944 : Fills 9 15 14 15 15 40 44 :=
  @Fills.splitB 9 7 8 14 6 9 7 8 40 22 22 (box_709.swap23) (box_943)

private theorem box_945 : Fills 18 15 14 30 0 80 88 :=
  @Fills.splitA 9 9 15 14 15 15 0 40 40 44 44 (box_944) (box_944)

private theorem box_946 : Fills 18 29 14 58 0 52 170 :=
  @Fills.splitB 18 14 15 14 28 30 0 0 52 82 88 (box_942) (box_945)

private theorem box_947 : Fills 9 7 8 5 3 25 24 :=
  @Fills.splitA 4 5 7 8 2 3 3 10 15 12 12 (box_594.swap23) (box_585.swap23)

private theorem box_948 : Fills 5 7 8 0 8 16 16 :=
  @Fills.splitC 5 7 4 4 0 0 4 4 8 8 16 (box_726.swap23) (box_726.swap23)

private theorem box_949 : Fills 9 7 8 1 7 29 27 :=
  @Fills.splitA 4 5 7 8 1 0 7 13 16 11 16 (box_583.swap23) (box_948)

private theorem box_950 : Fills 9 14 8 6 10 24 51 :=
  @Fills.splitB 9 7 7 8 5 1 3 7 24 24 27 (box_947) (box_949)

private theorem box_951 : Fills 9 14 15 12 17 45 45 :=
  @Fills.splitC 9 14 7 8 6 6 7 10 21 24 45 (box_729) (box_950)

private theorem box_952 : Fills 4 7 3 0 3 6 10 :=
  check_sound (decodeTree 8 63 29729732321230981705623416994190292644312011965604576702732066147413924348780571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_953 : Fills 4 7 4 1 7 5 9 :=
  check_sound (decodeTree 8 63 45560530134277365653240812366340994770258307308047755006896373030917947101461753120853245987097566819164949051235331600150871625315931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_954 : Fills 4 7 7 1 10 11 9 :=
  @Fills.splitC 4 7 3 4 0 1 3 7 6 5 9 (box_952) (box_953)

private theorem box_955 : Fills 5 7 4 2 6 6 10 :=
  check_sound (decodeTree 8 63 398614108458236046813210306780212644925111513797744957570444401891612801378924870610988659876201371308822719098563685392035351347470271957787227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_956 : Fills 5 7 7 3 8 13 9 :=
  @Fills.splitC 5 7 3 4 1 2 2 6 7 6 9 (box_264) (box_955)

private theorem box_957 : Fills 9 7 7 4 7 24 18 :=
  @Fills.splitA 4 5 7 7 1 3 7 11 13 9 9 (box_954) (box_956)

private theorem box_958 : Fills 9 10 7 6 7 22 29 :=
  @Fills.splitB 9 3 7 7 2 4 0 7 22 11 18 (box_677) (box_957)

private theorem box_959 : Fills 9 14 7 8 7 20 45 :=
  @Fills.splitB 9 4 10 7 2 6 0 7 20 16 29 (box_432) (box_958)

private theorem box_960 : Fills 4 7 4 1 2 5 14 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919971053277710771643169017188255590379819414736134006209824079377229290168849443290853560923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_961 : Fills 4 7 8 2 4 10 13 :=
  @Fills.splitC 4 7 4 4 1 1 2 2 5 5 13 (box_960) (box_960)

private theorem box_962 : Fills 5 7 8 4 2 18 9 :=
  @Fills.splitC 5 7 4 4 2 2 1 1 9 9 9 (box_933) (box_933)

private theorem box_963 : Fills 9 7 8 6 0 28 22 :=
  @Fills.splitA 4 5 7 8 2 4 0 10 18 13 9 (box_961) (box_962)

private theorem box_964 : Fills 5 7 4 1 3 9 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828906319232942389513694641327371595880006761645722915867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_965 : Fills 5 7 8 2 6 18 11 :=
  @Fills.splitC 5 7 4 4 1 1 3 3 9 9 11 (box_964) (box_964)

private theorem box_966 : Fills 9 7 8 3 5 31 22 :=
  @Fills.splitA 4 5 7 8 1 2 5 13 18 11 11 (box_583.swap23) (box_965)

private theorem box_967 : Fills 9 14 8 9 5 25 44 :=
  @Fills.splitB 9 7 7 8 6 3 0 5 25 22 22 (box_963) (box_966)

private theorem box_968 : Fills 9 14 15 17 12 45 36 :=
  @Fills.splitC 9 14 7 8 8 9 7 5 20 25 36 (box_959) (box_967)

private theorem box_969 : Fills 18 14 15 29 0 90 81 :=
  @Fills.splitA 9 9 14 15 12 17 0 45 45 45 36 (box_951) (box_968)

private theorem box_970 : Fills 6 7 3 1 1 7 19 :=
  check_sound (decodeTree 16 63 43336185251451117649027686615390190778693027007328094292463331011183772043651953789695575908748466795295619112118760926605742131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_971 : Fills 6 3 4 0 1 10 9 :=
  check_sound (decodeTree 8 63 402536012227723008972468941005880396896381214088725271307802).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_972 : Fills 6 7 4 0 3 10 20 :=
  @Fills.splitB 6 3 4 4 0 0 1 2 10 9 11 (box_971) (box_650)

private theorem box_973 : Fills 6 7 7 1 4 17 19 :=
  @Fills.splitC 6 7 3 4 1 0 1 3 7 10 19 (box_970) (box_972)

private theorem box_974 : Fills 6 4 7 2 3 16 8 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409815938292607388566688750939643978657012859052179397519138363411368295589468336003314268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_975 : Fills 6 8 7 4 6 14 16 :=
  @Fills.splitB 6 4 4 7 2 2 3 3 14 8 8 (box_974) (box_974)

private theorem box_976 : Fills 6 15 7 5 10 13 35 :=
  @Fills.splitB 6 7 8 7 1 4 4 6 13 19 16 (box_973) (box_975)

private theorem box_977 : Fills 6 7 4 1 2 10 18 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534892281291884160894932228848558103780967348868678928937627879588192969700251264910518604859798555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_978 : Fills 6 7 4 1 3 9 18 :=
  @Fills.splitB 6 3 4 4 0 1 1 2 9 9 9 (box_971) (box_651)

private theorem box_979 : Fills 6 7 8 2 5 19 17 :=
  @Fills.splitC 6 7 4 4 1 1 2 3 10 9 17 (box_977) (box_978)

private theorem box_980 : Fills 6 15 8 5 11 16 35 :=
  @Fills.splitB 6 7 8 8 2 3 5 6 16 17 18 (box_979) (box_653)

private theorem box_981 : Fills 6 15 15 10 21 29 30 :=
  @Fills.splitC 6 15 7 8 5 5 10 11 13 16 30 (box_976) (box_980)

private theorem box_982 : Fills 12 7 2 1 1 9 37 :=
  check_sound (decodeTree 32 63 277274328335715871185367281182142434534316990986545398386107975512574314822304853807932424523124616218493651952641868392241588706361975147494549537385086948710305240256837767923761078446016040831609995659945260744020891429380809808655229938087133599664835726806289508527636674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_983 : Fills 6 8 2 1 2 4 19 :=
  check_sound (decodeTree 16 63 45638145884861932318506923968750410540945757919897436471804994638460553140750088660804660322239875992996876336928013342562937821925443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_984 : Fills 12 8 2 2 1 8 38 :=
  @Fills.splitA 6 6 8 2 1 1 1 4 4 19 19 (box_983) (box_983)

private theorem box_985 : Fills 12 15 2 3 2 7 75 :=
  @Fills.splitB 12 7 8 2 1 2 1 1 7 37 38 (box_982) (box_984)

private theorem box_986 : Fills 6 7 6 2 4 14 16 :=
  check_sound (decodeTree 16 63 1168271273922912553303729484941985586554652622989295676939371789280542648990067401683898624778676504037882761804052708338159668461495935526559349263913104192972862463552390754936537551707340021811).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_987 : Fills 6 3 6 0 2 14 9 :=
  check_sound (decodeTree 8 63 6295515698004184868660365618030760278947578760885470851612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_988 : Fills 6 4 6 1 3 13 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854199027659707601161928114226742006206754709400924319801674513334699451034364706113040320909844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_989 : Fills 6 7 6 1 5 13 19 :=
  @Fills.splitB 6 3 4 6 0 1 2 3 13 9 10 (box_987) (box_988)

private theorem box_990 : Fills 12 7 6 3 3 27 35 :=
  @Fills.splitA 6 6 7 6 2 1 3 14 13 16 19 (box_986) (box_989)

private theorem box_991 : Fills 7 4 3 0 2 7 14 :=
  check_sound (decodeTree 8 63 29729732321230981705622632142832498239558127116170553100716634233241331514861082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_992 : Fills 7 4 4 0 0 14 14 :=
  check_sound (decodeTree 8 63 140394222846752187891399312738097628567698247741573684389653065215920893188882712930441236882039401498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_993 : Fills 7 4 7 0 2 21 14 :=
  @Fills.splitC 7 4 3 4 0 0 2 0 7 14 14 (box_991) (box_992)

private theorem box_994 : Fills 7 7 7 0 4 21 24 :=
  @Fills.splitB 7 3 4 7 0 0 2 2 21 10 14 (box_676) (box_993)

private theorem box_995 : Fills 12 7 7 3 1 37 35 :=
  @Fills.splitA 5 7 7 7 3 0 1 16 21 11 24 (box_733) (box_994)

private theorem box_996 : Fills 12 7 13 6 4 64 32 :=
  @Fills.splitC 12 7 6 7 3 3 3 1 27 37 32 (box_990) (box_995)

private theorem box_997 : Fills 6 4 6 3 2 15 5 :=
  check_sound (decodeTree 16 63 727060540579653451133841708735163038013501343414144720295247469204029839432723185838287531462867762006465555601682286456233106273206836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_998 : Fills 6 4 6 0 2 18 10 :=
  check_sound (decodeTree 16 63 57602792187177698490000374737933640287570758947184175788528370944064497784165005549326427115358358177668809334480986023391394081962746626692959817108112039790317620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_999 : Fills 6 8 6 3 4 15 15 :=
  @Fills.splitB 6 4 4 6 3 0 2 2 15 5 10 (box_997) (box_998)

private theorem box_1000 : Fills 6 4 6 3 2 12 7 :=
  check_sound (decodeTree 8 63 8976853977785801969611604675118786984115010555642279883389996377015246194420498502697315430229219299996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1001 : Fills 6 4 6 0 2 15 12 :=
  check_sound (decodeTree 16 63 14745657481808645582104547005283577799527547724407811065908697047499506185233198003271173009303862567538617055337003711042712327667242559822048024113351603358966284340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1002 : Fills 6 8 6 3 4 12 19 :=
  @Fills.splitB 6 4 4 6 3 0 2 2 12 7 12 (box_1000) (box_1001)

private theorem box_1003 : Fills 12 8 6 6 1 27 34 :=
  @Fills.splitA 6 6 8 6 3 3 1 15 12 15 19 (box_999) (box_1002)

private theorem box_1004 : Fills 6 4 3 0 0 9 12 :=
  check_sound (decodeTree 16 63 18350789702623908523216865444116885809411085967974851080348387413488307547218997188931992133350696423010354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1005 : Fills 6 4 4 0 2 9 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789754973261827394582834988562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1006 : Fills 6 4 7 0 2 18 12 :=
  @Fills.splitC 6 4 3 4 0 0 0 2 9 9 12 (box_1004) (box_1005)

private theorem box_1007 : Fills 6 4 7 1 6 17 7 :=
  check_sound (decodeTree 16 63 361584101106922267624442846256070026662741969912423026184975129397225149344306539137524550340637507083070663804077313305970836449133446861059429553653907357238088315036416683166648229364898096260561022376580557251669467188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1008 : Fills 6 8 7 1 8 17 19 :=
  @Fills.splitB 6 4 4 7 0 1 2 6 17 12 7 (box_1006) (box_1007)

private theorem box_1009 : Fills 6 4 3 1 0 7 11 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593753178085615812566451860562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1010 : Fills 6 4 7 2 0 17 10 :=
  @Fills.splitC 6 4 3 4 1 1 0 0 7 10 10 (box_1009) (box_647)

private theorem box_1011 : Fills 6 4 3 1 2 7 7 :=
  check_sound (decodeTree 8 63 6295494683995964954375627966036644627636512978085163408410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1012 : Fills 6 4 4 2 2 9 6 :=
  check_sound (decodeTree 8 63 321988443187499728049784929455524932784381756636722693604418599892109471874814114456416970802170169657235498011875354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1013 : Fills 6 4 7 3 4 16 5 :=
  @Fills.splitC 6 4 3 4 1 2 2 2 7 9 5 (box_1011) (box_1012)

private theorem box_1014 : Fills 6 8 7 5 4 14 15 :=
  @Fills.splitB 6 4 4 7 2 3 0 4 14 10 5 (box_1010) (box_1013)

private theorem box_1015 : Fills 12 8 7 6 3 31 34 :=
  @Fills.splitA 6 6 8 7 1 5 3 17 14 19 15 (box_1008) (box_1014)

private theorem box_1016 : Fills 12 8 13 12 4 58 28 :=
  @Fills.splitC 12 8 6 7 6 6 1 3 27 31 28 (box_1003) (box_1015)

private theorem box_1017 : Fills 12 15 13 18 8 52 60 :=
  @Fills.splitB 12 7 8 13 6 12 4 4 52 32 28 (box_996) (box_1016)

private theorem box_1018 : Fills 12 15 15 21 10 59 57 :=
  @Fills.splitC 12 15 2 13 3 18 2 8 7 52 57 (box_985) (box_1017)

private theorem box_1019 : Fills 18 15 15 31 0 88 87 :=
  @Fills.splitA 6 12 15 15 10 21 0 29 59 30 57 (box_981) (box_1018)

private theorem box_1020 : Fills 18 29 15 60 0 59 168 :=
  @Fills.splitB 18 14 15 15 29 31 0 0 59 81 87 (box_969) (box_1019)

private theorem box_1021 : Fills 18 29 29 118 0 111 110 :=
  @Fills.splitC 18 29 14 15 58 60 0 0 52 59 110 (box_946) (box_1020)

private theorem box_1022 : Fills 18 57 29 229 0 0 221 :=
  @Fills.splitB 18 28 29 29 111 118 0 0 0 111 110 (box_941) (box_1021)

private theorem box_1023 : Fills 18 57 57 450 0 0 0 :=
  @Fills.splitC 18 57 28 29 221 229 0 0 0 0 0 (box_874) (box_1022)

private theorem box_1024 : Fills 2 7 5 0 1 5 7 :=
  check_sound (decodeTree 8 63 7793470949616774468238328306045860555085396316380761388514690634301425900729127284763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1025 : Fills 2 7 5 1 4 3 6 :=
  check_sound (decodeTree 8 63 994129826826722720020417320233209532592241750846092733025698204712729437587360068635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1026 : Fills 2 7 10 1 5 8 6 :=
  @Fills.splitC 2 7 5 5 0 1 1 4 5 3 6 (box_1024) (box_1025)

private theorem box_1027 : Fills 2 8 4 0 2 4 7 :=
  check_sound (decodeTree 8 63 29722396083155316653736972656305425419043747290047077293647100999963979488575523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1028 : Fills 2 8 6 1 7 4 6 :=
  check_sound (decodeTree 8 63 84571212624824968598853970345290978904186675659732948252939991552436263997485355768104190103893795574158292931777605024291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1029 : Fills 2 8 10 1 9 8 6 :=
  @Fills.splitC 2 8 4 6 0 1 2 7 4 4 6 (box_1027) (box_1028)

private theorem box_1030 : Fills 2 15 10 2 14 7 12 :=
  @Fills.splitB 2 7 8 10 1 1 5 9 7 6 6 (box_1026) (box_1029)

private theorem box_1031 : Fills 2 16 10 2 18 7 12 :=
  @Fills.splitB 2 8 8 10 1 1 9 9 7 6 6 (box_1029) (box_1029)

private theorem box_1032 : Fills 2 31 10 4 32 5 24 :=
  @Fills.splitB 2 15 16 10 2 2 14 18 5 12 12 (box_1030) (box_1031)

private theorem box_1033 : Fills 2 7 5 0 2 5 7 :=
  check_sound (decodeTree 8 63 7793470949616774468238328306045860555085396316380761388514690634301425900729127285275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1034 : Fills 2 7 6 1 4 4 6 :=
  check_sound (decodeTree 8 63 17908650870618896639345481346653273475632043882018852344229487374721004465551186232130089429966402587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1035 : Fills 2 7 11 1 6 9 6 :=
  @Fills.splitC 2 7 5 6 0 1 2 4 5 4 6 (box_1033) (box_1034)

private theorem box_1036 : Fills 2 8 5 0 3 5 7 :=
  check_sound (decodeTree 8 63 140394691458467564404201900718384428499413483823265959162377455981361807160564861062288947339651069475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1037 : Fills 2 8 11 1 10 9 6 :=
  @Fills.splitC 2 8 5 6 0 1 3 7 5 4 6 (box_1036) (box_1028)

private theorem box_1038 : Fills 2 15 11 2 16 8 12 :=
  @Fills.splitB 2 7 8 11 1 1 6 10 8 6 6 (box_1035) (box_1037)

private theorem box_1039 : Fills 2 8 5 1 3 4 6 :=
  check_sound (decodeTree 8 63 140394691458467564404201900718384428499413483823265959162377455981361807160564861062288947339651069475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1040 : Fills 2 8 11 2 10 8 5 :=
  @Fills.splitC 2 8 5 6 1 1 3 7 4 4 5 (box_1039) (box_1028)

private theorem box_1041 : Fills 2 15 11 3 16 7 11 :=
  @Fills.splitB 2 7 8 11 1 2 6 10 7 6 5 (box_1035) (box_1040)

private theorem box_1042 : Fills 2 15 22 5 32 15 9 :=
  @Fills.splitC 2 15 11 11 2 3 16 16 8 7 9 (box_1038) (box_1041)

private theorem box_1043 : Fills 2 7 4 0 2 4 6 :=
  check_sound (decodeTree 8 63 432517788186019121403470819587607190173639500219950626846694663925787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1044 : Fills 2 7 7 1 7 5 5 :=
  check_sound (decodeTree 8 63 84571212624824968598853970345290755452465477328162523160242062736602639837098184320561396374674041198056327911205092827668).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1045 : Fills 2 7 11 1 9 9 5 :=
  @Fills.splitC 2 7 4 7 0 1 2 7 4 5 5 (box_1043) (box_1044)

private theorem box_1046 : Fills 2 9 4 0 2 4 8 :=
  check_sound (decodeTree 8 63 2042514323482791444866430392891606171424601997913846563592457870607829237602011235677257763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1047 : Fills 2 9 7 1 8 5 7 :=
  check_sound (decodeTree 8 63 7180793453642812394806695600611495337240303691253802712674627231427274912144095532426254332285472363471080382026885942347156075260613280508347911773335430513699).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1048 : Fills 2 9 11 1 10 9 7 :=
  @Fills.splitC 2 9 4 7 0 1 2 8 4 5 7 (box_1046) (box_1047)

private theorem box_1049 : Fills 2 16 11 2 19 8 12 :=
  @Fills.splitB 2 7 9 11 1 1 9 10 8 5 7 (box_1045) (box_1048)

private theorem box_1050 : Fills 2 9 4 1 2 3 7 :=
  check_sound (decodeTree 8 63 260107844190116119381540415533400280504567153456152344285834977422745600309091617766785059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1051 : Fills 2 9 11 2 10 8 6 :=
  @Fills.splitC 2 9 4 7 1 1 2 8 3 5 6 (box_1050) (box_1047)

private theorem box_1052 : Fills 2 16 11 3 19 7 11 :=
  @Fills.splitB 2 7 9 11 1 2 9 10 7 5 6 (box_1045) (box_1051)

private theorem box_1053 : Fills 2 16 22 5 38 15 9 :=
  @Fills.splitC 2 16 11 11 2 3 19 19 8 7 9 (box_1049) (box_1052)

private theorem box_1054 : Fills 2 31 22 10 70 10 18 :=
  @Fills.splitB 2 15 16 22 5 5 32 38 10 9 9 (box_1042) (box_1053)

private theorem box_1055 : Fills 2 31 32 14 102 15 14 :=
  @Fills.splitC 2 31 10 22 4 10 32 70 5 10 14 (box_1032) (box_1054)

private theorem box_1056 : Fills 2 2 32 2 3 27 0 :=
  check_sound (decodeTree 32 63 277282781047954989495666092403105869311711100703919348500057335094398417074962848118449289685726201299779239910901316541051303958328953765056135082978821023909420970399584824918102872538989790227287046692323258388019773185962948959204745023324414213690725149405129892569351684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1057 : Fills 2 32 10 4 36 5 24 :=
  @Fills.splitB 2 16 16 10 2 2 18 18 5 12 12 (box_1031) (box_1031)

private theorem box_1058 : Fills 2 16 22 4 38 16 10 :=
  @Fills.splitC 2 16 11 11 2 2 19 19 8 8 10 (box_1049) (box_1049)

private theorem box_1059 : Fills 2 32 22 9 76 11 19 :=
  @Fills.splitB 2 16 16 22 4 5 38 38 11 10 9 (box_1058) (box_1053)

private theorem box_1060 : Fills 2 32 32 13 112 16 15 :=
  @Fills.splitC 2 32 10 22 4 9 36 76 5 11 15 (box_1057) (box_1059)

private theorem box_1061 : Fills 2 34 32 15 115 14 15 :=
  @Fills.splitB 2 2 32 32 2 13 3 112 14 0 15 (box_1056) (box_1060)

private theorem box_1062 : Fills 2 65 32 29 217 0 29 :=
  @Fills.splitB 2 31 34 32 14 15 102 115 0 14 15 (box_1055) (box_1061)

private theorem box_1063 : Fills 2 2 16 1 2 13 1 :=
  check_sound (decodeTree 16 63 576174369111527535154296581925038854794655283426190604182136289633381683422644332705144453560365560041604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1064 : Fills 2 2 17 1 2 14 1 :=
  check_sound (decodeTree 16 63 9666610447491276640288805831259850512543192153080637395076027836921009681714197107758948045065735705016328982660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1065 : Fills 2 2 33 2 4 27 0 :=
  @Fills.splitC 2 2 16 17 1 1 2 2 13 14 0 (box_1063) (box_1064)

private theorem box_1066 : Fills 2 5 8 0 4 8 4 :=
  check_sound (decodeTree 8 63 140360515535522465191838490011678070066886964973699698738331768687519122491932191968568765594297025572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1067 : Fills 2 5 8 0 9 6 4 :=
  check_sound (decodeTree 8 63 35407190535271607610797302212757499751617150747632224333215910210573635191340200353063194549558035492).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1068 : Fills 2 5 16 0 13 14 4 :=
  @Fills.splitC 2 5 8 8 0 0 4 9 8 6 4 (box_1066) (box_1067)

private theorem box_1069 : Fills 2 5 8 0 7 7 4 :=
  check_sound (decodeTree 8 63 140360515535522465191838490011678070066886964973699698009008197714773623271148061579876750902730275364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1070 : Fills 2 5 9 0 7 8 4 :=
  check_sound (decodeTree 8 63 9645501182014163751962498572488554307644769290299975734951962999050746119739056680082694691448270558722225980452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1071 : Fills 2 5 17 0 14 15 4 :=
  @Fills.splitC 2 5 8 9 0 0 7 7 7 8 4 (box_1069) (box_1070)

private theorem box_1072 : Fills 2 5 33 0 27 29 4 :=
  @Fills.splitC 2 5 16 17 0 0 13 14 14 15 4 (box_1068) (box_1071)

private theorem box_1073 : Fills 2 8 8 0 8 7 7 :=
  check_sound (decodeTree 8 63 14785237341370710088451297842090126033333501188840901497991337289516409428471002566505478917119359240054258175436978311537358473363607876314623193125257090725871469604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1074 : Fills 2 8 8 0 12 7 6 :=
  check_sound (decodeTree 8 63 14785237341370710088451297842090126033333501188835582227154787338844895925255468987591272463717645865172764377375451276837201241133559982790825622725465841094410487844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1075 : Fills 2 16 8 0 20 7 13 :=
  @Fills.splitB 2 8 8 8 0 0 8 12 7 7 6 (box_1073) (box_1074)

private theorem box_1076 : Fills 2 16 16 0 40 14 13 :=
  @Fills.splitC 2 16 8 8 0 0 20 20 7 7 13 (box_1075) (box_1075)

private theorem box_1077 : Fills 2 32 16 0 80 14 26 :=
  @Fills.splitB 2 16 16 16 0 0 40 40 14 13 13 (box_1076) (box_1076)

private theorem box_1078 : Fills 2 4 8 0 6 7 3 :=
  check_sound (decodeTree 8 63 29729633081507383209154574377897708369963305009729958844331636656595929448203300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1079 : Fills 2 6 8 0 7 7 5 :=
  check_sound (decodeTree 8 63 662833794083255420507319947309405635329193794898654512139086827863904051417240658663039802638364404288844411665345206139428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1080 : Fills 2 10 8 0 13 7 8 :=
  @Fills.splitB 2 4 6 8 0 0 6 7 7 3 5 (box_1078) (box_1079)

private theorem box_1081 : Fills 2 10 9 0 14 8 8 :=
  @Fills.splitB 2 5 5 9 0 0 7 7 8 4 4 (box_1070) (box_1070)

private theorem box_1082 : Fills 2 10 17 0 27 15 8 :=
  @Fills.splitC 2 10 8 9 0 0 13 14 7 8 8 (box_1080) (box_1081)

private theorem box_1083 : Fills 2 11 2 0 2 2 9 :=
  check_sound (decodeTree 8 63 24009640487276287420987809912708128390634973017260587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1084 : Fills 2 3 9 0 3 7 3 :=
  check_sound (decodeTree 8 63 1556510947221986590335721467023649406122926830290354212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1085 : Fills 2 8 4 0 8 3 6 :=
  check_sound (decodeTree 8 63 29729633081507383209154574377897708369963315643543308549881708465814876801611811).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1086 : Fills 2 8 9 0 17 7 6 :=
  @Fills.splitC 2 8 4 5 0 0 8 9 3 4 6 (box_1085) (box_1067.swap23)

private theorem box_1087 : Fills 2 11 9 0 20 7 9 :=
  @Fills.splitB 2 3 8 9 0 0 3 17 7 3 6 (box_1084) (box_1086)

private theorem box_1088 : Fills 2 11 11 0 22 9 9 :=
  @Fills.splitC 2 11 2 9 0 0 2 20 2 7 9 (box_1083) (box_1087)

private theorem box_1089 : Fills 2 11 13 0 24 11 9 :=
  @Fills.splitC 2 11 2 11 0 0 2 22 2 9 9 (box_1083) (box_1088)

private theorem box_1090 : Fills 2 11 15 0 26 13 9 :=
  @Fills.splitC 2 11 2 13 0 0 2 24 2 11 9 (box_1083) (box_1089)

private theorem box_1091 : Fills 2 11 17 0 28 15 9 :=
  @Fills.splitC 2 11 2 15 0 0 2 26 2 13 9 (box_1083) (box_1090)

private theorem box_1092 : Fills 2 8 5 1 9 3 5 :=
  check_sound (decodeTree 8 63 17908650870427925487850399879803920422037043313267108970262838832932524518565478480229856343921148963).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1093 : Fills 2 8 9 1 17 6 5 :=
  @Fills.splitC 2 8 4 5 0 1 8 9 3 3 5 (box_1085) (box_1092)

private theorem box_1094 : Fills 2 11 9 1 20 6 8 :=
  @Fills.splitB 2 3 8 9 0 1 3 17 6 3 5 (box_1084) (box_1093)

private theorem box_1095 : Fills 2 11 11 1 22 8 8 :=
  @Fills.splitC 2 11 2 9 0 1 2 20 2 6 8 (box_1083) (box_1094)

private theorem box_1096 : Fills 2 11 13 1 24 10 8 :=
  @Fills.splitC 2 11 2 11 0 1 2 22 2 8 8 (box_1083) (box_1095)

private theorem box_1097 : Fills 2 11 15 1 26 12 8 :=
  @Fills.splitC 2 11 2 13 0 1 2 24 2 10 8 (box_1083) (box_1096)

private theorem box_1098 : Fills 2 11 17 1 28 14 8 :=
  @Fills.splitC 2 11 2 15 0 1 2 26 2 12 8 (box_1083) (box_1097)

private theorem box_1099 : Fills 2 22 17 1 56 14 17 :=
  @Fills.splitB 2 11 11 17 0 1 28 28 14 9 8 (box_1091) (box_1098)

private theorem box_1100 : Fills 2 32 17 1 83 14 25 :=
  @Fills.splitB 2 10 22 17 0 1 27 56 14 8 17 (box_1082) (box_1099)

private theorem box_1101 : Fills 2 32 33 1 163 28 25 :=
  @Fills.splitC 2 32 16 17 0 1 80 83 14 14 25 (box_1077) (box_1100)

private theorem box_1102 : Fills 2 37 33 1 190 28 29 :=
  @Fills.splitB 2 5 32 33 0 1 27 163 28 4 25 (box_1072) (box_1101)

private theorem box_1103 : Fills 2 39 33 3 194 26 29 :=
  @Fills.splitB 2 2 37 33 2 1 4 190 26 0 29 (box_1065) (box_1102)

private theorem box_1104 : Fills 2 41 33 5 198 24 29 :=
  @Fills.splitB 2 2 39 33 2 3 4 194 24 0 29 (box_1065) (box_1103)

private theorem box_1105 : Fills 2 43 33 7 202 22 29 :=
  @Fills.splitB 2 2 41 33 2 5 4 198 22 0 29 (box_1065) (box_1104)

private theorem box_1106 : Fills 2 45 33 9 206 20 29 :=
  @Fills.splitB 2 2 43 33 2 7 4 202 20 0 29 (box_1065) (box_1105)

private theorem box_1107 : Fills 2 47 33 11 210 18 29 :=
  @Fills.splitB 2 2 45 33 2 9 4 206 18 0 29 (box_1065) (box_1106)

private theorem box_1108 : Fills 2 49 33 13 214 16 29 :=
  @Fills.splitB 2 2 47 33 2 11 4 210 16 0 29 (box_1065) (box_1107)

private theorem box_1109 : Fills 2 51 33 15 218 14 29 :=
  @Fills.splitB 2 2 49 33 2 13 4 214 14 0 29 (box_1065) (box_1108)

private theorem box_1110 : Fills 2 53 33 17 222 12 29 :=
  @Fills.splitB 2 2 51 33 2 15 4 218 12 0 29 (box_1065) (box_1109)

private theorem box_1111 : Fills 2 55 33 19 226 10 29 :=
  @Fills.splitB 2 2 53 33 2 17 4 222 10 0 29 (box_1065) (box_1110)

private theorem box_1112 : Fills 2 57 33 21 230 8 29 :=
  @Fills.splitB 2 2 55 33 2 19 4 226 8 0 29 (box_1065) (box_1111)

private theorem box_1113 : Fills 2 59 33 23 234 6 29 :=
  @Fills.splitB 2 2 57 33 2 21 4 230 6 0 29 (box_1065) (box_1112)

private theorem box_1114 : Fills 2 61 33 25 238 4 29 :=
  @Fills.splitB 2 2 59 33 2 23 4 234 4 0 29 (box_1065) (box_1113)

private theorem box_1115 : Fills 2 63 33 27 242 2 29 :=
  @Fills.splitB 2 2 61 33 2 25 4 238 2 0 29 (box_1065) (box_1114)

private theorem box_1116 : Fills 2 65 33 29 246 0 29 :=
  @Fills.splitB 2 2 63 33 2 27 4 242 0 0 29 (box_1065) (box_1115)

private theorem box_1117 : Fills 2 65 65 58 463 0 0 :=
  @Fills.splitC 2 65 32 33 29 29 217 246 0 0 0 (box_1062) (box_1116)

private theorem box_1118 : Fills 8 8 2 1 1 6 28 :=
  check_sound (decodeTree 32 63 208598020409343861819790104341804543270964623785591079158419098179847786983788986039487020755075332698034696659723097174022891348121744121659879708287462890020674130190086871844063548327457595538551414655944113254531399469108814198977069187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1119 : Fills 16 8 2 2 0 12 56 :=
  @Fills.splitA 8 8 8 2 1 1 0 6 6 28 28 (box_1118) (box_1118)

private theorem box_1120 : Fills 16 16 2 4 0 10 112 :=
  @Fills.splitB 16 8 8 2 2 2 0 0 10 56 56 (box_1119) (box_1119)

private theorem box_1121 : Fills 8 8 2 0 2 6 32 :=
  check_sound (decodeTree 32 63 5016628736625511930229186706878590839834997836650553270262402428138603677531379746192949334545296146980060532654941412451104327740026663972680364646787676669041270042328583285249779380589501619798726967427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1122 : Fills 8 8 2 1 1 7 24 :=
  check_sound (decodeTree 32 63 277274328593413117987882949569694100206861143127872714558523141922191989542898531714033349871666385422869245053482731831742165917923315888188127796026148405444732947530878459452441142526287611966065789600226028812649652892755057765267918803108545517210855639168763691049943171).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1123 : Fills 16 8 2 1 1 13 56 :=
  @Fills.splitA 8 8 8 2 0 1 1 6 7 32 24 (box_1121) (box_1122)

private theorem box_1124 : Fills 16 16 2 3 1 11 112 :=
  @Fills.splitB 16 8 8 2 2 1 0 1 11 56 56 (box_1119) (box_1123)

private theorem box_1125 : Fills 16 32 2 7 1 7 224 :=
  @Fills.splitB 16 16 16 2 4 3 0 1 7 112 112 (box_1120) (box_1124)

private theorem box_1126 : Fills 8 9 2 1 2 5 33 :=
  check_sound (decodeTree 32 63 258231848787860208676541865075204522361161141589736551845310892355091752086299009301164246418720213329483257503431302740020896797811005524385729182483626134319475145796473986264289423676910080794931689389159504295325008385760138065243276226294834227757982758798917763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1127 : Fills 8 4 2 0 1 8 12 :=
  check_sound (decodeTree 8 63 29722396079380818808094431342496168169861127366177995749994346933616479962785826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1128 : Fills 8 5 2 1 1 7 12 :=
  check_sound (decodeTree 8 63 17874474947673796577034773042334491587596918899367200740374657593840519672553430069746433992736499746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1129 : Fills 8 9 2 1 2 7 24 :=
  @Fills.splitB 8 4 5 2 0 1 1 1 7 12 12 (box_1127) (box_1128)

private theorem box_1130 : Fills 16 9 2 2 1 12 57 :=
  @Fills.splitA 8 8 9 2 1 1 1 5 7 33 24 (box_1126) (box_1129)

private theorem box_1131 : Fills 16 17 2 4 1 10 113 :=
  @Fills.splitB 16 8 9 2 2 2 0 1 10 56 57 (box_1119) (box_1130)

private theorem box_1132 : Fills 16 33 2 7 2 7 225 :=
  @Fills.splitB 16 16 17 2 3 4 1 1 7 112 113 (box_1124) (box_1131)

private theorem box_1133 : Fills 16 65 2 14 3 0 449 :=
  @Fills.splitB 16 32 33 2 7 7 1 2 0 224 225 (box_1125) (box_1132)

private theorem box_1134 : Fills 8 4 5 0 1 18 16 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366820791454045425013293962789706076428594784661047833135048290973161195951009576353950481675643682078972812218660928734767424432823339460667980180299642346028262232892218314818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1135 : Fills 8 4 5 2 2 16 10 :=
  @Fills.splitA 4 4 4 5 1 1 2 8 8 5 5 (box_36.swap23) (box_36.swap23)

private theorem box_1136 : Fills 8 8 5 2 3 16 26 :=
  @Fills.splitB 8 4 4 5 0 2 1 2 16 16 10 (box_1134) (box_1135)

private theorem box_1137 : Fills 8 8 10 4 6 32 24 :=
  @Fills.splitC 8 8 5 5 2 2 3 3 16 16 24 (box_1136) (box_1136)

private theorem box_1138 : Fills 8 4 4 2 1 12 11 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501679154747405112965129765658997996015856403505749797366361756364398625792424882160137916186040878881286257698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1139 : Fills 8 8 4 2 2 12 27 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 12 16 11 (box_638.swap23) (box_1138)

private theorem box_1140 : Fills 4 4 6 1 4 11 4 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751227396729746654367273735231993731984038839834977198315417792135620650272301888084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1141 : Fills 8 4 6 2 3 19 10 :=
  @Fills.splitA 4 4 4 6 1 1 3 11 8 4 6 (box_1140) (box_161.swap23)

private theorem box_1142 : Fills 2 4 6 1 0 5 3 :=
  check_sound (decodeTree 8 63 6295515697283427527878700461421069135675083985324346028060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1143 : Fills 6 4 6 0 1 15 13 :=
  check_sound (decodeTree 16 63 14745657481808645607724543725099076841778601102832335553718917900956940870440274081785132712324414755158309737951839261130627018435253592583703172998947504112619946019).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1144 : Fills 8 4 6 1 0 20 16 :=
  @Fills.splitA 2 6 4 6 1 0 0 5 15 3 13 (box_1142) (box_1143)

private theorem box_1145 : Fills 8 8 6 3 3 18 26 :=
  @Fills.splitB 8 4 4 6 2 1 3 0 18 10 16 (box_1141) (box_1144)

private theorem box_1146 : Fills 8 8 10 5 5 30 24 :=
  @Fills.splitC 8 8 4 6 2 3 2 3 12 18 24 (box_1139) (box_1145)

private theorem box_1147 : Fills 16 8 10 9 1 62 48 :=
  @Fills.splitA 8 8 8 10 4 5 1 32 30 24 24 (box_1137) (box_1146)

private theorem box_1148 : Fills 16 16 10 18 2 53 96 :=
  @Fills.splitB 16 8 8 10 9 9 1 1 53 48 48 (box_1147) (box_1147)

private theorem box_1149 : Fills 3 7 5 1 4 5 9 :=
  check_sound (decodeTree 8 63 105522850869622396258534261947020067078612005757026051335264023643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1150 : Fills 5 2 5 1 0 10 4 :=
  check_sound (decodeTree 8 63 85095255775997291571658108486627708948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1151 : Fills 5 7 5 1 4 10 14 :=
  @Fills.splitB 5 2 5 5 1 0 0 4 10 4 10 (box_1150) (box_72.swap23)

private theorem box_1152 : Fills 8 7 5 2 3 15 23 :=
  @Fills.splitA 3 5 7 5 1 1 3 5 10 9 14 (box_1149) (box_1151)

private theorem box_1153 : Fills 4 3 6 1 1 9 5 :=
  check_sound (decodeTree 8 63 14438885875094057389632520176723385020763616605107876783523431262500511772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1154 : Fills 4 7 6 3 2 7 11 :=
  @Fills.splitB 4 3 4 6 1 2 1 1 7 5 6 (box_1153) (box_544)

private theorem box_1155 : Fills 4 7 6 1 4 11 10 :=
  @Fills.splitB 4 3 4 6 0 1 3 1 11 4 6 (box_169.swap23) (box_809)

private theorem box_1156 : Fills 8 7 6 4 1 18 21 :=
  @Fills.splitA 4 4 7 6 3 1 1 7 11 11 10 (box_1154) (box_1155)

private theorem box_1157 : Fills 8 7 11 6 4 33 19 :=
  @Fills.splitC 8 7 5 6 2 4 3 1 15 18 19 (box_1152) (box_1156)

private theorem box_1158 : Fills 4 3 5 0 0 10 6 :=
  check_sound (decodeTree 8 63 432624544104365360557125553630661667331211493826680878947726449524756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1159 : Fills 4 7 5 1 2 9 11 :=
  @Fills.splitB 4 3 4 5 0 1 0 2 9 6 5 (box_1158) (box_626.swap23)

private theorem box_1160 : Fills 8 7 5 2 1 18 22 :=
  @Fills.splitA 4 4 7 5 1 1 1 9 9 11 11 (box_1159) (box_1159)

private theorem box_1161 : Fills 8 7 6 2 5 18 22 :=
  @Fills.splitA 4 4 7 6 1 1 5 9 9 11 11 (box_267) (box_267)

private theorem box_1162 : Fills 8 7 11 4 6 36 20 :=
  @Fills.splitC 8 7 5 6 2 2 1 5 18 18 20 (box_1160) (box_1161)

private theorem box_1163 : Fills 16 7 11 10 0 69 39 :=
  @Fills.splitA 8 8 7 11 6 4 0 33 36 19 20 (box_1157) (box_1162)

private theorem box_1164 : Fills 8 4 5 0 0 20 16 :=
  @Fills.splitA 4 4 4 5 0 0 0 10 10 8 8 (box_775.swap23) (box_775.swap23)

private theorem box_1165 : Fills 8 5 5 2 1 18 14 :=
  @Fills.splitA 4 4 5 5 1 1 1 9 9 7 7 (box_68.swap23) (box_68.swap23)

private theorem box_1166 : Fills 8 9 5 2 1 18 30 :=
  @Fills.splitB 8 4 5 5 0 2 0 1 18 16 14 (box_1164) (box_1165)

private theorem box_1167 : Fills 4 5 6 1 4 11 6 :=
  check_sound (decodeTree 8 63 34310611828110202572558861084559990442104173486961204683323327221117357883371772258776431228200980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1168 : Fills 8 5 6 1 4 19 16 :=
  @Fills.splitA 4 4 5 6 0 1 4 8 11 10 6 (box_57) (box_1167)

private theorem box_1169 : Fills 8 9 6 2 6 18 30 :=
  @Fills.splitB 8 4 5 6 1 1 2 4 18 14 16 (box_844) (box_1168)

private theorem box_1170 : Fills 8 9 11 4 7 36 28 :=
  @Fills.splitC 8 9 5 6 2 2 1 6 18 18 28 (box_1166) (box_1169)

private theorem box_1171 : Fills 4 4 5 0 3 7 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400878300723743325085453890068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1172 : Fills 8 4 5 1 2 16 13 :=
  @Fills.splitA 4 4 4 5 0 1 2 7 9 8 5 (box_1171) (box_626.swap23)

private theorem box_1173 : Fills 8 9 5 3 3 14 30 :=
  @Fills.splitB 8 4 5 5 1 2 2 1 14 13 17 (box_1172) (box_319)

private theorem box_1174 : Fills 8 5 6 1 2 21 17 :=
  @Fills.splitA 4 4 5 6 1 0 2 9 12 9 8 (box_243.swap23) (box_85.swap23)

private theorem box_1175 : Fills 8 9 6 2 3 20 31 :=
  @Fills.splitB 8 4 5 6 1 1 1 2 20 14 17 (box_845) (box_1174)

private theorem box_1176 : Fills 8 9 11 5 6 34 28 :=
  @Fills.splitC 8 9 5 6 3 2 3 3 14 20 28 (box_1173) (box_1175)

private theorem box_1177 : Fills 16 9 11 9 2 70 56 :=
  @Fills.splitA 8 8 9 11 4 5 2 36 34 28 28 (box_1170) (box_1176)

private theorem box_1178 : Fills 16 16 11 19 2 60 95 :=
  @Fills.splitB 16 7 9 11 10 9 0 2 60 39 56 (box_1163) (box_1177)

private theorem box_1179 : Fills 16 16 21 37 4 113 77 :=
  @Fills.splitC 16 16 10 11 18 19 2 2 53 60 77 (box_1148) (box_1178)

private theorem box_1180 : Fills 16 16 31 55 6 166 59 :=
  @Fills.splitC 16 16 10 21 18 37 2 4 53 113 59 (box_1148) (box_1179)

private theorem box_1181 : Fills 16 32 31 110 12 111 118 :=
  @Fills.splitB 16 16 16 31 55 55 6 6 111 59 59 (box_1180) (box_1180)

private theorem box_1182 : Fills 4 6 4 1 1 8 8 :=
  check_sound (decodeTree 8 63 2042507505915187787367476523131814676907231874006423262161867446413729502889334790855204947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1183 : Fills 8 6 4 2 0 14 19 :=
  @Fills.splitA 4 4 6 4 1 1 0 6 8 11 8 (box_809.swap23) (box_1182)

private theorem box_1184 : Fills 8 6 8 4 3 24 17 :=
  @Fills.splitC 8 6 4 4 2 2 3 0 10 14 17 (box_1141.swap23) (box_1183)

private theorem box_1185 : Fills 8 11 8 6 6 22 33 :=
  @Fills.splitB 8 5 6 8 2 4 3 3 22 16 17 (box_1136.swap23) (box_1184)

private theorem box_1186 : Fills 16 11 8 12 0 44 66 :=
  @Fills.splitA 8 8 11 8 6 6 0 22 22 33 33 (box_1185) (box_1185)

private theorem box_1187 : Fills 8 5 4 2 0 14 15 :=
  check_sound (decodeTree 16 63 22696930614427822146069453704267686523939813986380329391244080646932014364510966582424242831689971130403704362870836977293563800157008844048294009503132014513533237145993597964869330094057120667122261058407475749012001090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1188 : Fills 8 5 8 3 2 27 14 :=
  @Fills.splitC 8 5 4 4 2 1 0 2 14 13 14 (box_1187) (box_1172.swap23)

private theorem box_1189 : Fills 8 6 4 1 3 12 20 :=
  @Fills.splitA 4 4 6 4 0 1 3 6 6 11 9 (box_99) (box_42)

private theorem box_1190 : Fills 8 6 8 2 3 28 19 :=
  @Fills.splitC 8 6 4 4 1 1 3 0 12 16 19 (box_1189) (box_1144.swap23)

private theorem box_1191 : Fills 8 11 8 5 5 25 33 :=
  @Fills.splitB 8 5 6 8 3 2 2 3 25 14 19 (box_1188) (box_1190)

private theorem box_1192 : Fills 8 5 8 2 4 26 15 :=
  @Fills.splitC 8 5 4 4 1 1 2 2 13 13 15 (box_1172.swap23) (box_1172.swap23)

private theorem box_1193 : Fills 8 6 8 0 4 28 23 :=
  @Fills.splitC 8 6 4 4 0 0 2 2 14 14 23 (box_496.swap23) (box_496.swap23)

private theorem box_1194 : Fills 8 11 8 2 8 26 38 :=
  @Fills.splitB 8 5 6 8 2 0 4 4 26 15 23 (box_1192) (box_1193)

private theorem box_1195 : Fills 16 11 8 7 3 51 71 :=
  @Fills.splitA 8 8 11 8 5 2 3 25 26 33 38 (box_1191) (box_1194)

private theorem box_1196 : Fills 16 11 16 19 3 95 59 :=
  @Fills.splitC 16 11 8 8 12 7 0 3 44 51 59 (box_1186) (box_1195)

private theorem box_1197 : Fills 16 22 16 38 5 76 119 :=
  @Fills.splitB 16 11 11 16 19 19 2 3 76 60 59 (box_1178.swap23) (box_1196)

private theorem box_1198 : Fills 16 32 16 56 7 58 172 :=
  @Fills.splitB 16 10 22 16 18 38 2 5 58 53 119 (box_1148.swap23) (box_1197)

private theorem box_1199 : Fills 16 32 32 112 14 116 116 :=
  @Fills.splitC 16 32 16 16 56 56 7 7 58 58 116 (box_1198) (box_1198)

private theorem box_1200 : Fills 16 32 63 222 26 227 6 :=
  @Fills.splitC 16 32 31 32 110 112 12 14 111 116 6 (box_1181) (box_1199)

private theorem box_1201 : Fills 4 7 7 1 3 13 11 :=
  @Fills.splitC 4 7 3 4 1 0 1 2 5 8 11 (box_735) (box_430.swap23)

private theorem box_1202 : Fills 8 7 7 2 2 25 23 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 13 12 11 (box_887) (box_1201)

private theorem box_1203 : Fills 8 7 4 3 1 11 22 :=
  @Fills.splitA 4 4 7 4 2 1 1 6 5 9 13 (box_723.swap23) (box_593.swap23)

private theorem box_1204 : Fills 4 7 4 0 5 8 9 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066653595569685997077650982705775678513100271869387905994235213496908417006806594826566630437089472395494427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1205 : Fills 8 7 4 0 5 12 25 :=
  @Fills.splitA 4 4 7 4 0 0 5 4 8 16 9 (box_908) (box_1204)

private theorem box_1206 : Fills 8 7 8 3 6 23 22 :=
  @Fills.splitC 8 7 4 4 3 0 1 5 11 12 22 (box_1203) (box_1205)

private theorem box_1207 : Fills 8 7 15 5 8 48 20 :=
  @Fills.splitC 8 7 7 8 2 3 2 6 25 23 20 (box_1202) (box_1206)

private theorem box_1208 : Fills 3 7 7 2 4 8 7 :=
  check_sound (decodeTree 8 63 582836991200471788897147093618389514038383152936900164945678323747410559961934271980700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1209 : Fills 8 7 7 3 3 23 21 :=
  @Fills.splitA 3 5 7 7 2 1 3 8 15 7 14 (box_1208) (box_739)

private theorem box_1210 : Fills 8 7 4 0 2 16 24 :=
  @Fills.splitA 4 4 7 4 0 0 2 8 8 12 12 (box_430.swap23) (box_430.swap23)

private theorem box_1211 : Fills 4 7 4 2 3 2 15 :=
  check_sound (decodeTree 16 63 286544886048755947973965268447402162628595313882321779433521050057472070280359264570429871542675421031342857421568679251485958672849757111252881665816045761489147645980768518786048773254086707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1212 : Fills 4 7 4 3 2 7 4 :=
  check_sound (decodeTree 8 63 398605152357339491711725084214787658596604848062470806086463144524947472210105186694308589904851073251738389868599851854915071759457370914824795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1213 : Fills 8 7 4 5 0 9 19 :=
  @Fills.splitA 4 4 7 4 2 3 0 2 7 15 4 (box_1211) (box_1212)

private theorem box_1214 : Fills 8 7 8 5 2 25 19 :=
  @Fills.splitC 8 7 4 4 0 5 2 0 16 9 19 (box_1210) (box_1213)

private theorem box_1215 : Fills 8 7 15 8 5 48 16 :=
  @Fills.splitC 8 7 7 8 3 5 3 2 23 25 16 (box_1209) (box_1214)

private theorem box_1216 : Fills 16 7 15 13 0 96 36 :=
  @Fills.splitA 8 8 7 15 5 8 0 48 48 20 16 (box_1207) (box_1215)

private theorem box_1217 : Fills 4 5 4 0 2 4 13 :=
  check_sound (decodeTree 8 63 2043004829414677526118987899474183979165340601820837047764529356504105769970921907161817107).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1218 : Fills 4 5 4 1 1 9 5 :=
  check_sound (decodeTree 8 63 3785067298887822937296489725303756142233536840379241427420468069154491218931731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1219 : Fills 8 5 4 1 1 13 18 :=
  @Fills.splitA 4 4 5 4 0 1 1 4 9 13 5 (box_1217) (box_1218)

private theorem box_1220 : Fills 8 5 7 1 2 24 18 :=
  @Fills.splitC 8 5 3 4 0 1 1 1 11 13 18 (box_318) (box_1219)

private theorem box_1221 : Fills 8 10 7 2 4 23 36 :=
  @Fills.splitB 8 5 5 7 1 1 2 2 23 18 18 (box_1220) (box_1220)

private theorem box_1222 : Fills 8 5 4 0 3 12 19 :=
  @Fills.splitA 4 4 5 4 0 0 3 4 8 12 7 (box_299) (box_1171.swap23)

private theorem box_1223 : Fills 8 5 8 1 4 25 18 :=
  @Fills.splitC 8 5 4 4 0 1 3 1 12 13 18 (box_1222) (box_1219)

private theorem box_1224 : Fills 8 10 8 2 8 24 36 :=
  @Fills.splitB 8 5 5 8 1 1 4 4 24 18 18 (box_1223) (box_1223)

private theorem box_1225 : Fills 8 10 15 4 12 47 34 :=
  @Fills.splitC 8 10 7 8 2 2 4 8 23 24 34 (box_1221) (box_1224)

private theorem box_1226 : Fills 8 2 7 2 0 27 4 :=
  check_sound (decodeTree 16 63 17075272779442544977405528617377208151168916882882206565486591138180793703106817402250420207594747358527833421937285548041525829812944933424336316466470390487364625102851051270248182066).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1227 : Fills 8 4 3 1 0 11 13 :=
  check_sound (decodeTree 8 63 2042508477457012118437496767133531188394682412198117871466319390405263103135296761952335386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1228 : Fills 8 8 3 2 0 10 26 :=
  @Fills.splitB 8 4 4 3 1 1 0 0 10 13 13 (box_1227) (box_1227)

private theorem box_1229 : Fills 8 8 2 0 0 9 28 :=
  check_sound (decodeTree 16 63 14749254855469480394136558748671072444132778371489807559199154328344870008934755099467900034630692172100366462003423817516623521467220068471997222863546203600222814275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1230 : Fills 8 8 2 0 1 8 28 :=
  check_sound (decodeTree 32 63 8863607305677182046705023345706442005953819615662850486558103832949689424018694711710102717696200615200760613168682016369229354872612410230324100642231740348875102989479947053465955788904094952114365744897290092402084210181208546600870894730003352011092654687642025224428322947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1231 : Fills 8 8 4 0 1 17 28 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 9 8 28 (box_1229) (box_1230)

private theorem box_1232 : Fills 8 8 7 2 1 27 26 :=
  @Fills.splitC 8 8 3 4 2 0 0 1 10 17 26 (box_1228) (box_1231)

private theorem box_1233 : Fills 8 10 7 4 1 25 30 :=
  @Fills.splitB 8 2 8 7 2 2 0 1 25 4 26 (box_1226) (box_1232)

private theorem box_1234 : Fills 8 6 8 3 4 26 17 :=
  @Fills.splitC 8 6 4 4 2 1 2 2 12 14 17 (box_500.swap23) (box_844.swap23)

private theorem box_1235 : Fills 8 10 8 5 6 24 29 :=
  @Fills.splitB 8 4 6 8 2 3 2 4 24 12 17 (box_1139.swap23) (box_1234)

private theorem box_1236 : Fills 8 10 15 9 7 49 25 :=
  @Fills.splitC 8 10 7 8 4 5 1 6 25 24 25 (box_1233) (box_1235)

private theorem box_1237 : Fills 16 10 15 13 3 96 59 :=
  @Fills.splitA 8 8 10 15 4 9 3 47 49 34 25 (box_1225) (box_1236)

private theorem box_1238 : Fills 16 17 15 26 3 83 95 :=
  @Fills.splitB 16 7 10 15 13 13 0 3 83 36 59 (box_1216) (box_1237)

private theorem box_1239 : Fills 16 8 8 8 1 48 48 :=
  @Fills.splitA 8 8 8 8 4 4 1 24 24 24 24 (box_643) (box_643)

private theorem box_1240 : Fills 16 8 16 16 2 96 40 :=
  @Fills.splitC 16 8 8 8 8 8 1 1 48 48 40 (box_1239) (box_1239)

private theorem box_1241 : Fills 8 4 4 2 0 13 12 :=
  check_sound (decodeTree 16 63 57603670666750199627894157639593236709912179899893180581560908762993868647920054434815972721998652050090957729183086304384690314603797089586113866554598643108175938).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1242 : Fills 8 4 8 4 1 24 10 :=
  @Fills.splitC 8 4 4 4 2 2 0 1 13 11 10 (box_1241) (box_1138.swap23)

private theorem box_1243 : Fills 8 5 8 2 2 26 17 :=
  @Fills.splitC 8 5 4 4 1 1 1 1 13 13 17 (box_1219) (box_1219)

private theorem box_1244 : Fills 8 9 8 6 3 22 27 :=
  @Fills.splitB 8 4 5 8 4 2 1 2 22 10 17 (box_1242) (box_1243)

private theorem box_1245 : Fills 8 4 4 0 2 13 15 :=
  check_sound (decodeTree 16 63 4563832981003720908994339609052330991760051682882022311939022955791423726261204879785676095000836622392017962689475726223961456484120166178232478849153015393965973598379662765740357793356472386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1246 : Fills 8 4 4 0 1 15 15 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836121004658393211089916633865674087778869447677852061674114270203567760965698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1247 : Fills 8 4 8 0 3 28 15 :=
  @Fills.splitC 8 4 4 4 0 0 2 1 13 15 15 (box_1245) (box_1246)

private theorem box_1248 : Fills 8 9 8 2 7 26 30 :=
  @Fills.splitB 8 4 5 8 0 2 3 4 26 15 15 (box_1247) (box_1192)

private theorem box_1249 : Fills 16 9 8 8 1 48 57 :=
  @Fills.splitA 8 8 9 8 6 2 1 22 26 27 30 (box_1244) (box_1248)

private theorem box_1250 : Fills 16 9 16 16 2 96 49 :=
  @Fills.splitC 16 9 8 8 8 8 1 1 48 48 49 (box_1249) (box_1249)

private theorem box_1251 : Fills 16 17 16 32 4 80 89 :=
  @Fills.splitB 16 8 9 16 16 16 2 2 80 40 49 (box_1240) (box_1250)

private theorem box_1252 : Fills 16 17 31 58 7 163 63 :=
  @Fills.splitC 16 17 15 16 26 32 3 4 83 80 63 (box_1238) (box_1251)

private theorem box_1253 : Fills 16 33 31 113 13 108 122 :=
  @Fills.splitB 16 16 17 31 55 58 6 7 108 59 63 (box_1180) (box_1252)

private theorem box_1254 : Fills 16 7 7 6 0 46 42 :=
  @Fills.splitA 8 8 7 7 3 3 0 23 23 21 21 (box_1209) (box_1209)

private theorem box_1255 : Fills 8 7 4 0 3 16 22 :=
  @Fills.splitA 4 4 7 4 0 0 3 8 8 11 11 (box_722.swap23) (box_722.swap23)

private theorem box_1256 : Fills 3 7 5 2 3 5 7 :=
  check_sound (decodeTree 8 63 105342873722819074805423659633169152616595615388763800233013032475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1257 : Fills 5 3 5 2 1 11 3 :=
  check_sound (decodeTree 8 63 432519231807188248148054450817834759150853244129609922981146483307092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1258 : Fills 5 7 5 3 2 10 10 :=
  @Fills.splitB 5 3 4 5 2 1 1 1 10 3 7 (box_1257) (box_308)

private theorem box_1259 : Fills 8 7 5 5 0 15 17 :=
  @Fills.splitA 3 5 7 5 2 3 0 5 10 7 10 (box_1256) (box_1258)

private theorem box_1260 : Fills 8 7 9 5 3 31 17 :=
  @Fills.splitC 8 7 4 5 0 5 3 0 16 15 17 (box_1255) (box_1259)

private theorem box_1261 : Fills 4 7 4 0 3 4 18 :=
  check_sound (decodeTree 16 63 4563832964007336543635519498433495769127981498585411939607797446985568635999119748075617145030809993436154413635157321520855979254935308527925151435968654723506134034402002729153962609488756787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1262 : Fills 4 7 4 1 2 9 7 :=
  check_sound (decodeTree 8 63 662831581656077217616527171369578481448540748025563080106278156200514323507008519252076669194653818614262922374277392638555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1263 : Fills 8 7 4 1 2 13 25 :=
  @Fills.splitA 4 4 7 4 0 1 2 4 9 18 7 (box_1261) (box_1262)

private theorem box_1264 : Fills 3 7 5 0 5 5 11 :=
  check_sound (decodeTree 8 63 2353237105294230357565095726643883322776453835327315277533311717487393534290201611087582693031329032806490139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1265 : Fills 8 7 5 1 4 15 25 :=
  @Fills.splitA 3 5 7 5 0 1 4 5 10 11 14 (box_1264) (box_1151)

private theorem box_1266 : Fills 8 7 9 2 6 28 24 :=
  @Fills.splitC 8 7 4 5 1 1 2 4 13 15 24 (box_1263) (box_1265)

private theorem box_1267 : Fills 16 7 9 7 1 59 41 :=
  @Fills.splitA 8 8 7 9 5 2 1 31 28 17 24 (box_1260) (box_1266)

private theorem box_1268 : Fills 16 7 16 13 1 105 35 :=
  @Fills.splitC 16 7 7 9 6 7 0 1 46 59 35 (box_1254) (box_1267)

private theorem box_1269 : Fills 8 4 8 0 2 30 15 :=
  @Fills.splitC 8 4 4 4 0 0 1 1 15 15 15 (box_1246) (box_1246)

private theorem box_1270 : Fills 8 6 8 2 2 28 20 :=
  @Fills.splitC 8 6 4 4 1 1 1 1 14 14 20 (box_845.swap23) (box_845.swap23)

private theorem box_1271 : Fills 8 10 8 2 4 28 35 :=
  @Fills.splitB 8 4 6 8 0 2 2 2 28 15 20 (box_1269) (box_1270)

private theorem box_1272 : Fills 8 4 4 0 0 18 14 :=
  check_sound (decodeTree 16 63 14749254855469480394136753191055495812681248819762180095695849828725395355789069318437585929407231107155692013579543841525545422412787960200662707587949985570209955906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1273 : Fills 8 4 8 2 1 29 12 :=
  @Fills.splitC 8 4 4 4 0 2 0 1 18 11 12 (box_1272) (box_1138.swap23)

private theorem box_1274 : Fills 8 6 4 0 1 16 22 :=
  @Fills.splitA 4 4 6 4 0 0 1 8 8 11 11 (box_852.swap23) (box_852.swap23)

private theorem box_1275 : Fills 8 6 8 1 2 30 21 :=
  @Fills.splitC 8 6 4 4 0 1 1 1 16 14 21 (box_1274) (box_845.swap23)

private theorem box_1276 : Fills 8 10 8 3 3 28 33 :=
  @Fills.splitB 8 4 6 8 2 1 1 2 28 12 21 (box_1273) (box_1275)

private theorem box_1277 : Fills 16 10 8 5 1 56 68 :=
  @Fills.splitA 8 8 10 8 2 3 1 28 28 35 33 (box_1271) (box_1276)

private theorem box_1278 : Fills 8 10 8 4 5 24 33 :=
  @Fills.splitB 8 5 5 8 2 2 2 3 24 17 16 (box_1243) (box_1136.swap23)

private theorem box_1279 : Fills 8 6 4 2 1 12 20 :=
  @Fills.splitA 4 4 6 4 1 1 1 6 6 10 10 (box_497.swap23) (box_497.swap23)

private theorem box_1280 : Fills 8 6 8 3 2 26 19 :=
  @Fills.splitC 8 6 4 4 2 1 1 1 12 14 19 (box_1279) (box_845.swap23)

private theorem box_1281 : Fills 8 10 8 5 4 24 31 :=
  @Fills.splitB 8 4 6 8 2 3 2 2 24 12 19 (box_1139.swap23) (box_1280)

private theorem box_1282 : Fills 16 10 8 9 0 48 64 :=
  @Fills.splitA 8 8 10 8 4 5 0 24 24 33 31 (box_1278) (box_1281)

private theorem box_1283 : Fills 16 10 16 14 1 104 59 :=
  @Fills.splitC 16 10 8 8 5 9 1 0 56 48 59 (box_1277) (box_1282)

private theorem box_1284 : Fills 16 17 16 27 2 91 94 :=
  @Fills.splitB 16 7 10 16 13 14 1 1 91 35 59 (box_1268) (box_1283)

private theorem box_1285 : Fills 8 8 8 4 6 23 24 :=
  @Fills.splitC 8 8 4 4 0 4 3 3 15 8 24 (box_1247.swap23) (box_642)

private theorem box_1286 : Fills 16 8 8 8 2 46 48 :=
  @Fills.splitA 8 8 8 8 4 4 2 23 23 24 24 (box_1285) (box_1285)

private theorem box_1287 : Fills 16 8 16 16 3 94 40 :=
  @Fills.splitC 16 8 8 8 8 8 2 1 46 48 40 (box_1286) (box_1239)

private theorem box_1288 : Fills 8 4 8 4 2 24 9 :=
  @Fills.splitC 8 4 4 4 2 2 1 1 12 12 9 (box_1138) (box_1138)

private theorem box_1289 : Fills 8 9 8 6 4 22 26 :=
  @Fills.splitB 8 4 5 8 4 2 2 2 22 9 17 (box_1288) (box_1243)

private theorem box_1290 : Fills 8 4 8 0 4 26 15 :=
  @Fills.splitC 8 4 4 4 0 0 2 2 13 13 15 (box_1245) (box_1245)

private theorem box_1291 : Fills 8 5 4 1 4 9 17 :=
  @Fills.splitA 4 4 5 4 0 1 4 4 5 10 7 (box_776) (box_291.swap23)

private theorem box_1292 : Fills 8 5 8 1 5 25 17 :=
  @Fills.splitC 8 5 4 4 0 1 1 4 16 9 17 (box_1134.swap23) (box_1291)

private theorem box_1293 : Fills 8 9 8 1 9 25 32 :=
  @Fills.splitB 8 4 5 8 0 1 4 5 25 15 17 (box_1290) (box_1292)

private theorem box_1294 : Fills 16 9 8 7 3 47 58 :=
  @Fills.splitA 8 8 9 8 6 1 3 22 25 26 32 (box_1289) (box_1293)

private theorem box_1295 : Fills 16 9 16 15 4 95 50 :=
  @Fills.splitC 16 9 8 8 8 7 1 3 48 47 50 (box_1249) (box_1294)

private theorem box_1296 : Fills 16 17 16 31 7 79 90 :=
  @Fills.splitB 16 8 9 16 16 15 3 4 79 40 50 (box_1287) (box_1295)

private theorem box_1297 : Fills 16 17 32 58 9 170 63 :=
  @Fills.splitC 16 17 16 16 27 31 2 7 91 79 63 (box_1284) (box_1296)

private theorem box_1298 : Fills 16 33 32 114 16 114 121 :=
  @Fills.splitB 16 16 17 32 56 58 7 9 114 58 63 (box_1198.swap23) (box_1297)

private theorem box_1299 : Fills 16 33 63 227 29 222 8 :=
  @Fills.splitC 16 33 31 32 113 114 13 16 108 114 8 (box_1253) (box_1298)

private theorem box_1300 : Fills 16 65 63 449 55 0 14 :=
  @Fills.splitB 16 32 33 63 222 227 26 29 0 6 8 (box_1200) (box_1299)

private theorem box_1301 : Fills 16 65 65 463 58 0 0 :=
  @Fills.splitC 16 65 2 63 14 449 3 55 0 0 0 (box_1133) (box_1300)

private theorem box_1302 : Fills 18 65 65 521 0 0 0 :=
  @Fills.splitA 2 16 65 65 58 463 0 0 0 0 0 (box_1117) (box_1301)

private theorem box_1303 : Fills 3 6 9 3 0 10 6 :=
  check_sound (decodeTree 8 63 7239107160098651123428354905505067169242413254621085140119661015918617157668).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1304 : Fills 6 6 3 0 1 9 16 :=
  check_sound (decodeTree 16 63 9176654707813355281665143746488616654407613341200681023300735045018420123354435146659941204961792604307507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1305 : Fills 6 6 6 0 2 18 16 :=
  check_sound (decodeTree 16 63 361578605659434393940214276379614034353042477655427967269639835046708786409975779548187696342372712966871616395622608173270342798323558732436109143419889043925761863751320971777304124188566216935042138594483714858491121716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1306 : Fills 6 6 9 0 3 27 16 :=
  @Fills.splitC 6 6 3 6 0 0 1 2 9 18 16 (box_1304) (box_1305)

private theorem box_1307 : Fills 9 6 9 3 0 37 22 :=
  @Fills.splitA 3 6 6 9 3 0 0 10 27 6 16 (box_1303) (box_1306)

private theorem box_1308 : Fills 9 6 9 3 1 37 21 :=
  @Fills.splitC 9 6 4 5 0 3 0 1 20 17 21 (box_770.swap23) (box_232.swap23)

private theorem box_1309 : Fills 9 12 9 6 1 34 43 :=
  @Fills.splitB 9 6 6 9 3 3 0 1 34 22 21 (box_1307) (box_1308)

private theorem box_1310 : Fills 9 18 9 9 1 31 65 :=
  @Fills.splitB 9 6 12 9 3 6 0 1 31 22 43 (box_1307) (box_1309)

private theorem box_1311 : Fills 9 18 18 18 2 62 56 :=
  @Fills.splitC 9 18 9 9 9 9 1 1 31 31 56 (box_1310) (box_1310)

private theorem box_1312 : Fills 4 4 8 0 0 16 8 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305457732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1313 : Fills 5 4 8 0 0 20 10 :=
  check_sound (decodeTree 16 63 15836207370080038726916444959777606228261392751136890498736175896734961849682373874778541946466512250310491263003294292023765033007571547234472470339250933313793818692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1314 : Fills 9 4 8 0 0 36 18 :=
  @Fills.splitA 4 5 4 8 0 0 0 16 20 8 10 (box_1312) (box_1313)

private theorem box_1315 : Fills 4 5 8 4 0 12 5 :=
  @Fills.splitC 4 5 4 4 2 2 0 0 6 6 5 (box_35) (box_35)

private theorem box_1316 : Fills 5 5 8 0 4 20 10 :=
  check_sound (decodeTree 16 63 92559986652826358570380438358815116799766466177680416945247982442179478590752782363298718973260300281078048074615709424546855979931519626445365263792602734361557590100422964836179701892234793676709256542607721050853122646084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1317 : Fills 9 5 8 4 0 32 15 :=
  @Fills.splitA 4 5 5 8 4 0 0 12 20 5 10 (box_1315) (box_1316)

private theorem box_1318 : Fills 9 9 8 4 0 32 33 :=
  @Fills.splitB 9 4 5 8 0 4 0 0 32 18 15 (box_1314) (box_1317)

private theorem box_1319 : Fills 4 5 4 1 1 5 10 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740145006240391689293843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1320 : Fills 5 5 4 1 1 11 7 :=
  check_sound (decodeTree 8 63 4685686326573973523705496046691885149499783638464599401519380056910431520016948085176792416431063605788691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1321 : Fills 9 5 4 2 0 16 17 :=
  @Fills.splitA 4 5 5 4 1 1 0 5 11 10 7 (box_1319) (box_1320)

private theorem box_1322 : Fills 9 9 4 2 0 16 35 :=
  @Fills.splitB 9 4 5 4 0 2 0 0 16 18 17 (box_273) (box_1321)

private theorem box_1323 : Fills 3 9 6 0 4 6 16 :=
  check_sound (decodeTree 8 63 2913166759910482831986391776067859210820159686859120343275964576302376744398911567919376693984658974388832020578685605541805648725832739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1324 : Fills 6 4 6 1 0 19 9 :=
  check_sound (decodeTree 8 63 3130133645000133394888382803490283990922393648146275116091466569568864645354223265258828002491286635881864167453553768945936367409143619957649428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1325 : Fills 6 5 2 2 0 4 9 :=
  check_sound (decodeTree 8 63 14438885875273982762514075173609169730522701304442175050061679408827707986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1326 : Fills 6 5 4 0 1 14 11 :=
  check_sound (decodeTree 8 63 8976853041923058098206432338681625022391377973619406167827876492479799834822227246159734673582221774867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1327 : Fills 6 5 6 2 1 18 9 :=
  @Fills.splitC 6 5 2 4 2 0 0 1 4 14 9 (box_1325) (box_1326)

private theorem box_1328 : Fills 6 9 6 3 1 17 18 :=
  @Fills.splitB 6 4 5 6 1 2 0 1 17 9 9 (box_1324) (box_1327)

private theorem box_1329 : Fills 9 9 6 3 1 23 34 :=
  @Fills.splitA 3 6 9 6 0 3 1 6 17 16 18 (box_1323) (box_1328)

private theorem box_1330 : Fills 9 9 10 5 1 39 32 :=
  @Fills.splitC 9 9 4 6 2 3 0 1 16 23 32 (box_1322) (box_1329)

private theorem box_1331 : Fills 9 9 18 9 1 71 28 :=
  @Fills.splitC 9 9 8 10 4 5 0 1 32 39 28 (box_1318) (box_1330)

private theorem box_1332 : Fills 5 5 6 2 1 15 7 :=
  check_sound (decodeTree 16 63 4150533335415618389593364804678288911161697071977024016197256124113141483893999918126684560778478941506190791823853003441189879708361093303347376727614506215135331648989409337409844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1333 : Fills 9 5 6 3 0 24 16 :=
  @Fills.splitA 4 5 5 6 1 2 0 9 15 9 7 (box_243.swap23) (box_1332)

private theorem box_1334 : Fills 9 2 6 0 0 27 9 :=
  check_sound (decodeTree 16 63 3353447524125881671903781782371823034418384306508556544630900802964410775156412632758931112517915550284286186765620760219443620068337876998602818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1335 : Fills 9 5 6 0 1 27 21 :=
  @Fills.splitB 9 2 3 6 0 0 0 1 27 9 12 (box_1334) (box_23.swap23)

private theorem box_1336 : Fills 9 10 6 3 1 24 37 :=
  @Fills.splitB 9 5 5 6 3 0 0 1 24 16 21 (box_1333) (box_1335)

private theorem box_1337 : Fills 9 5 2 0 0 10 20 :=
  check_sound (decodeTree 16 63 409236285350034602830969709140227441605218500559982790787350234924585932582198842437367243202777610153641913536292340167046618879861069754866742214722).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1338 : Fills 9 10 2 0 0 10 40 :=
  @Fills.splitB 9 5 5 2 0 0 0 0 10 20 20 (box_1337) (box_1337)

private theorem box_1339 : Fills 4 5 4 0 1 8 9 :=
  check_sound (decodeTree 8 63 113409550037224441833533077449093630862337865352252976714990440474892451859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1340 : Fills 4 5 8 1 4 13 8 :=
  @Fills.splitC 4 5 4 4 0 1 1 3 8 5 8 (box_1339) (box_36)

private theorem box_1341 : Fills 5 5 4 2 0 8 9 :=
  check_sound (decodeTree 8 63 1897681270367872684755348116691944827477803385695848729537315264718255653638459411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1342 : Fills 5 5 8 4 1 15 7 :=
  @Fills.splitC 5 5 4 4 2 2 0 1 8 7 7 (box_1341) (box_627)

private theorem box_1343 : Fills 9 5 8 5 0 28 15 :=
  @Fills.splitA 4 5 5 8 1 4 0 13 15 8 7 (box_1340) (box_1342)

private theorem box_1344 : Fills 9 10 8 10 0 23 30 :=
  @Fills.splitB 9 5 5 8 5 5 0 0 23 15 15 (box_1343) (box_1343)

private theorem box_1345 : Fills 9 10 10 10 0 33 30 :=
  @Fills.splitC 9 10 2 8 0 10 0 0 10 23 30 (box_1338) (box_1344)

private theorem box_1346 : Fills 9 10 12 10 0 43 30 :=
  @Fills.splitC 9 10 2 10 0 10 0 0 10 33 30 (box_1338) (box_1345)

private theorem box_1347 : Fills 9 10 18 13 1 67 27 :=
  @Fills.splitC 9 10 6 12 3 10 1 0 24 43 27 (box_1336) (box_1346)

private theorem box_1348 : Fills 9 19 18 22 2 58 55 :=
  @Fills.splitB 9 9 10 18 9 13 1 1 58 28 27 (box_1331) (box_1347)

private theorem box_1349 : Fills 9 37 18 40 4 40 111 :=
  @Fills.splitB 9 18 19 18 18 22 2 2 40 56 55 (box_1311) (box_1348)

private theorem box_1350 : Fills 9 18 10 10 2 34 64 :=
  @Fills.splitB 9 9 9 10 5 5 1 1 34 32 32 (box_1330) (box_1330)

private theorem box_1351 : Fills 9 18 19 19 3 65 55 :=
  @Fills.splitC 9 18 9 10 9 10 1 2 31 34 55 (box_1310) (box_1350)

private theorem box_1352 : Fills 9 7 7 4 0 28 23 :=
  @Fills.splitA 4 5 7 7 1 3 0 12 16 12 11 (box_887) (box_733)

private theorem box_1353 : Fills 9 7 9 5 1 35 22 :=
  @Fills.splitC 9 7 2 7 1 4 1 0 7 28 22 (box_390) (box_1352)

private theorem box_1354 : Fills 9 13 9 8 1 32 44 :=
  @Fills.splitB 9 6 7 9 3 5 0 1 32 22 22 (box_1307) (box_1353)

private theorem box_1355 : Fills 9 19 9 11 1 29 66 :=
  @Fills.splitB 9 6 13 9 3 8 0 1 29 22 44 (box_1307) (box_1354)

private theorem box_1356 : Fills 2 7 5 3 0 2 4 :=
  check_sound (decodeTree 8 63 7793470949616774468238328306045860555085395973376135532208719463219821609506770133083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1357 : Fills 7 7 5 0 3 17 21 :=
  @Fills.splitC 7 7 2 3 0 0 1 2 7 10 21 (box_671.swap23) (box_676.swap23)

private theorem box_1358 : Fills 9 7 5 3 0 19 25 :=
  @Fills.splitA 2 7 7 5 3 0 0 2 17 4 21 (box_1356) (box_1357)

private theorem box_1359 : Fills 9 10 5 3 1 19 37 :=
  @Fills.splitB 9 3 7 5 0 3 1 0 19 12 25 (box_4.swap23) (box_1358)

private theorem box_1360 : Fills 9 10 10 6 2 38 34 :=
  @Fills.splitC 9 10 5 5 3 3 1 1 19 19 34 (box_1359) (box_1359)

private theorem box_1361 : Fills 9 19 10 11 3 33 66 :=
  @Fills.splitB 9 9 10 10 5 6 1 2 33 32 34 (box_1330) (box_1360)

private theorem box_1362 : Fills 9 19 19 22 4 62 55 :=
  @Fills.splitC 9 19 9 10 11 11 1 3 29 33 55 (box_1355) (box_1361)

private theorem box_1363 : Fills 9 37 19 41 7 43 110 :=
  @Fills.splitB 9 18 19 19 19 22 3 4 43 55 55 (box_1351) (box_1362)

private theorem box_1364 : Fills 9 37 37 81 11 83 70 :=
  @Fills.splitC 9 37 18 19 40 41 4 7 40 43 70 (box_1349) (box_1363)

private theorem box_1365 : Fills 9 19 37 44 6 120 33 :=
  @Fills.splitC 9 19 18 19 22 22 2 4 58 62 33 (box_1348) (box_1362)

private theorem box_1366 : Fills 9 4 6 0 0 27 18 :=
  @Fills.splitA 4 5 4 6 0 0 0 12 15 8 10 (box_768) (box_854)

private theorem box_1367 : Fills 9 9 6 3 0 24 34 :=
  @Fills.splitB 9 4 5 6 0 3 0 0 24 18 16 (box_1366) (box_1333)

private theorem box_1368 : Fills 9 9 10 5 0 40 32 :=
  @Fills.splitC 9 9 4 6 2 3 0 0 16 24 32 (box_1322) (box_1367)

private theorem box_1369 : Fills 9 9 18 9 0 72 28 :=
  @Fills.splitC 9 9 8 10 4 5 0 0 32 40 28 (box_1318) (box_1368)

private theorem box_1370 : Fills 9 3 4 0 0 20 12 :=
  check_sound (decodeTree 16 63 32423038922446395423476020637211509208167430737973880585748240735723249217521544543699280625653064952264382833192679128586771953145508247013434175505717203906505921540287199871042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1371 : Fills 9 3 9 0 1 42 12 :=
  @Fills.splitC 9 3 4 5 0 0 0 1 20 22 12 (box_1370) (box_4.swap23)

private theorem box_1372 : Fills 2 7 4 1 0 3 6 :=
  check_sound (decodeTree 8 63 432623100477687678590899488433956145911560764617225204491894406131739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1373 : Fills 7 7 2 0 0 8 21 :=
  check_sound (decodeTree 16 63 2349691860547947571335857918343058112173957377146672083702529587512106891794222763872364982627950993468882995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1374 : Fills 7 7 4 0 1 15 21 :=
  @Fills.splitC 7 7 2 2 0 0 0 1 8 7 21 (box_1373) (box_671.swap23)

private theorem box_1375 : Fills 9 7 4 1 0 18 27 :=
  @Fills.splitA 2 7 7 4 1 0 0 3 15 6 21 (box_1372) (box_1374)

private theorem box_1376 : Fills 9 7 9 3 0 39 25 :=
  @Fills.splitC 9 7 4 5 1 2 0 0 18 21 25 (box_1375) (box_674.swap23)

private theorem box_1377 : Fills 9 10 9 3 1 39 37 :=
  @Fills.splitB 9 3 7 9 0 3 1 0 39 12 25 (box_1371) (box_1376)

private theorem box_1378 : Fills 5 5 4 0 0 12 10 :=
  check_sound (decodeTree 8 63 1324053674612064459600969208358846399848987127381090038747703108582841341002088949656438984917242391541677075650078520721427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1379 : Fills 9 5 4 0 0 20 20 :=
  @Fills.splitA 4 5 5 4 0 0 0 8 12 10 10 (box_775) (box_1378)

private theorem box_1380 : Fills 9 5 9 3 1 36 17 :=
  @Fills.splitC 9 5 4 5 0 3 0 1 20 16 17 (box_1379) (box_73)

private theorem box_1381 : Fills 9 10 9 6 2 33 34 :=
  @Fills.splitB 9 5 5 9 3 3 1 1 33 17 17 (box_1380) (box_1380)

private theorem box_1382 : Fills 9 10 18 9 3 72 31 :=
  @Fills.splitC 9 10 9 9 3 6 1 2 39 33 31 (box_1377) (box_1381)

private theorem box_1383 : Fills 9 19 18 18 3 63 59 :=
  @Fills.splitB 9 9 10 18 9 9 0 3 63 28 31 (box_1369) (box_1382)

private theorem box_1384 : Fills 9 3 4 0 1 17 12 :=
  check_sound (decodeTree 8 63 130630404483571446299995766280180697486670114678740332997359695219329015095287647598843411994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1385 : Fills 9 9 4 2 1 15 35 :=
  @Fills.splitB 9 3 6 4 0 2 1 0 15 12 23 (box_1384) (box_810.swap23)

private theorem box_1386 : Fills 5 6 5 1 1 12 12 :=
  check_sound (decodeTree 8 63 200190533243017247037813416229371994628006219820418797111675071514384864327523393024565139581790702538808239009421405371165425986799136102492557331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1387 : Fills 9 6 5 2 0 20 23 :=
  @Fills.splitA 4 5 6 5 1 1 0 8 12 11 12 (box_247) (box_1386)

private theorem box_1388 : Fills 9 9 5 2 1 20 35 :=
  @Fills.splitB 9 3 6 5 0 2 1 0 20 12 23 (box_4.swap23) (box_1387)

private theorem box_1389 : Fills 9 9 9 4 2 35 33 :=
  @Fills.splitC 9 9 4 5 2 2 1 1 15 20 33 (box_1385) (box_1388)

private theorem box_1390 : Fills 9 19 9 10 4 29 67 :=
  @Fills.splitB 9 9 10 9 4 6 2 2 29 33 34 (box_1389) (box_1381)

private theorem box_1391 : Fills 9 19 19 21 7 62 56 :=
  @Fills.splitC 9 19 9 10 10 11 4 3 29 33 56 (box_1390) (box_1361)

private theorem box_1392 : Fills 9 19 37 39 10 125 38 :=
  @Fills.splitC 9 19 18 19 18 21 3 7 63 62 38 (box_1383) (box_1391)

private theorem box_1393 : Fills 9 38 37 83 16 81 71 :=
  @Fills.splitB 9 19 19 37 44 39 6 10 81 33 38 (box_1365) (box_1392)

private theorem box_1394 : Fills 9 75 37 164 27 0 141 :=
  @Fills.splitB 9 37 38 37 81 83 11 16 0 70 71 (box_1364) (box_1393)

private theorem box_1395 : Fills 4 8 4 2 4 4 13 :=
  check_sound (decodeTree 16 63 3615826438128060139030091038294798139172292865904676648384987969702460854832653658180499853215985837076615386589790803854051999326648314380357560334699267306823747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1396 : Fills 9 8 4 5 1 10 26 :=
  @Fills.splitA 4 5 8 4 2 3 1 4 6 13 13 (box_1395) (box_589)

private theorem box_1397 : Fills 4 8 5 0 7 9 12 :=
  @Fills.splitB 4 2 6 5 0 0 3 4 9 2 10 (box_658.swap13) (box_148)

private theorem box_1398 : Fills 5 3 5 1 1 8 7 :=
  check_sound (decodeTree 8 63 402537586682964470225189576183104190753241912324716289929748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1399 : Fills 5 5 5 0 5 9 11 :=
  check_sound (decodeTree 8 63 45538500772496019505698887861059699264648154084037724659165737210390411960027371841744068437718564301971586010839711500421123124381714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1400 : Fills 5 8 5 1 6 8 18 :=
  @Fills.splitB 5 3 5 5 1 0 1 5 8 7 11 (box_1398) (box_1399)

private theorem box_1401 : Fills 9 8 5 1 6 17 30 :=
  @Fills.splitA 4 5 8 5 0 1 6 9 8 12 18 (box_1397) (box_1400)

private theorem box_1402 : Fills 9 8 9 6 7 27 25 :=
  @Fills.splitC 9 8 4 5 5 1 1 6 10 17 25 (box_1396) (box_1401)

private theorem box_1403 : Fills 5 4 5 1 4 7 8 :=
  check_sound (decodeTree 8 63 140394222846498078074411927344823679444557376319461055519088177025950867507685734474923804801817457684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1404 : Fills 9 4 5 2 3 14 13 :=
  @Fills.splitA 4 5 4 5 1 1 3 7 7 5 8 (box_291) (box_1403)

private theorem box_1405 : Fills 9 4 9 3 4 30 12 :=
  @Fills.splitC 9 4 4 5 1 2 1 3 16 14 12 (box_298.swap23) (box_1404)

private theorem box_1406 : Fills 9 6 4 0 2 15 27 :=
  @Fills.splitA 4 5 6 4 0 0 2 6 9 13 14 (box_495.swap23) (box_44)

private theorem box_1407 : Fills 9 6 5 0 3 18 27 :=
  @Fills.splitA 4 5 6 5 0 0 3 8 10 12 15 (box_85) (box_244)

private theorem box_1408 : Fills 9 6 9 0 5 33 27 :=
  @Fills.splitC 9 6 4 5 0 0 2 3 15 18 27 (box_1406) (box_1407)

private theorem box_1409 : Fills 9 10 9 3 9 30 39 :=
  @Fills.splitB 9 4 6 9 3 0 4 5 30 12 27 (box_1405) (box_1408)

private theorem box_1410 : Fills 9 18 9 9 16 24 64 :=
  @Fills.splitB 9 8 10 9 6 3 7 9 24 25 39 (box_1402) (box_1409)

private theorem box_1411 : Fills 9 5 5 0 5 20 16 :=
  @Fills.splitA 4 5 5 5 0 0 5 9 11 7 9 (box_115.swap23) (box_1399.swap23)

private theorem box_1412 : Fills 9 9 5 0 5 20 36 :=
  @Fills.splitB 9 4 5 5 0 0 0 5 20 20 16 (box_1379.swap23) (box_1411)

private theorem box_1413 : Fills 9 5 5 2 3 15 18 :=
  @Fills.splitA 4 5 5 5 0 2 3 7 8 9 9 (box_115) (box_116.swap23)

private theorem box_1414 : Fills 9 9 5 4 5 13 32 :=
  @Fills.splitB 9 4 5 5 2 2 2 3 13 14 18 (box_289.swap23) (box_1413)

private theorem box_1415 : Fills 9 9 10 4 10 33 32 :=
  @Fills.splitC 9 9 5 5 0 4 5 5 20 13 32 (box_1412) (box_1414)

private theorem box_1416 : Fills 9 18 10 9 18 28 64 :=
  @Fills.splitB 9 9 9 10 4 5 10 8 28 32 32 (box_1415) (box_306)

private theorem box_1417 : Fills 9 18 19 18 34 52 55 :=
  @Fills.splitC 9 18 9 10 9 9 16 18 24 28 55 (box_1410) (box_1416)

private theorem box_1418 : Fills 4 8 4 0 2 7 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313479747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1419 : Fills 5 8 4 1 1 9 17 :=
  check_sound (decodeTree 16 63 286475539679627936675647673207918833409004523218822121376160557505904027782678350566238866034744541993391601355698212949930610747212525286893714701140182064134385370702852190109600658204786755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1420 : Fills 9 8 4 1 1 16 33 :=
  @Fills.splitA 4 5 8 4 0 1 1 7 9 16 17 (box_1418) (box_1419)

private theorem box_1421 : Fills 4 8 5 0 6 7 16 :=
  @Fills.splitB 4 4 4 5 0 0 3 3 7 8 8 (box_1171) (box_1171)

private theorem box_1422 : Fills 9 8 5 0 6 17 34 :=
  @Fills.splitA 4 5 8 5 0 0 6 7 10 16 18 (box_1421) (box_39.swap23)

private theorem box_1423 : Fills 9 8 9 1 7 33 33 :=
  @Fills.splitC 9 8 4 5 1 0 1 6 16 17 33 (box_1420) (box_1422)

private theorem box_1424 : Fills 4 5 5 2 4 5 7 :=
  check_sound (decodeTree 8 63 140394222846497580753072655135877735974773608481019188491643460155536637744638077075836384355707105364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1425 : Fills 9 5 5 2 4 14 17 :=
  @Fills.splitA 4 5 5 5 2 0 4 5 9 7 10 (box_1424) (box_131)

private theorem box_1426 : Fills 9 5 9 4 4 30 15 :=
  @Fills.splitC 9 5 4 5 2 2 0 4 16 14 15 (box_1321) (box_1425)

private theorem box_1427 : Fills 9 6 4 0 2 17 24 :=
  @Fills.splitA 4 5 6 4 0 0 2 8 9 10 14 (box_41) (box_44)

private theorem box_1428 : Fills 9 6 9 3 5 31 21 :=
  @Fills.splitC 9 6 4 5 0 3 2 3 17 14 21 (box_1427) (box_89)

private theorem box_1429 : Fills 9 11 9 7 9 27 36 :=
  @Fills.splitB 9 5 6 9 4 3 4 5 27 15 21 (box_1426) (box_1428)

private theorem box_1430 : Fills 9 19 9 8 16 26 69 :=
  @Fills.splitB 9 8 11 9 1 7 7 9 26 33 36 (box_1423) (box_1429)

private theorem box_1431 : Fills 9 4 4 1 1 13 17 :=
  check_sound (decodeTree 16 63 286475539679626923610323239371746442896574656638402072214927755154459639500122763861441449801216262653089577646076559077719423249655522806373662551825593438997297191752322355543056616599871554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1432 : Fills 4 5 4 0 4 4 11 :=
  check_sound (decodeTree 8 63 2043004829414677526118987899474183979165340601820837047785297355515807366664086931074860051).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1433 : Fills 9 5 4 1 3 13 18 :=
  @Fills.splitA 4 5 5 4 0 1 3 4 9 11 7 (box_1432) (box_275.swap23)

private theorem box_1434 : Fills 9 9 4 2 4 12 35 :=
  @Fills.splitB 9 4 5 4 1 1 1 3 12 17 18 (box_1431) (box_1433)

private theorem box_1435 : Fills 9 9 10 5 9 31 32 :=
  @Fills.splitC 9 9 4 6 2 3 4 5 12 19 32 (box_1434) (box_305)

private theorem box_1436 : Fills 9 10 5 2 4 18 38 :=
  @Fills.splitB 9 5 5 5 1 1 2 2 18 19 19 (box_70) (box_70)

private theorem box_1437 : Fills 4 5 5 0 5 6 10 :=
  check_sound (decodeTree 8 63 9099377463533823278420625909849246724300824123746245682507030696478860800083199378363630482112989741076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1438 : Fills 9 5 5 2 3 14 19 :=
  @Fills.splitA 4 5 5 5 0 2 3 6 8 10 9 (box_1437) (box_116.swap23)

private theorem box_1439 : Fills 9 10 5 4 7 12 36 :=
  @Fills.splitB 9 5 5 5 2 2 4 3 12 17 19 (box_1425) (box_1438)

private theorem box_1440 : Fills 9 10 10 6 11 30 34 :=
  @Fills.splitC 9 10 5 5 2 4 4 7 18 12 34 (box_1436) (box_1439)

private theorem box_1441 : Fills 9 19 10 11 20 25 66 :=
  @Fills.splitB 9 9 10 10 5 6 9 11 25 32 34 (box_1435) (box_1440)

private theorem box_1442 : Fills 9 19 19 19 36 51 58 :=
  @Fills.splitC 9 19 9 10 8 11 16 20 26 25 58 (box_1430) (box_1441)

private theorem box_1443 : Fills 9 37 19 37 70 33 113 :=
  @Fills.splitB 9 18 19 19 18 19 34 36 33 55 58 (box_1417) (box_1442)

private theorem box_1444 : Fills 9 12 9 6 10 28 42 :=
  @Fills.splitB 9 6 6 9 3 3 5 5 28 21 21 (box_1428) (box_1428)

private theorem box_1445 : Fills 9 18 9 9 15 25 63 :=
  @Fills.splitB 9 6 12 9 3 6 5 10 25 21 42 (box_1428) (box_1444)

private theorem box_1446 : Fills 9 4 5 1 4 17 12 :=
  @Fills.splitA 4 5 4 5 1 0 4 7 10 5 7 (box_291) (box_615.swap23)

private theorem box_1447 : Fills 9 9 5 2 6 16 33 :=
  @Fills.splitB 9 4 5 5 1 1 4 2 16 12 21 (box_1446) (box_80.swap23)

private theorem box_1448 : Fills 9 9 5 2 5 17 33 :=
  @Fills.splitB 9 4 5 5 1 1 3 2 17 13 20 (box_1433.swap23) (box_52)

private theorem box_1449 : Fills 9 9 10 4 11 33 31 :=
  @Fills.splitC 9 9 5 5 2 2 6 5 16 17 31 (box_1447) (box_1448)

private theorem box_1450 : Fills 9 18 10 9 19 28 63 :=
  @Fills.splitB 9 9 9 10 4 5 11 8 28 31 32 (box_1449) (box_306)

private theorem box_1451 : Fills 9 18 19 18 34 53 54 :=
  @Fills.splitC 9 18 9 10 9 9 15 19 25 28 54 (box_1445) (box_1450)

private theorem box_1452 : Fills 5 8 4 0 4 8 19 :=
  @Fills.splitB 5 4 4 4 0 0 0 4 8 12 7 (box_927.swap23) (box_725.swap23)

private theorem box_1453 : Fills 9 8 4 0 4 14 35 :=
  @Fills.splitA 4 5 8 4 0 0 4 6 8 16 19 (box_284) (box_1452)

private theorem box_1454 : Fills 4 8 5 0 3 6 20 :=
  check_sound (decodeTree 16 63 391910688212568596758719319985509549326802228019382041496171581004965377549979852518748388781686037085947407077317622333268570673932544730817772629898076142252503851047376926291688444915498686808927174692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1455 : Fills 5 3 5 1 1 13 4 :=
  check_sound (decodeTree 8 63 6293983195896555089683598646920951330310542647577744593428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1456 : Fills 5 5 5 0 1 14 10 :=
  check_sound (decodeTree 8 63 2353228146319533640798705680901238962176448422839400874504607011433388835411678560092554406937554254434000916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1457 : Fills 5 8 5 1 2 13 14 :=
  @Fills.splitB 5 3 5 5 1 0 1 1 13 4 10 (box_1455) (box_1456)

private theorem box_1458 : Fills 9 8 5 1 2 19 34 :=
  @Fills.splitA 4 5 8 5 0 1 2 6 13 20 14 (box_1454) (box_1457)

private theorem box_1459 : Fills 9 8 9 1 6 33 34 :=
  @Fills.splitC 9 8 4 5 0 1 4 2 14 19 34 (box_1453) (box_1458)

private theorem box_1460 : Fills 9 19 9 8 15 26 70 :=
  @Fills.splitB 9 8 11 9 1 7 6 9 26 34 36 (box_1459) (box_1429)

private theorem box_1461 : Fills 4 5 5 2 4 6 6 :=
  check_sound (decodeTree 8 63 4694645373894269890113978154734578017663822167375855485983952209358825219602877329071402348662300479166036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1462 : Fills 9 5 5 2 4 15 16 :=
  @Fills.splitA 4 5 5 5 2 0 4 6 9 6 10 (box_1461) (box_131)

private theorem box_1463 : Fills 9 5 2 0 1 7 23 :=
  check_sound (decodeTree 16 63 39411670449696134455250176693495087423203004990104251876533219622823366744867808074033632550417885908672709400535106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1464 : Fills 9 5 3 1 1 9 22 :=
  check_sound (decodeTree 16 63 16213497198816765344830450213682671494976996505819693435669866162522984135179567263724437028522334659838847356668794675462432943792433368719152372979836018162899928443211822354754).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1465 : Fills 9 5 5 1 2 16 22 :=
  @Fills.splitC 9 5 2 3 0 1 1 1 7 9 22 (box_1463) (box_1464)

private theorem box_1466 : Fills 9 10 5 3 6 14 38 :=
  @Fills.splitB 9 5 5 5 2 1 4 2 14 16 22 (box_1462) (box_1465)

private theorem box_1467 : Fills 4 5 5 0 0 10 10 :=
  check_sound (decodeTree 8 63 662995184709077982176616100278644648545102062539163972406446280824952742250858903398766935664264348135804283099644317777940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1468 : Fills 5 5 5 0 0 10 15 :=
  check_sound (decodeTree 8 63 3130918144237839816945960063295230371040001615832028794019643784300367821491087145892437879750321529633511115043633020702290479475067914981851156).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1469 : Fills 9 5 5 0 0 20 25 :=
  @Fills.splitA 4 5 5 5 0 0 0 10 10 10 15 (box_1467) (box_1468)

private theorem box_1470 : Fills 9 10 5 0 5 20 41 :=
  @Fills.splitB 9 5 5 5 0 0 0 5 20 25 16 (box_1469) (box_1411)

private theorem box_1471 : Fills 9 10 10 3 11 34 38 :=
  @Fills.splitC 9 10 5 5 3 0 6 5 14 20 38 (box_1466) (box_1470)

private theorem box_1472 : Fills 9 19 10 8 19 29 70 :=
  @Fills.splitB 9 9 10 10 5 3 8 11 29 32 38 (box_306) (box_1471)

private theorem box_1473 : Fills 9 19 19 16 34 55 62 :=
  @Fills.splitC 9 19 9 10 8 8 15 19 26 29 62 (box_1460) (box_1472)

private theorem box_1474 : Fills 9 37 19 34 68 37 116 :=
  @Fills.splitB 9 18 19 19 18 16 34 34 37 54 62 (box_1451) (box_1473)

private theorem box_1475 : Fills 9 37 38 71 138 70 79 :=
  @Fills.splitC 9 37 19 19 37 34 70 68 33 37 79 (box_1443) (box_1474)

private theorem box_1476 : Fills 9 10 5 4 6 13 36 :=
  @Fills.splitB 9 5 5 5 2 2 3 3 13 18 18 (box_1413) (box_1413)

private theorem box_1477 : Fills 9 10 10 6 10 31 34 :=
  @Fills.splitC 9 10 5 5 2 4 4 6 18 13 34 (box_1436) (box_1476)

private theorem box_1478 : Fills 9 19 10 11 18 26 66 :=
  @Fills.splitB 9 9 10 10 5 6 8 10 26 32 34 (box_306) (box_1477)

private theorem box_1479 : Fills 9 19 19 19 34 52 58 :=
  @Fills.splitC 9 19 9 10 8 11 16 18 26 26 58 (box_1430) (box_1478)

private theorem box_1480 : Fills 9 38 19 35 68 36 120 :=
  @Fills.splitB 9 19 19 19 19 16 34 34 36 58 62 (box_1479) (box_1473)

private theorem box_1481 : Fills 9 11 9 7 8 27 37 :=
  @Fills.splitB 9 5 6 9 4 3 4 4 27 15 22 (box_1426) (box_624.swap23)

private theorem box_1482 : Fills 9 19 9 8 14 26 71 :=
  @Fills.splitB 9 8 11 9 1 7 6 8 26 34 37 (box_1459) (box_1481)

private theorem box_1483 : Fills 9 10 5 2 4 17 40 :=
  @Fills.splitB 9 5 5 5 1 1 2 2 17 20 20 (box_52) (box_52)

private theorem box_1484 : Fills 4 5 5 0 5 8 8 :=
  check_sound (decodeTree 8 63 662833794084482827574361517233164585984471185085749453767838819277082688570157162279972071946002842538084828192324524294676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1485 : Fills 9 5 5 0 5 17 19 :=
  @Fills.splitA 4 5 5 5 0 0 5 8 9 8 11 (box_1484) (box_1399)

private theorem box_1486 : Fills 9 10 5 1 7 16 41 :=
  @Fills.splitB 9 5 5 5 0 1 5 2 16 19 22 (box_1485) (box_1465)

private theorem box_1487 : Fills 9 10 10 3 11 33 39 :=
  @Fills.splitC 9 10 5 5 2 1 4 7 17 16 39 (box_1483) (box_1486)

private theorem box_1488 : Fills 9 19 10 8 20 28 71 :=
  @Fills.splitB 9 9 10 10 5 3 9 11 28 32 39 (box_1435) (box_1487)

private theorem box_1489 : Fills 9 19 19 16 34 54 63 :=
  @Fills.splitC 9 19 9 10 8 8 14 20 26 28 63 (box_1482) (box_1488)

private theorem box_1490 : Fills 9 5 4 2 1 15 16 :=
  @Fills.splitA 4 5 5 4 1 1 1 5 10 9 7 (box_626) (box_300)

private theorem box_1491 : Fills 9 5 9 4 5 30 14 :=
  @Fills.splitC 9 5 4 5 2 2 1 4 15 15 14 (box_1490) (box_1462)

private theorem box_1492 : Fills 9 11 9 7 10 27 35 :=
  @Fills.splitB 9 5 6 9 4 3 5 5 27 14 21 (box_1491) (box_1428)

private theorem box_1493 : Fills 9 19 9 8 17 26 68 :=
  @Fills.splitB 9 8 11 9 1 7 7 10 26 33 35 (box_1423) (box_1492)

private theorem box_1494 : Fills 9 10 5 3 6 15 36 :=
  @Fills.splitB 9 5 5 5 2 1 4 2 15 15 21 (box_1462.swap23) (box_80.swap23)

private theorem box_1495 : Fills 9 10 10 6 12 30 33 :=
  @Fills.splitC 9 10 5 5 3 3 6 6 15 15 33 (box_1494) (box_1494)

private theorem box_1496 : Fills 9 19 10 11 21 25 65 :=
  @Fills.splitB 9 9 10 10 5 6 9 12 25 32 33 (box_1435) (box_1495)

private theorem box_1497 : Fills 9 19 19 19 38 51 57 :=
  @Fills.splitC 9 19 9 10 8 11 17 21 26 25 57 (box_1493) (box_1496)

private theorem box_1498 : Fills 9 38 19 35 72 35 120 :=
  @Fills.splitB 9 19 19 19 16 19 34 38 35 63 57 (box_1489) (box_1497)

private theorem box_1499 : Fills 9 38 38 70 140 71 85 :=
  @Fills.splitC 9 38 19 19 35 35 68 72 36 35 85 (box_1480) (box_1498)

private theorem box_1500 : Fills 9 75 38 141 278 0 164 :=
  @Fills.splitB 9 37 38 38 71 70 138 140 0 79 85 (box_1475) (box_1499)

private theorem box_1501 : Fills 4 8 5 1 3 6 17 :=
  check_sound (decodeTree 16 63 70161279251775043308192361888162808638155157696188874287469315647049801687771086809861788541048459845003883540873500487782530740505652533987435133615503924521679371539738308496560753225795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1502 : Fills 5 3 5 1 2 13 3 :=
  check_sound (decodeTree 16 63 32601529382809847332317773271158198004301635982018485527724376483340104116851620323939876898).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1503 : Fills 5 8 5 1 3 13 13 :=
  @Fills.splitB 5 3 5 5 1 0 2 1 13 3 10 (box_1502) (box_1456)

private theorem box_1504 : Fills 9 8 5 2 2 19 30 :=
  @Fills.splitA 4 5 8 5 1 1 2 6 13 17 13 (box_1501) (box_1503)

private theorem box_1505 : Fills 9 8 9 4 4 33 28 :=
  @Fills.splitC 9 8 4 5 2 2 2 2 14 19 28 (box_286) (box_1504)

private theorem box_1506 : Fills 9 4 9 2 2 35 14 :=
  @Fills.splitC 9 4 4 5 1 1 1 1 15 20 14 (box_288) (box_309)

private theorem box_1507 : Fills 9 6 9 3 2 34 22 :=
  @Fills.splitC 9 6 4 5 2 1 0 2 15 19 22 (box_810.swap23) (box_245)

private theorem box_1508 : Fills 9 10 9 5 4 32 36 :=
  @Fills.splitB 9 4 6 9 2 3 2 2 32 14 22 (box_1506) (box_1507)

private theorem box_1509 : Fills 9 18 9 9 8 28 64 :=
  @Fills.splitB 9 8 10 9 4 5 4 4 28 28 36 (box_1505) (box_1508)

private theorem box_1510 : Fills 4 4 5 2 1 6 6 :=
  check_sound (decodeTree 8 63 17908650870396095829404710087474281214953314284245843253547632656516352519899054020118753886616535060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1511 : Fills 4 8 5 3 5 5 11 :=
  @Fills.splitB 4 4 4 5 2 1 1 4 5 6 5 (box_1510) (box_291)

private theorem box_1512 : Fills 5 8 5 3 5 9 11 :=
  @Fills.splitB 5 3 5 5 3 0 2 3 9 1 10 (box_688.swap13) (box_69)

private theorem box_1513 : Fills 9 8 5 6 2 14 22 :=
  @Fills.splitA 4 5 8 5 3 3 2 5 9 11 11 (box_1511) (box_1512)

private theorem box_1514 : Fills 9 8 9 9 5 27 19 :=
  @Fills.splitC 9 8 4 5 3 6 3 2 13 14 19 (box_803) (box_1513)

private theorem box_1515 : Fills 9 10 9 9 6 27 28 :=
  @Fills.splitB 9 2 8 9 0 9 1 5 27 9 19 (box_761.swap23) (box_1514)

private theorem box_1516 : Fills 9 12 9 9 7 27 37 :=
  @Fills.splitB 9 2 10 9 0 9 1 6 27 9 28 (box_761.swap23) (box_1515)

private theorem box_1517 : Fills 9 14 9 9 8 27 46 :=
  @Fills.splitB 9 2 12 9 0 9 1 7 27 9 37 (box_761.swap23) (box_1516)

private theorem box_1518 : Fills 9 16 9 9 9 27 55 :=
  @Fills.splitB 9 2 14 9 0 9 1 8 27 9 46 (box_761.swap23) (box_1517)

private theorem box_1519 : Fills 9 18 9 9 10 27 64 :=
  @Fills.splitB 9 2 16 9 0 9 1 9 27 9 55 (box_761.swap23) (box_1518)

private theorem box_1520 : Fills 9 18 18 18 18 55 55 :=
  @Fills.splitC 9 18 9 9 9 9 8 10 28 27 55 (box_1509) (box_1519)

private theorem box_1521 : Fills 9 5 9 0 3 36 22 :=
  @Fills.splitC 9 5 3 6 0 0 1 2 12 24 22 (box_4) (box_178)

private theorem box_1522 : Fills 9 5 9 4 3 32 15 :=
  @Fills.splitC 9 5 4 5 2 2 0 3 16 16 15 (box_1321) (box_117)

private theorem box_1523 : Fills 9 10 9 4 6 32 37 :=
  @Fills.splitB 9 5 5 9 0 4 3 3 32 22 15 (box_1521) (box_1522)

private theorem box_1524 : Fills 9 10 18 9 10 64 32 :=
  @Fills.splitC 9 10 9 9 4 5 6 4 32 32 32 (box_1523) (box_1508)

private theorem box_1525 : Fills 9 19 18 18 18 55 60 :=
  @Fills.splitB 9 9 10 18 9 9 8 10 55 28 32 (box_1509.swap23) (box_1524)

private theorem box_1526 : Fills 9 37 18 36 36 37 115 :=
  @Fills.splitB 9 18 19 18 18 18 18 18 37 55 60 (box_1520) (box_1525)

private theorem box_1527 : Fills 9 8 4 4 0 14 25 :=
  @Fills.splitA 4 5 8 4 2 2 0 6 8 11 14 (box_772.swap23) (box_285)

private theorem box_1528 : Fills 4 4 5 2 3 4 6 :=
  check_sound (decodeTree 8 63 260605169323664388349102719054256131678362075481568292566297304500360363498814826131075604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1529 : Fills 4 8 5 2 7 4 14 :=
  @Fills.splitB 4 4 4 5 0 2 4 3 4 8 6 (box_274) (box_1528)

private theorem box_1530 : Fills 5 8 5 3 6 9 10 :=
  @Fills.splitB 5 3 5 5 3 0 1 5 9 2 8 (box_688) (box_330.swap23)

private theorem box_1531 : Fills 9 8 5 5 4 13 24 :=
  @Fills.splitA 4 5 8 5 2 3 4 4 9 14 10 (box_1529) (box_1530)

private theorem box_1532 : Fills 9 8 9 9 4 27 20 :=
  @Fills.splitC 9 8 4 5 4 5 0 4 14 13 20 (box_1527) (box_1531)

private theorem box_1533 : Fills 9 10 9 9 5 27 29 :=
  @Fills.splitB 9 2 8 9 0 9 1 4 27 9 20 (box_761.swap23) (box_1532)

private theorem box_1534 : Fills 9 12 9 9 6 27 38 :=
  @Fills.splitB 9 2 10 9 0 9 1 5 27 9 29 (box_761.swap23) (box_1533)

private theorem box_1535 : Fills 9 14 9 9 7 27 47 :=
  @Fills.splitB 9 2 12 9 0 9 1 6 27 9 38 (box_761.swap23) (box_1534)

private theorem box_1536 : Fills 9 16 9 9 8 27 56 :=
  @Fills.splitB 9 2 14 9 0 9 1 7 27 9 47 (box_761.swap23) (box_1535)

private theorem box_1537 : Fills 9 18 9 9 9 27 65 :=
  @Fills.splitB 9 2 16 9 0 9 1 8 27 9 56 (box_761.swap23) (box_1536)

private theorem box_1538 : Fills 9 9 10 5 5 35 32 :=
  @Fills.splitC 9 9 4 6 2 3 2 3 14 21 32 (box_1506.swap23) (box_771)

private theorem box_1539 : Fills 9 18 10 10 10 30 64 :=
  @Fills.splitB 9 9 9 10 5 5 5 5 30 32 32 (box_1538) (box_1538)

private theorem box_1540 : Fills 9 18 19 19 19 57 55 :=
  @Fills.splitC 9 18 9 10 9 10 9 10 27 30 55 (box_1537) (box_1539)

private theorem box_1541 : Fills 9 11 9 9 7 27 32 :=
  @Fills.splitB 9 3 8 9 0 9 2 5 27 13 19 (box_609.swap23) (box_1514)

private theorem box_1542 : Fills 9 13 9 9 8 27 41 :=
  @Fills.splitB 9 2 11 9 0 9 1 7 27 9 32 (box_761.swap23) (box_1541)

private theorem box_1543 : Fills 9 15 9 9 9 27 50 :=
  @Fills.splitB 9 2 13 9 0 9 1 8 27 9 41 (box_761.swap23) (box_1542)

private theorem box_1544 : Fills 9 17 9 9 10 27 59 :=
  @Fills.splitB 9 2 15 9 0 9 1 9 27 9 50 (box_761.swap23) (box_1543)

private theorem box_1545 : Fills 9 19 9 9 11 27 68 :=
  @Fills.splitB 9 2 17 9 0 9 1 10 27 9 59 (box_761.swap23) (box_1544)

private theorem box_1546 : Fills 9 10 10 4 8 36 36 :=
  @Fills.splitC 9 10 5 5 2 2 4 4 18 18 36 (box_1436) (box_1436)

private theorem box_1547 : Fills 9 19 10 9 13 31 68 :=
  @Fills.splitB 9 9 10 10 5 4 5 8 31 32 36 (box_1538) (box_1546)

private theorem box_1548 : Fills 9 19 19 18 24 58 59 :=
  @Fills.splitC 9 19 9 10 9 9 11 13 27 31 59 (box_1545) (box_1547)

private theorem box_1549 : Fills 9 37 19 37 43 39 114 :=
  @Fills.splitB 9 18 19 19 19 18 19 24 39 55 59 (box_1540) (box_1548)

private theorem box_1550 : Fills 9 37 37 73 79 76 78 :=
  @Fills.splitC 9 37 18 19 36 37 36 43 37 39 78 (box_1526) (box_1549)

private theorem box_1551 : Fills 9 11 9 9 6 27 33 :=
  @Fills.splitB 9 3 8 9 0 9 2 4 27 13 20 (box_609.swap23) (box_1532)

private theorem box_1552 : Fills 9 13 9 9 7 27 42 :=
  @Fills.splitB 9 2 11 9 0 9 1 6 27 9 33 (box_761.swap23) (box_1551)

private theorem box_1553 : Fills 9 15 9 9 8 27 51 :=
  @Fills.splitB 9 2 13 9 0 9 1 7 27 9 42 (box_761.swap23) (box_1552)

private theorem box_1554 : Fills 9 17 9 9 9 27 60 :=
  @Fills.splitB 9 2 15 9 0 9 1 8 27 9 51 (box_761.swap23) (box_1553)

private theorem box_1555 : Fills 9 19 9 9 10 27 69 :=
  @Fills.splitB 9 2 17 9 0 9 1 9 27 9 60 (box_761.swap23) (box_1554)

private theorem box_1556 : Fills 9 3 5 0 3 21 9 :=
  check_sound (decodeTree 8 63 36785585486361412037026355727268874280861876197134815293079252612751473087581108948535631204472233248046618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1557 : Fills 9 9 5 0 4 21 36 :=
  @Fills.splitB 9 3 6 5 0 0 3 1 21 9 27 (box_1556) (box_1335.swap23)

private theorem box_1558 : Fills 9 9 10 4 7 36 32 :=
  @Fills.splitC 9 9 5 5 0 4 4 3 21 15 32 (box_1557) (box_1522.swap23)

private theorem box_1559 : Fills 9 10 5 3 1 18 39 :=
  @Fills.splitB 9 4 6 5 3 0 0 1 18 12 27 (box_628.swap23) (box_1335.swap23)

private theorem box_1560 : Fills 9 10 10 5 5 35 37 :=
  @Fills.splitC 9 10 5 5 3 2 1 4 18 17 37 (box_1559) (box_1483)

private theorem box_1561 : Fills 9 19 10 9 12 31 69 :=
  @Fills.splitB 9 9 10 10 4 5 7 5 31 32 37 (box_1558) (box_1560)

private theorem box_1562 : Fills 9 19 19 18 22 58 60 :=
  @Fills.splitC 9 19 9 10 9 9 10 12 27 31 60 (box_1555) (box_1561)

private theorem box_1563 : Fills 9 19 37 36 40 113 42 :=
  @Fills.splitC 9 19 18 19 18 18 18 22 55 58 42 (box_1525) (box_1562)

private theorem box_1564 : Fills 9 10 18 9 12 64 31 :=
  @Fills.splitC 9 10 9 9 4 5 7 5 32 32 31 (box_1558.swap23) (box_1538.swap23)

private theorem box_1565 : Fills 9 19 18 18 22 55 58 :=
  @Fills.splitB 9 9 10 18 9 9 10 12 55 27 31 (box_1519.swap23) (box_1564)

private theorem box_1566 : Fills 9 13 9 9 9 27 40 :=
  @Fills.splitB 9 2 11 9 0 9 1 8 27 9 31 (box_761.swap23) (box_619.swap23)

private theorem box_1567 : Fills 9 15 9 9 10 27 49 :=
  @Fills.splitB 9 2 13 9 0 9 1 9 27 9 40 (box_761.swap23) (box_1566)

private theorem box_1568 : Fills 9 17 9 9 11 27 58 :=
  @Fills.splitB 9 2 15 9 0 9 1 10 27 9 49 (box_761.swap23) (box_1567)

private theorem box_1569 : Fills 9 19 9 9 12 27 67 :=
  @Fills.splitB 9 2 17 9 0 9 1 11 27 9 58 (box_761.swap23) (box_1568)

private theorem box_1570 : Fills 9 10 10 8 6 32 31 :=
  @Fills.splitC 9 10 5 5 4 4 3 3 16 16 31 (box_74.swap23) (box_74.swap23)

private theorem box_1571 : Fills 9 19 10 13 11 27 63 :=
  @Fills.splitB 9 9 10 10 5 8 5 6 27 32 31 (box_1538) (box_1570)

private theorem box_1572 : Fills 9 19 19 22 23 54 54 :=
  @Fills.splitC 9 19 9 10 9 13 12 11 27 27 54 (box_1569) (box_1571)

private theorem box_1573 : Fills 9 19 37 40 45 109 36 :=
  @Fills.splitC 9 19 18 19 18 22 22 23 55 54 36 (box_1565) (box_1572)

private theorem box_1574 : Fills 9 38 37 76 85 73 78 :=
  @Fills.splitB 9 19 19 37 36 40 40 45 73 42 36 (box_1563) (box_1573)

private theorem box_1575 : Fills 9 75 37 149 164 0 156 :=
  @Fills.splitB 9 37 38 37 73 76 79 85 0 78 78 (box_1550) (box_1574)

private theorem box_1576 : Fills 4 8 4 2 2 5 13 :=
  check_sound (decodeTree 16 63 286475284663383513497968851967083165755574943464578352953313937539883900455428074867296338137100155051607477563165017154932464218263336268268617277428061297134760059836261954654126134857830467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1577 : Fills 9 8 4 4 0 12 29 :=
  @Fills.splitA 4 5 8 4 2 2 0 5 7 13 16 (box_1576) (box_773.swap23)

private theorem box_1578 : Fills 9 2 5 0 2 21 6 :=
  check_sound (decodeTree 8 63 36785707972402126685901409063180170857687929521514025016819028996301515597806507666487512898559305730108954).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1579 : Fills 9 8 5 0 3 21 33 :=
  @Fills.splitB 9 2 6 5 0 0 2 1 21 6 27 (box_1578) (box_1335.swap23)

private theorem box_1580 : Fills 9 8 9 4 3 33 29 :=
  @Fills.splitC 9 8 4 5 4 0 0 3 12 21 29 (box_1577) (box_1579)

private theorem box_1581 : Fills 9 18 9 9 7 28 65 :=
  @Fills.splitB 9 8 10 9 4 5 3 4 28 29 36 (box_1580) (box_1508)

private theorem box_1582 : Fills 9 18 10 10 8 31 64 :=
  @Fills.splitB 9 9 9 10 5 5 4 4 31 32 32 (box_1508.swap23) (box_1508.swap23)

private theorem box_1583 : Fills 9 18 19 19 15 59 55 :=
  @Fills.splitC 9 18 9 10 9 10 7 8 28 31 55 (box_1581) (box_1582)

private theorem box_1584 : Fills 9 10 8 5 5 27 35 :=
  @Fills.splitB 9 5 5 8 2 3 2 3 27 19 16 (box_1504.swap23) (box_40)

private theorem box_1585 : Fills 9 19 8 9 9 23 68 :=
  @Fills.splitB 9 9 10 8 4 5 4 5 23 33 35 (box_1505.swap23) (box_1584)

private theorem box_1586 : Fills 5 4 5 0 1 10 11 :=
  check_sound (decodeTree 8 63 8976887150965783471617422262233886602553677532146187204524787524396402509304663927363424655375503876115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1587 : Fills 9 4 5 0 1 19 19 :=
  @Fills.splitA 4 5 4 5 0 0 1 9 10 8 11 (box_1339.swap23) (box_1586)

private theorem box_1588 : Fills 9 9 5 3 2 16 36 :=
  @Fills.splitB 9 4 5 5 0 3 1 1 16 19 17 (box_1587) (box_73)

private theorem box_1589 : Fills 9 9 6 0 1 27 39 :=
  @Fills.splitB 9 4 5 6 0 0 0 1 27 18 21 (box_1366) (box_1335)

private theorem box_1590 : Fills 9 9 11 3 3 43 36 :=
  @Fills.splitC 9 9 5 6 3 0 2 1 16 27 36 (box_1588) (box_1589)

private theorem box_1591 : Fills 9 10 5 3 1 20 35 :=
  @Fills.splitB 9 3 7 5 1 2 1 0 20 9 26 (box_1464.swap23) (box_674.swap23)

private theorem box_1592 : Fills 9 10 6 4 6 19 34 :=
  @Fills.splitB 9 5 5 6 2 2 3 3 19 17 17 (box_97) (box_97)

private theorem box_1593 : Fills 9 10 11 7 7 39 31 :=
  @Fills.splitC 9 10 5 6 3 4 1 6 20 19 31 (box_1591) (box_1592)

private theorem box_1594 : Fills 9 19 11 10 10 36 67 :=
  @Fills.splitB 9 9 10 11 3 7 3 7 36 36 31 (box_1590) (box_1593)

private theorem box_1595 : Fills 9 19 19 19 19 59 58 :=
  @Fills.splitC 9 19 8 11 9 10 9 10 23 36 58 (box_1585) (box_1594)

private theorem box_1596 : Fills 9 37 19 38 34 40 113 :=
  @Fills.splitB 9 18 19 19 19 19 15 19 40 55 58 (box_1583) (box_1595)

private theorem box_1597 : Fills 9 37 38 76 68 80 75 :=
  @Fills.splitC 9 37 19 19 38 38 34 34 40 40 75 (box_1596) (box_1596)

private theorem box_1598 : Fills 4 5 5 1 1 10 7 :=
  check_sound (decodeTree 8 63 260605169327369761706701853639344014105451284156514695554915495691488467222938708261589012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1599 : Fills 5 5 5 0 2 10 13 :=
  check_sound (decodeTree 8 63 498317340223196818072971662329722442183933107827239453072680716672118432348186572640787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1600 : Fills 9 5 5 1 1 20 20 :=
  @Fills.splitA 4 5 5 5 1 0 1 10 10 7 13 (box_1598) (box_1599)

private theorem box_1601 : Fills 9 9 5 2 2 19 35 :=
  @Fills.splitB 9 4 5 5 1 1 1 1 19 15 20 (box_309) (box_1600)

private theorem box_1602 : Fills 9 9 9 4 4 33 33 :=
  @Fills.splitC 9 9 4 5 2 2 2 2 14 19 33 (box_1506.swap23) (box_1601)

private theorem box_1603 : Fills 9 19 9 9 8 28 69 :=
  @Fills.splitB 9 9 10 9 4 5 4 4 28 33 36 (box_1602) (box_1508)

private theorem box_1604 : Fills 9 6 4 1 1 17 22 :=
  @Fills.splitA 4 5 6 4 0 1 1 8 9 10 12 (box_41) (box_462)

private theorem box_1605 : Fills 9 10 4 1 1 17 40 :=
  @Fills.splitB 9 4 6 4 0 1 0 1 17 18 22 (box_273) (box_1604)

private theorem box_1606 : Fills 9 5 3 2 0 9 20 :=
  check_sound (decodeTree 8 63 173800209859554179201205384637051947958318876358117770312038726263790390060636176219723413379615995713440461970990991749310708322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1607 : Fills 9 5 6 2 1 21 20 :=
  @Fills.splitC 9 5 3 3 0 2 1 0 12 9 20 (box_4) (box_1606)

private theorem box_1608 : Fills 9 10 6 4 4 19 37 :=
  @Fills.splitB 9 5 5 6 2 2 1 3 19 20 17 (box_1607) (box_97)

private theorem box_1609 : Fills 9 10 10 5 5 36 36 :=
  @Fills.splitC 9 10 4 6 1 4 1 4 17 19 36 (box_1605) (box_1608)

private theorem box_1610 : Fills 9 19 10 10 9 31 68 :=
  @Fills.splitB 9 9 10 10 5 5 4 5 31 32 36 (box_1508.swap23) (box_1609)

private theorem box_1611 : Fills 9 19 19 19 17 59 59 :=
  @Fills.splitC 9 19 9 10 9 10 8 9 28 31 59 (box_1603) (box_1610)

private theorem box_1612 : Fills 9 2 4 1 1 13 6 :=
  check_sound (decodeTree 8 63 260107842296684794930777597953638154254706514958147221586291333862678144077480463484730402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1613 : Fills 9 2 9 2 1 36 5 :=
  @Fills.splitC 9 2 4 5 1 1 1 0 13 23 5 (box_1612) (box_28.swap23)

private theorem box_1614 : Fills 4 4 4 0 0 8 8 :=
  check_sound (decodeTree 8 63 29729633088840383390378096659491261336632794191053017789120665732659111816445972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1615 : Fills 9 4 4 0 0 20 16 :=
  @Fills.splitA 4 5 4 4 0 0 0 8 12 8 8 (box_1614) (box_927)

private theorem box_1616 : Fills 4 4 5 2 2 5 6 :=
  check_sound (decodeTree 8 63 260605169320422222217962700051055889561442225884032715891191512586612178936644310831575572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1617 : Fills 5 4 5 2 2 9 6 :=
  check_sound (decodeTree 8 63 130630418102166759611225159873375112660206867976460727149357912528757951739663907424918123092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1618 : Fills 9 4 5 4 0 14 12 :=
  @Fills.splitA 4 5 4 5 2 2 0 5 9 6 6 (box_1616) (box_1617)

private theorem box_1619 : Fills 9 4 9 4 0 34 12 :=
  @Fills.splitC 9 4 4 5 0 4 0 0 20 14 12 (box_1615) (box_1618)

private theorem box_1620 : Fills 9 9 3 0 3 11 39 :=
  check_sound (decodeTree 16 63 69634394283468294897320692790744351305393253797240314948925973123079283561014575615726434213891539436810095312759517216541167045252681686044711740259021898686198209771484376311177522516019).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1621 : Fills 9 9 9 0 4 38 39 :=
  @Fills.splitC 9 9 3 6 0 0 3 1 11 27 39 (box_1620) (box_1589)

private theorem box_1622 : Fills 9 13 9 4 4 34 51 :=
  @Fills.splitB 9 4 9 9 4 0 0 4 34 12 39 (box_1619) (box_1621)

private theorem box_1623 : Fills 9 15 9 6 5 32 56 :=
  @Fills.splitB 9 2 13 9 2 4 1 4 32 5 51 (box_1613) (box_1622)

private theorem box_1624 : Fills 9 17 9 8 6 30 61 :=
  @Fills.splitB 9 2 15 9 2 6 1 5 30 5 56 (box_1613) (box_1623)

private theorem box_1625 : Fills 9 19 9 10 7 28 66 :=
  @Fills.splitB 9 2 17 9 2 8 1 6 28 5 61 (box_1613) (box_1624)

private theorem box_1626 : Fills 9 19 19 23 18 55 53 :=
  @Fills.splitC 9 19 9 10 10 13 7 11 28 27 53 (box_1625) (box_1571)

private theorem box_1627 : Fills 9 38 19 42 35 36 112 :=
  @Fills.splitB 9 19 19 19 19 23 17 18 36 59 53 (box_1611) (box_1626)

private theorem box_1628 : Fills 9 38 19 38 38 40 116 :=
  @Fills.splitB 9 19 19 19 19 19 19 19 40 58 58 (box_1595) (box_1595)

private theorem box_1629 : Fills 9 38 38 80 73 76 74 :=
  @Fills.splitC 9 38 19 19 42 38 35 38 36 40 74 (box_1627) (box_1628)

private theorem box_1630 : Fills 9 75 38 156 141 0 149 :=
  @Fills.splitB 9 37 38 38 76 80 68 73 0 75 74 (box_1597) (box_1629)

private theorem box_1631 : Fills 18 75 75 610 0 0 0 :=
  (@Fills.diag 9 9 75 37 38 164 141 27 156 122 0 (box_1394) (box_1500) (box_1575) (box_1630))

private theorem box_1632 : Fills 9 4 6 1 0 23 18 :=
  check_sound (decodeTree 16 63 92559992168478642380574553084032962303086616451810412463036096421869471410863971365745374271637981500966969614198445515432780792815234511679131148924497920102258120142103248046220110404691423502383360940580591606809789563186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1633 : Fills 9 9 6 4 3 20 32 :=
  @Fills.splitB 9 4 5 6 1 3 0 3 20 18 14 (box_1632) (box_89.swap23)

private theorem box_1634 : Fills 18 9 6 7 0 42 63 :=
  @Fills.splitA 9 9 9 6 4 3 0 20 22 32 31 (box_1633) (box_624)

private theorem box_1635 : Fills 3 6 6 0 4 7 9 :=
  check_sound (decodeTree 8 63 535300721623373220968285889563431671375282445547760798035611966501125792759917421871848699310100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1636 : Fills 8 6 6 1 3 20 21 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 13 9 12 (box_1635) (box_348.swap23)

private theorem box_1637 : Fills 8 10 6 2 3 19 37 :=
  @Fills.splitB 8 4 6 6 1 1 0 3 19 16 21 (box_1144) (box_1636)

private theorem box_1638 : Fills 6 5 6 1 1 15 14 :=
  check_sound (decodeTree 16 63 4563833236027986846480198304387808645851534051677133857911376700431863631589820090526826944162636432107507274034206224818567808761829031694570750612040013419862765301850481506461041478804766772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1639 : Fills 10 5 6 2 0 26 22 :=
  @Fills.splitA 4 6 5 6 1 1 0 11 15 8 14 (box_247.swap23) (box_1638)

private theorem box_1640 : Fills 10 10 6 3 2 25 43 :=
  @Fills.splitB 10 5 5 6 2 1 0 2 25 22 21 (box_1639) (box_137.swap23)

private theorem box_1641 : Fills 18 10 6 5 0 44 80 :=
  @Fills.splitA 8 10 10 6 2 3 0 19 25 37 43 (box_1637) (box_1640)

private theorem box_1642 : Fills 18 19 6 12 0 37 143 :=
  @Fills.splitB 18 9 10 6 7 5 0 0 37 63 80 (box_1634) (box_1641)

private theorem box_1643 : Fills 18 38 6 24 0 25 286 :=
  @Fills.splitB 18 19 19 6 12 12 0 0 25 143 143 (box_1642) (box_1642)

private theorem box_1644 : Fills 5 4 6 1 1 14 8 :=
  check_sound (decodeTree 8 63 84409820777334301562073199066338212826710624208373086452551235213287114946038795100755342315939995777437424264149295783956).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1645 : Fills 9 4 6 1 1 24 16 :=
  @Fills.splitA 4 5 4 6 0 1 1 10 14 8 8 (box_41.swap23) (box_1644)

private theorem box_1646 : Fills 5 5 6 2 2 13 8 :=
  check_sound (decodeTree 16 63 966399741102264246036845599743084192035397826437119320361851510730480220005739847233734947359898208277273946491223992095770062314332166419321688778067176801251028181192756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1647 : Fills 9 5 6 2 2 23 17 :=
  @Fills.splitA 4 5 5 6 0 2 2 10 13 9 8 (box_148.swap23) (box_1646)

private theorem box_1648 : Fills 9 9 6 3 3 22 33 :=
  @Fills.splitB 9 4 5 6 1 2 1 2 22 16 17 (box_1645) (box_1647)

private theorem box_1649 : Fills 18 9 6 6 0 43 67 :=
  @Fills.splitA 9 9 9 6 3 3 0 22 21 33 34 (box_1648) (box_771)

private theorem box_1650 : Fills 5 5 6 1 2 14 10 :=
  check_sound (decodeTree 16 63 878909620943578186507598515920030855539000765028336857024928412734220961011860576775621675256867076269975866142569650276573339428250081231558178987100268400692).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1651 : Fills 9 5 6 2 1 23 19 :=
  @Fills.splitA 4 5 5 6 1 1 1 9 14 9 10 (box_243.swap23) (box_1650)

private theorem box_1652 : Fills 9 10 6 4 3 21 36 :=
  @Fills.splitB 9 5 5 6 2 2 2 1 21 17 19 (box_1647) (box_1651)

private theorem box_1653 : Fills 9 10 6 3 4 21 38 :=
  @Fills.splitB 9 5 5 6 2 1 2 2 21 18 20 (box_212.swap23) (box_87.swap23)

private theorem box_1654 : Fills 18 10 6 7 0 42 74 :=
  @Fills.splitA 9 9 10 6 4 3 0 21 21 36 38 (box_1652) (box_1653)

private theorem box_1655 : Fills 18 19 6 13 0 36 141 :=
  @Fills.splitB 18 9 10 6 6 7 0 0 36 67 74 (box_1649) (box_1654)

private theorem box_1656 : Fills 18 38 6 25 0 24 284 :=
  @Fills.splitB 18 19 19 6 12 13 0 0 24 143 141 (box_1642) (box_1655)

private theorem box_1657 : Fills 18 76 6 49 0 0 570 :=
  @Fills.splitB 18 38 38 6 24 25 0 0 0 286 284 (box_1643) (box_1656)

private theorem box_1658 : Fills 9 4 5 1 1 19 16 :=
  check_sound (decodeTree 16 63 80635695859495882291273119566823869494994312832018917818492523992761489205997124622249347402419952710135824601332688612812903495789545030089768897493149465531117354001763970517794336436925453193524015562818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1659 : Fills 9 9 5 2 3 18 35 :=
  @Fills.splitB 9 4 5 5 1 1 1 2 18 16 19 (box_1658) (box_70)

private theorem box_1660 : Fills 9 9 9 4 5 32 33 :=
  @Fills.splitC 9 9 4 5 2 2 2 3 14 18 33 (box_1506.swap23) (box_1659)

private theorem box_1661 : Fills 9 9 17 8 9 60 29 :=
  @Fills.splitC 9 9 8 9 4 4 4 5 28 32 29 (box_1505.swap23) (box_1660)

private theorem box_1662 : Fills 9 9 3 0 1 14 36 :=
  @Fills.splitC 9 9 1 2 0 0 0 1 5 9 36 (box_608) (box_761)

private theorem box_1663 : Fills 9 9 11 9 5 34 27 :=
  @Fills.splitC 9 9 3 8 0 9 1 4 14 20 27 (box_1662) (box_1532.swap23)

private theorem box_1664 : Fills 9 9 13 9 6 43 27 :=
  @Fills.splitC 9 9 2 11 0 9 1 5 9 34 27 (box_761) (box_1663)

private theorem box_1665 : Fills 9 9 15 9 7 52 27 :=
  @Fills.splitC 9 9 2 13 0 9 1 6 9 43 27 (box_761) (box_1664)

private theorem box_1666 : Fills 9 9 17 9 8 61 27 :=
  @Fills.splitC 9 9 2 15 0 9 1 7 9 52 27 (box_761) (box_1665)

private theorem box_1667 : Fills 18 9 17 17 0 121 56 :=
  @Fills.splitA 9 9 9 17 8 9 0 60 61 29 27 (box_1661) (box_1666)

private theorem box_1668 : Fills 5 5 3 1 0 7 10 :=
  check_sound (decodeTree 8 63 402536054193269610885654829508891936935279975847486615539731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1669 : Fills 5 5 8 1 4 17 10 :=
  @Fills.splitC 5 5 3 5 1 0 0 4 7 10 10 (box_1668) (box_72)

private theorem box_1670 : Fills 9 5 8 2 3 30 18 :=
  @Fills.splitA 4 5 5 8 1 1 3 13 17 8 10 (box_1340) (box_1669)

private theorem box_1671 : Fills 9 10 8 4 5 28 37 :=
  @Fills.splitB 9 5 5 8 2 2 2 3 28 19 18 (box_1504.swap23) (box_1670)

private theorem box_1672 : Fills 9 10 17 9 9 60 32 :=
  @Fills.splitC 9 10 8 9 4 5 5 4 28 32 32 (box_1671) (box_1508)

private theorem box_1673 : Fills 18 10 17 18 0 120 64 :=
  @Fills.splitA 9 9 10 17 9 9 0 60 60 32 32 (box_1672) (box_1672)

private theorem box_1674 : Fills 18 19 17 35 0 103 120 :=
  @Fills.splitB 18 9 10 17 17 18 0 0 103 56 64 (box_1667) (box_1673)

private theorem box_1675 : Fills 2 9 2 0 0 2 9 :=
  check_sound (decodeTree 8 63 349471323626139398120986104266065829281827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1676 : Fills 2 9 7 0 9 5 9 :=
  check_sound (decodeTree 8 63 820748285092622584552078983068039737108223191757466860181696213263537518846085863108495708885915269427662905506497466733232280867042383425898734831651).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1677 : Fills 2 9 9 0 9 7 9 :=
  @Fills.splitC 2 9 2 7 0 0 0 9 2 5 9 (box_1675) (box_1676)

private theorem box_1678 : Fills 8 4 3 2 0 10 10 :=
  check_sound (decodeTree 8 63 84571212626027426988003896686943408216688548269960945497012784229443128140108234111309864540753098826765490532183693711970).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1679 : Fills 8 5 3 2 0 10 14 :=
  check_sound (decodeTree 8 63 5811689478589601237000072398345823795858758854654288864089775650118131222685858662127598881636436327617560747379013916090247594768994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1680 : Fills 8 9 3 4 0 8 24 :=
  @Fills.splitB 8 4 5 3 2 2 0 0 8 10 14 (box_1678) (box_1679)

private theorem box_1681 : Fills 8 3 6 2 0 24 7 :=
  check_sound (decodeTree 16 63 14749254855469480803313505773030380420165888794951548733473050767862878056494640887833285288308914215773762893494061245701221769633698539078313603911241725615844667714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1682 : Fills 4 6 6 3 0 11 6 :=
  check_sound (decodeTree 8 63 662992972273457644816383433736931175803747159232026279987755715701317116672752532144021291203650433497690141953149167587348).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1683 : Fills 8 6 6 3 0 23 16 :=
  @Fills.splitA 4 4 6 6 3 0 0 11 12 6 10 (box_1682) (box_510.swap23)

private theorem box_1684 : Fills 8 9 6 5 0 21 23 :=
  @Fills.splitB 8 3 6 6 2 3 0 0 21 7 16 (box_1681) (box_1683)

private theorem box_1685 : Fills 8 9 9 9 0 29 19 :=
  @Fills.splitC 8 9 3 6 4 5 0 0 8 21 19 (box_1680) (box_1684)

private theorem box_1686 : Fills 10 9 9 9 0 36 28 :=
  @Fills.splitA 2 8 9 9 0 9 0 7 29 9 19 (box_1677) (box_1685)

private theorem box_1687 : Fills 12 9 9 9 0 43 37 :=
  @Fills.splitA 2 10 9 9 0 9 0 7 36 9 28 (box_1677) (box_1686)

private theorem box_1688 : Fills 14 9 9 9 0 50 46 :=
  @Fills.splitA 2 12 9 9 0 9 0 7 43 9 37 (box_1677) (box_1687)

private theorem box_1689 : Fills 16 9 9 9 0 57 55 :=
  @Fills.splitA 2 14 9 9 0 9 0 7 50 9 46 (box_1677) (box_1688)

private theorem box_1690 : Fills 18 9 9 9 0 64 64 :=
  @Fills.splitA 2 16 9 9 0 9 0 7 57 9 55 (box_1677) (box_1689)

private theorem box_1691 : Fills 18 9 18 18 0 128 55 :=
  @Fills.splitC 18 9 9 9 9 9 0 0 64 64 55 (box_1690) (box_1690)

private theorem box_1692 : Fills 9 10 9 8 4 26 34 :=
  @Fills.splitB 9 5 5 9 4 4 2 2 26 17 17 (box_310.swap23) (box_310.swap23)

private theorem box_1693 : Fills 9 5 9 2 4 33 18 :=
  @Fills.splitC 9 5 4 5 1 1 2 2 14 19 18 (box_301) (box_70)

private theorem box_1694 : Fills 9 10 9 4 8 31 36 :=
  @Fills.splitB 9 5 5 9 2 2 4 4 31 18 18 (box_1693) (box_1693)

private theorem box_1695 : Fills 18 10 9 12 0 57 70 :=
  @Fills.splitA 9 9 10 9 8 4 0 26 31 34 36 (box_1692) (box_1694)

private theorem box_1696 : Fills 9 2 4 0 0 22 7 :=
  check_sound (decodeTree 16 63 65195101593303119368317640875411482156876000415848194671016271448767111090545344876078407746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1697 : Fills 9 2 5 3 0 14 4 :=
  check_sound (decodeTree 8 63 140360047049840554941699047570077226682809561257037381792857989530709148053051261642234857387522144354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1698 : Fills 9 2 9 3 0 36 4 :=
  @Fills.splitC 9 2 4 5 0 3 0 0 22 14 4 (box_1696) (box_1697)

private theorem box_1699 : Fills 3 8 9 0 4 12 12 :=
  check_sound (decodeTree 8 63 8976891364540079666397114737117151947061647402170034111993316369822570266468804124930768734923292532772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1700 : Fills 6 8 4 2 0 10 20 :=
  @Fills.splitB 6 4 4 4 1 1 0 0 10 10 10 (box_647.swap23) (box_647.swap23)

private theorem box_1701 : Fills 6 4 5 0 0 15 12 :=
  check_sound (decodeTree 16 63 4563833507962096943185586743874405247756530281077571579771201692823251976368470023224836976513580063749443713727641571782422139812707317031041827665310464647377048443431036274720869054780055602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1702 : Fills 6 4 5 1 1 14 9 :=
  check_sound (decodeTree 8 63 1900922770468849334070691697491466181058103894595413454181958242518302273659628570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1703 : Fills 6 8 5 1 1 14 21 :=
  @Fills.splitB 6 4 4 5 0 1 0 1 14 12 9 (box_1701) (box_1702)

private theorem box_1704 : Fills 6 8 9 3 1 24 19 :=
  @Fills.splitC 6 8 4 5 2 1 0 1 10 14 19 (box_1700) (box_1703)

private theorem box_1705 : Fills 9 8 9 3 1 36 31 :=
  @Fills.splitA 3 6 8 9 0 3 1 12 24 12 19 (box_1699) (box_1704)

private theorem box_1706 : Fills 9 10 9 6 1 33 35 :=
  @Fills.splitB 9 2 8 9 3 3 0 1 33 4 31 (box_1698) (box_1705)

private theorem box_1707 : Fills 9 10 9 1 6 37 40 :=
  @Fills.splitC 9 10 4 5 1 0 1 5 17 20 40 (box_1605) (box_1470)

private theorem box_1708 : Fills 18 10 9 7 0 70 75 :=
  @Fills.splitA 9 9 10 9 6 1 0 33 37 35 40 (box_1706) (box_1707)

private theorem box_1709 : Fills 18 10 18 19 0 127 63 :=
  @Fills.splitC 18 10 9 9 12 7 0 0 57 70 63 (box_1695) (box_1708)

private theorem box_1710 : Fills 18 19 18 37 0 109 118 :=
  @Fills.splitB 18 9 10 18 18 19 0 0 109 55 63 (box_1691) (box_1709)

private theorem box_1711 : Fills 18 19 35 72 0 212 83 :=
  @Fills.splitC 18 19 17 18 35 37 0 0 103 109 83 (box_1674) (box_1710)

private theorem box_1712 : Fills 18 38 35 144 0 140 166 :=
  @Fills.splitB 18 19 19 35 72 72 0 0 140 83 83 (box_1711) (box_1711)

private theorem box_1713 : Fills 4 2 8 0 2 12 4 :=
  check_sound (decodeTree 8 63 29729633088786463497043795379901927328759500128236287413648788596007672558019108).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1714 : Fills 5 2 8 1 1 19 3 :=
  check_sound (decodeTree 16 63 45638186500091913495123863713567572722144318245838919402398430807900370608064113787788581141149096508290656558761025998835575484579908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1715 : Fills 9 2 8 1 1 31 7 :=
  @Fills.splitA 4 5 2 8 0 1 1 12 19 4 3 (box_1713) (box_1714)

private theorem box_1716 : Fills 9 2 5 1 1 16 7 :=
  check_sound (decodeTree 8 63 1228324556638738575670857806083716512953582332582432149401039354292164283166200843401196076963156500707143207970).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1717 : Fills 9 2 9 1 1 36 7 :=
  @Fills.splitC 9 2 4 5 0 1 0 1 20 16 7 (box_605.swap23) (box_1716)

private theorem box_1718 : Fills 9 2 17 2 2 67 6 :=
  @Fills.splitC 9 2 8 9 1 1 1 1 31 36 6 (box_1715) (box_1717)

private theorem box_1719 : Fills 18 2 17 4 0 134 12 :=
  @Fills.splitA 9 9 2 17 2 2 0 67 67 6 6 (box_1718) (box_1718)

private theorem box_1720 : Fills 18 2 9 2 0 72 14 :=
  @Fills.splitA 9 9 2 9 1 1 0 36 36 7 7 (box_1717) (box_1717)

private theorem box_1721 : Fills 18 2 18 4 0 144 12 :=
  @Fills.splitC 18 2 9 9 2 2 0 0 72 72 12 (box_1720) (box_1720)

private theorem box_1722 : Fills 18 2 35 8 0 278 8 :=
  @Fills.splitC 18 2 17 18 4 4 0 0 134 144 8 (box_1719) (box_1721)

private theorem box_1723 : Fills 5 8 6 2 2 14 14 :=
  @Fills.splitB 5 4 4 6 1 1 1 1 14 7 7 (box_475) (box_475)

private theorem box_1724 : Fills 9 8 6 3 1 24 28 :=
  @Fills.splitA 4 5 8 6 1 2 1 10 14 14 14 (box_853) (box_1723)

private theorem box_1725 : Fills 9 5 6 3 2 24 13 :=
  @Fills.splitA 4 5 5 6 1 2 2 11 13 6 7 (box_1167) (box_96)

private theorem box_1726 : Fills 9 9 6 3 4 24 28 :=
  @Fills.splitB 9 4 5 6 0 3 2 2 24 15 13 (box_1406.swap23) (box_1725)

private theorem box_1727 : Fills 9 17 6 6 5 21 56 :=
  @Fills.splitB 9 8 9 6 3 3 1 4 21 28 28 (box_1724) (box_1726)

private theorem box_1728 : Fills 5 8 6 1 3 11 20 :=
  @Fills.splitB 5 4 4 6 0 1 0 3 11 12 8 (box_769) (box_303)

private theorem box_1729 : Fills 9 8 6 2 2 21 34 :=
  @Fills.splitA 4 5 8 6 1 1 2 10 11 14 20 (box_853) (box_1728)

private theorem box_1730 : Fills 9 9 6 3 4 20 34 :=
  @Fills.splitB 9 4 5 6 1 2 1 3 20 17 17 (box_1604.swap23) (box_97)

private theorem box_1731 : Fills 9 17 6 5 6 18 68 :=
  @Fills.splitB 9 8 9 6 2 3 2 4 18 34 34 (box_1729) (box_1730)

private theorem box_1732 : Fills 18 17 6 11 0 39 124 :=
  @Fills.splitA 9 9 17 6 6 5 0 21 18 56 68 (box_1727) (box_1731)

private theorem box_1733 : Fills 3 8 6 0 2 9 11 :=
  check_sound (decodeTree 8 63 7789676660174946511519142198614967960622593491125346651095085439173466562669551706147).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1734 : Fills 6 8 6 0 2 15 26 :=
  @Fills.splitB 6 4 4 6 0 0 1 1 15 13 13 (box_1143) (box_1143)

private theorem box_1735 : Fills 9 8 6 0 2 24 37 :=
  @Fills.splitA 3 6 8 6 0 0 2 9 15 11 26 (box_1733) (box_1734)

private theorem box_1736 : Fills 9 17 6 3 5 21 71 :=
  @Fills.splitB 9 8 9 6 0 3 2 3 21 37 34 (box_1735) (box_771)

private theorem box_1737 : Fills 4 8 6 1 1 11 14 :=
  @Fills.splitB 4 4 4 6 0 1 0 1 11 8 6 (box_768) (box_809)

private theorem box_1738 : Fills 5 8 2 0 0 5 20 :=
  check_sound (decodeTree 16 63 31842886380340711773579983734647364763360449584821542825815841774180718837628995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1739 : Fills 5 8 4 1 1 8 19 :=
  check_sound (decodeTree 16 63 80635624098596004750333654875112180787696785733773735729992448905821174829635067151597717976709164613566821423863187486032776174980492171294311492886458402731841371859279907984223714643371044175839422119972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1740 : Fills 5 8 6 1 1 13 19 :=
  @Fills.splitC 5 8 2 4 0 1 0 1 5 8 19 (box_1738) (box_1739)

private theorem box_1741 : Fills 9 8 6 2 0 24 33 :=
  @Fills.splitA 4 5 8 6 1 1 0 11 13 14 19 (box_1737) (box_1740)

private theorem box_1742 : Fills 9 5 6 2 2 24 16 :=
  @Fills.splitA 4 5 5 6 0 2 2 10 14 9 7 (box_148.swap23) (box_231)

private theorem box_1743 : Fills 9 9 6 3 3 23 31 :=
  @Fills.splitB 9 4 5 6 1 2 1 2 23 15 16 (box_807) (box_1742)

private theorem box_1744 : Fills 9 17 6 5 3 21 64 :=
  @Fills.splitB 9 8 9 6 2 3 0 3 21 33 31 (box_1741) (box_1743)

private theorem box_1745 : Fills 18 17 6 8 0 42 135 :=
  @Fills.splitA 9 9 17 6 3 5 0 21 21 71 64 (box_1736) (box_1744)

private theorem box_1746 : Fills 18 34 6 19 0 31 259 :=
  @Fills.splitB 18 17 17 6 11 8 0 0 31 124 135 (box_1732) (box_1745)

private theorem box_1747 : Fills 4 8 7 2 3 10 14 :=
  @Fills.splitB 4 4 4 7 0 2 2 1 10 8 6 (box_430) (box_931.swap23)

private theorem box_1748 : Fills 5 8 7 3 2 13 16 :=
  @Fills.splitB 5 4 4 7 2 1 0 2 13 8 8 (box_431) (box_571.swap23)

private theorem box_1749 : Fills 9 8 7 5 0 23 30 :=
  @Fills.splitA 4 5 8 7 2 3 0 10 13 14 16 (box_1747) (box_1748)

private theorem box_1750 : Fills 2 8 7 1 4 5 7 :=
  check_sound (decodeTree 8 63 399365809518986628281845805464713516427741180551508755260792148349489470045363699106530236683259938196450714204933275459207546518485749069661219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1751 : Fills 7 2 7 0 2 21 6 :=
  check_sound (decodeTree 16 63 204649348726882605930278762825456470544026581967087357023485623486032661560481457906958915887053208370356325634987956372929572543514675336904140652596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1752 : Fills 7 4 7 0 3 21 13 :=
  @Fills.splitB 7 2 2 7 0 0 2 1 21 6 7 (box_1751) (box_671)

private theorem box_1753 : Fills 7 8 7 0 5 21 27 :=
  @Fills.splitB 7 4 4 7 0 0 2 3 21 14 13 (box_993) (box_1752)

private theorem box_1754 : Fills 9 8 7 1 4 26 34 :=
  @Fills.splitA 2 7 8 7 1 0 4 5 21 7 27 (box_1750) (box_1753)

private theorem box_1755 : Fills 9 8 14 6 4 49 29 :=
  @Fills.splitC 9 8 7 7 5 1 0 4 23 26 29 (box_1749) (box_1754)

private theorem box_1756 : Fills 9 17 14 13 12 42 59 :=
  @Fills.splitB 9 8 9 14 6 7 4 8 42 29 30 (box_1755) (box_782)

private theorem box_1757 : Fills 9 5 7 1 2 29 19 :=
  @Fills.splitA 4 5 5 7 1 0 2 11 18 9 10 (box_1159.swap23) (box_747.swap23)

private theorem box_1758 : Fills 9 5 14 4 3 55 16 :=
  @Fills.splitC 9 5 7 7 1 3 2 1 29 26 16 (box_1757) (box_451)

private theorem box_1759 : Fills 9 5 7 0 3 31 19 :=
  @Fills.splitC 9 5 3 4 0 0 2 1 12 19 19 (box_51.swap23) (box_1587.swap23)

private theorem box_1760 : Fills 9 7 7 4 0 27 24 :=
  @Fills.splitA 4 5 7 7 1 3 0 11 16 13 11 (box_1201.swap23) (box_733)

private theorem box_1761 : Fills 9 12 7 4 3 27 43 :=
  @Fills.splitB 9 5 7 7 0 4 3 0 27 19 24 (box_1759) (box_1760)

private theorem box_1762 : Fills 9 12 7 4 7 24 43 :=
  @Fills.splitB 9 4 8 7 1 3 0 7 24 18 25 (box_1375.swap23) (box_486.swap23)

private theorem box_1763 : Fills 9 12 14 8 10 51 39 :=
  @Fills.splitC 9 12 7 7 4 4 3 7 27 24 39 (box_1761) (box_1762)

private theorem box_1764 : Fills 9 17 14 12 13 47 55 :=
  @Fills.splitB 9 5 12 14 4 8 3 10 47 16 39 (box_1758) (box_1763)

private theorem box_1765 : Fills 18 17 14 25 0 89 114 :=
  @Fills.splitA 9 9 17 14 13 12 0 42 47 59 55 (box_1756) (box_1764)

private theorem box_1766 : Fills 8 4 7 0 1 26 16 :=
  @Fills.splitA 4 4 4 7 0 0 1 13 13 8 8 (box_886.swap23) (box_886.swap23)

private theorem box_1767 : Fills 8 8 7 1 3 25 29 :=
  @Fills.splitB 8 4 4 7 0 1 1 2 25 16 13 (box_1766) (box_1263.swap23)

private theorem box_1768 : Fills 8 4 4 2 0 11 14 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457712953901784668696712669932914452379786485287109766352115963417784540827077426084000913947989447043870496211432949784950655286157071414730416734681919152194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1769 : Fills 8 8 4 4 1 9 26 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 9 14 12 (box_1768) (box_1138.swap23)

private theorem box_1770 : Fills 8 8 8 4 3 24 26 :=
  @Fills.splitC 8 8 4 4 0 4 2 1 15 9 26 (box_1269.swap23) (box_1769)

private theorem box_1771 : Fills 8 8 15 5 6 49 25 :=
  @Fills.splitC 8 8 7 8 1 4 3 3 25 24 25 (box_1767) (box_1770)

private theorem box_1772 : Fills 8 4 7 1 1 27 13 :=
  @Fills.splitA 4 4 4 7 0 1 1 12 15 8 5 (box_430) (box_907.swap23)

private theorem box_1773 : Fills 8 5 3 1 0 11 17 :=
  check_sound (decodeTree 16 63 12197866345276268386621798131795847933257863484189279394912353407153524373489941904820235281469357107090912704448777606216398495645748533211186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1774 : Fills 8 5 7 1 1 27 17 :=
  @Fills.splitC 8 5 3 4 1 0 0 1 11 16 17 (box_1773) (box_1134.swap23)

private theorem box_1775 : Fills 8 9 7 2 2 26 30 :=
  @Fills.splitB 8 4 5 7 1 1 1 1 26 13 17 (box_1772) (box_1774)

private theorem box_1776 : Fills 8 4 4 0 2 12 16 :=
  check_sound (decodeTree 16 63 57603670666750199628090029050003055795198045841360258102816887886466926961196733856070808904850411671533648364894928820792497354205940422680328944046102331099996226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1777 : Fills 8 4 8 0 3 26 16 :=
  @Fills.splitC 8 4 4 4 0 0 2 1 12 14 16 (box_1776) (box_638.swap23)

private theorem box_1778 : Fills 8 5 4 2 3 10 14 :=
  @Fills.splitA 4 4 5 4 1 1 3 5 5 7 7 (box_291.swap23) (box_291.swap23)

private theorem box_1779 : Fills 8 5 4 3 1 11 13 :=
  @Fills.splitA 4 4 5 4 2 1 1 6 5 5 8 (box_1616.swap23) (box_36)

private theorem box_1780 : Fills 8 5 8 5 4 21 11 :=
  @Fills.splitC 8 5 4 4 2 3 3 1 10 11 11 (box_1778) (box_1779)

private theorem box_1781 : Fills 8 9 8 5 7 21 27 :=
  @Fills.splitB 8 4 5 8 0 5 3 4 21 16 11 (box_1777) (box_1780)

private theorem box_1782 : Fills 8 9 15 7 9 47 25 :=
  @Fills.splitC 8 9 7 8 2 5 2 7 26 21 25 (box_1775) (box_1781)

private theorem box_1783 : Fills 8 17 15 12 15 42 50 :=
  @Fills.splitB 8 8 9 15 5 7 6 9 42 25 25 (box_1771) (box_1782)

private theorem box_1784 : Fills 6 4 7 0 0 21 12 :=
  check_sound (decodeTree 16 63 15836207370080038726916653787858779222656685162682784588977899111221188014674191364092259240752232229045512839910192548437504239580537198481233248026370326465834713140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1785 : Fills 6 4 7 1 4 20 7 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223771442509369569288145827511094585110995110805362653871450863462108266021280012057991165106674073924158244819811916821883384438874354718960572269111949657740188349702196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1786 : Fills 6 8 7 1 4 20 19 :=
  @Fills.splitB 6 4 4 7 0 1 0 4 20 12 7 (box_1784) (box_1785)

private theorem box_1787 : Fills 10 8 7 3 2 30 33 :=
  @Fills.splitA 4 6 8 7 2 1 2 10 20 14 19 (box_1747) (box_1786)

private theorem box_1788 : Fills 5 8 8 0 8 16 19 :=
  @Fills.splitC 5 8 4 4 0 0 4 4 8 8 19 (box_1452) (box_1452)

private theorem box_1789 : Fills 10 8 8 4 4 31 32 :=
  @Fills.splitA 5 5 8 8 0 4 4 16 15 19 13 (box_1788) (box_660)

private theorem box_1790 : Fills 10 8 15 7 6 61 29 :=
  @Fills.splitC 10 8 7 8 3 4 2 4 30 31 29 (box_1787) (box_1789)

private theorem box_1791 : Fills 5 9 7 2 5 14 18 :=
  @Fills.splitB 5 4 5 7 1 1 2 3 14 8 10 (box_571.swap23) (box_450)

private theorem box_1792 : Fills 5 9 7 1 6 14 20 :=
  @Fills.splitB 5 4 5 7 0 1 2 4 14 10 10 (box_483.swap23) (box_1151.swap23)

private theorem box_1793 : Fills 10 9 7 3 4 28 38 :=
  @Fills.splitA 5 5 9 7 2 1 4 14 14 18 20 (box_1791) (box_1792)

private theorem box_1794 : Fills 5 9 8 2 5 16 19 :=
  @Fills.splitB 5 4 5 8 1 1 1 4 16 9 10 (box_1419.swap23) (box_1669)

private theorem box_1795 : Fills 5 3 8 0 3 19 6 :=
  check_sound (decodeTree 8 63 1324053674612064459600969208358846399848987127381090038747703108582841526951113086606171842598625934329273670418638771418660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1796 : Fills 5 6 6 2 0 13 12 :=
  check_sound (decodeTree 8 63 14778088406463555020465297734982285759359271538185105019835096556148217483159326873934292594794887329163701573958145239788093781196170703675631146344551658834228826131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1797 : Fills 5 6 8 3 1 16 11 :=
  @Fills.splitC 5 6 2 6 1 2 1 0 3 13 11 (box_347) (box_1796)

private theorem box_1798 : Fills 5 9 8 3 4 16 17 :=
  @Fills.splitB 5 3 6 8 0 3 3 1 16 6 11 (box_1795) (box_1797)

private theorem box_1799 : Fills 10 9 8 5 2 32 36 :=
  @Fills.splitA 5 5 9 8 2 3 2 16 16 19 17 (box_1794) (box_1798)

private theorem box_1800 : Fills 10 9 15 8 6 60 33 :=
  @Fills.splitC 10 9 7 8 3 5 4 2 28 32 33 (box_1793) (box_1799)

private theorem box_1801 : Fills 10 17 15 15 12 53 62 :=
  @Fills.splitB 10 8 9 15 7 8 6 6 53 29 33 (box_1790) (box_1800)

private theorem box_1802 : Fills 18 17 15 27 0 95 112 :=
  @Fills.splitA 8 10 17 15 12 15 0 42 53 50 62 (box_1783) (box_1801)

private theorem box_1803 : Fills 18 17 29 52 0 184 87 :=
  @Fills.splitC 18 17 14 15 25 27 0 0 89 95 87 (box_1765) (box_1802)

private theorem box_1804 : Fills 18 34 29 104 0 132 174 :=
  @Fills.splitB 18 17 17 29 52 52 0 0 132 87 87 (box_1803) (box_1803)

private theorem box_1805 : Fills 18 34 35 123 0 163 155 :=
  @Fills.splitC 18 34 6 29 19 104 0 0 31 132 155 (box_1746) (box_1804)

private theorem box_1806 : Fills 18 36 35 131 0 155 163 :=
  @Fills.splitB 18 2 34 35 8 123 0 0 155 8 155 (box_1722) (box_1805)

private theorem box_1807 : Fills 18 38 35 139 0 147 171 :=
  @Fills.splitB 18 2 36 35 8 131 0 0 147 8 163 (box_1722) (box_1806)

private theorem box_1808 : Fills 18 38 70 283 0 287 27 :=
  @Fills.splitC 18 38 35 35 144 139 0 0 140 147 27 (box_1712) (box_1807)

private theorem box_1809 : Fills 8 12 8 4 7 24 40 :=
  @Fills.splitB 8 6 6 8 0 4 4 3 24 23 17 (box_1193) (box_1184)

private theorem box_1810 : Fills 8 12 8 4 4 26 40 :=
  @Fills.splitB 8 6 6 8 2 2 2 2 26 20 20 (box_1270) (box_1270)

private theorem box_1811 : Fills 8 12 16 8 11 50 36 :=
  @Fills.splitC 8 12 8 8 4 4 7 4 24 26 36 (box_1809) (box_1810)

private theorem box_1812 : Fills 5 4 4 1 1 10 6 :=
  check_sound (decodeTree 8 63 260101043274348482063009039017875662639606812547919546077886475382487864411338643616708626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1813 : Fills 5 4 8 2 2 20 5 :=
  @Fills.splitC 5 4 4 4 1 1 1 1 10 10 5 (box_1812) (box_1812)

private theorem box_1814 : Fills 10 4 8 2 2 37 14 :=
  @Fills.splitA 5 5 4 8 0 2 2 17 20 9 5 (box_659.swap23) (box_1813)

private theorem box_1815 : Fills 4 8 4 0 1 8 15 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589277825010455119782183357085446457229168717351333122347324134949843297303307354417817552786830131267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1816 : Fills 4 8 4 2 0 6 13 :=
  check_sound (decodeTree 16 63 361584101106900516269014995919578162568151594731490827597516244508202754301233355286327762554623929291842707782977816527856776118190629357719650607568302170619241788368133874891806558555938620898689183792735051169328005187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1817 : Fills 4 8 8 2 1 14 13 :=
  @Fills.splitC 4 8 4 4 0 2 1 0 8 6 13 (box_1815) (box_1816)

private theorem box_1818 : Fills 6 2 4 0 1 11 5 :=
  check_sound (decodeTree 8 63 91611504950346246428241413216861571469204399634).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1819 : Fills 6 6 4 0 1 11 18 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366818919291344697232277015317699598469423633854573900460355718380952871143128679276399219593798116344229571170702953236462835142665541172160156132833832054229783818488392319012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1820 : Fills 6 8 4 0 2 11 23 :=
  @Fills.splitB 6 2 6 4 0 0 1 1 11 5 18 (box_1818) (box_1819)

private theorem box_1821 : Fills 6 8 4 1 0 11 22 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589273553557864487903647005070223147320778957394004499110687421788335121898754541063711421338240155715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1822 : Fills 6 8 8 1 2 22 22 :=
  @Fills.splitC 6 8 4 4 0 1 2 0 11 11 22 (box_1820) (box_1821)

private theorem box_1823 : Fills 10 8 8 3 0 36 35 :=
  @Fills.splitA 4 6 8 8 2 1 0 14 22 13 22 (box_1817) (box_1822)

private theorem box_1824 : Fills 10 12 8 5 2 34 49 :=
  @Fills.splitB 10 4 8 8 2 3 2 0 34 14 35 (box_1814) (box_1823)

private theorem box_1825 : Fills 10 6 8 3 3 32 24 :=
  @Fills.splitA 5 5 6 8 2 1 3 15 17 12 12 (box_46) (box_838.swap23)

private theorem box_1826 : Fills 10 12 8 6 6 29 48 :=
  @Fills.splitB 10 6 6 8 3 3 3 3 29 24 24 (box_1825) (box_1825)

private theorem box_1827 : Fills 10 12 16 11 8 63 43 :=
  @Fills.splitC 10 12 8 8 5 6 2 6 34 29 43 (box_1824) (box_1826)

private theorem box_1828 : Fills 18 12 16 19 0 113 79 :=
  @Fills.splitA 8 10 12 16 8 11 0 50 63 36 43 (box_1811) (box_1827)

private theorem box_1829 : Fills 10 6 8 4 0 32 25 :=
  @Fills.splitA 5 5 6 8 2 2 0 14 18 14 11 (box_1723.swap23) (box_861.swap23)

private theorem box_1830 : Fills 4 6 8 1 6 12 10 :=
  @Fills.splitC 4 6 4 4 0 1 4 2 6 6 10 (box_99) (box_497.swap23)

private theorem box_1831 : Fills 6 6 4 1 2 11 13 :=
  check_sound (decodeTree 16 63 4563763363684467085221576520486912318342737125956374869699357221200850387812637915379827767607731529307488943921435315792618209280730317791276305397830234031785212784082185863574330490491568179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1832 : Fills 6 6 8 2 5 21 12 :=
  @Fills.splitC 6 6 4 4 1 1 2 3 11 10 12 (box_1831) (box_988.swap23)

private theorem box_1833 : Fills 10 6 8 3 4 33 22 :=
  @Fills.splitA 4 6 6 8 1 2 4 12 21 10 12 (box_1830) (box_1832)

private theorem box_1834 : Fills 10 12 8 7 4 29 47 :=
  @Fills.splitB 10 6 6 8 4 3 0 4 29 25 22 (box_1829) (box_1833)

private theorem box_1835 : Fills 18 12 8 11 0 53 87 :=
  @Fills.splitA 8 10 12 8 4 7 0 24 29 40 47 (box_1809) (box_1834)

private theorem box_1836 : Fills 4 6 5 1 3 5 13 :=
  check_sound (decodeTree 8 63 5811689478506968649886830203513505322184473153197629696062612305837067195009967540832333188617919671001246894144629972328221378233363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1837 : Fills 8 6 5 1 3 14 23 :=
  @Fills.splitA 4 4 6 5 1 0 3 5 9 13 10 (box_1836) (box_148)

private theorem box_1838 : Fills 2 6 5 1 0 4 5 :=
  check_sound (decodeTree 8 63 432624544104365360557125554285573292420880092987335688618897268420635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1839 : Fills 6 6 5 0 1 14 18 :=
  check_sound (decodeTree 16 63 21552091902905733363046914380179302360241837456915920513657820354786634789700683098915985887331537123792104775500949655033701055109091309173536247557464126825404908615528799847948346664753433139460023859821646577700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1840 : Fills 8 6 5 1 0 18 23 :=
  @Fills.splitA 2 6 6 5 1 0 0 4 14 5 18 (box_1838) (box_1839)

private theorem box_1841 : Fills 8 6 10 2 3 32 22 :=
  @Fills.splitC 8 6 5 5 1 1 3 0 14 18 22 (box_1837) (box_1840)

private theorem box_1842 : Fills 4 6 5 2 2 6 10 :=
  check_sound (decodeTree 8 63 5800598757350600982257345556430588281539721859069501547249741017112691100108211347157465816803537944971463810252782729151016080134747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1843 : Fills 8 6 5 2 2 15 20 :=
  @Fills.splitA 4 4 6 5 0 2 2 9 6 10 10 (box_148) (box_1842)

private theorem box_1844 : Fills 8 6 10 4 4 30 18 :=
  @Fills.splitC 8 6 5 5 2 2 2 2 15 15 18 (box_1843) (box_1843)

private theorem box_1845 : Fills 8 12 10 6 7 28 40 :=
  @Fills.splitB 8 6 6 10 2 4 3 4 28 22 18 (box_1841) (box_1844)

private theorem box_1846 : Fills 5 6 5 1 5 11 9 :=
  check_sound (decodeTree 8 63 763666279766148555899861969869125345718407515794444009129459364203935529052157472863971013792328175251803859815672640713031880411082828665876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1847 : Fills 10 6 5 3 3 18 21 :=
  @Fills.splitA 5 5 6 5 2 1 3 7 11 12 9 (box_54) (box_1846)

private theorem box_1848 : Fills 5 6 5 3 0 13 6 :=
  check_sound (decodeTree 8 63 662831581654877107769747866078661190909715800582605398955715555356792883725928086845333413360964079211602155108020672667731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1849 : Fills 10 6 5 3 0 23 21 :=
  @Fills.splitA 5 5 6 5 3 0 0 13 10 6 15 (box_1848) (box_244)

private theorem box_1850 : Fills 10 6 10 6 3 41 18 :=
  @Fills.splitC 10 6 5 5 3 3 3 0 18 23 18 (box_1847) (box_1849)

private theorem box_1851 : Fills 5 6 5 0 1 10 17 :=
  check_sound (decodeTree 16 63 247391079716316347522907537312961665236970988483848577161783745798828319265943727158445549084190344696580404019258177291289365099648939359182276025037803367978528127679266867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1852 : Fills 5 6 5 0 1 15 11 :=
  check_sound (decodeTree 8 63 173757322158977449809863893579127445034564987274080121987310405928511662890460739492151014370258667619450826876665129015783874587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1853 : Fills 10 6 5 0 1 25 28 :=
  @Fills.splitA 5 5 6 5 0 0 1 10 15 17 11 (box_1851) (box_1852)

private theorem box_1854 : Fills 10 6 10 1 3 46 27 :=
  @Fills.splitC 10 6 5 5 0 1 1 2 25 21 27 (box_1853) (box_137)

private theorem box_1855 : Fills 10 12 10 7 6 40 45 :=
  @Fills.splitB 10 6 6 10 6 1 3 3 40 18 27 (box_1850) (box_1854)

private theorem box_1856 : Fills 18 12 10 13 0 68 85 :=
  @Fills.splitA 8 10 12 10 6 7 0 28 40 40 45 (box_1845) (box_1855)

private theorem box_1857 : Fills 18 12 18 24 0 121 74 :=
  @Fills.splitC 18 12 8 10 11 13 0 0 53 68 74 (box_1835) (box_1856)

private theorem box_1858 : Fills 18 12 34 43 0 234 55 :=
  @Fills.splitC 18 12 16 18 19 24 0 0 113 121 55 (box_1828) (box_1857)

private theorem box_1859 : Fills 9 12 4 2 2 15 47 :=
  @Fills.splitB 9 6 6 4 0 2 2 0 15 24 23 (box_1427) (box_810.swap23)

private theorem box_1860 : Fills 18 12 4 4 0 30 94 :=
  @Fills.splitA 9 9 12 4 2 2 0 15 15 47 47 (box_1859) (box_1859)

private theorem box_1861 : Fills 8 14 4 2 3 12 52 :=
  @Fills.splitB 8 7 7 4 1 1 2 1 12 25 27 (box_1263) (box_1772.swap23)

private theorem box_1862 : Fills 5 7 4 1 1 11 11 :=
  check_sound (decodeTree 8 63 398603688992504618919046432934259033879500329307423133669376296705994479517405750918986814774097179232677366480225351017084189840372308273356827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1863 : Fills 10 7 4 2 0 18 29 :=
  @Fills.splitA 5 5 7 4 1 1 0 7 11 18 11 (box_783.swap23) (box_1862)

private theorem box_1864 : Fills 5 7 4 0 3 11 12 :=
  check_sound (decodeTree 8 63 52478741285082458525391538445803206321872603155637734265169473000891508234986075667059363964929732826406209962681786094803886643295335452035276518007827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1865 : Fills 10 7 4 1 2 19 27 :=
  @Fills.splitA 5 5 7 4 0 1 2 11 8 12 15 (box_1864) (box_571)

private theorem box_1866 : Fills 10 14 4 3 2 17 56 :=
  @Fills.splitB 10 7 7 4 2 1 0 2 17 29 27 (box_1863) (box_1865)

private theorem box_1867 : Fills 18 14 4 5 0 29 108 :=
  @Fills.splitA 8 10 14 4 2 3 0 12 17 52 56 (box_1861) (box_1866)

private theorem box_1868 : Fills 18 26 4 9 0 25 202 :=
  @Fills.splitB 18 12 14 4 4 5 0 0 25 94 108 (box_1860) (box_1867)

private theorem box_1869 : Fills 9 7 5 2 2 17 28 :=
  @Fills.splitA 4 5 7 5 1 1 2 7 10 13 15 (box_785.swap23) (box_450.swap23)

private theorem box_1870 : Fills 9 7 10 4 4 34 26 :=
  @Fills.splitC 9 7 5 5 2 2 2 2 17 17 26 (box_1869) (box_1869)

private theorem box_1871 : Fills 9 14 10 8 8 30 52 :=
  @Fills.splitB 9 7 7 10 4 4 4 4 30 26 26 (box_1870) (box_1870)

private theorem box_1872 : Fills 2 7 6 0 3 6 6 :=
  check_sound (decodeTree 8 63 140360047053668691658996638453584884176311786927771257073282157070182870689989047104962213060998475803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1873 : Fills 2 7 10 0 5 10 6 :=
  @Fills.splitC 2 7 4 6 0 0 2 3 4 6 6 (box_1043) (box_1872)

private theorem box_1874 : Fills 7 7 2 2 1 3 21 :=
  check_sound (decodeTree 16 63 45638145873660293701053533805747982422681232972926135396172553539420698960356336328296094389928949927262276391438682282661743384199475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1875 : Fills 7 3 4 0 0 16 9 :=
  check_sound (decodeTree 16 63 727060581206660751222716495940810802504986481314764082917516443308656206940561378536745729613601746244338219763557031543897270325051442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1876 : Fills 7 3 4 1 1 11 8 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740127714661377153580058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1877 : Fills 7 3 8 1 1 27 8 :=
  @Fills.splitC 7 3 4 4 0 1 0 1 16 11 8 (box_1875) (box_1876)

private theorem box_1878 : Fills 7 4 8 0 0 28 14 :=
  @Fills.splitC 7 4 4 4 0 0 0 0 14 14 14 (box_992) (box_992)

private theorem box_1879 : Fills 7 7 8 1 1 27 22 :=
  @Fills.splitB 7 3 4 8 1 0 1 0 27 8 14 (box_1877) (box_1878)

private theorem box_1880 : Fills 7 7 10 3 2 30 20 :=
  @Fills.splitC 7 7 2 8 2 1 1 1 3 27 20 (box_1874) (box_1879)

private theorem box_1881 : Fills 9 7 10 3 2 40 26 :=
  @Fills.splitA 2 7 7 10 0 3 2 10 30 6 20 (box_1873) (box_1880)

private theorem box_1882 : Fills 4 7 5 1 4 10 8 :=
  check_sound (decodeTree 8 63 399376259920794072297543292874352084356131000034963331297890487288060441732548076206554936149014599685342238206517367920393320314225469206181403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1883 : Fills 9 7 5 2 3 20 22 :=
  @Fills.splitA 4 5 7 5 1 1 3 10 10 8 14 (box_1882) (box_1151)

private theorem box_1884 : Fills 4 7 5 1 5 8 10 :=
  check_sound (decodeTree 8 63 958272244418910556867613344009203226818543146927844510405475461291352287007812503239710353285123391004072667067626594786612998366180687401616033858366485851970076291155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1885 : Fills 5 7 5 2 4 10 11 :=
  check_sound (decodeTree 8 63 56373745725989817534202470278543209649708530094077738119864269440546053767872806742739697520186617779928330534768088077834359639288456541342738583945867160064659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1886 : Fills 9 7 5 3 3 18 21 :=
  @Fills.splitA 4 5 7 5 1 2 3 8 10 10 11 (box_1884) (box_1885)

private theorem box_1887 : Fills 9 7 10 5 6 38 19 :=
  @Fills.splitC 9 7 5 5 2 3 3 3 20 18 19 (box_1883) (box_1886)

private theorem box_1888 : Fills 9 14 10 8 8 35 45 :=
  @Fills.splitB 9 7 7 10 3 5 2 6 35 26 19 (box_1881) (box_1887)

private theorem box_1889 : Fills 18 14 10 16 0 65 97 :=
  @Fills.splitA 9 9 14 10 8 8 0 30 35 52 45 (box_1871) (box_1888)

private theorem box_1890 : Fills 18 26 10 29 0 52 182 :=
  @Fills.splitB 18 12 14 10 13 16 0 0 52 85 97 (box_1856) (box_1889)

private theorem box_1891 : Fills 18 12 20 26 0 136 72 :=
  @Fills.splitC 18 12 10 10 13 13 0 0 68 68 72 (box_1856) (box_1856)

private theorem box_1892 : Fills 18 14 20 32 0 130 81 :=
  @Fills.splitC 18 14 10 10 16 16 0 0 65 65 81 (box_1889) (box_1889)

private theorem box_1893 : Fills 18 26 20 58 0 104 153 :=
  @Fills.splitB 18 12 14 20 26 32 0 0 104 72 81 (box_1891) (box_1892)

private theorem box_1894 : Fills 18 26 30 87 0 156 124 :=
  @Fills.splitC 18 26 10 20 29 58 0 0 52 104 124 (box_1890) (box_1893)

private theorem box_1895 : Fills 18 26 34 96 0 181 115 :=
  @Fills.splitC 18 26 4 30 9 87 0 0 25 156 115 (box_1868) (box_1894)

private theorem box_1896 : Fills 18 38 34 139 0 138 170 :=
  @Fills.splitB 18 12 26 34 43 96 0 0 138 55 115 (box_1858) (box_1895)

private theorem box_1897 : Fills 18 18 18 36 0 110 110 :=
  @Fills.splitC 18 18 9 9 18 18 0 0 55 55 110 (box_1691.swap23) (box_1691.swap23)

private theorem box_1898 : Fills 18 9 9 8 0 66 66 :=
  @Fills.splitA 9 9 9 9 4 4 0 33 33 33 33 (box_1602) (box_1602)

private theorem box_1899 : Fills 4 5 4 1 2 9 4 :=
  check_sound (decodeTree 8 63 17874474947673796577034773056469261490457732340143270601722993266635460076751076114516382598889611795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1900 : Fills 8 5 4 3 0 15 10 :=
  @Fills.splitA 4 4 5 4 2 1 0 6 9 6 4 (box_1510.swap23) (box_1899)

private theorem box_1901 : Fills 8 9 4 3 0 15 24 :=
  @Fills.splitB 8 4 5 4 0 3 0 0 15 14 10 (box_1272) (box_1900)

private theorem box_1902 : Fills 8 4 5 1 0 20 13 :=
  check_sound (decodeTree 8 63 215101248513453521702724072203752734510190286337315452141905768286132649178345578120136846838366091328122720683620403190454678687130947850402800504098404434).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1903 : Fills 4 5 5 5 0 8 0 :=
  check_sound (decodeTree 8 63 1324048946996599213456719916921434314673674426989508399660362577070096610369534326690940665804666479166156894379855349145620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1904 : Fills 8 5 5 5 0 16 8 :=
  @Fills.splitA 4 4 5 5 0 5 0 8 8 8 0 (box_1484) (box_1903)

private theorem box_1905 : Fills 8 9 5 6 0 15 21 :=
  @Fills.splitB 8 4 5 5 1 5 0 0 15 13 8 (box_1902) (box_1904)

private theorem box_1906 : Fills 8 9 9 9 0 30 18 :=
  @Fills.splitC 8 9 4 5 3 6 0 0 15 15 18 (box_1901) (box_1905)

private theorem box_1907 : Fills 10 9 9 9 0 37 27 :=
  @Fills.splitA 2 8 9 9 0 9 0 7 30 9 18 (box_1677) (box_1906)

private theorem box_1908 : Fills 12 9 9 9 0 44 36 :=
  @Fills.splitA 2 10 9 9 0 9 0 7 37 9 27 (box_1677) (box_1907)

private theorem box_1909 : Fills 14 9 9 9 0 51 45 :=
  @Fills.splitA 2 12 9 9 0 9 0 7 44 9 36 (box_1677) (box_1908)

private theorem box_1910 : Fills 16 9 9 9 0 58 54 :=
  @Fills.splitA 2 14 9 9 0 9 0 7 51 9 45 (box_1677) (box_1909)

private theorem box_1911 : Fills 18 9 9 9 0 65 63 :=
  @Fills.splitA 2 16 9 9 0 9 0 7 58 9 54 (box_1677) (box_1910)

private theorem box_1912 : Fills 18 18 9 17 0 57 129 :=
  @Fills.splitB 18 9 9 9 8 9 0 0 57 66 63 (box_1898) (box_1911)

private theorem box_1913 : Fills 18 18 18 35 0 112 111 :=
  @Fills.splitC 18 18 9 9 18 17 0 0 55 57 111 (box_1691.swap23) (box_1912)

private theorem box_1914 : Fills 18 18 36 71 0 222 75 :=
  @Fills.splitC 18 18 18 18 36 35 0 0 110 112 75 (box_1897) (box_1913)

private theorem box_1915 : Fills 9 4 6 2 0 26 13 :=
  @Fills.splitA 4 5 4 6 1 1 0 11 15 6 7 (box_809) (box_475)

private theorem box_1916 : Fills 9 4 6 1 3 22 14 :=
  @Fills.splitA 4 5 4 6 0 1 3 11 11 6 8 (box_99.swap23) (box_303)

private theorem box_1917 : Fills 9 4 12 3 3 48 12 :=
  @Fills.splitC 9 4 6 6 2 1 0 3 26 22 12 (box_1915) (box_1916)

private theorem box_1918 : Fills 18 4 12 6 0 93 25 :=
  @Fills.splitA 9 9 4 12 3 3 0 45 48 13 12 (box_808) (box_1917)

private theorem box_1919 : Fills 4 8 6 0 2 11 16 :=
  @Fills.splitB 4 4 4 6 0 0 1 1 11 8 8 (box_852) (box_852)

private theorem box_1920 : Fills 9 8 6 1 1 24 35 :=
  @Fills.splitA 4 5 8 6 0 1 1 11 13 16 19 (box_1919) (box_1740)

private theorem box_1921 : Fills 9 8 12 3 3 45 33 :=
  @Fills.splitC 9 8 6 6 2 1 2 1 21 24 33 (box_1729) (box_1920)

private theorem box_1922 : Fills 9 16 12 9 9 39 59 :=
  @Fills.splitB 9 8 8 12 3 6 3 6 39 33 26 (box_1921) (box_823)

private theorem box_1923 : Fills 4 8 8 0 4 14 16 :=
  @Fills.splitC 4 8 4 4 0 0 2 2 7 7 16 (box_1418) (box_1418)

private theorem box_1924 : Fills 5 8 8 2 2 18 16 :=
  @Fills.splitC 5 8 4 4 1 1 1 1 9 9 16 (box_1419) (box_1419)

private theorem box_1925 : Fills 9 8 8 2 2 32 32 :=
  @Fills.splitA 4 5 8 8 0 2 2 14 18 16 16 (box_1923) (box_1924)

private theorem box_1926 : Fills 9 8 12 3 3 48 31 :=
  @Fills.splitC 9 8 4 8 1 2 1 2 16 32 31 (box_1420) (box_1925)

private theorem box_1927 : Fills 5 8 6 3 3 12 13 :=
  @Fills.splitB 5 4 4 6 2 1 0 3 12 7 6 (box_552) (box_622)

private theorem box_1928 : Fills 9 8 6 5 1 21 25 :=
  @Fills.splitA 4 5 8 6 2 3 1 9 12 12 13 (box_832) (box_1927)

private theorem box_1929 : Fills 4 8 6 0 6 12 12 :=
  @Fills.splitB 4 4 4 6 0 0 3 3 12 6 6 (box_452.swap23) (box_452.swap23)

private theorem box_1930 : Fills 9 8 6 1 5 24 29 :=
  @Fills.splitA 4 5 8 6 0 1 5 12 12 12 17 (box_1929) (box_838)

private theorem box_1931 : Fills 9 8 12 6 6 45 24 :=
  @Fills.splitC 9 8 6 6 5 1 1 5 21 24 24 (box_1928) (box_1930)

private theorem box_1932 : Fills 9 16 12 9 9 42 55 :=
  @Fills.splitB 9 8 8 12 3 6 3 6 42 31 24 (box_1926) (box_1931)

private theorem box_1933 : Fills 18 16 12 18 0 81 114 :=
  @Fills.splitA 9 9 16 12 9 9 0 39 42 59 55 (box_1922) (box_1932)

private theorem box_1934 : Fills 18 20 12 24 0 75 139 :=
  @Fills.splitB 18 4 16 12 6 18 0 0 75 25 114 (box_1918) (box_1933)

private theorem box_1935 : Fills 8 4 6 2 3 16 12 :=
  @Fills.splitA 4 4 4 6 1 1 3 8 8 6 6 (box_161.swap23) (box_161.swap23)

private theorem box_1936 : Fills 8 4 12 2 5 39 12 :=
  @Fills.splitC 8 4 6 6 0 2 2 3 23 16 12 (box_496) (box_1935)

private theorem box_1937 : Fills 10 4 6 2 1 26 15 :=
  @Fills.splitA 4 6 4 6 1 1 1 10 16 6 9 (box_497) (box_848)

private theorem box_1938 : Fills 10 4 6 3 1 23 14 :=
  @Fills.splitA 5 5 4 6 2 1 1 12 11 6 8 (box_45.swap23) (box_303)

private theorem box_1939 : Fills 10 4 12 5 2 49 12 :=
  @Fills.splitC 10 4 6 6 2 3 1 1 26 23 12 (box_1937) (box_1938)

private theorem box_1940 : Fills 18 4 12 7 0 88 24 :=
  @Fills.splitA 8 10 4 12 2 5 0 39 49 12 12 (box_1936) (box_1939)

private theorem box_1941 : Fills 5 8 6 2 6 10 16 :=
  @Fills.splitB 5 4 4 6 1 1 3 3 10 8 8 (box_303) (box_303)

private theorem box_1942 : Fills 9 8 6 4 4 18 28 :=
  @Fills.splitA 4 5 8 6 2 2 4 8 10 12 16 (box_815) (box_1941)

private theorem box_1943 : Fills 9 8 12 7 7 39 25 :=
  @Fills.splitC 9 8 6 6 4 3 4 3 18 21 25 (box_1942) (box_47.swap23)

private theorem box_1944 : Fills 9 8 12 4 4 42 32 :=
  @Fills.splitC 9 8 6 6 2 2 2 2 21 21 32 (box_1729) (box_1729)

private theorem box_1945 : Fills 9 16 12 11 11 35 57 :=
  @Fills.splitB 9 8 8 12 7 4 7 4 35 25 32 (box_1943) (box_1944)

private theorem box_1946 : Fills 9 8 12 7 7 42 23 :=
  @Fills.splitC 9 8 6 6 6 1 2 5 18 24 23 (box_827) (box_1930)

private theorem box_1947 : Fills 4 8 6 0 4 10 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594071971959569911139787601585497944309660895424868184053689259309538922610512975712173119465543342978533247614556696182803818088605426849952326169152853304156227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1948 : Fills 5 8 6 0 4 14 18 :=
  @Fills.splitB 5 4 4 6 0 0 2 2 14 9 9 (box_44.swap23) (box_44.swap23)

private theorem box_1949 : Fills 9 8 6 0 4 24 34 :=
  @Fills.splitA 4 5 8 6 0 0 4 10 14 16 18 (box_1947) (box_1948)

private theorem box_1950 : Fills 9 8 12 4 4 45 30 :=
  @Fills.splitC 9 8 6 6 4 0 0 4 21 24 30 (box_862) (box_1949)

private theorem box_1951 : Fills 9 16 12 11 11 38 53 :=
  @Fills.splitB 9 8 8 12 7 4 7 4 38 23 30 (box_1946) (box_1950)

private theorem box_1952 : Fills 18 16 12 22 0 73 110 :=
  @Fills.splitA 9 9 16 12 11 11 0 35 38 57 53 (box_1945) (box_1951)

private theorem box_1953 : Fills 18 20 12 29 0 66 134 :=
  @Fills.splitB 18 4 16 12 7 22 0 0 66 24 110 (box_1940) (box_1952)

private theorem box_1954 : Fills 18 20 24 53 0 141 110 :=
  @Fills.splitC 18 20 12 12 24 29 0 0 75 66 110 (box_1934) (box_1953)

private theorem box_1955 : Fills 18 20 36 77 0 216 86 :=
  @Fills.splitC 18 20 12 24 24 53 0 0 75 141 86 (box_1934) (box_1954)

private theorem box_1956 : Fills 18 38 36 148 0 145 161 :=
  @Fills.splitB 18 18 20 36 71 77 0 0 145 75 86 (box_1914) (box_1955)

private theorem box_1957 : Fills 18 38 70 287 0 283 22 :=
  @Fills.splitC 18 38 34 36 139 148 0 0 138 145 22 (box_1896) (box_1956)

private theorem box_1958 : Fills 18 76 70 570 0 0 49 :=
  @Fills.splitB 18 38 38 70 283 287 0 0 0 27 22 (box_1808) (box_1957)

private theorem box_1959 : Fills 18 76 76 619 0 0 0 :=
  @Fills.splitC 18 76 6 70 49 570 0 0 0 0 0 (box_1657) (box_1958)

private theorem box_1960 : Fills 18 9 9 9 0 62 66 :=
  @Fills.splitA 2 16 9 9 0 9 0 7 55 9 57 (box_1677) (box_1689.swap23)

private theorem box_1961 : Fills 9 9 5 1 2 19 39 :=
  @Fills.splitB 9 4 5 5 0 1 0 2 19 20 19 (box_1379.swap23) (box_70)

private theorem box_1962 : Fills 9 9 10 2 4 38 38 :=
  @Fills.splitC 9 9 5 5 1 1 2 2 19 19 38 (box_1961) (box_1961)

private theorem box_1963 : Fills 9 9 5 2 1 21 33 :=
  @Fills.splitB 9 2 7 5 0 2 1 0 21 7 26 (box_1463.swap23) (box_674.swap23)

private theorem box_1964 : Fills 9 9 10 4 2 42 31 :=
  @Fills.splitC 9 9 5 5 2 2 1 1 21 21 31 (box_1963) (box_1963)

private theorem box_1965 : Fills 18 9 10 6 0 80 69 :=
  @Fills.splitA 9 9 9 10 2 4 0 38 42 38 31 (box_1962) (box_1964)

private theorem box_1966 : Fills 18 9 19 15 0 142 60 :=
  @Fills.splitC 18 9 9 10 9 6 0 0 62 80 60 (box_1960) (box_1965)

private theorem box_1967 : Fills 9 5 9 2 2 33 20 :=
  @Fills.splitC 9 5 3 6 0 2 1 1 12 21 20 (box_4) (box_1607)

private theorem box_1968 : Fills 9 7 9 1 4 34 30 :=
  @Fills.splitC 9 7 4 5 1 0 1 3 15 19 30 (box_784.swap23) (box_1759.swap23)

private theorem box_1969 : Fills 9 12 9 3 6 32 50 :=
  @Fills.splitB 9 5 7 9 2 1 2 4 32 20 30 (box_1967) (box_1968)

private theorem box_1970 : Fills 9 6 9 3 2 37 20 :=
  @Fills.splitC 9 6 4 5 1 2 1 1 17 20 20 (box_1604) (box_1607.swap23)

private theorem box_1971 : Fills 9 12 9 6 3 34 41 :=
  @Fills.splitB 9 6 6 9 3 3 2 1 34 20 21 (box_1970) (box_1308)

private theorem box_1972 : Fills 18 12 9 9 0 66 91 :=
  @Fills.splitA 9 9 12 9 3 6 0 32 34 50 41 (box_1969) (box_1971)

private theorem box_1973 : Fills 8 6 10 2 4 34 20 :=
  @Fills.splitC 8 6 5 5 1 1 2 2 17 17 20 (box_1174.swap23) (box_1174.swap23)

private theorem box_1974 : Fills 4 6 6 1 1 10 11 :=
  check_sound (decodeTree 8 63 820745546142135561268310204172921796953637297299767656349928667420149784121237351755354853306003356070929468111357743427531686584580535151482752589852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1975 : Fills 8 6 6 2 0 21 21 :=
  @Fills.splitA 4 4 6 6 1 1 0 10 11 11 10 (box_1974) (box_1974.swap23)

private theorem box_1976 : Fills 8 6 10 3 2 33 20 :=
  @Fills.splitC 8 6 4 6 1 2 2 0 12 21 20 (box_498.swap23) (box_1975)

private theorem box_1977 : Fills 8 12 10 5 6 31 40 :=
  @Fills.splitB 8 6 6 10 2 3 4 2 31 20 20 (box_1973) (box_1976)

private theorem box_1978 : Fills 10 6 4 1 1 18 26 :=
  @Fills.splitA 5 5 6 4 0 1 1 9 9 14 12 (box_44) (box_462)

private theorem box_1979 : Fills 10 6 6 2 2 25 25 :=
  @Fills.splitA 5 5 6 6 1 1 2 12 13 13 12 (box_348) (box_348.swap23)

private theorem box_1980 : Fills 10 6 10 3 3 43 24 :=
  @Fills.splitC 10 6 4 6 1 2 1 2 18 25 24 (box_1978) (box_1979)

private theorem box_1981 : Fills 10 12 10 6 5 40 49 :=
  @Fills.splitB 10 6 6 10 3 3 2 3 40 25 24 (box_1640.swap23) (box_1980)

private theorem box_1982 : Fills 18 12 10 11 0 71 89 :=
  @Fills.splitA 8 10 12 10 5 6 0 31 40 40 49 (box_1977) (box_1981)

private theorem box_1983 : Fills 18 12 19 20 0 137 80 :=
  @Fills.splitC 18 12 9 10 9 11 0 0 66 71 80 (box_1972) (box_1982)

private theorem box_1984 : Fills 18 21 19 35 0 122 140 :=
  @Fills.splitB 18 9 12 19 15 20 0 0 122 60 80 (box_1966) (box_1983)

private theorem box_1985 : Fills 4 5 9 1 3 16 8 :=
  check_sound (decodeTree 16 63 1168271343540227657607775362668585310769945443407613160409761593737722811023510438867328156309701306210683322800169101143513004751784985742456293536323137596845602934321637855363073346518489694499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1986 : Fills 6 5 3 0 3 6 14 :=
  check_sound (decodeTree 8 63 432413919125570881807956954396793051579420814930755161560015367173658).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1987 : Fills 6 5 9 0 4 24 14 :=
  @Fills.splitC 6 5 3 6 0 0 3 1 6 18 14 (box_1986) (box_1839.swap23)

private theorem box_1988 : Fills 10 5 9 1 3 40 22 :=
  @Fills.splitA 4 6 5 9 1 0 3 16 24 8 14 (box_1985) (box_1987)

private theorem box_1989 : Fills 5 6 5 0 5 10 13 :=
  check_sound (decodeTree 8 63 820548493088622416502564689172924214542738083235468183955257470424111843191692224484966493750395063579194399866447600799939665900620372885350161708059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1990 : Fills 5 6 9 1 6 19 12 :=
  @Fills.splitC 5 6 4 5 1 0 1 5 9 10 12 (box_462) (box_1989)

private theorem box_1991 : Fills 5 6 9 4 3 17 9 :=
  @Fills.splitC 5 6 4 5 1 3 1 2 9 8 9 (box_462) (box_58.swap23)

private theorem box_1992 : Fills 10 6 9 5 2 36 21 :=
  @Fills.splitA 5 5 6 9 1 4 2 19 17 12 9 (box_1990) (box_1991)

private theorem box_1993 : Fills 10 11 9 6 5 35 43 :=
  @Fills.splitB 10 5 6 9 1 5 3 2 35 22 21 (box_1988) (box_1992)

private theorem box_1994 : Fills 18 11 9 11 0 63 77 :=
  @Fills.splitA 8 10 11 9 5 6 0 28 35 34 43 (box_1176.swap23) (box_1993)

private theorem box_1995 : Fills 9 6 10 3 3 39 21 :=
  @Fills.splitC 9 6 5 5 3 0 1 2 17 22 21 (box_232.swap23) (box_178.swap23)

private theorem box_1996 : Fills 9 11 10 5 7 37 38 :=
  @Fills.splitB 9 5 6 10 2 3 4 3 37 17 21 (box_1483.swap23) (box_1995)

private theorem box_1997 : Fills 5 5 5 1 2 11 10 :=
  check_sound (decodeTree 8 63 2353228409152681255448370683150672005760146456407149865289596201246691973855618720134419506939816553854128660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1998 : Fills 9 5 5 2 1 18 19 :=
  @Fills.splitA 4 5 5 5 1 1 1 7 11 9 10 (box_68) (box_1997)

private theorem box_1999 : Fills 9 5 10 3 2 38 18 :=
  @Fills.splitC 9 5 5 5 2 1 1 1 18 20 18 (box_1998) (box_1600)

private theorem box_2000 : Fills 9 6 10 4 3 37 20 :=
  @Fills.splitC 9 6 5 5 1 3 2 1 20 17 20 (box_87) (box_232.swap23)

private theorem box_2001 : Fills 9 11 10 7 5 34 38 :=
  @Fills.splitB 9 5 6 10 3 4 2 3 34 18 20 (box_1999) (box_2000)

private theorem box_2002 : Fills 18 11 10 12 0 71 76 :=
  @Fills.splitA 9 9 11 10 5 7 0 37 34 38 38 (box_1996) (box_2001)

private theorem box_2003 : Fills 18 11 19 23 0 134 65 :=
  @Fills.splitC 18 11 9 10 11 12 0 0 63 71 65 (box_1994) (box_2002)

private theorem box_2004 : Fills 18 23 19 43 0 114 145 :=
  @Fills.splitB 18 11 12 19 23 20 0 0 114 65 80 (box_2003) (box_1983)

private theorem box_2005 : Fills 18 44 19 78 0 79 285 :=
  @Fills.splitB 18 21 23 19 35 43 0 0 79 140 145 (box_1984) (box_2004)

private theorem box_2006 : Fills 5 5 3 1 3 5 8 :=
  check_sound (decodeTree 8 63 109103538204820099174691882576821948047417142699343206947501451599891).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2007 : Fills 5 5 5 0 1 15 9 :=
  check_sound (decodeTree 8 63 36794544173833404439906328897131518826199433367707201316459515317955626262837799768325472628294866141069331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2008 : Fills 5 5 8 1 4 20 8 :=
  @Fills.splitC 5 5 3 5 1 0 3 1 5 15 8 (box_2006) (box_2007)

private theorem box_2009 : Fills 9 5 8 2 3 33 16 :=
  @Fills.splitA 4 5 5 8 1 1 3 13 20 8 8 (box_1340) (box_2008)

private theorem box_2010 : Fills 9 11 8 4 3 31 40 :=
  @Fills.splitB 9 5 6 8 2 2 3 0 31 16 24 (box_2009) (box_1741.swap23)

private theorem box_2011 : Fills 4 5 8 0 3 12 11 :=
  check_sound (decodeTree 8 63 3130906238534253928375501348758645882190585010195391597014531184575954014200307327655803617941988570546058814325855244833493795073790264936124435).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2012 : Fills 5 5 6 0 2 15 11 :=
  check_sound (decodeTree 16 63 272017344619943816611649910334950775650963402309998902142439140817780783206992854829184460501764188207799676044788787053175208407598456783940301822173253578566370844151167138189218742307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2013 : Fills 5 5 8 1 2 19 10 :=
  @Fills.splitC 5 5 2 6 1 0 0 2 4 15 10 (box_1150.swap23) (box_2012)

private theorem box_2014 : Fills 9 5 8 1 2 31 21 :=
  @Fills.splitA 4 5 5 8 0 1 2 12 19 11 10 (box_2011) (box_2013)

private theorem box_2015 : Fills 9 11 8 3 4 29 45 :=
  @Fills.splitB 9 5 6 8 1 2 2 2 29 21 24 (box_2014) (box_856.swap23)

private theorem box_2016 : Fills 18 11 8 7 0 60 85 :=
  @Fills.splitA 9 9 11 8 4 3 0 31 29 40 45 (box_2010) (box_2015)

private theorem box_2017 : Fills 2 11 2 0 0 2 11 :=
  check_sound (decodeTree 8 63 24015486493825611032660624652039583818523955453087787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2018 : Fills 2 5 9 0 5 7 5 :=
  check_sound (decodeTree 8 63 9099373191553409338574034049587467638943905530393437031648842624422980480857501857541844086440791228452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2019 : Fills 2 6 9 0 6 7 6 :=
  check_sound (decodeTree 8 63 11943459478155551244974036530044519036731084881443817155913164384839579413409560935207123290587091547319354781013803962025314603855164061220).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2020 : Fills 2 11 9 0 11 7 11 :=
  @Fills.splitB 2 5 6 9 0 0 5 6 7 5 6 (box_2018) (box_2019)

private theorem box_2021 : Fills 2 11 11 0 11 9 11 :=
  @Fills.splitC 2 11 2 9 0 0 0 11 2 7 11 (box_2017) (box_2020)

private theorem box_2022 : Fills 10 5 3 1 0 13 23 :=
  check_sound (decodeTree 16 63 3433394145456332262962581136787181707062916834880754029360265735052889924257591451067538164471311746480140961646733306342089575761416948972645499160444751954).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2023 : Fills 10 6 3 3 0 11 21 :=
  check_sound (decodeTree 8 63 52478965709667878513680430313949875234964878789488755606698319326970507003166718894317227113176643038005414274639819669026602863169190861923410953235690).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2024 : Fills 10 11 3 4 0 10 44 :=
  @Fills.splitB 10 5 6 3 1 3 0 0 10 23 21 (box_2022) (box_2023)

private theorem box_2025 : Fills 4 5 8 2 1 14 7 :=
  @Fills.splitC 4 5 4 4 0 2 1 0 8 6 7 (box_1339) (box_35)

private theorem box_2026 : Fills 6 5 3 0 1 9 13 :=
  check_sound (decodeTree 16 63 32602026706075682750496036503585511486185512607593270276894863947594224348441520293518323762).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2027 : Fills 6 5 5 1 1 14 12 :=
  check_sound (decodeTree 16 63 727049490527884429353905182171969647052989530233473213594240925988614514049944799899692787927538553703432040849174478194182042562134308).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2028 : Fills 6 5 8 1 2 23 12 :=
  @Fills.splitC 6 5 3 5 0 1 1 1 9 14 12 (box_2026) (box_2027)

private theorem box_2029 : Fills 10 5 8 3 0 37 19 :=
  @Fills.splitA 4 6 5 8 2 1 0 14 23 7 12 (box_2025) (box_2028)

private theorem box_2030 : Fills 10 6 8 4 0 36 22 :=
  @Fills.splitA 5 5 6 8 2 2 0 18 18 11 11 (box_861.swap23) (box_861.swap23)

private theorem box_2031 : Fills 10 11 8 7 0 33 41 :=
  @Fills.splitB 10 5 6 8 3 4 0 0 33 19 22 (box_2029) (box_2030)

private theorem box_2032 : Fills 10 11 11 11 0 43 37 :=
  @Fills.splitC 10 11 3 8 4 7 0 0 10 33 37 (box_2024) (box_2031)

private theorem box_2033 : Fills 12 11 11 11 0 52 48 :=
  @Fills.splitA 2 10 11 11 0 11 0 9 43 11 37 (box_2021) (box_2032)

private theorem box_2034 : Fills 14 11 11 11 0 61 59 :=
  @Fills.splitA 2 12 11 11 0 11 0 9 52 11 48 (box_2021) (box_2033)

private theorem box_2035 : Fills 16 11 11 11 0 70 70 :=
  @Fills.splitA 2 14 11 11 0 11 0 9 61 11 59 (box_2021) (box_2034)

private theorem box_2036 : Fills 18 11 11 11 0 79 81 :=
  @Fills.splitA 2 16 11 11 0 11 0 9 70 11 70 (box_2021) (box_2035)

private theorem box_2037 : Fills 18 11 19 18 0 139 74 :=
  @Fills.splitC 18 11 8 11 7 11 0 0 60 79 74 (box_2016) (box_2036)

private theorem box_2038 : Fills 18 22 19 41 0 116 139 :=
  @Fills.splitB 18 11 11 19 18 23 0 0 116 74 65 (box_2037) (box_2003)

private theorem box_2039 : Fills 18 23 19 38 0 119 154 :=
  @Fills.splitB 18 11 12 19 18 20 0 0 119 74 80 (box_2037) (box_1983)

private theorem box_2040 : Fills 18 45 19 79 0 78 293 :=
  @Fills.splitB 18 22 23 19 41 38 0 0 78 139 154 (box_2038) (box_2039)

private theorem box_2041 : Fills 18 89 19 157 0 0 578 :=
  @Fills.splitB 18 44 45 19 78 79 0 0 0 285 293 (box_2005) (box_2040)

private theorem box_2042 : Fills 3 6 9 0 3 12 9 :=
  check_sound (decodeTree 8 63 7251475095451413628792918656047941659808241739677554929127970711431816011812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2043 : Fills 9 6 9 0 3 39 25 :=
  @Fills.splitA 3 6 6 9 0 0 3 12 27 9 16 (box_2042) (box_1306)

private theorem box_2044 : Fills 18 6 9 3 0 76 47 :=
  @Fills.splitA 9 9 6 9 3 0 0 37 39 22 25 (box_1307) (box_2043)

private theorem box_2045 : Fills 18 6 9 6 0 65 44 :=
  @Fills.splitA 9 9 6 9 3 3 0 31 34 23 21 (box_1743.swap23) (box_771.swap23)

private theorem box_2046 : Fills 18 6 18 9 0 141 41 :=
  @Fills.splitC 18 6 9 9 3 6 0 0 76 65 41 (box_2044) (box_2045)

private theorem box_2047 : Fills 18 6 35 17 0 276 33 :=
  @Fills.splitC 18 6 17 18 8 9 0 0 135 141 33 (box_1745.swap23) (box_2046)

private theorem box_2048 : Fills 18 6 35 20 0 265 30 :=
  @Fills.splitC 18 6 17 18 11 9 0 0 124 141 30 (box_1732.swap23) (box_2046)

private theorem box_2049 : Fills 18 6 70 37 0 541 13 :=
  @Fills.splitC 18 6 35 35 17 20 0 0 276 265 13 (box_2047) (box_2048)

private theorem box_2050 : Fills 4 7 4 0 0 8 14 :=
  check_sound (decodeTree 8 63 3130895791051147167595526327185458604811885129043030140622711077883771380958313164812934751152126777229001012146118273678915982902420236497739803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2051 : Fills 4 7 8 1 3 13 13 :=
  @Fills.splitC 4 7 4 4 0 1 0 3 8 5 13 (box_2050) (box_593.swap23)

private theorem box_2052 : Fills 5 7 8 0 4 20 15 :=
  @Fills.splitC 5 7 4 4 0 0 2 2 10 10 15 (box_483) (box_483)

private theorem box_2053 : Fills 9 7 8 1 3 33 28 :=
  @Fills.splitA 4 5 7 8 1 0 3 13 20 13 15 (box_2051) (box_2052)

private theorem box_2054 : Fills 9 13 8 5 3 29 49 :=
  @Fills.splitB 9 6 7 8 4 1 0 3 29 21 28 (box_862.swap23) (box_2053)

private theorem box_2055 : Fills 9 5 9 2 3 33 19 :=
  @Fills.splitC 9 5 4 5 1 1 1 2 15 18 19 (box_309.swap23) (box_52)

private theorem box_2056 : Fills 9 8 5 1 4 18 32 :=
  @Fills.splitA 4 5 8 5 1 0 4 8 10 13 19 (box_1340.swap23) (box_779.swap23)

private theorem box_2057 : Fills 9 8 9 5 4 30 28 :=
  @Fills.splitC 9 8 4 5 4 1 0 4 12 18 28 (box_1577) (box_2056)

private theorem box_2058 : Fills 9 13 9 7 7 28 47 :=
  @Fills.splitB 9 5 8 9 2 5 3 4 28 19 28 (box_2055) (box_2057)

private theorem box_2059 : Fills 9 13 17 12 10 57 42 :=
  @Fills.splitC 9 13 8 9 5 7 3 7 29 28 42 (box_2054) (box_2058)

private theorem box_2060 : Fills 5 7 8 2 4 16 14 :=
  @Fills.splitC 5 7 4 4 1 1 2 2 8 8 14 (box_571) (box_571)

private theorem box_2061 : Fills 9 7 8 3 3 29 26 :=
  @Fills.splitA 4 5 7 8 1 2 3 13 16 12 14 (box_925) (box_2060)

private theorem box_2062 : Fills 9 13 8 6 6 26 47 :=
  @Fills.splitB 9 6 7 8 3 3 3 3 26 21 26 (box_47) (box_2061)

private theorem box_2063 : Fills 9 4 4 2 2 12 12 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324239906558304510937071908305409067802945315270366268002988713044231001595991341528978546005756903660949109094438685735458).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2064 : Fills 9 4 5 2 0 22 12 :=
  @Fills.splitA 4 5 4 5 1 1 0 10 12 5 7 (box_1319.swap23) (box_308)

private theorem box_2065 : Fills 9 4 9 4 2 34 10 :=
  @Fills.splitC 9 4 4 5 2 2 2 0 12 22 10 (box_2063) (box_2064)

private theorem box_2066 : Fills 9 13 9 4 6 34 49 :=
  @Fills.splitB 9 4 9 9 4 0 2 4 34 10 39 (box_2065) (box_1621)

private theorem box_2067 : Fills 9 13 17 10 12 60 43 :=
  @Fills.splitC 9 13 8 9 6 4 6 6 26 34 43 (box_2062) (box_2066)

private theorem box_2068 : Fills 18 13 17 22 0 117 85 :=
  @Fills.splitA 9 9 13 17 12 10 0 57 60 42 43 (box_2059) (box_2067)

private theorem box_2069 : Fills 3 7 6 0 3 9 9 :=
  check_sound (decodeTree 8 63 32353952361700676869850886825903737850540447339491918599995105488025115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2070 : Fills 6 7 6 2 1 14 19 :=
  @Fills.splitB 6 3 4 6 0 2 1 0 14 9 10 (box_1304.swap23) (box_512.swap23)

private theorem box_2071 : Fills 9 7 6 2 1 23 28 :=
  @Fills.splitA 3 6 7 6 0 2 1 9 14 9 19 (box_2069) (box_2070)

private theorem box_2072 : Fills 9 13 6 5 2 20 49 :=
  @Fills.splitB 9 6 7 6 3 2 1 1 20 21 28 (box_349) (box_2071)

private theorem box_2073 : Fills 3 6 6 0 2 8 9 :=
  check_sound (decodeTree 8 63 432412479309081648303552493204243995971466224729929973210052792266772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2074 : Fills 6 6 6 0 2 17 17 :=
  check_sound (decodeTree 16 63 4563694001381471871451764656171966336526129144045369917203817954446621651242607744566906006283931109661772825982323343440848118547920959568756225915448730251252926939948616759155761422935883826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2075 : Fills 9 6 6 0 2 25 26 :=
  @Fills.splitA 3 6 6 6 0 0 2 8 17 9 17 (box_2073) (box_2074)

private theorem box_2076 : Fills 9 7 6 2 3 23 25 :=
  @Fills.splitA 4 5 7 6 1 1 3 11 12 10 15 (box_1155) (box_463.swap23)

private theorem box_2077 : Fills 9 13 6 2 5 23 51 :=
  @Fills.splitB 9 6 7 6 0 2 2 3 23 26 25 (box_2075) (box_2076)

private theorem box_2078 : Fills 18 13 6 7 0 43 100 :=
  @Fills.splitA 9 9 13 6 5 2 0 20 23 49 51 (box_2072) (box_2077)

private theorem box_2079 : Fills 8 6 6 1 3 19 22 :=
  @Fills.splitA 3 5 6 6 0 1 3 7 12 9 13 (box_1635) (box_348)

private theorem box_2080 : Fills 2 6 6 1 0 5 5 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753340731216241300457423373836463911964738981834780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2081 : Fills 6 3 6 0 0 18 9 :=
  check_sound (decodeTree 16 63 1453899348824572977999926805302237543419913976556000747887834170565293343958724432022787571036200333666265653313464352400171120095461428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2082 : Fills 6 3 6 0 1 18 8 :=
  check_sound (decodeTree 8 63 113409550037224441833533077277612012435268690811267031873798306772085125131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2083 : Fills 6 6 6 0 1 18 17 :=
  @Fills.splitB 6 3 3 6 0 0 0 1 18 9 8 (box_2081) (box_2082)

private theorem box_2084 : Fills 8 6 6 1 0 23 22 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 18 5 17 (box_2080) (box_2083)

private theorem box_2085 : Fills 8 6 12 2 3 42 21 :=
  @Fills.splitC 8 6 6 6 1 1 3 0 19 23 21 (box_2079) (box_2084)

private theorem box_2086 : Fills 4 4 6 3 0 9 4 :=
  check_sound (decodeTree 8 63 662992972273457644816383434337681571838332199923902167683389511543111246194976004647785259122873671937720508284044948648020).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2087 : Fills 4 7 6 3 0 9 10 :=
  @Fills.splitB 4 3 4 6 0 3 0 0 9 6 4 (box_509.swap23) (box_2086)

private theorem box_2088 : Fills 4 7 6 0 3 12 12 :=
  @Fills.splitB 4 3 4 6 0 0 0 3 12 6 6 (box_509.swap23) (box_452.swap23)

private theorem box_2089 : Fills 8 7 6 3 0 21 22 :=
  @Fills.splitA 4 4 7 6 3 0 0 9 12 10 12 (box_2087) (box_2088)

private theorem box_2090 : Fills 8 7 12 4 5 40 21 :=
  @Fills.splitC 8 7 6 6 3 1 0 5 21 19 21 (box_2089) (box_542)

private theorem box_2091 : Fills 8 13 12 6 8 38 42 :=
  @Fills.splitB 8 6 7 12 2 4 3 5 38 21 21 (box_2085) (box_2090)

private theorem box_2092 : Fills 10 6 6 2 2 26 24 :=
  @Fills.splitA 5 5 6 6 1 1 2 13 13 12 12 (box_348.swap23) (box_348.swap23)

private theorem box_2093 : Fills 10 6 12 4 4 52 22 :=
  @Fills.splitC 10 6 6 6 2 2 2 2 26 26 22 (box_2092) (box_2092)

private theorem box_2094 : Fills 8 7 6 2 1 20 25 :=
  @Fills.splitA 2 6 7 6 0 2 1 6 14 6 19 (box_1872) (box_2070)

private theorem box_2095 : Fills 10 7 6 2 1 26 31 :=
  @Fills.splitA 2 8 7 6 0 2 1 6 20 6 25 (box_1872) (box_2094)

private theorem box_2096 : Fills 10 7 12 4 2 52 29 :=
  @Fills.splitC 10 7 6 6 2 2 1 1 26 26 29 (box_2095) (box_2095)

private theorem box_2097 : Fills 10 13 12 8 6 48 51 :=
  @Fills.splitB 10 6 7 12 4 4 4 2 48 22 29 (box_2093) (box_2096)

private theorem box_2098 : Fills 18 13 12 14 0 86 93 :=
  @Fills.splitA 8 10 13 12 6 8 0 38 48 42 51 (box_2091) (box_2097)

private theorem box_2099 : Fills 18 13 18 21 0 129 86 :=
  @Fills.splitC 18 13 6 12 7 14 0 0 43 86 86 (box_2078) (box_2098)

private theorem box_2100 : Fills 18 13 35 43 0 246 64 :=
  @Fills.splitC 18 13 17 18 22 21 0 0 117 129 64 (box_2068) (box_2099)

private theorem box_2101 : Fills 18 26 17 44 0 95 170 :=
  @Fills.splitB 18 13 13 17 22 22 0 0 95 85 85 (box_2068) (box_2068)

private theorem box_2102 : Fills 18 26 18 42 0 108 172 :=
  @Fills.splitB 18 13 13 18 21 21 0 0 108 86 86 (box_2099) (box_2099)

private theorem box_2103 : Fills 18 26 35 86 0 203 128 :=
  @Fills.splitC 18 26 17 18 44 42 0 0 95 108 128 (box_2101) (box_2102)

private theorem box_2104 : Fills 18 52 35 172 0 117 256 :=
  @Fills.splitB 18 26 26 35 86 86 0 0 117 128 128 (box_2103) (box_2103)

private theorem box_2105 : Fills 18 65 35 215 0 74 320 :=
  @Fills.splitB 18 13 52 35 43 172 0 0 74 64 256 (box_2100) (box_2104)

private theorem box_2106 : Fills 18 65 70 430 0 148 105 :=
  @Fills.splitC 18 65 35 35 215 215 0 0 74 74 105 (box_2105) (box_2105)

private theorem box_2107 : Fills 18 71 70 467 0 111 118 :=
  @Fills.splitB 18 6 65 70 37 430 0 0 111 13 105 (box_2049) (box_2106)

private theorem box_2108 : Fills 18 77 70 504 0 74 131 :=
  @Fills.splitB 18 6 71 70 37 467 0 0 74 13 118 (box_2049) (box_2107)

private theorem box_2109 : Fills 18 83 70 541 0 37 144 :=
  @Fills.splitB 18 6 77 70 37 504 0 0 37 13 131 (box_2049) (box_2108)

private theorem box_2110 : Fills 18 89 70 578 0 0 157 :=
  @Fills.splitB 18 6 83 70 37 541 0 0 0 13 144 (box_2049) (box_2109)

private theorem box_2111 : Fills 18 89 89 735 0 0 0 :=
  @Fills.splitC 18 89 19 70 157 578 0 0 0 0 0 (box_2041) (box_2110)


theorem finiteCases : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro m hm
  change m ∈ ([45, 46, 50, 51, 56, 57, 65, 75, 76, 89] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_203)
  · exact fills_iff_spans.mp (box_381)
  · exact fills_iff_spans.mp (box_448)
  · exact fills_iff_spans.mp (box_637)
  · exact fills_iff_spans.mp (box_700)
  · exact fills_iff_spans.mp (box_1023)
  · exact fills_iff_spans.mp (box_1302)
  · exact fills_iff_spans.mp (box_1631)
  · exact fills_iff_spans.mp (box_1959)
  · exact fills_iff_spans.mp (box_2111)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2.finiteCases
