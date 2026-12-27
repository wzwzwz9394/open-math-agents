import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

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

private theorem box_1 : Fills 6 4 4 2 4 6 6 :=
  check_sound (decodeTree 8 63 17874007592300918806873427083942729649456596656141207826303229533921742819151297941102232949962192474).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 6 5 4 3 4 5 8 :=
  check_sound (decodeTree 8 63 616884639187652638265226787809929632936240010445497163353854486597123332135096041994361997110780056495792572715674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 6 9 4 5 8 3 14 :=
  @Fills.splitB 6 4 5 4 2 3 4 4 3 6 8 (box_1) (box_2)

private theorem box_4 : Fills 6 4 5 2 3 9 8 :=
  check_sound (decodeTree 8 63 2528503024823855833502461158132765335406000926896970693592920892124981572184151331863998931418879623948381326477517914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_5 : Fills 6 5 5 2 7 9 7 :=
  check_sound (decodeTree 8 63 3129371524467895648617616041993397734939126440442207180522262179495648426636209186186734859353242592281431085164772402264963616678009525479557210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_6 : Fills 6 9 5 4 10 7 15 :=
  @Fills.splitB 6 4 5 5 2 2 3 7 7 8 7 (box_4) (box_5)

private theorem box_7 : Fills 6 9 9 9 18 10 10 :=
  @Fills.splitC 6 9 4 5 5 4 8 10 3 7 10 (box_3) (box_6)

private theorem box_8 : Fills 12 9 9 18 9 20 20 :=
  @Fills.splitA 6 6 9 9 9 9 9 10 10 10 10 (box_7) (box_7)

private theorem box_9 : Fills 18 9 9 27 0 30 30 :=
  @Fills.splitA 6 12 9 9 9 18 0 10 20 10 20 (box_7) (box_8)

private theorem box_10 : Fills 4 4 4 0 6 4 6 :=
  check_sound (decodeTree 8 63 29729633088786463496943361700877795138026372084188028628401228653391839027111444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_11 : Fills 5 4 4 3 3 5 3 :=
  check_sound (decodeTree 8 63 4080040822137919653952242142336229881846468707248544177022294834335518934301892755661141010).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_12 : Fills 9 4 4 3 3 9 9 :=
  @Fills.splitA 4 5 4 4 0 3 3 4 5 6 3 (box_10) (box_11)

private theorem box_13 : Fills 4 4 5 1 5 6 5 :=
  check_sound (decodeTree 8 63 260598370227213913725657285500695717586098245978690509623732546272735410326010529661432852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 5 4 5 2 4 9 4 :=
  check_sound (decodeTree 8 63 132412810978982914176478129142953729150290854136769593963242445366242054902274355350888596052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_15 : Fills 9 4 5 3 3 15 9 :=
  @Fills.splitA 4 5 4 5 1 2 3 6 9 5 4 (box_13) (box_14)

private theorem box_16 : Fills 9 4 9 6 6 24 6 :=
  @Fills.splitC 9 4 4 5 3 3 3 3 9 15 6 (box_12) (box_15)

private theorem box_17 : Fills 4 6 4 1 5 6 7 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186593311850341213837595332444735668071674670996799453606521497071786356735642047571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_18 : Fills 5 6 4 2 4 7 8 :=
  check_sound (decodeTree 8 63 140360047037627532627630752486858734485920638210104873543605169391754431055975815256094357932621775963).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 9 6 4 3 3 13 15 :=
  @Fills.splitA 4 5 6 4 1 2 3 6 7 7 8 (box_17) (box_18)

private theorem box_20 : Fills 4 6 5 3 9 5 3 :=
  check_sound (decodeTree 8 63 2385328185791316446751644353910765758031912670097342014635481273629335163753841470180739877347183788959606427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_21 : Fills 5 2 5 1 3 5 3 :=
  check_sound (decodeTree 8 63 801519171758706752963459425010518588445972054619233784852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_22 : Fills 5 4 5 2 6 4 6 :=
  check_sound (decodeTree 8 63 4694645373777458099087055281733940958742254965826526136098617939059433516100472426756927878481966241755732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_23 : Fills 5 6 5 3 9 3 9 :=
  @Fills.splitB 5 2 4 5 1 2 3 6 3 3 6 (box_21) (box_22)

private theorem box_24 : Fills 9 6 5 6 6 8 12 :=
  @Fills.splitA 4 5 6 5 3 3 6 5 3 3 9 (box_20) (box_23)

private theorem box_25 : Fills 9 6 9 9 9 21 9 :=
  @Fills.splitC 9 6 4 5 3 6 3 6 13 8 9 (box_19) (box_24)

private theorem box_26 : Fills 9 10 9 15 15 15 15 :=
  @Fills.splitB 9 4 6 9 6 9 6 9 15 6 9 (box_16) (box_25)

private theorem box_27 : Fills 4 5 4 2 7 2 5 :=
  check_sound (decodeTree 8 63 3784968360144976884699460399894541928326084332056257713902353050313291316475411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_28 : Fills 5 5 4 2 7 3 7 :=
  check_sound (decodeTree 8 63 615830143570244429835474583814582918740237685915905314797548528743909461586082111844425227801984195111396970145363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_29 : Fills 9 5 4 4 5 5 12 :=
  @Fills.splitA 4 5 5 4 2 2 5 2 3 5 7 (box_27) (box_28)

private theorem box_30 : Fills 4 5 5 4 3 6 2 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192694192421985677510211476351955980664161825168368209157099256848994858709028616159208084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_31 : Fills 5 5 5 0 7 8 10 :=
  check_sound (decodeTree 8 63 8976819801993445187808294677292492524658246300444973831306023614710769040908340643912151492213231695380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_32 : Fills 9 5 5 4 3 14 12 :=
  @Fills.splitA 4 5 5 5 4 0 3 6 8 2 10 (box_30) (box_31)

private theorem box_33 : Fills 9 5 9 8 8 19 8 :=
  @Fills.splitC 9 5 4 5 4 4 5 3 5 14 8 (box_29) (box_32)

private theorem box_34 : Fills 4 5 5 2 6 5 6 :=
  check_sound (decodeTree 8 63 84571527233660029248404031561137399919009741411037072796941782021887708550596155289572142518898719943507870756595214951508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_35 : Fills 5 5 5 2 6 6 8 :=
  check_sound (decodeTree 8 63 84409820794190998155798833437892962366401870824171420427385945261321811961616529838519068044268860278277761845396683473940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_36 : Fills 9 5 5 4 4 11 14 :=
  @Fills.splitA 4 5 5 5 2 2 4 5 6 6 8 (box_34) (box_35)

private theorem box_37 : Fills 9 5 9 7 7 20 11 :=
  @Fills.splitC 9 5 4 5 3 4 3 4 9 11 11 (box_15.swap23) (box_36)

private theorem box_38 : Fills 9 10 9 15 15 12 19 :=
  @Fills.splitB 9 5 5 9 8 7 8 7 12 8 11 (box_33) (box_37)

private theorem box_39 : Fills 18 10 9 30 0 27 34 :=
  @Fills.splitA 9 9 10 9 15 15 0 15 12 15 19 (box_26) (box_38)

private theorem box_40 : Fills 18 19 9 57 0 0 64 :=
  @Fills.splitB 18 9 10 9 27 30 0 0 0 30 34 (box_9) (box_39)

private theorem box_41 : Fills 5 5 5 2 6 7 7 :=
  check_sound (decodeTree 8 63 167200685791575598092977170395780903676481819600462858071144371077120327548128004198124411894229990724573391892348318364756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_42 : Fills 9 5 5 4 4 13 12 :=
  @Fills.splitA 4 5 5 5 2 2 4 6 7 5 7 (box_34.swap23) (box_41)

private theorem box_43 : Fills 9 10 5 8 8 9 24 :=
  @Fills.splitB 9 5 5 5 4 4 4 4 9 12 12 (box_42) (box_42)

private theorem box_44 : Fills 4 5 5 0 10 4 8 :=
  check_sound (decodeTree 8 63 662833794084482827574361517233164585984471185085749453767838819277082686326032816135830250317266749094129592293819280886804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_45 : Fills 5 5 5 5 5 6 1 :=
  check_sound (decodeTree 8 63 2433090205763844229318797664895555936192015935877643475000278444091331613616756764410467661671706314801362355284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_46 : Fills 9 5 5 5 5 10 9 :=
  @Fills.splitA 4 5 5 5 0 5 5 4 6 8 1 (box_44) (box_45)

private theorem box_47 : Fills 9 10 5 9 9 6 23 :=
  @Fills.splitB 9 5 5 5 4 5 4 5 6 14 9 (box_36) (box_46)

private theorem box_48 : Fills 9 10 10 17 17 15 15 :=
  @Fills.splitC 9 10 5 5 8 9 8 9 9 6 15 (box_43) (box_47)

private theorem box_49 : Fills 18 10 10 34 0 30 30 :=
  @Fills.splitA 9 9 10 10 17 17 0 15 15 15 15 (box_48) (box_48)

private theorem box_50 : Fills 18 19 10 64 0 0 57 :=
  @Fills.splitB 18 9 10 10 30 34 0 0 0 27 30 (box_39.swap23) (box_49)

private theorem box_51 : Fills 18 19 19 121 0 0 0 :=
  @Fills.splitC 18 19 9 10 57 64 0 0 0 0 0 (box_40) (box_50)

private theorem box_52 : Fills 4 5 4 1 7 1 9 :=
  check_sound (decodeTree 8 63 3785067298840656580347827545746165569521693666096720143086544328253778720081427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_53 : Fills 9 5 4 3 5 7 13 :=
  @Fills.splitA 4 5 5 4 1 2 5 1 6 9 4 (box_52) (box_22.swap23)

private theorem box_54 : Fills 9 5 9 7 8 21 9 :=
  @Fills.splitC 9 5 4 5 3 4 5 3 7 14 9 (box_53) (box_32)

private theorem box_55 : Fills 5 5 4 2 5 3 9 :=
  check_sound (decodeTree 8 63 9647813516865570276722234960342697838272043721701216811827239192200472772182035533576215451574354583201570694739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_56 : Fills 9 5 4 3 4 8 14 :=
  @Fills.splitA 4 5 5 4 1 2 4 5 3 5 9 (box_13.swap13.swap12) (box_55)

private theorem box_57 : Fills 4 5 5 4 3 5 3 :=
  check_sound (decodeTree 8 63 1228324565352749669458037863402897858054349864769083208170603833244646659566678817665472444322291271162376335956).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_58 : Fills 9 5 5 4 3 13 13 :=
  @Fills.splitA 4 5 5 5 4 0 3 5 8 3 10 (box_57) (box_31)

private theorem box_59 : Fills 9 5 9 7 7 21 10 :=
  @Fills.splitC 9 5 4 5 3 4 4 3 8 13 10 (box_56) (box_58)

private theorem box_60 : Fills 9 10 9 14 15 14 19 :=
  @Fills.splitB 9 5 5 9 7 7 8 7 14 9 10 (box_54) (box_59)

private theorem box_61 : Fills 4 5 4 2 5 4 5 :=
  check_sound (decodeTree 8 63 260101045171478820983338954419963562700447036981930585651971039105245180291664252813059155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_62 : Fills 5 5 4 2 5 5 7 :=
  check_sound (decodeTree 8 63 8976818799347818486159651341285394207808964142044359759743332043165681388731988439950021835262830133843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_63 : Fills 9 5 4 4 3 9 12 :=
  @Fills.splitA 4 5 5 4 2 2 3 4 5 5 7 (box_61) (box_62)

private theorem box_64 : Fills 9 5 9 8 7 22 8 :=
  @Fills.splitC 9 5 4 5 4 4 3 4 9 13 8 (box_63) (box_42)

private theorem box_65 : Fills 5 5 4 2 5 4 8 :=
  check_sound (decodeTree 8 63 321997912511193472145359780100707423102695639309292370821487641129485058245232016052866856790539208262023543328945235).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_66 : Fills 9 5 4 3 4 9 13 :=
  @Fills.splitA 4 5 5 4 1 2 4 5 4 5 8 (box_13.swap13.swap12) (box_65)

private theorem box_67 : Fills 9 5 9 7 7 23 9 :=
  @Fills.splitC 9 5 4 5 3 4 4 3 9 14 9 (box_66) (box_32)

private theorem box_68 : Fills 9 10 9 15 14 15 17 :=
  @Fills.splitB 9 5 5 9 8 7 7 7 15 8 9 (box_64) (box_67)

private theorem box_69 : Fills 18 10 9 29 0 29 36 :=
  @Fills.splitA 9 9 10 9 14 15 0 14 15 19 17 (box_60) (box_68)

private theorem box_70 : Fills 4 6 5 2 7 6 6 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620916282767072977136199097881226797272430232838359961592534559501366413532732507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_71 : Fills 9 6 5 4 5 13 15 :=
  @Fills.splitA 4 5 6 5 2 2 5 6 7 6 9 (box_70) (box_5.swap12.swap13)

private theorem box_72 : Fills 9 6 9 9 8 21 10 :=
  @Fills.splitC 9 6 4 5 5 4 3 5 8 13 10 (box_3.swap12) (box_71)

private theorem box_73 : Fills 9 10 9 15 14 15 16 :=
  @Fills.splitB 9 4 6 9 6 9 6 8 15 6 10 (box_16) (box_72)

private theorem box_74 : Fills 18 10 9 29 0 29 35 :=
  @Fills.splitA 9 9 10 9 14 15 0 14 15 19 16 (box_60) (box_73)

private theorem box_75 : Fills 18 20 9 58 0 0 71 :=
  @Fills.splitB 18 10 10 9 29 29 0 0 0 36 35 (box_69) (box_74)

private theorem box_76 : Fills 5 5 6 3 7 10 4 :=
  check_sound (decodeTree 8 63 45549439861965008297845933398626476320019096461700876758083683343614287880296505011675307853988944775025426658371152517434361535637724).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_77 : Fills 9 5 6 5 5 14 11 :=
  @Fills.splitA 4 5 5 6 2 3 5 4 10 7 4 (box_18.swap12.swap13) (box_76)

private theorem box_78 : Fills 9 10 6 10 10 9 22 :=
  @Fills.splitB 9 5 5 6 5 5 5 5 9 11 11 (box_77) (box_77)

private theorem box_79 : Fills 9 10 11 18 18 18 14 :=
  @Fills.splitC 9 10 5 6 8 10 8 10 9 9 14 (box_43) (box_78)

private theorem box_80 : Fills 9 10 5 8 6 10 24 :=
  @Fills.splitB 9 5 5 5 4 4 3 3 10 12 12 (box_32) (box_32)

private theorem box_81 : Fills 4 5 6 1 10 5 7 :=
  check_sound (decodeTree 8 63 42391828542668644826547299528465761895520254583468086063500915659184859876116141440001055055113695668892497785984661949368348).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_82 : Fills 5 5 6 4 7 7 4 :=
  check_sound (decodeTree 8 63 11489943637497586447937354710960161566161055273902923972135356040427575002656815354395390724686987641612471721129133808850700281165980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 9 5 6 5 6 12 11 :=
  @Fills.splitA 4 5 5 6 1 4 6 5 7 7 4 (box_81) (box_82)

private theorem box_84 : Fills 9 10 6 10 12 7 22 :=
  @Fills.splitB 9 5 5 6 5 5 6 6 7 11 11 (box_83) (box_83)

private theorem box_85 : Fills 9 10 11 18 18 17 14 :=
  @Fills.splitC 9 10 5 6 8 10 6 12 10 7 14 (box_80) (box_84)

private theorem box_86 : Fills 18 10 11 36 0 35 28 :=
  @Fills.splitA 9 9 10 11 18 18 0 18 17 14 14 (box_79) (box_85)

private theorem box_87 : Fills 5 5 6 2 7 8 8 :=
  check_sound (decodeTree 8 63 398614108543520786634385044488799460221825668472799778937326186606557553524440173026473086874586933862190847542147436946281350934116206555813916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_88 : Fills 9 5 6 4 5 14 14 :=
  @Fills.splitA 4 5 5 6 2 2 5 6 8 6 8 (box_70.swap23) (box_87)

private theorem box_89 : Fills 9 10 6 10 11 8 22 :=
  @Fills.splitB 9 5 5 6 4 6 5 6 8 14 8 (box_88) (box_24.swap23)

private theorem box_90 : Fills 9 10 11 18 17 18 14 :=
  @Fills.splitC 9 10 5 6 8 10 6 11 10 8 14 (box_80) (box_89)

private theorem box_91 : Fills 9 5 5 4 5 12 11 :=
  @Fills.splitA 4 5 5 5 2 2 5 5 7 5 6 (box_62.swap13) (box_41.swap13)

private theorem box_92 : Fills 9 10 5 8 8 8 25 :=
  @Fills.splitB 9 5 5 5 4 4 3 5 8 14 11 (box_32.swap23) (box_91)

private theorem box_93 : Fills 9 10 6 9 10 10 24 :=
  @Fills.splitB 9 5 5 6 4 5 5 5 10 13 11 (box_71.swap23) (box_77)

private theorem box_94 : Fills 9 10 11 17 18 18 16 :=
  @Fills.splitC 9 10 5 6 8 9 8 10 8 10 16 (box_92) (box_93)

private theorem box_95 : Fills 18 10 11 35 0 36 30 :=
  @Fills.splitA 9 9 10 11 18 17 0 18 18 14 16 (box_90) (box_94)

private theorem box_96 : Fills 18 20 11 71 0 0 58 :=
  @Fills.splitB 18 10 10 11 36 35 0 0 0 28 30 (box_86) (box_95)

private theorem box_97 : Fills 18 20 20 129 0 0 0 :=
  @Fills.splitC 18 20 9 11 58 71 0 0 0 0 0 (box_75) (box_96)

private theorem box_98 : Fills 4 5 4 1 4 5 7 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992246592763638447304044590215607315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_99 : Fills 8 5 4 2 3 10 14 :=
  @Fills.splitA 4 4 5 4 1 1 3 5 5 7 7 (box_98) (box_98)

private theorem box_100 : Fills 4 5 4 2 5 6 2 :=
  check_sound (decodeTree 8 63 17874007700286888068009779762303807202848783608593912499692523148509625164458921803930171382644220947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_101 : Fills 8 5 4 4 3 8 9 :=
  @Fills.splitA 4 4 5 4 2 2 3 2 6 7 2 (box_27.swap13) (box_100)

private theorem box_102 : Fills 8 10 4 6 6 6 23 :=
  @Fills.splitB 8 5 5 4 2 4 3 3 6 14 9 (box_99) (box_101)

private theorem box_103 : Fills 4 4 6 1 7 8 4 :=
  check_sound (decodeTree 8 63 662831581656077213027290193504163202877944265808706734368844107739895494122242190579890879269472893033493556526296949433428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_104 : Fills 8 4 6 3 5 14 8 :=
  @Fills.splitA 4 4 4 6 2 1 5 6 8 4 4 (box_1.swap13) (box_103)

private theorem box_105 : Fills 4 6 6 1 10 6 9 :=
  check_sound (decodeTree 8 63 1520592160646915943892869593544940133356076484449823686362185577690415935942154696853369825598173244669893060643210937994513303391748078620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_106 : Fills 4 6 6 4 7 6 4 :=
  check_sound (decodeTree 8 63 22169835962637333820343293755896791401304952260588175951608067131130333223756994243427655980648512891823614851376639622391900828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_107 : Fills 8 6 6 5 6 12 13 :=
  @Fills.splitA 4 4 6 6 1 4 6 6 6 9 4 (box_105) (box_106)

private theorem box_108 : Fills 8 10 6 8 11 9 21 :=
  @Fills.splitB 8 4 6 6 3 5 5 6 9 8 13 (box_104) (box_107)

private theorem box_109 : Fills 8 10 10 14 17 15 15 :=
  @Fills.splitC 8 10 4 6 6 8 6 11 6 9 15 (box_102) (box_108)

private theorem box_110 : Fills 4 5 5 1 7 5 7 :=
  check_sound (decodeTree 8 63 8976818867498898461013372758241845792108372764437328530145405346399932142414889391995304675287159652884).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_111 : Fills 4 5 5 3 5 5 4 :=
  check_sound (decodeTree 8 63 1230677695037739311350801021924961240702542377514428344884427834197830674988290148058142026085566288244964438612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 8 5 5 4 4 10 11 :=
  @Fills.splitA 4 4 5 5 1 3 4 5 5 7 4 (box_110) (box_111)

private theorem box_113 : Fills 3 5 5 3 4 4 2 :=
  check_sound (decodeTree 8 63 27662067011534939520521172251642977913896564043286130991843625178601044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_114 : Fills 8 5 5 3 4 12 12 :=
  @Fills.splitA 3 5 5 5 3 0 4 4 8 2 10 (box_113) (box_31)

private theorem box_115 : Fills 8 5 10 7 8 22 8 :=
  @Fills.splitC 8 5 5 5 4 3 4 4 10 12 8 (box_112) (box_114)

private theorem box_116 : Fills 8 11 10 15 19 14 17 :=
  @Fills.splitB 8 5 6 10 7 8 8 11 14 8 9 (box_115) (box_108.swap23)

private theorem box_117 : Fills 8 21 10 29 36 0 32 :=
  @Fills.splitB 8 10 11 10 14 15 17 19 0 15 17 (box_109) (box_116)

private theorem box_118 : Fills 4 6 5 2 8 3 9 :=
  check_sound (decodeTree 8 63 2353219205201631238163890559433854224354278474949097244859496955819717058355701264155171988356405998815700059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_119 : Fills 8 6 5 4 6 10 13 :=
  @Fills.splitA 4 4 6 5 2 2 6 3 7 9 4 (box_118) (box_18.swap13)

private theorem box_120 : Fills 8 11 5 8 10 6 24 :=
  @Fills.splitB 8 5 6 5 4 4 4 6 6 11 13 (box_112) (box_119)

private theorem box_121 : Fills 4 5 6 2 7 8 5 :=
  check_sound (decodeTree 8 63 2952904336637182073270804249461652731045235722831284146956847939553446337267493067539692193675933180860620009646865902509772606641129564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_122 : Fills 8 5 6 4 5 14 11 :=
  @Fills.splitA 4 4 5 6 2 2 5 6 8 6 5 (box_70.swap23) (box_121)

private theorem box_123 : Fills 8 11 6 9 11 9 23 :=
  @Fills.splitB 8 5 6 6 4 5 5 6 9 11 12 (box_122) (box_107.swap23)

private theorem box_124 : Fills 8 11 11 17 21 15 15 :=
  @Fills.splitC 8 11 5 6 8 9 10 11 6 9 15 (box_120) (box_123)

private theorem box_125 : Fills 8 21 11 32 40 0 29 :=
  @Fills.splitB 8 10 11 11 15 17 19 21 0 14 15 (box_116.swap23) (box_124)

private theorem box_126 : Fills 8 21 21 61 76 0 0 :=
  @Fills.splitC 8 21 10 11 29 32 36 40 0 0 0 (box_117) (box_125)

private theorem box_127 : Fills 5 5 4 0 3 9 10 :=
  check_sound (decodeTree 8 63 8976852975156912387080023501973110054684475451659435058682660560785921207858242447698464014209466876948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_128 : Fills 5 5 5 5 4 3 5 :=
  check_sound (decodeTree 8 63 1228288433757722716817343936119801623303218182236044885681260343508869185589938716239372992199765538636078626324).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_129 : Fills 5 5 9 5 7 12 5 :=
  @Fills.splitC 5 5 4 5 0 5 3 4 9 3 5 (box_127) (box_128)

private theorem box_130 : Fills 10 5 9 10 2 24 10 :=
  @Fills.splitA 5 5 5 9 5 5 2 12 12 5 5 (box_129) (box_129)

private theorem box_131 : Fills 5 5 4 3 4 4 6 :=
  check_sound (decodeTree 8 63 17874474821127785342592825032575475551228055998256043272436840383463790477577931270104940646240949843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_132 : Fills 5 5 5 0 6 10 9 :=
  check_sound (decodeTree 8 63 42391832955694370713625159872767880487134864420230638006411349370680106334024131322711212601381695982835819998831694569948179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_133 : Fills 5 5 9 3 10 14 6 :=
  @Fills.splitC 5 5 4 5 3 0 4 6 4 10 6 (box_131) (box_132)

private theorem box_134 : Fills 10 5 9 6 7 28 12 :=
  @Fills.splitA 5 5 5 9 3 3 7 14 14 6 6 (box_133) (box_133)

private theorem box_135 : Fills 10 10 9 16 9 18 22 :=
  @Fills.splitB 10 5 5 9 10 6 2 7 18 10 12 (box_130) (box_134)

private theorem box_136 : Fills 5 6 5 4 8 4 6 :=
  check_sound (decodeTree 8 63 3728699890857506901162659658034371731628124825703691488441701946462753789336793418297153391334822587159339409143728396885315758702725203903450909467191137128466233499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_137 : Fills 5 6 9 6 12 11 4 :=
  @Fills.splitC 5 6 4 5 2 4 4 8 7 4 4 (box_18) (box_136)

private theorem box_138 : Fills 10 6 9 12 6 22 8 :=
  @Fills.splitA 5 5 6 9 6 6 6 11 11 4 4 (box_137) (box_137)

private theorem box_139 : Fills 10 11 9 18 13 16 20 :=
  @Fills.splitB 10 5 6 9 6 12 7 6 16 12 8 (box_134) (box_138)

private theorem box_140 : Fills 10 21 9 34 22 0 42 :=
  @Fills.splitB 10 10 11 9 16 18 9 13 0 22 20 (box_135) (box_139)

private theorem box_141 : Fills 5 4 6 2 6 10 4 :=
  check_sound (decodeTree 8 63 9099339083618581755691973394052012408667857398485501655504174365729173588365442987609566617677641373276).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_142 : Fills 10 4 6 4 4 17 10 :=
  @Fills.splitA 5 5 4 6 2 2 4 7 10 6 4 (box_70.swap12.swap13) (box_141)

private theorem box_143 : Fills 5 6 3 2 6 2 8 :=
  check_sound (decodeTree 8 63 515226891980923019998185961524082529194849032861164265301860723620965114641744651035952731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_144 : Fills 5 6 3 1 3 6 9 :=
  check_sound (decodeTree 8 63 498315498741786039776707305425167513504817459016650258066156625038585325241855308801043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_145 : Fills 5 6 6 3 9 8 7 :=
  @Fills.splitC 5 6 3 3 2 1 6 3 2 6 7 (box_143) (box_144)

private theorem box_146 : Fills 10 6 6 6 6 15 15 :=
  @Fills.splitA 5 5 6 6 3 3 6 8 7 7 8 (box_145) (box_145.swap23)

private theorem box_147 : Fills 10 10 6 10 10 11 25 :=
  @Fills.splitB 10 4 6 6 4 6 4 6 11 10 15 (box_142) (box_146)

private theorem box_148 : Fills 10 10 12 20 20 22 15 :=
  @Fills.splitC 10 10 6 6 10 10 10 10 11 11 15 (box_147) (box_147)

private theorem box_149 : Fills 10 5 6 4 5 18 14 :=
  @Fills.splitA 5 5 5 6 2 2 5 9 9 7 7 (box_5.swap13) (box_5.swap13)

private theorem box_150 : Fills 5 6 6 1 9 8 12 :=
  check_sound (decodeTree 8 63 3728699890857506901187591084112038945100664869404962028394766305387227740404835021376562303940164741097054717806495283582140246487259667449768522881973231278405576220).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_151 : Fills 5 6 6 4 6 9 6 :=
  check_sound (decodeTree 8 63 3728699890857506901162659658034371731628124836052549613114781537508075556455861293956298697151068585609994854254178492772738374338365907340388493139512814542993092764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_152 : Fills 10 6 6 5 5 17 18 :=
  @Fills.splitA 5 5 6 6 1 4 5 8 9 12 6 (box_150) (box_151)

private theorem box_153 : Fills 10 11 6 9 10 13 32 :=
  @Fills.splitB 10 5 6 6 4 5 5 5 13 14 18 (box_149) (box_152)

private theorem box_154 : Fills 10 5 6 6 5 14 11 :=
  @Fills.splitA 5 5 5 6 2 4 5 7 7 7 4 (box_5.swap13.swap12) (box_82)

private theorem box_155 : Fills 4 6 2 1 1 3 8 :=
  check_sound (decodeTree 8 63 801519177433206595624008715317799108769101134976088891419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_156 : Fills 4 6 4 3 6 2 6 :=
  check_sound (decodeTree 8 63 84407333234738076337119377580245588438415978408910984712121658096221990011893059661284681936315728271186644185166704682067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_157 : Fills 4 6 6 4 7 5 5 :=
  @Fills.splitC 4 6 2 4 1 3 1 6 3 2 5 (box_155) (box_156)

private theorem box_158 : Fills 6 6 2 0 3 4 15 :=
  check_sound (decodeTree 8 63 402536009235104852794664933022083332637767857652492518908955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_159 : Fills 6 6 4 3 5 4 12 :=
  check_sound (decodeTree 8 63 27391836932604200437821518012654882964484813837091975906048072119526629158424330601438912233736026286159666829559966012311578944656474066105751059213144659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_160 : Fills 6 6 6 3 8 8 12 :=
  @Fills.splitC 6 6 2 4 0 3 3 5 4 4 12 (box_158) (box_159)

private theorem box_161 : Fills 10 6 6 7 4 13 17 :=
  @Fills.splitA 4 6 6 6 4 3 4 5 8 5 12 (box_157) (box_160)

private theorem box_162 : Fills 10 11 6 13 9 7 28 :=
  @Fills.splitB 10 5 6 6 6 7 5 4 7 11 17 (box_154) (box_161)

private theorem box_163 : Fills 10 11 12 22 19 20 19 :=
  @Fills.splitC 10 11 6 6 9 13 10 9 13 7 19 (box_153) (box_162)

private theorem box_164 : Fills 10 21 12 42 39 0 34 :=
  @Fills.splitB 10 10 11 12 20 22 20 19 0 15 19 (box_148) (box_163)

private theorem box_165 : Fills 10 21 21 76 61 0 0 :=
  @Fills.splitC 10 21 9 12 34 42 22 39 0 0 0 (box_140) (box_164)

private theorem box_166 : Fills 18 21 21 137 0 0 0 :=
  @Fills.splitA 8 10 21 21 61 76 0 0 0 0 0 (box_126) (box_165)

private theorem box_167 : Fills 4 5 5 3 1 5 7 :=
  check_sound (decodeTree 8 63 625304164349134665424533846790318563218018867123969879131381980759253488395644225763192237060207108285391046295572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_168 : Fills 5 5 5 0 4 10 11 :=
  check_sound (decodeTree 8 63 173715594377502497755174453425932449294068281437966382215353785264085898400460404877257411278985145124885511161027455951359853587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_169 : Fills 9 5 5 3 1 15 18 :=
  @Fills.splitA 4 5 5 5 3 0 1 5 10 7 11 (box_167) (box_168)

private theorem box_170 : Fills 5 6 5 2 8 7 8 :=
  check_sound (decodeTree 8 63 789582914494955518523431610747665721323031122512957042030556217250484383430709848458752407325587759908355016092196835667945739928163467062298715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_171 : Fills 9 6 5 4 6 14 12 :=
  @Fills.splitA 4 5 6 5 2 2 6 7 7 4 8 (box_18.swap13) (box_170)

private theorem box_172 : Fills 9 11 5 7 7 11 30 :=
  @Fills.splitB 9 5 6 5 3 4 1 6 11 18 12 (box_169) (box_171)

private theorem box_173 : Fills 5 5 6 3 7 9 5 :=
  check_sound (decodeTree 8 63 215048773677094896865766267884439994371091734175389887843184699295813572891019453616070936506875350514066261124864816091327044121166986379464100384627865756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_174 : Fills 9 5 6 5 5 13 12 :=
  @Fills.splitA 4 5 5 6 2 3 5 4 9 7 5 (box_18.swap12.swap13) (box_173)

private theorem box_175 : Fills 4 6 6 3 9 5 6 :=
  check_sound (decodeTree 8 63 1882352714575942897919223996955502206920749985712737372043429104974432207415306777362219642735814818980101013577463455060929553284995221823189856013922706515058071636).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_176 : Fills 9 6 6 6 6 12 14 :=
  @Fills.splitA 4 5 6 6 3 3 6 5 7 6 8 (box_175) (box_145.swap23)

private theorem box_177 : Fills 9 11 6 11 11 7 26 :=
  @Fills.splitB 9 5 6 6 5 6 5 6 7 12 14 (box_174) (box_176)

private theorem box_178 : Fills 9 11 11 18 18 18 19 :=
  @Fills.splitC 9 11 5 6 7 11 7 11 11 7 19 (box_172) (box_177)

private theorem box_179 : Fills 18 11 11 36 0 37 37 :=
  @Fills.splitA 9 9 11 11 18 18 0 18 19 19 18 (box_178) (box_178.swap23)

private theorem box_180 : Fills 9 11 5 8 8 9 28 :=
  @Fills.splitB 9 5 6 5 4 4 3 5 9 13 15 (box_58) (box_71)

private theorem box_181 : Fills 9 6 6 6 6 13 13 :=
  @Fills.splitA 4 5 6 6 3 3 6 6 7 5 8 (box_175.swap23) (box_145.swap23)

private theorem box_182 : Fills 9 11 6 10 11 9 26 :=
  @Fills.splitB 9 5 6 6 4 6 5 6 9 13 13 (box_71.swap23) (box_181)

private theorem box_183 : Fills 9 11 11 18 19 18 18 :=
  @Fills.splitC 9 11 5 6 8 10 8 11 9 9 18 (box_180) (box_182)

private theorem box_184 : Fills 4 5 5 2 6 6 6 :=
  check_sound (decodeTree 8 63 662995184710280435977876430470170672685509538924885325419217206452244042986530064372934874989583895453881100046380349105236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_185 : Fills 9 5 5 4 4 13 13 :=
  @Fills.splitA 4 5 5 5 2 2 4 6 7 6 7 (box_184) (box_41)

private theorem box_186 : Fills 4 6 5 2 7 4 9 :=
  check_sound (decodeTree 8 63 5811711098261510990001807948537411834856872067323521361557049466509521340007524839377267849996730532601575108216070706926103502145627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_187 : Fills 5 6 5 3 6 8 6 :=
  check_sound (decodeTree 8 63 2952904358663496203986383924316580208725759821957047272846119943667687533306896286086673215501006629075052069492206176734433470000538707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_188 : Fills 9 6 5 5 4 12 15 :=
  @Fills.splitA 4 5 6 5 2 3 4 4 8 9 6 (box_186) (box_187)

private theorem box_189 : Fills 9 11 5 9 8 8 28 :=
  @Fills.splitB 9 5 6 5 4 5 4 4 8 13 15 (box_185) (box_188)

private theorem box_190 : Fills 4 5 6 2 8 7 5 :=
  check_sound (decodeTree 8 63 5800598757507230261094883117069456017851888655597217874247450713756331179136758542460163874985958518029752764260046889299895963469404).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_191 : Fills 5 5 6 3 7 8 6 :=
  check_sound (decodeTree 8 63 54259724723779935087623386047978572327090017889638458116204508337385333413007919989122187587583058960442896281423341783783888593798848040511634765200865436).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_192 : Fills 9 5 6 5 5 15 11 :=
  @Fills.splitA 4 5 5 6 2 3 5 7 8 5 6 (box_190) (box_191)

private theorem box_193 : Fills 4 6 6 2 8 7 7 :=
  check_sound (decodeTree 8 63 14781638212051222572152949490533923347232184811177936972801742231416368243247338041380887519276078337965687337472201062995766061011212999934156806003606319444337203284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_194 : Fills 5 6 3 2 4 3 10 :=
  check_sound (decodeTree 8 63 260107842348628501700617152361101617118262370722144138315470158920198804418467725564269659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_195 : Fills 5 6 3 1 3 5 11 :=
  check_sound (decodeTree 8 63 1900930007446865860179901007174637154766692899902262494638522147045724812716099099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_196 : Fills 5 6 6 3 7 8 9 :=
  @Fills.splitC 5 6 3 3 2 1 4 3 3 5 9 (box_194) (box_195)

private theorem box_197 : Fills 9 6 6 5 5 15 16 :=
  @Fills.splitA 4 5 6 6 2 3 5 7 8 7 9 (box_193) (box_196)

private theorem box_198 : Fills 9 11 6 10 10 10 27 :=
  @Fills.splitB 9 5 6 6 5 5 5 5 10 11 16 (box_192) (box_197)

private theorem box_199 : Fills 9 11 11 19 18 18 18 :=
  @Fills.splitC 9 11 5 6 9 10 8 10 8 10 18 (box_189) (box_198)

private theorem box_200 : Fills 18 11 11 37 0 36 36 :=
  @Fills.splitA 9 9 11 11 18 19 0 18 18 18 18 (box_183) (box_199)

private theorem box_201 : Fills 18 22 11 73 0 0 73 :=
  @Fills.splitB 18 11 11 11 36 37 0 0 0 37 36 (box_179) (box_200)

private theorem box_202 : Fills 18 22 22 146 0 0 0 :=
  @Fills.splitC 18 22 11 11 73 73 0 0 0 0 0 (box_201) (box_201)

private theorem box_203 : Fills 5 5 6 3 6 10 5 :=
  check_sound (decodeTree 8 63 3129371524513333815641326769901788711592842216128918340010345845014869306629690306960706024356119461745963523218277820346822162411309217654359708).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_204 : Fills 9 5 6 5 4 16 11 :=
  @Fills.splitA 4 5 5 6 2 3 4 6 10 6 5 (box_70.swap23) (box_203)

private theorem box_205 : Fills 9 11 6 10 9 11 26 :=
  @Fills.splitB 9 5 6 6 5 5 4 5 11 11 15 (box_204) (box_197.swap23)

private theorem box_206 : Fills 9 11 11 18 17 20 18 :=
  @Fills.splitC 9 11 5 6 8 10 8 9 9 11 18 (box_180) (box_205)

private theorem box_207 : Fills 4 6 5 2 6 6 7 :=
  check_sound (decodeTree 8 63 22126949799690936944930998624126531013443925322502411960094401735189634750931023748048380761338049642778587017886709800933937755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_208 : Fills 5 6 5 2 6 7 10 :=
  check_sound (decodeTree 8 63 789582914494955518528711045575121719279468917889248499392613024225602492415678466194363540785283738258160214399234978796674468446245586467444315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_209 : Fills 9 6 5 4 4 13 17 :=
  @Fills.splitA 4 5 6 5 2 2 4 6 7 7 10 (box_207) (box_208)

private theorem box_210 : Fills 9 11 5 8 7 9 30 :=
  @Fills.splitB 9 5 6 5 4 4 3 4 9 13 17 (box_58) (box_209)

private theorem box_211 : Fills 4 6 6 2 9 6 8 :=
  check_sound (decodeTree 8 63 7180793453747228640198711574116805815291881520696244876304335751717421315168080050367120644593648563796272411050247735405270524432828387897943343588111786293340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_212 : Fills 5 6 6 3 8 8 8 :=
  check_sound (decodeTree 8 63 54259724723779172944888573954870135200863263956731172941503631696965056580583207871045735857590750189626458685039252429339059607537637451935406554488882844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_213 : Fills 9 6 6 5 6 14 16 :=
  @Fills.splitA 4 5 6 6 2 3 6 6 8 8 8 (box_211) (box_212)

private theorem box_214 : Fills 9 11 6 9 11 10 29 :=
  @Fills.splitB 9 5 6 6 4 5 5 6 10 13 16 (box_71.swap23) (box_213)

private theorem box_215 : Fills 9 11 11 17 18 19 21 :=
  @Fills.splitC 9 11 5 6 8 9 7 11 9 10 21 (box_210) (box_214)

private theorem box_216 : Fills 18 11 11 35 0 39 39 :=
  @Fills.splitA 9 9 11 11 18 17 0 20 19 18 21 (box_206) (box_215)

private theorem box_217 : Fills 4 6 3 1 4 4 7 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378368625751151668202790446789370899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_218 : Fills 4 6 6 2 8 8 6 :=
  @Fills.splitC 4 6 3 3 1 1 4 4 4 4 6 (box_217) (box_217)

private theorem box_219 : Fills 9 6 6 5 5 17 14 :=
  @Fills.splitA 4 5 6 6 2 3 5 8 9 6 8 (box_218) (box_196.swap23)

private theorem box_220 : Fills 9 6 11 10 10 28 9 :=
  @Fills.splitC 9 6 5 6 5 5 5 5 11 17 9 (box_77.swap23) (box_219)

private theorem box_221 : Fills 9 6 11 10 9 28 10 :=
  @Fills.splitC 9 6 5 6 5 5 4 5 12 16 10 (box_188) (box_197.swap23)

private theorem box_222 : Fills 9 12 11 20 19 18 19 :=
  @Fills.splitB 9 6 6 11 10 10 10 9 18 9 10 (box_220) (box_221)

private theorem box_223 : Fills 4 6 5 2 8 2 10 :=
  check_sound (decodeTree 8 63 260107844186874859644177837686420868574854038049838134277069379925986994811697114643060827).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_224 : Fills 5 6 5 3 7 8 5 :=
  check_sound (decodeTree 8 63 215101248512721863374729969510120977955193798436657141243134537080405631735081878159781584375372940250992870159968208424516092827920818196118616019386901587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_225 : Fills 9 6 5 5 5 10 15 :=
  @Fills.splitA 4 5 6 5 2 3 5 2 8 10 5 (box_223) (box_224)

private theorem box_226 : Fills 9 6 11 10 10 26 10 :=
  @Fills.splitC 9 6 5 6 5 5 5 5 10 16 10 (box_225) (box_197.swap23)

private theorem box_227 : Fills 9 6 5 4 5 12 17 :=
  @Fills.splitA 4 5 6 5 2 2 5 5 7 8 9 (box_121.swap23) (box_5.swap12.swap13)

private theorem box_228 : Fills 9 6 11 9 10 27 12 :=
  @Fills.splitC 9 6 5 6 4 5 5 5 12 15 12 (box_227) (box_197)

private theorem box_229 : Fills 9 12 11 19 20 17 22 :=
  @Fills.splitB 9 6 6 11 10 9 10 10 17 10 12 (box_226) (box_228)

private theorem box_230 : Fills 18 12 11 39 0 35 41 :=
  @Fills.splitA 9 9 12 11 20 19 0 18 17 19 22 (box_222) (box_229)

private theorem box_231 : Fills 18 23 11 74 0 0 80 :=
  @Fills.splitB 18 11 12 11 35 39 0 0 0 39 41 (box_216) (box_230)

private theorem box_232 : Fills 9 11 6 12 10 6 25 :=
  @Fills.splitB 9 5 6 6 6 6 4 6 6 11 14 (box_137.swap12.swap13) (box_176)

private theorem box_233 : Fills 4 5 6 2 6 8 5 :=
  check_sound (decodeTree 8 63 42970413584221126413770314676536548810621544876358299326338584712002853103478765233007471338605391686522324322808521212675676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_234 : Fills 9 5 6 4 4 18 12 :=
  @Fills.splitA 4 5 5 6 2 2 4 8 10 5 7 (box_233) (box_208.swap23)

private theorem box_235 : Fills 4 6 6 1 7 8 9 :=
  check_sound (decodeTree 8 63 398614111360625133195852406730244786318495313939614580437728776078076395108169327678535383594638828007332886502611127362483598041859752070862364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_236 : Fills 5 6 3 1 0 8 10 :=
  check_sound (decodeTree 8 63 29722495288046664056182822916637473316905762340542972155089326425879287775715355).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_237 : Fills 5 6 3 1 6 3 10 :=
  check_sound (decodeTree 8 63 515226891980923019998185961524082529194849041421906394707711969439561176466702021805303323).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_238 : Fills 5 6 6 2 6 11 9 :=
  @Fills.splitC 5 6 3 3 1 1 0 6 8 3 9 (box_236) (box_237)

private theorem box_239 : Fills 9 6 6 3 5 19 18 :=
  @Fills.splitA 4 5 6 6 1 2 5 8 11 9 9 (box_235) (box_238)

private theorem box_240 : Fills 9 11 6 7 9 15 30 :=
  @Fills.splitB 9 5 6 6 4 3 4 5 15 12 18 (box_234) (box_239)

private theorem box_241 : Fills 9 11 12 19 19 21 18 :=
  @Fills.splitC 9 11 6 6 12 7 10 9 6 15 18 (box_232) (box_240)

private theorem box_242 : Fills 18 11 12 38 0 42 36 :=
  @Fills.splitA 9 9 11 12 19 19 0 21 21 18 18 (box_241) (box_241)

private theorem box_243 : Fills 4 6 3 0 3 4 12 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400880422605406901638124880403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_244 : Fills 4 6 6 0 6 8 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 3 4 4 12 (box_243) (box_243)

private theorem box_245 : Fills 5 6 6 3 3 11 9 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708985809482628099354614424982420097716762579038976111408979037936262231159070876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_246 : Fills 9 6 6 3 3 19 21 :=
  @Fills.splitA 4 5 6 6 0 3 3 8 11 12 9 (box_244) (box_245)

private theorem box_247 : Fills 4 6 6 3 9 7 4 :=
  check_sound (decodeTree 8 63 1882352714575942897919223996955502206920749985712461481043010991285065131518357404968133241983323022660969394674135325324265239382301329135474510486861845019596010580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_248 : Fills 5 6 6 3 9 9 6 :=
  check_sound (decodeTree 8 63 54259724723779172944888573954875351345932367218011489417015505576405131587509198254604076105842412459807320540630456385718826958908674550582300143080298140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_249 : Fills 9 6 6 6 6 16 10 :=
  @Fills.splitA 4 5 6 6 3 3 6 7 9 4 6 (box_247) (box_248)

private theorem box_250 : Fills 9 12 6 9 9 13 31 :=
  @Fills.splitB 9 6 6 6 3 6 3 6 13 21 10 (box_246) (box_249)

private theorem box_251 : Fills 9 12 6 12 12 6 28 :=
  @Fills.splitB 9 6 6 6 6 6 6 6 6 14 14 (box_176) (box_176)

private theorem box_252 : Fills 9 12 12 21 21 19 19 :=
  @Fills.splitC 9 12 6 6 9 12 9 12 13 6 19 (box_250) (box_251)

private theorem box_253 : Fills 18 12 12 42 0 38 38 :=
  @Fills.splitA 9 9 12 12 21 21 0 19 19 19 19 (box_252) (box_252)

private theorem box_254 : Fills 18 23 12 80 0 0 74 :=
  @Fills.splitB 18 11 12 12 38 42 0 0 0 36 38 (box_242) (box_253)

private theorem box_255 : Fills 18 23 23 154 0 0 0 :=
  @Fills.splitC 18 23 11 12 74 80 0 0 0 0 0 (box_231) (box_254)

private theorem box_256 : Fills 4 6 6 2 5 8 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263344150859769168183342783337992918649013302256067134498031181027430298244993628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_257 : Fills 8 6 6 4 3 16 16 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 8 8 8 (box_256) (box_256)

private theorem box_258 : Fills 8 6 6 4 6 16 12 :=
  @Fills.splitA 4 4 6 6 2 2 6 8 8 6 6 (box_218) (box_218)

private theorem box_259 : Fills 8 12 6 8 9 12 28 :=
  @Fills.splitB 8 6 6 6 4 4 3 6 12 16 12 (box_257) (box_258)

private theorem box_260 : Fills 8 12 6 10 12 7 26 :=
  @Fills.splitB 8 6 6 6 5 5 6 6 7 13 13 (box_107) (box_107)

private theorem box_261 : Fills 8 12 12 18 21 19 18 :=
  @Fills.splitC 8 12 6 6 8 10 9 12 12 7 18 (box_259) (box_260)

private theorem box_262 : Fills 5 6 3 0 3 7 11 :=
  check_sound (decodeTree 8 63 29722396079380823543138934378611196200739576908618771493620143770998455239725066).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_263 : Fills 5 6 6 1 9 10 10 :=
  @Fills.splitC 5 6 3 3 0 1 3 6 7 3 10 (box_262) (box_237)

private theorem box_264 : Fills 10 6 6 5 5 19 16 :=
  @Fills.splitA 5 5 6 6 1 4 5 10 9 10 6 (box_263) (box_151)

private theorem box_265 : Fills 6 6 6 3 4 11 13 :=
  check_sound (decodeTree 16 63 328839129619180300230037177356051364695271685562890500169749374524487540539413869863130125478968590279988944689496248977267686106851824199148209620254689058166476818592399956666171775935621479006185886072382260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_266 : Fills 10 6 6 5 2 19 21 :=
  @Fills.splitA 4 6 6 6 2 3 2 8 11 8 13 (box_256) (box_265)

private theorem box_267 : Fills 10 12 6 10 7 14 37 :=
  @Fills.splitB 10 6 6 6 5 5 5 2 14 16 21 (box_264) (box_266)

private theorem box_268 : Fills 10 6 6 6 6 14 16 :=
  @Fills.splitA 5 5 6 6 3 3 6 7 7 8 8 (box_145.swap23) (box_145.swap23)

private theorem box_269 : Fills 5 6 6 4 6 7 8 :=
  check_sound (decodeTree 8 63 789582914494955518528711045575119614976140793066852949506864994387694335910710348587465472191192017760887463622806959737998458323617892451344540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_270 : Fills 10 6 6 5 5 15 20 :=
  @Fills.splitA 5 5 6 6 1 4 5 8 7 12 8 (box_150) (box_269)

private theorem box_271 : Fills 10 12 6 11 11 9 36 :=
  @Fills.splitB 10 6 6 6 6 5 6 5 9 16 20 (box_268) (box_270)

private theorem box_272 : Fills 10 12 12 21 18 23 26 :=
  @Fills.splitC 10 12 6 6 10 11 7 11 14 9 26 (box_267) (box_271)

private theorem box_273 : Fills 18 12 12 39 0 42 44 :=
  @Fills.splitA 8 10 12 12 18 21 0 19 23 18 26 (box_261) (box_272)

private theorem box_274 : Fills 9 6 6 6 6 15 11 :=
  @Fills.splitA 4 5 6 6 3 3 6 7 8 4 7 (box_247) (box_145)

private theorem box_275 : Fills 9 12 6 9 11 12 30 :=
  @Fills.splitB 9 6 6 6 3 6 5 6 12 19 11 (box_239.swap23) (box_274)

private theorem box_276 : Fills 9 6 6 6 4 14 15 :=
  @Fills.splitA 4 5 6 6 2 4 4 6 8 8 7 (box_218.swap23) (box_269.swap23)

private theorem box_277 : Fills 9 12 6 12 10 8 27 :=
  @Fills.splitB 9 6 6 6 6 6 4 6 8 15 12 (box_276) (box_176.swap23)

private theorem box_278 : Fills 9 12 12 21 21 20 18 :=
  @Fills.splitC 9 12 6 6 9 12 11 10 12 8 18 (box_275) (box_277)

private theorem box_279 : Fills 18 12 12 42 0 39 37 :=
  @Fills.splitA 9 9 12 12 21 21 0 20 19 18 19 (box_278) (box_252)

private theorem box_280 : Fills 18 24 12 81 0 0 81 :=
  @Fills.splitB 18 12 12 12 39 42 0 0 0 44 37 (box_273) (box_279)

private theorem box_281 : Fills 18 24 24 162 0 0 0 :=
  @Fills.splitC 18 24 12 12 81 81 0 0 0 0 0 (box_280) (box_280)

private theorem box_282 : Fills 10 12 6 10 10 12 36 :=
  @Fills.splitB 10 6 6 6 5 5 5 5 12 18 18 (box_152) (box_152)

private theorem box_283 : Fills 4 6 4 2 5 4 7 :=
  check_sound (decodeTree 8 63 1228292457877155155595301807036155614030046910072847196332801917299530541237232209300629269912861445621832893531).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_284 : Fills 4 6 6 3 6 7 6 :=
  @Fills.splitC 4 6 2 4 1 2 1 5 3 4 6 (box_155) (box_283)

private theorem box_285 : Fills 6 6 2 0 2 5 15 :=
  check_sound (decodeTree 8 63 29729633084958164439963815391379873492523051087853520982509232328048001610760723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_286 : Fills 6 6 6 3 6 10 12 :=
  @Fills.splitC 6 6 2 4 0 3 2 4 5 5 12 (box_285) (box_159.swap12)

private theorem box_287 : Fills 10 6 6 6 3 17 18 :=
  @Fills.splitA 4 6 6 6 3 3 3 7 10 6 12 (box_284) (box_286)

private theorem box_288 : Fills 10 12 6 11 8 12 35 :=
  @Fills.splitB 10 6 6 6 6 5 3 5 12 18 17 (box_287) (box_152.swap23)

private theorem box_289 : Fills 10 12 12 21 18 24 25 :=
  @Fills.splitC 10 12 6 6 10 11 10 8 12 12 25 (box_282) (box_288)

private theorem box_290 : Fills 18 12 12 39 0 43 43 :=
  @Fills.splitA 8 10 12 12 18 21 0 19 24 18 25 (box_261) (box_289)

private theorem box_291 : Fills 9 6 12 10 10 32 10 :=
  @Fills.splitC 9 6 6 6 5 5 5 5 16 16 10 (box_197.swap23) (box_197.swap23)

private theorem box_292 : Fills 4 3 6 1 4 9 3 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423762926698595053650702398145490171020828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_293 : Fills 4 4 6 2 5 8 4 :=
  check_sound (decodeTree 8 63 662995185316292493255171982768239055519605140256805055198865231551804211760429423982718505485881226826275001473687691576412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_294 : Fills 4 7 6 3 9 7 7 :=
  @Fills.splitB 4 3 4 6 1 2 4 5 7 3 4 (box_292) (box_293)

private theorem box_295 : Fills 5 3 6 1 4 10 5 :=
  check_sound (decodeTree 8 63 260107842348628501700617152361101617118262380710052282482278407924738401606278213406385180).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_296 : Fills 5 4 6 2 5 9 6 :=
  check_sound (decodeTree 8 63 84571211411573741691828340012140727306953343001120777908368150809672514199490027896412154710001543203649027961074727081052).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_297 : Fills 5 7 6 3 9 8 11 :=
  @Fills.splitB 5 3 4 6 1 2 4 5 8 5 6 (box_295) (box_296)

private theorem box_298 : Fills 9 7 6 6 6 15 18 :=
  @Fills.splitA 4 5 7 6 3 3 6 7 8 7 11 (box_294) (box_297)

private theorem box_299 : Fills 4 4 6 2 4 8 4 :=
  check_sound (decodeTree 8 63 662995185316292492681797328770721177616899916431283319999723984259733930826032214135987786463760024808770363196156269937756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_300 : Fills 4 7 6 3 8 7 7 :=
  @Fills.splitB 4 3 4 6 1 2 4 4 7 3 4 (box_292) (box_299)

private theorem box_301 : Fills 5 7 6 3 8 8 11 :=
  @Fills.splitB 5 3 4 6 0 3 3 5 8 7 4 (box_262.swap23) (box_2.swap13.swap12)

private theorem box_302 : Fills 9 7 6 6 5 15 18 :=
  @Fills.splitA 4 5 7 6 3 3 5 7 8 7 11 (box_300) (box_301)

private theorem box_303 : Fills 9 7 12 12 11 30 12 :=
  @Fills.splitC 9 7 6 6 6 6 6 5 15 15 12 (box_298) (box_302)

private theorem box_304 : Fills 9 13 12 22 21 20 22 :=
  @Fills.splitB 9 6 7 12 10 12 10 11 20 10 12 (box_291) (box_303)

private theorem box_305 : Fills 4 6 6 3 6 8 5 :=
  check_sound (decodeTree 8 63 14785286695591230505392628757986246901290217135109537579959363950006233112487382922028694630308221972297886086889538690336543395951584023614867564317326882563469198492).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_306 : Fills 5 6 6 1 8 10 11 :=
  check_sound (decodeTree 8 63 945376663491955152366648843442159815131638920572375187465405518234580618986956741771536658447670980867664436004057676715090514722377702073658299865065882231579001870876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_307 : Fills 9 6 6 4 5 18 16 :=
  @Fills.splitA 4 5 6 6 3 1 5 8 10 5 11 (box_305) (box_306)

private theorem box_308 : Fills 9 6 12 10 11 30 10 :=
  @Fills.splitC 9 6 6 6 4 6 5 6 18 12 10 (box_307) (box_176)

private theorem box_309 : Fills 3 7 5 2 7 4 6 :=
  check_sound (decodeTree 8 63 17908650870427925487850400092063779684254837653078814787735554572825892129849923461589623211574309979).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_310 : Fills 6 7 5 3 6 8 14 :=
  @Fills.splitB 6 3 4 5 1 2 3 3 8 6 8 (box_237.swap13.swap12) (box_4)

private theorem box_311 : Fills 9 7 5 5 4 12 20 :=
  @Fills.splitA 3 6 7 5 2 3 4 4 8 6 14 (box_309) (box_310)

private theorem box_312 : Fills 4 7 3 3 4 2 6 :=
  check_sound (decodeTree 8 63 29729732321230981705622632140213476066245082857946904745560790016580009295689243).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_313 : Fills 4 7 4 2 4 6 7 :=
  check_sound (decodeTree 8 63 398605152357339491711725087051751193682518399567821347485886365505650320412609617617079572946073106484911051858402762362709685550632053508817947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_314 : Fills 4 7 7 5 8 8 4 :=
  @Fills.splitC 4 7 3 4 3 2 4 4 2 6 4 (box_312) (box_313)

private theorem box_315 : Fills 5 7 3 0 3 6 16 :=
  check_sound (decodeTree 16 63 11093399683012235055806619226995498247330124068518827100396146287706993583493476067788416072202101807643397708481668099457245839411).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_316 : Fills 5 3 4 0 4 4 7 :=
  check_sound (decodeTree 8 63 432412479309081648302069582851517516730973822254974062178163208372242).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_317 : Fills 5 4 4 1 5 3 8 :=
  check_sound (decodeTree 8 63 17908650609878167337251580806964284542886679182637003457603074471140113680403710489048760487378567698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_318 : Fills 5 7 4 1 9 3 15 :=
  @Fills.splitB 5 3 4 4 0 1 4 5 3 7 8 (box_316) (box_317)

private theorem box_319 : Fills 5 7 7 1 12 9 15 :=
  @Fills.splitC 5 7 3 4 0 1 3 9 6 3 15 (box_315) (box_318)

private theorem box_320 : Fills 9 7 7 6 7 17 19 :=
  @Fills.splitA 4 5 7 7 5 1 7 8 9 4 15 (box_314) (box_319)

private theorem box_321 : Fills 9 7 12 11 11 29 14 :=
  @Fills.splitC 9 7 5 7 5 6 4 7 12 17 14 (box_311) (box_320)

private theorem box_322 : Fills 9 13 12 21 22 19 24 :=
  @Fills.splitB 9 6 7 12 10 11 11 11 19 10 14 (box_308) (box_321)

private theorem box_323 : Fills 18 13 12 43 0 39 46 :=
  @Fills.splitA 9 9 13 12 22 21 0 20 19 22 24 (box_304) (box_322)

private theorem box_324 : Fills 18 25 12 82 0 0 89 :=
  @Fills.splitB 18 12 13 12 39 43 0 0 0 43 46 (box_290) (box_323)

private theorem box_325 : Fills 9 13 6 11 10 10 33 :=
  @Fills.splitB 9 6 7 6 5 6 5 5 10 15 18 (box_197.swap23) (box_302)

private theorem box_326 : Fills 4 6 4 2 5 5 6 :=
  check_sound (decodeTree 8 63 4685686360682999729890203541166649871065475018971720002327759555040381781660150669655997264908800223761435).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_327 : Fills 4 6 7 3 9 9 5 :=
  @Fills.splitC 4 6 3 4 1 2 4 5 4 5 5 (box_217) (box_326)

private theorem box_328 : Fills 5 6 7 3 9 9 9 :=
  @Fills.splitC 5 6 3 4 1 2 3 6 5 4 9 (box_195) (box_141.swap23)

private theorem box_329 : Fills 9 6 7 6 6 18 14 :=
  @Fills.splitA 4 5 6 7 3 3 6 9 9 5 9 (box_327) (box_328)

private theorem box_330 : Fills 5 7 3 0 5 5 15 :=
  check_sound (decodeTree 8 63 498317574123556794291979320044412624429761815148621613742053576347651706304235894822427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_331 : Fills 5 7 4 1 7 5 14 :=
  check_sound (decodeTree 16 63 286475284733697338702759986821081178556074982849852366654661935047478535275112575252332249869427760456508948579123774727037900752040996404409707786906677063557476385921040844779127869001965619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_332 : Fills 5 7 7 1 12 10 14 :=
  @Fills.splitC 5 7 3 4 0 1 5 7 5 5 14 (box_330) (box_331)

private theorem box_333 : Fills 9 7 7 6 7 18 18 :=
  @Fills.splitA 4 5 7 7 5 1 7 8 10 4 14 (box_314) (box_332)

private theorem box_334 : Fills 9 13 7 12 13 12 32 :=
  @Fills.splitB 9 6 7 7 6 6 6 7 12 14 18 (box_329) (box_333)

private theorem box_335 : Fills 9 13 13 23 23 22 21 :=
  @Fills.splitC 9 13 6 7 11 12 10 13 10 12 21 (box_325) (box_334)

private theorem box_336 : Fills 18 13 13 46 0 43 43 :=
  @Fills.splitA 9 9 13 13 23 23 0 22 21 21 22 (box_335) (box_335.swap23)

private theorem box_337 : Fills 18 25 13 89 0 0 82 :=
  @Fills.splitB 18 12 13 13 43 46 0 0 0 39 43 (box_323.swap23) (box_336)

private theorem box_338 : Fills 18 25 25 171 0 0 0 :=
  @Fills.splitC 18 25 12 13 82 89 0 0 0 0 0 (box_324) (box_337)

private theorem box_339 : Fills 5 6 4 2 4 5 11 :=
  check_sound (decodeTree 16 63 14745655669703173253937309135751647601761301843664651961936037569945451883088461457359069874256438462625654518580814303686825404079706260227729296139228537544484847923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_340 : Fills 9 6 4 4 2 9 19 :=
  @Fills.splitA 4 5 6 4 2 2 2 4 5 8 11 (box_299.swap23) (box_339)

private theorem box_341 : Fills 4 6 5 0 7 7 10 :=
  check_sound (decodeTree 8 63 3130906241441608825562556302737472854228834377613382837947027205964005923457463265482449139446539494586670532038519653674455046891007855072782355).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_342 : Fills 5 6 5 2 5 7 11 :=
  check_sound (decodeTree 8 63 11489943637497425057935630983776670753715282158944297398449460513447447781944545978412139851343725242101028737365110619260615242900571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_343 : Fills 9 6 5 2 5 14 21 :=
  @Fills.splitA 4 5 6 5 0 2 5 7 7 10 11 (box_341) (box_342)

private theorem box_344 : Fills 9 6 9 6 7 23 17 :=
  @Fills.splitC 9 6 4 5 4 2 2 5 9 14 17 (box_340) (box_343)

private theorem box_345 : Fills 4 7 4 1 6 5 10 :=
  check_sound (decodeTree 8 63 45560530140144237376254268723322340737086817918921948862086999671916668575732782404342545032789185470972253708079622104777113062749787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_346 : Fills 5 7 4 2 5 5 13 :=
  check_sound (decodeTree 16 63 80635695859495597129999422703156883977679265700451001819187589761257816401795563816194712948513626350460096919614980682138503245919906121708794734032090091320051829224419691938353467554833944694233825280307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_347 : Fills 9 7 4 3 4 10 23 :=
  @Fills.splitA 4 5 7 4 1 2 4 5 5 10 13 (box_345) (box_346)

private theorem box_348 : Fills 3 7 5 1 8 4 8 :=
  check_sound (decodeTree 8 63 2353237105294230357565095726643883322776453835327315277533311717481774791847644273668375836595353284898338395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_349 : Fills 9 7 5 4 5 12 22 :=
  @Fills.splitA 3 6 7 5 1 3 5 4 8 8 14 (box_348) (box_310)

private theorem box_350 : Fills 9 7 9 7 9 22 19 :=
  @Fills.splitC 9 7 4 5 3 4 4 5 10 12 19 (box_347) (box_349)

private theorem box_351 : Fills 9 13 9 13 16 16 36 :=
  @Fills.splitB 9 6 7 9 6 7 7 9 16 17 19 (box_344) (box_350)

private theorem box_352 : Fills 4 6 5 1 6 8 7 :=
  check_sound (decodeTree 8 63 215154238621343836790658369980319503538924867972812172665134994340133193851527320299967427442014402414259686287997242161358566573286092285112902409276499475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_353 : Fills 5 2 5 1 1 10 3 :=
  check_sound (decodeTree 8 63 801519171758706752963459425010521007487426280480173547540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_354 : Fills 5 6 5 3 4 8 8 :=
  @Fills.splitB 5 2 4 5 1 2 1 3 8 3 5 (box_353) (box_55.swap13.swap12)

private theorem box_355 : Fills 9 6 5 4 3 16 15 :=
  @Fills.splitA 4 5 6 5 1 3 3 8 8 7 8 (box_352) (box_354)

private theorem box_356 : Fills 9 6 9 9 6 24 10 :=
  @Fills.splitC 9 6 4 5 5 4 3 3 8 16 10 (box_3.swap12) (box_355)

private theorem box_357 : Fills 4 7 4 1 5 5 11 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042014911302676391624799027969246362317138720691194767795633052118387190984527875539104287154821562954747998782555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_358 : Fills 5 7 4 2 4 7 11 :=
  check_sound (decodeTree 8 63 3130145579044656680595950495056901179344922320364037410234446997550599774889795431005401178627604949332349850563826693989498825967915805788685403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_359 : Fills 9 7 4 3 3 12 22 :=
  @Fills.splitA 4 5 7 4 1 2 3 5 7 11 11 (box_357) (box_358)

private theorem box_360 : Fills 4 7 5 2 6 4 12 :=
  check_sound (decodeTree 8 63 399376259915115604149779357242531683099864945052611720014560160033797277163089737969418552442268840601930896231067012216935800091267410613134875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_361 : Fills 5 2 5 2 1 10 1 :=
  check_sound (decodeTree 8 63 91589204214280769434830437277188102447098831444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_362 : Fills 5 5 5 0 5 12 8 :=
  check_sound (decodeTree 8 63 42391832955694370420056247775177899612520422705310418942651592060070990000412052144042921265726535325888407630460344150407698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_363 : Fills 5 7 5 2 6 10 9 :=
  @Fills.splitB 5 2 5 5 2 0 1 5 10 1 8 (box_361) (box_362)

private theorem box_364 : Fills 9 7 5 4 4 14 21 :=
  @Fills.splitA 4 5 7 5 2 2 4 4 10 12 9 (box_360) (box_363)

private theorem box_365 : Fills 9 7 9 7 7 26 18 :=
  @Fills.splitC 9 7 4 5 3 4 3 4 12 14 18 (box_359) (box_364)

private theorem box_366 : Fills 9 13 9 16 13 17 28 :=
  @Fills.splitB 9 6 7 9 9 7 6 7 17 10 18 (box_356) (box_365)

private theorem box_367 : Fills 18 13 9 29 0 33 64 :=
  @Fills.splitA 9 9 13 9 13 16 0 16 17 36 28 (box_351) (box_366)

private theorem box_368 : Fills 4 6 4 1 4 6 8 :=
  check_sound (decodeTree 8 63 9645468986943556418257211617156737827407583147750852239752386163053520950315166187225212070789178508577061085779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_369 : Fills 5 6 4 1 4 8 10 :=
  check_sound (decodeTree 8 63 9645468987066110945037552446318862950223624217021574488071393280583607417465611204298101778990446687239969268763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_370 : Fills 9 6 4 2 3 14 18 :=
  @Fills.splitA 4 5 6 4 1 1 3 6 8 8 10 (box_368) (box_369)

private theorem box_371 : Fills 9 6 9 7 8 24 13 :=
  @Fills.splitC 9 6 4 5 2 5 3 5 14 10 13 (box_370) (box_225)

private theorem box_372 : Fills 4 7 4 2 5 6 6 :=
  check_sound (decodeTree 8 63 398605152357339491711725084214787658592016730957518827775447010242565652790833471048400189009380845455829282596788396339425276832669490802738203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_373 : Fills 9 7 4 4 3 11 19 :=
  @Fills.splitA 4 5 7 4 2 2 3 6 5 6 13 (box_372) (box_346)

private theorem box_374 : Fills 4 7 5 2 9 6 7 :=
  check_sound (decodeTree 8 63 14785286695591230505392628757986246901290217135109537579959359362976147057110312030700749143415918004468360499357691223488520189591613193035552872311607799113375689307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_375 : Fills 5 3 5 2 3 6 4 :=
  check_sound (decodeTree 8 63 1587665439071403913621863854273059739159580320094757666900).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_376 : Fills 5 7 5 3 8 5 11 :=
  @Fills.splitB 5 3 4 5 2 1 3 5 5 4 7 (box_375) (box_110.swap12)

private theorem box_377 : Fills 9 7 5 5 6 11 18 :=
  @Fills.splitA 4 5 7 5 2 3 6 6 5 7 11 (box_374) (box_376)

private theorem box_378 : Fills 9 7 9 9 9 22 14 :=
  @Fills.splitC 9 7 4 5 4 5 3 6 11 11 14 (box_373) (box_377)

private theorem box_379 : Fills 9 13 9 16 17 15 27 :=
  @Fills.splitB 9 6 7 9 7 9 8 9 15 13 14 (box_371) (box_378)

private theorem box_380 : Fills 9 2 4 2 0 15 4 :=
  check_sound (decodeTree 8 63 3785067271334770993137173324846487047323480736396353151538303814161735017442402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_381 : Fills 9 2 5 2 2 12 4 :=
  check_sound (decodeTree 8 63 4685686327509836485437347031196276331947888332790569207624836735542905956476189436345398536543973904357466).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_382 : Fills 9 2 9 4 2 27 2 :=
  @Fills.splitC 9 2 4 5 2 2 0 2 15 12 2 (box_380) (box_381)

private theorem box_383 : Fills 9 3 4 4 2 6 4 :=
  check_sound (decodeTree 8 63 4685686360632954307448100635002830635114695611653012788391413208731677788493171386513450490250262640993442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_384 : Fills 9 3 5 2 2 19 6 :=
  check_sound (decodeTree 16 63 2031077257162663942570569593662607500746310175596301344010798624750208442316823727983733068584319568262978539948427859449222854256226499171695684631223519496429027067665494335810).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_385 : Fills 9 3 9 6 4 25 2 :=
  @Fills.splitC 9 3 4 5 4 2 2 2 6 19 2 (box_383) (box_384)

private theorem box_386 : Fills 4 8 4 0 6 6 14 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409816788447389937844577039682195220756708875329286696902827020666783798706447068506486307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_387 : Fills 5 4 4 1 1 8 8 :=
  check_sound (decodeTree 8 63 3785067271334770993137173546346832969605906178274415005625896733698584551769618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_388 : Fills 5 4 4 0 4 9 6 :=
  check_sound (decodeTree 8 63 140326339612577365979475064845095434699396458791996689465474068273535960448883655397976821554645444626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_389 : Fills 5 8 4 1 5 8 14 :=
  @Fills.splitB 5 4 4 4 1 0 1 4 8 8 6 (box_387) (box_388)

private theorem box_390 : Fills 9 8 4 1 5 14 28 :=
  @Fills.splitA 4 5 8 4 0 1 5 6 8 14 14 (box_386) (box_389)

private theorem box_391 : Fills 4 4 5 1 2 4 9 :=
  check_sound (decodeTree 8 63 17908650870618895789427833746756397177984836735597920281546234054735408597806735967045929552575046164).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_392 : Fills 4 8 5 2 9 3 14 :=
  @Fills.splitB 4 4 4 5 1 1 2 7 3 9 5 (box_391) (box_98.swap12.swap13)

private theorem box_393 : Fills 5 8 5 4 7 7 9 :=
  @Fills.splitB 5 4 4 5 2 2 4 3 7 4 5 (box_14) (box_55.swap13.swap12)

private theorem box_394 : Fills 9 8 5 6 5 10 23 :=
  @Fills.splitA 4 5 8 5 2 4 5 3 7 14 9 (box_392) (box_393)

private theorem box_395 : Fills 9 8 9 7 10 24 22 :=
  @Fills.splitC 9 8 4 5 1 6 5 5 14 10 22 (box_390) (box_394)

private theorem box_396 : Fills 9 11 9 13 14 18 24 :=
  @Fills.splitB 9 3 8 9 6 7 4 10 18 2 22 (box_385) (box_395)

private theorem box_397 : Fills 9 13 9 17 16 14 26 :=
  @Fills.splitB 9 2 11 9 4 13 2 14 14 2 24 (box_382) (box_396)

private theorem box_398 : Fills 18 13 9 33 0 29 53 :=
  @Fills.splitA 9 9 13 9 16 17 0 15 14 27 26 (box_379) (box_397)

private theorem box_399 : Fills 18 26 9 62 0 0 117 :=
  @Fills.splitB 18 13 13 9 29 33 0 0 0 64 53 (box_367) (box_398)

private theorem box_400 : Fills 4 6 4 1 3 6 9 :=
  check_sound (decodeTree 8 63 9647817530768722838954426605115771002142920988926320945840482158292150687509905085179569484437034091503480873555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_401 : Fills 4 6 8 3 7 10 7 :=
  @Fills.splitC 4 6 4 4 2 1 4 3 4 6 7 (box_299.swap23) (box_400)

private theorem box_402 : Fills 5 6 4 2 2 6 12 :=
  check_sound (decodeTree 8 63 8976888153448006837695002255885657952316794134782293539595265412020044185462379143739185775036051579483).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_403 : Fills 5 6 4 1 5 5 13 :=
  check_sound (decodeTree 16 63 215520242266987972660186738874396092940416482558546489616784572910683940950234049995719078720624056818482240401837859155829744947830223434934595995080073267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_404 : Fills 5 6 8 3 7 11 11 :=
  @Fills.splitC 5 6 4 4 2 1 2 5 6 5 11 (box_402) (box_403)

private theorem box_405 : Fills 9 6 8 6 4 21 18 :=
  @Fills.splitA 4 5 6 8 3 3 4 10 11 7 11 (box_401) (box_404)

private theorem box_406 : Fills 4 7 4 1 7 5 9 :=
  check_sound (decodeTree 8 63 45560530134277365653240812366340994770258307308047755006896373030917947101461753120853245987097566819164949051235331600150871625315931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_407 : Fills 4 7 4 3 6 3 7 :=
  check_sound (decodeTree 8 63 5800446715213800820465583139954447708282230798561357553963364314005977171475508326520130237458179115325283344273492535532559190865499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_408 : Fills 4 7 8 4 13 8 6 :=
  @Fills.splitC 4 7 4 4 1 3 7 6 5 3 6 (box_406) (box_407)

private theorem box_409 : Fills 5 7 4 2 6 6 10 :=
  check_sound (decodeTree 8 63 398614108458236046813210306780212644925111513797744957570444401891612801378924870610988659876201371308822719098563685392035351347470271957787227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_410 : Fills 5 7 4 1 8 6 11 :=
  check_sound (decodeTree 8 63 398614108458236046813210306780212644925111513797744990163020023243390294752214953402663808715650767122890570767023032221323763083133002885719579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_411 : Fills 5 7 8 3 14 12 9 :=
  @Fills.splitC 5 7 4 4 2 1 6 8 6 6 9 (box_409) (box_410)

private theorem box_412 : Fills 9 7 8 7 10 20 15 :=
  @Fills.splitA 4 5 7 8 4 3 10 8 12 6 9 (box_408) (box_411)

private theorem box_413 : Fills 9 13 8 13 14 14 33 :=
  @Fills.splitB 9 6 7 8 6 7 4 10 14 18 15 (box_405) (box_412)

private theorem box_414 : Fills 9 6 4 4 2 11 16 :=
  @Fills.splitA 4 5 6 4 2 2 2 4 7 8 8 (box_299.swap23) (box_18)

private theorem box_415 : Fills 9 6 9 9 7 21 11 :=
  @Fills.splitC 9 6 4 5 4 5 2 5 11 10 11 (box_414) (box_225)

private theorem box_416 : Fills 4 7 5 1 7 4 14 :=
  check_sound (decodeTree 8 63 2397512033883320472763615030364549154036114552072451124659383535996358939634695972928516183031102428527096330500975325907631978247526252123999855707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_417 : Fills 9 7 5 3 5 14 23 :=
  @Fills.splitA 4 5 7 5 1 2 5 4 10 14 9 (box_416) (box_363)

private theorem box_418 : Fills 9 7 9 6 9 24 20 :=
  @Fills.splitC 9 7 4 5 3 3 4 5 10 14 20 (box_347) (box_417)

private theorem box_419 : Fills 9 13 9 15 16 15 31 :=
  @Fills.splitB 9 6 7 9 9 6 7 9 15 11 20 (box_415) (box_418)

private theorem box_420 : Fills 9 13 17 28 30 29 18 :=
  @Fills.splitC 9 13 8 9 13 15 14 16 14 15 18 (box_413) (box_419)

private theorem box_421 : Fills 4 6 8 2 10 12 6 :=
  @Fills.splitC 4 6 4 4 1 1 5 5 6 6 6 (box_17) (box_17)

private theorem box_422 : Fills 5 6 4 1 3 8 11 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685968971398771957802073426479501727081379998542148627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_423 : Fills 5 6 8 3 9 12 9 :=
  @Fills.splitC 5 6 4 4 1 2 3 6 8 4 9 (box_422) (box_141.swap23)

private theorem box_424 : Fills 9 6 8 5 7 24 15 :=
  @Fills.splitA 4 5 6 8 2 3 7 12 12 6 9 (box_421) (box_423)

private theorem box_425 : Fills 4 7 4 2 7 2 11 :=
  check_sound (decodeTree 8 63 84407333234738080351863741786691562599546530834782926122335957083868720369393659440049761926315502738506165669426423817755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_426 : Fills 4 7 4 1 4 5 12 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590484387002806029991503556157802620967810526481750836315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_427 : Fills 4 7 8 3 11 7 10 :=
  @Fills.splitC 4 7 4 4 2 1 7 4 2 5 10 (box_425) (box_426)

private theorem box_428 : Fills 5 7 4 2 4 8 9 :=
  check_sound (decodeTree 8 63 104494296849165133449412127546820349012077353101278551374400922506423344365465718416677244744203712061526612490062995704136394657955104522874800121435).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_429 : Fills 5 7 4 3 5 6 8 :=
  check_sound (decodeTree 8 63 398603688992504618924417686363335462308145488822432772818324777949050702909800292274347399238363292392629276166890274385821119322191272623031387).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_430 : Fills 5 7 8 5 9 14 6 :=
  @Fills.splitC 5 7 4 4 2 3 4 5 8 6 6 (box_428) (box_429)

private theorem box_431 : Fills 9 7 8 8 6 21 16 :=
  @Fills.splitA 4 5 7 8 3 5 6 7 14 10 6 (box_427) (box_430)

private theorem box_432 : Fills 9 13 8 13 13 16 31 :=
  @Fills.splitB 9 6 7 8 5 8 7 6 16 15 16 (box_424) (box_431)

private theorem box_433 : Fills 4 8 4 0 6 5 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071576028879794880534109565169182931433057275041658491204527152237380994506174817031198880245667532109098361087910004471277080358410105142128707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_434 : Fills 5 4 4 2 2 8 4 :=
  check_sound (decodeTree 8 63 68183705003732934622592592136720828285367413099007386265401255194838022629462679656287829636626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_435 : Fills 5 8 4 3 3 7 11 :=
  @Fills.splitB 5 4 4 4 2 1 2 1 7 4 7 (box_434) (box_52.swap13.swap12)

private theorem box_436 : Fills 9 8 4 3 3 12 27 :=
  @Fills.splitA 4 5 8 4 0 3 3 5 7 16 11 (box_433) (box_435)

private theorem box_437 : Fills 4 8 5 2 8 6 10 :=
  @Fills.splitB 4 4 4 5 1 1 4 4 6 5 5 (box_98.swap23) (box_98.swap23)

private theorem box_438 : Fills 5 4 5 1 4 7 8 :=
  check_sound (decodeTree 8 63 140394222846498078074411927344823679444557376319461055519088177025950867507685734474923804801817457684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_439 : Fills 5 8 5 2 8 6 16 :=
  @Fills.splitB 5 4 4 5 1 1 4 4 6 8 8 (box_438) (box_438)

private theorem box_440 : Fills 9 8 5 4 6 12 26 :=
  @Fills.splitA 4 5 8 5 2 2 6 6 6 10 16 (box_437) (box_439)

private theorem box_441 : Fills 9 8 9 7 9 24 23 :=
  @Fills.splitC 9 8 4 5 3 4 3 6 12 12 23 (box_436) (box_440)

private theorem box_442 : Fills 9 11 9 13 13 18 25 :=
  @Fills.splitB 9 3 8 9 6 7 4 9 18 2 23 (box_385) (box_441)

private theorem box_443 : Fills 9 13 9 17 15 14 27 :=
  @Fills.splitB 9 2 11 9 4 13 2 13 14 2 25 (box_382) (box_442)

private theorem box_444 : Fills 9 13 17 30 28 30 14 :=
  @Fills.splitC 9 13 8 9 13 17 13 15 16 14 14 (box_432) (box_443)

private theorem box_445 : Fills 18 13 17 58 0 59 32 :=
  @Fills.splitA 9 9 13 17 28 30 0 29 30 18 14 (box_420) (box_444)

private theorem box_446 : Fills 4 6 4 2 6 2 9 :=
  check_sound (decodeTree 8 63 260100195253838472226823247226221056358346702491070348907543757379303202080677888877291035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_447 : Fills 4 6 4 1 5 4 10 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433328250866512816643277281211302728574035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_448 : Fills 4 6 8 3 11 6 8 :=
  @Fills.splitC 4 6 4 4 2 1 6 5 2 4 8 (box_446) (box_447)

private theorem box_449 : Fills 5 6 4 1 7 6 9 :=
  check_sound (decodeTree 8 63 616882290645069864431998898329332843600117260891475579989696644613638297703094492114732204529658191499138387502619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_450 : Fills 5 6 8 3 11 13 7 :=
  @Fills.splitC 5 6 4 4 2 1 4 7 7 6 7 (box_18) (box_449)

private theorem box_451 : Fills 9 6 8 6 8 19 15 :=
  @Fills.splitA 4 5 6 8 3 3 8 6 13 8 7 (box_448) (box_450)

private theorem box_452 : Fills 4 7 4 0 7 4 14 :=
  check_sound (decodeTree 8 63 662992972358831864785377819829576525763249166344593655858890258995054159017508704611702788877131926187723510020274582611483).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_453 : Fills 4 7 4 2 6 2 12 :=
  check_sound (decodeTree 8 63 84568723842649188444973141160091365076287685740277594224456481999401331791041518724067169075418219503011324865406099416603).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_454 : Fills 4 7 8 2 13 6 12 :=
  @Fills.splitC 4 7 4 4 0 2 7 6 4 2 12 (box_452) (box_453)

private theorem box_455 : Fills 5 7 4 3 4 6 9 :=
  check_sound (decodeTree 8 63 5800447091933232149534886017387441966768981699644241954765685204737899331707382253890813335751174730162577365845533129597390284211291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_456 : Fills 5 7 8 5 10 12 7 :=
  @Fills.splitC 5 7 4 4 2 3 6 4 6 6 7 (box_409) (box_455)

private theorem box_457 : Fills 9 7 8 7 8 18 19 :=
  @Fills.splitA 4 5 7 8 2 5 8 6 12 12 7 (box_454) (box_456)

private theorem box_458 : Fills 9 13 8 13 16 12 34 :=
  @Fills.splitB 9 6 7 8 6 7 8 8 12 15 19 (box_451) (box_457)

private theorem box_459 : Fills 5 7 4 2 3 7 12 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052957539691332730884611376087547893622870685969692134895647909573537050069105656200157727376475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_460 : Fills 9 7 4 3 2 12 24 :=
  @Fills.splitA 4 5 7 4 1 2 2 5 7 12 12 (box_426) (box_459)

private theorem box_461 : Fills 6 7 5 2 7 8 16 :=
  check_sound (decodeTree 16 63 92559991825012763444137285930837954035698916297151882239645271892984946344421660876591701885416188050792536915994068011072295966940051976058561657999714524968176291206434493474457258270910009020223662719076422330158699581747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_462 : Fills 9 7 5 3 6 12 24 :=
  @Fills.splitA 3 6 7 5 1 2 6 4 8 8 16 (box_348) (box_461)

private theorem box_463 : Fills 9 7 9 6 8 24 21 :=
  @Fills.splitC 9 7 4 5 3 3 2 6 12 12 21 (box_460) (box_462)

private theorem box_464 : Fills 9 13 9 15 15 15 32 :=
  @Fills.splitB 9 6 7 9 9 6 7 8 15 11 21 (box_415) (box_463)

private theorem box_465 : Fills 9 13 17 28 31 27 19 :=
  @Fills.splitC 9 13 8 9 13 15 16 15 12 15 19 (box_458) (box_464)

private theorem box_466 : Fills 5 6 4 2 2 8 9 :=
  check_sound (decodeTree 8 63 8961546426354731210027973709974850927093888811689937907908310448368122794441491455738267679335134090267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_467 : Fills 5 6 8 3 7 15 8 :=
  @Fills.splitC 5 6 4 4 2 1 2 5 8 7 8 (box_466) (box_81.swap13.swap12)

private theorem box_468 : Fills 9 6 8 6 4 25 15 :=
  @Fills.splitA 4 5 6 8 3 3 4 10 15 7 8 (box_401) (box_467)

private theorem box_469 : Fills 4 7 4 3 5 3 8 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389029273883919912698163278572626347200158277418102345985027094514634405731082326939252000669303694298858587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_470 : Fills 4 7 8 4 11 8 7 :=
  @Fills.splitC 4 7 4 4 1 3 6 5 5 3 7 (box_345) (box_469)

private theorem box_471 : Fills 5 7 4 1 4 10 9 :=
  check_sound (decodeTree 8 63 27391836932604201927119742524595978817904883934688970521065207360218002894404458930531117304945019215426259938784578257674874252971076364814254247135229467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_472 : Fills 5 7 4 3 7 5 7 :=
  check_sound (decodeTree 8 63 398603688493317307235076592572421387733987976877713283556949548590713853350984457576939932017490823464466191589513303344360405438782418859942491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_473 : Fills 5 7 8 4 11 15 6 :=
  @Fills.splitC 5 7 4 4 1 3 4 7 10 5 6 (box_471) (box_472)

private theorem box_474 : Fills 9 7 8 8 7 23 13 :=
  @Fills.splitA 4 5 7 8 4 4 7 8 15 7 6 (box_470) (box_473)

private theorem box_475 : Fills 9 13 8 14 11 17 28 :=
  @Fills.splitB 9 6 7 8 6 8 4 7 17 15 13 (box_468) (box_474)

private theorem box_476 : Fills 9 2 4 2 0 17 3 :=
  check_sound (decodeTree 16 63 162139409454524900038748085199698226411668843967913590098009160505944713869297457326292056607737997214264054904879415618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_477 : Fills 9 2 5 2 3 10 3 :=
  check_sound (decodeTree 8 63 130407104529164420132423091439276135999684720570723807866298503910079370652665220603839126114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_478 : Fills 9 2 9 4 3 27 1 :=
  @Fills.splitC 9 2 4 5 2 2 0 3 17 10 1 (box_476) (box_477)

private theorem box_479 : Fills 9 13 9 17 17 14 25 :=
  @Fills.splitB 9 2 11 9 4 13 3 14 14 1 24 (box_478) (box_396)

private theorem box_480 : Fills 9 13 17 31 28 31 11 :=
  @Fills.splitC 9 13 8 9 14 17 11 17 17 14 11 (box_475) (box_479)

private theorem box_481 : Fills 18 13 17 59 0 58 30 :=
  @Fills.splitA 9 9 13 17 28 31 0 27 31 19 11 (box_465) (box_480)

private theorem box_482 : Fills 18 26 17 117 0 0 62 :=
  @Fills.splitB 18 13 13 17 58 59 0 0 0 32 30 (box_445) (box_481)

private theorem box_483 : Fills 18 26 26 179 0 0 0 :=
  @Fills.splitC 18 26 9 17 62 117 0 0 0 0 0 (box_399) (box_482)

private theorem box_484 : Fills 4 6 6 0 6 10 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533902253204593294387805454526110179005854440657631191602598115088129369050165231443276940838371232175644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_485 : Fills 5 6 6 3 3 12 8 :=
  check_sound (decodeTree 8 63 215101864171825591300054520860319385653421185628020149516048605532951355814686191644785583171390326046500297439095059562513008365390883193930061829674747548).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_486 : Fills 9 6 6 3 3 22 18 :=
  @Fills.splitA 4 5 6 6 0 3 3 10 12 10 8 (box_484) (box_485)

private theorem box_487 : Fills 9 6 12 9 9 33 12 :=
  @Fills.splitC 9 6 6 6 3 6 3 6 22 11 12 (box_486) (box_274.swap23)

private theorem box_488 : Fills 4 3 6 0 3 10 5 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470461273236040138945601283092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_489 : Fills 4 4 6 1 6 9 4 :=
  check_sound (decodeTree 8 63 662992972196502950005513368571663137642603210383752363350262423315874502159824757364399912860020718491963823137256532190292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_490 : Fills 4 7 6 1 9 9 9 :=
  @Fills.splitB 4 3 4 6 0 1 3 6 9 5 4 (box_488) (box_489)

private theorem box_491 : Fills 5 7 6 4 6 8 10 :=
  @Fills.splitB 5 3 4 6 1 3 3 3 8 5 5 (box_195.swap23) (box_20.swap12.swap13)

private theorem box_492 : Fills 9 7 6 5 5 17 19 :=
  @Fills.splitA 4 5 7 6 1 4 5 9 8 9 10 (box_490) (box_491)

private theorem box_493 : Fills 9 7 12 11 11 31 13 :=
  @Fills.splitC 9 7 6 6 6 5 6 5 14 17 13 (box_329.swap23) (box_492)

private theorem box_494 : Fills 9 13 12 20 20 22 25 :=
  @Fills.splitB 9 6 7 12 9 11 9 11 22 12 13 (box_487) (box_493)

private theorem box_495 : Fills 18 13 12 40 0 44 50 :=
  @Fills.splitA 9 9 13 12 20 20 0 22 22 25 25 (box_494) (box_494)

private theorem box_496 : Fills 4 3 6 1 4 8 4 :=
  check_sound (decodeTree 8 63 3792318439620231802994160690059226645784970850804804676856133653689083105989660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_497 : Fills 4 7 6 3 9 6 8 :=
  @Fills.splitB 4 3 4 6 1 2 4 5 6 4 4 (box_496) (box_283.swap23)

private theorem box_498 : Fills 9 7 6 6 6 14 19 :=
  @Fills.splitA 4 5 7 6 3 3 6 6 8 8 11 (box_497) (box_297)

private theorem box_499 : Fills 4 3 6 1 3 9 4 :=
  check_sound (decodeTree 8 63 803054666209588592490936002755197165884712395221204558364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_500 : Fills 4 4 6 1 5 9 5 :=
  check_sound (decodeTree 8 63 1230641009051449835787158476544243781976840115645593774558015891575716648042337188512922207403039180814348313628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_501 : Fills 4 7 6 2 8 8 9 :=
  @Fills.splitB 4 3 4 6 1 1 3 5 8 4 5 (box_499) (box_500)

private theorem box_502 : Fills 5 4 6 2 4 10 6 :=
  check_sound (decodeTree 8 63 17908650613703017333657280125206746381847453434010485059222607898068257413669539838655863225242440796).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_503 : Fills 5 7 6 3 7 9 11 :=
  @Fills.splitB 5 3 4 6 1 2 3 4 9 5 6 (box_195.swap23) (box_502)

private theorem box_504 : Fills 9 7 6 5 5 17 20 :=
  @Fills.splitA 4 5 7 6 2 3 5 8 9 9 11 (box_501) (box_503)

private theorem box_505 : Fills 9 7 12 11 11 31 14 :=
  @Fills.splitC 9 7 6 6 6 5 6 5 14 17 14 (box_498) (box_504)

private theorem box_506 : Fills 9 14 12 22 22 20 27 :=
  @Fills.splitB 9 7 7 12 11 11 11 11 20 14 13 (box_505) (box_493)

private theorem box_507 : Fills 18 14 12 44 0 40 54 :=
  @Fills.splitA 9 9 14 12 22 22 0 20 20 27 27 (box_506) (box_506)

private theorem box_508 : Fills 18 27 12 84 0 0 104 :=
  @Fills.splitB 18 13 14 12 40 44 0 0 0 50 54 (box_495) (box_507)

private theorem box_509 : Fills 4 6 3 1 1 4 11 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593753178085615812566485381203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_510 : Fills 4 6 4 1 4 4 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338884690479095970260511707367507374675).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_511 : Fills 4 6 7 2 5 8 10 :=
  @Fills.splitC 4 6 3 4 1 1 1 4 4 4 10 (box_509) (box_510)

private theorem box_512 : Fills 5 6 3 1 2 6 11 :=
  check_sound (decodeTree 8 63 498315498741786039776707305425167513504817459016650258106800672408401777501440936854035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_513 : Fills 5 6 7 2 5 14 10 :=
  @Fills.splitC 5 6 3 4 1 1 2 3 6 8 10 (box_512) (box_422)

private theorem box_514 : Fills 9 6 7 4 3 22 20 :=
  @Fills.splitA 4 5 6 7 2 2 3 8 14 10 10 (box_511) (box_513)

private theorem box_515 : Fills 4 6 7 2 9 10 6 :=
  @Fills.splitC 4 6 3 4 1 1 4 5 4 6 6 (box_217) (box_17)

private theorem box_516 : Fills 9 6 7 5 6 21 14 :=
  @Fills.splitA 4 5 6 7 2 3 6 10 11 6 8 (box_515) (box_301.swap23)

private theorem box_517 : Fills 9 12 7 9 9 17 34 :=
  @Fills.splitB 9 6 6 7 4 5 3 6 17 20 14 (box_514) (box_516)

private theorem box_518 : Fills 4 6 8 4 8 8 6 :=
  @Fills.splitC 4 6 4 4 2 2 4 4 4 4 6 (box_299.swap23) (box_299.swap23)

private theorem box_519 : Fills 5 6 8 4 8 10 9 :=
  @Fills.splitC 5 6 4 4 2 2 4 4 5 5 9 (box_339) (box_339)

private theorem box_520 : Fills 9 6 8 8 4 18 15 :=
  @Fills.splitA 4 5 6 8 4 4 4 8 10 6 9 (box_518) (box_519)

private theorem box_521 : Fills 4 6 8 2 12 8 8 :=
  @Fills.splitC 4 6 4 4 1 1 6 6 4 4 8 (box_489.swap23) (box_489.swap23)

private theorem box_522 : Fills 9 6 8 5 9 21 15 :=
  @Fills.splitA 4 5 6 8 2 3 9 8 13 8 7 (box_521) (box_450)

private theorem box_523 : Fills 9 12 8 13 13 13 30 :=
  @Fills.splitB 9 6 6 8 8 5 4 9 13 15 15 (box_520) (box_522)

private theorem box_524 : Fills 9 12 15 22 22 30 21 :=
  @Fills.splitC 9 12 7 8 9 13 9 13 17 13 21 (box_517) (box_523)

private theorem box_525 : Fills 18 12 15 44 0 60 42 :=
  @Fills.splitA 9 9 12 15 22 22 0 30 30 21 21 (box_524) (box_524)

private theorem box_526 : Fills 3 7 7 0 14 6 9 :=
  check_sound (decodeTree 8 63 22169835639265067763593788764998342131893679263590370685095677896058115419938984047732552936927539805086207930657447589379422748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_527 : Fills 6 7 3 3 2 6 10 :=
  check_sound (decodeTree 8 63 132412810978982914164106795970296430564932009350634346208945594684015552120885912843657769499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_528 : Fills 6 7 4 4 5 6 9 :=
  check_sound (decodeTree 8 63 1882401905382139455847290475577898072262581756170695551116827969746277829230997228054192198304757998794842960602034943730167060345963301756330091395300066282892513947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_529 : Fills 6 7 7 7 7 12 6 :=
  @Fills.splitC 6 7 3 4 3 4 2 5 6 6 6 (box_527) (box_528)

private theorem box_530 : Fills 9 7 7 7 7 18 15 :=
  @Fills.splitA 3 6 7 7 0 7 7 6 12 9 6 (box_526) (box_529)

private theorem box_531 : Fills 4 4 7 3 4 9 3 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389028154011548823796057999855654590558869492332632700352342286566886418545655209034846053525248114900452444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_532 : Fills 4 8 7 4 9 8 8 :=
  @Fills.splitB 4 4 4 7 1 3 5 4 8 5 3 (box_357.swap23) (box_531)

private theorem box_533 : Fills 5 4 7 1 3 12 9 :=
  check_sound (decodeTree 8 63 5800598715115321976190914239755633711520336942861467953357111924568190896788354476656928529421049364414870381426265077518900912542748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_534 : Fills 5 4 7 3 6 10 4 :=
  check_sound (decodeTree 8 63 398603688992504599965249872892268009733931122995112224486875668758085470102775415119695234236091396186489389283730370656439682250001781766043740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_535 : Fills 5 8 7 4 9 9 13 :=
  @Fills.splitB 5 4 4 7 1 3 3 6 9 9 4 (box_533) (box_534)

private theorem box_536 : Fills 9 8 7 8 5 17 21 :=
  @Fills.splitA 4 5 8 7 4 4 5 8 9 8 13 (box_532) (box_535)

private theorem box_537 : Fills 9 15 7 15 12 10 36 :=
  @Fills.splitB 9 7 8 7 7 8 7 5 10 15 21 (box_530) (box_536)

private theorem box_538 : Fills 5 7 4 0 5 9 13 :=
  check_sound (decodeTree 8 63 13756987155436656007680239454336635718040656309413244058243305215131018664853965654324729936570139181261498723892625957525281132100273894464882557779603698707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_539 : Fills 5 7 4 2 8 4 11 :=
  check_sound (decodeTree 8 63 7180605700860595519572284017909401639841907038511691074968746794841696448935622745163881356308535787152284746079080737843239581509450401590774396792467886790235).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_540 : Fills 5 7 8 2 13 13 11 :=
  @Fills.splitC 5 7 4 4 0 2 5 8 9 4 11 (box_538) (box_539)

private theorem box_541 : Fills 9 7 8 6 9 21 18 :=
  @Fills.splitA 4 5 7 8 4 2 9 8 13 7 11 (box_470) (box_540)

private theorem box_542 : Fills 4 8 4 2 7 4 10 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677727092527681870214953694071143333069113611940942304305986105080051735717368505859040223715283239188853687354199412528506365987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_543 : Fills 4 8 8 4 14 8 8 :=
  @Fills.splitC 4 8 4 4 2 2 7 7 4 4 8 (box_542) (box_542)

private theorem box_544 : Fills 5 8 4 2 6 6 13 :=
  @Fills.splitB 5 4 4 4 1 1 1 5 6 9 4 (box_52.swap12) (box_98.swap13.swap12)

private theorem box_545 : Fills 5 8 4 3 7 4 12 :=
  @Fills.splitB 5 4 4 4 2 1 2 5 4 7 5 (box_27.swap13.swap12) (box_13.swap13)

private theorem box_546 : Fills 5 8 8 5 13 10 10 :=
  @Fills.splitC 5 8 4 4 2 3 6 7 6 4 10 (box_544) (box_545)

private theorem box_547 : Fills 9 8 8 9 9 18 18 :=
  @Fills.splitA 4 5 8 8 4 5 9 8 10 8 10 (box_543) (box_546)

private theorem box_548 : Fills 9 15 8 15 18 12 36 :=
  @Fills.splitB 9 7 8 8 6 9 9 9 12 18 18 (box_541) (box_547)

private theorem box_549 : Fills 9 15 15 30 30 22 21 :=
  @Fills.splitC 9 15 7 8 15 15 12 18 10 12 21 (box_537) (box_548)

private theorem box_550 : Fills 18 15 15 60 0 44 42 :=
  @Fills.splitA 9 9 15 15 30 30 0 22 22 21 21 (box_549) (box_549)

private theorem box_551 : Fills 18 27 15 104 0 0 84 :=
  @Fills.splitB 18 12 15 15 44 60 0 0 0 42 42 (box_525) (box_550)

private theorem box_552 : Fills 18 27 27 188 0 0 0 :=
  @Fills.splitC 18 27 12 15 84 104 0 0 0 0 0 (box_508) (box_551)

private theorem box_553 : Fills 4 7 3 1 3 4 11 :=
  check_sound (decodeTree 8 63 29729732321230981705622632145825665010793357922157629835105151898361200862650907).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_554 : Fills 4 7 4 2 5 4 10 :=
  check_sound (decodeTree 8 63 5800446715213821309402883200538709455085647132799030851403241179179248288052405032969954076313897819612810638639792381657887955108955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_555 : Fills 4 7 7 3 8 8 9 :=
  @Fills.splitC 4 7 3 4 1 2 3 5 4 4 9 (box_553) (box_554)

private theorem box_556 : Fills 5 7 3 2 3 4 12 :=
  check_sound (decodeTree 8 63 505114787975246102052605167934241215325511375948991323727942112507580712262799463116891).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_557 : Fills 5 7 4 1 5 7 13 :=
  check_sound (decodeTree 16 63 22696930614099063650997959459401808782386714388773705171851490316364458844103031662620563411448715518799441045953550837912296007958087488176875886944091547302122153934324394546243171182469706141966992019334068672781680691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_558 : Fills 5 7 7 3 8 11 11 :=
  @Fills.splitC 5 7 3 4 2 1 3 5 4 7 11 (box_556) (box_557)

private theorem box_559 : Fills 9 7 7 6 5 19 20 :=
  @Fills.splitA 4 5 7 7 3 3 5 8 11 9 11 (box_555) (box_558)

private theorem box_560 : Fills 9 14 7 12 12 13 37 :=
  @Fills.splitB 9 7 7 7 6 6 5 7 13 20 17 (box_559) (box_320.swap23)

private theorem box_561 : Fills 9 14 14 24 24 26 25 :=
  @Fills.splitC 9 14 7 7 12 12 12 12 13 13 25 (box_560) (box_560)

private theorem box_562 : Fills 18 14 14 48 0 51 51 :=
  @Fills.splitA 9 9 14 14 24 24 0 26 25 25 26 (box_561) (box_561.swap23)

private theorem box_563 : Fills 5 7 3 0 2 8 13 :=
  check_sound (decodeTree 8 63 27662063921946151975127866438668195902963828216321247130381701345784339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_564 : Fills 5 7 7 3 8 12 10 :=
  @Fills.splitC 5 7 3 4 0 3 2 6 8 4 10 (box_563) (box_534.swap23)

private theorem box_565 : Fills 9 7 7 6 5 21 18 :=
  @Fills.splitA 4 5 7 7 3 3 5 9 12 8 10 (box_555.swap23) (box_564)

private theorem box_566 : Fills 3 7 7 0 14 5 10 :=
  check_sound (decodeTree 8 63 173715594372767638705373828716698312102378929876638340010272918254837244188429028137810000011675263835533267015782447651002103836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_567 : Fills 6 7 3 2 1 8 12 :=
  check_sound (decodeTree 8 63 27662067011534954462680802811628431433059197472594124865663136888087067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_568 : Fills 6 3 4 2 2 6 5 :=
  check_sound (decodeTree 8 63 3057552992243274296173037725866802104777560107139674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_569 : Fills 6 4 4 3 4 5 4 :=
  check_sound (decodeTree 8 63 84407333234738080349623995909766826113549980525481235082835585217029563736815311850032468286498878082276717663875360232530).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_570 : Fills 6 7 4 5 6 3 9 :=
  @Fills.splitB 6 3 4 4 2 3 2 4 3 5 4 (box_568) (box_569)

private theorem box_571 : Fills 6 7 7 7 7 11 7 :=
  @Fills.splitC 6 7 3 4 2 5 1 6 8 3 7 (box_567) (box_570)

private theorem box_572 : Fills 9 7 7 7 7 16 17 :=
  @Fills.splitA 3 6 7 7 0 7 7 5 11 10 7 (box_566) (box_571)

private theorem box_573 : Fills 9 7 14 13 12 37 11 :=
  @Fills.splitC 9 7 7 7 6 7 5 7 21 16 11 (box_565) (box_572)

private theorem box_574 : Fills 4 4 7 2 3 8 6 :=
  check_sound (decodeTree 8 63 4694507218663778649601799950468814796938215357932752598344121899004319409158619834261452654440649102610972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_575 : Fills 4 4 7 2 5 8 5 :=
  check_sound (decodeTree 8 63 321989474817087135105779971218307460937935618759620259207268543612734654650195771162647851281537960285599134271525916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_576 : Fills 4 8 7 4 8 6 11 :=
  @Fills.splitB 4 4 4 7 2 2 3 5 6 6 5 (box_574) (box_575)

private theorem box_577 : Fills 5 4 7 1 2 15 8 :=
  check_sound (decodeTree 16 63 1254673676086589089108953606133066441863936635762095250313536744247303507947642350718921507268807928847774208644534442157881182247655818631468439239234476086039207802679651113670403515073943576611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_578 : Fills 5 4 7 2 7 14 3 :=
  check_sound (decodeTree 8 63 27392552952837132846577012614258245918064229134629877621023461156972120297878816366643645305338325786345565273485734381392476999149119435755339860417279068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_579 : Fills 5 8 7 3 9 13 11 :=
  @Fills.splitB 5 4 4 7 1 2 2 7 13 8 3 (box_577) (box_578)

private theorem box_580 : Fills 9 8 7 7 5 19 22 :=
  @Fills.splitA 4 5 8 7 4 3 5 6 13 11 11 (box_576) (box_579)

private theorem box_581 : Fills 9 8 14 15 11 35 14 :=
  @Fills.splitC 9 8 7 7 8 7 6 5 16 19 14 (box_431.swap23) (box_580)

private theorem box_582 : Fills 9 15 14 28 23 22 25 :=
  @Fills.splitB 9 7 8 14 13 15 12 11 22 11 14 (box_573) (box_581)

private theorem box_583 : Fills 4 7 3 0 3 6 10 :=
  check_sound (decodeTree 8 63 29729732321230981705623416994190292644312011965604576702732066147413924348780571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_584 : Fills 4 7 7 3 9 9 7 :=
  @Fills.splitC 4 7 3 4 0 3 3 6 6 3 7 (box_583) (box_407)

private theorem box_585 : Fills 5 7 3 1 5 4 13 :=
  check_sound (decodeTree 8 63 7793444936426867535007141770943199756946771845614318956051247795955032378262556333595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_586 : Fills 5 7 7 2 10 11 12 :=
  @Fills.splitC 5 7 3 4 1 1 5 5 4 7 12 (box_585) (box_557)

private theorem box_587 : Fills 9 7 7 5 7 20 19 :=
  @Fills.splitA 4 5 7 7 3 2 7 9 11 7 12 (box_584) (box_586)

private theorem box_588 : Fills 9 7 14 11 14 38 13 :=
  @Fills.splitC 9 7 7 7 6 5 7 7 18 20 13 (box_333) (box_587)

private theorem box_589 : Fills 4 8 7 3 10 7 11 :=
  @Fills.splitB 4 4 4 7 2 1 3 7 7 6 5 (box_574) (box_406.swap23)

private theorem box_590 : Fills 5 4 7 0 7 14 7 :=
  check_sound (decodeTree 8 63 215049489722307155273233572911987028342990215747065904500987015666649176878260374267673904484546877097262135954907527474183435467439232753634421338746218012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_591 : Fills 5 8 7 1 12 13 14 :=
  @Fills.splitB 5 4 4 7 0 1 7 5 13 7 7 (box_590) (box_557.swap23)

private theorem box_592 : Fills 9 8 7 4 9 20 25 :=
  @Fills.splitA 4 5 8 7 3 1 9 7 13 11 14 (box_589) (box_591)

private theorem box_593 : Fills 9 8 14 12 14 37 17 :=
  @Fills.splitC 9 8 7 7 8 4 5 9 17 20 17 (box_536) (box_592)

private theorem box_594 : Fills 9 15 14 23 28 26 30 :=
  @Fills.splitB 9 7 8 14 11 12 14 14 26 13 17 (box_588) (box_593)

private theorem box_595 : Fills 18 15 14 51 0 48 55 :=
  @Fills.splitA 9 9 15 14 28 23 0 22 26 25 30 (box_582) (box_594)

private theorem box_596 : Fills 18 29 14 99 0 0 106 :=
  @Fills.splitB 18 14 15 14 48 51 0 0 0 51 55 (box_562) (box_595)

private theorem box_597 : Fills 4 4 7 2 4 9 5 :=
  check_sound (decodeTree 8 63 4685563541964615216504607396466709427697250052158685575424347356930279230391134275632960676366193590391836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_598 : Fills 4 8 7 3 10 8 10 :=
  @Fills.splitB 4 4 4 7 2 1 4 6 8 5 5 (box_597) (box_345.swap23)

private theorem box_599 : Fills 5 4 7 2 6 12 5 :=
  check_sound (decodeTree 8 63 29527383626540433280121161649443433237266867489695234886780549034488062073362394153590049294737352424068649158029958584294088147296751935598401047961892979246465890396).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_600 : Fills 5 8 7 4 9 10 12 :=
  @Fills.splitB 5 4 4 7 2 2 3 6 10 7 5 (box_459.swap23) (box_599)

private theorem box_601 : Fills 9 8 7 7 6 18 22 :=
  @Fills.splitA 4 5 8 7 3 4 6 8 10 10 12 (box_598) (box_600)

private theorem box_602 : Fills 9 15 7 13 13 12 39 :=
  @Fills.splitB 9 7 8 7 6 7 7 6 12 17 22 (box_320.swap23) (box_601)

private theorem box_603 : Fills 4 8 4 2 5 5 10 :=
  check_sound (decodeTree 8 63 1882359611391448365256492497915385220607739398574652460805636559676150608608312202526373858640646642701412924220639879082465150286334931205790245058751774083565319203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_604 : Fills 4 8 8 4 12 9 8 :=
  @Fills.splitC 4 8 4 4 2 2 5 7 5 4 8 (box_603) (box_542)

private theorem box_605 : Fills 5 8 8 4 12 12 11 :=
  @Fills.splitC 5 8 4 4 2 2 6 6 6 6 11 (box_544) (box_544)

private theorem box_606 : Fills 9 8 8 8 8 21 19 :=
  @Fills.splitA 4 5 8 8 4 4 8 9 12 8 11 (box_604) (box_605)

private theorem box_607 : Fills 9 15 8 15 14 14 37 :=
  @Fills.splitB 9 7 8 8 7 8 6 8 14 18 19 (box_601.swap23) (box_606)

private theorem box_608 : Fills 9 15 15 28 27 26 24 :=
  @Fills.splitC 9 15 7 8 13 15 13 14 12 14 24 (box_602) (box_607)

private theorem box_609 : Fills 9 8 7 7 6 17 23 :=
  @Fills.splitA 4 5 8 7 3 4 6 8 9 10 13 (box_598) (box_535)

private theorem box_610 : Fills 9 15 7 13 13 11 41 :=
  @Fills.splitB 9 7 8 7 6 7 7 6 11 18 23 (box_333) (box_609)

private theorem box_611 : Fills 5 7 4 2 5 7 10 :=
  check_sound (decodeTree 8 63 398603688992504618919129238613023243457688250568480259924760509356464746942303661971716943630843761478086457926477927805238485915839547765769307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_612 : Fills 5 7 8 4 10 14 8 :=
  @Fills.splitC 5 7 4 4 2 2 5 5 7 7 8 (box_611) (box_611)

private theorem box_613 : Fills 9 7 8 7 7 21 18 :=
  @Fills.splitA 4 5 7 8 3 4 7 7 14 10 8 (box_427) (box_612)

private theorem box_614 : Fills 4 8 4 2 7 3 12 :=
  check_sound (decodeTree 8 63 27391835153597079937845911928374220549303196177224178164025202715658233631070084879638554304039730271377999416178201963293701420495854350069187144694986787).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_615 : Fills 4 8 8 2 13 9 12 :=
  @Fills.splitC 4 8 4 4 0 2 6 7 6 3 12 (box_386) (box_614)

private theorem box_616 : Fills 5 4 4 1 2 8 7 :=
  check_sound (decodeTree 8 63 2042515293242592696322403329824130823580065769966824788438147820347018049695081190681880146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_617 : Fills 5 8 4 3 4 6 12 :=
  @Fills.splitB 5 4 4 4 2 1 2 2 6 5 7 (box_27.swap12) (box_616)

private theorem box_618 : Fills 5 8 8 5 10 12 10 :=
  @Fills.splitC 5 8 4 4 2 3 6 4 6 6 10 (box_544) (box_617)

private theorem box_619 : Fills 9 8 8 7 8 21 22 :=
  @Fills.splitA 4 5 8 8 2 5 8 9 12 12 10 (box_615) (box_618)

private theorem box_620 : Fills 9 15 8 14 15 14 40 :=
  @Fills.splitB 9 7 8 8 7 7 7 8 14 18 22 (box_613) (box_619)

private theorem box_621 : Fills 9 15 15 27 28 25 27 :=
  @Fills.splitC 9 15 7 8 13 14 13 15 11 14 27 (box_610) (box_620)

private theorem box_622 : Fills 18 15 15 55 0 51 51 :=
  @Fills.splitA 9 9 15 15 28 27 0 26 25 24 27 (box_608) (box_621)

private theorem box_623 : Fills 18 29 15 106 0 0 99 :=
  @Fills.splitB 18 14 15 15 51 55 0 0 0 48 51 (box_595.swap23) (box_622)

private theorem box_624 : Fills 18 29 29 205 0 0 0 :=
  @Fills.splitC 18 29 14 15 99 106 0 0 0 0 0 (box_596) (box_623)

private theorem box_625 : Fills 4 4 5 1 3 7 6 :=
  check_sound (decodeTree 8 63 226488572098526280863479813522063924318769743898895850740764065474298880596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_626 : Fills 4 8 5 2 7 6 11 :=
  @Fills.splitB 4 4 4 5 1 1 4 3 6 5 6 (box_98.swap23) (box_625)

private theorem box_627 : Fills 5 4 5 2 3 8 6 :=
  check_sound (decodeTree 8 63 260605165585046304239328021142962772600694056513173335675404050010365359761533633808642644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_628 : Fills 5 8 5 2 7 8 14 :=
  @Fills.splitB 5 4 4 5 0 2 4 3 8 8 6 (box_44.swap12) (box_627)

private theorem box_629 : Fills 9 8 5 4 5 14 25 :=
  @Fills.splitA 4 5 8 5 2 2 5 6 8 11 14 (box_626) (box_628)

private theorem box_630 : Fills 9 15 5 8 9 10 46 :=
  @Fills.splitB 9 7 8 5 4 4 4 5 10 21 25 (box_364) (box_629)

private theorem box_631 : Fills 4 4 5 0 4 6 8 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211414778327068532090177671284614891015937681105940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_632 : Fills 4 4 5 2 3 4 6 :=
  check_sound (decodeTree 8 63 260605169323664388349102719054256131678362075481568292566297304500360363498814826131075604).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_633 : Fills 4 8 5 2 7 4 14 :=
  @Fills.splitB 4 4 4 5 0 2 4 3 4 8 6 (box_631) (box_632)

private theorem box_634 : Fills 5 3 5 3 1 9 2 :=
  check_sound (decodeTree 8 63 55078358271124212560545347008884836938196499121306349645477435757076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_635 : Fills 5 8 5 3 6 9 10 :=
  @Fills.splitB 5 3 5 5 3 0 1 5 9 2 8 (box_634) (box_362)

private theorem box_636 : Fills 9 8 5 5 4 13 24 :=
  @Fills.splitA 4 5 8 5 2 3 4 4 9 14 10 (box_633) (box_635)

private theorem box_637 : Fills 9 15 5 9 8 9 45 :=
  @Fills.splitB 9 7 8 5 4 5 4 4 9 21 24 (box_364) (box_636)

private theorem box_638 : Fills 18 15 5 17 0 19 91 :=
  @Fills.splitA 9 9 15 5 8 9 0 10 9 46 45 (box_630) (box_637)

private theorem box_639 : Fills 4 4 5 1 4 7 6 :=
  check_sound (decodeTree 8 63 17875009074803141455630112169019057170300253077316398024704210479431175590908457409484569782228988948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_640 : Fills 4 8 5 2 8 6 11 :=
  @Fills.splitB 4 4 4 5 1 1 4 4 6 6 5 (box_639) (box_98.swap23)

private theorem box_641 : Fills 5 4 5 1 3 9 8 :=
  check_sound (decodeTree 8 63 2043004829414684763096912172402134157085054558693970557378742539617464607576926844183204372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_642 : Fills 5 8 5 3 7 7 13 :=
  @Fills.splitB 5 4 4 5 2 1 4 3 7 5 8 (box_65.swap13.swap12) (box_641)

private theorem box_643 : Fills 9 8 5 5 5 13 24 :=
  @Fills.splitA 4 5 8 5 2 3 5 6 7 11 13 (box_640) (box_642)

private theorem box_644 : Fills 9 16 5 10 9 8 48 :=
  @Fills.splitB 9 8 8 5 5 5 4 5 8 24 24 (box_636) (box_643)

private theorem box_645 : Fills 5 8 5 2 8 8 13 :=
  @Fills.splitB 5 4 4 5 0 2 4 4 8 8 5 (box_44.swap12) (box_65.swap13.swap12)

private theorem box_646 : Fills 9 8 5 4 6 14 23 :=
  @Fills.splitA 4 5 8 5 2 2 6 6 8 10 13 (box_437) (box_645)

private theorem box_647 : Fills 9 16 5 9 10 9 47 :=
  @Fills.splitB 9 8 8 5 4 5 6 4 9 23 24 (box_646) (box_636)

private theorem box_648 : Fills 18 16 5 19 0 17 95 :=
  @Fills.splitA 9 9 16 5 10 9 0 8 9 48 47 (box_644) (box_647)

private theorem box_649 : Fills 18 31 5 36 0 0 186 :=
  @Fills.splitB 18 15 16 5 17 19 0 0 0 91 95 (box_638) (box_648)

private theorem box_650 : Fills 4 8 6 3 9 6 10 :=
  @Fills.splitB 4 4 4 6 2 1 5 4 6 4 6 (box_283.swap23) (box_368.swap23)

private theorem box_651 : Fills 9 8 6 6 6 15 22 :=
  @Fills.splitA 4 5 8 6 3 3 6 6 9 10 12 (box_650) (box_423.swap23)

private theorem box_652 : Fills 4 8 6 2 9 8 10 :=
  @Fills.splitB 4 4 4 6 1 1 3 6 8 6 4 (box_400.swap23) (box_489)

private theorem box_653 : Fills 5 4 6 2 5 10 5 :=
  check_sound (decodeTree 8 63 625299467261746593475844573662184111643828420058541049866147481795605975651039646033149583537167118336896306606684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_654 : Fills 5 8 6 3 8 9 13 :=
  @Fills.splitB 5 4 4 6 2 1 5 3 9 5 8 (box_653) (box_422.swap23)

private theorem box_655 : Fills 9 8 6 5 6 17 23 :=
  @Fills.splitA 4 5 8 6 2 3 6 8 9 10 13 (box_652) (box_654)

private theorem box_656 : Fills 9 8 12 11 12 32 17 :=
  @Fills.splitC 9 8 6 6 6 5 6 6 15 17 17 (box_651) (box_655)

private theorem box_657 : Fills 9 15 12 20 21 23 34 :=
  @Fills.splitB 9 7 8 12 9 11 9 12 23 17 17 (box_517.swap23) (box_656)

private theorem box_658 : Fills 9 7 12 11 10 32 13 :=
  @Fills.splitC 9 7 6 6 6 5 5 5 15 17 13 (box_302) (box_492)

private theorem box_659 : Fills 5 8 6 4 6 8 13 :=
  @Fills.splitB 5 4 4 6 1 3 3 3 8 8 5 (box_422.swap23) (box_20.swap12.swap13)

private theorem box_660 : Fills 9 8 6 7 3 15 23 :=
  @Fills.splitA 4 5 8 6 3 4 3 7 8 10 13 (box_401.swap23) (box_659)

private theorem box_661 : Fills 4 4 6 0 4 8 8 :=
  check_sound (decodeTree 8 63 662995185316292492681797328703971328114874434950952188112684291887476507736756479848661079955246009211915063299616698647580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_662 : Fills 4 8 6 1 9 7 14 :=
  @Fills.splitB 4 4 4 6 0 1 4 5 7 8 6 (box_661) (box_17.swap23)

private theorem box_663 : Fills 5 4 6 0 4 13 8 :=
  check_sound (decodeTree 16 63 4563694001381471871451704270926814970583964690839062698052120555322896338805744799175220384137468826587171056594482622663148818960975275003294515014394583495717905437590198566400351791898755124).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_664 : Fills 5 8 6 2 8 11 13 :=
  @Fills.splitB 5 4 4 6 0 2 4 4 11 8 5 (box_663) (box_339.swap23)

private theorem box_665 : Fills 9 8 6 3 7 18 27 :=
  @Fills.splitA 4 5 8 6 1 2 7 7 11 14 13 (box_662) (box_664)

private theorem box_666 : Fills 9 8 12 10 10 33 20 :=
  @Fills.splitC 9 8 6 6 7 3 3 7 15 18 20 (box_660) (box_665)

private theorem box_667 : Fills 9 15 12 21 20 22 33 :=
  @Fills.splitB 9 7 8 12 11 10 10 10 22 13 20 (box_658) (box_666)

private theorem box_668 : Fills 18 15 12 41 0 45 67 :=
  @Fills.splitA 9 9 15 12 20 21 0 23 22 34 33 (box_657) (box_667)

private theorem box_669 : Fills 4 6 4 0 6 4 12 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259442952862771120300091938864169117211).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_670 : Fills 4 6 7 0 9 8 12 :=
  @Fills.splitC 4 6 3 4 0 0 3 6 4 4 12 (box_243) (box_669)

private theorem box_671 : Fills 5 6 3 0 3 8 9 :=
  check_sound (decodeTree 8 63 113381943051631943615159939510816041872348998106005020712480417562998944275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_672 : Fills 5 6 4 3 3 7 6 :=
  check_sound (decodeTree 8 63 321997912511193472145359780100708272776246265499045543603956338074157185291388103902315794784747443241347975268090011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_673 : Fills 5 6 7 3 6 15 6 :=
  @Fills.splitC 5 6 3 4 0 3 3 3 8 7 6 (box_671) (box_672)

private theorem box_674 : Fills 9 6 7 3 6 23 18 :=
  @Fills.splitA 4 5 6 7 0 3 6 8 15 12 6 (box_670) (box_673)

private theorem box_675 : Fills 9 6 14 9 11 41 12 :=
  @Fills.splitC 9 6 7 7 3 6 6 5 23 18 12 (box_674) (box_302.swap23)

private theorem box_676 : Fills 9 4 4 1 1 14 16 :=
  check_sound (decodeTree 16 63 286475539679627936675647673207918833409004523218822121387789977094802968359477989047865333569191480159104738571734541093150706527917313684586360097352678846630415047198244061153781643620147266).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_677 : Fills 9 5 4 2 3 13 14 :=
  @Fills.splitA 4 5 5 4 1 1 3 5 8 7 7 (box_98) (box_438.swap23)

private theorem box_678 : Fills 9 9 4 3 4 12 30 :=
  @Fills.splitB 9 4 5 4 1 2 1 3 12 16 14 (box_676) (box_677)

private theorem box_679 : Fills 9 9 5 6 4 12 27 :=
  @Fills.splitB 9 4 5 5 3 3 3 1 12 9 18 (box_15) (box_169)

private theorem box_680 : Fills 5 4 5 1 3 7 9 :=
  check_sound (decodeTree 8 63 68185710210050804436220870550539255093651284474638706248150008934509841323515774660773719658516).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_681 : Fills 9 4 5 2 2 15 14 :=
  @Fills.splitA 4 5 4 5 1 1 2 8 7 5 9 (box_317.swap13.swap12) (box_680)

private theorem box_682 : Fills 9 9 5 6 5 11 27 :=
  @Fills.splitB 9 4 5 5 2 4 2 3 11 14 13 (box_681) (box_58)

private theorem box_683 : Fills 9 9 10 12 9 23 21 :=
  @Fills.splitC 9 9 5 5 6 6 4 5 12 11 21 (box_679) (box_682)

private theorem box_684 : Fills 9 9 14 15 13 35 18 :=
  @Fills.splitC 9 9 4 10 3 12 4 9 12 23 18 (box_678) (box_683)

private theorem box_685 : Fills 9 15 14 24 24 26 30 :=
  @Fills.splitB 9 6 9 14 9 15 11 13 26 12 18 (box_675) (box_684)

private theorem box_686 : Fills 18 15 14 48 0 52 60 :=
  @Fills.splitA 9 9 15 14 24 24 0 26 26 30 30 (box_685) (box_685)

private theorem box_687 : Fills 18 15 26 89 0 97 19 :=
  @Fills.splitC 18 15 12 14 41 48 0 0 45 52 19 (box_668) (box_686)

private theorem box_688 : Fills 4 8 8 4 10 10 8 :=
  @Fills.splitC 4 8 4 4 2 2 5 5 5 5 8 (box_603) (box_603)

private theorem box_689 : Fills 5 4 4 1 1 6 10 :=
  check_sound (decodeTree 8 63 7251471691753408886570266665437991335189410146830036874990042017742786807314).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_690 : Fills 5 8 4 2 6 5 15 :=
  @Fills.splitB 5 4 4 4 1 1 1 5 5 10 5 (box_689) (box_13.swap13)

private theorem box_691 : Fills 5 4 4 0 0 8 12 :=
  check_sound (decodeTree 8 63 140395225194485940631827727696488018197682360285727524412931027384044152082077946675302202798305331218).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_692 : Fills 5 8 4 1 5 7 16 :=
  @Fills.splitB 5 4 4 4 0 1 0 5 7 12 4 (box_691) (box_98.swap13.swap12)

private theorem box_693 : Fills 5 8 8 3 11 12 14 :=
  @Fills.splitC 5 8 4 4 2 1 6 5 5 7 14 (box_690) (box_692)

private theorem box_694 : Fills 9 8 8 7 7 22 22 :=
  @Fills.splitA 4 5 8 8 4 3 7 10 12 8 14 (box_688) (box_693)

private theorem box_695 : Fills 9 16 8 15 15 14 41 :=
  @Fills.splitB 9 8 8 8 8 7 8 7 14 19 22 (box_606) (box_694)

private theorem box_696 : Fills 9 8 8 8 8 20 20 :=
  @Fills.splitA 4 5 8 8 4 4 8 9 11 8 12 (box_604) (box_605.swap23)

private theorem box_697 : Fills 4 8 4 2 4 5 11 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677721804079931548226162078768364385831520011964508851040099680701355588448225266819667633264744578082152351588601558230438081571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_698 : Fills 4 8 4 2 6 4 11 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677727092527681870214953694071143333069113611940942304431432246679317024000502679692224336396923363610663367082539920458194220579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_699 : Fills 4 8 8 4 10 9 9 :=
  @Fills.splitC 4 8 4 4 2 2 4 6 5 4 9 (box_697) (box_698)

private theorem box_700 : Fills 9 8 8 7 7 21 23 :=
  @Fills.splitA 4 5 8 8 4 3 7 9 12 9 14 (box_699) (box_693)

private theorem box_701 : Fills 9 16 8 15 15 13 43 :=
  @Fills.splitB 9 8 8 8 8 7 8 7 13 20 23 (box_696) (box_700)

private theorem box_702 : Fills 18 16 8 30 0 27 84 :=
  @Fills.splitA 9 9 16 8 15 15 0 14 13 41 43 (box_695) (box_701)

private theorem box_703 : Fills 9 8 4 1 5 13 30 :=
  @Fills.splitA 4 5 8 4 0 1 5 6 7 14 16 (box_386) (box_692)

private theorem box_704 : Fills 4 8 5 2 6 7 10 :=
  @Fills.splitB 4 4 4 5 1 1 3 3 7 5 5 (box_317.swap13.swap12) (box_317.swap13.swap12)

private theorem box_705 : Fills 5 4 5 3 2 6 6 :=
  check_sound (decodeTree 8 63 1228324556638742781942379953945428993996749377519005535139061461064413650121342689387044875627377862449530745876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_706 : Fills 5 4 5 0 3 9 10 :=
  check_sound (decodeTree 8 63 8976891364540079594516620371606925955900564392411428189232448285400850703276811109805519636233789719060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_707 : Fills 5 8 5 3 5 6 16 :=
  @Fills.splitB 5 4 4 5 3 0 2 3 6 6 10 (box_705) (box_706)

private theorem box_708 : Fills 9 8 5 5 3 13 26 :=
  @Fills.splitA 4 5 8 5 2 3 3 7 6 10 16 (box_704) (box_707)

private theorem box_709 : Fills 9 8 9 6 8 26 25 :=
  @Fills.splitC 9 8 4 5 1 5 5 3 13 13 25 (box_703) (box_708)

private theorem box_710 : Fills 4 8 4 2 8 4 9 :=
  check_sound (decodeTree 8 63 1882352578593954872466035844954921796485909029215935242340094689882176508280866433233929121335260383025900090230418035206380743459114684567580025499990575542811912227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_711 : Fills 9 8 4 5 5 8 21 :=
  @Fills.splitA 4 5 8 4 2 3 5 4 4 9 12 (box_710) (box_545)

private theorem box_712 : Fills 4 8 5 3 7 4 11 :=
  @Fills.splitB 4 4 4 5 2 1 2 5 4 6 5 (box_100.swap12.swap13) (box_13)

private theorem box_713 : Fills 5 8 5 3 7 9 9 :=
  @Fills.splitB 5 3 5 5 3 0 2 5 9 1 8 (box_634.swap13) (box_362)

private theorem box_714 : Fills 9 8 5 6 4 13 20 :=
  @Fills.splitA 4 5 8 5 3 3 4 4 9 11 9 (box_712) (box_713)

private theorem box_715 : Fills 9 8 9 11 9 21 15 :=
  @Fills.splitC 9 8 4 5 5 6 5 4 8 13 15 (box_711) (box_714)

private theorem box_716 : Fills 9 16 9 17 17 15 40 :=
  @Fills.splitB 9 8 8 9 6 11 8 9 15 25 15 (box_709) (box_715)

private theorem box_717 : Fills 18 16 9 34 0 30 80 :=
  @Fills.splitA 9 9 16 9 17 17 0 15 15 40 40 (box_716) (box_716)

private theorem box_718 : Fills 4 8 5 0 8 6 16 :=
  @Fills.splitB 4 4 4 5 0 0 4 4 6 8 8 (box_631) (box_631)

private theorem box_719 : Fills 5 5 5 0 3 12 10 :=
  check_sound (decodeTree 8 63 36785585486361408212237675253107579286292258694880805874408172877396629641277141753901007366182859816161812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_720 : Fills 5 8 5 3 5 9 11 :=
  @Fills.splitB 5 3 5 5 3 0 2 3 9 1 10 (box_634.swap13) (box_719)

private theorem box_721 : Fills 9 8 5 3 5 15 27 :=
  @Fills.splitA 4 5 8 5 0 3 5 6 9 16 11 (box_718) (box_720)

private theorem box_722 : Fills 9 8 9 6 8 27 24 :=
  @Fills.splitC 9 8 4 5 3 3 3 5 12 15 24 (box_436) (box_721)

private theorem box_723 : Fills 4 8 4 2 6 5 9 :=
  check_sound (decodeTree 8 63 1882359611391448365256492497915385220607739398574652460805636559676150608608312202526136716316439026660746768185536215307487529603447315131658402066864757815623968291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_724 : Fills 9 8 4 4 4 11 22 :=
  @Fills.splitA 4 5 8 4 2 2 4 5 6 9 13 (box_723) (box_544)

private theorem box_725 : Fills 4 8 5 3 8 6 7 :=
  @Fills.splitB 4 4 4 5 2 1 5 3 6 2 5 (box_27.swap12.swap13) (box_317.swap13.swap12)

private theorem box_726 : Fills 5 4 5 0 4 9 9 :=
  check_sound (decodeTree 8 63 9643120521736725997021987714613061330500263422336560254485108413891437452490349305094001805473305348382692815892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_727 : Fills 5 8 5 3 8 6 13 :=
  @Fills.splitB 5 4 4 5 3 0 4 4 6 4 9 (box_131.swap23) (box_726)

private theorem box_728 : Fills 9 8 5 6 5 12 20 :=
  @Fills.splitA 4 5 8 5 3 3 5 6 6 7 13 (box_725) (box_727)

private theorem box_729 : Fills 9 8 9 10 9 23 16 :=
  @Fills.splitC 9 8 4 5 4 6 4 5 11 12 16 (box_724) (box_728)

private theorem box_730 : Fills 9 16 9 16 17 17 40 :=
  @Fills.splitB 9 8 8 9 6 10 8 9 17 24 16 (box_722) (box_729)

private theorem box_731 : Fills 5 8 4 4 4 5 10 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324239906558304510937071908305409067802095160495872042426255608481657964063896408954427928012818732546082709691823232210083).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_732 : Fills 9 8 4 6 2 9 21 :=
  @Fills.splitA 4 5 8 4 2 4 2 4 5 11 10 (box_698) (box_731)

private theorem box_733 : Fills 5 3 5 3 3 9 0 :=
  check_sound (decodeTree 8 63 55078358271124212560556767739908300098178123733435593667114154145300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_734 : Fills 5 8 5 3 8 9 8 :=
  @Fills.splitB 5 3 5 5 3 0 3 5 9 0 8 (box_733) (box_362)

private theorem box_735 : Fills 9 8 5 5 6 12 22 :=
  @Fills.splitA 4 5 8 5 2 3 6 3 9 14 8 (box_392) (box_734)

private theorem box_736 : Fills 9 8 9 11 8 21 16 :=
  @Fills.splitC 9 8 4 5 6 5 2 6 9 12 16 (box_732) (box_735)

private theorem box_737 : Fills 9 16 9 17 16 15 41 :=
  @Fills.splitB 9 8 8 9 6 11 8 8 15 25 16 (box_709) (box_736)

private theorem box_738 : Fills 18 16 9 33 0 32 81 :=
  @Fills.splitA 9 9 16 9 16 17 0 17 15 40 41 (box_730) (box_737)

private theorem box_739 : Fills 18 16 18 67 0 62 47 :=
  @Fills.splitC 18 16 9 9 34 33 0 0 30 32 47 (box_717) (box_738)

private theorem box_740 : Fills 18 16 26 97 0 89 17 :=
  @Fills.splitC 18 16 8 18 30 67 0 0 27 62 17 (box_702) (box_739)

private theorem box_741 : Fills 18 31 26 186 0 0 36 :=
  @Fills.splitB 18 15 16 26 89 97 0 0 0 19 17 (box_687) (box_740)

private theorem box_742 : Fills 18 31 31 222 0 0 0 :=
  @Fills.splitC 18 31 5 26 36 186 0 0 0 0 0 (box_649) (box_741)

private theorem box_743 : Fills 9 16 8 14 14 15 44 :=
  @Fills.splitB 9 8 8 8 7 7 7 7 15 22 22 (box_694) (box_694)

private theorem box_744 : Fills 4 8 4 2 6 5 11 :=
  check_sound (decodeTree 8 63 14785244374141335591157116937958781191864989819052014824759310114110078801004932603095332632433113342045276300929813900261061696469024413166038920356990731077359920739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_745 : Fills 4 8 8 4 12 9 9 :=
  @Fills.splitC 4 8 4 4 2 2 6 6 4 5 9 (box_698) (box_744)

private theorem box_746 : Fills 5 4 4 1 3 7 7 :=
  check_sound (decodeTree 8 63 2043004845803433580048275034224650350344539656490304049856411771887730223340204208616519186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_747 : Fills 5 8 4 2 6 6 14 :=
  @Fills.splitB 5 4 4 4 1 1 3 3 6 7 7 (box_746) (box_746)

private theorem box_748 : Fills 5 8 8 4 12 12 12 :=
  @Fills.splitC 5 8 4 4 2 2 6 6 6 6 12 (box_747) (box_747)

private theorem box_749 : Fills 9 8 8 8 8 21 21 :=
  @Fills.splitA 4 5 8 8 4 4 8 9 12 9 12 (box_745) (box_748)

private theorem box_750 : Fills 9 16 8 15 15 14 43 :=
  @Fills.splitB 9 8 8 8 8 7 8 7 14 21 22 (box_749) (box_694)

private theorem box_751 : Fills 9 16 16 29 29 29 29 :=
  @Fills.splitC 9 16 8 8 14 15 14 15 15 14 29 (box_743) (box_750)

private theorem box_752 : Fills 18 16 16 58 0 58 58 :=
  @Fills.splitA 9 9 16 16 29 29 0 29 29 29 29 (box_751) (box_751)

private theorem box_753 : Fills 4 8 2 1 1 3 12 :=
  check_sound (decodeTree 16 63 576034419240872885051761552700689288112596465678110924713163404999700802649526438950216046858145713619011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_754 : Fills 5 8 2 1 1 3 19 :=
  check_sound (decodeTree 16 63 162139265160241778284369204720569566227956912933091093720321570192003408319276209737366738530768158559824696067786276931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_755 : Fills 9 8 2 2 0 6 31 :=
  @Fills.splitA 4 5 8 2 1 1 0 3 3 12 19 (box_753) (box_754)

private theorem box_756 : Fills 4 8 2 1 3 3 8 :=
  check_sound (decodeTree 8 63 3784982228018023287010039023932788443822976056393044585431983419561276103836707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_757 : Fills 5 8 2 1 3 3 14 :=
  check_sound (decodeTree 8 63 260101043274348467928131309483058962324794190270219360361494514493772647824469597461509155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_758 : Fills 9 8 2 2 2 6 22 :=
  @Fills.splitA 4 5 8 2 1 1 2 3 3 8 14 (box_756) (box_757)

private theorem box_759 : Fills 9 16 2 4 2 4 53 :=
  @Fills.splitB 9 8 8 2 2 2 0 2 4 31 22 (box_755) (box_758)

private theorem box_760 : Fills 9 5 14 8 8 42 10 :=
  @Fills.splitC 9 5 7 7 4 4 4 4 21 21 10 (box_364.swap23) (box_364.swap23)

private theorem box_761 : Fills 4 4 7 0 4 10 8 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553323590675949036758466881123514104859717138562595566610138140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_762 : Fills 5 4 7 2 2 15 6 :=
  check_sound (decodeTree 8 63 5800598715197953972289697663168325737052941243403400638190044042242962361336828906319164285576951350675375900778189167650402491523676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_763 : Fills 9 4 7 2 2 25 14 :=
  @Fills.splitA 4 5 4 7 0 2 2 10 15 8 6 (box_761) (box_762)

private theorem box_764 : Fills 4 7 3 0 4 5 11 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292951158415520991968392490810684955).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_765 : Fills 4 7 7 1 10 10 10 :=
  @Fills.splitC 4 7 3 4 0 1 4 6 5 5 10 (box_764) (box_345)

private theorem box_766 : Fills 5 7 3 1 2 7 11 :=
  check_sound (decodeTree 8 63 7791547797819098196096447200132690209822488857029008523594783785381592515343456751707).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_767 : Fills 5 7 7 3 8 13 9 :=
  @Fills.splitC 5 7 3 4 1 2 2 6 7 6 9 (box_766) (box_409)

private theorem box_768 : Fills 9 7 7 4 7 23 19 :=
  @Fills.splitA 4 5 7 7 1 3 7 10 13 10 9 (box_765) (box_767)

private theorem box_769 : Fills 9 11 7 6 9 21 33 :=
  @Fills.splitB 9 4 7 7 2 4 2 7 21 14 19 (box_763) (box_768)

private theorem box_770 : Fills 9 11 7 11 10 12 28 :=
  @Fills.splitB 9 4 7 7 4 7 3 7 12 11 17 (box_373.swap23) (box_572)

private theorem box_771 : Fills 9 11 14 17 19 33 22 :=
  @Fills.splitC 9 11 7 7 6 11 9 10 21 12 22 (box_769) (box_770)

private theorem box_772 : Fills 9 16 14 25 27 25 32 :=
  @Fills.splitB 9 5 11 14 8 17 8 19 25 10 22 (box_760) (box_771)

private theorem box_773 : Fills 9 16 16 29 29 29 28 :=
  @Fills.splitC 9 16 2 14 4 25 2 27 4 25 28 (box_759) (box_772)

private theorem box_774 : Fills 18 16 16 58 0 58 57 :=
  @Fills.splitA 9 9 16 16 29 29 0 29 29 28 29 (box_773) (box_751)

private theorem box_775 : Fills 18 32 16 116 0 0 115 :=
  @Fills.splitB 18 16 16 16 58 58 0 0 0 58 57 (box_752) (box_774)

private theorem box_776 : Fills 18 16 16 58 0 57 57 :=
  @Fills.splitA 9 9 16 16 29 29 0 28 29 29 28 (box_773.swap23) (box_773)

private theorem box_777 : Fills 6 4 4 2 0 9 9 :=
  check_sound (decodeTree 8 63 3785067271334770993137173546346832969567784065083146262336324050106965199312986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_778 : Fills 6 4 4 1 2 10 8 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383596186593311850341213837595332444735668071674670996799464302478179002382642882150016594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_779 : Fills 6 8 4 3 2 8 17 :=
  @Fills.splitB 6 4 4 4 2 1 0 2 8 9 8 (box_777) (box_778)

private theorem box_780 : Fills 6 8 4 3 6 5 17 :=
  @Fills.splitB 6 4 4 4 2 1 2 4 5 9 8 (box_446.swap12) (box_103.swap12.swap13)

private theorem box_781 : Fills 6 8 8 6 8 13 14 :=
  @Fills.splitC 6 8 4 4 3 3 2 6 8 5 14 (box_779) (box_780)

private theorem box_782 : Fills 6 8 4 2 6 7 17 :=
  @Fills.splitB 6 4 4 4 1 1 2 4 7 10 7 (box_778.swap23) (box_103.swap13)

private theorem box_783 : Fills 6 4 4 2 2 8 7 :=
  check_sound (decodeTree 8 63 17874007592300917957189686909223506199214728272900720900677671824068399335107575338218469228710352922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_784 : Fills 6 4 4 1 2 9 9 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895368804617550556549604357747182806610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_785 : Fills 6 8 4 3 4 7 16 :=
  @Fills.splitB 6 4 4 4 2 1 2 2 7 7 9 (box_783) (box_784)

private theorem box_786 : Fills 6 8 8 5 10 14 14 :=
  @Fills.splitC 6 8 4 4 2 3 6 4 7 7 14 (box_782) (box_785)

private theorem box_787 : Fills 6 16 8 11 18 8 28 :=
  @Fills.splitB 6 8 8 8 6 5 8 10 8 14 14 (box_781) (box_786)

private theorem box_788 : Fills 6 4 4 1 0 10 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260246825067366323506293890673661721085705142665312652438197040210433253455442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_789 : Fills 6 8 4 2 2 9 19 :=
  @Fills.splitB 6 4 4 4 1 1 0 2 9 11 8 (box_788) (box_778)

private theorem box_790 : Fills 6 4 4 1 2 7 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338902863597483747176386573133859664978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_791 : Fills 6 8 4 2 6 6 19 :=
  @Fills.splitB 6 4 4 4 1 1 2 4 6 11 8 (box_790) (box_103.swap12.swap13)

private theorem box_792 : Fills 6 8 8 4 8 15 17 :=
  @Fills.splitC 6 8 4 4 2 2 2 6 9 6 17 (box_789) (box_791)

private theorem box_793 : Fills 6 8 4 2 4 9 16 :=
  @Fills.splitB 6 4 4 4 1 1 2 2 9 8 8 (box_778) (box_778)

private theorem box_794 : Fills 6 8 4 2 8 6 16 :=
  @Fills.splitB 6 4 4 4 1 1 4 4 6 8 8 (box_103.swap12.swap13) (box_103.swap12.swap13)

private theorem box_795 : Fills 6 8 8 4 12 15 14 :=
  @Fills.splitC 6 8 4 4 2 2 4 8 9 6 14 (box_793) (box_794)

private theorem box_796 : Fills 6 16 8 8 20 11 31 :=
  @Fills.splitB 6 8 8 8 4 4 8 12 11 17 14 (box_792) (box_795)

private theorem box_797 : Fills 6 16 16 19 38 19 20 :=
  @Fills.splitC 6 16 8 8 11 8 18 20 8 11 20 (box_787) (box_796)

private theorem box_798 : Fills 6 4 4 0 2 10 11 :=
  check_sound (decodeTree 8 63 662992972358834213327960593654472683968463865045608425855754529643780518661743328308687800660496034203671443851453687023122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_799 : Fills 6 8 4 1 4 9 20 :=
  @Fills.splitB 6 4 4 4 0 1 2 2 9 11 9 (box_798) (box_784)

private theorem box_800 : Fills 6 4 4 0 4 7 11 :=
  check_sound (decodeTree 8 63 17908650609655490858178742658789774606910684009957125216928532366010417808905656494025752953211213850).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_801 : Fills 6 8 4 1 8 6 20 :=
  @Fills.splitB 6 4 4 4 0 1 4 4 6 11 9 (box_800) (box_489.swap12.swap13)

private theorem box_802 : Fills 6 8 8 2 12 15 19 :=
  @Fills.splitC 6 8 4 4 1 1 4 8 9 6 19 (box_799) (box_801)

private theorem box_803 : Fills 6 4 4 2 0 10 8 :=
  check_sound (decodeTree 8 63 3785067271334770993137173546346832969567784065083225490498838316696359630654042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_804 : Fills 6 8 4 3 2 9 15 :=
  @Fills.splitB 6 4 4 4 2 1 0 2 9 8 7 (box_803) (box_790.swap23)

private theorem box_805 : Fills 6 8 4 3 6 6 15 :=
  @Fills.splitB 6 4 4 4 2 1 2 4 6 8 7 (box_783.swap23) (box_103.swap13)

private theorem box_806 : Fills 6 8 8 6 8 15 12 :=
  @Fills.splitC 6 8 4 4 3 3 2 6 9 6 12 (box_804) (box_805)

private theorem box_807 : Fills 12 8 8 8 6 30 31 :=
  @Fills.splitA 6 6 8 8 2 6 6 15 15 19 12 (box_802) (box_806)

private theorem box_808 : Fills 12 8 8 10 5 28 28 :=
  @Fills.splitA 6 6 8 8 5 5 5 14 14 14 14 (box_786) (box_786)

private theorem box_809 : Fills 12 16 8 18 11 20 59 :=
  @Fills.splitB 12 8 8 8 8 10 6 5 20 31 28 (box_807) (box_808)

private theorem box_810 : Fills 6 8 4 2 4 7 20 :=
  @Fills.splitB 6 4 4 4 1 1 2 2 7 10 10 (box_778.swap23) (box_778.swap23)

private theorem box_811 : Fills 6 4 4 0 2 8 13 :=
  check_sound (decodeTree 8 63 662992972358831864785375632704011052579771246144111594669062864410985271974223750658844386487389606394577672830801148524562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_812 : Fills 6 8 4 1 6 7 21 :=
  @Fills.splitB 6 4 4 4 0 1 2 4 7 13 8 (box_811) (box_103.swap12.swap13)

private theorem box_813 : Fills 6 8 8 3 10 14 19 :=
  @Fills.splitC 6 8 4 4 2 1 4 6 7 7 19 (box_810) (box_812)

private theorem box_814 : Fills 6 8 4 4 4 6 14 :=
  @Fills.splitB 6 4 4 4 2 2 2 2 6 7 7 (box_783) (box_783)

private theorem box_815 : Fills 6 8 8 7 6 15 11 :=
  @Fills.splitC 6 8 4 4 4 3 4 2 6 9 11 (box_814) (box_804)

private theorem box_816 : Fills 12 8 8 10 3 29 30 :=
  @Fills.splitA 6 6 8 8 3 7 3 14 15 19 11 (box_813) (box_815)

private theorem box_817 : Fills 6 8 8 5 10 15 13 :=
  @Fills.splitC 6 8 4 4 2 3 4 6 9 6 13 (box_793) (box_805)

private theorem box_818 : Fills 12 8 8 10 5 29 27 :=
  @Fills.splitA 6 6 8 8 5 5 5 14 15 14 13 (box_786) (box_817)

private theorem box_819 : Fills 12 16 8 20 8 19 57 :=
  @Fills.splitB 12 8 8 8 10 10 3 5 19 30 27 (box_816) (box_818)

private theorem box_820 : Fills 12 16 16 38 19 39 39 :=
  @Fills.splitC 12 16 8 8 18 20 11 8 20 19 39 (box_809) (box_819)

private theorem box_821 : Fills 18 16 16 57 0 58 59 :=
  @Fills.splitA 6 12 16 16 19 38 0 19 39 20 39 (box_797) (box_820)

private theorem box_822 : Fills 18 32 16 115 0 0 116 :=
  @Fills.splitB 18 16 16 16 58 57 0 0 0 57 59 (box_776) (box_821)

private theorem box_823 : Fills 18 32 32 231 0 0 0 :=
  @Fills.splitC 18 32 16 16 116 115 0 0 0 0 0 (box_775) (box_822)

private theorem box_824 : Fills 5 4 8 2 5 15 6 :=
  @Fills.splitC 5 4 4 4 1 1 2 3 8 7 6 (box_616) (box_746)

private theorem box_825 : Fills 9 4 8 4 3 25 11 :=
  @Fills.splitA 4 5 4 8 2 2 3 10 15 5 6 (box_603.swap23) (box_824)

private theorem box_826 : Fills 4 5 2 0 3 2 9 :=
  check_sound (decodeTree 8 63 91589205022306001389686143779150264469423735315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_827 : Fills 4 5 6 0 4 10 9 :=
  check_sound (decodeTree 8 63 173799629723653356897544968168429563820005127874853889169505621989011876049270169214499289234446309285530271790919789402246456852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_828 : Fills 4 5 8 0 7 12 9 :=
  @Fills.splitC 4 5 2 6 0 0 3 4 2 10 9 (box_826) (box_827)

private theorem box_829 : Fills 5 5 4 2 2 6 9 :=
  check_sound (decodeTree 8 63 8976888153448006837695002255885657952316794134782101976910485598209337060163792050320292262541005501011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_830 : Fills 5 5 4 2 1 7 9 :=
  check_sound (decodeTree 8 63 8961548029595961715328987786925442944891984924096459080515117272390456494672845547995238549500950328914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_831 : Fills 5 5 8 4 3 13 7 :=
  @Fills.splitC 5 5 4 4 2 2 2 1 6 7 7 (box_829) (box_830)

private theorem box_832 : Fills 9 5 8 4 3 25 16 :=
  @Fills.splitA 4 5 5 8 0 4 3 12 13 9 7 (box_828) (box_831)

private theorem box_833 : Fills 9 9 8 8 6 21 27 :=
  @Fills.splitB 9 4 5 8 4 4 3 3 21 11 16 (box_825) (box_832)

private theorem box_834 : Fills 9 17 8 16 14 13 46 :=
  @Fills.splitB 9 8 9 8 8 8 8 6 13 19 27 (box_606) (box_833)

private theorem box_835 : Fills 9 4 3 1 1 10 15 :=
  check_sound (decodeTree 16 63 52387095746015202194905192608835152121722743810912183345850015445597482410819324104445934605395115149767284228542289074996024610132191607049079655776322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_836 : Fills 9 5 3 2 2 9 14 :=
  check_sound (decodeTree 8 63 11489943637497586447937354710959058918514718270300409796765085749132938959079792699154642348827850417673217671499044005647353614297186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_837 : Fills 9 9 3 3 3 8 29 :=
  @Fills.splitB 9 4 5 3 1 2 1 2 8 15 14 (box_835) (box_836)

private theorem box_838 : Fills 9 4 6 2 2 20 14 :=
  @Fills.splitA 4 5 4 6 1 1 2 9 11 6 8 (box_400.swap23) (box_422.swap23)

private theorem box_839 : Fills 9 9 6 6 6 16 26 :=
  @Fills.splitB 9 4 5 6 2 4 2 4 16 14 12 (box_838) (box_234)

private theorem box_840 : Fills 9 9 9 9 9 24 23 :=
  @Fills.splitC 9 9 3 6 3 6 3 6 8 16 23 (box_837) (box_839)

private theorem box_841 : Fills 9 17 9 15 17 18 47 :=
  @Fills.splitB 9 8 9 9 6 9 8 9 18 24 23 (box_722) (box_840)

private theorem box_842 : Fills 9 17 17 31 31 31 31 :=
  @Fills.splitC 9 17 8 9 16 15 14 17 13 18 31 (box_834) (box_841)

private theorem box_843 : Fills 18 17 17 62 0 62 62 :=
  @Fills.splitA 9 9 17 17 31 31 0 31 31 31 31 (box_842) (box_842)

private theorem box_844 : Fills 18 34 17 124 0 0 124 :=
  @Fills.splitB 18 17 17 17 62 62 0 0 0 62 62 (box_843) (box_843)

private theorem box_845 : Fills 18 34 34 248 0 0 0 :=
  @Fills.splitC 18 34 17 17 124 124 0 0 0 0 0 (box_844) (box_844)

private theorem box_846 : Fills 4 4 8 1 6 11 6 :=
  check_sound (decodeTree 8 63 27391835153597079937845911947333314769323958865597559449536051686108506882185672246421547850221555478877291339451441746706533793140935231336915303632856612).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_847 : Fills 9 4 8 3 4 26 12 :=
  @Fills.splitA 4 5 4 8 1 2 4 11 15 6 6 (box_846) (box_824)

private theorem box_848 : Fills 5 5 8 2 6 15 8 :=
  @Fills.splitC 5 5 4 4 0 2 3 3 9 6 8 (box_127) (box_627.swap23)

private theorem box_849 : Fills 9 5 8 4 4 25 15 :=
  @Fills.splitA 4 5 5 8 2 2 4 10 15 7 8 (box_704.swap23) (box_848)

private theorem box_850 : Fills 9 9 8 7 8 22 27 :=
  @Fills.splitB 9 4 5 8 3 4 4 4 22 12 15 (box_847) (box_849)

private theorem box_851 : Fills 9 17 8 14 15 15 49 :=
  @Fills.splitB 9 8 9 8 7 7 7 8 15 22 27 (box_694) (box_850)

private theorem box_852 : Fills 9 8 4 4 4 10 25 :=
  @Fills.splitA 4 5 8 4 2 2 4 4 6 11 14 (box_698) (box_747)

private theorem box_853 : Fills 9 8 9 8 8 25 21 :=
  @Fills.splitC 9 8 4 5 4 4 4 4 10 15 21 (box_852) (box_849.swap23)

private theorem box_854 : Fills 9 4 4 2 2 12 12 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324239906558304510937071908305409067802945315270366268002988713044231001595991341528978546005756903660949109094438685735458).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_855 : Fills 5 5 4 1 3 7 10 :=
  check_sound (decodeTree 8 63 260101043007506490536396320654824482729765496999579119155296040291529724843084163221901843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_856 : Fills 9 5 4 2 2 12 18 :=
  @Fills.splitA 4 5 5 4 1 1 2 5 7 8 10 (box_317.swap12) (box_855)

private theorem box_857 : Fills 9 9 4 4 4 10 30 :=
  @Fills.splitB 9 4 5 4 2 2 2 2 10 12 18 (box_854) (box_856)

private theorem box_858 : Fills 9 4 5 2 0 17 16 :=
  check_sound (decodeTree 16 63 19595855679433899787417362870650702685065308902796811770799048319806102241754389379076276233382528610208813281056224568437169161685665910589993808200422953064830892455771378396256238181742053724546170946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_859 : Fills 4 5 5 2 4 8 4 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192694192421985677510211476351955980666780836102465187204693932899394374907833237956576276).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_860 : Fills 9 5 5 2 4 17 14 :=
  @Fills.splitA 4 5 5 5 2 0 4 8 9 4 10 (box_859) (box_132.swap23)

private theorem box_861 : Fills 9 9 5 4 4 15 30 :=
  @Fills.splitB 9 4 5 5 2 2 0 4 15 16 14 (box_858) (box_860)

private theorem box_862 : Fills 9 9 9 8 8 25 26 :=
  @Fills.splitC 9 9 4 5 4 4 4 4 10 15 26 (box_857) (box_861)

private theorem box_863 : Fills 9 17 9 16 16 17 47 :=
  @Fills.splitB 9 8 9 9 8 8 8 8 17 21 26 (box_853) (box_862)

private theorem box_864 : Fills 9 17 17 30 31 32 33 :=
  @Fills.splitC 9 17 8 9 14 16 15 16 15 17 33 (box_851) (box_863)

private theorem box_865 : Fills 9 4 8 4 4 26 9 :=
  @Fills.splitA 4 5 4 8 2 2 4 11 15 4 5 (box_698.swap23) (box_690.swap23)

private theorem box_866 : Fills 4 5 4 1 2 6 8 :=
  check_sound (decodeTree 8 63 2043019417394770134424923162256131938877759857724834256149774577173822505868488121824977491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_867 : Fills 4 5 8 2 4 12 7 :=
  @Fills.splitC 4 5 4 4 1 1 2 2 6 6 7 (box_866) (box_866)

private theorem box_868 : Fills 5 5 4 1 2 7 11 :=
  check_sound (decodeTree 8 63 130630915423506039044805253155728248418262143019559219780110262654063492157186755566485721619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_869 : Fills 5 5 8 2 4 14 10 :=
  @Fills.splitC 5 5 4 4 1 1 2 2 7 7 10 (box_868) (box_868)

private theorem box_870 : Fills 9 5 8 4 2 26 17 :=
  @Fills.splitA 4 5 5 8 2 2 2 12 14 7 10 (box_867) (box_869)

private theorem box_871 : Fills 9 9 8 8 6 22 26 :=
  @Fills.splitB 9 4 5 8 4 4 4 2 22 9 17 (box_865) (box_870)

private theorem box_872 : Fills 9 17 8 15 13 15 47 :=
  @Fills.splitB 9 8 9 8 7 8 7 6 15 21 26 (box_700.swap23) (box_871)

private theorem box_873 : Fills 4 4 5 0 3 7 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976069934463691918075671279413093212909400878300723743325085453890068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_874 : Fills 9 4 5 2 1 16 15 :=
  @Fills.splitA 4 5 4 5 0 2 1 7 9 8 7 (box_873) (box_830.swap23)

private theorem box_875 : Fills 4 5 5 1 6 7 6 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334916790734828525661464663204133195005202760047992092180).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_876 : Fills 5 5 5 2 5 8 7 :=
  check_sound (decodeTree 8 63 11489943637497586447937354710959058918514718270300409796765085749132925615066961388342657996589750778988071740198225865223805707334740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_877 : Fills 9 5 5 3 4 15 13 :=
  @Fills.splitA 4 5 5 5 1 2 4 7 8 6 7 (box_875) (box_876)

private theorem box_878 : Fills 9 9 5 5 5 13 28 :=
  @Fills.splitB 9 4 5 5 2 3 1 4 13 15 13 (box_874) (box_877)

private theorem box_879 : Fills 9 9 9 8 9 25 25 :=
  @Fills.splitC 9 9 4 5 3 5 4 5 12 13 25 (box_678) (box_878)

private theorem box_880 : Fills 9 17 9 16 17 17 46 :=
  @Fills.splitB 9 8 9 9 8 8 8 9 17 21 25 (box_853) (box_879)

private theorem box_881 : Fills 9 17 17 31 30 32 31 :=
  @Fills.splitC 9 17 8 9 15 16 13 17 15 17 31 (box_872) (box_880)

private theorem box_882 : Fills 18 17 17 61 0 64 64 :=
  @Fills.splitA 9 9 17 17 30 31 0 32 32 33 31 (box_864) (box_881)

private theorem box_883 : Fills 4 5 8 2 5 11 7 :=
  @Fills.splitC 4 5 4 4 1 1 2 3 6 5 7 (box_866) (box_317.swap12)

private theorem box_884 : Fills 5 5 4 1 2 8 10 :=
  check_sound (decodeTree 8 63 2042507505941139717872003566107868893390996355596781497800452416387756542698455651295256595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_885 : Fills 5 5 8 2 5 15 9 :=
  @Fills.splitC 5 5 4 4 1 1 2 3 8 7 9 (box_884) (box_855)

private theorem box_886 : Fills 9 5 8 4 3 26 16 :=
  @Fills.splitA 4 5 5 8 2 2 3 11 15 7 9 (box_883) (box_885)

private theorem box_887 : Fills 9 9 8 8 7 22 25 :=
  @Fills.splitB 9 4 5 8 4 4 4 3 22 9 16 (box_865) (box_886)

private theorem box_888 : Fills 9 9 9 9 8 24 24 :=
  @Fills.splitC 9 9 4 5 3 6 4 4 12 12 24 (box_678) (box_679)

private theorem box_889 : Fills 9 9 17 17 15 46 16 :=
  @Fills.splitC 9 9 8 9 8 9 7 8 22 24 16 (box_887) (box_888)

private theorem box_890 : Fills 18 9 17 32 0 93 34 :=
  @Fills.splitA 9 9 9 17 15 17 0 47 46 18 16 (box_841.swap23) (box_889)

private theorem box_891 : Fills 18 18 17 64 0 61 68 :=
  @Fills.splitB 18 9 9 17 32 32 0 0 61 34 34 (box_890) (box_890)

private theorem box_892 : Fills 18 35 17 125 0 0 132 :=
  @Fills.splitB 18 17 18 17 61 64 0 0 0 64 68 (box_882) (box_891)

private theorem box_893 : Fills 4 5 5 2 4 7 5 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334914170991716362325277823218012265098440571235062100564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_894 : Fills 9 5 5 2 4 16 15 :=
  @Fills.splitA 4 5 5 5 2 0 4 7 9 5 10 (box_893) (box_132.swap23)

private theorem box_895 : Fills 9 9 5 4 5 14 30 :=
  @Fills.splitB 9 4 5 5 2 2 1 4 14 15 15 (box_874) (box_894)

private theorem box_896 : Fills 9 9 9 8 9 24 26 :=
  @Fills.splitC 9 9 4 5 4 4 4 5 10 14 26 (box_857) (box_895)

private theorem box_897 : Fills 4 5 6 0 5 8 10 :=
  check_sound (decodeTree 8 63 42970595148771534382100355886418840928531429325655509075692631445542769260277269830702529119909009904847376276339412404133916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_898 : Fills 5 5 6 2 3 13 7 :=
  check_sound (decodeTree 8 63 42391994346311751438979849337957960485505696180871149974257144966534663994629251601755600993129665976218516828611097462924380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_899 : Fills 9 5 6 2 3 21 17 :=
  @Fills.splitA 4 5 5 6 0 2 3 8 13 10 7 (box_897) (box_898)

private theorem box_900 : Fills 9 9 6 6 5 17 26 :=
  @Fills.splitB 9 4 5 6 4 2 2 3 17 9 17 (box_340.swap23) (box_899)

private theorem box_901 : Fills 9 9 9 9 8 25 23 :=
  @Fills.splitC 9 9 3 6 3 6 3 5 8 17 23 (box_837) (box_900)

private theorem box_902 : Fills 18 9 9 17 0 49 49 :=
  @Fills.splitA 9 9 9 9 8 9 0 24 25 26 23 (box_896) (box_901)

private theorem box_903 : Fills 18 18 9 34 0 32 98 :=
  @Fills.splitB 18 9 9 9 17 17 0 0 32 49 49 (box_902) (box_902)

private theorem box_904 : Fills 18 18 18 68 0 64 64 :=
  @Fills.splitC 18 18 9 9 34 34 0 0 32 32 64 (box_903) (box_903)

private theorem box_905 : Fills 18 35 18 132 0 0 125 :=
  @Fills.splitB 18 17 18 18 64 68 0 0 0 61 64 (box_891.swap23) (box_904)

private theorem box_906 : Fills 18 35 35 257 0 0 0 :=
  @Fills.splitC 18 35 17 18 125 132 0 0 0 0 0 (box_892) (box_905)

private theorem box_907 : Fills 4 4 8 0 4 12 8 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562553322902085980538559190994476401020245709480322988506952131620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_908 : Fills 5 4 8 2 2 16 7 :=
  check_sound (decodeTree 16 63 22696930614099143916760832065103869121211440124363695304457391608260587478582208582293736721661050758620769638389397493028037892859206382436416777132054721702377672431879216076265744387746882229231356339050264064327946564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_909 : Fills 9 4 8 2 2 28 15 :=
  @Fills.splitA 4 5 4 8 0 2 2 12 16 8 7 (box_907) (box_908)

private theorem box_910 : Fills 9 9 8 5 7 25 30 :=
  @Fills.splitB 9 4 5 8 2 3 2 5 25 15 15 (box_909) (box_721.swap23)

private theorem box_911 : Fills 9 4 3 2 1 8 13 :=
  check_sound (decodeTree 8 63 9647817530768724375303262118053533089612182023802401409922553277446080583076906206971997510658694508664270215266).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_912 : Fills 9 5 3 1 2 9 19 :=
  check_sound (decodeTree 16 63 57601913279429927232077455516900677045038938936207527301562695533666122740526139292648127268615785515105246252969673003220513757375529614731504664897598086096564290).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_913 : Fills 9 9 3 3 3 7 32 :=
  @Fills.splitB 9 4 5 3 2 1 1 2 7 13 19 (box_911) (box_912)

private theorem box_914 : Fills 9 4 6 3 1 18 14 :=
  @Fills.splitA 4 5 4 6 1 2 1 9 9 6 8 (box_400.swap23) (box_466.swap23)

private theorem box_915 : Fills 9 5 6 3 4 18 15 :=
  @Fills.splitA 4 5 5 6 1 2 4 7 11 8 7 (box_352.swap23) (box_342.swap23)

private theorem box_916 : Fills 9 9 6 6 5 15 29 :=
  @Fills.splitB 9 4 5 6 3 3 1 4 15 14 15 (box_914) (box_915)

private theorem box_917 : Fills 9 9 9 9 8 22 26 :=
  @Fills.splitC 9 9 3 6 3 6 3 5 7 15 26 (box_913) (box_916)

private theorem box_918 : Fills 9 9 17 14 15 47 21 :=
  @Fills.splitC 9 9 8 9 5 9 7 8 25 22 21 (box_910) (box_917)

private theorem box_919 : Fills 5 4 8 3 3 15 5 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817552551798575952829854520473576491893375138146645785253065782445574241292495511562693327642005958482485659022850259953860043940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_920 : Fills 9 4 8 5 1 26 10 :=
  @Fills.splitA 4 5 4 8 2 3 1 11 15 5 5 (box_697.swap23) (box_919)

private theorem box_921 : Fills 5 5 3 1 1 7 8 :=
  check_sound (decodeTree 8 63 402536054193269610885654829508891779774333130135335181300243).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_922 : Fills 5 5 5 0 5 11 9 :=
  check_sound (decodeTree 8 63 2913144578595237406807221866797789430683940602422465518187959798725410698677768877535150670207526851184918602757724148795655294254991378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_923 : Fills 5 5 8 1 6 18 8 :=
  @Fills.splitC 5 5 3 5 1 0 1 5 7 11 8 (box_921) (box_922)

private theorem box_924 : Fills 9 5 8 1 6 30 17 :=
  @Fills.splitA 4 5 5 8 0 1 6 12 18 9 8 (box_828) (box_923)

private theorem box_925 : Fills 9 9 8 6 7 25 27 :=
  @Fills.splitB 9 4 5 8 5 1 1 6 25 10 17 (box_920) (box_924)

private theorem box_926 : Fills 9 4 4 1 1 15 15 :=
  check_sound (decodeTree 8 63 1882401905408968357078423865086439777817557840246365676824879226253108865904062730395631853335824550854808287178418470178406466955235454716261169004047024106601283106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_927 : Fills 9 9 4 3 3 13 30 :=
  @Fills.splitB 9 4 5 4 1 2 1 2 13 15 15 (box_926) (box_681.swap23)

private theorem box_928 : Fills 9 9 9 9 7 25 24 :=
  @Fills.splitC 9 9 4 5 3 6 3 4 13 12 24 (box_927) (box_679)

private theorem box_929 : Fills 9 9 17 15 14 50 18 :=
  @Fills.splitC 9 9 8 9 6 9 7 7 25 25 18 (box_925) (box_928)

private theorem box_930 : Fills 18 9 17 29 0 97 39 :=
  @Fills.splitA 9 9 9 17 14 15 0 47 50 21 18 (box_918) (box_929)

private theorem box_931 : Fills 18 9 17 32 0 94 34 :=
  @Fills.splitA 9 9 9 17 16 16 0 47 47 17 17 (box_863.swap23) (box_863.swap23)

private theorem box_932 : Fills 18 18 17 61 0 65 73 :=
  @Fills.splitB 18 9 9 17 29 32 0 0 65 39 34 (box_930) (box_931)

private theorem box_933 : Fills 5 5 8 2 6 18 6 :=
  @Fills.splitC 5 5 4 4 1 1 3 3 9 9 6 (box_680.swap23) (box_680.swap23)

private theorem box_934 : Fills 9 5 8 4 4 28 13 :=
  @Fills.splitA 4 5 5 8 2 2 4 10 18 7 6 (box_704.swap23) (box_933)

private theorem box_935 : Fills 4 5 4 2 0 6 7 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231821269659028135537481099759797228184174492213244828446256839737775636499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_936 : Fills 4 5 8 3 3 11 6 :=
  @Fills.splitC 4 5 4 4 2 1 0 3 6 5 6 (box_935) (box_317.swap12)

private theorem box_937 : Fills 5 5 8 0 6 18 10 :=
  @Fills.splitC 5 5 4 4 0 0 3 3 9 9 10 (box_127) (box_127)

private theorem box_938 : Fills 9 5 8 3 3 29 16 :=
  @Fills.splitA 4 5 5 8 3 0 3 11 18 6 10 (box_936) (box_937)

private theorem box_939 : Fills 9 10 8 7 7 25 29 :=
  @Fills.splitB 9 5 5 8 4 3 4 3 25 13 16 (box_934) (box_938)

private theorem box_940 : Fills 9 10 9 11 11 20 25 :=
  @Fills.splitB 9 2 8 9 4 7 2 9 20 2 23 (box_382) (box_441)

private theorem box_941 : Fills 9 10 17 18 18 45 18 :=
  @Fills.splitC 9 10 8 9 7 11 7 11 25 20 18 (box_939) (box_940)

private theorem box_942 : Fills 18 10 17 36 0 90 36 :=
  @Fills.splitA 9 9 10 17 18 18 0 45 45 18 18 (box_941) (box_941)

private theorem box_943 : Fills 18 19 17 65 0 61 75 :=
  @Fills.splitB 18 9 10 17 29 36 0 0 61 39 36 (box_930) (box_942)

private theorem box_944 : Fills 18 37 17 126 0 0 148 :=
  @Fills.splitB 18 18 19 17 61 65 0 0 0 73 75 (box_932) (box_943)

private theorem box_945 : Fills 9 4 2 1 1 5 15 :=
  check_sound (decodeTree 16 63 576034385205452459943732906994887223916481790315526345552654236372647237696341040716422403733927625236546).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_946 : Fills 9 5 2 1 1 5 21 :=
  check_sound (decodeTree 16 63 765681712760407294852035011281945227588289627761198682280991720280021901457494847203143903996582311632089129376293690523341910781400673099842).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_947 : Fills 9 9 2 2 2 4 36 :=
  @Fills.splitB 9 4 5 2 1 1 1 1 4 15 21 (box_945) (box_946)

private theorem box_948 : Fills 9 4 2 1 1 7 11 :=
  check_sound (decodeTree 8 63 3784968332538096989805932891008841163114522734627125337094242966051753814517282).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_949 : Fills 9 5 2 1 1 7 16 :=
  check_sound (decodeTree 8 63 1228324556638704399861986714746972924555898442482172234332295940608404054386635403830085993576306303289302575138).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_950 : Fills 9 9 2 2 2 6 27 :=
  @Fills.splitB 9 4 5 2 1 1 1 1 6 11 16 (box_948) (box_949)

private theorem box_951 : Fills 18 9 2 4 0 10 63 :=
  @Fills.splitA 9 9 9 2 2 2 0 4 6 36 27 (box_947) (box_950)

private theorem box_952 : Fills 18 18 2 8 0 6 126 :=
  @Fills.splitB 18 9 9 2 4 4 0 0 6 63 63 (box_951) (box_951)

private theorem box_953 : Fills 4 8 4 2 3 6 10 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501679154747405112965129765658760853691652238338257036588649840245616747125483107463987158174916153081409987619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_954 : Fills 4 8 8 4 8 11 8 :=
  @Fills.splitC 4 8 4 4 2 2 3 5 6 5 8 (box_953) (box_603)

private theorem box_955 : Fills 5 8 3 1 3 5 17 :=
  check_sound (decodeTree 8 63 616886987732507965534774492411717194868487906998830305129617015882880561939898967076299352464694367021414562231843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_956 : Fills 5 3 5 1 2 8 6 :=
  check_sound (decodeTree 8 63 6292450694681187186622347542739643827695998146562400859666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_957 : Fills 5 8 5 1 7 8 17 :=
  @Fills.splitB 5 3 5 5 1 0 2 5 8 6 11 (box_956) (box_922.swap23)

private theorem box_958 : Fills 5 8 8 2 10 13 16 :=
  @Fills.splitC 5 8 3 5 1 1 3 7 5 8 16 (box_955) (box_957)

private theorem box_959 : Fills 9 8 8 6 6 24 24 :=
  @Fills.splitA 4 5 8 8 4 2 6 11 13 8 16 (box_954) (box_958)

private theorem box_960 : Fills 9 8 16 12 12 48 18 :=
  @Fills.splitC 9 8 8 8 6 6 6 6 24 24 18 (box_959) (box_959)

private theorem box_961 : Fills 18 8 16 24 0 96 36 :=
  @Fills.splitA 9 9 8 16 12 12 0 48 48 18 18 (box_960) (box_960)

private theorem box_962 : Fills 8 5 4 0 1 16 18 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798062095919401196432247201763756563973022575263038173165686422476881441483504065635074826261474977783093348003840115928934769130547591416453153272279803726509694975976716992578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_963 : Fills 4 5 4 0 5 4 10 :=
  check_sound (decodeTree 8 63 29729732293623996318416437502443671919353259297184455153527347925229954409317395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_964 : Fills 8 5 4 1 4 9 17 :=
  @Fills.splitA 4 4 5 4 0 1 4 4 5 10 7 (box_963) (box_98)

private theorem box_965 : Fills 8 5 8 1 5 25 17 :=
  @Fills.splitC 8 5 4 4 0 1 1 4 16 9 17 (box_962) (box_964)

private theorem box_966 : Fills 4 5 4 1 2 5 9 :=
  check_sound (decodeTree 8 63 17874474947451059753861343942423271656308966241491579212968866095184665319059817165336489542661325331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_967 : Fills 8 5 4 2 1 14 13 :=
  @Fills.splitA 4 4 5 4 1 1 1 5 9 9 4 (box_966) (box_391.swap23)

private theorem box_968 : Fills 8 5 8 5 5 21 10 :=
  @Fills.splitC 8 5 4 4 2 3 1 4 14 7 10 (box_967) (box_545.swap12)

private theorem box_969 : Fills 8 10 8 6 10 20 27 :=
  @Fills.splitB 8 5 5 8 1 5 5 5 20 17 10 (box_965) (box_968)

private theorem box_970 : Fills 8 4 4 0 2 14 14 :=
  check_sound (decodeTree 8 63 14785237344990818229560773047377635042272593573222053459409998455828133775649180324233422318862625273693928108134751079155060086748071352877977334303995162001324736034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_971 : Fills 8 4 4 2 1 11 12 :=
  check_sound (decodeTree 8 63 27391835153597079937845911947333314769323958865597559449536043341931717509177267714398841167187659805566312979011105332332407819777698283577734735925476386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_972 : Fills 8 4 8 2 3 25 12 :=
  @Fills.splitC 8 4 4 4 0 2 2 1 14 11 12 (box_970) (box_971)

private theorem box_973 : Fills 4 6 4 1 2 6 10 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717582259924782066424177812451288070894189628096838163396823106593363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_974 : Fills 4 6 4 1 2 8 7 :=
  check_sound (decodeTree 8 63 140360047035844129543070617614382904551189877195942086478701640927885086943563874827809531884445766227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_975 : Fills 8 6 4 2 1 14 17 :=
  @Fills.splitA 4 4 6 4 1 1 1 6 8 10 7 (box_973) (box_974)

private theorem box_976 : Fills 8 6 4 3 4 8 16 :=
  @Fills.splitA 4 4 6 4 2 1 4 4 4 7 9 (box_283) (box_489.swap23)

private theorem box_977 : Fills 8 6 8 5 5 22 14 :=
  @Fills.splitC 8 6 4 4 2 3 1 4 14 8 14 (box_975) (box_976)

private theorem box_978 : Fills 8 10 8 7 8 20 26 :=
  @Fills.splitB 8 4 6 8 2 5 3 5 20 12 14 (box_972) (box_977)

private theorem box_979 : Fills 8 10 16 13 18 40 20 :=
  @Fills.splitC 8 10 8 8 6 7 10 8 20 20 20 (box_969) (box_978)

private theorem box_980 : Fills 5 5 8 0 7 17 10 :=
  @Fills.splitC 5 5 4 4 0 0 4 3 8 9 10 (box_44.swap13.swap12) (box_127)

private theorem box_981 : Fills 10 5 8 4 3 30 17 :=
  @Fills.splitA 5 5 5 8 4 0 3 13 17 7 10 (box_831) (box_980)

private theorem box_982 : Fills 5 5 8 4 4 12 7 :=
  @Fills.splitC 5 5 4 4 2 2 2 2 6 6 7 (box_829) (box_829)

private theorem box_983 : Fills 10 5 8 5 3 29 15 :=
  @Fills.splitA 5 5 5 8 4 1 3 12 17 7 8 (box_982) (box_957.swap23)

private theorem box_984 : Fills 10 10 8 9 6 25 32 :=
  @Fills.splitB 10 5 5 8 4 5 3 3 25 17 15 (box_981) (box_983)

private theorem box_985 : Fills 10 4 8 4 2 29 13 :=
  @Fills.splitA 5 5 4 8 1 3 2 14 15 8 5 (box_389.swap23) (box_919)

private theorem box_986 : Fills 10 6 8 5 5 28 19 :=
  @Fills.splitA 5 5 6 8 2 3 5 13 15 11 8 (box_664.swap23) (box_467)

private theorem box_987 : Fills 10 10 8 9 7 24 32 :=
  @Fills.splitB 10 4 6 8 4 5 2 5 24 13 19 (box_985) (box_986)

private theorem box_988 : Fills 10 10 16 18 13 49 23 :=
  @Fills.splitC 10 10 8 8 9 9 6 7 25 24 23 (box_984) (box_987)

private theorem box_989 : Fills 18 10 16 31 0 89 43 :=
  @Fills.splitA 8 10 10 16 13 18 0 40 49 20 23 (box_979) (box_988)

private theorem box_990 : Fills 18 18 16 55 0 65 79 :=
  @Fills.splitB 18 8 10 16 24 31 0 0 65 36 43 (box_961) (box_989)

private theorem box_991 : Fills 18 18 18 63 0 71 71 :=
  @Fills.splitC 18 18 2 16 8 55 0 0 6 65 71 (box_952) (box_990)

private theorem box_992 : Fills 18 18 20 71 0 77 63 :=
  @Fills.splitC 18 18 2 18 8 63 0 0 6 71 63 (box_952) (box_991)

private theorem box_993 : Fills 9 9 10 8 8 30 26 :=
  @Fills.splitC 9 9 5 5 4 4 4 4 15 15 26 (box_861) (box_861)

private theorem box_994 : Fills 18 9 10 16 0 60 52 :=
  @Fills.splitA 9 9 9 10 8 8 0 30 30 26 26 (box_993) (box_993)

private theorem box_995 : Fills 9 2 5 1 0 18 8 :=
  check_sound (decodeTree 16 63 661066843753581370498998781557464300444797314791472027713930425232635906476748959092630280983420061345921249994764955451458).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_996 : Fills 9 3 5 0 2 19 12 :=
  check_sound (decodeTree 8 63 535432874876388608281853389567839085479946156122559015636851398394222166807140978169355135185428).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_997 : Fills 9 5 5 1 2 18 20 :=
  @Fills.splitB 9 2 3 5 1 0 0 2 18 8 12 (box_995) (box_996)

private theorem box_998 : Fills 4 5 5 4 3 7 1 :=
  check_sound (decodeTree 8 63 5050845897661587575747375171361672648138710747692049018094457781056569965277070972807752974126442417439300716572816468).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_999 : Fills 9 5 5 4 3 15 11 :=
  @Fills.splitA 4 5 5 5 4 0 3 7 8 1 10 (box_998) (box_31)

private theorem box_1000 : Fills 9 10 5 5 5 14 31 :=
  @Fills.splitB 9 5 5 5 1 4 2 3 14 20 11 (box_997) (box_999)

private theorem box_1001 : Fills 9 10 10 10 10 28 26 :=
  @Fills.splitC 9 10 5 5 5 5 5 5 14 14 26 (box_1000) (box_1000)

private theorem box_1002 : Fills 18 10 10 20 0 56 52 :=
  @Fills.splitA 9 9 10 10 10 10 0 28 28 26 26 (box_1001) (box_1001)

private theorem box_1003 : Fills 18 19 10 36 0 40 104 :=
  @Fills.splitB 18 9 10 10 16 20 0 0 40 52 52 (box_994) (box_1002)

private theorem box_1004 : Fills 9 4 2 0 0 8 20 :=
  check_sound (decodeTree 16 63 2583038226081284228611665013439743993367106147942369941395703452059740490436487598138578321693246830483014930940149907522).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1005 : Fills 9 5 2 0 2 8 16 :=
  check_sound (decodeTree 8 63 9643120521736724994388833141550633264425797863310833975140787165364557574452012217973206524529189024493113829410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1006 : Fills 9 9 2 0 2 8 36 :=
  @Fills.splitB 9 4 5 2 0 0 0 2 8 20 16 (box_1004) (box_1005)

private theorem box_1007 : Fills 4 4 8 2 6 7 6 :=
  check_sound (decodeTree 8 63 27444119946155422348731153437339766839791218730586238593991707459049448653395175313733003859556588916256626530281301692130941279220286931029817260270835236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1008 : Fills 5 4 8 4 4 12 4 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324245225829141060887743695164903257732600625266679607821169944912167596940966278005932525737687289027520957215998485292196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1009 : Fills 9 4 8 6 2 19 10 :=
  @Fills.splitA 4 5 4 8 2 4 2 7 12 6 4 (box_1007) (box_1008)

private theorem box_1010 : Fills 2 5 8 0 9 6 4 :=
  check_sound (decodeTree 8 63 35407190535271607610797302212757499751617150747632224333215910210573635191340200353063194549558035492).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1011 : Fills 7 5 8 3 6 16 13 :=
  @Fills.splitC 7 5 4 4 2 1 3 3 7 9 13 (box_578.swap12.swap13) (box_318.swap12)

private theorem box_1012 : Fills 9 5 8 3 6 22 17 :=
  @Fills.splitA 2 7 5 8 0 3 6 6 16 4 13 (box_1010) (box_1011)

private theorem box_1013 : Fills 9 9 8 9 8 16 27 :=
  @Fills.splitB 9 4 5 8 6 3 2 6 16 10 17 (box_1009) (box_1012)

private theorem box_1014 : Fills 9 9 10 9 10 24 27 :=
  @Fills.splitC 9 9 2 8 0 9 2 8 8 16 27 (box_1006) (box_1013)

private theorem box_1015 : Fills 5 4 5 1 4 11 5 :=
  check_sound (decodeTree 8 63 9099339083618581755691973394052012408667857398485310093561566139729349235242234172910350615510684099092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1016 : Fills 9 4 5 2 3 18 10 :=
  @Fills.splitA 4 5 4 5 1 1 3 7 11 5 5 (box_98.swap23) (box_1015)

private theorem box_1017 : Fills 9 5 5 3 1 17 16 :=
  @Fills.splitA 4 5 5 5 3 0 1 7 10 5 11 (box_167.swap23) (box_168)

private theorem box_1018 : Fills 9 9 5 5 4 15 26 :=
  @Fills.splitB 9 4 5 5 2 3 3 1 15 10 16 (box_1016) (box_1017)

private theorem box_1019 : Fills 5 5 5 2 6 9 5 :=
  check_sound (decodeTree 8 63 3129371524467895648612408954922593808422419936199318025924921941857127454366666231038040206501370031570725085689647000617776043119849042910749844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1020 : Fills 9 5 5 3 5 16 10 :=
  @Fills.splitA 4 5 5 5 1 2 5 7 9 5 5 (box_110.swap23) (box_1019)

private theorem box_1021 : Fills 9 9 5 5 5 14 26 :=
  @Fills.splitB 9 4 5 5 2 3 0 5 14 16 10 (box_858) (box_1020)

private theorem box_1022 : Fills 9 9 10 10 9 29 21 :=
  @Fills.splitC 9 9 5 5 5 5 4 5 15 14 21 (box_1018) (box_1021)

private theorem box_1023 : Fills 18 9 10 19 0 53 48 :=
  @Fills.splitA 9 9 9 10 9 10 0 24 29 27 21 (box_1014) (box_1022)

private theorem box_1024 : Fills 4 5 5 1 2 7 9 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620917187392770145108793115099263374458407045772647071583861281547557642716168212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1025 : Fills 9 5 5 1 2 17 21 :=
  @Fills.splitA 4 5 5 5 1 0 2 7 10 9 12 (box_1024) (box_719.swap23)

private theorem box_1026 : Fills 9 10 5 5 5 13 33 :=
  @Fills.splitB 9 5 5 5 1 4 2 3 13 21 12 (box_1025) (box_32)

private theorem box_1027 : Fills 9 10 5 4 8 12 34 :=
  @Fills.splitB 9 5 5 5 2 2 4 4 12 17 17 (box_860.swap23) (box_860.swap23)

private theorem box_1028 : Fills 9 10 10 9 13 25 29 :=
  @Fills.splitC 9 10 5 5 5 4 5 8 13 12 29 (box_1026) (box_1027)

private theorem box_1029 : Fills 9 5 5 3 4 16 12 :=
  @Fills.splitA 4 5 5 5 1 2 4 7 9 6 6 (box_875) (box_1019.swap13)

private theorem box_1030 : Fills 9 10 5 6 5 13 29 :=
  @Fills.splitB 9 5 5 5 3 3 1 4 13 17 12 (box_1017.swap23) (box_1029)

private theorem box_1031 : Fills 9 10 5 7 4 12 28 :=
  @Fills.splitB 9 5 5 5 4 3 3 1 12 11 17 (box_999) (box_1017.swap23)

private theorem box_1032 : Fills 9 10 10 13 9 25 22 :=
  @Fills.splitC 9 10 5 5 6 7 5 4 13 12 22 (box_1030) (box_1031)

private theorem box_1033 : Fills 18 10 10 22 0 50 51 :=
  @Fills.splitA 9 9 10 10 9 13 0 25 25 29 22 (box_1028) (box_1032)

private theorem box_1034 : Fills 18 19 10 41 0 31 99 :=
  @Fills.splitB 18 9 10 10 19 22 0 0 31 48 51 (box_1023) (box_1033)

private theorem box_1035 : Fills 18 19 20 77 0 71 63 :=
  @Fills.splitC 18 19 10 10 36 41 0 0 40 31 63 (box_1003) (box_1034)

private theorem box_1036 : Fills 18 37 20 148 0 0 126 :=
  @Fills.splitB 18 18 19 20 71 77 0 0 0 63 63 (box_992) (box_1035)

private theorem box_1037 : Fills 18 37 37 274 0 0 0 :=
  @Fills.splitC 18 37 17 20 126 148 0 0 0 0 0 (box_944) (box_1036)

private theorem box_1038 : Fills 9 4 4 2 2 11 13 :=
  check_sound (decodeTree 8 63 1882352700846399862400614950280249566013799324245225829141060887743695164903257733450780041173833397903049474740634473061210580482793250587506623670773570303030819362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1039 : Fills 5 5 4 1 2 6 12 :=
  check_sound (decodeTree 8 63 9647817530505646198399614315954544693095187472223599069504895417501897449271995388541802651171347348743262913555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1040 : Fills 9 5 4 2 1 11 21 :=
  @Fills.splitA 4 5 5 4 1 1 1 5 6 9 12 (box_966) (box_1039)

private theorem box_1041 : Fills 9 9 4 4 3 9 34 :=
  @Fills.splitB 9 4 5 4 2 2 2 1 9 13 21 (box_1038) (box_1040)

private theorem box_1042 : Fills 9 17 4 8 7 5 60 :=
  @Fills.splitB 9 8 9 4 4 4 4 3 5 26 34 (box_865.swap23) (box_1041)

private theorem box_1043 : Fills 9 9 4 4 5 11 25 :=
  @Fills.splitB 9 4 5 4 2 2 2 3 11 11 14 (box_1038.swap23) (box_677)

private theorem box_1044 : Fills 9 17 4 7 8 8 52 :=
  @Fills.splitB 9 8 9 4 3 4 3 5 8 27 25 (box_436) (box_1043)

private theorem box_1045 : Fills 18 17 4 15 0 13 112 :=
  @Fills.splitA 9 9 17 4 8 7 0 5 8 60 52 (box_1042) (box_1044)

private theorem box_1046 : Fills 4 4 7 0 3 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481451929869528123507455941118468992138656639889744432145451305994822242844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1047 : Fills 4 8 7 1 9 10 13 :=
  @Fills.splitB 4 4 4 7 0 1 3 6 10 8 5 (box_1046) (box_345.swap23)

private theorem box_1048 : Fills 5 8 7 4 6 10 14 :=
  @Fills.splitB 5 4 4 7 2 2 3 3 10 7 7 (box_459.swap23) (box_459.swap23)

private theorem box_1049 : Fills 9 8 7 5 5 20 27 :=
  @Fills.splitA 4 5 8 7 1 4 5 10 10 13 14 (box_1047) (box_1048)

private theorem box_1050 : Fills 9 8 14 10 10 40 22 :=
  @Fills.splitC 9 8 7 7 5 5 5 5 20 20 22 (box_1049) (box_1049)

private theorem box_1051 : Fills 4 5 6 1 5 9 7 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967633141598481194493899987950148036931869806873518869837976036177377053198779547433949125864319887941945372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1052 : Fills 5 5 6 1 5 9 11 :=
  check_sound (decodeTree 8 63 763669187109955101858502736397823939900744819013423230481513658163533663806614090839591774401522691761049671853371477837165750222014139749395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1053 : Fills 9 5 6 2 4 18 18 :=
  @Fills.splitA 4 5 5 6 1 1 4 9 9 7 11 (box_1051) (box_1052)

private theorem box_1054 : Fills 9 9 6 6 6 14 29 :=
  @Fills.splitB 9 4 5 6 4 2 2 4 14 11 18 (box_414.swap23) (box_1053)

private theorem box_1055 : Fills 9 9 14 11 13 39 24 :=
  @Fills.splitC 9 9 6 8 6 5 6 7 14 25 24 (box_1054) (box_910)

private theorem box_1056 : Fills 9 17 14 21 23 29 46 :=
  @Fills.splitB 9 8 9 14 10 11 10 13 29 22 24 (box_1050) (box_1055)

private theorem box_1057 : Fills 9 7 2 1 2 6 25 :=
  check_sound (decodeTree 16 63 1017764662711674854388235146057736867078223370112496907838699852081520332250434839435229933555674845038135818136682200810413218743391182642823102826461312040779746923878377529410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1058 : Fills 4 7 3 1 4 5 7 :=
  check_sound (decodeTree 8 63 3792304332126074029754117517589569488634125000592619977081691335911583164999195).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1059 : Fills 5 7 3 1 4 3 17 :=
  check_sound (decodeTree 8 63 17874474817303558078128683862807929111710866957762897994696822560494774319130697711443259555815450139).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1060 : Fills 9 7 3 2 3 8 24 :=
  @Fills.splitA 4 5 7 3 1 1 3 5 3 7 17 (box_1058) (box_1059)

private theorem box_1061 : Fills 4 7 3 1 1 5 11 :=
  check_sound (decodeTree 8 63 17908650870873527107673561474173063776855750060960683795629744883488943490582472960023674182244589595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1062 : Fills 4 7 4 2 1 6 10 :=
  check_sound (decodeTree 8 63 84407608886450191791890875028249104980264558905496241182617346992482897579316806636087955858399892303482275995895024214043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1063 : Fills 4 7 7 3 2 11 9 :=
  @Fills.splitC 4 7 3 4 1 2 1 1 5 6 9 (box_1061) (box_1062)

private theorem box_1064 : Fills 5 7 3 0 0 9 14 :=
  check_sound (decodeTree 8 63 5050863932120080713510870373383603738575348860796845370042020359165911547881317454349744165712230885865650684724600859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1065 : Fills 5 7 7 2 3 16 12 :=
  @Fills.splitC 5 7 3 4 0 2 0 3 9 7 12 (box_1064) (box_459)

private theorem box_1066 : Fills 9 7 7 5 0 27 21 :=
  @Fills.splitA 4 5 7 7 3 2 0 11 16 9 12 (box_1063) (box_1065)

private theorem box_1067 : Fills 9 7 10 7 3 35 19 :=
  @Fills.splitC 9 7 3 7 2 5 3 0 8 27 19 (box_1060) (box_1066)

private theorem box_1068 : Fills 9 7 12 8 5 41 18 :=
  @Fills.splitC 9 7 2 10 1 7 2 3 6 35 18 (box_1057) (box_1067)

private theorem box_1069 : Fills 9 7 14 9 7 47 17 :=
  @Fills.splitC 9 7 2 12 1 8 2 5 6 41 17 (box_1057) (box_1068)

private theorem box_1070 : Fills 2 3 7 2 0 5 1 :=
  check_sound (decodeTree 8 63 91611810660650676851865941559060653317592326236).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1071 : Fills 7 3 7 0 2 21 10 :=
  check_sound (decodeTree 16 63 3433446327850234486335167744135453504914771475403529479652135378119842946055094483299957634962923280322476072144530101467215991350215107297113539022984314899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1072 : Fills 9 3 7 2 0 26 11 :=
  @Fills.splitA 2 7 3 7 2 0 0 5 21 1 10 (box_1070) (box_1071)

private theorem box_1073 : Fills 4 7 3 1 5 4 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378408556585776608801444212721137179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1074 : Fills 4 7 7 3 9 10 6 :=
  @Fills.splitC 4 7 3 4 1 2 5 4 4 6 6 (box_1073) (box_313)

private theorem box_1075 : Fills 5 7 7 2 10 13 10 :=
  @Fills.splitC 5 7 3 4 1 1 2 8 7 6 10 (box_766) (box_410)

private theorem box_1076 : Fills 9 7 7 5 7 23 16 :=
  @Fills.splitA 4 5 7 7 3 2 7 10 13 6 10 (box_1074) (box_1075)

private theorem box_1077 : Fills 9 10 7 7 7 21 27 :=
  @Fills.splitB 9 3 7 7 2 5 0 7 21 11 16 (box_1072) (box_1076)

private theorem box_1078 : Fills 9 10 14 14 14 42 20 :=
  @Fills.splitC 9 10 7 7 7 7 7 7 21 21 20 (box_1077) (box_1077)

private theorem box_1079 : Fills 9 17 14 23 21 33 37 :=
  @Fills.splitB 9 7 10 14 9 14 7 14 33 17 20 (box_1069) (box_1078)

private theorem box_1080 : Fills 18 17 14 44 0 62 83 :=
  @Fills.splitA 9 9 17 14 21 23 0 29 33 46 37 (box_1056) (box_1079)

private theorem box_1081 : Fills 18 17 18 59 0 75 68 :=
  @Fills.splitC 18 17 4 14 15 44 0 0 13 62 68 (box_1045) (box_1080)

private theorem box_1082 : Fills 18 19 18 67 0 67 74 :=
  @Fills.splitB 18 2 17 18 8 59 0 0 67 6 68 (box_952.swap23) (box_1081)

private theorem box_1083 : Fills 18 9 9 16 0 51 51 :=
  @Fills.splitA 9 9 9 9 8 8 0 26 25 25 26 (box_862.swap23) (box_862)

private theorem box_1084 : Fills 18 9 18 32 0 102 35 :=
  @Fills.splitC 18 9 9 9 16 16 0 0 51 51 35 (box_1083) (box_1083)

private theorem box_1085 : Fills 4 5 4 0 2 8 8 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470616010070776165109796057619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1086 : Fills 5 5 4 1 1 7 12 :=
  check_sound (decodeTree 8 63 8976888153448006837695002255885657952316794134782104596663588489949947747314654966370977840334480433171).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1087 : Fills 9 5 4 1 1 15 20 :=
  @Fills.splitA 4 5 5 4 0 1 1 8 7 8 12 (box_1085) (box_1086)

private theorem box_1088 : Fills 4 5 5 0 5 6 10 :=
  check_sound (decodeTree 8 63 9099377463533823278420625909849246724300824123746245682507030696478860800083199378363630482112989741076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1089 : Fills 5 5 5 2 3 8 9 :=
  check_sound (decodeTree 8 63 398614108503771945529842939893945947672476131140318845598059361970857505620059916610461170858672150008313174790727801176355367418040555693257300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1090 : Fills 9 5 5 2 3 14 19 :=
  @Fills.splitA 4 5 5 5 0 2 3 6 8 10 9 (box_1088) (box_1089)

private theorem box_1091 : Fills 9 5 9 3 4 29 18 :=
  @Fills.splitC 9 5 4 5 1 2 1 3 15 14 18 (box_1087) (box_1090)

private theorem box_1092 : Fills 9 5 4 3 2 11 15 :=
  @Fills.splitA 4 5 5 4 1 2 2 5 6 7 8 (box_98) (box_627.swap23)

private theorem box_1093 : Fills 5 5 5 2 4 8 8 :=
  check_sound (decodeTree 8 63 5800598715777915575451958864780986152945511767581995556271604089797296714176510403959308798612675481266757145435358422159124110885908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1094 : Fills 9 5 5 4 2 14 14 :=
  @Fills.splitA 4 5 5 5 2 2 2 6 8 6 8 (box_22.swap12) (box_1093)

private theorem box_1095 : Fills 9 5 9 7 4 25 11 :=
  @Fills.splitC 9 5 4 5 3 4 2 2 11 14 11 (box_1092) (box_1094)

private theorem box_1096 : Fills 9 10 9 10 8 22 29 :=
  @Fills.splitB 9 5 5 9 3 7 4 4 22 18 11 (box_1091) (box_1095)

private theorem box_1097 : Fills 9 10 9 8 10 26 28 :=
  @Fills.splitB 9 5 5 9 4 4 5 5 26 14 14 (box_895.swap23) (box_895.swap23)

private theorem box_1098 : Fills 18 10 9 18 0 48 57 :=
  @Fills.splitA 9 9 10 9 10 8 0 22 26 29 28 (box_1096) (box_1097)

private theorem box_1099 : Fills 9 10 9 8 9 26 29 :=
  @Fills.splitB 9 5 5 9 4 4 4 5 26 15 14 (box_861.swap23) (box_895.swap23)

private theorem box_1100 : Fills 9 5 4 2 2 13 17 :=
  @Fills.splitA 4 5 5 4 1 1 2 6 7 7 10 (box_625.swap23) (box_855)

private theorem box_1101 : Fills 4 5 5 1 4 7 8 :=
  check_sound (decodeTree 8 63 4685686361218381896126374874425359032628458316713558660722217499470625548140120937690693931141747429717012).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1102 : Fills 9 5 5 3 2 16 16 :=
  @Fills.splitA 4 5 5 5 1 2 2 7 9 8 8 (box_1101) (box_1089.swap23)

private theorem box_1103 : Fills 9 5 9 5 4 29 14 :=
  @Fills.splitC 9 5 4 5 2 3 2 2 13 16 14 (box_1100) (box_1102)

private theorem box_1104 : Fills 9 10 9 9 8 25 29 :=
  @Fills.splitB 9 5 5 9 4 5 4 4 25 15 14 (box_861.swap23) (box_1103)

private theorem box_1105 : Fills 18 10 9 17 0 51 58 :=
  @Fills.splitA 9 9 10 9 8 9 0 26 25 29 29 (box_1099) (box_1104)

private theorem box_1106 : Fills 18 10 18 35 0 99 40 :=
  @Fills.splitC 18 10 9 9 18 17 0 0 48 51 40 (box_1098) (box_1105)

private theorem box_1107 : Fills 18 19 18 67 0 67 75 :=
  @Fills.splitB 18 9 10 18 32 35 0 0 67 35 40 (box_1084) (box_1106)

private theorem box_1108 : Fills 18 38 18 134 0 0 149 :=
  @Fills.splitB 18 19 19 18 67 67 0 0 0 74 75 (box_1082) (box_1107)

private theorem box_1109 : Fills 9 4 5 1 2 19 14 :=
  @Fills.splitA 4 5 4 5 0 1 2 7 12 8 6 (box_873) (box_1039.swap23)

private theorem box_1110 : Fills 9 5 5 1 2 19 19 :=
  @Fills.splitA 4 5 5 5 1 0 2 7 12 9 10 (box_1024) (box_719)

private theorem box_1111 : Fills 9 9 5 2 4 18 33 :=
  @Fills.splitB 9 4 5 5 1 1 2 2 18 14 19 (box_1109) (box_1110)

private theorem box_1112 : Fills 9 4 5 3 3 14 10 :=
  @Fills.splitA 4 5 4 5 1 2 3 6 8 5 5 (box_13) (box_65.swap13.swap12)

private theorem box_1113 : Fills 9 5 5 3 1 14 19 :=
  check_sound (decodeTree 8 63 14778088406463556454495954361546915962540434932575740350627866138116046733379403310968206547950498100533852018025494928290991460615806419530590577737169811603823684186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1114 : Fills 9 9 5 6 4 11 29 :=
  @Fills.splitB 9 4 5 5 3 3 3 1 11 10 19 (box_1112) (box_1113)

private theorem box_1115 : Fills 9 9 10 8 8 29 27 :=
  @Fills.splitC 9 9 5 5 2 6 4 4 18 11 27 (box_1111) (box_1114)

private theorem box_1116 : Fills 18 9 10 16 0 59 53 :=
  @Fills.splitA 9 9 9 10 8 8 0 30 29 26 27 (box_993) (box_1115)

private theorem box_1117 : Fills 9 10 5 4 3 17 33 :=
  @Fills.splitB 9 5 5 5 1 3 2 1 17 18 15 (box_997.swap23) (box_169.swap23)

private theorem box_1118 : Fills 9 10 5 6 7 10 31 :=
  @Fills.splitB 9 5 5 5 2 4 4 3 10 17 14 (box_860.swap23) (box_32.swap23)

private theorem box_1119 : Fills 9 10 10 10 10 27 27 :=
  @Fills.splitC 9 10 5 5 4 6 3 7 17 10 27 (box_1117) (box_1118)

private theorem box_1120 : Fills 18 10 10 20 0 55 53 :=
  @Fills.splitA 9 9 10 10 10 10 0 28 27 26 27 (box_1001) (box_1119)

private theorem box_1121 : Fills 18 19 10 36 0 39 106 :=
  @Fills.splitB 18 9 10 10 16 20 0 0 39 53 53 (box_1116) (box_1120)

private theorem box_1122 : Fills 5 4 5 1 4 10 6 :=
  check_sound (decodeTree 8 63 68183927825932120261419617594843579754166618182843149540885955525845191336682882129230545110036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1123 : Fills 9 4 5 2 3 17 11 :=
  @Fills.splitA 4 5 4 5 1 1 3 7 10 5 6 (box_98.swap23) (box_1122)

private theorem box_1124 : Fills 9 9 5 5 4 14 28 :=
  @Fills.splitB 9 4 5 5 2 3 3 1 14 11 17 (box_1123) (box_1017.swap23)

private theorem box_1125 : Fills 9 9 10 10 8 28 23 :=
  @Fills.splitC 9 9 5 5 5 5 4 4 14 14 23 (box_1124) (box_1124)

private theorem box_1126 : Fills 18 9 10 18 0 56 49 :=
  @Fills.splitA 9 9 9 10 8 10 0 28 28 26 23 (box_1097.swap23) (box_1125)

private theorem box_1127 : Fills 4 5 5 0 4 8 9 :=
  check_sound (decodeTree 8 63 8976888153448737902852761785353010516317173721509529920505970134423022801309700122940937269922706859540).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1128 : Fills 5 5 5 2 2 9 9 :=
  check_sound (decodeTree 8 63 161712624917261969005807582409877032082600842407023973311653962895369301768051519407767620757226701397008898881586049620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1129 : Fills 9 5 5 2 2 17 18 :=
  @Fills.splitA 4 5 5 5 0 2 2 8 9 9 9 (box_1127) (box_1128)

private theorem box_1130 : Fills 4 5 5 1 5 7 7 :=
  check_sound (decodeTree 8 63 84571527233660029248404031561137399919009741411037072796941782021887711169607089386548840115203128850200473584145615405588).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1131 : Fills 5 5 5 2 4 9 8 :=
  check_sound (decodeTree 8 63 398603688583569436444376046827982291610762484212854639526205270877119423035317365238464839523057183987057647754282530754395839476119877441926228).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1132 : Fills 9 5 5 3 3 16 15 :=
  @Fills.splitA 4 5 5 5 1 2 3 7 9 7 8 (box_1130) (box_1131)

private theorem box_1133 : Fills 9 10 5 5 5 14 33 :=
  @Fills.splitB 9 5 5 5 2 3 2 3 14 18 15 (box_1129) (box_1132)

private theorem box_1134 : Fills 9 10 10 10 10 27 28 :=
  @Fills.splitC 9 10 5 5 5 5 5 5 14 13 28 (box_1133) (box_1026)

private theorem box_1135 : Fills 18 10 10 20 0 54 55 :=
  @Fills.splitA 9 9 10 10 10 10 0 27 27 28 27 (box_1134) (box_1119)

private theorem box_1136 : Fills 18 19 10 38 0 36 104 :=
  @Fills.splitB 18 9 10 10 18 20 0 0 36 49 55 (box_1126) (box_1135)

private theorem box_1137 : Fills 18 19 20 74 0 75 68 :=
  @Fills.splitC 18 19 10 10 36 38 0 0 39 36 68 (box_1121) (box_1136)

private theorem box_1138 : Fills 18 10 10 20 0 54 54 :=
  @Fills.splitA 9 9 10 10 10 10 0 27 27 27 27 (box_1119) (box_1119)

private theorem box_1139 : Fills 18 19 10 38 0 36 103 :=
  @Fills.splitB 18 9 10 10 18 20 0 0 36 49 54 (box_1126) (box_1138)

private theorem box_1140 : Fills 4 5 5 1 7 6 6 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334916789992659720691780560125929504650580009601003530260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1141 : Fills 9 5 5 3 5 14 12 :=
  @Fills.splitA 4 5 5 5 1 2 5 6 8 6 6 (box_1140) (box_35.swap23)

private theorem box_1142 : Fills 9 10 5 6 6 11 31 :=
  @Fills.splitB 9 5 5 5 3 3 1 5 11 19 12 (box_1113) (box_1141)

private theorem box_1143 : Fills 9 10 10 10 9 28 27 :=
  @Fills.splitC 9 10 5 5 4 6 3 6 17 11 27 (box_1117) (box_1142)

private theorem box_1144 : Fills 4 5 5 0 5 8 8 :=
  check_sound (decodeTree 8 63 662833794084482827574361517233164585984471185085749453767838819277082688570157162279972071946002842538084828192324524294676).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1145 : Fills 9 5 5 2 3 17 16 :=
  @Fills.splitA 4 5 5 5 0 2 3 8 9 8 8 (box_1144) (box_1089.swap23)

private theorem box_1146 : Fills 9 10 5 4 5 15 34 :=
  @Fills.splitB 9 5 5 5 2 2 2 3 15 18 16 (box_1129) (box_1145)

private theorem box_1147 : Fills 9 10 10 9 10 28 29 :=
  @Fills.splitC 9 10 5 5 4 5 5 5 15 13 29 (box_1146) (box_1026)

private theorem box_1148 : Fills 18 10 10 19 0 56 56 :=
  @Fills.splitA 9 9 10 10 10 9 0 28 28 27 29 (box_1143) (box_1147)

private theorem box_1149 : Fills 18 19 10 37 0 38 104 :=
  @Fills.splitB 18 9 10 10 18 19 0 0 38 48 56 (box_1098.swap23) (box_1148)

private theorem box_1150 : Fills 18 19 20 75 0 74 66 :=
  @Fills.splitC 18 19 10 10 38 37 0 0 36 38 66 (box_1139) (box_1149)

private theorem box_1151 : Fills 18 38 20 149 0 0 134 :=
  @Fills.splitB 18 19 19 20 74 75 0 0 0 68 66 (box_1137) (box_1150)

private theorem box_1152 : Fills 18 38 38 283 0 0 0 :=
  @Fills.splitC 18 38 18 20 134 149 0 0 0 0 0 (box_1108) (box_1151)

private theorem box_1153 : Fills 9 3 4 0 1 17 12 :=
  check_sound (decodeTree 8 63 130630404483571446299995766280180697486670114678740332997359695219329015095287647598843411994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1154 : Fills 9 3 5 3 2 9 9 :=
  check_sound (decodeTree 8 63 9281502554946174826265691027007935555239363639499497596056697806786292178462169878486928884490009620141666).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1155 : Fills 9 3 9 3 3 26 9 :=
  @Fills.splitC 9 3 4 5 0 3 1 2 17 9 9 (box_1153) (box_1154)

private theorem box_1156 : Fills 18 3 9 6 0 55 17 :=
  @Fills.splitA 9 9 3 9 3 3 0 29 26 8 9 (box_837.swap23) (box_1155)

private theorem box_1157 : Fills 9 3 5 3 0 15 9 :=
  check_sound (decodeTree 8 63 662670196355931124468896095277810107003972465091012713813923786013666215175252194014475286974625079965622663185286581349410).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1158 : Fills 9 3 5 0 1 22 12 :=
  check_sound (decodeTree 16 63 204646238413842121227710353278552073202644925063138002085314556063785483192439384473747566205114968245689254574577483498264917621068875915007818858532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1159 : Fills 9 3 10 3 1 37 9 :=
  @Fills.splitC 9 3 5 5 3 0 0 1 15 22 9 (box_1157) (box_1158)

private theorem box_1160 : Fills 9 3 6 0 2 26 11 :=
  check_sound (decodeTree 16 63 661218108353622053314783569452337563950228017524980873103805177688635407141897237559005747288124537566384309579450058776626).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1161 : Fills 9 3 10 1 3 41 10 :=
  @Fills.splitC 9 3 4 6 1 0 1 2 15 26 10 (box_835.swap23) (box_1160)

private theorem box_1162 : Fills 18 3 10 4 0 78 19 :=
  @Fills.splitA 9 9 3 10 3 1 0 37 41 9 10 (box_1159) (box_1161)

private theorem box_1163 : Fills 18 3 19 10 0 133 13 :=
  @Fills.splitC 18 3 9 10 6 4 0 0 55 78 13 (box_1156) (box_1162)

private theorem box_1164 : Fills 9 2 9 0 1 36 9 :=
  check_sound (decodeTree 32 63 9076308218314391844122690699066493043450764562469006836731005720305659405428298828784345326746630138421616697748397929730487632421027372108871283213286178365645660842657168357229145891482195639504485910903931217926723343591307298253559318496646316295103436792390128595890549555332).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1165 : Fills 9 8 4 5 1 12 22 :=
  @Fills.splitA 4 5 8 4 2 3 1 5 7 11 11 (box_697) (box_435)

private theorem box_1166 : Fills 4 8 5 1 8 6 13 :=
  @Fills.splitB 4 4 4 5 0 1 3 5 6 8 5 (box_873) (box_13)

private theorem box_1167 : Fills 9 8 5 4 5 15 23 :=
  @Fills.splitA 4 5 8 5 1 3 5 6 9 13 10 (box_1166) (box_635)

private theorem box_1168 : Fills 9 8 9 9 6 27 18 :=
  @Fills.splitC 9 8 4 5 5 4 1 5 12 15 18 (box_1165) (box_1167)

private theorem box_1169 : Fills 9 10 9 9 7 27 27 :=
  @Fills.splitB 9 2 8 9 0 9 1 6 27 9 18 (box_1164) (box_1168)

private theorem box_1170 : Fills 9 12 9 9 9 27 35 :=
  @Fills.splitB 9 2 10 9 0 9 2 7 27 8 27 (box_1006.swap23) (box_1169)

private theorem box_1171 : Fills 4 7 4 0 4 4 17 :=
  check_sound (decodeTree 8 63 45560530140144237376254118424624568301642462933602006433248527129812224740271301825059852240688462627588064700394229411388177729090587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1172 : Fills 9 7 4 1 3 13 29 :=
  @Fills.splitA 4 5 7 4 0 1 3 4 9 17 12 (box_1171) (box_533.swap23)

private theorem box_1173 : Fills 4 7 5 1 3 7 13 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533884755073466679340342848630954683930156206701712928815347147012860130202796089290872481349987493106267).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1174 : Fills 5 7 5 1 3 10 15 :=
  check_sound (decodeTree 16 63 328839149066385386689636355338130449992614680485787975579440664546386237724931294790506560661976194201646195681786290680898422908640080136182378092962350837707124035627572310796561258420047314775198117617991972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1175 : Fills 9 7 5 2 2 17 28 :=
  @Fills.splitA 4 5 7 5 1 1 2 7 10 13 15 (box_1173) (box_1174)

private theorem box_1176 : Fills 9 7 9 3 5 30 27 :=
  @Fills.splitC 9 7 4 5 1 2 3 2 13 17 27 (box_1172) (box_1175)

private theorem box_1177 : Fills 9 12 9 9 9 24 39 :=
  @Fills.splitB 9 5 7 9 6 3 4 5 24 12 27 (box_679.swap23) (box_1176)

private theorem box_1178 : Fills 18 12 9 18 0 51 74 :=
  @Fills.splitA 9 9 12 9 9 9 0 27 24 35 39 (box_1170) (box_1177)

private theorem box_1179 : Fills 5 6 5 3 1 8 11 :=
  check_sound (decodeTree 8 63 199849961340963231778229291543778022741565114503256563900704479984248071715822258021353133689888052223144727426924231011545533791908093080629821523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1180 : Fills 9 6 5 3 1 17 21 :=
  @Fills.splitA 4 5 6 5 0 3 1 9 8 10 11 (box_827.swap23) (box_1179)

private theorem box_1181 : Fills 5 6 5 2 4 7 12 :=
  check_sound (decodeTree 8 63 662672402868280471094458422280261867989874426304669669582877686643453150057460906273466219000975093864847684127498584024155).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1182 : Fills 9 6 5 3 3 14 21 :=
  @Fills.splitA 4 5 6 5 1 2 3 7 7 9 12 (box_1051.swap23) (box_1181)

private theorem box_1183 : Fills 9 6 10 6 4 31 18 :=
  @Fills.splitC 9 6 5 5 3 3 1 3 17 14 18 (box_1180) (box_1182)

private theorem box_1184 : Fills 5 6 5 1 3 11 11 :=
  check_sound (decodeTree 8 63 13757041066011226974175207483380797422893213232926430463927761858715975816986708984931363087751523379107550824393258057599872820192277532641091732090641047572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1185 : Fills 9 6 5 1 3 20 21 :=
  @Fills.splitA 4 5 6 5 0 1 3 9 11 10 11 (box_827.swap23) (box_1184)

private theorem box_1186 : Fills 9 6 10 5 7 32 17 :=
  @Fills.splitC 9 6 5 5 1 4 3 4 20 12 17 (box_1185) (box_234.swap23)

private theorem box_1187 : Fills 9 12 10 11 11 26 35 :=
  @Fills.splitB 9 6 6 10 6 5 4 7 26 18 17 (box_1183) (box_1186)

private theorem box_1188 : Fills 18 12 10 22 0 52 70 :=
  @Fills.splitA 9 9 12 10 11 11 0 26 26 35 35 (box_1187) (box_1187)

private theorem box_1189 : Fills 18 12 19 40 0 103 52 :=
  @Fills.splitC 18 12 9 10 18 22 0 0 51 52 52 (box_1178) (box_1188)

private theorem box_1190 : Fills 4 6 4 0 4 6 11 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469080017627723808011211513931489040174563859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1191 : Fills 9 6 4 1 3 14 22 :=
  @Fills.splitA 4 5 6 4 0 1 3 6 8 11 11 (box_1190) (box_422)

private theorem box_1192 : Fills 9 6 9 3 6 31 20 :=
  @Fills.splitC 9 6 4 5 1 2 3 3 14 17 20 (box_1191) (box_899.swap23)

private theorem box_1193 : Fills 4 6 4 2 2 4 10 :=
  check_sound (decodeTree 8 63 84409821390736047502393855939321809540496527214523622174254727277303706778072948619228890240200577259529337298600961135195).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1194 : Fills 9 6 4 4 0 12 19 :=
  @Fills.splitA 4 5 6 4 2 2 0 4 8 10 9 (box_1193) (box_466)

private theorem box_1195 : Fills 9 6 9 6 3 29 17 :=
  @Fills.splitC 9 6 4 5 4 2 0 3 12 17 17 (box_1194) (box_899.swap23)

private theorem box_1196 : Fills 18 6 9 9 0 60 37 :=
  @Fills.splitA 9 9 6 9 3 6 0 31 29 20 17 (box_1192) (box_1195)

private theorem box_1197 : Fills 8 6 4 2 3 10 19 :=
  @Fills.splitA 4 4 6 4 1 1 3 4 6 11 8 (box_510) (box_368)

private theorem box_1198 : Fills 4 6 3 2 2 3 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378367991923433702448864288395833427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1199 : Fills 4 6 3 1 1 5 9 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423773560523036701952845001607127201570843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1200 : Fills 4 6 6 3 3 8 7 :=
  @Fills.splitC 4 6 3 3 2 1 2 1 3 5 7 (box_1198) (box_1199)

private theorem box_1201 : Fills 4 6 2 0 2 3 11 :=
  check_sound (decodeTree 8 63 91611504950346247537435683694195814908000023059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1202 : Fills 4 6 6 0 6 9 11 :=
  @Fills.splitC 4 6 2 4 0 0 2 4 3 6 11 (box_1201) (box_1190)

private theorem box_1203 : Fills 8 6 6 3 3 17 18 :=
  @Fills.splitA 4 4 6 6 3 0 3 8 9 7 11 (box_1200) (box_1202)

private theorem box_1204 : Fills 8 6 10 5 6 27 16 :=
  @Fills.splitC 8 6 4 6 2 3 3 3 10 17 16 (box_1197) (box_1203)

private theorem box_1205 : Fills 6 6 4 1 2 11 13 :=
  check_sound (decodeTree 16 63 4563763363684467085221576520486912318342737125956374869699357221200850387812637915379827767607731529307488943921435315792618209280730317791276305397830234031785212784082185863574330490491568179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1206 : Fills 10 6 4 2 1 17 23 :=
  @Fills.splitA 4 6 6 4 1 1 1 6 11 10 13 (box_973) (box_1205)

private theorem box_1207 : Fills 5 6 6 2 6 10 10 :=
  check_sound (decodeTree 8 63 945376663491955152366648843442159815131638920572375187465405518234580618986956741771537132731163871648993524131744652141589040810952822362564265619569037975203181614684).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1208 : Fills 10 6 6 4 4 19 21 :=
  @Fills.splitA 5 5 6 6 2 2 4 10 9 10 11 (box_1207) (box_238.swap23)

private theorem box_1209 : Fills 10 6 10 6 5 36 19 :=
  @Fills.splitC 10 6 4 6 2 4 1 4 17 19 19 (box_1206) (box_1208)

private theorem box_1210 : Fills 18 6 10 11 0 63 35 :=
  @Fills.splitA 8 10 6 10 5 6 0 27 36 16 19 (box_1204) (box_1209)

private theorem box_1211 : Fills 18 6 19 20 0 123 26 :=
  @Fills.splitC 18 6 9 10 9 11 0 0 60 63 26 (box_1196) (box_1210)

private theorem box_1212 : Fills 9 4 5 3 1 17 11 :=
  @Fills.splitA 4 5 4 5 1 2 1 8 9 5 6 (box_317.swap13.swap12) (box_829.swap23)

private theorem box_1213 : Fills 9 4 9 5 3 29 9 :=
  @Fills.splitC 9 4 4 5 2 3 2 1 12 17 9 (box_854) (box_1212)

private theorem box_1214 : Fills 9 14 9 13 11 21 39 :=
  @Fills.splitB 9 4 10 9 5 8 3 8 21 9 30 (box_1213) (box_993.swap23)

private theorem box_1215 : Fills 18 14 9 24 0 45 78 :=
  @Fills.splitA 9 9 14 9 13 11 0 21 24 39 39 (box_1214) (box_1055.swap23)

private theorem box_1216 : Fills 4 6 6 2 5 7 9 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402728327667441936692554854465244534833859072232786387183042050415254769385327098662915952876071749545271349220401286562132737758804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1217 : Fills 8 6 6 4 3 15 17 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 7 8 9 (box_256) (box_1216)

private theorem box_1218 : Fills 8 6 10 6 6 25 15 :=
  @Fills.splitC 8 6 4 6 2 4 3 3 10 15 15 (box_1197) (box_1217)

private theorem box_1219 : Fills 8 4 4 0 2 13 15 :=
  check_sound (decodeTree 16 63 4563832981003720908994339609052330991760051682882022311939022955791423726261204879785676095000836622392017962689475726223961456484120166178232478849153015393965973598379662765740357793356472386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1220 : Fills 8 4 4 2 2 11 10 :=
  check_sound (decodeTree 8 63 1882352578593954872466035858165937480677721804079931548226162078768364385831520011964508850914650088228916904907699345330287430118014885241375000385197790243127454754).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1221 : Fills 8 8 4 2 4 11 25 :=
  @Fills.splitB 8 4 4 4 0 2 2 2 11 15 10 (box_1219) (box_1220)

private theorem box_1222 : Fills 8 4 6 2 3 16 12 :=
  @Fills.splitA 4 4 4 6 1 1 3 8 8 6 6 (box_368.swap23) (box_368.swap23)

private theorem box_1223 : Fills 8 4 6 3 3 15 10 :=
  @Fills.splitA 4 4 4 6 2 1 3 8 7 4 6 (box_299) (box_17.swap23)

private theorem box_1224 : Fills 8 8 6 5 6 13 22 :=
  @Fills.splitB 8 4 4 6 2 3 3 3 13 12 10 (box_1222) (box_1223)

private theorem box_1225 : Fills 8 8 10 7 10 24 20 :=
  @Fills.splitC 8 8 4 6 2 5 4 6 11 13 20 (box_1221) (box_1224)

private theorem box_1226 : Fills 8 14 10 13 16 18 35 :=
  @Fills.splitB 8 6 8 10 6 7 6 10 18 15 20 (box_1218) (box_1225)

private theorem box_1227 : Fills 4 6 4 2 3 6 6 :=
  check_sound (decodeTree 8 63 84409821390735749347173510347373712663809264504179666869895048172169159587926717482700913587049375315494519308776502871067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1228 : Fills 6 2 4 1 1 10 3 :=
  check_sound (decodeTree 8 63 801519171598620897095984800963577011755999231832798931482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1229 : Fills 6 6 4 2 3 9 11 :=
  @Fills.splitB 6 2 4 4 1 1 1 2 9 3 8 (box_1228) (box_778)

private theorem box_1230 : Fills 10 6 4 4 1 15 17 :=
  @Fills.splitA 4 6 6 4 2 2 1 6 9 6 11 (box_1227) (box_1229)

private theorem box_1231 : Fills 10 6 10 9 6 34 12 :=
  @Fills.splitC 10 6 4 6 4 5 1 5 15 19 12 (box_1230) (box_264)

private theorem box_1232 : Fills 4 8 4 0 5 6 15 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457726361913505478406990532814688676334822851668062373720866128853744234721201396266157492113292296317091745189165719693967438788543234718520557250979979337795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1233 : Fills 10 8 4 3 2 15 30 :=
  @Fills.splitA 4 6 8 4 0 3 2 6 9 15 15 (box_1232) (box_804)

private theorem box_1234 : Fills 4 8 6 2 7 9 10 :=
  @Fills.splitB 4 4 4 6 1 1 5 2 9 4 6 (box_447.swap23) (box_973.swap23)

private theorem box_1235 : Fills 6 4 6 1 4 13 9 :=
  check_sound (decodeTree 16 63 17075272779442484594006731472715519924891110294429090175676514786018352917578570760545159399090305324842281437945254288885567314660970382150427109871468918236167260362453949931791650868).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1236 : Fills 6 4 6 1 3 13 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854199027659707601161928114226742006206754709400924319801674513334699451034364706113040320909844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1237 : Fills 6 8 6 2 7 12 19 :=
  @Fills.splitB 6 4 4 6 1 1 4 3 12 9 10 (box_1235) (box_1236)

private theorem box_1238 : Fills 10 8 6 4 5 21 29 :=
  @Fills.splitA 4 6 8 6 2 2 5 9 12 10 19 (box_1234) (box_1237)

private theorem box_1239 : Fills 10 8 10 7 7 36 26 :=
  @Fills.splitC 10 8 4 6 3 4 2 5 15 21 26 (box_1233) (box_1238)

private theorem box_1240 : Fills 10 14 10 16 13 27 38 :=
  @Fills.splitB 10 6 8 10 9 7 6 7 27 12 26 (box_1231) (box_1239)

private theorem box_1241 : Fills 18 14 10 29 0 45 73 :=
  @Fills.splitA 8 10 14 10 13 16 0 18 27 35 38 (box_1226) (box_1240)

private theorem box_1242 : Fills 18 14 19 53 0 90 49 :=
  @Fills.splitC 18 14 9 10 24 29 0 0 45 45 49 (box_1215) (box_1241)

private theorem box_1243 : Fills 18 20 19 73 0 70 75 :=
  @Fills.splitB 18 6 14 19 20 53 0 0 70 26 49 (box_1211) (box_1242)

private theorem box_1244 : Fills 18 23 19 83 0 60 88 :=
  @Fills.splitB 18 3 20 19 10 73 0 0 60 13 75 (box_1163) (box_1243)

private theorem box_1245 : Fills 18 26 19 93 0 50 101 :=
  @Fills.splitB 18 3 23 19 10 83 0 0 50 13 88 (box_1163) (box_1244)

private theorem box_1246 : Fills 18 38 19 133 0 10 153 :=
  @Fills.splitB 18 12 26 19 40 93 0 0 10 52 101 (box_1189) (box_1245)

private theorem box_1247 : Fills 18 41 19 143 0 0 166 :=
  @Fills.splitB 18 3 38 19 10 133 0 0 0 13 153 (box_1163) (box_1246)

private theorem box_1248 : Fills 9 10 5 4 3 16 35 :=
  @Fills.splitB 9 5 5 5 1 3 2 1 16 19 16 (box_1110) (box_1017)

private theorem box_1249 : Fills 5 5 6 3 2 10 8 :=
  check_sound (decodeTree 8 63 943761159894593871714532329724316004941959864301736485718962822260098958987643059045321952739035450032623089592754530194548309914798558584483637620327550816917213786708).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1250 : Fills 9 5 6 3 2 18 18 :=
  @Fills.splitA 4 5 5 6 0 3 2 8 10 10 8 (box_897) (box_1249)

private theorem box_1251 : Fills 9 10 6 6 6 15 33 :=
  @Fills.splitB 9 5 5 6 3 3 2 4 15 18 15 (box_1250) (box_915)

private theorem box_1252 : Fills 9 10 11 10 9 31 29 :=
  @Fills.splitC 9 10 5 6 4 6 3 6 16 15 29 (box_1248) (box_1251)

private theorem box_1253 : Fills 4 5 6 1 2 9 9 :=
  check_sound (decodeTree 8 63 1520592160646915943892869593544940134475953118997987262221745720145674780181929261939973145723446644009952323014835760294243018517697388572).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1254 : Fills 5 5 6 0 3 14 11 :=
  check_sound (decodeTree 8 63 893197622741855383138516952091498794846554868161882419426220895691407623786394389133514374984331093423070778870594615704026406985431643737106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1255 : Fills 9 5 6 1 2 23 20 :=
  @Fills.splitA 4 5 5 6 1 0 2 9 14 9 11 (box_1253) (box_1254)

private theorem box_1256 : Fills 9 10 6 4 5 20 34 :=
  @Fills.splitB 9 5 5 6 1 3 2 3 20 20 14 (box_1255) (box_1182.swap23)

private theorem box_1257 : Fills 9 10 11 9 10 33 29 :=
  @Fills.splitC 9 10 5 6 5 4 5 5 13 20 29 (box_1026) (box_1256)

private theorem box_1258 : Fills 18 10 11 19 0 64 58 :=
  @Fills.splitA 9 9 10 11 10 9 0 31 33 29 29 (box_1252) (box_1257)

private theorem box_1259 : Fills 5 5 6 1 4 10 11 :=
  check_sound (decodeTree 16 63 16213992765400066003853690207257930419202508879983538845406047216060576457407678867036042271016847617001911323012414854266590365250918796759438063537561302871565144435444647411747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1260 : Fills 9 5 6 1 4 18 21 :=
  @Fills.splitA 4 5 5 6 0 1 4 8 10 10 11 (box_897) (box_1259)

private theorem box_1261 : Fills 9 10 6 5 9 14 34 :=
  @Fills.splitB 9 5 5 6 1 4 4 5 14 21 13 (box_1260) (box_71.swap23)

private theorem box_1262 : Fills 9 10 11 9 12 30 30 :=
  @Fills.splitC 9 10 5 6 4 5 3 9 16 14 30 (box_1248) (box_1261)

private theorem box_1263 : Fills 9 10 5 4 3 18 31 :=
  @Fills.splitB 9 5 5 5 1 3 2 1 18 17 14 (box_1025.swap23) (box_1113.swap23)

private theorem box_1264 : Fills 4 5 6 2 4 6 8 :=
  check_sound (decodeTree 8 63 5800598757350600982257345556430588281539738155357312249075873261006558989925781917491688997666044409265284125754611519681573170033756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1265 : Fills 9 5 6 4 2 18 15 :=
  @Fills.splitA 4 5 5 6 2 2 2 6 12 8 7 (box_1264) (box_1181.swap23)

private theorem box_1266 : Fills 9 10 6 8 6 14 27 :=
  @Fills.splitB 9 5 5 6 4 4 2 4 14 15 12 (box_1265) (box_234)

private theorem box_1267 : Fills 9 10 11 12 9 32 23 :=
  @Fills.splitC 9 10 5 6 4 8 3 6 18 14 23 (box_1263) (box_1266)

private theorem box_1268 : Fills 18 10 11 21 0 62 53 :=
  @Fills.splitA 9 9 10 11 9 12 0 30 32 30 23 (box_1262) (box_1267)

private theorem box_1269 : Fills 18 20 11 40 0 43 111 :=
  @Fills.splitB 18 10 10 11 19 21 0 0 43 58 53 (box_1258) (box_1268)

private theorem box_1270 : Fills 9 10 6 4 6 19 34 :=
  @Fills.splitB 9 5 5 6 2 2 3 3 19 17 17 (box_899) (box_899)

private theorem box_1271 : Fills 9 10 11 9 11 32 29 :=
  @Fills.splitC 9 10 5 6 5 4 5 6 13 19 29 (box_1026) (box_1270)

private theorem box_1272 : Fills 9 10 5 5 4 14 33 :=
  @Fills.splitB 9 5 5 5 2 3 3 1 14 16 17 (box_1145) (box_1017.swap23)

private theorem box_1273 : Fills 4 5 6 1 4 9 8 :=
  check_sound (decodeTree 8 63 84571527233660029248404031561137399919009978090067473877142741850921632488755748310749951085708341726123377721102928831004).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1274 : Fills 5 5 6 2 3 11 9 :=
  check_sound (decodeTree 8 63 763666279766148555899861969869125345718407515794449870455943196641559607222324766720456612787243488367899704868097345822902235294840591602780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1275 : Fills 9 5 6 3 2 20 17 :=
  @Fills.splitA 4 5 5 6 1 2 2 9 11 8 9 (box_1273) (box_1274)

private theorem box_1276 : Fills 5 5 6 2 4 11 8 :=
  check_sound (decodeTree 8 63 1520592149748885900611278304649146834077748236801014643103263382515822549841087143335509045703521201361192785133006598218481430919909897244).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1277 : Fills 9 5 6 3 3 20 15 :=
  @Fills.splitA 4 5 5 6 1 2 3 9 11 7 8 (box_1051) (box_1276)

private theorem box_1278 : Fills 9 10 6 6 5 17 32 :=
  @Fills.splitB 9 5 5 6 3 3 2 3 17 17 15 (box_1275) (box_1277)

private theorem box_1279 : Fills 9 10 11 11 9 31 27 :=
  @Fills.splitC 9 10 5 6 5 6 4 5 14 17 27 (box_1272) (box_1278)

private theorem box_1280 : Fills 18 10 11 20 0 63 56 :=
  @Fills.splitA 9 9 10 11 9 11 0 32 31 29 27 (box_1271) (box_1279)

private theorem box_1281 : Fills 5 5 6 2 4 11 9 :=
  check_sound (decodeTree 8 63 1882401905597176657714063314471860913417614702882381894128190677859183308102337369082430951359512913628345057047811603319703187104979821642721917163338486153961137244).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1282 : Fills 9 5 6 3 3 20 16 :=
  @Fills.splitA 4 5 5 6 1 2 3 9 11 7 9 (box_1051) (box_1281)

private theorem box_1283 : Fills 9 10 6 5 6 18 33 :=
  @Fills.splitB 9 5 5 6 2 3 3 3 18 17 16 (box_899) (box_1282)

private theorem box_1284 : Fills 9 10 11 10 11 31 28 :=
  @Fills.splitC 9 10 5 6 5 5 5 6 13 18 28 (box_1026) (box_1283)

private theorem box_1285 : Fills 9 5 5 3 3 15 15 :=
  @Fills.splitA 4 5 5 5 1 2 3 7 8 7 8 (box_1130) (box_1093)

private theorem box_1286 : Fills 9 10 5 5 6 13 32 :=
  @Fills.splitB 9 5 5 5 2 3 3 3 13 17 15 (box_1145.swap23) (box_1285)

private theorem box_1287 : Fills 9 10 11 11 10 31 26 :=
  @Fills.splitC 9 10 5 6 5 6 6 4 13 18 26 (box_1286) (box_1183.swap23)

private theorem box_1288 : Fills 18 10 11 21 0 62 54 :=
  @Fills.splitA 9 9 10 11 10 11 0 31 31 28 26 (box_1284) (box_1287)

private theorem box_1289 : Fills 18 20 11 41 0 42 110 :=
  @Fills.splitB 18 10 10 11 20 21 0 0 42 56 54 (box_1280) (box_1288)

private theorem box_1290 : Fills 18 20 22 81 0 85 70 :=
  @Fills.splitC 18 20 11 11 40 41 0 0 43 42 70 (box_1269) (box_1289)

private theorem box_1291 : Fills 9 10 11 9 10 34 28 :=
  @Fills.splitC 9 10 5 6 4 5 3 7 17 17 28 (box_1117) (box_1186.swap23)

private theorem box_1292 : Fills 18 10 11 19 0 65 57 :=
  @Fills.splitA 9 9 10 11 10 9 0 31 34 29 28 (box_1252) (box_1291)

private theorem box_1293 : Fills 4 6 5 0 3 8 12 :=
  check_sound (decodeTree 8 63 2529117478460151454809807377384849577943352432160014789310262510956114860719345247073367474299837811269050512934846995).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1294 : Fills 5 6 5 2 1 12 9 :=
  check_sound (decodeTree 8 63 45549591492338905490506560360636193792402475117817454629827508935964161632269984873336008835773435098634366607261819122809252308734043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1295 : Fills 9 6 5 2 1 20 21 :=
  @Fills.splitA 4 5 6 5 0 2 1 8 12 12 9 (box_1293) (box_1294)

private theorem box_1296 : Fills 9 11 5 3 3 19 38 :=
  @Fills.splitB 9 5 6 5 1 2 2 1 19 17 21 (box_1025.swap23) (box_1295)

private theorem box_1297 : Fills 9 5 6 5 3 15 13 :=
  @Fills.splitA 4 5 5 6 2 3 3 8 7 5 8 (box_233) (box_224.swap12.swap13)

private theorem box_1298 : Fills 9 6 6 3 5 17 20 :=
  @Fills.splitA 4 5 6 6 1 2 5 8 9 9 11 (box_235) (box_238.swap23)

private theorem box_1299 : Fills 9 11 6 8 8 12 33 :=
  @Fills.splitB 9 5 6 6 5 3 3 5 12 13 20 (box_1297) (box_1298)

private theorem box_1300 : Fills 9 11 11 11 11 31 30 :=
  @Fills.splitC 9 11 5 6 3 8 3 8 19 12 30 (box_1296) (box_1299)

private theorem box_1301 : Fills 18 11 11 22 0 62 60 :=
  @Fills.splitA 9 9 11 11 11 11 0 31 31 30 30 (box_1300) (box_1300)

private theorem box_1302 : Fills 18 21 11 41 0 43 117 :=
  @Fills.splitB 18 10 11 11 19 22 0 0 43 57 60 (box_1292) (box_1301)

private theorem box_1303 : Fills 5 5 5 2 3 10 7 :=
  check_sound (decodeTree 8 63 9643120521736725997034209199211084178915242588175590226524184493859069844839048512007427814943681158720363545172).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1304 : Fills 9 5 5 2 3 18 15 :=
  @Fills.splitA 4 5 5 5 0 2 3 8 10 8 7 (box_1144) (box_1303)

private theorem box_1305 : Fills 9 10 5 5 4 15 31 :=
  @Fills.splitB 9 5 5 5 2 3 3 1 15 15 16 (box_1304) (box_1017)

private theorem box_1306 : Fills 5 5 6 4 3 11 4 :=
  check_sound (decodeTree 8 63 13756988691961292543125510775154070249058649634920858075569486523315219357041277599255765699553418347189896174923918283176447435330481120926459411612392084636).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1307 : Fills 9 5 6 5 2 18 12 :=
  @Fills.splitA 4 5 5 6 1 4 2 7 11 8 4 (box_352.swap23) (box_1306)

private theorem box_1308 : Fills 9 10 6 7 5 16 29 :=
  @Fills.splitB 9 5 5 6 5 2 2 3 16 12 17 (box_1307) (box_899)

private theorem box_1309 : Fills 9 10 11 12 9 31 24 :=
  @Fills.splitC 9 10 5 6 5 7 4 5 15 16 24 (box_1305) (box_1308)

private theorem box_1310 : Fills 18 10 11 21 0 61 54 :=
  @Fills.splitA 9 9 10 11 9 12 0 30 31 30 24 (box_1262) (box_1309)

private theorem box_1311 : Fills 5 6 5 2 5 8 10 :=
  check_sound (decodeTree 8 63 104494296859612792888975147635558566506653578906887795167678660441719017117106084530976448659010958157659207829208097729143979551472983465780815721499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1312 : Fills 9 6 5 3 4 16 17 :=
  @Fills.splitA 4 5 6 5 1 2 4 8 8 7 10 (box_352) (box_1311)

private theorem box_1313 : Fills 9 11 5 6 5 13 34 :=
  @Fills.splitB 9 5 6 5 3 3 1 4 13 17 17 (box_1017.swap23) (box_1312)

private theorem box_1314 : Fills 5 5 6 2 3 12 8 :=
  check_sound (decodeTree 8 63 820345968910112036909851338367675831932546725797268564021939533528081945683370826815113603898523947026956198790905846361469763663502031885442715382812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1315 : Fills 9 5 6 3 2 21 16 :=
  @Fills.splitA 4 5 5 6 1 2 2 9 12 8 8 (box_1273) (box_1314)

private theorem box_1316 : Fills 5 6 6 2 5 11 10 :=
  @Fills.splitC 5 6 3 3 1 1 2 3 6 5 10 (box_512) (box_195)

private theorem box_1317 : Fills 9 6 6 4 3 20 17 :=
  @Fills.splitA 4 5 6 6 2 2 3 9 11 7 10 (box_1216.swap23) (box_1316)

private theorem box_1318 : Fills 9 11 6 7 5 17 33 :=
  @Fills.splitB 9 5 6 6 3 4 2 3 17 16 17 (box_1315) (box_1317)

private theorem box_1319 : Fills 9 11 11 13 10 30 27 :=
  @Fills.splitC 9 11 5 6 6 7 5 5 13 17 27 (box_1313) (box_1318)

private theorem box_1320 : Fills 9 11 5 5 4 14 38 :=
  @Fills.splitB 9 5 6 5 1 4 2 2 14 20 18 (box_997) (box_1265.swap23)

private theorem box_1321 : Fills 9 11 6 5 9 15 38 :=
  @Fills.splitB 9 5 6 6 2 3 4 5 15 18 20 (box_1053) (box_1298)

private theorem box_1322 : Fills 9 11 11 10 13 29 33 :=
  @Fills.splitC 9 11 5 6 5 5 4 9 14 15 33 (box_1320) (box_1321)

private theorem box_1323 : Fills 18 11 11 23 0 59 60 :=
  @Fills.splitA 9 9 11 11 13 10 0 30 29 27 33 (box_1319) (box_1322)

private theorem box_1324 : Fills 18 21 11 44 0 38 114 :=
  @Fills.splitB 18 10 11 11 21 23 0 0 38 54 60 (box_1310) (box_1323)

private theorem box_1325 : Fills 18 21 22 85 0 81 73 :=
  @Fills.splitC 18 21 11 11 41 44 0 0 43 38 73 (box_1302) (box_1324)

private theorem box_1326 : Fills 18 41 22 166 0 0 143 :=
  @Fills.splitB 18 20 21 22 81 85 0 0 0 70 73 (box_1290) (box_1325)

private theorem box_1327 : Fills 18 41 41 309 0 0 0 :=
  @Fills.splitC 18 41 19 22 143 166 0 0 0 0 0 (box_1247) (box_1326)


theorem finiteCases : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro m hm
  change m ∈ ([19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 34, 35, 37, 38, 41] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_51)
  · exact fills_iff_spans.mp (box_97)
  · exact fills_iff_spans.mp (box_166)
  · exact fills_iff_spans.mp (box_202)
  · exact fills_iff_spans.mp (box_255)
  · exact fills_iff_spans.mp (box_281)
  · exact fills_iff_spans.mp (box_338)
  · exact fills_iff_spans.mp (box_483)
  · exact fills_iff_spans.mp (box_552)
  · exact fills_iff_spans.mp (box_624)
  · exact fills_iff_spans.mp (box_742)
  · exact fills_iff_spans.mp (box_823)
  · exact fills_iff_spans.mp (box_845)
  · exact fills_iff_spans.mp (box_906)
  · exact fills_iff_spans.mp (box_1037)
  · exact fills_iff_spans.mp (box_1152)
  · exact fills_iff_spans.mp (box_1327)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1.finiteCases
