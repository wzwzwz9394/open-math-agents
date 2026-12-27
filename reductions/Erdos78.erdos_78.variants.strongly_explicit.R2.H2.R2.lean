import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2

-- Reduction Erdos78.erdos_78.variants.strongly_explicit.R2.H2.R2 of step Erdos78.erdos_78.variants.strongly_explicit.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R2

open ComplexityTheory Erdos78 SimpleGraph
open scoped Classical

-- In this integer formulation C multiplies the forbidden size.
-- The elementary Ramsey recurrence forces C = 1. The largest order
-- at binary logarithm k is 2^(k+1)-1, giving the exact numerical
-- lower bound below. The second question is an optimization problem
-- with no prescribed optimum. Each even-edge sum is nonnegative
-- and vanishes precisely on a nonhomogeneous set. Both directions
-- are proved in characterize.

-- Separate the ordinary numerical bound from the cost of selecting a minimizer.
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, 2^(k+1) ≤ diagonalRamsey k

-- At each order, optimize a signed polynomial over all adjacency matrices.
-- The oracle only needs to compute its own edges, not evaluate the score.
def H2 : Prop :=
  ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N,
    let Q (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :=
      let E := s.offDiag.filter (fun e => e.1<e.2)
      let w (e : Fin n × Fin n) : ℤ := if G.Adj e.1 e.2 then 1 else -1
      ∑ t ∈ E.powerset, if Even t.card then ∏ e ∈ t, w e else (0:ℤ)
    let M (G : SimpleGraph (Fin n)) :=
      ∑ s ∈ Finset.univ.powersetCard (Nat.log 2 n), Q G s
    ∀ G : SimpleGraph (Fin n), M (stronglyExplicitGraph adj n) ≤ M G

lemma extend_clique {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : V)
    {k : ℕ} {S : Finset V} (h : G.IsNClique k S) (had : ∀ u ∈ S, G.Adj v u) :
    G.IsNClique (k+1) (insert v S) := by
  have hv : v ∉ S := fun hv => (had v hv).ne rfl
  refine ⟨?_,by rw [Finset.card_insert_of_notMem hv,h.card_eq]⟩
  intro u hu w hw huw
  rcases Finset.mem_insert.mp hu with rfl|hu' <;>
    rcases Finset.mem_insert.mp hw with rfl|hw'
  · contradiction
  · exact had _ hw'
  · exact (had _ hu').symm
  · exact h.isClique hu' hw' huw

lemma ramsey_bound {V : Type} (G : SimpleGraph V) (a b : ℕ) (S : Finset V)
    (hs : 2^(a+b) ≤ S.card) :
    (∃ T ⊆ S, G.IsNClique a T) ∨ (∃ T ⊆ S, Gᶜ.IsNClique b T) := by
  classical
  induction a generalizing b S with
  | zero => exact Or.inl ⟨∅,Finset.empty_subset _,by simp⟩
  | succ a iha =>
    induction b generalizing S with
    | zero => exact Or.inr ⟨∅,Finset.empty_subset _,by simp⟩
    | succ b ihb =>
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hs)
      let A := S.filter (G.Adj v)
      let B := S.filter (Gᶜ.Adj v)
      have ha : A ⊆ S := Finset.filter_subset _ _
      have hb : B ⊆ S := Finset.filter_subset _ _
      have hu : S ⊆ insert v (A ∪ B) := by
        intro w hw
        by_cases e : v = w
        · exact Finset.mem_insert.mpr (.inl e.symm)
        refine Finset.mem_insert.mpr (.inr (Finset.mem_union.mpr ?_))
        by_cases h : G.Adj v w
        · exact Or.inl (Finset.mem_filter.mpr ⟨hw,h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hw,(compl_adj _ _ _).mpr ⟨e,h⟩⟩)
      have hcard : S.card ≤ A.card+B.card+1 :=
        (Finset.card_le_card hu).trans ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
      have hor : 2^(a+(b+1)) ≤ A.card ∨ 2^(a+1+b) ≤ B.card := by
        rw [show a+1+(b+1) = a+(b+1)+1 by omega,pow_succ] at hs
        rw [show a+1+b = a+(b+1) by omega]
        omega
      rcases hor with hA|hB
      · rcases iha _ _ hA with ⟨T,hT,h⟩|⟨T,hT,h⟩
        · exact Or.inl ⟨insert v T,Finset.insert_subset hv (hT.trans ha),
            extend_clique G v h (fun u hu => (Finset.mem_filter.mp (hT hu)).2)⟩
        · exact Or.inr ⟨T,hT.trans ha,h⟩
      · rcases ihb _ hB with ⟨T,hT,h⟩|⟨T,hT,h⟩
        · exact Or.inl ⟨T,hT.trans hb,h⟩
        · exact Or.inr ⟨insert v T,Finset.insert_subset hv (hT.trans hb),
            extend_clique Gᶜ v h (fun u hu => (Finset.mem_filter.mp (hT hu)).2)⟩

lemma constant_forced (C : ℕ) (hc : 1 ≤ C) (F : ∀ n, SimpleGraph (Fin n)) (N : ℕ)
    (h : ∀ n ≥ N, ∀ m, Nat.log 2 n ≤ C * m → NoHomogeneousSet (F n) m) : C=1 := by
  by_contra hne
  let n := 2^(N+N)
  have hn : N ≤ n := by
    unfold n
    exact (Nat.lt_pow_self (by decide : 1 < 2) (n := N)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he : Nat.log 2 n ≤ C*N := by
    unfold n
    rw [Nat.log_pow (by decide)]
    simpa [two_mul] using Nat.mul_le_mul_right N (show 2 ≤ C by omega)
  obtain ⟨hf,hg⟩ := h n hn N he
  rcases ramsey_bound (F n) N N Finset.univ (by simp [n]) with ⟨T,_,hT⟩|⟨T,_,hT⟩
  · exact hf T hT
  · exact hg T hT

lemma restrict {n d k : ℕ} (h : n ≤ d) (G : SimpleGraph (Fin d))
    (hf : NoHomogeneousSet G k) :
    ∃ F : SimpleGraph (Fin n), NoHomogeneousSet F k := by
  let f := Fin.castLEEmb h
  have ht (H : SimpleGraph (Fin d)) (hh : H.CliqueFree k) : (H.comap f).CliqueFree k := by
    intro s hs
    apply hh (s.map f)
    refine ⟨?_,by rw [Finset.card_map,hs.card_eq]⟩
    intro u hu v hv huv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    exact hs.isClique hi hj (fun e => huv (congrArg f e))
  have he : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext i j
    simp [compl_adj,comap_adj]
  refine ⟨G.comap f, ht G hf.1,?_⟩
  rw [he]
  exact ht _ hf.2

lemma forced_iff {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} :
    (completeGraph (Fin k)).IsContained G ↔ ¬ G.CliqueFree k := by
  rw [cliqueFree_iff]
  exact not_isEmpty_iff.symm

lemma ramsey_obstruction (k : ℕ) :
    2^(k+1) ≤ diagonalRamsey k ↔
      ∃ G : SimpleGraph (Fin (2^(k+1)-1)), NoHomogeneousSet G k := by
  classical
  let P := {n : ℕ | ∀ G : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ}
  change 2^(k+1) ≤ sInf P ↔ _
  constructor
  · intro h
    by_contra! hn
    have hm : 2^(k+1)-1 ∈ P := by
      intro G
      specialize hn G
      rw [forced_iff,forced_iff]
      unfold NoHomogeneousSet at hn
      tauto
    have := Nat.sInf_le hm
    have : 0 < 2^(k+1) := by positivity
    omega
  · rintro ⟨G,hG⟩
    have hP : P.Nonempty := by
      refine ⟨2^(k+k),?_⟩
      intro H
      rw [forced_iff,forced_iff]
      rcases ramsey_bound H k k Finset.univ (by simp) with ⟨_,_,ht⟩|⟨_,_,ht⟩
      · exact Or.inl ht.not_cliqueFree
      · exact Or.inr ht.not_cliqueFree
    have hmin := Nat.sInf_mem hP
    by_contra! hlt
    obtain ⟨H,hH⟩ := restrict (n:=sInf P) (by omega) G hG
    have hh := hmin H
    rw [forced_iff,forced_iff] at hh
    exact hh.elim (fun e => e hH.1) (fun e => e hH.2)

lemma even_moment {ι : Type} (E : Finset ι) (w : ι → ℤ) :
    2 * (∑ t ∈ E.powerset, if Even t.card then ∏ e ∈ t, w e else (0:ℤ)) =
      (∏ e ∈ E, (1 + w e)) + ∏ e ∈ E, (1 + (-1)*w e) := by
  rw [Finset.prod_one_add,Finset.prod_one_add,←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  by_cases he : Even t.card
  · rw [if_pos he,he.neg_one_pow]
    ring
  · rw [if_neg he,(Nat.not_even_iff_odd.mp he).neg_one_pow]
    ring

lemma plus_detects {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    let E := s.offDiag.filter (fun e => e.1<e.2)
    let w (e : Fin n × Fin n) : ℤ := if G.Adj e.1 e.2 then 1 else -1
    (∏ e ∈ E, (1 + w e)) = if G.IsClique s then (2:ℤ)^E.card else 0 := by
  intro E w
  by_cases h : G.IsClique s
  · rw [if_pos h]
    calc
      _ = ∏ _e ∈ E, (2:ℤ) := by
        apply Finset.prod_congr rfl
        intro e he
        obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1
        have ha : G.Adj e.1 e.2 := h hu hv hne
        simp [w,ha]
      _ = _ := Finset.prod_const _
  · rw [if_neg h]
    rw [isClique_iff, Set.Pairwise] at h
    push Not at h
    obtain ⟨u,hu,v,hv,hne,hno⟩ := h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · apply Finset.prod_eq_zero (i:=(u,v))
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu,hv,hne⟩,hlt⟩
      · simp [w,hno]
    · apply Finset.prod_eq_zero (i:=(v,u))
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv,hu,hne.symm⟩,hlt⟩
      · have hnv : ¬G.Adj v u := fun e => hno e.symm
        simp [w,hnv]

lemma moment_identity {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    let E := s.offDiag.filter (fun e => e.1<e.2)
    let w (e : Fin n × Fin n) : ℤ := if G.Adj e.1 e.2 then 1 else -1
    2 * (∑ t ∈ E.powerset, if Even t.card then ∏ e ∈ t, w e else (0:ℤ)) =
      (if G.IsClique s then (2:ℤ)^E.card else 0) +
      (if Gᶜ.IsClique s then (2:ℤ)^E.card else 0) := by
  intro E w
  rw [even_moment]
  apply congrArg₂ (fun a b : ℤ => a+b)
  · exact plus_detects G s
  let y (e : Fin n × Fin n) : ℤ :=
    @ite ℤ (Gᶜ.Adj e.1 e.2) (Classical.propDecidable _) 1 (-1)
  calc
    _ = ∏ e ∈ E, (1+y e) := by
      refine Finset.prod_congr rfl ?_
      intro e he
      have hne := (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).2.2
      by_cases hh : G.Adj e.1 e.2 <;> simp [y,w,compl_adj,hne,hh]
    _ = (if Gᶜ.IsClique s then (2:ℤ)^E.card else 0) := by
        have hh := plus_detects Gᶜ s
        dsimp only at hh
        convert hh using 1
        all_goals congr! 4

lemma vanishing {n k : ℕ} (G : SimpleGraph (Fin n)) :
  let Q (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :=
    let E := s.offDiag.filter (fun e => e.1<e.2)
    let w (e : Fin n × Fin n) : ℤ := if G.Adj e.1 e.2 then 1 else -1
    ∑ t ∈ E.powerset, if Even t.card then ∏ e ∈ t, w e else (0:ℤ)
  let M := ∑ s ∈ Finset.univ.powersetCard k, Q G s
  0 ≤ M ∧ (M = 0 ↔ NoHomogeneousSet G k) := by
  intro Q M
  have h (s : Finset (Fin n)) :
      0 ≤ Q G s ∧ (Q G s = 0 ↔ ¬G.IsClique s ∧ ¬Gᶜ.IsClique s) := by
    let E := s.offDiag.filter (fun e => e.1<e.2)
    have hz : 0 < (2:ℤ)^E.card := by positivity
    have he : 2 * Q G s = (if G.IsClique s then (2:ℤ)^E.card else 0) +
      (if Gᶜ.IsClique s then (2:ℤ)^E.card else 0) := moment_identity G s
    by_cases h₁ : G.IsClique s <;> by_cases h₂ : Gᶜ.IsClique s <;>
      simp [h₁,h₂] at he ⊢ <;> omega
  have hh := fun s (_ : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) => (h s).1
  refine ⟨Finset.sum_nonneg hh,?_⟩
  unfold M
  rw [Finset.sum_eq_zero_iff_of_nonneg hh]
  constructor
  · intro he
    constructor
    · intro s hs
      exact ((h s).2.mp (he s (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,hs.card_eq⟩))).1 hs.isClique
    · intro s hs
      exact ((h s).2.mp (he s (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,hs.card_eq⟩))).2 hs.isClique
  · rintro ⟨hf,hg⟩ s hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    exact (h s).2.mpr ⟨fun e => hf s ⟨e,hcard⟩,fun e => hg s ⟨e,hcard⟩⟩

-- Necessity holds as well, so there is no loss in the split.
lemma characterize :
    (∃ C : ℕ, 1 ≤ C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    Nat.log 2 n ≤ C * m → NoHomogeneousSet (stronglyExplicitGraph adj n) m) ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨C,hc,adj,ha,N,h⟩
    have e := constant_forced C hc (stronglyExplicitGraph adj) N h
    subst C
    simp only [one_mul] at h
    constructor
    · refine ⟨N,?_⟩
      intro k hk
      apply (ramsey_obstruction k).mpr
      let n := 2^(k+1)-1
      have hp := Nat.lt_pow_self (n:=k) (by decide : 1 < 2)
      have hn : N ≤ n := by unfold n; rw [pow_succ]; omega
      have hl : Nat.log 2 n = k := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · unfold n; rw [pow_succ]; omega
        · unfold n; rw [pow_succ]; omega
      exact ⟨stronglyExplicitGraph adj n,h n hn k hl.le⟩
    · refine ⟨adj,ha,N,?_⟩
      intro n hn
      dsimp only
      intro G
      exact le_trans (le_of_eq ((vanishing (k:=Nat.log 2 n)
        (stronglyExplicitGraph adj n)).2.mpr (h n hn _ le_rfl)))
        (vanishing (k:=Nat.log 2 n) G).1
  · rintro ⟨⟨K,hK⟩,adj,ha,N,h⟩
    refine ⟨1,le_rfl,adj,ha,max N (2^K),?_⟩
    intro n hn m hm
    rw [one_mul] at hm
    have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_max_le_right hn)
    obtain ⟨G,hG⟩ := (ramsey_obstruction _).mp (hK _ hk)
    obtain ⟨F,hF⟩ := restrict (n:=n) (by
      have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      omega) G hG
    have hz := (vanishing (k:=Nat.log 2 n) F).2.mpr hF
    have hle := h n (le_of_max_le_left hn) F
    have hv := vanishing (k:=Nat.log 2 n) (stronglyExplicitGraph adj n)
    have hfree := hv.2.mp (le_antisymm (le_trans hle hz.le) hv.1)
    exact ⟨CliqueFree.mono hm hfree.1,CliqueFree.mono hm hfree.2⟩

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2.H2 := by
  intro h₁ h₂
  exact characterize.mpr ⟨h₁,h₂⟩

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R2
