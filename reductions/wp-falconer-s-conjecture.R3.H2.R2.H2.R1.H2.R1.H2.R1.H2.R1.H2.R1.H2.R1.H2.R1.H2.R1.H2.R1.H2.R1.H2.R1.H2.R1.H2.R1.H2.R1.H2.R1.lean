import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Measures.ScalarBunchPruning
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_trim_bunch_chain {N top lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (d k : ℕ → ℕ) (hd : Monotone d)
    (gap : ScalarBunch → ℝ) :
    ∀ (L : Finset (CellPath 1)) (m : ℕ), L ⊆ cubePaths 1 N → L.Nonempty → d top ≤ N →
    (∀ i < top, ∀ p ∈ L.image (List.take (d i)),
      (prefixChildren L (d i) (d (i+1)) p).card = 2^(k i)) →
    (∀ p ∈ L.image (List.take (d top)), (prefixFiber L (d top) p).card = m) →
    (∀ b ∈ bs, ∀ p ∈ L.image (List.take (d b.start)),
      ∀ u ∈ prefixChildren L (d b.start) (d b.cut) p,
      ∀ v ∈ prefixChildren L (d b.start) (d b.cut) p,
      u ≠ v → gap b ≤ |scalarPathCenter u-scalarPathCenter v|) →
    ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
      L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, k i)).sum)*Q.card ∧
      (∀ c ≤ d lo, Q.image (List.take c) = L.image (List.take c)) ∧
      (∀ c, d top ≤ c → ∀ q ∈ Q, prefixFiber Q c (q.take c) = prefixFiber L c (q.take c)) ∧
      (∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
        (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (gap b-2*(1/2:ℝ)^(d b.cut))) := by
  induction hchain with
  | nil n =>
    intro L m hL hne hN hcard hm hg
    refine ⟨L,Finset.Subset.refl _,hne,by simp,?_,?_,by simp⟩
    · intro c hc
      rfl
    · intro c hc q hq
      rfl
  | @cons b lo bs hchain ih =>
    intro L m hL hne hN hcard hm hg
    have hsc : b.start ≤ b.cut := b.start_lt_cut.le
    have hsb : b.start ≤ b.stop := hsc.trans b.cut_le_stop
    obtain ⟨F,hF,hRne,hcost,hlevel,hmR⟩ := scalar_trimmed_uniform_block L hL hne d k hd
      hsc b.cut_le_stop hN hcard hm (gap b) (hg b (by simp))
    let R := scalarPruneLeaves L (d b.cut) (d b.stop) F
    have hRL : R ⊆ L := scalarPruneLeaves_subset L _ _ F
    have hFn : ∀ p ∈ L.image (List.take (d b.cut)),
        (F p).Nonempty ∧ F p ⊆ prefixChildren L (d b.cut) (d b.stop) p := by
      intro p hp
      exact ⟨Finset.card_pos.mp (by rw [(hF p hp).2]; omega),(hF p hp).1⟩
    have hcardR : ∀ i < b.start, ∀ p ∈ R.image (List.take (d i)),
        (prefixChildren R (d i) (d (i+1)) p).card = 2^(k i) := by
      intro i hi p hp
      rw [scalarPruneLeaves_upper_children L (hd (Nat.le_succ i))
        (hd (show i+1 ≤ b.cut by omega)) F hFn]
      exact hcard i (lt_of_lt_of_le hi hsb) p (Finset.image_subset_image hRL hp)
    have hgR : ∀ c ∈ bs, ∀ p ∈ R.image (List.take (d c.start)),
        ∀ u ∈ prefixChildren R (d c.start) (d c.cut) p,
        ∀ v ∈ prefixChildren R (d c.start) (d c.cut) p,
        u ≠ v → gap c ≤ |scalarPathCenter u-scalarPathCenter v| := by
      intro c hc p hp u hu v hv huv
      exact hg c (by simp [hc]) p (Finset.image_subset_image hRL hp)
        u (prefixChildren_mono hRL _ _ _ hu) v (prefixChildren_mono hRL _ _ _ hv) huv
    obtain ⟨Q,hQR,hQne,hcostQ,hupperQ,hfiberQ,hlevelsQ⟩ :=
      ih R ((2^(∑ i ∈ Finset.Ico b.start b.cut, k i))*m) (hRL.trans hL) hRne
        ((hd hsb).trans hN) hcardR hmR hgR
    refine ⟨Q,hQR.trans hRL,hQne,?_,?_,?_,?_⟩
    · rw [hcost,hcostQ]
      simp only [List.map_cons,List.sum_cons,pow_add]
      exact (Nat.mul_assoc _ _ _).symm
    · intro c hc
      rw [hupperQ c hc]
      exact scalarPruneLeaves_upper_prefixes L
        (hc.trans ((hd hchain.start_le).trans (hd hsc))) F hFn
    · intro c hc q hq
      rw [hfiberQ c ((hd hsb).trans hc) q hq]
      exact scalarPruneLeaves_fiber L (hd b.cut_le_stop) hc F (hQR hq)
    · intro c hc
      rcases List.mem_cons.mp hc with heq | hc
      · subst c
        exact hlevel.of_same_fibers hQR (fun q hq => hfiberQ _ le_rfl q hq)
      · exact hlevelsQ c hc
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchTree
section
namespace OAI
namespace Falconer
public def scalarBunchBoundary (lo : ℕ) (bs : List ScalarBunch) (i : ℕ) : ℕ :=
  (bs.map ScalarBunch.stop).getD i lo
 theorem ScalarBunchChain.boundary_zero {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) : scalarBunchBoundary lo bs 0 = top := by
  cases h <;> simp [scalarBunchBoundary]
 theorem ScalarBunchChain.boundary_edges {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) : ∀ i (hi : i < bs.length),
    scalarBunchBoundary lo bs i = (bs[i]).stop ∧
      scalarBunchBoundary lo bs (i+1) = (bs[i]).start := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    intro i hi
    cases i with
    | zero =>
      constructor
      · simp [scalarBunchBoundary]
      · simpa only [scalarBunchBoundary,List.map_cons,List.getD_cons_succ,List.getElem_cons_zero]
          using h.boundary_zero
    | succ i =>
      simpa only [scalarBunchBoundary,List.map_cons,List.getD_cons_succ,List.getElem_cons_succ]
        using ih i (show i < bs.length by simpa using hi)
 theorem ScalarBunchChain.boundary_bounds {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) (i : ℕ) :
    lo ≤ scalarBunchBoundary lo bs i ∧ scalarBunchBoundary lo bs i ≤ top := by
  by_cases hi : i < bs.length
  · rw [(h.boundary_edges i hi).1]
    have hb := h.mem_bounds bs[i] (List.getElem_mem hi)
    exact ⟨hb.1.trans ((bs[i]).start_lt_cut.le.trans (bs[i]).cut_le_stop),hb.2⟩
  · have hx : (bs.map ScalarBunch.stop).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp only [scalarBunchBoundary,List.getD_eq_default _ _ hx]
    exact ⟨le_rfl,h.start_le⟩
 theorem scalarBunchValue_at {α : Type*} (f : ScalarBunch → α) (z : α)
    {bs : List ScalarBunch} {i : ℕ} (hi : i < bs.length) :
    (bs.map f).getD i z = f bs[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map]
namespace Regularization
public noncomputable def scalarBunchSeparatedTreeOfLeaves {N top lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d k : ℕ → ℕ) (hd : Monotone d) (hdtop : d top ≤ N)
    (g : ScalarBunch → ℝ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (g b))
    (hgap : ∀ b ∈ bs, 5*(1/2:ℝ)^(d b.stop) < g b)
    (hleaf : ∀ p ∈ Q.image (List.take (d top)), (prefixFiber Q (d top) p).card = 1) :
    ScalarSeparatedTree ((1/2:ℝ)^N) bs.length := by
  let depth := fun i => d (scalarBunchBoundary lo bs i)
  let branch := fun i => (bs.map (fun b => 2^(∑ j ∈ Finset.Ico b.start b.cut, k j))).getD i 1
  let gap := fun i => (bs.map g).getD i 1
  apply scalarSeparatedPathTreeOfLeafFibers Q hQ depth branch gap
  · intro i _
    exact (hd (hchain.boundary_bounds i).2).trans hdtop
  · intro i hi
    dsimp [branch]
    rw [scalarBunchValue_at _ _ hi]
    positivity
  · intro i hi
    have he := hchain.boundary_edges i hi
    dsimp [depth,branch,gap]
    rw [he.1,he.2,scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact hlevels bs[i] (List.getElem_mem hi)
  · intro i hi
    have he := hchain.boundary_edges i hi
    dsimp [depth,gap]
    rw [he.1,scalarBunchValue_at _ _ hi]
    exact hgap bs[i] (List.getElem_mem hi)
  · dsimp [depth]
    rw [hchain.boundary_zero]
    exact hleaf
public noncomputable def scalarBunchSeparatedTree {N top lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d k : ℕ → ℕ) (hd : Monotone d) (hdtop : d top = N)
    (g : ScalarBunch → ℝ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (g b))
    (hgap : ∀ b ∈ bs, 5*(1/2:ℝ)^(d b.stop) < g b) :
    ScalarSeparatedTree ((1/2:ℝ)^N) bs.length := by
  apply scalarBunchSeparatedTreeOfLeaves hchain Q hQ d k hd hdtop.le g hlevels hgap
  rw [hdtop]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 1 N q).mp (hQ hq)
  have htake : q.take N = q := by rw [← hlen,List.take_length]
  rw [htake,prefixFiber_leaf hQ hq]
  simp
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCompressedLevels
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_branch_scale_mono {M : ℕ} {Q : Finset (CellPath 1)}
    (d k n : ℕ → ℕ) (hd : Monotone d)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (d i) (d (i+1)) (k i) (n i))
    {i j : ℕ} (hij : i ≤ j) (hj : j < M) : n i ≤ n j := by
  rcases hij.eq_or_lt with heq | hij
  · subst i
    exact le_rfl
  · exact (hlevel i (hij.trans hj)).level_hi.trans
      ((hd (show i+1 ≤ j by omega)).trans (hlevel j hj).level_lo)
 theorem scalar_grouped_path_level {N M : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (d k n : ℕ → ℕ) (hd : Monotone d)
    (hdN : ∀ i ≤ M, d i ≤ N)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (d i) (d (i+1)) (k i) (n i))
    {a b : ℕ} (hab : a < b) (hb : b ≤ M) :
    ScalarPathLevel Q (d a) (d b) (2^(∑ i ∈ Finset.Ico a b, k i))
      (6*(1/2:ℝ)^(n (b-1))) := by
  refine ⟨hd hab.le,?_,?_⟩
  · exact fun p hp => scalar_grouped_children_card Q d k hd M
      (fun i hi => (hlevel i hi).children_card) hab.le hb p hp
  · intro p hp
    apply scalar_grouped_children_separated hQ d k n hd hdN hlevel hab.le hb
    intro i hai hib hki
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (scalar_branch_scale_mono d k n hd hlevel (by omega : i ≤ b-1) (by omega)))
      (by norm_num)
public def scalarCompressedBranch (e k : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (e j) (e (j+1)), k i
 theorem scalar_compressed_path_level {N M T : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (d k n : ℕ → ℕ) (hd : Monotone d)
    (hdN : ∀ i ≤ M, d i ≤ N)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (d i) (d (i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T ≤ M) {j : ℕ} (hj : j < T) :
    ScalarPathLevel Q (d (e j)) (d (e (j+1))) (2^(scalarCompressedBranch e k j))
      (6*(1/2:ℝ)^(n (e (j+1)-1))) := by
  exact scalar_grouped_path_level hQ d k n hd hdN hlevel (he (Nat.lt_succ_self j))
    ((he.monotone (show j+1 ≤ T by omega)).trans heT)
 theorem scalar_compressed_group_separated {N M T : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (d k n : ℕ → ℕ) (hd : Monotone d)
    (hdN : ∀ i ≤ M, d i ≤ N)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (d i) (d (i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T ≤ M)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T) :
    ∀ p ∈ Q.image (List.take (d (e a))),
      ∀ u ∈ prefixChildren Q (d (e a)) (d (e b)) p,
      ∀ v ∈ prefixChildren Q (d (e a)) (d (e b)) p,
      u ≠ v → 6*(1/2:ℝ)^(n (e b-1)) ≤ |scalarPathCenter u-scalarPathCenter v| :=
  (scalar_grouped_path_level hQ d k n hd hdN hlevel (he hab)
    ((he.monotone hb).trans heT)).separated
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCompressedBunching
section
namespace OAI
namespace Falconer.Regularization
 theorem ScalarPathLevel.mono_gap {Q : Finset (CellPath 1)} {a b K : ℕ} {g h : ℝ}
    (hp : ScalarPathLevel Q a b K g) (hh : h ≤ g) : ScalarPathLevel Q a b K h :=
  ⟨hp.order,hp.card,fun p hq u hu v hv hne => hh.trans (hp.separated p hq u hu v hv hne)⟩
 theorem scalar_compressed_bunch_pruning_of_leaves {N M T lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain T lo bs) (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k n : ℕ → ℕ)
    (hd : Monotone d) (hdN : ∀ i ≤ M, d i ≤ N)
    (hleaf : ∀ p ∈ L.image (List.take (d M)), (prefixFiber L (d M) p).card = 1)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (d i) (d (i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T = M) :
    ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
      L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        scalarCompressedBranch e k i)).sum)*Q.card ∧
      (∀ c ≤ d (e lo), Q.image (List.take c) = L.image (List.take c)) ∧
      (∀ b ∈ bs, ScalarPathLevel Q (d (e b.start)) (d (e b.stop))
        (2^(∑ i ∈ Finset.Ico b.start b.cut, scalarCompressedBranch e k i))
        (4*(1/2:ℝ)^(n (e b.cut-1)))) := by
  classical
  have heT' : e T ≤ M := heT.le
  have hcard : ∀ i < T, ∀ p ∈ L.image (List.take (d (e i))),
      (prefixChildren L (d (e i)) (d (e (i+1))) p).card = 2^(scalarCompressedBranch e k i) :=
    fun i hi => (scalar_compressed_path_level hL d k n hd hdN hlevel e he heT' hi).card
  have hm : ∀ p ∈ L.image (List.take (d (e T))), (prefixFiber L (d (e T)) p).card = 1 := by
    simpa only [heT] using hleaf
  have hg : ∀ b ∈ bs, ∀ p ∈ L.image (List.take (d (e b.start))),
      ∀ u ∈ prefixChildren L (d (e b.start)) (d (e b.cut)) p,
      ∀ v ∈ prefixChildren L (d (e b.start)) (d (e b.cut)) p,
      u ≠ v → 6*(1/2:ℝ)^(n (e b.cut-1)) ≤ |scalarPathCenter u-scalarPathCenter v| := by
    intro b hb
    have hbound := hchain.mem_bounds b hb
    exact scalar_compressed_group_separated hL d k n hd hdN hlevel e he heT'
      b.start_lt_cut (b.cut_le_stop.trans hbound.2)
  obtain ⟨Q,hQL,hQne,hsize,hprefix,_,hlevels⟩ := scalar_trim_bunch_chain hchain
    (fun j => d (e j)) (scalarCompressedBranch e k) (hd.comp he.monotone)
    (fun b => 6*(1/2:ℝ)^(n (e b.cut-1))) L 1 hL hne
    (by rw [heT]; exact hdN M le_rfl) hcard hm hg
  refine ⟨Q,hQL,hQne,hsize,hprefix,?_⟩
  intro b hb
  apply (hlevels b hb).mono_gap
  have hpos : 0 < e b.cut := (Nat.zero_le (e b.start)).trans_lt (he b.start_lt_cut)
  have hbound := hchain.mem_bounds b hb
  have hecut : e b.cut ≤ M := (he.monotone (b.cut_le_stop.trans hbound.2)).trans heT'
  have hx := (hlevel (e b.cut-1) (by omega)).level_hi
  rw [Nat.sub_add_cancel hpos] at hx
  have hs : (1/2:ℝ)^(d (e b.cut)) ≤ (1/2:ℝ)^(n (e b.cut-1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hx
  change 4*(1/2:ℝ)^(n (e b.cut-1)) ≤
    6*(1/2:ℝ)^(n (e b.cut-1))-2*(1/2:ℝ)^(d (e b.cut))
  linarith
 theorem scalar_compressed_bunch_pruning {N M T lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain T lo bs) (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k n : ℕ → ℕ)
    (hd : Monotone d) (hdN : ∀ i ≤ M, d i ≤ N) (hdM : d M = N)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (d i) (d (i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T = M) :
    ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
      L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        scalarCompressedBranch e k i)).sum)*Q.card ∧
      (∀ c ≤ d (e lo), Q.image (List.take c) = L.image (List.take c)) ∧
      (∀ b ∈ bs, ScalarPathLevel Q (d (e b.start)) (d (e b.stop))
        (2^(∑ i ∈ Finset.Ico b.start b.cut, scalarCompressedBranch e k i))
        (4*(1/2:ℝ)^(n (e b.cut-1)))) := by
  apply scalar_compressed_bunch_pruning_of_leaves hchain L hL hne d k n hd hdN _ hlevel e he heT
  rw [hdM]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 1 N q).mp (hL hq)
  have ht : q.take N = q := by rw [← hlen,List.take_length]
  rw [ht,prefixFiber_leaf hL hq]
  simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarBunchGeometry
section
namespace OAI
namespace Falconer
 theorem scalar_dyadic_gap_ratio {n s H : ℕ} (hs : n+H ≤ s) :
    5*(1/2:ℝ)^s/(4*(1/2:ℝ)^n) ≤ (5/4:ℝ)*(1/2:ℝ)^H := by
  have hpow : (1/2:ℝ)^s ≤ (1/2:ℝ)^n*(1/2:ℝ)^H := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  apply (div_le_iff₀ (by positivity : 0 < 4*(1/2:ℝ)^n)).2
  nlinarith
 theorem scalar_dyadic_gap_geometry {n s N : ℕ} (hn : n+2 ≤ s) (hs : s ≤ N) :
    15*(1/2:ℝ)^s < 4*(1/2:ℝ)^n ∧
      (1/2:ℝ)^N ≤ 5*(1/2:ℝ)^s/(4*(1/2:ℝ)^n) := by
  have hpow : (1/2:ℝ)^s ≤ (1/2:ℝ)^n/4 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) hn
    rw [pow_add] at hh
    norm_num at hh
    linarith
  have hpos : 0 < (1/2:ℝ)^n := by positivity
  have hle : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hNs : (1/2:ℝ)^N ≤ (1/2:ℝ)^s :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  constructor
  · linarith
  · apply hNs.trans
    apply (le_div_iff₀ (by positivity : 0 < 4*(1/2:ℝ)^n)).2
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s]
 theorem scalar_dyadic_bunch_small {n s H M : ℕ} {K κ : ℝ}
    (hs : n+H ≤ s) (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (hsmall : 16*(M:ℝ)^4*K*((5/4:ℝ)*(1/2:ℝ)^H)^κ ≤ 1/4) :
    16*(M:ℝ)^4*K*(5*(1/2:ℝ)^s/(4*(1/2:ℝ)^n))^κ ≤ 1/4 := by
  apply le_trans _ hsmall
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow (by positivity) (scalar_dyadic_gap_ratio hs) hκ
 theorem scalarPathCenter_unit (p : List (Fin 1 → Bool)) :
    0 ≤ scalarPathCenter p ∧ scalarPathCenter p ≤ 1 := by
  have hh := (⟨0,1⟩ : DyadicCube 1).descendant_subset p
    (((⟨0,1⟩ : DyadicCube 1).descendant p).center_mem
      ((⟨0,1⟩ : DyadicCube 1).descendant_side_pos (by norm_num) p))
  have hcoord := hh 0
  change 0 ≤ scalarPathCenter p ∧ scalarPathCenter p < 0+1 at hcoord
  exact ⟨hcoord.1,by linarith [hcoord.2]⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarBunchProducts
section
namespace OAI
namespace Falconer
 theorem scalar_list_product_powers {α : Type*} (L : List α) (f : α → ℕ) :
    (∏ i ∈ Finset.range L.length, (L.map (fun x => 2^(f x))).getD i 1) =
      2^((L.map f).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [Finset.prod_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero]
    rw [ih,pow_add,Nat.mul_comm]
 theorem scalar_list_sum_logs {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i ∈ Finset.range L.length, Real.log ((L.map f).getD i 1 : ℝ)) =
      (L.map (fun x => Real.log (f x : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero]
    rw [ih,add_comm]
 theorem scalarBunchBoundary_length (lo : ℕ) (bs : List ScalarBunch) :
    scalarBunchBoundary lo bs bs.length = lo := by
  apply List.getD_eq_default
  simp
namespace Regularization
 theorem scalar_prefix_points_subset (Q : Finset (CellPath 1)) (a : ℕ) (x : ℝ) :
    scalarPrefixPoints Q a x ⊆ Q.image scalarPathCenter :=
  Finset.image_subset_image (Finset.filter_subset _ _)
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchSizes
section
namespace OAI
namespace Falconer
public def scalarBunchGroup (P : ℕ) (b : ScalarBunch) : ℕ := 2^(P*(b.stop-b.start))
 theorem ScalarBunch.length_pos (b : ScalarBunch) : 0 < b.stop-b.start := by
  have h1 := b.start_lt_cut
  have h2 := b.cut_le_stop
  omega
 theorem scalar_bunch_group_large {P : ℕ} (hP : 18 ≤ P) (b : ScalarBunch) :
    83521 ≤ scalarBunchGroup P b := by
  have hx : 18 ≤ P*(b.stop-b.start) := by
    have hh := Nat.mul_le_mul_left P (show 1 ≤ b.stop-b.start from b.length_pos)
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  exact (by norm_num : 83521 ≤ 2^18).trans hpow
 theorem scalar_bunch_group_room (w : ℕ → ℕ) {P : ℕ} (hP : 2 ≤ P) (b : ScalarBunch)
    (hgood : ScalarBunchGood (fun i => (w i:ℝ)) (2*(P:ℝ)) b) :
    2*scalarBunchGroup P b ≤ 2^(∑ i ∈ Finset.Ico b.start b.cut, w i) := by
  have hx : 2 ≤ P*(b.stop-b.start) := by
    have hh := Nat.mul_le_mul_left P (show 1 ≤ b.stop-b.start from b.length_pos)
    omega
  have hxR : (2:ℝ) ≤ (P:ℝ)*((b.stop-b.start:ℕ):ℝ) := by exact_mod_cast hx
  have hr := hgood.retained
  have hs : ((P*(b.stop-b.start)+1:ℕ):ℝ) ≤
      ((∑ i ∈ Finset.Ico b.start b.cut, w i):ℝ) := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith
  have hsN : P*(b.stop-b.start)+1 ≤ ∑ i ∈ Finset.Ico b.start b.cut, w i := by exact_mod_cast hs
  calc
    2*scalarBunchGroup P b = 2^(P*(b.stop-b.start)+1) := by
      simp only [scalarBunchGroup,pow_succ]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsN
 theorem ScalarBunchChain.group_log_sum {top lo P : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) :
    (bs.map (fun b => Real.log (scalarBunchGroup P b:ℝ))).sum =
      (P:ℝ)*((top-lo:ℕ):ℝ)*Real.log 2 := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    have he : ((b.stop-lo:ℕ):ℝ) = ((b.stop-b.start:ℕ):ℝ)+((b.start-lo:ℕ):ℝ) := by
      have hlo := h.start_le
      have h1 := b.start_lt_cut
      have h2 := b.cut_le_stop
      exact_mod_cast (show b.stop-lo = (b.stop-b.start)+(b.start-lo) by omega)
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [scalarBunchGroup,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
    rw [he]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchMargins
section
namespace OAI
namespace Falconer
 theorem scalar_increasing_endpoint_gap (e : ℕ → ℕ) (he : StrictMono e)
    {a b : ℕ} (hab : a ≤ b) : e a+(b-a) ≤ e b := by
  have hh := he.add_le_nat (b-a) a
  simpa only [Nat.sub_add_cancel hab,Nat.add_comm] using hh
 theorem scalar_bunch_margin (e n : ℕ → ℕ) (he : StrictMono e) (B C : ℕ)
    (b : ScalarBunch) (hporous : n (e b.cut-1)+C ≤ B*e b.cut) :
    n (e b.cut-1)+(C+B*(b.stop-b.cut)) ≤ B*e b.stop := by
  have hg := Nat.mul_le_mul_left B (scalar_increasing_endpoint_gap e he b.cut_le_stop)
  rw [Nat.mul_add] at hg
  omega
 theorem scalar_bunch_long_margin (e n : ℕ → ℕ) (he : StrictMono e) (B C : ℕ)
    {b : ScalarBunch} {w : ℕ → ℝ} {theta : ℝ}
    (hgood : ScalarBunchGood w theta b)
    (hporous : n (e b.cut-1)+C ≤ B*e b.cut) :
    (b.stop = b.cut ∧ b.stop-b.start ≤ 1000 ∧
      n (e b.cut-1)+C ≤ B*e b.stop) ∨
    (b.stop-b.start ≤ 200*(b.stop-b.cut) ∧
      n (e b.cut-1)+(C+B*(b.stop-b.cut)) ≤ B*e b.stop) := by
  rcases hgood.gap with ⟨hcut,hlen⟩ | hlen
  · left
    exact ⟨hcut,hlen,by simpa only [hcut] using hporous⟩
  · right
    exact ⟨hlen,scalar_bunch_margin e n he B C b hporous⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchBudget
section
namespace OAI
namespace Falconer
 theorem scalar_bunch_log_weight (P H : ℕ) (b : ScalarBunch) {K κ : ℝ} (hK : 0 < K) :
    Real.log (16*(scalarBunchGroup P b:ℝ)^4*K*((5/4:ℝ)*(1/2:ℝ)^H)^κ) =
      4*Real.log 2 + 4*(P:ℝ)*((b.stop-b.start:ℕ):ℝ)*Real.log 2 + Real.log K +
        κ*(Real.log (5/4:ℝ)-(H:ℝ)*Real.log 2) := by
  have hgroup : 0 < (scalarBunchGroup P b:ℝ) := by
    unfold scalarBunchGroup
    positivity
  have h16 : Real.log (16:ℝ) = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  have hhalf : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt hK),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_rpow (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,h16,hhalf]
  simp only [scalarBunchGroup,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
  ring
 theorem scalar_bunch_uniform_budget {P B C : ℕ} {K κ : ℝ} (hK : 0 < K)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (b : ScalarBunch) {w : ℕ → ℝ} {theta : ℝ} (hgood : ScalarBunchGood w theta b) :
    16*(scalarBunchGroup P b:ℝ)^4*K*
      ((5/4:ℝ)*(1/2:ℝ)^(C+B*(b.stop-b.cut)))^κ ≤ 1/4 := by
  have hgroup : 0 < (scalarBunchGroup P b:ℝ) := by
    unfold scalarBunchGroup
    positivity
  have ht : (0:ℝ) ≤ ((b.stop-b.cut:ℕ):ℝ) := Nat.cast_nonneg _
  have hp : (0:ℝ) ≤ (P:ℝ) := Nat.cast_nonneg _
  have hlen : 4*(P:ℝ)*((b.stop-b.start:ℕ):ℝ) ≤
      4000*(P:ℝ)+κ*(B:ℝ)*((b.stop-b.cut:ℕ):ℝ) := by
    rcases hgood.gap with ⟨hzero,hsmall⟩ | hlarge
    · have hs : ((b.stop-b.start:ℕ):ℝ) ≤ 1000 := by exact_mod_cast hsmall
      have hz : b.stop-b.cut = 0 := by omega
      simp only [hz,Nat.cast_zero,mul_zero,add_zero]
      nlinarith
    · have hl : ((b.stop-b.start:ℕ):ℝ) ≤ 200*((b.stop-b.cut:ℕ):ℝ) := by exact_mod_cast hlarge
      have hm := mul_le_mul_of_nonneg_right hB ht
      nlinarith
  have hlog64 : Real.log (64*K) = 6*Real.log 2+Real.log K := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hK),show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
    norm_num
  have hquarter : Real.log (1/4:ℝ) = -2*Real.log 2 := by
    rw [show (1/4:ℝ) = ((2:ℝ)^2)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
    norm_num
  apply (Real.log_le_log_iff (by positivity) (by norm_num : (0:ℝ) < 1/4)).1
  rw [scalar_bunch_log_weight P _ b hK,hquarter]
  simp only [Nat.cast_add,Nat.cast_mul]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hlen hlog2.le
  rw [hlog64] at hC
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarBranchGrowth
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem scalar_branch_union_separated {α : Type*} (v : α → ℝ) (S : Finset α)
    (F : α → Finset α) {D ρ r : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ |v x-v y|)
    (hF : ∀ x ∈ S, ∀ y ∈ F x, ∀ z ∈ F x, y ≠ z → ρ ≤ |v y-v z|)
    (hm : ∀ x ∈ S, ∀ y ∈ F x, |v y-v x| ≤ r)
    (hgap : ρ+2*r ≤ D) :
    ∀ y ∈ S.biUnion F, ∀ z ∈ S.biUnion F, y ≠ z → ρ ≤ |v y-v z| := by
  intro y hy z hz hyz
  obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp hz
  by_cases hxw : x = w
  · subst w
    exact hF x hx y hy z hz hyz
  · have h0 := hS x hx w hw hxw
    have h1 := hm x hx y hy
    have h2 := hm w hw z hz
    have ht : |v x-v w| ≤ |v y-v x|+|v y-v z|+|v z-v w| := by
      calc
        _ ≤ |v x-v y|+|v y-v w| := abs_sub_le _ _ _
        _ ≤ |v x-v y|+(|v y-v z|+|v z-v w|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
        _ = _ := by rw [abs_sub_comm (v x) (v y)]; ring
    linarith
 theorem scalar_branch_union_card {α : Type*} (v : α → ℝ) (S : Finset α)
    (F : α → Finset α) (J : ℕ) {D r : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ |v x-v y|)
    (hcard : ∀ x ∈ S, (F x).card = J)
    (hm : ∀ x ∈ S, ∀ y ∈ F x, |v y-v x| ≤ r)
    (hgap : 2*r < D) : (S.biUnion F).card = S.card*J := by
  have hd : (S : Set α).PairwiseDisjoint F := by
    intro x hx w hw hxw
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have h0 := hS x hx w hw hxw
    have h1 := hm x hx y hy
    have h2 := hm w hw y hz
    have ht : |v x-v w| ≤ |v y-v x|+|v y-v w| := by
      simpa only [abs_sub_comm (v x) (v y)] using abs_sub_le (v x) (v y) (v w)
    linarith
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ _x ∈ S, J := Finset.sum_congr rfl (fun x hx => hcard x hx)
    _ = _ := by simp
 theorem scalar_finite_branch_growth {α : Type*} (v : α → ℝ) (P : ℕ → α → Prop)
    (N J : ℕ) (r b : ℕ → ℝ) (root : α) (hroot : P 0 root)
    (hb : ∀ n ≤ N, 0 < b n)
    (hgap : ∀ n < N, b (n+1)+2*r n ≤ b n)
    (hstep : ∀ n < N, ∀ x, P n x → ∃ F : Finset α,
      F.card = J ∧ (∀ y ∈ F, P (n+1) y) ∧
      (∀ y ∈ F, |v y-v x| ≤ r n) ∧
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → b (n+1) ≤ |v y-v z|)) :
    ∃ S : Finset α, S.card = J^N ∧ (∀ x ∈ S, P N x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → b N ≤ |v x-v y| := by
  suffices hh : ∀ n ≤ N, ∃ S : Finset α, S.card = J^n ∧ (∀ x ∈ S, P n x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → b n ≤ |v x-v y| from hh N le_rfl
  intro n hn
  induction n with
  | zero =>
    refine ⟨{root},by simp,?_,?_⟩
    · intro x hx
      simpa only [Finset.mem_singleton.mp hx] using hroot
    · intro x hx y hy hne
      exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  | succ n ih =>
    obtain ⟨S,hcard,hP,hsep⟩ := ih (by omega)
    have hnN : n < N := by omega
    have hex : ∀ x, ∃ F : Finset α, x ∈ S →
        F.card = J ∧ (∀ y ∈ F, P (n+1) y) ∧
        (∀ y ∈ F, |v y-v x| ≤ r n) ∧
        (∀ y ∈ F, ∀ z ∈ F, y ≠ z → b (n+1) ≤ |v y-v z|) := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨F,hF⟩ := hstep n hnN x (hP x hx)
        exact ⟨F,fun _ => hF⟩
      · exact ⟨∅,fun h => False.elim (hx h)⟩
    choose F hF using hex
    have hmotion := fun x hx => (hF x hx).2.2.1
    have hchildren := fun x hx => (hF x hx).2.2.2
    refine ⟨S.biUnion F,?_,?_,?_⟩
    · rw [scalar_branch_union_card v S F J hsep (fun x hx => (hF x hx).1)
        hmotion (by have := hb (n+1) hn; have := hgap n hnN; linarith),hcard,pow_succ]
    · intro y hy
      obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp hy
      exact (hF x hx).2.1 y hy
    · exact scalar_branch_union_separated v S F hsep hchildren hmotion (hgap n hnN)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBinaryGrowth
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_binary_growth {N k J : ℕ} (f : (Fin N → Bool) → ℝ)
    (A : Finset ℝ) (hf : ∀ w, f w ∈ A)
    (ε R ell b : ℕ → ℝ) (L : ℕ → ℕ) (hJ : 0 < J)
    (hε : ∀ n < N, 0 < ε n) (hb : ∀ n ≤ N, 0 < b n)
    (hlo : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      ell n ≤ |f (Function.update w n true)-f w|)
    (hhi : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      |f (Function.update w n true)-f w| ≤ R n)
    (hR : ∀ n < N, R n ≤ (L n:ℝ)*ε n)
    (hsize : ∀ n < N, (2*L n+1)*J ≤ k)
    (hmargin : ∀ n < N, b (n+1)+2*(J:ℝ)*ε n ≤ ell n)
    (hgap : ∀ n < N, b (n+1)+2*(J:ℝ)*R n ≤ b n) :
    ∃ E : Finset ℝ, E ⊆ k • A ∧ E.card = (J+1)^N ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → b N ≤ |x-y| := by
  let P : ℕ → (Fin k → Fin N → Bool) → Prop :=
    fun n c => ∀ i, ScalarBinaryTail n (c i)
  let root : Fin k → Fin N → Bool := fun _ _ => false
  have hroot : P 0 root := fun _ _ _ => rfl
  have hstep : ∀ n < N, ∀ c, P n c →
      ∃ F : Finset (Fin k → Fin N → Bool), F.card = J+1 ∧
        (∀ d ∈ F, P (n+1) d) ∧
        (∀ d ∈ F, |scalarBinarySum f d-scalarBinarySum f c| ≤ (J:ℝ)*R n) ∧
        (∀ d ∈ F, ∀ d' ∈ F, d ≠ d' → b (n+1) ≤ |scalarBinarySum f d-scalarBinarySum f d'|) := by
    intro n hn c hc
    let n' : Fin N := ⟨n,hn⟩
    obtain ⟨e,_,htail,hmotion,hsep⟩ := scalar_binary_branch f c n' hc (hε n hn)
      (hlo n') (hhi n') (L n) J hJ (hR n hn) (hsize n hn) (hmargin n hn)
    let child := fun j => scalarBinaryStep c n' ((Finset.range j).image e)
    have hinj : Set.InjOn child (Finset.range (J+1) : Set ℕ) := by
      intro i hi j hj hij
      by_contra hne
      have hs := hsep i (by have := Finset.mem_range.mp hi; omega)
        j (by have := Finset.mem_range.mp hj; omega) hne
      change b (n+1) ≤ |scalarBinarySum f (child i)-scalarBinarySum f (child j)| at hs
      rw [hij,sub_self,abs_zero] at hs
      exact (not_le_of_gt (hb (n+1) (by omega))) hs
    refine ⟨(Finset.range (J+1)).image child,?_,?_,?_,?_⟩
    · rw [Finset.card_image_of_injOn hinj,Finset.card_range]
    · intro d hd
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
      exact htail j (by have := Finset.mem_range.mp hj; omega)
    · intro d hd
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
      have hjJ : j ≤ J := by have := Finset.mem_range.mp hj; omega
      have hk : 0 < k := (Nat.mul_pos (by omega) hJ).trans_le (hsize n hn)
      let i0 : Fin k := ⟨0,hk⟩
      have hRn : 0 ≤ R n := (abs_nonneg _).trans (hhi n' (c i0) (hc i0))
      exact (hmotion j hjJ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ) hRn)
    · intro d hd d' hd' hne
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd'
      exact hsep i (by have := Finset.mem_range.mp hi; omega)
        j (by have := Finset.mem_range.mp hj; omega) (fun hij => hne (congrArg child hij))
  obtain ⟨S,hcard,_,hsep⟩ := scalar_finite_branch_growth (scalarBinarySum f) P N (J+1)
    (fun n => (J:ℝ)*R n) b root hroot hb (by simpa only [mul_assoc] using hgap) hstep
  have hinj : Set.InjOn (scalarBinarySum f) (S : Set (Fin k → Fin N → Bool)) := by
    intro c hc d hd heq
    by_contra hne
    have hs := hsep c hc d hd hne
    rw [heq,sub_self,abs_zero] at hs
    exact (not_le_of_gt (hb N le_rfl)) hs
  refine ⟨S.image (scalarBinarySum f),?_,?_,?_⟩
  · intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact scalar_binary_sum_mem f A hf c
  · rw [Finset.card_image_of_injOn hinj,hcard]
  · intro x hx y hy hxy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
    exact hsep c hc d hd (fun hcd => hxy (congrArg (scalarBinarySum f) hcd))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBinaryGeometric
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_scaled_binary_growth {N k J L : ℕ} {U : ℝ}
    (f : (Fin N → Bool) → ℝ) (A : Finset ℝ) (hf : ∀ w, f w ∈ A)
    (scale : ℕ → ℝ) (hs : ∀ n ≤ N, 0 < scale n) (hJ : 0 < J)
    (hcontract : ∀ n < N, scale (n+1)*(1+2*(J:ℝ)*U) ≤ scale n)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hk : (2*L+1)*J ≤ k)
    (hlo : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      2*scale ((n:ℕ)+1) ≤ |f (Function.update w n true)-f w|)
    (hhi : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      |f (Function.update w n true)-f w| ≤ U*scale ((n:ℕ)+1)) :
    ∃ E : Finset ℝ, E ⊆ k • A ∧ E.card = (J+1)^N ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → scale N ≤ |x-y| := by
  have hJr : 0 < (J:ℝ) := by exact_mod_cast hJ
  apply scalar_binary_growth f A hf (fun n => scale (n+1)/(4*(J:ℝ)))
    (fun n => U*scale (n+1)) (fun n => 2*scale (n+1)) (fun n => scale n) (fun _ => L) hJ
  · intro n hn
    exact div_pos (hs (n+1) (by omega)) (by positivity)
  · exact hs
  · exact hlo
  · exact hhi
  · intro n hn
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < 4*(J:ℝ) by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hL (hs (n+1) (by omega)).le
    calc
      U*scale (n+1)*(4*(J:ℝ)) = (4*(J:ℝ)*U)*scale (n+1) := by ring
      _ ≤ (L:ℝ)*scale (n+1) := hh
  · exact fun _ _ => hk
  · intro n hn
    have he : 2*(J:ℝ)*(scale (n+1)/(4*(J:ℝ))) = scale (n+1)/2 := by
      field_simp
      ring
    rw [he]
    have hp := (hs (n+1) (by omega)).le
    linarith
  · intro n hn
    calc
      scale (n+1)+2*(J:ℝ)*(U*scale (n+1)) = scale (n+1)*(1+2*(J:ℝ)*U) := by ring
      _ ≤ scale n := hcontract n hn
 theorem scalar_geometric_binary_growth {N k J L : ℕ} {r U : ℝ}
    (f : (Fin N → Bool) → ℝ) (A : Finset ℝ) (hf : ∀ w, f w ∈ A)
    (hr : 0 < r) (hJ : 0 < J)
    (hcontract : r*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hk : (2*L+1)*J ≤ k)
    (hlo : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      2*r^((n:ℕ)+1) ≤ |f (Function.update w n true)-f w|)
    (hhi : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      |f (Function.update w n true)-f w| ≤ U*r^((n:ℕ)+1)) :
    ∃ E : Finset ℝ, E ⊆ k • A ∧ E.card = (J+1)^N ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → r^N ≤ |x-y| := by
  apply scalar_scaled_binary_growth f A hf (fun n => r^n)
    (fun n _ => pow_pos hr n) hJ ?_ hL hk hlo hhi
  intro n _
  calc
    r^(n+1)*(1+2*(J:ℝ)*U) = r^n*(r*(1+2*(J:ℝ)*U)) := by rw [pow_succ]; ring
    _ ≤ r^n*1 := mul_le_mul_of_nonneg_left hcontract (pow_nonneg hr.le n)
    _ = _ := mul_one _
 theorem scalar_geometric_binary_cells {N k J L : ℕ} {r U : ℝ}
    (f : (Fin N → Bool) → ℝ) (A : Finset ℝ) (hf : ∀ w, f w ∈ A)
    (hr : 0 < r) (hJ : 0 < J)
    (hcontract : r*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hk : (2*L+1)*J ≤ k)
    (hlo : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      2*r^((n:ℕ)+1) ≤ |f (Function.update w n true)-f w|)
    (hhi : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      |f (Function.update w n true)-f w| ≤ U*r^((n:ℕ)+1)) :
    (J+1)^N ≤ (scalarCells (r^N) (k • A)).card := by
  obtain ⟨E,hE,hcard,hsep⟩ := scalar_geometric_binary_growth f A hf hr hJ hcontract hL hk hlo hhi
  rw [← hcard,← Finset.card_image_of_injOn (scalarCells_injective (pow_pos hr N) hsep)]
  exact Finset.card_le_card (Finset.image_subset_image hE)
 theorem scalar_geometric_binary_doubling_bound {N k J L : ℕ} {r U K : ℝ}
    (f : (Fin N → Bool) → ℝ) (A : Finset ℝ) (hf : ∀ w, f w ∈ A)
    (hA : A.Nonempty) (hr : 0 < r) (hJ : 0 < J)
    (hcontract : r*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hk : (2*L+1)*J ≤ k)
    (hlo : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      2*r^((n:ℕ)+1) ≤ |f (Function.update w n true)-f w|)
    (hhi : ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
      |f (Function.update w n true)-f w| ≤ U*r^((n:ℕ)+1))
    (hsmall : ((scalarCells (r^N) (A+A)).card:ℝ) ≤ K*(scalarCells (r^N) A).card) :
    (((J+1)^N:ℕ):ℝ) ≤ (k+2)*(2*K)^k*(scalarCells (r^N) A).card := by
  have hlo' : (((J+1)^N:ℕ):ℝ) ≤ ((scalarCells (r^N) (k • A)).card:ℝ) := by
    exact_mod_cast scalar_geometric_binary_cells f A hf hr hJ hcontract hL hk hlo hhi
  have hupper := scalar_pluennecke (r^N) A A hA hsmall k 0
  simp only [zero_nsmul,sub_zero,add_zero,Nat.cast_zero] at hupper
  exact hlo'.trans hupper
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarForkSumset
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_selected_fork_sumset {N copies J L : ℕ} {U : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 N) (hne : Q.Nonempty)
    (t : ℕ) (a b branch n : ℕ → ℕ)
    (hab : ∀ i < t, a i ≤ b i) (hnext : ∀ i < t, b i ≤ a (i+1))
    (hb : ∀ i < t, b i ≤ N)
    (hlevel : ∀ i < t, ScalarBranchingLevel Q (a i) (b i) (branch i) (n i))
    (hbranch : ∀ i < t, branch i ≠ 0)
    (scale : ℕ → ℝ) (hs : ∀ i ≤ t, 0 < scale i) (hJ : 0 < J)
    (hcontract : ∀ i < t, scale (i+1)*(1+2*(J:ℝ)*U) ≤ scale i)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hcopies : (2*L+1)*J ≤ copies)
    (hlow : ∀ i < t, 2*scale (i+1) ≤ 6*(1/2:ℝ)^(n i))
    (hhigh : ∀ i < t, 18*(1/2:ℝ)^(n i) ≤ U*scale (i+1)) :
    ∃ E : Finset ℝ, E ⊆ copies • Q.image scalarPathCenter ∧ E.card = (J+1)^t ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → scale t ≤ |x-y| := by
  obtain ⟨f,hf,hbits⟩ := scalar_selected_binary_forks Q hQ hne t a b branch n hab hnext hb hlevel hbranch
  apply scalar_scaled_binary_growth f (Q.image scalarPathCenter) hf scale hs hJ hcontract hL hcopies
  · intro i w hw
    exact (hlow i i.isLt).trans (hbits i w hw).1
  · intro i w hw
    exact (hbits i w hw).2.trans (hhigh i i.isLt)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarNonporousPowers
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_dyadic_shift (b n C : ℕ) (h : b ≤ n+C) :
    (1/2:ℝ)^n ≤ (2:ℝ)^C*(1/2:ℝ)^b := by
  have hh : (1/2:ℝ)^(n+C) ≤ (1/2:ℝ)^b :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have he : (1/2:ℝ)^(n+C)*(2:ℝ)^C = (1/2:ℝ)^n := by
    rw [pow_add,mul_assoc,← mul_pow]
    norm_num
  have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) C)
  rw [he] at hm
  simpa only [mul_comm] using hm
 theorem scalar_dyadic_contract {W : ℝ} (hW : 0 ≤ W) (B x y : ℕ)
    (hgap : x+B ≤ y) (hc : (1/2:ℝ)^B*W ≤ 1) :
    (1/2:ℝ)^y*W ≤ (1/2:ℝ)^x := by
  have hp : (1/2:ℝ)^y ≤ (1/2:ℝ)^(x+B) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hgap
  calc
    _ ≤ (1/2:ℝ)^(x+B)*W := mul_le_mul_of_nonneg_right hp hW
    _ = (1/2:ℝ)^x*((1/2:ℝ)^B*W) := by rw [pow_add,mul_assoc]
    _ ≤ (1/2:ℝ)^x*1 := mul_le_mul_of_nonneg_left hc (pow_nonneg (by norm_num) x)
    _ = _ := mul_one _
public noncomputable def scalarSelectedScale (B : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℝ :=
  if i = 0 then (1/2:ℝ)^(B*g 0) else (1/2:ℝ)^(B*(g (i-1)+1))
 theorem scalarSelectedScale_succ (B : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    scalarSelectedScale B g (i+1) = (1/2:ℝ)^(B*(g i+1)) := by
  simp [scalarSelectedScale]
 theorem scalarSelectedScale_pos (B : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    0 < scalarSelectedScale B g i := by
  unfold scalarSelectedScale
  split_ifs <;> positivity
 theorem scalarSelectedScale_contract {W : ℝ} (hW : 0 ≤ W) (B t : ℕ) (g : ℕ → ℕ)
    (hg : ∀ i < t, g i < g (i+1)) (hc : (1/2:ℝ)^B*W ≤ 1) :
    ∀ i < t, scalarSelectedScale B g (i+1)*W ≤ scalarSelectedScale B g i := by
  intro i hi
  rw [scalarSelectedScale_succ]
  by_cases hi0 : i = 0
  · subst i
    rw [scalarSelectedScale,if_pos rfl]
    apply scalar_dyadic_contract hW B _ _ _ hc
    simp only [Nat.mul_add,Nat.mul_one]
    exact le_rfl
  · rw [scalarSelectedScale,if_neg hi0]
    apply scalar_dyadic_contract hW B _ _ _ hc
    have hprev := hg (i-1) (by omega)
    have hie : i-1+1 = i := by omega
    rw [hie] at hprev
    have hm := Nat.mul_le_mul_left B (show g (i-1)+1+1 ≤ g i+1 by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using hm
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarNonporousGrowth
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_nonporous_growth {B M copies J L C : ℕ} {U : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (branch n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (branch i) (n i))
    (t : ℕ) (g : ℕ → ℕ) (hg : ∀ i < t, g i < g (i+1)) (hgM : ∀ i < t, g i < M)
    (hbranch : ∀ i < t, branch (g i) ≠ 0)
    (hpor : ∀ i < t, B*(g i+1) ≤ n (g i)+C)
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hcopies : (2*L+1)*J ≤ copies) :
    ∃ E : Finset ℝ, E ⊆ copies • Q.image scalarPathCenter ∧ E.card = (J+1)^t ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (1/2:ℝ)^(B*M) ≤ |x-y| := by
  by_cases ht0 : t = 0
  · have hA : (Q.image scalarPathCenter).Nonempty := hne.image scalarPathCenter
    have hsum : (copies • Q.image scalarPathCenter).Nonempty := hA.nsmul
    obtain ⟨x,hx⟩ := hsum
    refine ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp [ht0],?_⟩
    intro y hy z hz hyz
    exact False.elim (hyz ((Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm))
  have hU0 : 0 ≤ U := (by positivity : (0:ℝ) ≤ 18*(2:ℝ)^C).trans hU
  have hW : 0 ≤ 1+2*(J:ℝ)*U := by positivity
  have hscale := scalarSelectedScale_contract hW B t g hg hcontract
  have hlower : ∀ i < t,
      2*scalarSelectedScale B g (i+1) ≤ 6*(1/2:ℝ)^(n (g i)) := by
    intro i hi
    rw [scalarSelectedScale_succ]
    have hn := (hlevel (g i) (hgM i hi)).level_hi
    have hp : (1/2:ℝ)^(B*(g i+1)) ≤ (1/2:ℝ)^(n (g i)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hp0 : 0 ≤ (1/2:ℝ)^(n (g i)) := by positivity
    linarith
  have hupper : ∀ i < t,
      18*(1/2:ℝ)^(n (g i)) ≤ U*scalarSelectedScale B g (i+1) := by
    intro i hi
    rw [scalarSelectedScale_succ]
    have hh := scalar_dyadic_shift (B*(g i+1)) (n (g i)) C (hpor i hi)
    calc
      _ ≤ 18*((2:ℝ)^C*(1/2:ℝ)^(B*(g i+1))) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = (18*(2:ℝ)^C)*(1/2:ℝ)^(B*(g i+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hU (by positivity)
  obtain ⟨E,hE,hcard,hsep⟩ := scalar_selected_fork_sumset Q hQ hne t
    (fun i => B*g i) (fun i => B*(g i+1)) (fun i => branch (g i)) (fun i => n (g i))
    (fun i _ => Nat.mul_le_mul_left B (Nat.le_succ _))
    (fun i hi => Nat.mul_le_mul_left B (by have := hg i hi; omega))
    (fun i hi => Nat.mul_le_mul_left B (by have := hgM i hi; omega))
    (fun i hi => hlevel (g i) (hgM i hi)) hbranch
    (scalarSelectedScale B g) (fun i _ => scalarSelectedScale_pos B g i) hJ hscale hL hcopies hlower hupper
  refine ⟨E,hE,hcard,?_⟩
  have hfinal : (1/2:ℝ)^(B*M) ≤ scalarSelectedScale B g t := by
    rw [scalarSelectedScale,if_neg ht0]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.mul_le_mul_left B (by have := hgM (t-1) (by omega); omega))
  exact fun x hx y hy hxy => hfinal.trans (hsep x hx y hy hxy)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSumsetPacking
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_separated_sumset_bound {δ K : ℝ} (hδ : 0 < δ)
    (A : Finset ℝ) (hA : A.Nonempty)
    (hsmall : ((scalarCells δ (A+A)).card:ℝ) ≤ K*(scalarCells δ A).card)
    (copies : ℕ) (E : Finset ℝ) (hE : E ⊆ copies • A)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ |x-y|) :
    (E.card:ℝ) ≤ (copies+2)*(2*K)^copies*(scalarCells δ A).card := by
  have hl : E.card ≤ (scalarCells δ (copies • A)).card := by
    rw [← Finset.card_image_of_injOn (scalarCells_injective hδ hsep)]
    exact Finset.card_le_card (Finset.image_subset_image hE)
  have hu := scalar_pluennecke δ A A hA hsmall copies 0
  simp only [zero_nsmul,sub_zero,add_zero,Nat.cast_zero] at hu
  exact (show (E.card:ℝ) ≤ ((scalarCells δ (copies • A)).card:ℝ) by exact_mod_cast hl).trans hu
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarNonporousDoubling
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_nonporous_doubling_bound {B M copies J L C : ℕ} {U K : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (branch n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (branch i) (n i))
    (t : ℕ) (g : ℕ → ℕ) (hg : ∀ i < t, g i < g (i+1)) (hgM : ∀ i < t, g i < M)
    (hbranch : ∀ i < t, branch (g i) ≠ 0)
    (hpor : ∀ i < t, B*(g i+1) ≤ n (g i)+C)
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hcopies : (2*L+1)*J ≤ copies)
    (hK : 0 ≤ K)
    (hsmall : ((scalarCells ((1/2:ℝ)^(B*M))
      (Q.image scalarPathCenter+Q.image scalarPathCenter)).card:ℝ) ≤
      K*(scalarCells ((1/2:ℝ)^(B*M)) (Q.image scalarPathCenter)).card) :
    (((J+1)^t:ℕ):ℝ) ≤ (copies+2)*(2*K)^copies*(Q.card:ℝ) := by
  obtain ⟨E,hE,hcard,hsep⟩ := scalar_nonporous_growth Q hQ hne branch n hlevel t g hg hgM
    hbranch hpor hU hJ hcontract hL hcopies
  have hA : (Q.image scalarPathCenter).Nonempty := hne.image scalarPathCenter
  have hh := scalar_separated_sumset_bound (pow_pos (by norm_num : (0:ℝ) < 1/2) (B*M))
    (Q.image scalarPathCenter) hA hsmall copies E hE hsep
  have hsize : ((scalarCells ((1/2:ℝ)^(B*M)) (Q.image scalarPathCenter)).card:ℝ) ≤ (Q.card:ℝ) := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_image_le (s := Q)))
  rw [hcard] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hsize (by positivity))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarLevelEnumeration
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_level_enumeration (M : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range M) :
    ∃ g : ℕ → ℕ, (∀ i < S.card, g i ∈ S) ∧
      (∀ i < S.card, g i < g (i+1)) ∧ (∀ i < S.card, g i < M) := by
  classical
  let E := S.orderIsoOfFin rfl
  let g := fun i : ℕ => if hi : i < S.card then (E ⟨i,hi⟩).val else M
  have hm : ∀ i < S.card, g i ∈ S := by
    intro i hi
    simpa only [g,dif_pos hi] using (E ⟨i,hi⟩).property
  have hb : ∀ i < S.card, g i < M := fun i hi => Finset.mem_range.mp (hS (hm i hi))
  refine ⟨g,hm,?_,hb⟩
  intro i hi
  by_cases hj : i+1 < S.card
  · have he : (E ⟨i,hi⟩).val < (E ⟨i+1,hj⟩).val := E.strictMono (by simp)
    simpa only [g,dif_pos hi,dif_pos hj] using he
  · simpa only [g,dif_pos hi,dif_neg hj] using hb i hi
public noncomputable def scalarNonporousLevels (M B C : ℕ) (branch n : ℕ → ℕ) : Finset ℕ :=
  (Finset.range M).filter fun i => branch i ≠ 0 ∧ B*(i+1) ≤ n i+C
 theorem scalar_nonporous_levels_bound {B M copies J L C : ℕ} {U K : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (branch n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (branch i) (n i))
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hcopies : (2*L+1)*J ≤ copies)
    (hK : 0 ≤ K)
    (hsmall : ((scalarCells ((1/2:ℝ)^(B*M))
      (Q.image scalarPathCenter+Q.image scalarPathCenter)).card:ℝ) ≤
      K*(scalarCells ((1/2:ℝ)^(B*M)) (Q.image scalarPathCenter)).card) :
    (((J+1)^(scalarNonporousLevels M B C branch n).card:ℕ):ℝ) ≤
      (copies+2)*(2*K)^copies*(Q.card:ℝ) := by
  let S := scalarNonporousLevels M B C branch n
  obtain ⟨g,hm,hg,hb⟩ := scalar_level_enumeration M S (Finset.filter_subset _ _)
  apply scalar_nonporous_doubling_bound Q hQ hne branch n hlevel S.card g hg hb
    (fun i hi => (Finset.mem_filter.mp (hm i hi)).2.1)
    (fun i hi => (Finset.mem_filter.mp (hm i hi)).2.2) hU hJ hcontract hL hcopies hK hsmall
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSignedRuzsa
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem sub_scalarCells_subset (δ : ℝ) (A B : Finset ℝ) :
    scalarCells δ A-scalarCells δ B ⊆ scalarCells δ (A-B) ∪
      ((scalarCells δ (A-B)).image fun z => z+1) := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  have hmem : ⌊a/δ-b/δ⌋ ∈ scalarCells δ (A-B) := by
    rw [← sub_div]
    exact Finset.mem_image.mpr ⟨a-b,Finset.sub_mem_sub ha hb,rfl⟩
  rcases floor_sub_carry (a/δ) (b/δ) with h | h
  · exact Finset.mem_union_left _ (h ▸ hmem)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,by omega⟩)
 theorem sub_scalarCells_card (δ : ℝ) (A B : Finset ℝ) :
    (scalarCells δ A-scalarCells δ B).card ≤ 2*(scalarCells δ (A-B)).card := by
  have hb := Finset.card_le_card (sub_scalarCells_subset δ A B)
  have hc := Finset.card_union_le (scalarCells δ (A-B))
    ((scalarCells δ (A-B)).image fun z => z+1)
  have hi := Finset.card_image_le (s := scalarCells δ (A-B)) (f := fun z => z+1)
  omega
 theorem scalar_ruzsa_sum_triangle (δ : ℝ) (A B C : Finset ℝ) :
    (scalarCells δ (A+C)).card*(scalarCells δ B).card ≤
      8*(scalarCells δ (B-A)).card*(scalarCells δ (B+C)).card := by
  have hR := Finset.ruzsa_triangle_inequality_add_sub_add
    (scalarCells δ A) (scalarCells δ B) (scalarCells δ C)
  calc
    _ ≤ (2*(scalarCells δ A+scalarCells δ C).card)*(scalarCells δ B).card :=
      Nat.mul_le_mul_right _ (scalarCells_add_card δ A C)
    _ = 2*((scalarCells δ B).card*(scalarCells δ A+scalarCells δ C).card) := by ring
    _ ≤ 2*((scalarCells δ B-scalarCells δ A).card*(scalarCells δ B+scalarCells δ C).card) :=
      Nat.mul_le_mul_left 2 hR
    _ ≤ 2*((2*(scalarCells δ (B-A)).card)*(2*(scalarCells δ (B+C)).card)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul (sub_scalarCells_card δ B A) (add_scalarCells_card δ B C))
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSubsetTransfer
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalarCells_mono (δ : ℝ) {A B : Finset ℝ} (hAB : A ⊆ B) :
    scalarCells δ A ⊆ scalarCells δ B := Finset.image_subset_image hAB
 theorem scalar_subset_sum_transfer (δ : ℝ) (A B C D : Finset ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hBA : B ⊆ A)
    (h0 : ((scalarCells δ (A+D)).card : ℝ) ≤ L)
    (h1 : ((scalarCells δ (B+C)).card : ℝ) ≤ L) :
    ((scalarCells δ (A+C)).card : ℝ)*(scalarCells δ B).card*(scalarCells δ D).card ≤ 64*L^3 := by
  have hBD : ((scalarCells δ (B+D)).card : ℝ) ≤ L :=
    (Nat.cast_le.mpr (Finset.card_le_card (scalarCells_mono δ
      (Finset.add_subset_add hBA (Finset.Subset.refl D))))).trans h0
  have hd : ((scalarCells δ (B-A)).card : ℝ)*(scalarCells δ D).card ≤ 8*L^2 := by
    have hh : ((scalarCells δ (B-A)).card : ℝ)*(scalarCells δ D).card ≤
        8*((scalarCells δ (B+D)).card : ℝ)*(scalarCells δ (A+D)).card := by
      exact_mod_cast scalar_ruzsa_triangle δ B D A
    have hprod := mul_le_mul hBD h0 (Nat.cast_nonneg _) hL
    nlinarith
  have hs : ((scalarCells δ (A+C)).card : ℝ)*(scalarCells δ B).card ≤
      8*((scalarCells δ (B-A)).card : ℝ)*L := by
    have hh : ((scalarCells δ (A+C)).card : ℝ)*(scalarCells δ B).card ≤
        8*((scalarCells δ (B-A)).card : ℝ)*(scalarCells δ (B+C)).card := by
      exact_mod_cast scalar_ruzsa_sum_triangle δ A B C
    exact hh.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc
    _ ≤ (8*((scalarCells δ (B-A)).card : ℝ)*L)*(scalarCells δ D).card :=
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = (8*L)*(((scalarCells δ (B-A)).card : ℝ)*(scalarCells δ D).card) := by ring
    _ ≤ (8*L)*(8*L^2) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring
 theorem scalar_subset_difference_transfer (δ : ℝ) (A B C D R : Finset ℝ)
    {L F : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F) (hBA : B ⊆ A)
    (h0 : ((scalarCells δ (A+D)).card : ℝ) ≤ L)
    (h1 : ((scalarCells δ (B+C)).card : ℝ) ≤ L)
    (hscale : ((scalarCells δ (R+C)).card : ℝ) ≤ F*L) :
    ((scalarCells δ (A-R)).card : ℝ)*(scalarCells δ B).card*
      (scalarCells δ D).card*(scalarCells δ C).card ≤ 512*F*L^4 := by
  have hsum := scalar_subset_sum_transfer δ A B C D hL hBA h0 h1
  have hdiff : ((scalarCells δ (A-R)).card : ℝ)*(scalarCells δ C).card ≤
      8*((scalarCells δ (A+C)).card : ℝ)*(F*L) := by
    have hh : ((scalarCells δ (A-R)).card : ℝ)*(scalarCells δ C).card ≤
        8*((scalarCells δ (A+C)).card : ℝ)*(scalarCells δ (R+C)).card := by
      exact_mod_cast scalar_ruzsa_triangle δ A C R
    exact hh.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  calc
    _ = (((scalarCells δ (A-R)).card : ℝ)*(scalarCells δ C).card)*
        ((scalarCells δ B).card*(scalarCells δ D).card) := by ring
    _ ≤ (8*((scalarCells δ (A+C)).card : ℝ)*(F*L))*
        ((scalarCells δ B).card*(scalarCells δ D).card) :=
      mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = (8*F*L)*(((scalarCells δ (A+C)).card : ℝ)*
        (scalarCells δ B).card*(scalarCells δ D).card) := by ring
    _ ≤ (8*F*L)*(64*L^3) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarBunchProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_bunch_projection_gain_of_leaves {N top lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (hne : Q.Nonempty) (d k : ℕ → ℕ)
    (hd : Monotone d) (hdtop : d top ≤ N)
    (hleaf : ∀ p ∈ Q.image (List.take (d top)), (prefixFiber Q (d top) p).card = 1)
    (n H M : ScalarBunch → ℕ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (4*(1/2:ℝ)^(n b)))
    (hH : ∀ b ∈ bs, 2 ≤ H b)
    (hmargin : ∀ b ∈ bs, n b+H b ≤ d b.stop)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ t ∈ B, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (hM : ∀ b ∈ bs, 83521 ≤ M b)
    (hbranch : ∀ b ∈ bs, 2*M b ≤ 2^(∑ i ∈ Finset.Ico b.start b.cut, k i))
    (hsmall : ∀ b ∈ bs, 16*(M b:ℝ)^4*K*((5/4:ℝ)*(1/2:ℝ)^(H b))^κ ≤ 1/4) :
    ∃ t ∈ B,
      (2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, k i)).sum) : ℝ)*
        Real.exp ((1/2:ℝ)*(bs.map (fun b => Real.log (M b:ℝ))).sum) ≤
      ((scalarCells ((1/2:ℝ)^N) ((Q.image scalarPathCenter)+
        (Q.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  have hgeo (b : ScalarBunch) (hb : b ∈ bs) :
      15*(1/2:ℝ)^(d b.stop) < 4*(1/2:ℝ)^(n b) ∧
      (1/2:ℝ)^N ≤ 5*(1/2:ℝ)^(d b.stop)/(4*(1/2:ℝ)^(n b)) := by
    exact scalar_dyadic_gap_geometry
      (by have h1 := hH b hb; have h2 := hmargin b hb; omega)
      ((hd (hchain.mem_bounds b hb).2).trans hdtop)
  let T := scalarBunchSeparatedTreeOfLeaves hchain Q hQ d k hd hdtop
    (fun b => 4*(1/2:ℝ)^(n b)) hlevels (fun b hb => by
      have hr : 0 < (1/2:ℝ)^(d b.stop) := by positivity
      linarith [(hgeo b hb).1]) hleaf
  let m : ℕ → ℕ := fun i => (bs.map M).getD i 1
  have hbound : ∀ i ≤ bs.length, ∀ x ∈ T.nodes i, |x| ≤ 1 := by
    intro i _hi x hx
    change x ∈ (Q.image (List.take (d (scalarBunchBoundary lo bs i)))).image scalarPathCenter at hx
    obtain ⟨p,_hp,rfl⟩ := Finset.mem_image.mp hx
    have hh := scalarPathCenter_unit p
    exact abs_le.mpr ⟨by linarith,hh.2⟩
  have hm : ∀ i < bs.length, 83521 ≤ m i := by
    intro i hi
    dsimp [m]
    rw [scalarBunchValue_at M 1 hi]
    exact hM bs[i] (List.getElem_mem hi)
  have hbr : ∀ i < bs.length, 2*m i ≤ T.branching i := by
    intro i hi
    change 2*(bs.map M).getD i 1 ≤
      (bs.map (fun b => 2^(∑ j ∈ Finset.Ico b.start b.cut, k j))).getD i 1
    rw [scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact hbranch bs[i] (List.getElem_mem hi)
  have hgap : ∀ i < bs.length, 15*T.radius i < T.gap i := by
    intro i hi
    change 15*(1/2:ℝ)^(d (scalarBunchBoundary lo bs i)) <
      (bs.map (fun b => 4*(1/2:ℝ)^(n b))).getD i 1
    rw [(hchain.boundary_edges i hi).1,scalarBunchValue_at _ _ hi]
    exact (hgeo bs[i] (List.getElem_mem hi)).1
  have hscale : ∀ i < bs.length, (1/2:ℝ)^N ≤ 5*T.radius i/T.gap i := by
    intro i hi
    change (1/2:ℝ)^N ≤ 5*(1/2:ℝ)^(d (scalarBunchBoundary lo bs i))/
      (bs.map (fun b => 4*(1/2:ℝ)^(n b))).getD i 1
    rw [(hchain.boundary_edges i hi).1,scalarBunchValue_at _ _ hi]
    exact (hgeo bs[i] (List.getElem_mem hi)).2
  have hsm : ∀ i < bs.length, 16*(m i:ℝ)^4*K*(5*T.radius i/T.gap i)^κ ≤ 1/4 := by
    intro i hi
    change 16*((bs.map M).getD i 1:ℝ)^4*K*
      (5*(1/2:ℝ)^(d (scalarBunchBoundary lo bs i))/
        (bs.map (fun b => 4*(1/2:ℝ)^(n b))).getD i 1)^κ ≤ 1/4
    rw [(hchain.boundary_edges i hi).1,scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact scalar_dyadic_bunch_small (hmargin bs[i] (List.getElem_mem hi)) hK hκ
      (hsmall bs[i] (List.getElem_mem hi))
  obtain ⟨q,hq⟩ := hne
  let x := scalarPathCenter (q.take (d lo))
  have hx : x ∈ T.nodes bs.length := by
    change x ∈ (Q.image (List.take (d (scalarBunchBoundary lo bs bs.length)))).image scalarPathCenter
    rw [scalarBunchBoundary_length]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
  obtain ⟨t,ht,hgain⟩ := T.grouped_projection_gain (by positivity) hK hbound B hB hBb hball
    m hm hbr hgap hscale hsm x hx x hx
  have hcard : (T.points bs.length x).card =
      2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, k i)).sum) := by
    rw [T.points_card (by positivity) bs.length le_rfl x hx]
    exact scalar_list_product_powers bs _
  have hlog : (∑ i ∈ Finset.range bs.length, Real.log (m i:ℝ)) =
      (bs.map (fun b => Real.log (M b:ℝ))).sum := scalar_list_sum_logs bs M
  rw [hcard,hlog] at hgain
  have hsub : T.points bs.length x ⊆ Q.image scalarPathCenter :=
    scalar_prefix_points_subset Q _ x
  have hsub' := scalarCells_mono ((1/2:ℝ)^N)
    (Finset.add_subset_add hsub (Finset.image_subset_image (f := fun x => t*x) hsub))
  refine ⟨t,ht,?_⟩
  have hnat := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub')
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hgain.trans hnat
 theorem scalar_bunch_projection_gain {N top lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (hne : Q.Nonempty) (d k : ℕ → ℕ)
    (hd : Monotone d) (hdtop : d top = N) (n H M : ScalarBunch → ℕ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (4*(1/2:ℝ)^(n b)))
    (hH : ∀ b ∈ bs, 2 ≤ H b)
    (hmargin : ∀ b ∈ bs, n b+H b ≤ d b.stop)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ t ∈ B, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (hM : ∀ b ∈ bs, 83521 ≤ M b)
    (hbranch : ∀ b ∈ bs, 2*M b ≤ 2^(∑ i ∈ Finset.Ico b.start b.cut, k i))
    (hsmall : ∀ b ∈ bs, 16*(M b:ℝ)^4*K*((5/4:ℝ)*(1/2:ℝ)^(H b))^κ ≤ 1/4) :
    ∃ t ∈ B,
      (2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, k i)).sum) : ℝ)*
        Real.exp ((1/2:ℝ)*(bs.map (fun b => Real.log (M b:ℝ))).sum) ≤
      ((scalarCells ((1/2:ℝ)^N) ((Q.image scalarPathCenter)+
        (Q.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  apply scalar_bunch_projection_gain_of_leaves hchain Q hQ hne d k hd hdtop.le _
    n H M hlevels hH hmargin hK hκ B hB hBb hball hM hbranch hsmall
  rw [hdtop]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 1 N q).mp (hQ hq)
  have ht : q.take N = q := by rw [← hlen,List.take_length]
  rw [ht,prefixFiber_leaf hQ hq]
  simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGreedyPorousGain
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_greedy_porous_gain {B0 C P M T : ℕ}
    (hC2 : 2 ≤ C) (hP : 18 ≤ P) (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 (B0*M)) (hne : L.Nonempty) (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B0*i) (B0*(i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T = M)
    (hporous : ∀ j, 0 < j → j ≤ T → n (e j-1)+C ≤ B0*e j)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB0 : 800*(P:ℝ) ≤ κ*(B0:ℝ))
    (S : Finset ℝ) (hS : S.Nonempty) (hSb : ∀ t ∈ S, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B0*M) ≤ t → t ≤ 1 →
      scalarBallMass S u t ≤ K*t^κ*(S.card : ℝ)) :
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain T lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood (fun i => (scalarCompressedBranch e k i:ℝ)) (2*(P:ℝ)) b) ∧
      (∑ i ∈ Finset.range lo, (scalarCompressedBranch e k i:ℝ)) ≤ 2*(P:ℝ)*(lo:ℝ) ∧
      ((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        (scalarCompressedBranch e k i:ℝ))).sum ≤ 2*(P:ℝ)*((T-lo:ℕ):ℝ)/100) ∧
      ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
        L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
          scalarCompressedBranch e k i)).sum)*Q.card ∧
        ∃ t ∈ S,
          (2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut,
            scalarCompressedBranch e k i)).sum):ℝ)*
            Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤
          ((scalarCells ((1/2:ℝ)^(B0*M)) ((L.image scalarPathCenter)+
            (L.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  obtain ⟨lo,bs,hchain,hgoods,hprefix,hloss,_⟩ :=
    scalar_bunching_total_weights (fun i => (scalarCompressedBranch e k i:ℝ))
      (by positivity : 0 ≤ 2*(P:ℝ)) T
  have hd : Monotone (fun i : ℕ => B0*i) := fun _ _ hij => Nat.mul_le_mul_left B0 hij
  have hdN : ∀ i ≤ M, B0*i ≤ B0*M := fun i hi => Nat.mul_le_mul_left B0 hi
  obtain ⟨Q,hQL,hQne,hsize,_,hQlevels⟩ := scalar_compressed_bunch_pruning hchain L hL hne
    (fun i => B0*i) k n hd hdN rfl hlevel e he heT
  let w := scalarCompressedBranch e k
  let H := fun b : ScalarBunch => C+B0*(b.stop-b.cut)
  have hmargin : ∀ b ∈ bs, n (e b.cut-1)+H b ≤ B0*e b.stop := by
    intro b hb
    have hbc : b.cut ≤ T := b.cut_le_stop.trans (hchain.mem_bounds b hb).2
    exact scalar_bunch_margin e n he B0 C b
      (hporous b.cut (by have hh := b.start_lt_cut; omega) hbc)
  have hgroups : ∀ b ∈ bs, 2*scalarBunchGroup P b ≤
      2^(∑ i ∈ Finset.Ico b.start b.cut, w i) :=
    fun b hb => scalar_bunch_group_room w (by omega) b (hgoods b hb)
  have hsmall : ∀ b ∈ bs, 16*(scalarBunchGroup P b:ℝ)^4*K*
      ((5/4:ℝ)*(1/2:ℝ)^(H b))^κ ≤ 1/4 :=
    fun b hb => scalar_bunch_uniform_budget hK hC hB0 b (hgoods b hb)
  obtain ⟨t,ht,hgain⟩ := scalar_bunch_projection_gain hchain Q (hQL.trans hL) hQne
    (fun j => B0*e j) w (fun i j hij => Nat.mul_le_mul_left B0 (he.monotone hij))
    (by rw [heT]) (fun b => n (e b.cut-1)) H (scalarBunchGroup P) hQlevels
    (fun b _ => by dsimp [H]; omega) hmargin hK.le hκ S hS hSb hball
    (fun b _ => scalar_bunch_group_large hP b) hgroups hsmall
  rw [hchain.group_log_sum] at hgain
  have hsub := Finset.image_subset_image (f := scalarPathCenter) hQL
  have hcover := scalarCells_mono ((1/2:ℝ)^(B0*M))
    (Finset.add_subset_add hsub (Finset.image_subset_image (f := fun x => t*x) hsub))
  refine ⟨lo,bs,hchain,hgoods,hprefix,hloss,Q,hQL,hQne,hsize,t,ht,?_⟩
  dsimp [w] at hgain
  have he : (1/2:ℝ)*((P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) =
      (1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2 := by ring
  rw [he] at hgain
  exact hgain.trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hcover))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSingletonFibers
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_singleton_fibers_mono {L Q : Finset (CellPath 1)} {a : ℕ}
    (hQL : Q ⊆ L)
    (hL : ∀ p ∈ L.image (List.take a), (prefixFiber L a p).card = 1) :
    ∀ p ∈ Q.image (List.take a), (prefixFiber Q a p).card = 1 := by
  classical
  intro p hp
  have hsub : prefixFiber Q a p ⊆ prefixFiber L a p := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨hQL (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩
  have hcard := Finset.card_le_card hsub
  rw [hL p (Finset.image_subset_image hQL hp)] at hcard
  have hpos := (prefixFiber_nonempty hp).card_pos
  omega
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarTerminalPorousGain
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_terminal_porous_gain {N B0 C P M T : ℕ}
    (hC2 : 2 ≤ C) (hP : 18 ≤ P) (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (hN : B0*M ≤ N)
    (hleaf : ∀ p ∈ L.image (List.take (B0*M)), (prefixFiber L (B0*M) p).card = 1)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B0*i) (B0*(i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T = M)
    (hporous : ∀ j, 0 < j → j ≤ T → n (e j-1)+C ≤ B0*e j)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB0 : 800*(P:ℝ) ≤ κ*(B0:ℝ))
    (S : Finset ℝ) (hS : S.Nonempty) (hSb : ∀ t ∈ S, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass S u t ≤ K*t^κ*(S.card : ℝ)) :
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain T lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood (fun i => (scalarCompressedBranch e k i:ℝ)) (2*(P:ℝ)) b) ∧
      (∑ i ∈ Finset.range lo, (scalarCompressedBranch e k i:ℝ)) ≤ 2*(P:ℝ)*(lo:ℝ) ∧
      ((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        (scalarCompressedBranch e k i:ℝ))).sum ≤ 2*(P:ℝ)*((T-lo:ℕ):ℝ)/100) ∧
      ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
        L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
          scalarCompressedBranch e k i)).sum)*Q.card ∧
        ∃ t ∈ S,
          (2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut,
            scalarCompressedBranch e k i)).sum):ℝ)*
            Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤
          ((scalarCells ((1/2:ℝ)^N) ((L.image scalarPathCenter)+
            (L.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  obtain ⟨lo,bs,hchain,hgoods,hprefix,hloss,_⟩ :=
    scalar_bunching_total_weights (fun i => (scalarCompressedBranch e k i:ℝ))
      (by positivity : 0 ≤ 2*(P:ℝ)) T
  have hd : Monotone (fun i : ℕ => B0*i) := fun _ _ hij => Nat.mul_le_mul_left B0 hij
  have hdN : ∀ i ≤ M, B0*i ≤ N := fun i hi => (Nat.mul_le_mul_left B0 hi).trans hN
  obtain ⟨Q,hQL,hQne,hsize,_,hQlevels⟩ := scalar_compressed_bunch_pruning_of_leaves hchain L hL hne
    (fun i => B0*i) k n hd hdN hleaf hlevel e he heT
  let w := scalarCompressedBranch e k
  let H := fun b : ScalarBunch => C+B0*(b.stop-b.cut)
  have hmargin : ∀ b ∈ bs, n (e b.cut-1)+H b ≤ B0*e b.stop := by
    intro b hb
    have hbc : b.cut ≤ T := b.cut_le_stop.trans (hchain.mem_bounds b hb).2
    exact scalar_bunch_margin e n he B0 C b
      (hporous b.cut (by have hh := b.start_lt_cut; omega) hbc)
  have hgroups : ∀ b ∈ bs, 2*scalarBunchGroup P b ≤
      2^(∑ i ∈ Finset.Ico b.start b.cut, w i) :=
    fun b hb => scalar_bunch_group_room w (by omega) b (hgoods b hb)
  have hsmall : ∀ b ∈ bs, 16*(scalarBunchGroup P b:ℝ)^4*K*
      ((5/4:ℝ)*(1/2:ℝ)^(H b))^κ ≤ 1/4 :=
    fun b hb => scalar_bunch_uniform_budget hK hC hB0 b (hgoods b hb)
  have hleafQ : ∀ p ∈ Q.image (List.take (B0*M)), (prefixFiber Q (B0*M) p).card = 1 :=
    scalar_singleton_fibers_mono hQL hleaf
  obtain ⟨t,ht,hgain⟩ := scalar_bunch_projection_gain_of_leaves hchain Q (hQL.trans hL) hQne
    (fun j => B0*e j) w (fun i j hij => Nat.mul_le_mul_left B0 (he.monotone hij))
    (by rw [heT]; exact hN) (by simpa only [heT] using hleafQ) (fun b => n (e b.cut-1)) H (scalarBunchGroup P) hQlevels
    (fun b _ => by dsimp [H]; omega) hmargin hK.le hκ S hS hSb hball
    (fun b _ => scalar_bunch_group_large hP b) hgroups hsmall
  rw [hchain.group_log_sum] at hgain
  have hsub := Finset.image_subset_image (f := scalarPathCenter) hQL
  have hcover := scalarCells_mono ((1/2:ℝ)^N)
    (Finset.add_subset_add hsub (Finset.image_subset_image (f := fun x => t*x) hsub))
  refine ⟨lo,bs,hchain,hgoods,hprefix,hloss,Q,hQL,hQne,hsize,t,ht,?_⟩
  dsimp [w] at hgain
  have he : (1/2:ℝ)*((P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) =
      (1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2 := by ring
  rw [he] at hgain
  exact hgain.trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hcover))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPorousLevels
section
namespace OAI
namespace Falconer.Regularization
public def scalarEffectiveLevel (B : ℕ) (k n : ℕ → ℕ) (i : ℕ) : ℕ :=
  if k i = 0 then B*i else n i
 theorem scalar_effective_branching_level {B i : ℕ} {L : Finset (CellPath 1)}
    (k n : ℕ → ℕ) (h : ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n i)) :
    ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (scalarEffectiveLevel B k n i) := by
  by_cases hz : k i = 0
  · simp only [scalarEffectiveLevel,if_pos hz]
    refine ⟨h.exponent_le,le_rfl,Nat.mul_le_mul_left B (Nat.le_succ i),h.children_card,?_⟩
    intro p hp
    exact Or.inl hz
  · simpa only [scalarEffectiveLevel,if_neg hz] using h
public noncomputable def scalarPorousLevels (M B C : ℕ) (k n : ℕ → ℕ) : Finset ℕ :=
  (Finset.range M).filter fun i => k i = 0 ∨ n i+C < B*(i+1)
 theorem scalar_porous_margin {M B C : ℕ} (hCB : C ≤ B) (k n : ℕ → ℕ)
    {i : ℕ} (hi : i ∈ scalarPorousLevels M B C k n) :
    scalarEffectiveLevel B k n i+C ≤ B*(i+1) := by
  classical
  rcases (Finset.mem_filter.mp hi).2 with hz | hgap
  · simp only [scalarEffectiveLevel,if_pos hz]
    nlinarith
  · by_cases hz : k i = 0
    · simp only [scalarEffectiveLevel,if_pos hz]
      nlinarith
    · simpa only [scalarEffectiveLevel,if_neg hz] using hgap.le
 theorem scalar_porous_nonporous_partition (M B C : ℕ) (k n : ℕ → ℕ) :
    scalarPorousLevels M B C k n = Finset.range M \ scalarNonporousLevels M B C k n := by
  classical
  ext i
  simp only [scalarPorousLevels,scalarNonporousLevels,Finset.mem_filter,Finset.mem_sdiff,
    Finset.mem_range]
  omega
 theorem scalar_porous_count (M B C : ℕ) (k n : ℕ → ℕ) :
    (scalarPorousLevels M B C k n).card+(scalarNonporousLevels M B C k n).card = M := by
  classical
  rw [scalar_porous_nonporous_partition]
  have hs : scalarNonporousLevels M B C k n ⊆ Finset.range M := Finset.filter_subset _ _
  simpa only [Finset.card_range] using Finset.card_sdiff_add_card_eq_card hs
 theorem scalar_nonporous_effective (M B C : ℕ) (k n : ℕ → ℕ) :
    scalarNonporousLevels M B C k (scalarEffectiveLevel B k n) =
      scalarNonporousLevels M B C k n := by
  classical
  ext i
  simp only [scalarNonporousLevels,Finset.mem_filter]
  by_cases hz : k i = 0
  · simp only [hz,ne_eq,not_true_eq_false,false_and,and_false]
  · simp only [scalarEffectiveLevel,if_neg hz]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPorousEndpoints
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_porous_endpoint_enumeration (M : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range M) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ e 0 = 0 ∧ e S.card ≤ M ∧
      (∀ j, 0 < j → j ≤ S.card → e j-1 ∈ S) ∧ (∀ i ∈ S, i < e S.card) := by
  classical
  let E := S.orderIsoOfFin rfl
  let g : ℕ → ℕ := fun i => if hi : i < S.card then (E ⟨i,hi⟩).val else M+(i-S.card)
  have hgmem : ∀ i < S.card, g i ∈ S := by
    intro i hi
    simpa only [g,dif_pos hi] using (E ⟨i,hi⟩).property
  have hgbound : ∀ i < S.card, g i < M := fun i hi => Finset.mem_range.mp (hS (hgmem i hi))
  have hg : StrictMono g := by
    intro i j hij
    by_cases hi : i < S.card
    · by_cases hj : j < S.card
      · have hh : (E ⟨i,hi⟩).val < (E ⟨j,hj⟩).val :=
          E.strictMono (show (⟨i,hi⟩ : Fin S.card) < ⟨j,hj⟩ from hij)
        simpa only [g,dif_pos hi,dif_pos hj] using hh
      · have hh := hgbound i hi
        simp only [g,dif_pos hi,dif_neg hj]
        change (E ⟨i,hi⟩).val < M+(j-S.card)
        have hh' : (E ⟨i,hi⟩).val < M := by simpa only [g,dif_pos hi] using hh
        omega
    · have hj : ¬j < S.card := by omega
      simp only [g,dif_neg hi,dif_neg hj]
      omega
  let e : ℕ → ℕ := fun j => if j = 0 then 0 else g (j-1)+1
  have he : StrictMono e := by
    intro i j hij
    by_cases hi : i = 0
    · simp only [e,if_pos hi,if_neg (show j ≠ 0 by omega)]
      omega
    · have hj : j ≠ 0 := by omega
      simp only [e,if_neg hi,if_neg hj]
      exact Nat.add_lt_add_right (hg (by omega : i-1 < j-1)) 1
  have hemem : ∀ j, 0 < j → j ≤ S.card → e j-1 ∈ S := by
    intro j hj hjS
    simp only [e,if_neg (show j ≠ 0 by omega),Nat.add_sub_cancel]
    exact hgmem (j-1) (by omega)
  refine ⟨e,he,by simp [e],?_,hemem,?_⟩
  · by_cases hz : S.card = 0
    · simp [hz,e]
    · have hp := hgbound (S.card-1) (by omega)
      simp only [e,if_neg hz]
      omega
  · intro i hi
    let j := (E.symm ⟨i,hi⟩).val
    have hj : j < S.card := (E.symm ⟨i,hi⟩).isLt
    have hgj : g j = i := by
      simp only [g,dif_pos hj,j]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨i,hi⟩)
    have hle : g j ≤ g (S.card-1) := hg.monotone (by omega)
    have hz : S.card ≠ 0 := by omega
    simp only [e,if_neg hz]
    omega
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarNonporousTail
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_nonporous_tail_subset {M B C t : ℕ} (k n : ℕ → ℕ)
    (hend : ∀ i ∈ scalarPorousLevels M B C k n, i < t) :
    Finset.Ico t M ⊆ scalarNonporousLevels M B C k n := by
  classical
  intro i hi
  have hit := Finset.mem_Ico.mp hi
  by_contra hnot
  have hp : i ∈ scalarPorousLevels M B C k n := by
    rw [scalar_porous_nonporous_partition]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hit.2,hnot⟩
  have hh := hend i hp
  omega
 theorem scalar_nonporous_tail_length {M B C t : ℕ} (k n : ℕ → ℕ)
    (hend : ∀ i ∈ scalarPorousLevels M B C k n, i < t) :
    M-t ≤ (scalarNonporousLevels M B C k n).card := by
  have hh := Finset.card_le_card (scalar_nonporous_tail_subset k n hend)
  simpa only [Nat.card_Ico] using hh
 theorem scalar_nonporous_tail_weight {M B C t : ℕ} {L : Finset (CellPath 1)}
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n i))
    (hend : ∀ i ∈ scalarPorousLevels M B C k n, i < t) :
    (∑ i ∈ Finset.Ico t M, k i) ≤ B*(scalarNonporousLevels M B C k n).card := by
  have hk : ∀ i ∈ Finset.Ico t M, k i ≤ B := by
    intro i hi
    have hh := (hlevel i (Finset.mem_Ico.mp hi).2).exponent_le
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  calc
    _ ≤ ∑ _i ∈ Finset.Ico t M, B := Finset.sum_le_sum hk
    _ = B*(M-t) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left B (scalar_nonporous_tail_length k n hend)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarTerminalPruning
section
namespace OAI
namespace Falconer.Regularization
 theorem ScalarBranchingLevel.prune_upper {L : Finset (CellPath 1)} {a b k n c d : ℕ}
    (h : ScalarBranchingLevel L a b k n) (hab : a ≤ b) (hbc : b ≤ c)
    (F : CellPath 1 → Finset (CellPath 1))
    (hF : ∀ p ∈ L.image (List.take c), (F p).Nonempty ∧ F p ⊆ prefixChildren L c d p) :
    ScalarBranchingLevel (scalarPruneLeaves L c d F) a b k n := by
  classical
  refine ⟨h.exponent_le,h.level_lo,h.level_hi,?_,?_⟩
  · intro p hp
    rw [scalarPruneLeaves_upper_children L hab hbc F hF]
    exact h.children_card p (Finset.image_subset_image (scalarPruneLeaves_subset L c d F) hp)
  · intro p hp
    rw [scalarPruneLeaves_upper_children L hab hbc F hF]
    exact h.fork_geometry p (Finset.image_subset_image (scalarPruneLeaves_subset L c d F) hp)
 theorem scalar_terminal_pruning {N M t : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k n : ℕ → ℕ)
    (hd : Monotone d) (hdM : d M = N) (ht : t ≤ M)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (d i) (d (i+1)) (k i) (n i)) :
    ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
      L.card = 2^(∑ i ∈ Finset.Ico t M, k i)*Q.card ∧
      (∀ p ∈ Q.image (List.take (d t)), (prefixFiber Q (d t) p).card = 1) ∧
      (∀ i < t, ScalarBranchingLevel Q (d i) (d (i+1)) (k i) (n i)) := by
  classical
  have hm : ∀ p ∈ L.image (List.take (d M)), (prefixFiber L (d M) p).card = 1 := by
    rw [hdM]
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hlen := (mem_cubePaths 1 N q).mp (hL hq)
    have htake : q.take N = q := by rw [← hlen,List.take_length]
    rw [htake,prefixFiber_leaf hL hq]
    simp
  obtain ⟨F,hF,hQne,hcost,_,hmQ⟩ := scalar_trimmed_uniform_block L hL hne d k hd
    (a := t) (c := t) le_rfl ht hdM.le
    (fun i hi => (hlevel i hi).children_card) hm 0
    (fun _ _ _ _ _ _ _ => abs_nonneg _)
  let Q := scalarPruneLeaves L (d t) (d M) F
  have hFn : ∀ p ∈ L.image (List.take (d t)),
      (F p).Nonempty ∧ F p ⊆ prefixChildren L (d t) (d M) p := by
    intro p hp
    exact ⟨Finset.card_pos.mp (by rw [(hF p hp).2]; omega),(hF p hp).1⟩
  refine ⟨Q,scalarPruneLeaves_subset L _ _ F,hQne,hcost,?_,?_⟩
  · simpa only [Finset.Ico_self,Finset.sum_empty,pow_zero,one_mul] using hmQ
  · intro i hi
    exact (hlevel i (hi.trans_le ht)).prune_upper (hd (Nat.le_succ i))
      (hd (by omega)) F hFn
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarActualPorousGain
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_actual_porous_gain {B C P M : ℕ}
    (hC2 : 2 ≤ C) (hCB : C ≤ B) (hP : 18 ≤ P)
    (L : Finset (CellPath 1)) (hL : L ⊆ cubePaths 1 (B*M)) (hne : L.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n i))
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) (hAb : ∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass A u t ≤ K*t^κ*(A.card : ℝ)) :
    let T := (scalarPorousLevels M B C k n).card
    ∃ e : ℕ → ℕ, StrictMono e ∧ e 0 = 0 ∧ e T ≤ M ∧
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain T lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood (fun i => (scalarCompressedBranch e k i:ℝ)) (2*(P:ℝ)) b) ∧
      (∑ i ∈ Finset.range lo, (scalarCompressedBranch e k i:ℝ)) ≤ 2*(P:ℝ)*(lo:ℝ) ∧
      ((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        (scalarCompressedBranch e k i:ℝ))).sum ≤ 2*(P:ℝ)*((T-lo:ℕ):ℝ)/100) ∧
      (∑ i ∈ Finset.Ico (e T) M, k i) ≤ B*(scalarNonporousLevels M B C k n).card ∧
      ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
        L.card = 2^((∑ i ∈ Finset.Ico (e T) M, k i)+
          (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, scalarCompressedBranch e k i)).sum)*Q.card ∧
        ∃ t ∈ A,
          (2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut,
            scalarCompressedBranch e k i)).sum):ℝ)*
            Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤
          ((scalarCells ((1/2:ℝ)^(B*M)) ((L.image scalarPathCenter)+
            (L.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  let S := scalarPorousLevels M B C k n
  let T := S.card
  obtain ⟨e,he,he0,heT,heMem,heMax⟩ :=
    scalar_porous_endpoint_enumeration M S (Finset.filter_subset _ _)
  let n' := scalarEffectiveLevel B k n
  have hn' : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n' i) :=
    fun i hi => scalar_effective_branching_level k n (hlevel i hi)
  have hd : Monotone (fun i : ℕ => B*i) := fun _ _ hij => Nat.mul_le_mul_left B hij
  obtain ⟨R,hRL,hRne,hcostR,hleafR,hlevelR⟩ := scalar_terminal_pruning L hL hne
    (fun i => B*i) k n' hd rfl heT hn'
  have hends : ∀ j, 0 < j → j ≤ T → n' (e j-1)+C ≤ B*e j := by
    intro j hj hjT
    have hmem := heMem j hj hjT
    have hh := scalar_porous_margin hCB k n hmem
    have hepos : 0 < e j := by rw [← he0]; exact he hj
    rwa [Nat.sub_add_cancel hepos] at hh
  obtain ⟨lo,bs,hchain,hgoods,hprefix,hloss,Q,hQR,hQne,hcostQ,t,ht,hgain⟩ :=
    scalar_terminal_porous_gain hC2 hP R (hRL.trans hL) hRne
      (Nat.mul_le_mul_left B heT) hleafR k n' hlevelR e he rfl hends
      hK hκ hC hB A hA hAb hball
  have hweight := scalar_nonporous_tail_weight k n hlevel heMax
  refine ⟨e,he,he0,heT,lo,bs,hchain,hgoods,hprefix,hloss,hweight,
    Q,hQR.trans hRL,hQne,?_,t,ht,?_⟩
  · rw [hcostR,hcostQ,pow_add]
    exact (Nat.mul_assoc _ _ _).symm
  · have hsub := Finset.image_subset_image (f := scalarPathCenter) hRL
    exact hgain.trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card
      (scalarCells_mono ((1/2:ℝ)^(B*M))
        (Finset.add_subset_add hsub (Finset.image_subset_image (f := fun x => t*x) hsub)))))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarNonporousEntropy
section
namespace OAI
namespace Falconer
 theorem scalar_nonporous_log_bound {bad copies J q : ℕ} {K : ℝ}
    (hK : 0 < K) (hq : 0 < q)
    (h : ((J+1)^bad:ℝ) ≤ (copies+2)*(2*K)^copies*(q:ℝ)) :
    (bad:ℝ)*Real.log (J+1:ℝ) ≤
      Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log (2*K)+Real.log (q:ℝ) := by
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hh := Real.log_le_log (by positivity : (0:ℝ) < (J+1:ℝ)^bad) h
  rw [Real.log_pow,Real.log_mul (by positivity) hqR.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  exact hh
 theorem scalar_porous_fraction {M bad B : ℕ} {κ cost size Jlog : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 0 < B)
    (hJ : (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Jlog)
    (hcost : cost ≤ (κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hsize : size ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hcount : (bad:ℝ)*Jlog ≤ cost+size) :
    (bad:ℝ) ≤ (1-κ/2)*(M:ℝ) := by
  let x : ℝ := (B:ℝ)*Real.log 2
  have hx : 0 < x := mul_pos (by exact_mod_cast hB) (Real.log_pos (by norm_num))
  have hc : 0 < (1-κ/4)*x := mul_pos (by linarith) hx
  have hlow := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg bad)
  have hpre : (bad:ℝ)*((1-κ/4)*x) ≤ (1-3*κ/4)*(M:ℝ)*x := by
    dsimp [x] at *
    nlinarith
  have hcoef : (1-3*κ/4)*(M:ℝ) ≤ ((1-κ/2)*(M:ℝ))*(1-κ/4) := by
    have hs : 0 ≤ κ^2*(M:ℝ) := mul_nonneg (pow_nonneg hκ.le 2) (Nat.cast_nonneg M)
    nlinarith
  have hmain : (bad:ℝ)*((1-κ/4)*x) ≤ ((1-κ/2)*(M:ℝ))*((1-κ/4)*x) := by
    calc
      _ ≤ (1-3*κ/4)*(M:ℝ)*x := hpre
      _ ≤ (((1-κ/2)*(M:ℝ))*(1-κ/4))*x := mul_le_mul_of_nonneg_right hcoef hx.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right hmain hc
namespace Regularization
 theorem scalar_porous_count_from_entropy {B M C : ℕ} (k n : ℕ → ℕ)
    {κ cost size Jlog : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 0 < B)
    (hJ : (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Jlog)
    (hcost : cost ≤ (κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hsize : size ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hcount : ((scalarNonporousLevels M B C k n).card:ℝ)*Jlog ≤ cost+size) :
    (κ/2)*(M:ℝ) ≤ ((scalarPorousLevels M B C k n).card:ℝ) := by
  have hh := scalar_porous_fraction hκ hκ1 hB hJ hcost hsize hcount
  have hc : ((scalarPorousLevels M B C k n).card:ℝ)+
      ((scalarNonporousLevels M B C k n).card:ℝ) = (M:ℝ) := by
    exact_mod_cast scalar_porous_count M B C k n
  nlinarith
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarNonporousFraction
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_many_porous_levels {B M copies J L C : ℕ} {U K κ : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (branch n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (branch i) (n i))
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hL : 4*(J:ℝ)*U ≤ (L:ℝ)) (hcopies : (2*L+1)*J ≤ copies)
    (hK : 0 < K)
    (hsmall : ((scalarCells ((1/2:ℝ)^(B*M))
      (Q.image scalarPathCenter+Q.image scalarPathCenter)).card:ℝ) ≤
      K*(scalarCells ((1/2:ℝ)^(B*M)) (Q.image scalarPathCenter)).card)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 0 < B)
    (hlogJ : (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Real.log (J+1:ℝ))
    (hcost : Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log (2*K) ≤
      (κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hsize : Real.log (Q.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2) :
    (κ/2)*(M:ℝ) ≤ ((scalarPorousLevels M B C branch n).card:ℝ) := by
  have hraw := scalar_nonporous_levels_bound Q hQ hne branch n hlevel hU hJ
    hcontract hL hcopies hK.le hsmall
  have hraw' : (J+1:ℝ)^((scalarNonporousLevels M B C branch n).card) ≤
      (copies+2)*(2*K)^copies*(Q.card:ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hraw
  have hlog := scalar_nonporous_log_bound hK hne.card_pos hraw'
  exact scalar_porous_count_from_entropy branch n hκ hκ1 hB hlogJ hcost hsize hlog
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarTerminalProjection
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_sum_cells_card_left {δ t : ℝ} (hδ : 0 < δ)
    (A B : Finset ℝ) (hB : B.Nonempty)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) :
    A.card ≤ (scalarCells δ (A+B.image (fun y => t*y))).card := by
  classical
  obtain ⟨y,hy⟩ := hB
  let D := A.image (fun x => x+t*y)
  have hDcard : D.card = A.card := Finset.card_image_of_injective _ (add_left_injective (t*y))
  have hDsep : ∀ x ∈ D, ∀ z ∈ D, x ≠ z → δ ≤ |x-z| := by
    intro x hx z hz hxz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have huv : u ≠ v := fun hh => hxz (by rw [hh])
    simpa only [add_sub_add_right_eq_sub] using hsep u hu v hv huv
  have hsub : D ⊆ A+B.image (fun z => t*z) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨x,hx,t*y,Finset.mem_image_of_mem _ hy,rfl⟩
  have hc : (scalarCells δ D).card = D.card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ hDsep)
  rw [← hDcard,← hc]
  exact Finset.card_le_card (scalarCells_mono δ hsub)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterTree
section
namespace OAI
namespace Falconer
public structure ScalarClusterTree (δ : ℝ) (N : ℕ) where
  nodes : ℕ → Finset ℝ
  children : ℕ → ℝ → Finset ℝ
  points : ℕ → ℝ → Finset ℝ
  branching : ℕ → ℕ
  radius : ℕ → ℝ
  gap : ℕ → ℝ
  branch_pos : ∀ n < N, 0 < branching n
  radius_ge : ∀ n < N, δ ≤ radius n
  gap_pos : ∀ n < N, 0 < gap n
  gap_gt : ∀ n < N, 5*radius n < gap n
  child_subset : ∀ n < N, ∀ x ∈ nodes (n+1), children n x ⊆ nodes n
  child_card : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).card = branching n
  child_sep : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ y ∈ children n x,
    ∀ z ∈ children n x, y ≠ z → gap n ≤ |y-z|
  child_bound : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ y ∈ children n x,
    ∀ a ∈ points n y, |a-y| ≤ radius n
  parent_eq : ∀ n < N, ∀ x ∈ nodes (n+1), points (n+1) x = (children n x).biUnion (points n)
  leaf_size : ℕ
  leaf_pos : 0 < leaf_size
  leaf_card : ∀ x ∈ nodes 0, (points 0 x).card = leaf_size
  leaf_sep : ∀ x ∈ nodes 0, ∀ u ∈ points 0 x, ∀ v ∈ points 0 x,
    u ≠ v → δ ≤ |u-v|
 theorem ScalarClusterTree.child_nonempty {δ : ℝ} {N : ℕ} (T : ScalarClusterTree δ N)
    {n : ℕ} (hn : n < N) {x : ℝ} (hx : x ∈ T.nodes (n+1)) :
    (T.children n x).Nonempty := by
  rw [← Finset.card_pos,T.child_card n hn x hx]
  exact T.branch_pos n hn
 theorem ScalarClusterTree.points_card {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (T : ScalarClusterTree δ N) :
    ∀ n ≤ N, ∀ x ∈ T.nodes n,
      (T.points n x).card = T.leaf_size*(∏ j ∈ Finset.range n, T.branching j) := by
  classical
  intro n hn
  induction n with
  | zero => intro x hx; simpa using T.leaf_card x hx
  | succ n ih =>
    intro x hx
    have hnN : n < N := by omega
    have hr0 : 0 < T.radius n := hδ.trans_le (T.radius_ge n hnN)
    have hd : (T.children n x : Set ℝ).PairwiseDisjoint (T.points n) := by
      intro y hy z hz hyz
      apply Finset.disjoint_left.mpr
      intro a hay haz
      have h1 := T.child_bound n hnN x hx y hy a hay
      have h2 := T.child_bound n hnN x hx z hz a haz
      have hs := T.child_sep n hnN x hx y hy z hz hyz
      have ht : |y-z| ≤ |a-y|+|a-z| := by
        calc
          |y-z| ≤ |y-a|+|a-z| := abs_sub_le _ _ _
          _ = _ := by rw [abs_sub_comm y a]
      have hg := T.gap_gt n hnN
      linarith
    rw [T.parent_eq n hnN x hx,Finset.card_biUnion hd]
    calc
      _ = ∑ _y ∈ T.children n x, T.leaf_size*(∏ j ∈ Finset.range n, T.branching j) :=
        Finset.sum_congr rfl (fun y hy => ih (by omega) y (T.child_subset n hnN x hx hy))
      _ = _ := by simp [T.child_card n hnN x hx,Finset.prod_range_succ,Nat.mul_comm,Nat.mul_assoc]
 theorem ScalarClusterTree.points_nonempty {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (T : ScalarClusterTree δ N) {n : ℕ} (hn : n ≤ N) {x : ℝ} (hx : x ∈ T.nodes n) :
    (T.points n x).Nonempty := by
  apply Finset.card_pos.mp
  rw [T.points_card hδ n hn x hx]
  exact Nat.mul_pos T.leaf_pos (Finset.prod_pos (fun j hj =>
    T.branch_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem ScalarClusterTree.grouped_projection_log_gain {δ K κ : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) {N : ℕ} (T : ScalarClusterTree δ N)
    (hbound : ∀ n ≤ N, ∀ x ∈ T.nodes n, |x| ≤ 1)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ → ℕ) (hM : ∀ n < N, 83521 ≤ M n)
    (hbranch : ∀ n < N, 2*M n ≤ T.branching n)
    (hgap : ∀ n < N, 15*T.radius n < T.gap n)
    (hscale : ∀ n < N, δ ≤ 5*T.radius n/T.gap n)
    (hsmall : ∀ n < N, 16*(M n:ℝ)^4*K*(5*T.radius n/T.gap n)^κ ≤ 1/4) :
    ∀ n ≤ N, ∀ x ∈ T.nodes n, ∀ y ∈ T.nodes n,
      (∑ j ∈ Finset.range n, (Real.log (T.branching j : ℝ)+(1/2 : ℝ)*Real.log (M j : ℝ))) +
        Real.log (T.leaf_size:ℝ) ≤
        scalarAverage B (fun b => Real.log ((scalarCells δ
          (T.points n x+(T.points n y).image (fun z => b*z))).card : ℝ)) := by
  have hbnd (n : ℕ) (hn : n ≤ N) (x : ℝ) (hx : x ∈ T.nodes n) :
      0 ≤ x-(-1) ∧ x-(-1) ≤ 2 := by
    have hh := abs_le.mp (hbound n hn x hx)
    constructor <;> linarith
  intro n hn
  induction n with
  | zero =>
    intro x hx y hy
    simp only [Finset.range_zero,Finset.sum_empty,zero_add]
    have hleaf : 0 < (T.leaf_size:ℝ) := by exact_mod_cast T.leaf_pos
    have hbound (b : ℝ) : (T.leaf_size:ℝ) ≤ ((scalarCells δ
        (T.points 0 x+(T.points 0 y).image (fun z => b*z))).card:ℝ) := by
      rw [← T.leaf_card x hx]
      exact_mod_cast scalar_sum_cells_card_left hδ (T.points 0 x) (T.points 0 y)
        (T.points_nonempty hδ (by omega) hy) (T.leaf_sep x hx)
    have hh := scalarAverage_mono B (fun b _ => Real.log_le_log hleaf (hbound b))
    simpa only [scalarAverage_const B hB (Real.log (T.leaf_size:ℝ))] using hh
  | succ n ih =>
    intro x hx y hy
    have hnN : n < N := by omega
    have hxy : (T.children n x).card = (T.children n y).card := by
      rw [T.child_card n hnN x hx,T.child_card n hnN y hy]
    have hmx : 2*M n ≤ (T.children n x).card := by
      rw [T.child_card n hnN x hx]
      exact hbranch n hnN
    have hs1 : 5*T.radius n/T.gap n ≤ 1 :=
      (div_le_one (T.gap_pos n hnN)).2 (T.gap_gt n hnN).le
    have hs := scalar_porous_grouping_gain hδ (T.radius_ge n hnN) (T.gap_pos n hnN)
      (hgap n hnN) hK (hscale n hnN) hs1 B (T.children n x) (T.children n y)
      hB (T.child_nonempty hnN hx) (T.child_nonempty hnN hy) hBb
      (fun z hz => hbnd n (by omega) z (T.child_subset n hnN x hx hz))
      (fun z hz => hbnd n (by omega) z (T.child_subset n hnN y hy hz))
      (T.child_sep n hnN x hx) (T.child_sep n hnN y hy) hxy hball
      (M n) (hM n hnN) hmx (hsmall n hnN) (T.points n) (T.points n)
      (fun z hz => T.points_nonempty hδ (by omega) (T.child_subset n hnN x hx hz))
      (fun z hz => T.points_nonempty hδ (by omega) (T.child_subset n hnN y hy hz))
      (T.child_bound n hnN x hx) (T.child_bound n hnN y hy)
      (fun p hp => ih (by omega) p.1 (T.child_subset n hnN x hx (Finset.mem_product.mp hp).1)
        p.2 (T.child_subset n hnN y hy (Finset.mem_product.mp hp).2))
    rw [T.child_card n hnN x hx,← T.parent_eq n hnN x hx,← T.parent_eq n hnN y hy] at hs
    rw [Finset.sum_range_succ]
    linarith
 theorem ScalarClusterTree.grouped_projection_gain {δ K κ : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) {N : ℕ} (T : ScalarClusterTree δ N)
    (hbound : ∀ n ≤ N, ∀ x ∈ T.nodes n, |x| ≤ 1)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ → ℕ) (hM : ∀ n < N, 83521 ≤ M n)
    (hbranch : ∀ n < N, 2*M n ≤ T.branching n)
    (hgap : ∀ n < N, 15*T.radius n < T.gap n)
    (hscale : ∀ n < N, δ ≤ 5*T.radius n/T.gap n)
    (hsmall : ∀ n < N, 16*(M n:ℝ)^4*K*(5*T.radius n/T.gap n)^κ ≤ 1/4)
    (x : ℝ) (hx : x ∈ T.nodes N) (y : ℝ) (hy : y ∈ T.nodes N) :
    ∃ b ∈ B, ((T.points N x).card : ℝ)*Real.exp ((1/2 : ℝ)*(∑ j ∈ Finset.range N, Real.log (M j : ℝ))) ≤
      ((scalarCells δ (T.points N x+(T.points N y).image (fun z => b*z))).card : ℝ) := by
  have hg := T.grouped_projection_log_gain hδ hK hbound B hB hBb hball M hM hbranch hgap hscale hsmall
    N le_rfl x hx y hy
  let q := fun b : ℝ => ((scalarCells δ
    (T.points N x+(T.points N y).image (fun z => b*z))).card : ℝ)
  have hq : ∀ b ∈ B, 0 < q b := fun b _ => scalar_sum_cells_pos _ _
    (T.points_nonempty hδ le_rfl hx) (T.points_nonempty hδ le_rfl hy)
  have hc : 0 < ((T.points N x).card : ℝ) := by exact_mod_cast (T.points_nonempty hδ le_rfl hx).card_pos
  have hleaf : 0 < (T.leaf_size:ℝ) := by exact_mod_cast T.leaf_pos
  have hprod : 0 < (∏ j ∈ Finset.range N, T.branching j:ℝ) := by
    exact Finset.prod_pos (fun j hj => by exact_mod_cast T.branch_pos j (Finset.mem_range.mp hj))
  have hlog : Real.log ((T.points N x).card : ℝ) =
      Real.log (T.leaf_size:ℝ)+∑ j ∈ Finset.range N, Real.log (T.branching j : ℝ) := by
    rw [T.points_card hδ N le_rfl x hx,Nat.cast_mul,Nat.cast_prod,Real.log_mul hleaf.ne' hprod.ne']
    congr 1
    exact Real.log_prod (fun j hj => by exact_mod_cast (T.branch_pos j (Finset.mem_range.mp hj)).ne')
  have he : Real.exp ((∑ j ∈ Finset.range N,
      (Real.log (T.branching j : ℝ)+(1/2 : ℝ)*Real.log (M j : ℝ)))+Real.log (T.leaf_size:ℝ)) =
      ((T.points N x).card : ℝ)*Real.exp ((1/2 : ℝ)*(∑ j ∈ Finset.range N, Real.log (M j : ℝ))) := by
    have hexp : (∑ j ∈ Finset.range N,
        (Real.log (T.branching j : ℝ)+(1/2 : ℝ)*Real.log (M j : ℝ)))+Real.log (T.leaf_size:ℝ) =
        Real.log ((T.points N x).card:ℝ)+(1/2:ℝ)*(∑ j ∈ Finset.range N, Real.log (M j:ℝ)) := by
      rw [hlog,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    rw [hexp,Real.exp_add,Real.exp_log hc]
  have hmean : ((T.points N x).card : ℝ)*Real.exp ((1/2 : ℝ)*(∑ j ∈ Finset.range N, Real.log (M j : ℝ))) ≤
      scalarAverage B q := by
    rw [← he]
    exact (Real.exp_le_exp.mpr hg).trans (scalar_exp_average_log_le B hB q hq)
  apply Finset.exists_le_of_sum_le hB
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hh := (le_div_iff₀ hn).1 hmean
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm,scalarAverage] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterPathTree
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_prefix_points_separated {N : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (a : ℕ) (x : ℝ) :
    ∀ u ∈ scalarPrefixPoints Q a x, ∀ v ∈ scalarPrefixPoints Q a x,
      u ≠ v → (1/2:ℝ)^N ≤ |u-v| := by
  classical
  intro u hu v hv huv
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  have hpN := (mem_cubePaths 1 N p).mp (hQ (Finset.mem_filter.mp hp).1)
  have hqN := (mem_cubePaths 1 N q).mp (hQ (Finset.mem_filter.mp hq).1)
  exact scalarPathCenter_separated hpN hqN (fun he => huv (congrArg scalarPathCenter he))
public noncomputable def scalarClusterPathTreeOfLevels {N K m : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d branch : ℕ → ℕ) (gap : ℕ → ℝ)
    (hd : ∀ i ≤ K, d i ≤ N) (hm : 0 < m)
    (hbranch : ∀ i < K, 0 < branch i)
    (hlevel : ∀ i < K, ScalarPathLevel Q (d (i+1)) (d i) (branch i) (gap i))
    (hgap : ∀ i < K, 5*(1/2:ℝ)^(d i) < gap i)
    (hleaf : ∀ p ∈ Q.image (List.take (d 0)), (prefixFiber Q (d 0) p).card = m) :
    ScalarClusterTree ((1/2:ℝ)^N) K := by
  classical
  refine {
    nodes := fun i => (Q.image (List.take (d i))).image scalarPathCenter
    children := fun i x => scalarPrefixChildren Q (d (i+1)) (d i) x
    points := fun i x => scalarPrefixPoints Q (d i) x
    branching := branch
    radius := fun i => (1/2:ℝ)^(d i)
    gap := gap
    branch_pos := hbranch
    radius_ge := fun i hi => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hd i hi.le)
    gap_pos := fun i hi => lt_trans (by positivity) (hgap i hi)
    gap_gt := hgap
    child_subset := ?_
    child_card := ?_
    child_sep := ?_
    child_bound := ?_
    parent_eq := ?_
    leaf_size := m
    leaf_pos := hm
    leaf_card := ?_
    leaf_sep := fun x _ => scalar_prefix_points_separated hQ (d 0) x
  }
  · intro i hi x hx y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (prefixChildren_mem_image hc)
  · intro i hi x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp]
    rw [Finset.card_image_of_injOn (scalarPathCenter_injOn _
      (scalar_prefix_children_length (a := d (i+1)) hQ (hd i hi.le) p))]
    exact (hlevel i hi).card p hp
  · intro i hi x hx y hy z hz hyz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    exact (hlevel i hi).separated p hp c hc e he (fun hce => hyz (congrArg scalarPathCenter hce))
  · intro i hi x hx y hy z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    rw [scalar_prefix_points_eq hQ (hd i hi.le) (prefixChildren_mem_image hc)] at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact scalar_prefix_leaf_center_dist hQ (hd i hi.le) hu
  · intro i hi x _
    exact scalar_prefix_points_children hQ (hlevel i hi).order (hd i hi.le) x
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_points_eq hQ (hd 0 (Nat.zero_le K)) hp]
    rw [Finset.card_image_of_injOn (scalarPathCenter_injOn (prefixFiber Q (d 0) p) (fun q hq =>
      (mem_cubePaths 1 N q).mp (hQ (Finset.mem_filter.mp hq).1)))]
    exact hleaf p hp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterBunching
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_cluster_bunch_pruning {N M T lo m : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain T lo bs) (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k n : ℕ → ℕ)
    (hd : Monotone d) (hdN : ∀ i ≤ M, d i ≤ N)
    (hleaf : ∀ p ∈ L.image (List.take (d M)), (prefixFiber L (d M) p).card = m)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (d i) (d (i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T = M) :
    ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
      L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        scalarCompressedBranch e k i)).sum)*Q.card ∧
      (∀ c ≤ d (e lo), Q.image (List.take c) = L.image (List.take c)) ∧
      (∀ p ∈ Q.image (List.take (d (e T))), (prefixFiber Q (d (e T)) p).card = m) ∧
      (∀ b ∈ bs, ScalarPathLevel Q (d (e b.start)) (d (e b.stop))
        (2^(∑ i ∈ Finset.Ico b.start b.cut, scalarCompressedBranch e k i))
        (4*(1/2:ℝ)^(n (e b.cut-1)))) := by
  classical
  have heT' : e T ≤ M := heT.le
  have hcard : ∀ i < T, ∀ p ∈ L.image (List.take (d (e i))),
      (prefixChildren L (d (e i)) (d (e (i+1))) p).card = 2^(scalarCompressedBranch e k i) :=
    fun i hi => (scalar_compressed_path_level hL d k n hd hdN hlevel e he heT' hi).card
  have hm : ∀ p ∈ L.image (List.take (d (e T))), (prefixFiber L (d (e T)) p).card = m := by
    simpa only [heT] using hleaf
  have hg : ∀ b ∈ bs, ∀ p ∈ L.image (List.take (d (e b.start))),
      ∀ u ∈ prefixChildren L (d (e b.start)) (d (e b.cut)) p,
      ∀ v ∈ prefixChildren L (d (e b.start)) (d (e b.cut)) p,
      u ≠ v → 6*(1/2:ℝ)^(n (e b.cut-1)) ≤ |scalarPathCenter u-scalarPathCenter v| := by
    intro b hb
    have hbound := hchain.mem_bounds b hb
    exact scalar_compressed_group_separated hL d k n hd hdN hlevel e he heT'
      b.start_lt_cut (b.cut_le_stop.trans hbound.2)
  obtain ⟨Q,hQL,hQne,hsize,hprefix,hfiber,hlevels⟩ := scalar_trim_bunch_chain hchain
    (fun j => d (e j)) (scalarCompressedBranch e k) (hd.comp he.monotone)
    (fun b => 6*(1/2:ℝ)^(n (e b.cut-1))) L m hL hne
    (by rw [heT]; exact hdN M le_rfl) hcard hm hg
  refine ⟨Q,hQL,hQne,hsize,hprefix,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [hfiber _ le_rfl q hq]
    exact hm _ (Finset.mem_image_of_mem _ (hQL hq))
  intro b hb
  apply (hlevels b hb).mono_gap
  have hpos : 0 < e b.cut := (Nat.zero_le (e b.start)).trans_lt (he b.start_lt_cut)
  have hbound := hchain.mem_bounds b hb
  have hecut : e b.cut ≤ M := (he.monotone (b.cut_le_stop.trans hbound.2)).trans heT'
  have hx := (hlevel (e b.cut-1) (by omega)).level_hi
  rw [Nat.sub_add_cancel hpos] at hx
  have hs : (1/2:ℝ)^(d (e b.cut)) ≤ (1/2:ℝ)^(n (e b.cut-1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hx
  change 4*(1/2:ℝ)^(n (e b.cut-1)) ≤
    6*(1/2:ℝ)^(n (e b.cut-1))-2*(1/2:ℝ)^(d (e b.cut))
  linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchClusterTree
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarBunchClusterTree {N top lo m : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d k : ℕ → ℕ) (hd : Monotone d) (hdtop : d top ≤ N) (hm : 0 < m)
    (g : ScalarBunch → ℝ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (g b))
    (hgap : ∀ b ∈ bs, 5*(1/2:ℝ)^(d b.stop) < g b)
    (hleaf : ∀ p ∈ Q.image (List.take (d top)), (prefixFiber Q (d top) p).card = m) :
    ScalarClusterTree ((1/2:ℝ)^N) bs.length := by
  let depth := fun i => d (scalarBunchBoundary lo bs i)
  let branch := fun i => (bs.map (fun b => 2^(∑ j ∈ Finset.Ico b.start b.cut, k j))).getD i 1
  let gap := fun i => (bs.map g).getD i 1
  apply scalarClusterPathTreeOfLevels Q hQ depth branch gap
  · intro i _
    exact (hd (hchain.boundary_bounds i).2).trans hdtop
  · exact hm
  · intro i hi
    dsimp [branch]
    rw [scalarBunchValue_at _ _ hi]
    positivity
  · intro i hi
    have he := hchain.boundary_edges i hi
    dsimp [depth,branch,gap]
    rw [he.1,he.2,scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact hlevels bs[i] (List.getElem_mem hi)
  · intro i hi
    have he := hchain.boundary_edges i hi
    dsimp [depth,gap]
    rw [he.1,scalarBunchValue_at _ _ hi]
    exact hgap bs[i] (List.getElem_mem hi)
  · dsimp [depth]
    rw [hchain.boundary_zero]
    exact hleaf
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarClusterProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_bunch_cluster_projection_gain {N top lo mass : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (hne : Q.Nonempty) (d k : ℕ → ℕ)
    (hd : Monotone d) (hdtop : d top ≤ N) (hmass : 0 < mass)
    (hleaf : ∀ p ∈ Q.image (List.take (d top)), (prefixFiber Q (d top) p).card = mass)
    (n H M : ScalarBunch → ℕ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (4*(1/2:ℝ)^(n b)))
    (hH : ∀ b ∈ bs, 2 ≤ H b)
    (hmargin : ∀ b ∈ bs, n b+H b ≤ d b.stop)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ t ∈ B, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (hM : ∀ b ∈ bs, 83521 ≤ M b)
    (hbranch : ∀ b ∈ bs, 2*M b ≤ 2^(∑ i ∈ Finset.Ico b.start b.cut, k i))
    (hsmall : ∀ b ∈ bs, 16*(M b:ℝ)^4*K*((5/4:ℝ)*(1/2:ℝ)^(H b))^κ ≤ 1/4) :
    ∃ t ∈ B,
      (mass:ℝ)*(2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, k i)).sum) : ℝ)*
        Real.exp ((1/2:ℝ)*(bs.map (fun b => Real.log (M b:ℝ))).sum) ≤
      ((scalarCells ((1/2:ℝ)^N) ((Q.image scalarPathCenter)+
        (Q.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  have hgeo (b : ScalarBunch) (hb : b ∈ bs) :
      15*(1/2:ℝ)^(d b.stop) < 4*(1/2:ℝ)^(n b) ∧
      (1/2:ℝ)^N ≤ 5*(1/2:ℝ)^(d b.stop)/(4*(1/2:ℝ)^(n b)) := by
    exact scalar_dyadic_gap_geometry
      (by have h1 := hH b hb; have h2 := hmargin b hb; omega)
      ((hd (hchain.mem_bounds b hb).2).trans hdtop)
  let T := scalarBunchClusterTree hchain Q hQ d k hd hdtop hmass
    (fun b => 4*(1/2:ℝ)^(n b)) hlevels (fun b hb => by
      have hr : 0 < (1/2:ℝ)^(d b.stop) := by positivity
      linarith [(hgeo b hb).1]) hleaf
  let m : ℕ → ℕ := fun i => (bs.map M).getD i 1
  have hbound : ∀ i ≤ bs.length, ∀ x ∈ T.nodes i, |x| ≤ 1 := by
    intro i _hi x hx
    change x ∈ (Q.image (List.take (d (scalarBunchBoundary lo bs i)))).image scalarPathCenter at hx
    obtain ⟨p,_hp,rfl⟩ := Finset.mem_image.mp hx
    have hh := scalarPathCenter_unit p
    exact abs_le.mpr ⟨by linarith,hh.2⟩
  have hm : ∀ i < bs.length, 83521 ≤ m i := by
    intro i hi
    dsimp [m]
    rw [scalarBunchValue_at M 1 hi]
    exact hM bs[i] (List.getElem_mem hi)
  have hbr : ∀ i < bs.length, 2*m i ≤ T.branching i := by
    intro i hi
    change 2*(bs.map M).getD i 1 ≤
      (bs.map (fun b => 2^(∑ j ∈ Finset.Ico b.start b.cut, k j))).getD i 1
    rw [scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact hbranch bs[i] (List.getElem_mem hi)
  have hgap : ∀ i < bs.length, 15*T.radius i < T.gap i := by
    intro i hi
    change 15*(1/2:ℝ)^(d (scalarBunchBoundary lo bs i)) <
      (bs.map (fun b => 4*(1/2:ℝ)^(n b))).getD i 1
    rw [(hchain.boundary_edges i hi).1,scalarBunchValue_at _ _ hi]
    exact (hgeo bs[i] (List.getElem_mem hi)).1
  have hscale : ∀ i < bs.length, (1/2:ℝ)^N ≤ 5*T.radius i/T.gap i := by
    intro i hi
    change (1/2:ℝ)^N ≤ 5*(1/2:ℝ)^(d (scalarBunchBoundary lo bs i))/
      (bs.map (fun b => 4*(1/2:ℝ)^(n b))).getD i 1
    rw [(hchain.boundary_edges i hi).1,scalarBunchValue_at _ _ hi]
    exact (hgeo bs[i] (List.getElem_mem hi)).2
  have hsm : ∀ i < bs.length, 16*(m i:ℝ)^4*K*(5*T.radius i/T.gap i)^κ ≤ 1/4 := by
    intro i hi
    change 16*((bs.map M).getD i 1:ℝ)^4*K*
      (5*(1/2:ℝ)^(d (scalarBunchBoundary lo bs i))/
        (bs.map (fun b => 4*(1/2:ℝ)^(n b))).getD i 1)^κ ≤ 1/4
    rw [(hchain.boundary_edges i hi).1,scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact scalar_dyadic_bunch_small (hmargin bs[i] (List.getElem_mem hi)) hK hκ
      (hsmall bs[i] (List.getElem_mem hi))
  obtain ⟨q,hq⟩ := hne
  let x := scalarPathCenter (q.take (d lo))
  have hx : x ∈ T.nodes bs.length := by
    change x ∈ (Q.image (List.take (d (scalarBunchBoundary lo bs bs.length)))).image scalarPathCenter
    rw [scalarBunchBoundary_length]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
  obtain ⟨t,ht,hgain⟩ := T.grouped_projection_gain (by positivity) hK hbound B hB hBb hball
    m hm hbr hgap hscale hsm x hx x hx
  have hcard : (T.points bs.length x).card =
      mass*2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, k i)).sum) := by
    rw [T.points_card (by positivity) bs.length le_rfl x hx]
    exact congrArg (fun j : ℕ => mass*j) (scalar_list_product_powers bs _)
  have hlog : (∑ i ∈ Finset.range bs.length, Real.log (m i:ℝ)) =
      (bs.map (fun b => Real.log (M b:ℝ))).sum := scalar_list_sum_logs bs M
  rw [hcard,hlog] at hgain
  have hsub : T.points bs.length x ⊆ Q.image scalarPathCenter :=
    scalar_prefix_points_subset Q _ x
  have hsub' := scalarCells_mono ((1/2:ℝ)^N)
    (Finset.add_subset_add hsub (Finset.image_subset_image (f := fun x => t*x) hsub))
  refine ⟨t,ht,?_⟩
  have hnat := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub')
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hgain.trans hnat
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterPorousGain
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_cluster_porous_gain {N B0 C P M T mass : ℕ}
    (hC2 : 2 ≤ C) (hP : 18 ≤ P) (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (hN : B0*M ≤ N) (hmass : 0 < mass)
    (hleaf : ∀ p ∈ L.image (List.take (B0*M)), (prefixFiber L (B0*M) p).card = mass)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B0*i) (B0*(i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (heT : e T = M)
    (hporous : ∀ j, 0 < j → j ≤ T → n (e j-1)+C ≤ B0*e j)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB0 : 800*(P:ℝ) ≤ κ*(B0:ℝ))
    (S : Finset ℝ) (hS : S.Nonempty) (hSb : ∀ t ∈ S, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass S u t ≤ K*t^κ*(S.card : ℝ)) :
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain T lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood (fun i => (scalarCompressedBranch e k i:ℝ)) (2*(P:ℝ)) b) ∧
      (∑ i ∈ Finset.range lo, (scalarCompressedBranch e k i:ℝ)) ≤ 2*(P:ℝ)*(lo:ℝ) ∧
      ((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        (scalarCompressedBranch e k i:ℝ))).sum ≤ 2*(P:ℝ)*((T-lo:ℕ):ℝ)/100) ∧
      ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
        L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
          scalarCompressedBranch e k i)).sum)*Q.card ∧
        ∃ t ∈ S,
          (mass:ℝ)*(2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut,
            scalarCompressedBranch e k i)).sum):ℝ)*
            Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤
          ((scalarCells ((1/2:ℝ)^N) ((L.image scalarPathCenter)+
            (L.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  obtain ⟨lo,bs,hchain,hgoods,hprefix,hloss,_⟩ :=
    scalar_bunching_total_weights (fun i => (scalarCompressedBranch e k i:ℝ))
      (by positivity : 0 ≤ 2*(P:ℝ)) T
  have hd : Monotone (fun i : ℕ => B0*i) := fun _ _ hij => Nat.mul_le_mul_left B0 hij
  have hdN : ∀ i ≤ M, B0*i ≤ N := fun i hi => (Nat.mul_le_mul_left B0 hi).trans hN
  obtain ⟨Q,hQL,hQne,hsize,_,hleafQ,hQlevels⟩ := scalar_cluster_bunch_pruning hchain L hL hne
    (fun i => B0*i) k n hd hdN hleaf hlevel e he heT
  let w := scalarCompressedBranch e k
  let H := fun b : ScalarBunch => C+B0*(b.stop-b.cut)
  have hmargin : ∀ b ∈ bs, n (e b.cut-1)+H b ≤ B0*e b.stop := by
    intro b hb
    have hbc : b.cut ≤ T := b.cut_le_stop.trans (hchain.mem_bounds b hb).2
    exact scalar_bunch_margin e n he B0 C b
      (hporous b.cut (by have hh := b.start_lt_cut; omega) hbc)
  have hgroups : ∀ b ∈ bs, 2*scalarBunchGroup P b ≤
      2^(∑ i ∈ Finset.Ico b.start b.cut, w i) :=
    fun b hb => scalar_bunch_group_room w (by omega) b (hgoods b hb)
  have hsmall : ∀ b ∈ bs, 16*(scalarBunchGroup P b:ℝ)^4*K*
      ((5/4:ℝ)*(1/2:ℝ)^(H b))^κ ≤ 1/4 :=
    fun b hb => scalar_bunch_uniform_budget hK hC hB0 b (hgoods b hb)
  obtain ⟨t,ht,hgain⟩ := scalar_bunch_cluster_projection_gain hchain Q (hQL.trans hL) hQne
    (fun j => B0*e j) w (fun i j hij => Nat.mul_le_mul_left B0 (he.monotone hij))
    (by rw [heT]; exact hN) hmass hleafQ (fun b => n (e b.cut-1)) H (scalarBunchGroup P) hQlevels
    (fun b _ => by dsimp [H]; omega) hmargin hK.le hκ S hS hSb hball
    (fun b _ => scalar_bunch_group_large hP b) hgroups hsmall
  rw [hchain.group_log_sum] at hgain
  have hsub := Finset.image_subset_image (f := scalarPathCenter) hQL
  have hcover := scalarCells_mono ((1/2:ℝ)^N)
    (Finset.add_subset_add hsub (Finset.image_subset_image (f := fun x => t*x) hsub))
  refine ⟨lo,bs,hchain,hgoods,hprefix,hloss,Q,hQL,hQne,hsize,t,ht,?_⟩
  dsimp [w] at hgain
  have he : (1/2:ℝ)*((P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) =
      (1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2 := by ring
  rw [he] at hgain
  exact hgain.trans (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hcover))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarTerminalFiberMass
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_uniform_terminal_mass {N M t : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (d k : ℕ → ℕ) (hd : Monotone d) (hdM : d M = N)
    (hcard : ∀ i < M, ∀ p ∈ L.image (List.take (d i)),
      (prefixChildren L (d i) (d (i+1)) p).card = 2^(k i))
    (ht : t ≤ M) : ∀ p ∈ L.image (List.take (d t)),
      (prefixFiber L (d t) p).card = 2^(∑ i ∈ Finset.Ico t M, k i) := by
  classical
  intro p hp
  have hc := scalar_grouped_children_card L d k hd M hcard ht le_rfl p hp
  rw [hdM] at hc
  have hi : (prefixFiber L (d t) p).image (List.take N) = prefixFiber L (d t) p := by
    calc
      _ = (prefixFiber L (d t) p).image id := Finset.image_congr (by
        intro q hq
        have hn := (mem_cubePaths 1 N q).mp (hL (Finset.mem_filter.mp hq).1)
        change q.take N = q
        rw [← hn,List.take_length])
      _ = _ := Finset.image_id
  change ((prefixFiber L (d t) p).image (List.take N)).card = _ at hc
  rwa [hi] at hc
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarActualClusterGain
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_actual_cluster_gain {B C P M : ℕ}
    (hC2 : 2 ≤ C) (hCB : C ≤ B) (hP : 18 ≤ P)
    (L : Finset (CellPath 1)) (hL : L ⊆ cubePaths 1 (B*M)) (hne : L.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n i))
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) (hAb : ∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass A u t ≤ K*t^κ*(A.card : ℝ)) :
    let T := (scalarPorousLevels M B C k n).card
    ∃ e : ℕ → ℕ, StrictMono e ∧ e 0 = 0 ∧ e T ≤ M ∧
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain T lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood (fun i => (scalarCompressedBranch e k i:ℝ)) (2*(P:ℝ)) b) ∧
      (∑ i ∈ Finset.range lo, (scalarCompressedBranch e k i:ℝ)) ≤ 2*(P:ℝ)*(lo:ℝ) ∧
      ((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        (scalarCompressedBranch e k i:ℝ))).sum ≤ 2*(P:ℝ)*((T-lo:ℕ):ℝ)/100) ∧
      (∑ i ∈ Finset.Ico (e T) M, k i) ≤ B*(scalarNonporousLevels M B C k n).card ∧
      ∃ Q : Finset (CellPath 1), Q ⊆ L ∧ Q.Nonempty ∧
        L.card = 2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
          scalarCompressedBranch e k i)).sum)*Q.card ∧
        ∃ t ∈ A,
          (2^(∑ i ∈ Finset.Ico (e T) M, k i):ℝ)*(2^((bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut,
            scalarCompressedBranch e k i)).sum):ℝ)*
            Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤
          ((scalarCells ((1/2:ℝ)^(B*M)) ((L.image scalarPathCenter)+
            (L.image scalarPathCenter).image (fun x => t*x))).card : ℝ) := by
  classical
  let S := scalarPorousLevels M B C k n
  let T := S.card
  obtain ⟨e,he,he0,heT,heMem,heMax⟩ :=
    scalar_porous_endpoint_enumeration M S (Finset.filter_subset _ _)
  let n' := scalarEffectiveLevel B k n
  have hn' : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n' i) :=
    fun i hi => scalar_effective_branching_level k n (hlevel i hi)
  have hd : Monotone (fun i : ℕ => B*i) := fun _ _ hij => Nat.mul_le_mul_left B hij
  have hmass : 0 < 2^(∑ i ∈ Finset.Ico (e T) M, k i) := by positivity
  have hleaf : ∀ p ∈ L.image (List.take (B*e T)),
      (prefixFiber L (B*e T) p).card = 2^(∑ i ∈ Finset.Ico (e T) M, k i) :=
    scalar_uniform_terminal_mass L hL (fun i => B*i) k hd rfl
      (fun i hi => (hlevel i hi).children_card) heT
  have hends : ∀ j, 0 < j → j ≤ T → n' (e j-1)+C ≤ B*e j := by
    intro j hj hjT
    have hmem := heMem j hj hjT
    have hh := scalar_porous_margin hCB k n hmem
    have hepos : 0 < e j := by rw [← he0]; exact he hj
    rwa [Nat.sub_add_cancel hepos] at hh
  obtain ⟨lo,bs,hchain,hgoods,hprefix,hloss,Q,hQL,hQne,hcostQ,t,ht,hgain⟩ :=
    scalar_cluster_porous_gain hC2 hP L hL hne
      (Nat.mul_le_mul_left B heT) hmass hleaf k n'
      (fun i hi => hn' i (hi.trans_le heT)) e he rfl hends
      hK hκ hC hB A hA hAb hball
  have hweight := scalar_nonporous_tail_weight k n hlevel heMax
  refine ⟨e,he,he0,heT,lo,bs,hchain,hgoods,hprefix,hloss,hweight,
    Q,hQL,hQne,hcostQ,t,ht,?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hgain
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPrefixNonconcentration
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_prefix_ball_bound {N a : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (ha : a ≤ N) (p : CellPath 1) :
    ((prefixFiber L a p).card:ℝ) ≤
      scalarBallMass (L.image scalarPathCenter) (scalarPathCenter p) ((1/2:ℝ)^a) := by
  classical
  have hinj := scalarPathCenter_injOn (prefixFiber L a p) (fun q hq =>
    (mem_cubePaths 1 N q).mp (hL (Finset.mem_filter.mp hq).1))
  have hc := Finset.card_image_of_injOn hinj
  have hsub : (prefixFiber L a p).image scalarPathCenter ⊆
      (L.image scalarPathCenter).filter (fun x => |x-scalarPathCenter p| ≤ (1/2:ℝ)^a) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1,
      scalar_prefix_leaf_center_dist hL ha hq⟩
  have hb := Finset.card_le_card hsub
  rw [hc] at hb
  unfold scalarBallMass
  exact_mod_cast hb
 theorem scalar_prefix_nonconcentration {N a : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (ha : a ≤ N) {K κ : ℝ}
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u t ≤
        K*t^κ*((L.image scalarPathCenter).card:ℝ)) :
    1 ≤ ((L.image (List.take a)).card:ℝ)*K*((1/2:ℝ)^a)^κ := by
  classical
  have hcard : (L.image scalarPathCenter).card = L.card :=
    Finset.card_image_of_injOn (scalarPathCenter_injOn L (fun q hq =>
      (mem_cubePaths 1 N q).mp (hL hq)))
  have hbound : ∀ p ∈ L.image (List.take a), ((prefixFiber L a p).card:ℝ) ≤
      K*((1/2:ℝ)^a)^κ*(L.card:ℝ) := by
    intro p hp
    have hb := hball (scalarPathCenter p) ((1/2:ℝ)^a)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
      (pow_le_one₀ (by norm_num) (by norm_num))
    rw [hcard] at hb
    exact (scalar_prefix_ball_bound L hL ha p).trans hb
  have hs : (L.card:ℝ) ≤ ((L.image (List.take a)).card:ℝ)*
      (K*((1/2:ℝ)^a)^κ*(L.card:ℝ)) := by
    calc
      _ = ∑ p ∈ L.image (List.take a), ((prefixFiber L a p).card:ℝ) := by
        exact_mod_cast prefixFiber_total_card L a
      _ ≤ ∑ _p ∈ L.image (List.take a), K*((1/2:ℝ)^a)^κ*(L.card:ℝ) :=
        Finset.sum_le_sum hbound
      _ = _ := by simp
  have hpos : 0 < (L.card:ℝ) := by exact_mod_cast hne.card_pos
  nlinarith
 theorem scalar_uniform_prefix_card {M : ℕ} (L : Finset (CellPath 1)) (hne : L.Nonempty)
    (d k : ℕ → ℕ) (hd : Monotone d) (hd0 : d 0 = 0)
    (hcard : ∀ i < M, ∀ p ∈ L.image (List.take (d i)),
      (prefixChildren L (d i) (d (i+1)) p).card = 2^(k i))
    {j : ℕ} (hj : j ≤ M) :
    (L.image (List.take (d j))).card = 2^(∑ i ∈ Finset.range j, k i) := by
  classical
  obtain ⟨q,hq⟩ := hne
  have hp : ([] : CellPath 1) ∈ L.image (List.take (d 0)) := by
    rw [hd0]
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hh := scalar_grouped_children_card L d k hd M hcard (Nat.zero_le j) hj [] hp
  simpa only [hd0,prefixChildren,prefixFiber_zero,Nat.Ico_zero_eq_range] using hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPrefixEntropy
section
namespace OAI
namespace Falconer
 theorem scalar_dyadic_prefix_entropy {a W : ℕ} {K κ : ℝ} (hK : 0 < K)
    (h : 1 ≤ (2:ℝ)^W*K*((1/2:ℝ)^a)^κ) :
    κ*(a:ℝ)*Real.log 2 ≤ Real.log K+(W:ℝ)*Real.log 2 := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1) h
  have hhalf : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv]
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hK.ne',Real.log_pow,
    Real.log_rpow (by positivity),Real.log_pow,hhalf] at hh
  nlinarith
 theorem scalar_stopped_prefix_length {a W lo B P : ℕ} {K κ : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ)
    (hcount : 1 ≤ (2:ℝ)^W*K*((1/2:ℝ)^a)^κ)
    (ha : B*lo ≤ a) (hW : (W:ℝ) ≤ 2*(P:ℝ)*(lo:ℝ)) :
    (κ*(B:ℝ)-2*(P:ℝ))*(lo:ℝ)*Real.log 2 ≤ Real.log K := by
  have hh := scalar_dyadic_prefix_entropy hK hcount
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have haR : (B:ℝ)*(lo:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hlow := mul_le_mul_of_nonneg_left haR (mul_nonneg hκ hlog)
  have hupp := mul_le_mul_of_nonneg_right hW hlog
  nlinarith
namespace Regularization
 theorem scalar_uniform_prefix_entropy {N M j : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k : ℕ → ℕ)
    (hd : Monotone d) (hd0 : d 0 = 0) (hdN : d j ≤ N) (hj : j ≤ M)
    (hcard : ∀ i < M, ∀ p ∈ L.image (List.take (d i)),
      (prefixChildren L (d i) (d (i+1)) p).card = 2^(k i))
    {K κ : ℝ} (hK : 0 < K)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u t ≤
        K*t^κ*((L.image scalarPathCenter).card:ℝ)) :
    κ*(d j:ℝ)*Real.log 2 ≤ Real.log K+(∑ i ∈ Finset.range j, (k i:ℝ))*Real.log 2 := by
  have hc := scalar_prefix_nonconcentration L hL hne hdN hball
  rw [scalar_uniform_prefix_card L hne d k hd hd0 hcard hj,Nat.cast_pow,Nat.cast_ofNat] at hc
  have he := scalar_dyadic_prefix_entropy hK hc
  simpa only [Nat.cast_sum] using he
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarBranchAccounting
section
namespace OAI
namespace Falconer
 theorem ScalarBunchChain.nat_weight_partition {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) (w : ℕ → ℕ) :
    (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, w i)).sum+
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, w i)).sum =
        ∑ i ∈ Finset.Ico lo top, w i := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    have hp := Finset.sum_Ico_consecutive w h.start_le (b.start_lt_cut.le.trans b.cut_le_stop)
    have hb := Finset.sum_Ico_consecutive w b.start_lt_cut.le b.cut_le_stop
    simp only [List.map_cons,List.sum_cons]
    omega
 theorem ScalarBunchChain.total_weight {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) (w : ℕ → ℕ) :
    (∑ i ∈ Finset.range top, w i) = (∑ i ∈ Finset.range lo, w i)+
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, w i)).sum+
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, w i)).sum := by
  have hp := Finset.sum_Ico_consecutive w (Nat.zero_le lo) h.start_le
  have hh := h.nat_weight_partition w
  simp only [Nat.Ico_zero_eq_range] at hp
  omega
namespace Regularization
 theorem scalar_compressed_branch_sum (e k : ℕ → ℕ) (he : Monotone e)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, scalarCompressedBranch e k j) = ∑ i ∈ Finset.Ico (e a) (e b), k i := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab,ih]
    exact Finset.sum_Ico_consecutive k (he hab) (he (Nat.le_succ b))
 theorem scalar_uniform_total_card {N M : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k : ℕ → ℕ)
    (hd : Monotone d) (hd0 : d 0 = 0) (hdM : d M = N)
    (hcard : ∀ i < M, ∀ p ∈ L.image (List.take (d i)),
      (prefixChildren L (d i) (d (i+1)) p).card = 2^(k i)) :
    L.card = 2^(∑ i ∈ Finset.range M, k i) := by
  have hh := scalar_uniform_prefix_card L hne d k hd hd0 hcard (le_refl M)
  rw [hdM] at hh
  have hi : L.image (List.take N) = L := by
    calc
      _ = L.image id := Finset.image_congr (by
        intro q hq
        have hn := (mem_cubePaths 1 N q).mp (hL hq)
        change q.take N = q
        rw [← hn,List.take_length])
      _ = _ := Finset.image_id
  rwa [hi] at hh
 theorem scalar_total_branch_decomposition {M T lo : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain T lo bs) (e k : ℕ → ℕ) (he : Monotone e)
    (he0 : e 0 = 0) (heT : e T ≤ M) :
    (∑ i ∈ Finset.range M, k i) = (∑ i ∈ Finset.Ico (e T) M, k i)+
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, scalarCompressedBranch e k i)).sum+
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, scalarCompressedBranch e k i)).sum+
      (∑ i ∈ Finset.range lo, scalarCompressedBranch e k i) := by
  have hc := scalar_compressed_branch_sum e k he (Nat.zero_le T)
  simp only [he0,Nat.Ico_zero_eq_range] at hc
  have ht := hchain.total_weight (scalarCompressedBranch e k)
  have hp := Finset.sum_Ico_consecutive k (Nat.zero_le (e T)) heT
  simp only [Nat.Ico_zero_eq_range] at hp
  omega
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchedPrefix
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_bunched_prefix_length {B M T lo P : ℕ}
    (L : Finset (CellPath 1)) (hL : L ⊆ cubePaths 1 (B*M)) (hne : L.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n i))
    (e : ℕ → ℕ) (he : StrictMono e) (he0 : e 0 = 0) (heT : e T ≤ M) (hlo : lo ≤ T)
    (hprefix : (∑ i ∈ Finset.range lo, (scalarCompressedBranch e k i:ℝ)) ≤
      2*(P:ℝ)*(lo:ℝ))
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u t ≤
        K*t^κ*((L.image scalarPathCenter).card:ℝ)) :
    (κ*(B:ℝ)-2*(P:ℝ))*(lo:ℝ)*Real.log 2 ≤ Real.log K := by
  have hd : Monotone (fun j : ℕ => B*e j) := fun _ _ hij => Nat.mul_le_mul_left B (he.monotone hij)
  have helo : e lo ≤ M := (he.monotone hlo).trans heT
  have hcard : ∀ i < T, ∀ p ∈ L.image (List.take (B*e i)),
      (prefixChildren L (B*e i) (B*e (i+1)) p).card = 2^(scalarCompressedBranch e k i) := by
    intro i hi p hp
    exact scalar_grouped_children_card L (fun j => B*j) k
      (fun _ _ hij => Nat.mul_le_mul_left B hij) M (fun j hj => (hlevel j hj).children_card)
      (he.monotone (Nat.le_succ i)) ((he.monotone (show i+1 ≤ T by omega)).trans heT) p hp
  have hc := scalar_prefix_nonconcentration L hL hne (Nat.mul_le_mul_left B helo) hball
  rw [scalar_uniform_prefix_card L hne (fun j => B*e j) (scalarCompressedBranch e k) hd
    (by rw [he0,Nat.mul_zero]) hcard hlo,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hidx : lo ≤ e lo := by
    have hh := he.add_le_nat lo 0
    simpa only [he0,Nat.add_zero] using hh
  apply scalar_stopped_prefix_length hK hκ hc (Nat.mul_le_mul_left B hidx)
  simpa only [Nat.cast_sum] using hprefix
 theorem scalar_bunched_prefix_short {B P T lo : ℕ} {K κ : ℝ}
    (hP : 0 < P) (hbudget : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (hprefix : (κ*(B:ℝ)-2*(P:ℝ))*(lo:ℝ)*Real.log 2 ≤ Real.log K)
    (hscale : 10*Real.log K ≤ (κ*(B:ℝ)-2*(P:ℝ))*(T:ℝ)*Real.log 2) :
    10*lo ≤ T := by
  have hPR : (0:ℝ) < (P:ℝ) := by exact_mod_cast hP
  have hc : 0 < (κ*(B:ℝ)-2*(P:ℝ))*Real.log 2 :=
    mul_pos (by linarith) (Real.log_pos (by norm_num))
  have hh : (10*(lo:ℝ))*((κ*(B:ℝ)-2*(P:ℝ))*Real.log 2) ≤
      (T:ℝ)*((κ*(B:ℝ)-2*(P:ℝ))*Real.log 2) := by nlinarith
  have hh' := le_of_mul_le_mul_right hh hc
  exact_mod_cast hh'
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarBunchNetGain
section
namespace OAI
namespace Falconer
 theorem scalar_bunch_gain_log {R S W : ℕ} {E D : ℝ} (hD : 0 < D)
    (h : (2:ℝ)^R*Real.exp E ≤ D*(2:ℝ)^(R+S+W)) :
    E ≤ Real.log D+((S:ℝ)+(W:ℝ))*Real.log 2 := by
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^R*Real.exp E) h
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero E),Real.log_pow,Real.log_exp,
    Real.log_mul hD.ne' (by positivity),Real.log_pow] at hh
  simp only [Nat.cast_add] at hh
  nlinarith
 theorem scalar_bunch_net_gain {R S W P T lo : ℕ} {D : ℝ} (hD : 0 < D)
    (hlo : lo ≤ T) (hshort : 10*lo ≤ T)
    (hS : (S:ℝ) ≤ (P:ℝ)*((T-lo:ℕ):ℝ)/50)
    (hW : (W:ℝ) ≤ 2*(P:ℝ)*(lo:ℝ))
    (h : (2:ℝ)^R*Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤
      D*(2:ℝ)^(R+S+W)) :
    (1/5:ℝ)*(P:ℝ)*(T:ℝ)*Real.log 2 ≤ Real.log D := by
  have hlog := scalar_bunch_gain_log hD h
  have hbase : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hcovered : ((T-lo:ℕ):ℝ) = (T:ℝ)-(lo:ℝ) := Nat.cast_sub hlo
  have hloR : 10*(lo:ℝ) ≤ (T:ℝ) := by exact_mod_cast hshort
  have hbudget : (S:ℝ)+(W:ℝ) ≤
      (P:ℝ)*((T-lo:ℕ):ℝ)/50+2*(P:ℝ)*(lo:ℝ) := add_le_add hS hW
  have hb := mul_le_mul_of_nonneg_right hbudget hbase
  have hm := mul_le_mul_of_nonneg_left hloR (mul_nonneg (Nat.cast_nonneg P) hbase)
  rw [hcovered] at hlog hb
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPorousGrowth
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_porous_log_growth {B C P M : ℕ}
    (hC2 : 2 ≤ C) (hCB : C ≤ B) (hP : 18 ≤ P)
    (L : Finset (CellPath 1)) (hL : L ⊆ cubePaths 1 (B*M)) (hne : L.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel L (B*i) (B*(i+1)) (k i) (n i))
    {K K0 κ D : ℝ} (hK : 0 < K) (hK0 : 0 < K0) (hκ : 0 < κ) (hD : 0 < D)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (hporous : (κ/2)*(M:ℝ) ≤ ((scalarPorousLevels M B C k n).card:ℝ))
    (hscale : 20*Real.log K0 ≤ (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2)
    (hpoint : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u t ≤
        K0*t^κ*((L.image scalarPathCenter).card:ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) (hAb : ∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass A u t ≤ K*t^κ*(A.card : ℝ))
    (hproj : ∀ t ∈ A, ((scalarCells ((1/2:ℝ)^(B*M)) ((L.image scalarPathCenter)+
      (L.image scalarPathCenter).image (fun x => t*x))).card:ℝ) ≤ D*(L.card:ℝ)) :
    (κ/10)*(P:ℝ)*(M:ℝ)*Real.log 2 ≤ Real.log D := by
  classical
  let T := (scalarPorousLevels M B C k n).card
  obtain ⟨e,he,he0,heT,lo,bs,hchain,_,hprefix,hloss,_,Q,_,_,_,t,ht,hgain⟩ :=
    scalar_actual_cluster_gain hC2 hCB hP L hL hne k n hlevel hK hκ.le hC hB A hA hAb hball
  have hpre := scalar_bunched_prefix_length L hL hne k n hlevel e he he0 heT
    hchain.start_le hprefix hK0 hκ.le hpoint
  have hPR : (0:ℝ) < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hco : 0 < κ*(B:ℝ)-2*(P:ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTscale : 10*Real.log K0 ≤ (κ*(B:ℝ)-2*(P:ℝ))*(T:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hporous (mul_nonneg hco.le hlog2.le)
    change (κ/2)*(M:ℝ) ≤ (T:ℝ) at hporous
    nlinarith
  have hshort : 10*lo ≤ T := scalar_bunched_prefix_short (by omega) hB hpre hTscale
  let r := (∑ i ∈ Finset.Ico (e T) M, k i)+
    (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, scalarCompressedBranch e k i)).sum
  let s := (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, scalarCompressedBranch e k i)).sum
  let w := ∑ i ∈ Finset.range lo, scalarCompressedBranch e k i
  have hs : (s:ℝ) ≤ (P:ℝ)*((T-lo:ℕ):ℝ)/50 := by
    have hc : (s:ℝ) = (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop,
        (scalarCompressedBranch e k i:ℝ))).sum := by
      simp only [s,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_sum]
    rw [hc]
    linarith
  have hw : (w:ℝ) ≤ 2*(P:ℝ)*(lo:ℝ) := by
    simpa only [w,Nat.cast_sum] using hprefix
  have htotal := scalar_uniform_total_card L hL hne (fun i => B*i) k
    (fun _ _ hij => Nat.mul_le_mul_left B hij) (by simp) rfl
    (fun i hi => (hlevel i hi).children_card)
  have hsplit := scalar_total_branch_decomposition hchain e k he.monotone he0 heT
  have hsize : L.card = 2^(r+s+w) := by
    rw [htotal,hsplit]
  rw [← pow_add] at hgain
  change (2:ℝ)^r*Real.exp ((1/2:ℝ)*(P:ℝ)*((T-lo:ℕ):ℝ)*Real.log 2) ≤ _ at hgain
  have hu := hproj t ht
  rw [hsize,Nat.cast_pow,Nat.cast_ofNat] at hu
  have hnet := scalar_bunch_net_gain hD hchain.start_le hshort hs hw (hgain.trans hu)
  have hh := mul_le_mul_of_nonneg_left hporous (show 0 ≤ (P:ℝ)*Real.log 2/5 by positivity)
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRegularizedGrowth
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_regularized_projection_growth {B C P M copies J F : ℕ} {U Kadd K K0 κ : ℝ}
    (hC2 : 2 ≤ C) (hCB : C ≤ B) (hP : 18 ≤ P) (hM : 0 < M) (hBpos : 0 < B)
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (k i) (n i))
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hF : 4*(J:ℝ)*U ≤ (F:ℝ)) (hcopies : (2*F+1)*J ≤ copies) (hKadd : 0 < Kadd)
    (hadd : ((scalarCells ((1/2:ℝ)^(B*M))
      (Q.image scalarPathCenter+Q.image scalarPathCenter)).card:ℝ) ≤
      Kadd*(scalarCells ((1/2:ℝ)^(B*M)) (Q.image scalarPathCenter)).card)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hlogJ : (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Real.log (J+1:ℝ))
    (hcost : Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log (2*Kadd) ≤
      (κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hsize : Real.log (Q.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hK : 0 < K) (hK0 : 0 < K0)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (hscale : 20*Real.log K0 ≤ (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2)
    (hpoint : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass (Q.image scalarPathCenter) u t ≤
        K0*t^κ*((Q.image scalarPathCenter).card:ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) (hAb : ∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass A u t ≤ K*t^κ*(A.card : ℝ)) :
    ∃ t ∈ A, Real.exp ((κ/20)*(P:ℝ)*(M:ℝ)*Real.log 2)*(Q.card:ℝ) <
      ((scalarCells ((1/2:ℝ)^(B*M)) ((Q.image scalarPathCenter)+
        (Q.image scalarPathCenter).image (fun x => t*x))).card:ℝ) := by
  have hporous := scalar_many_porous_levels Q hQ hne k n hlevel hU hJ hcontract hF hcopies
    hKadd hadd hκ hκ1 hBpos hlogJ hcost hsize
  by_contra hn
  push Not at hn
  have hg := scalar_porous_log_growth hC2 hCB hP Q hQ hne k n hlevel hK hK0 hκ
    (Real.exp_pos _) hC hB hporous hscale hpoint A hA hAb hball hn
  rw [Real.log_exp] at hg
  have hp : (0:ℝ) < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hm : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hpos : 0 < κ*(P:ℝ)*(M:ℝ)*Real.log 2 :=
    mul_pos (mul_pos (mul_pos hκ hp) hm) (Real.log_pos (by norm_num))
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBinaryParameters
section
namespace OAI
namespace Falconer
public def scalarBinaryBranchCount (B C : ℕ) : ℕ := 2^(B-2*C)
public def scalarBinaryCopyBound (B C : ℕ) : ℕ := 72*scalarBinaryBranchCount B C*2^C
theorem scalar_binary_parameter_contract {B C : ℕ} (hC : 7 ≤ C) (hBC : 2*C ≤ B) :
    (1/2:ℝ)^B*(1+2*(scalarBinaryBranchCount B C:ℝ)*(18*(2:ℝ)^C)) ≤ 1 := by
  have hcancel (n : ℕ) : (1/2:ℝ)^n*(2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  have hsplit : (1/2:ℝ)^B = (1/2:ℝ)^(B-2*C)*(1/2:ℝ)^C*(1/2:ℝ)^C := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hprod : (1/2:ℝ)^B*(2:ℝ)^(B-2*C)*(2:ℝ)^C = (1/2:ℝ)^C := by
    calc
      _ = ((1/2:ℝ)^(B-2*C)*(2:ℝ)^(B-2*C))*
          ((1/2:ℝ)^C*(2:ℝ)^C)*(1/2:ℝ)^C := by rw [hsplit]; ring
      _ = _ := by rw [hcancel,hcancel]; ring
  have hbnd : (1/2:ℝ)^B ≤ 1/2 := by
    have hh : (1/2:ℝ)^B ≤ (1/2:ℝ)^1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ B by omega)
    simpa only [pow_one] using hh
  have hcbnd : (1/2:ℝ)^C ≤ 1/128 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) hC
    norm_num at hh
    exact hh
  simp only [scalarBinaryBranchCount,Nat.cast_pow,Nat.cast_ofNat]
  have he : (1/2:ℝ)^B*(1+2*(2:ℝ)^(B-2*C)*(18*(2:ℝ)^C)) =
      (1/2:ℝ)^B+36*(1/2:ℝ)^C := by nlinarith [hprod]
  rw [he]
  linarith
theorem scalar_binary_parameter_copy_bound (B C : ℕ) :
    4*(scalarBinaryBranchCount B C:ℝ)*(18*(2:ℝ)^C) =
      (scalarBinaryCopyBound B C:ℝ) := by
  simp only [scalarBinaryCopyBound,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  ring
theorem scalar_binary_parameter_log {B C : ℕ} {κ : ℝ} (hBC : 2*C ≤ B)
    (hmargin : 8*(C:ℝ) ≤ κ*(B:ℝ)) :
    (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Real.log (scalarBinaryBranchCount B C+1:ℝ) := by
  have hp : 0 < (2:ℝ)^(B-2*C) := by positivity
  have hh := Real.log_le_log hp (show (2:ℝ)^(B-2*C) ≤ (2:ℝ)^(B-2*C)+1 by linarith)
  rw [Real.log_pow] at hh
  have hcast : ((B-2*C:ℕ):ℝ) = (B:ℝ)-2*(C:ℝ) := by
    rw [Nat.cast_sub hBC,Nat.cast_mul,Nat.cast_ofNat]
  rw [hcast] at hh
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hmargin hlog.le
  simp only [scalarBinaryBranchCount,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNonporousCover
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_nsmul_subset (n : ℕ) {A B : Finset ℝ} (h : A ⊆ B) : n • A ⊆ n • B := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [succ_nsmul] using Finset.add_subset_add ih h
namespace Regularization
 theorem scalar_nonporous_cover_bound {B M copies J F C : ℕ} {U : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (k i) (n i))
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hF : 4*(J:ℝ)*U ≤ (F:ℝ)) (hcopies : (2*F+1)*J ≤ copies)
    (A : Finset ℝ) (hQA : Q.image scalarPathCenter ⊆ A) :
    (J+1)^(scalarNonporousLevels M B C k n).card ≤
      (scalarCells ((1/2:ℝ)^(B*M)) (copies • A)).card := by
  let S := scalarNonporousLevels M B C k n
  obtain ⟨g,hm,hg,hb⟩ := scalar_level_enumeration M S (Finset.filter_subset _ _)
  obtain ⟨E,hE,hcard,hsep⟩ := scalar_nonporous_growth Q hQ hne k n hlevel S.card g hg hb
    (fun i hi => (Finset.mem_filter.mp (hm i hi)).2.1)
    (fun i hi => (Finset.mem_filter.mp (hm i hi)).2.2) hU hJ hcontract hF hcopies
  rw [← hcard,← Finset.card_image_of_injOn (scalarCells_injective (by positivity) hsep)]
  exact Finset.card_le_card (Finset.image_subset_image (hE.trans (scalar_nsmul_subset copies hQA)))
 theorem scalar_porous_count_of_sumset {B M copies J F C : ℕ} {U κ : ℝ}
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (k i) (n i))
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hF : 4*(J:ℝ)*U ≤ (F:ℝ)) (hcopies : (2*F+1)*J ≤ copies)
    (A : Finset ℝ) (hQA : Q.image scalarPathCenter ⊆ A)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 0 < B)
    (hlogJ : (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Real.log (J+1:ℝ))
    (hsmall : Real.log ((scalarCells ((1/2:ℝ)^(B*M)) (copies • A)).card:ℝ) ≤
      (1-3*κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2) :
    (κ/2)*(M:ℝ) ≤ ((scalarPorousLevels M B C k n).card:ℝ) := by
  have hraw := scalar_nonporous_cover_bound Q hQ hne k n hlevel hU hJ hcontract hF hcopies A hQA
  have hrawR : (J+1:ℝ)^(scalarNonporousLevels M B C k n).card ≤
      ((scalarCells ((1/2:ℝ)^(B*M)) (copies • A)).card:ℝ) := by exact_mod_cast hraw
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (J+1:ℝ)^
    (scalarNonporousLevels M B C k n).card) hrawR
  rw [Real.log_pow] at hl
  apply scalar_porous_count_from_entropy k n hκ hκ1 hB hlogJ
    (le_refl ((κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2))
    (le_refl ((1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2))
  calc
    _ ≤ (1-3*κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2 := hl.trans hsmall
    _ = _ := by ring
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarGrowthOfCover
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_projection_growth_of_sumset {B C P M copies J F : ℕ} {U K K0 κ : ℝ}
    (hC2 : 2 ≤ C) (hCB : C ≤ B) (hP : 18 ≤ P) (hM : 0 < M) (hBpos : 0 < B)
    (Q : Finset (CellPath 1)) (hQ : Q ⊆ cubePaths 1 (B*M)) (hne : Q.Nonempty)
    (k n : ℕ → ℕ)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (k i) (n i))
    (hU : 18*(2:ℝ)^C ≤ U) (hJ : 0 < J)
    (hcontract : (1/2:ℝ)^B*(1+2*(J:ℝ)*U) ≤ 1)
    (hF : 4*(J:ℝ)*U ≤ (F:ℝ)) (hcopies : (2*F+1)*J ≤ copies)
    (X : Finset ℝ) (hQX : Q.image scalarPathCenter ⊆ X)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hlogJ : (1-κ/4)*(B:ℝ)*Real.log 2 ≤ Real.log (J+1:ℝ))
    (hsmall : Real.log ((scalarCells ((1/2:ℝ)^(B*M)) (copies • X)).card:ℝ) ≤
      (1-3*κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hK : 0 < K) (hK0 : 0 < K0)
    (hC : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (hscale : 20*Real.log K0 ≤ (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2)
    (hpoint : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass (Q.image scalarPathCenter) u t ≤
        K0*t^κ*((Q.image scalarPathCenter).card:ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) (hAb : ∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass A u t ≤ K*t^κ*(A.card : ℝ)) :
    ∃ t ∈ A, Real.exp ((κ/20)*(P:ℝ)*(M:ℝ)*Real.log 2)*(Q.card:ℝ) <
      ((scalarCells ((1/2:ℝ)^(B*M)) ((Q.image scalarPathCenter)+
        (Q.image scalarPathCenter).image (fun x => t*x))).card:ℝ) := by
  have hporous := scalar_porous_count_of_sumset Q hQ hne k n hlevel hU hJ
    hcontract hF hcopies X hQX hκ hκ1 hBpos hlogJ hsmall
  by_contra hn
  push Not at hn
  have hg := scalar_porous_log_growth hC2 hCB hP Q hQ hne k n hlevel hK hK0 hκ
    (Real.exp_pos _) hC hB hporous hscale hpoint A hA hAb hball hn
  rw [Real.log_exp] at hg
  have hp : (0:ℝ) < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hm : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hpos : 0 < κ*(P:ℝ)*(M:ℝ)*Real.log 2 :=
    mul_pos (mul_pos (mul_pos hκ hp) hm) (Real.log_pos (by norm_num))
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarSubsetMass
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalarBallMass_mono {A B : Finset ℝ} (h : A ⊆ B) (u r : ℝ) :
    scalarBallMass A u r ≤ scalarBallMass B u r := by
  unfold scalarBallMass
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)
 theorem scalar_projection_cover_mono {A B : Finset ℝ} (h : A ⊆ B) (δ t : ℝ) :
    (scalarCells δ (A+A.image (fun x => t*x))).card ≤
      (scalarCells δ (B+B.image (fun x => t*x))).card := by
  exact Finset.card_le_card (Finset.image_subset_image
    (Finset.add_subset_add h (Finset.image_subset_image h)))
namespace Regularization
 theorem scalar_leaf_center_card {N : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) : (Q.image scalarPathCenter).card = Q.card := by
  exact Finset.card_image_of_injOn (scalarPathCenter_injOn Q
    (fun q hq => (mem_cubePaths 1 N q).mp (hQ hq)))
 theorem scalar_pruned_ball_bound {N : ℕ} {L Q : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hQL : Q ⊆ L) {R K κ : ℝ} (hK : 0 ≤ K)
    (hsize : (L.card:ℝ) ≤ R*(Q.card:ℝ))
    (hball : ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u t ≤
        K*t^κ*((L.image scalarPathCenter).card:ℝ)) :
    ∀ u t : ℝ, (1/2:ℝ)^N ≤ t → t ≤ 1 →
      scalarBallMass (Q.image scalarPathCenter) u t ≤
        (K*R)*t^κ*((Q.image scalarPathCenter).card:ℝ) := by
  intro u t ht ht1
  have hm := scalarBallMass_mono (Finset.image_subset_image (f := scalarPathCenter) hQL) u t
  have hh := hball u t ht ht1
  rw [scalar_leaf_center_card L hL] at hh
  rw [scalar_leaf_center_card Q (hQL.trans hL)]
  have hp := mul_le_mul_of_nonneg_left hsize (mul_nonneg hK (Real.rpow_nonneg (by
    exact (pow_pos (by norm_num : (0:ℝ) < 1/2) N).le.trans ht) κ))
  nlinarith
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarDensityMassControl
section
namespace OAI
namespace Falconer
 theorem scalar_density_relative_mass {R κ K N m : ℝ}
    (hR : 0 < R) (hκ : 0 ≤ κ) (hK : 1 ≤ K) (hN : 0 < N)
    (hmax : N/(2:ℝ)^κ ≤ m/R^κ)
    (hupper : R ≤ 1 → m ≤ K*R^(2*κ)*N) :
    N ≤ (4:ℝ)^κ*K*m := by
  have hr := scalar_density_radius_inequality hR hκ hK hN hmax hupper
  have ht : 0 < (2:ℝ)^κ := by positivity
  have hlow : N*R^κ ≤ (2:ℝ)^κ*m := by
    have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hR κ)).1 hmax
    have hh' := mul_le_mul_of_nonneg_left hh ht.le
    have he : (2:ℝ)^κ*(N/(2:ℝ)^κ*R^κ) = N*R^κ := by field_simp
    nlinarith [he]
  have h1 := mul_le_mul_of_nonneg_right hr hN.le
  have h2 := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg ht.le (show 0 ≤ K by linarith))
  have he : (4:ℝ)^κ = ((2:ℝ)^κ)^2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),pow_two]
  rw [he]
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ScalarPositiveZoom
section
namespace OAI
namespace Falconer
 theorem scalar_positive_zoom_bounds {z R : ℝ} (hR : 0 < R) (E : Finset ℝ)
    (hE : ∀ x ∈ E, |x-z| ≤ R) :
    ∀ t ∈ scalarZoom (z-3*R) (6*R) E, 1/3 ≤ t ∧ t ≤ 1 := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  have hb := (abs_le.mp (hE x hx))
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 6*R)).2
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < 6*R)).2
    linarith
 theorem scalar_positive_zoom_local_mass {δ κ z R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (E : Finset ℝ)
    (hlocal : ∀ u r : ℝ, δ ≤ r → scalarBallMass E u r ≤
      2^κ*(r/R)^κ*scalarBallMass E z R)
    (F : Finset ℝ) (hFE : F ⊆ E) (hF : scalarBallMass E z R = (F.card:ℝ)) :
    ∀ u r : ℝ, δ ≤ 6*R*r →
      scalarBallMass (scalarZoom (z-3*R) (6*R) F) u r ≤
        (12:ℝ)^κ*r^κ*((scalarZoom (z-3*R) (6*R) F).card:ℝ) := by
  intro u r hr
  have hr0 : 0 ≤ r := by nlinarith
  rw [scalarZoom_ball_mass (by positivity),scalarZoom_card (by positivity)]
  have hh := (scalarBallMass_mono hFE (z-3*R+6*R*u) (6*R*r)).trans
    (hlocal (z-3*R+6*R*u) (6*R*r) hr)
  rw [hF,show 6*R*r/R = 6*r by field_simp,Real.mul_rpow (by norm_num) hr0] at hh
  exact hh.trans_eq (by rw [show (12:ℝ) = 2*6 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]; ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarSmallZoomMass
section
namespace OAI
namespace Falconer
 theorem scalarBallMass_radius_mono (E : Finset ℝ) (u : ℝ) {r s : ℝ} (h : r ≤ s) :
    scalarBallMass E u r ≤ scalarBallMass E u s := by
  unfold scalarBallMass
  have hs : E.filter (fun x => |x-u| ≤ r) ⊆ E.filter (fun x => |x-u| ≤ s) := by
    intro x hx
    obtain ⟨hxE,hxr⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxE,hxr.trans h⟩
  exact_mod_cast Finset.card_le_card hs
 theorem scalar_positive_zoom_small_mass {δ κ K z R : ℝ}
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hR : 0 < R)
    (E F : Finset ℝ) (hFE : F ⊆ E)
    (hsize : (E.card:ℝ) ≤ (4:ℝ)^κ*K*(F.card:ℝ))
    (hweak : ∀ u : ℝ, scalarBallMass E u δ ≤ K*δ^(2*κ)*(E.card:ℝ))
    (hbudget : K^2*δ^κ ≤ 1) (u r : ℝ) (hr : δ ≤ r) (hsmall : 6*R*r ≤ δ) :
    scalarBallMass (scalarZoom (z-3*R) (6*R) F) u r ≤
      (12:ℝ)^κ*r^κ*((scalarZoom (z-3*R) (6*R) F).card:ℝ) := by
  rw [scalarZoom_ball_mass (by positivity),scalarZoom_card (by positivity)]
  have hp : δ^(2*κ) = (δ^κ)^2 := by
    rw [show 2*κ = κ+κ by ring,Real.rpow_add hδ,pow_two]
  have hδpow : 0 ≤ δ^κ := Real.rpow_nonneg hδ.le _
  have hpow : δ^κ ≤ r^κ := Real.rpow_le_rpow hδ.le hr hκ
  have hbase : (4:ℝ)^κ ≤ (12:ℝ)^κ := Real.rpow_le_rpow (by norm_num) (by norm_num) hκ
  calc
    _ ≤ scalarBallMass E (z-3*R+6*R*u) (6*R*r) := scalarBallMass_mono hFE _ _
    _ ≤ scalarBallMass E (z-3*R+6*R*u) δ := scalarBallMass_radius_mono E _ hsmall
    _ ≤ K*δ^(2*κ)*(E.card:ℝ) := hweak _
    _ ≤ K*δ^(2*κ)*((4:ℝ)^κ*K*(F.card:ℝ)) :=
      mul_le_mul_of_nonneg_left hsize (mul_nonneg hK (Real.rpow_nonneg hδ.le _))
    _ = ((4:ℝ)^κ*δ^κ*(F.card:ℝ))*(K^2*δ^κ) := by rw [hp]; ring
    _ ≤ (4:ℝ)^κ*δ^κ*(F.card:ℝ) := by
      exact (mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq (mul_one _)
    _ ≤ (12:ℝ)^κ*r^κ*(F.card:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hbase hpow hδpow (by positivity)) (Nat.cast_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNormalizedCoefficients
section
namespace OAI
namespace Falconer
 theorem scalar_normalized_coefficients_candidate {δ κ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 ≤ κ) (hK : 1 ≤ K) (hbudget : K^2*δ^κ ≤ 1)
    (E : Finset ℝ) (hE : E.Nonempty) (hbound : ∀ x ∈ E, |x| ≤ 1)
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass E u r ≤ K*r^(2*κ)*(E.card:ℝ)) :
    ∃ z ∈ E, ∃ R : ℝ, δ ≤ R ∧ R ≤ 2 ∧ (z,R) ∈ scalarBallCandidates δ E ∧
      1 ≤ (2:ℝ)^κ*K*R^κ ∧
      let F := E.filter fun x => |x-z| ≤ R
      let A := scalarZoom (z-3*R) (6*R) F
      A.Nonempty ∧ (∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1) ∧
      (E.card:ℝ) ≤ (4:ℝ)^κ*K*(A.card:ℝ) ∧
      ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
        scalarBallMass A u r ≤ (12:ℝ)^κ*r^κ*(A.card:ℝ) := by
  classical
  obtain ⟨z,hz,R,hRδ,hR2,hcandidate,hF,hmax,hlocal⟩ :=
    scalar_maximal_density_interval_candidate hδ hδ1 hκ E hE hbound
  have hR : 0 < R := hδ.trans_le hRδ
  have hN : (0:ℝ) < (E.card:ℝ) := by exact_mod_cast hE.card_pos
  have hu : R ≤ 1 → scalarBallMass E z R ≤ K*R^(2*κ)*(E.card:ℝ) :=
    fun hR1 => hball z R hRδ hR1
  have hradius := scalar_density_radius_inequality hR hκ hK hN hmax hu
  have hrelative := scalar_density_relative_mass hR hκ hK hN hmax hu
  let F := E.filter fun x => |x-z| ≤ R
  let A := scalarZoom (z-3*R) (6*R) F
  have hFE : F ⊆ E := Finset.filter_subset _ _
  have hcard : A.card = F.card := scalarZoom_card (by positivity) F
  refine ⟨z,hz,R,hRδ,hR2,hcandidate,hradius,?_,?_,?_,?_⟩
  · exact hF.image _
  · exact scalar_positive_zoom_bounds hR F (fun x hx => (Finset.mem_filter.mp hx).2)
  · rw [hcard]
    exact hrelative
  · intro u r hr _
    by_cases hb : δ ≤ 6*R*r
    · exact scalar_positive_zoom_local_mass hδ hR E hlocal F hFE rfl u r hb
    · apply scalar_positive_zoom_small_mass hδ hκ (by linarith) hR E F hFE hrelative
        (fun u => hball u δ le_rfl hδ1) hbudget u r hr (le_of_not_ge hb)
 theorem scalar_normalized_coefficients {δ κ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 ≤ κ) (hK : 1 ≤ K) (hbudget : K^2*δ^κ ≤ 1)
    (E : Finset ℝ) (hE : E.Nonempty) (hbound : ∀ x ∈ E, |x| ≤ 1)
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass E u r ≤ K*r^(2*κ)*(E.card:ℝ)) :
    ∃ z ∈ E, ∃ R : ℝ, δ ≤ R ∧ R ≤ 2 ∧
      1 ≤ (2:ℝ)^κ*K*R^κ ∧
      let F := E.filter fun x => |x-z| ≤ R
      let A := scalarZoom (z-3*R) (6*R) F
      A.Nonempty ∧ (∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1) ∧
      (E.card:ℝ) ≤ (4:ℝ)^κ*K*(A.card:ℝ) ∧
      ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
        scalarBallMass A u r ≤ (12:ℝ)^κ*r^κ*(A.card:ℝ) := by
  obtain ⟨z,hz,R,hRδ,hR2,_,hradius,hA,hAb,hsize,hlocal⟩ :=
    scalar_normalized_coefficients_candidate hδ hδ1 hκ hK hbudget E hE hbound hball
  exact ⟨z,hz,R,hRδ,hR2,hradius,hA,hAb,hsize,hlocal⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientExpressions
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalarCoefficientClosure_mono {i j : ℕ} (hij : i ≤ j) (S : Finset ℝ) :
    scalarCoefficientClosure S i ⊆ scalarCoefficientClosure S j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | @step j _ ih => exact ih.trans (scalarCoefficientClosure_step S j)
 theorem scalar_coefficient_difference_mem (S : Finset ℝ) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) : y-x ∈ scalarCoefficientClosure S 2 := by
  have hx1 : -x ∈ scalarCoefficientClosure S 1 := by
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.neg_mem_neg hx))
  have hy1 := scalarCoefficientClosure_step S 0 hy
  have hm := Finset.add_mem_add hy1 hx1
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simpa [sub_eq_add_neg] using hm))
 theorem scalar_density_radius_mem {δ z R : ℝ} (E : Finset ℝ)
    (hcandidate : (z,R) ∈ scalarBallCandidates δ E) (hRδ : δ < R) :
    R ∈ scalarCoefficientClosure (E ∪ {1}) 3 := by
  let S := E ∪ {1}
  rcases Finset.mem_union.mp hcandidate with hp | hp
  · obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have heR : max δ |y-x| = R := congrArg Prod.snd he
    have hd : δ < |y-x| := by
      have hh : δ < max δ |y-x| := by rwa [heR]
      exact (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
    have hdist : R = |y-x| := by simpa only [max_eq_right hd.le] using heR.symm
    rw [hdist]
    have hmem := scalar_coefficient_difference_mem S
      (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)
    by_cases hnonneg : 0 ≤ y-x
    · rw [abs_of_nonneg hnonneg]
      exact scalarCoefficientClosure_step S 2 hmem
    · rw [abs_of_neg (lt_of_not_ge hnonneg)]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.neg_mem_neg hmem))
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hp
    have heR : (2:ℝ) = R := congrArg Prod.snd he
    rw [← heR]
    have h1 : (1:ℝ) ∈ S := Finset.mem_union_right _ (by simp)
    have h2 : (2:ℝ) ∈ scalarCoefficientClosure S 1 := by
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
        rw [show (2:ℝ) = 1+1 by norm_num]
        exact Finset.add_mem_add h1 h1))
    exact scalarCoefficientClosure_mono (by omega) S h2
 theorem scalar_normalized_expression_mem {S : Finset ℝ} {a z R : ℝ}
    (ha : a ∈ S) (hz : z ∈ S) (hR : R⁻¹ ∈ S)
    (hhalf : (1/2:ℝ) ∈ S) (hsix : (1/6:ℝ) ∈ S) :
    (a-(z-3*R))/(6*R) ∈ scalarCoefficientClosure S 5 := by
  by_cases hR0 : R = 0
  · subst R
    simp only [mul_zero,div_zero]
    have hz0 : (0:ℝ) ∈ scalarCoefficientClosure S 2 := by
      simpa using scalar_coefficient_difference_mem S ha ha
    exact scalarCoefficientClosure_mono (by omega) S hz0
  have hd := scalar_coefficient_difference_mem S hz ha
  have hR2 := scalarCoefficientClosure_mono (show 0 ≤ 2 by omega) S hR
  have hm3 : (a-z)*R⁻¹ ∈ scalarCoefficientClosure S 3 :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mul_mem_mul hd hR2))
  have h63 := scalarCoefficientClosure_mono (show 0 ≤ 3 by omega) S hsix
  have hm4 : ((a-z)*R⁻¹)*(1/6:ℝ) ∈ scalarCoefficientClosure S 4 :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mul_mem_mul hm3 h63))
  have hh4 := scalarCoefficientClosure_mono (show 0 ≤ 4 by omega) S hhalf
  have hs5 : ((a-z)*R⁻¹)*(1/6:ℝ)+1/2 ∈ scalarCoefficientClosure S 5 :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.add_mem_add hm4 hh4))
  convert hs5 using 1
  field_simp
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarRationalProjection
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_reciprocal_integer_projection {δ K : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hX : X.Nonempty)
    (hdoubling : ((scalarCells δ (X+X)).card:ℝ) ≤ K*(scalarCells δ X).card)
    (m : ℕ) (hm : 0 < m) :
    ((scalarCells δ (X+X.image (fun x => (m:ℝ)⁻¹*x))).card:ℝ) ≤
      5*(m+3:ℝ)*(2*K)^(m+1)*(scalarCells δ X).card := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hsub : X+X.image (fun x => (m:ℝ)⁻¹*x) ⊆
      ((m+1) • X).image (fun x => (m:ℝ)⁻¹*x) := by
    intro z hz
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have hxsum : (m:ℝ)*x ∈ m • X := by
      simpa only [nsmul_eq_mul] using (Finset.nsmul_mem_nsmul (n := m) hx)
    refine Finset.mem_image.mpr ⟨(m:ℝ)*x+y,?_,?_⟩
    · rw [succ_nsmul]
      exact Finset.add_mem_add hxsum hy
    · rw [mul_add,← mul_assoc,inv_mul_cancel₀ hmR.ne',one_mul]
  have hsmall : |(m:ℝ)⁻¹| ≤ (1:ℝ) := by
    rw [abs_of_pos (inv_pos.mpr hmR)]
    exact (inv_le_one₀ hmR).2 (by exact_mod_cast hm)
  have hd := scalar_dilation_cells (c := (m:ℝ)⁻¹) hδ ((m+1) • X) 1 (by simpa only [Nat.cast_one] using hsmall)
  have hp := scalar_pluennecke δ X X hX hdoubling (m+1) 0
  simp only [zero_nsmul,sub_zero,add_zero,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at hp
  have hs : ((scalarCells δ (X+X.image (fun x => (m:ℝ)⁻¹*x))).card:ℝ) ≤
      5*((scalarCells δ ((m+1) • X)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.image_subset_image hsub)).trans hd
  calc
    _ ≤ 5*((scalarCells δ ((m+1) • X)).card:ℝ) := hs
    _ ≤ 5*((m+1+2:ℝ)*(2*K)^(m+1)*(scalarCells δ X).card) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNormalizedProjection
section
namespace OAI
namespace Falconer
open scoped Pointwise
public def scalarNormalizedBaseBudget (M : ℕ) (K : ℝ) : ℝ :=
  1+K+45*(2*K)^7+(2*(M:ℝ)+3)*scalarCoefficientBudget 1 K 3
public def scalarNormalizedProjectionBudget (M : ℕ) (K : ℝ) : ℝ :=
  scalarCoefficientBudget (M+2) (scalarNormalizedBaseBudget M K) 5
 theorem scalar_normalized_projection_bound {δ K z R : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (X E : Finset ℝ) (hX : X.Nonempty) (hz : z ∈ E)
    (hE : ∀ a ∈ E, |a| ≤ 1)
    (hcandidate : (z,R) ∈ scalarBallCandidates δ E) (hRδ : δ < R)
    (M : ℕ) (hM : |R⁻¹| ≤ M)
    (hdoubling : ((scalarCells δ (X+X)).card:ℝ) ≤ K*(scalarCells δ X).card)
    (hproj : ∀ a ∈ E, ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) ≤
      K*(scalarCells δ X).card) :
    ∀ t ∈ scalarZoom (z-3*R) (6*R) (E.filter fun x => |x-z| ≤ R),
      ((scalarCells δ (X+X.image (fun x => t*x))).card:ℝ) ≤
        scalarNormalizedProjectionBudget M K*(scalarCells δ X).card := by
  have hK0 : 0 ≤ K := by linarith
  let S0 := E ∪ {1}
  have hS0 : ∀ a ∈ S0, |a| ≤ (1:ℝ) := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hE a ha
    · have ha1 : a = 1 := Finset.mem_singleton.mp ha
      simp [ha1]
  have hproj0 : ∀ a ∈ S0, ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) ≤
      K*(scalarCells δ X).card := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hproj a ha
    · have he : a = 1 := Finset.mem_singleton.mp ha
      subst a
      simpa using hdoubling
  have hRmem := scalar_density_radius_mem E hcandidate hRδ
  have hRproj := scalar_closure_projections hδ hK X S0 hX 1 (by simpa only [Nat.cast_one] using hS0) hdoubling hproj0 3 R hRmem
  have hinv0 : ((scalarCells δ (X+X.image (fun x => R⁻¹*x))).card:ℝ) ≤
      (2*(M:ℝ)+3)*((scalarCells δ (X+X.image (fun x => R*x))).card:ℝ) := by
    exact_mod_cast scalar_inverse_coefficient_cells hδ (hδ.trans hRδ).ne' X M hM
  have hinv := hinv0.trans (mul_le_mul_of_nonneg_left hRproj (by positivity))
  have hhalf0 : ((scalarCells δ (X+X.image (fun x => (1/2:ℝ)*x))).card:ℝ) ≤
      25*(2*K)^3*(scalarCells δ X).card := by
    convert scalar_reciprocal_integer_projection hδ X hX hdoubling 2 (by omega) using 1 <;> norm_num
  have hhalf : ((scalarCells δ (X+X.image (fun x => (1/2:ℝ)*x))).card:ℝ) ≤
      45*(2*K)^7*(scalarCells δ X).card := by
    have hp := pow_le_pow_right₀ (show 1 ≤ 2*K by linarith) (show 3 ≤ (7:ℕ) by omega)
    apply hhalf0.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith [pow_nonneg (show 0 ≤ 2*K by positivity) 3]
  have hsix : ((scalarCells δ (X+X.image (fun x => (1/6:ℝ)*x))).card:ℝ) ≤
      45*(2*K)^7*(scalarCells δ X).card := by
    convert scalar_reciprocal_integer_projection hδ X hX hdoubling 6 (by omega) using 1 <;> norm_num
  let L := scalarNormalizedBaseBudget M K
  have hH : 0 ≤ scalarCoefficientBudget 1 K 3 :=
    (by norm_num : (0:ℝ) ≤ 1).trans (scalarCoefficientBudget_one_le 1 hK 3)
  have hrat0 : 0 ≤ 45*(2*K)^7 := by positivity
  have hinvnonneg : 0 ≤ (2*(M:ℝ)+3)*scalarCoefficientBudget 1 K 3 := by positivity
  have hL1 : 1 ≤ L := by dsimp [L,scalarNormalizedBaseBudget]; linarith
  have hLK : K ≤ L := by dsimp [L,scalarNormalizedBaseBudget]; linarith
  have hLrat : 45*(2*K)^7 ≤ L := by dsimp [L,scalarNormalizedBaseBudget]; linarith
  have hLinv : (2*(M:ℝ)+3)*scalarCoefficientBudget 1 K 3 ≤ L := by
    dsimp [L,scalarNormalizedBaseBudget]
    linarith
  let S := E ∪ {1,1/2,1/6,R⁻¹}
  have hS : ∀ a ∈ S, |a| ≤ (M+2:ℕ) := by
    intro a ha
    simp only [S,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with ha | rfl | rfl | rfl | rfl
    · exact (hE a ha).trans (by push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ))])
    · push_cast; norm_num; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ))]
    · push_cast; norm_num; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ))]
    · push_cast; norm_num; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ))]
    · exact hM.trans (by push_cast; linarith)
  have hprojS : ∀ a ∈ S, ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) ≤
      L*(scalarCells δ X).card := by
    intro a ha
    simp only [S,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with ha | rfl | rfl | rfl | rfl
    · exact (hproj a ha).trans (mul_le_mul_of_nonneg_right hLK (Nat.cast_nonneg _))
    · have hh : ((scalarCells δ (X+X.image (fun x => (1:ℝ)*x))).card:ℝ) ≤
          K*(scalarCells δ X).card := by simpa using hdoubling
      exact hh.trans (mul_le_mul_of_nonneg_right hLK (Nat.cast_nonneg _))
    · exact hhalf.trans (mul_le_mul_of_nonneg_right hLrat (Nat.cast_nonneg _))
    · exact hsix.trans (mul_le_mul_of_nonneg_right hLrat (Nat.cast_nonneg _))
    · exact hinv.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg (scalarCells δ X).card))
  have hD := hdoubling.trans (mul_le_mul_of_nonneg_right hLK (Nat.cast_nonneg _))
  intro t ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  have hamem : a ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mp ha).1
  have hzmem : z ∈ S := Finset.mem_union_left _ hz
  have hexpr := scalar_normalized_expression_mem (R := R) hamem hzmem
    (by simp [S]) (by simp [S]) (by simp [S])
  exact scalar_closure_projections hδ hL1 X S hX (M+2) hS hD hprojS 5 _ hexpr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientLogBudget
section
namespace OAI
namespace Falconer
 theorem scalar_coefficient_radius_bound (M n : ℕ) :
    (scalarCoefficientRadius M n:ℝ)+4 ≤ ((M:ℝ)+8)^(3^n) := by
  induction n with
  | zero => simp [scalarCoefficientRadius]; linarith
  | succ n ih =>
    let r : ℝ := scalarCoefficientRadius M n
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have hpoly : 2*r^2+4 ≤ (r+4)^3 := by nlinarith [pow_nonneg hr 3]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ r+4) ih 3
    calc
      _ = 2*r^2+4 := by simp only [scalarCoefficientRadius,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,r]
      _ ≤ (r+4)^3 := hpoly
      _ ≤ (((M:ℝ)+8)^(3^n))^3 := hh
      _ = _ := by rw [← pow_mul,pow_succ]
 theorem scalar_coefficient_radius_log (M n : ℕ) :
    Real.log ((scalarCoefficientRadius M n:ℝ)+4) ≤ (3:ℝ)^n*Real.log ((M:ℝ)+8) := by
  have hh := Real.log_le_log (by positivity : (0:ℝ) < (scalarCoefficientRadius M n:ℝ)+4)
    (scalar_coefficient_radius_bound M n)
  rw [Real.log_pow] at hh
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
 theorem scalar_coefficient_log_budget (n : ℕ) :
    ∃ c p : ℝ, 0 ≤ c ∧ 0 ≤ p ∧ ∀ M : ℕ, ∀ K : ℝ, 1 ≤ K →
      Real.log (scalarCoefficientBudget M K n) ≤
        c+p*Real.log ((M:ℝ)+8)+(8:ℝ)^n*Real.log K := by
  induction n with
  | zero => exact ⟨0,0,le_rfl,le_rfl,fun M K _ => by simp [scalarCoefficientBudget]⟩
  | succ n ih =>
    obtain ⟨c,p,hc,hp,ih⟩ := ih
    refine ⟨Real.log 32768+8*c,(3:ℝ)^n+8*p,by positivity,by positivity,?_⟩
    intro M K hK
    have hKB : 0 < scalarCoefficientBudget M K n :=
      lt_of_lt_of_le (by norm_num) (scalarCoefficientBudget_one_le M hK n)
    have hr := scalar_coefficient_radius_log M n
    have hb := ih M K hK
    change Real.log (32768*((scalarCoefficientRadius M n:ℝ)+4)*
      (scalarCoefficientBudget M K n)^8) ≤ _
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,pow_succ]
    norm_num only [Nat.cast_ofNat]
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNormalizedLogBudget
section
namespace OAI
namespace Falconer
public def scalarNormalizedBaseConstant : ℝ := 5762+2*scalarCoefficientBudget 1 1 3
 theorem scalar_normalized_base_bound (M : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    scalarNormalizedBaseBudget M K ≤ scalarNormalizedBaseConstant*((M:ℝ)+8)*K^512 := by
  have hH : 0 ≤ scalarCoefficientBudget 1 1 3 :=
    (by norm_num : (0:ℝ) ≤ 1).trans (scalarCoefficientBudget_one_le 1 (by norm_num) 3)
  have hK0 : 0 ≤ K := by linarith
  have hp1 : 1 ≤ K^512 := one_le_pow₀ hK
  have hp2 : K ≤ K^512 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ (512:ℕ) by omega)
  have hp7 : K^7 ≤ K^512 := pow_le_pow_right₀ hK (by omega)
  have hfactor : scalarCoefficientBudget 1 K 3 = scalarCoefficientBudget 1 1 3*K^512 := by
    simpa using scalarCoefficientBudget_factor 1 K 3
  have hh : scalarNormalizedBaseBudget M K ≤
      (5762+(2*(M:ℝ)+3)*scalarCoefficientBudget 1 1 3)*K^512 := by
    unfold scalarNormalizedBaseBudget
    rw [hfactor,mul_pow]
    norm_num only [show (2:ℝ)^7 = 128 by norm_num]
    nlinarith
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hK0 _)
  unfold scalarNormalizedBaseConstant
  nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ))]
 theorem scalar_normalized_base_one_le (M : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ scalarNormalizedBaseBudget M K := by
  have hK0 : 0 ≤ K := by linarith
  have hH : 0 ≤ scalarCoefficientBudget 1 K 3 :=
    (by norm_num : (0:ℝ) ≤ 1).trans (scalarCoefficientBudget_one_le 1 hK 3)
  have hp : 0 ≤ 45*(2*K)^7 := by positivity
  have hm : 0 ≤ (2*(M:ℝ)+3)*scalarCoefficientBudget 1 K 3 := by positivity
  unfold scalarNormalizedBaseBudget
  linarith
 theorem scalar_normalized_log_budget :
    ∃ c p q : ℝ, 0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ q ∧ ∀ M : ℕ, ∀ K : ℝ, 1 ≤ K →
      Real.log (scalarNormalizedProjectionBudget M K) ≤
        c+p*Real.log ((M:ℝ)+10)+q*Real.log K := by
  obtain ⟨c,p,hc,hp,hbudget⟩ := scalar_coefficient_log_budget 5
  have hC : 1 ≤ scalarNormalizedBaseConstant := by
    have hh := scalarCoefficientBudget_one_le 1 (K := (1:ℝ)) (by norm_num) 3
    unfold scalarNormalizedBaseConstant
    linarith
  have hClog : 0 ≤ Real.log scalarNormalizedBaseConstant := Real.log_nonneg hC
  refine ⟨c+32768*Real.log scalarNormalizedBaseConstant,p+32768,16777216,
    by positivity,by positivity,by norm_num,?_⟩
  intro M K hK
  have hb := hbudget (M+2) (scalarNormalizedBaseBudget M K)
    (scalar_normalized_base_one_le M hK)
  have hl := Real.log_le_log (lt_of_lt_of_le (by norm_num) (scalar_normalized_base_one_le M hK))
    (scalar_normalized_base_bound M hK)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hl
  have hm := Real.log_le_log (by positivity : (0:ℝ) < (M:ℝ)+8)
    (show (M:ℝ)+8 ≤ (M:ℝ)+10 by linarith)
  have hpm := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 32768 by norm_num)
  change Real.log (scalarCoefficientBudget (M+2) (scalarNormalizedBaseBudget M K) 5) ≤ _
  push_cast at hb
  rw [show (M:ℝ)+2+8 = (M:ℝ)+10 by ring] at hb
  norm_num only [Nat.cast_ofNat,show (8:ℝ)^5 = 32768 by norm_num] at hb hl
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarDensityInverse
section
namespace OAI
namespace Falconer
 theorem scalar_density_inverse_bound {R κ K : ℝ} (hR : 0 < R) (hκ : 0 < κ)
    (hK : 0 < K) (hbound : 1 ≤ (2:ℝ)^κ*K*R^κ) :
    R⁻¹ ≤ 2*K^(1/κ) := by
  have hpow : (R⁻¹)^κ ≤ (2:ℝ)^κ*K := by
    rw [Real.inv_rpow hR.le,inv_eq_one_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hR κ)).2 (by nlinarith)
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (R⁻¹)^κ) hpow
    (by positivity : 0 ≤ 1/κ)
  have hl : ((R⁻¹)^κ)^(1/κ) = R⁻¹ := by
    rw [← Real.rpow_mul (by positivity),mul_one_div_cancel hκ.ne',Real.rpow_one]
  have hr : ((2:ℝ)^κ*K)^(1/κ) = 2*K^(1/κ) := by
    rw [Real.mul_rpow (by positivity) hK.le,← Real.rpow_mul (by positivity),
      mul_one_div_cancel hκ.ne',Real.rpow_one]
  simpa only [hl,hr] using hh
 theorem scalar_density_radius_strict {δ κ K R : ℝ}
    (hδR : δ ≤ R) (hbound : 1 ≤ (2:ℝ)^κ*K*R^κ)
    (hsmall : (2:ℝ)^κ*K*δ^κ < 1) : δ < R := by
  apply lt_of_le_of_ne hδR
  intro he
  rw [he] at hsmall
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNormalizationCost
section
namespace OAI
namespace Falconer
public noncomputable def scalarNormalizationRadius (κ K : ℝ) : ℕ := ⌈2*K^(1/κ)⌉₊
 theorem scalar_normalization_radius_log {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    Real.log ((scalarNormalizationRadius κ K:ℝ)+10) ≤
      Real.log 13+(1/κ)*Real.log K := by
  have hpow : 1 ≤ K^(1/κ) := Real.one_le_rpow hK (by positivity)
  have hc := (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2*K^(1/κ))).le
  have hbound : (scalarNormalizationRadius κ K:ℝ)+10 ≤ 13*K^(1/κ) := by
    change (⌈2*K^(1/κ)⌉₊:ℝ)+10 ≤ _
    linarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (scalarNormalizationRadius κ K:ℝ)+10) hbound
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by linarith : 0 < K)] at hl
  exact hl
 theorem scalar_normalization_cost {κ : ℝ} (hκ : 0 < κ) :
    ∃ c p q : ℝ, 0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ q ∧ ∀ Kcoef Kproj : ℝ,
      1 ≤ Kcoef → 1 ≤ Kproj →
      Real.log (scalarNormalizedProjectionBudget (scalarNormalizationRadius κ Kcoef) Kproj) ≤
        c+p*Real.log Kcoef+q*Real.log Kproj := by
  obtain ⟨c,p,q,hc,hp,hq,hbound⟩ := scalar_normalized_log_budget
  refine ⟨c+p*Real.log 13,p/κ,q,by positivity,by positivity,hq,?_⟩
  intro Kcoef Kproj hKcoef hKproj
  have hh := hbound (scalarNormalizationRadius κ Kcoef) Kproj hKproj
  have hr := mul_le_mul_of_nonneg_left (scalar_normalization_radius_log hκ hKcoef) hp
  calc
    _ ≤ c+p*(Real.log 13+(1/κ)*Real.log Kcoef)+q*Real.log Kproj := by linarith
    _ = _ := by ring
 theorem scalar_density_inverse_radius {κ K R : ℝ} (hκ : 0 < κ) (hK : 0 < K)
    (hR : 0 < R) (hbound : 1 ≤ (2:ℝ)^κ*K*R^κ) :
    |R⁻¹| ≤ scalarNormalizationRadius κ K := by
  rw [abs_of_pos (inv_pos.mpr hR)]
  exact (scalar_density_inverse_bound hR hκ hK hbound).trans (Nat.le_ceil _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarWeakScaleParameters
section
namespace OAI
namespace Falconer
 theorem scalar_weak_scale_parameters {κ η c p q : ℝ} (hκ : 0 < κ) (hη : 0 < η)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (B copies : ℕ) (hB : 0 < B) :
    ∃ ε : ℝ, ∃ M0 : ℕ, 0 < ε ∧ 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      let x := (B:ℝ)*(M:ℝ)*Real.log 2
      ε*x ≤ κ^2*x/160 ∧
      Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log 2+(copies:ℝ)*ε*x ≤ κ*x/4 ∧
      (2*ε-κ)*x ≤ 0 ∧ κ*Real.log 2+(ε-κ)*x < 0 ∧
      c+(p+q)*ε*x ≤ η*(M:ℝ)*Real.log 2 := by
  have hBR : (0:ℝ) < (B:ℝ) := by exact_mod_cast hB
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε := min (κ^2/320) (min (κ/(8*((copies:ℝ)+1)))
    (min (κ/4) (η/(4*(B:ℝ)*(p+q+1)))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε ≤ κ^2/320 := min_le_left _ _
  have he2 : ε ≤ κ/(8*((copies:ℝ)+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : ε ≤ κ/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he4 : ε ≤ η/(4*(B:ℝ)*(p+q+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hecopies : (copies:ℝ)*ε ≤ κ/8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*((copies:ℝ)+1))).1 he2
    nlinarith
  have hecost : (p+q)*ε*(B:ℝ) ≤ η/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*(B:ℝ)*(p+q+1))).1 he4
    have hn : 0 ≤ ε*(B:ℝ) := by positivity
    nlinarith
  let d := Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log 2
  obtain ⟨M0,hM0⟩ := exists_nat_gt (max 3
    (max (2*c/(η*Real.log 2)) (8*d/(κ*(B:ℝ)*Real.log 2))))
  have hM03 : 3 ≤ M0 := by
    exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hM0))
  have hc0 : 2*c ≤ η*(M0:ℝ)*Real.log 2 := by
    have hh := (div_lt_iff₀ (mul_pos hη hl)).1
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hM0))
    nlinarith
  have hd0 : 8*d ≤ κ*(B:ℝ)*(M0:ℝ)*Real.log 2 := by
    have hh := (div_lt_iff₀ (mul_pos (mul_pos hκ hBR) hl)).1
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hM0))
    nlinarith
  refine ⟨ε,M0,hε,by omega,?_⟩
  intro M hM
  dsimp only
  have hMR : (M0:ℝ) ≤ M := by exact_mod_cast hM
  have hM3 : (3:ℝ) ≤ M := by exact_mod_cast (hM03.trans hM)
  have hx : 0 ≤ (B:ℝ)*(M:ℝ)*Real.log 2 := by positivity
  have hcM : 2*c ≤ η*(M:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hMR (mul_nonneg hη.le hl.le)
    nlinarith
  have hdM : 8*d ≤ κ*(B:ℝ)*(M:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hMR (mul_nonneg (mul_nonneg hκ.le hBR.le) hl.le)
    nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right he1 hx
    nlinarith [sq_nonneg κ]
  · have hh := mul_le_mul_of_nonneg_right hecopies hx
    dsimp [d] at hdM
    nlinarith
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
  · have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
    have hBM : (3:ℝ) ≤ (B:ℝ)*(M:ℝ) := by nlinarith
    have hlo := mul_le_mul_of_nonneg_right hBM (mul_nonneg hκ.le hl.le)
    have hhi := mul_le_mul_of_nonneg_right he3 hx
    nlinarith
  · have hh := mul_le_mul_of_nonneg_right hecost
      (show 0 ≤ (M:ℝ)*Real.log 2 by positivity)
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarTreeUniformization
section
namespace OAI
namespace Falconer.Regularization
open scoped Classical
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarInitialRegularization
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_initial_regularization {N : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (B : ℕ) :
    ∃ Q : Finset (CellPath 1), ∃ k n : ℕ → ℕ,
      Q.Nonempty ∧ Q ⊆ L ∧ L.card ≤ (2050*(B+1)^2)^(N/B+1)*Q.card ∧
      ∀ i < N/B+1, ScalarBranchingLevel Q (blockDepth N B (i+1)) (blockDepth N B i) (k i) (n i) := by
  classical
  let D := 2050*(B+1)^2
  have hbuild : ∀ i ≤ N/B+1, ∃ Q : Finset (CellPath 1), ∃ m : ℕ, ∃ k n : ℕ → ℕ,
      Q.Nonempty ∧ Q ⊆ L ∧ L.card ≤ D^i*Q.card ∧
      (∀ p ∈ Q.image (List.take (blockDepth N B i)),
        (prefixFiber Q (blockDepth N B i) p).card = m) ∧
      ∀ j < i, ScalarBranchingLevel Q (blockDepth N B (j+1)) (blockDepth N B j) (k j) (n j) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨L,1,fun _ => 0,fun _ => 0,hne,Finset.Subset.refl _,by simp,?_,by simp⟩
      intro p hp
      simp only [blockDepth,Nat.zero_mul,Nat.sub_zero] at hp ⊢
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have hlen := (mem_cubePaths 1 N q).mp (hL hq)
      have he : q.take N = q := by rw [← hlen,List.take_length]
      change (prefixFiber L N (q.take N)).card = 1
      rw [he,prefixFiber_leaf hL hq]
      simp
    | succ i ih =>
      obtain ⟨Q,m,k,n,hQne,hQL,hsize,hm,hlevels⟩ := ih (by omega)
      have hab := blockDepth_antitone N B (Nat.le_succ i)
      have hb : blockDepth N B i ≤ N := Nat.sub_le _ _
      obtain ⟨K,k0,n0,hRne,hRQ,hQR,hlevel,hm'⟩ :=
        scalar_block_pruning_level Q (hQL.trans hL) hQne hab hb m hm
      let R := scalarPruneLeaves Q (blockDepth N B (i+1)) (blockDepth N B i) K
      have hloc : 2050*(blockDepth N B i-blockDepth N B (i+1)+1)^2 ≤ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (blockDepth_gap N B i) 1) 2)
      refine ⟨R,2^k0*m,Function.update k i k0,Function.update n i n0,hRne,hRQ.trans hQL,?_,hm',?_⟩
      · calc
          L.card ≤ D^i*Q.card := hsize
          _ ≤ D^i*((2050*(blockDepth N B i-blockDepth N B (i+1)+1)^2)*R.card) :=
            Nat.mul_le_mul_left _ hQR
          _ ≤ D^i*(D*R.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hloc)
          _ = D^(i+1)*R.card := by rw [pow_succ]; ring
      · intro j hj
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hlevel
        · have hji' : j < i := by omega
          have hdepth : blockDepth N B i ≤ blockDepth N B (j+1) :=
            blockDepth_antitone N B (by omega)
          have hh := (hlevels j hji').prune hab hdepth K
          simpa only [Function.update_of_ne hji] using hh
  obtain ⟨Q,_,k,n,hQne,hQL,hcard,_,hlevels⟩ := hbuild (N/B+1) le_rfl
  exact ⟨Q,k,n,hQne,hQL,hcard,hlevels⟩
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarForwardRegularization
section
namespace OAI
namespace Falconer.Regularization
 theorem blockDepth_product (B M i : ℕ) (hi : i ≤ M) :
    blockDepth (B*M) B (M-i) = B*i := by
  unfold blockDepth
  rw [Nat.mul_comm (M-i) B,← Nat.mul_sub_left_distrib,Nat.sub_sub_self hi]
 theorem scalar_forward_regularization {B M : ℕ} (hB : 0 < B)
    (L : Finset (CellPath 1)) (hL : L ⊆ cubePaths 1 (B*M)) (hne : L.Nonempty) :
    ∃ Q : Finset (CellPath 1), ∃ k n : ℕ → ℕ,
      Q.Nonempty ∧ Q ⊆ L ∧ L.card ≤ (2050*(B+1)^2)^(M+1)*Q.card ∧
      ∀ i < M, ScalarBranchingLevel Q (B*i) (B*(i+1)) (k i) (n i) := by
  obtain ⟨Q,k,n,hQne,hQL,hsize,hlevels⟩ := scalar_initial_regularization L hL hne B
  have hdiv : B*M/B = M := by rw [Nat.mul_comm B M,Nat.mul_div_cancel _ hB]
  rw [hdiv] at hsize hlevels
  refine ⟨Q,fun i => k (M-i-1),fun i => n (M-i-1),hQne,hQL,hsize,?_⟩
  intro i hi
  have hj : M-i-1 < M+1 := by omega
  have hh := hlevels (M-i-1) hj
  have hleft : blockDepth (B*M) B (M-i-1+1) = B*i := by
    rw [show M-i-1+1 = M-i by omega]
    exact blockDepth_product B M i (by omega)
  have hright : blockDepth (B*M) B (M-i-1) = B*(i+1) := by
    rw [show M-i-1 = M-(i+1) by omega]
    exact blockDepth_product B M (i+1) (by omega)
  rwa [hleft,hright] at hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRegularizationBudget
section
namespace OAI
namespace Falconer
 theorem scalar_square_dominates_linear {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ n : ℕ, 5 ≤ n ∧ β+4*(n:ℝ) ≤ α*(n:ℝ)^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 5 ((β+4)/α))
  have hn5 : (5:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hmul : β+4 ≤ α*(n:ℝ) := by
    simpa only [mul_comm] using
      (le_of_lt ((div_lt_iff₀ hα).1 ((le_max_right _ _).trans_lt hn)))
  have hm := mul_le_mul_of_nonneg_right hmul hn0
  have hb := mul_le_mul_of_nonneg_left hn1 hβ
  refine ⟨n,by exact_mod_cast (show (5:ℝ) ≤ n by linarith),?_⟩
  nlinarith
 theorem scalar_regularization_log_bound (D n : ℕ) (hn : 1 ≤ n) :
    Real.log (2050*((D^2*n^2)+1)^2:ℝ) ≤
      Real.log 2050+2*Real.log ((D:ℝ)^2+1)+4*(n:ℝ) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hp : (D:ℝ)^2*(n:ℝ)^2+1 ≤ ((D:ℝ)^2+1)*(n:ℝ)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (D:ℝ)^2*(n:ℝ)^2+1) hp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  have hnlog := Real.log_le_sub_one_of_pos hn0
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num only [Nat.cast_ofNat] at hl ⊢
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarParameterChoice
section
namespace OAI
namespace Falconer
 theorem scalar_block_parameters {κ : ℝ} (hκ : 0 < κ) (K : ℝ) :
    ∃ P B C : ℕ, 18 ≤ P ∧ 7 ≤ C ∧ 2*C ≤ B ∧
      800*(P:ℝ) ≤ κ*(B:ℝ) ∧ 8*(C:ℝ) ≤ κ*(B:ℝ) ∧
      Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
        κ*(C:ℝ)*Real.log 2 ∧
      Real.log (2050*(B+1)^2:ℝ) ≤ κ*(P:ℝ)*Real.log 2/200 := by
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  let A := Real.log (64*K)+κ*Real.log (5/4:ℝ)
  obtain ⟨D,hD⟩ := exists_nat_gt (max 7 ((|A|+4001*l)/(κ*l)))
  have hD7 : 7 ≤ D := by
    exact_mod_cast (show (7:ℝ) ≤ D from le_of_lt ((le_max_left _ _).trans_lt hD))
  have hDscalar : |A|+4001*l ≤ κ*(D:ℝ)*l := by
    have hh := (div_lt_iff₀ (mul_pos hκ hl)).1 ((le_max_right _ _).trans_lt hD)
    nlinarith
  have hkD : 4001 ≤ κ*(D:ℝ) := by nlinarith [abs_nonneg A]
  let β := Real.log 2050+2*Real.log ((D:ℝ)^2+1)
  have hβ : 0 ≤ β := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg (D:ℝ)])))
  obtain ⟨n,hn5,hn⟩ := scalar_square_dominates_linear
    (show 0 < κ*l/200 by positivity) hβ
  let P := n^2
  let C := D*P
  let B := D^2*P
  have hP18 : 18 ≤ P := by dsimp [P]; nlinarith
  have hP1 : (1:ℝ) ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hP0 : (0:ℝ) ≤ (P:ℝ) := Nat.cast_nonneg _
  have hD1 : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hC7 : 7 ≤ C := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ P by omega)
    dsimp [C]
    omega
  have h2CB : 2*C ≤ B := by
    have hh : 2*D ≤ D^2 := by nlinarith
    have hm := Nat.mul_le_mul_right P hh
    dsimp [C,B]
    nlinarith
  refine ⟨P,B,C,hP18,hC7,h2CB,?_,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right hkD (Nat.cast_nonneg D)
    have hd2 : 800 ≤ κ*(D:ℝ)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hd2 hP0
    dsimp [B]
    push_cast
    nlinarith
  · have hh : 8 ≤ κ*(D:ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg D) hP0)
    dsimp [C,B]
    push_cast
    nlinarith
  · have hm := mul_le_mul_of_nonneg_right hDscalar hP0
    have ha := mul_le_mul_of_nonneg_left hP1 (abs_nonneg A)
    dsimp [C]
    push_cast
    change A+4000*(P:ℝ)*l ≤ κ*((D:ℝ)*(P:ℝ))*l
    nlinarith [le_abs_self A]
  · have hr := scalar_regularization_log_bound D n (by omega)
    dsimp [B,P]
    push_cast
    change Real.log (2050*((D:ℝ)^2*(n:ℝ)^2+1)^2) ≤ κ*(n:ℝ)^2*l/200
    calc
      _ ≤ Real.log 2050+2*Real.log ((D:ℝ)^2+1)+4*(n:ℝ) := hr
      _ ≤ (κ*l/200)*(n:ℝ)^2 := hn
      _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarLossAbsorption
section
namespace OAI
namespace Falconer
 theorem scalar_regularization_loss {B P M : ℕ} {κ : ℝ} (hM : 0 < M) (hκ : 0 ≤ κ)
    (hR : Real.log (2050*(B+1)^2:ℝ) ≤ κ*(P:ℝ)*Real.log 2/200) :
    Real.log (((2050*(B+1)^2:ℝ)^(M+1))) ≤ κ*(P:ℝ)*(M:ℝ)*Real.log 2/100 := by
  rw [Real.log_pow]
  have hm : (M:ℝ)+1 ≤ 2*(M:ℝ) := by exact_mod_cast (show M+1 ≤ 2*M by omega)
  have ha : 0 ≤ κ*(P:ℝ)*Real.log 2/200 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (M+1))
  have h2 := mul_le_mul_of_nonneg_right hm ha
  push_cast at h1 ⊢
  nlinarith
 theorem scalar_regularization_scale_budget {B P M : ℕ} {κ K : ℝ}
    (hM : 0 < M) (hκ : 0 < κ) (hK : 0 < K)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (hR : Real.log (2050*(B+1)^2:ℝ) ≤ κ*(P:ℝ)*Real.log 2/200)
    (hscale : 40*Real.log K ≤ (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2) :
    20*Real.log (K*(2050*(B+1)^2:ℝ)^(M+1)) ≤
      (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2 := by
  have hloss := scalar_regularization_loss hM hκ.le hR
  have hc : (P:ℝ)/5 ≤ (κ*(B:ℝ)-2*(P:ℝ))/2 := by
    have hp : 0 ≤ (P:ℝ) := Nat.cast_nonneg _
    linarith
  have hh := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ κ*(M:ℝ)*Real.log 2 by positivity)
  rw [Real.log_mul hK.ne' (by positivity)]
  nlinarith
 theorem scalar_regularization_gain {B P M : ℕ} {κ : ℝ} (hM : 0 < M) (hκ : 0 ≤ κ)
    (hR : Real.log (2050*(B+1)^2:ℝ) ≤ κ*(P:ℝ)*Real.log 2/200) :
    Real.exp ((κ/25)*(P:ℝ)*(M:ℝ)*Real.log 2)*(2050*(B+1)^2:ℝ)^(M+1) ≤
      Real.exp ((κ/20)*(P:ℝ)*(M:ℝ)*Real.log 2) := by
  have hloss := scalar_regularization_loss hM hκ hR
  have hp : 0 < (2050*(B+1)^2:ℝ)^(M+1) := by positivity
  rw [← Real.exp_log hp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarInitialGrowth
section
namespace OAI
namespace Falconer
open scoped Pointwise
public def scalarBinaryCopies (B C : ℕ) : ℕ :=
  (2*scalarBinaryCopyBound B C+1)*scalarBinaryBranchCount B C
namespace Regularization
 theorem scalar_initial_projection_growth {B C P M : ℕ} {K K0 κ : ℝ}
    (hC : 7 ≤ C) (hCB : 2*C ≤ B) (hP : 18 ≤ P) (hM : 0 < M)
    (L : Finset (CellPath 1)) (hL : L ⊆ cubePaths 1 (B*M)) (hne : L.Nonempty)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hK : 0 < K) (hK0 : 0 < K0)
    (hCbudget : Real.log (64*K)+κ*Real.log (5/4:ℝ)+4000*(P:ℝ)*Real.log 2 ≤
      κ*(C:ℝ)*Real.log 2)
    (hBbudget : 800*(P:ℝ) ≤ κ*(B:ℝ)) (hCmargin : 8*(C:ℝ) ≤ κ*(B:ℝ))
    (hloss : Real.log (2050*(B+1)^2:ℝ) ≤ κ*(P:ℝ)*Real.log 2/200)
    (hscale : 40*Real.log K0 ≤ (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2)
    (hsmall : Real.log ((scalarCells ((1/2:ℝ)^(B*M))
      (scalarBinaryCopies B C • L.image scalarPathCenter)).card:ℝ) ≤
        (1-3*κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
    (hpoint : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u t ≤
        K0*t^κ*((L.image scalarPathCenter).card:ℝ))
    (A : Finset ℝ) (hA : A.Nonempty) (hAb : ∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1)
    (hball : ∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
      scalarBallMass A u t ≤ K*t^κ*(A.card:ℝ)) :
    ∃ t ∈ A, Real.exp ((κ/25)*(P:ℝ)*(M:ℝ)*Real.log 2)*(L.card:ℝ) <
      ((scalarCells ((1/2:ℝ)^(B*M)) ((L.image scalarPathCenter)+
        (L.image scalarPathCenter).image (fun x => t*x))).card:ℝ) := by
  have hBpos : 0 < B := by omega
  obtain ⟨Q,k,n,hQne,hQL,hsize,hlevels⟩ := scalar_forward_regularization hBpos L hL hne
  have hsizeR : (L.card:ℝ) ≤ (2050*(B+1)^2:ℝ)^(M+1)*(Q.card:ℝ) := by
    exact_mod_cast hsize
  have hpointQ := scalar_pruned_ball_bound hL hQL hK0.le hsizeR hpoint
  have hscaleQ := scalar_regularization_scale_budget hM hκ hK0 hBbudget hloss hscale
  have hJ : 0 < scalarBinaryBranchCount B C := by
    unfold scalarBinaryBranchCount
    positivity
  obtain ⟨t,ht,hgain⟩ := scalar_projection_growth_of_sumset (by omega) (by omega) hP hM
    hBpos Q (hQL.trans hL) hQne k n hlevels (le_refl (18*(2:ℝ)^C)) hJ
    (scalar_binary_parameter_contract hC hCB)
    (scalar_binary_parameter_copy_bound B C).le (le_refl (scalarBinaryCopies B C))
    (L.image scalarPathCenter) (Finset.image_subset_image (f := scalarPathCenter) hQL) hκ hκ1
    (scalar_binary_parameter_log hCB hCmargin) hsmall hK (by positivity)
    hCbudget hBbudget hscaleQ hpointQ A hA hAb hball
  refine ⟨t,ht,?_⟩
  calc
    _ ≤ Real.exp ((κ/25)*(P:ℝ)*(M:ℝ)*Real.log 2)*
        ((2050*(B+1)^2:ℝ)^(M+1)*(Q.card:ℝ)) :=
      mul_le_mul_of_nonneg_left hsizeR (Real.exp_pos _).le
    _ = (Real.exp ((κ/25)*(P:ℝ)*(M:ℝ)*Real.log 2)*
        (2050*(B+1)^2:ℝ)^(M+1))*(Q.card:ℝ) := by ring
    _ ≤ Real.exp ((κ/20)*(P:ℝ)*(M:ℝ)*Real.log 2)*(Q.card:ℝ) :=
      mul_le_mul_of_nonneg_right (scalar_regularization_gain hM hκ.le hloss) (Nat.cast_nonneg _)
    _ < _ := hgain
    _ ≤ _ := by
      exact_mod_cast scalar_projection_cover_mono
        (Finset.image_subset_image (f := scalarPathCenter) hQL) ((1/2:ℝ)^(B*M)) t
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSumsetLogBound
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_sumset_log_bound {δ K : ℝ} (_hδ : 0 < δ) (hK : 0 < K)
    (A : Finset ℝ) (hA : A.Nonempty)
    (hsmall : ((scalarCells δ (A+A)).card:ℝ) ≤ K*(scalarCells δ A).card)
    (copies : ℕ) :
    Real.log ((scalarCells δ (copies • A)).card:ℝ) ≤
      Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log (2*K)+Real.log (A.card:ℝ) := by
  have hp := scalar_pluennecke δ A A hA hsmall copies 0
  simp only [zero_nsmul,sub_zero,add_zero,Nat.cast_zero] at hp
  have hcard : ((scalarCells δ A).card:ℝ) ≤ (A.card:ℝ) := by
    exact_mod_cast Finset.card_image_le (s := A)
  have hu := hp.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  have hs : (scalarCells δ (copies • A)).Nonempty := (hA.nsmul).image _
  have hpos : (0:ℝ) < ((scalarCells δ (copies • A)).card:ℝ) := by exact_mod_cast hs.card_pos
  have hAc : (0:ℝ) < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hl := Real.log_le_log hpos hu
  rw [Real.log_mul (by positivity) hAc.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hl
  exact hl
 theorem scalar_weak_prefix_budget {B P M : ℕ} {κ K0 : ℝ} (hκ : 0 ≤ κ)
    (hB : 800*(P:ℝ) ≤ κ*(B:ℝ))
    (hweak : Real.log K0 ≤ κ^2*(B:ℝ)*(M:ℝ)*Real.log 2/160) :
    40*Real.log K0 ≤ (κ*(B:ℝ)-2*(P:ℝ))*κ*(M:ℝ)*Real.log 2 := by
  have hp : (0:ℝ) ≤ (P:ℝ) := Nat.cast_nonneg _
  have hc : κ*(B:ℝ)/4 ≤ κ*(B:ℝ)-2*(P:ℝ) := by linarith
  have hh := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ κ*(M:ℝ)*Real.log 2 by positivity)
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.ScalarWeakBlockProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_weak_block_projection {κ K : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hK : 0 < K) :
    ∃ B copies : ℕ, ∃ η : ℝ, 0 < B ∧ 0 < copies ∧ 0 < η ∧
      ∀ M : ℕ, 0 < M → ∀ K0 Kadd : ℝ, 0 < K0 → 0 < Kadd →
      Real.log K0 ≤ κ^2*(B:ℝ)*(M:ℝ)*Real.log 2/160 →
      Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log (2*Kadd) ≤
        (κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2 →
      ∀ L : Finset (CellPath 1), L ⊆ cubePaths 1 (B*M) → L.Nonempty →
      Real.log (L.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2 →
      ((scalarCells ((1/2:ℝ)^(B*M))
        (L.image scalarPathCenter+L.image scalarPathCenter)).card:ℝ) ≤
        Kadd*(scalarCells ((1/2:ℝ)^(B*M)) (L.image scalarPathCenter)).card →
      (∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
        scalarBallMass (L.image scalarPathCenter) u t ≤
          K0*t^κ*((L.image scalarPathCenter).card:ℝ)) →
      ∀ A : Finset ℝ, A.Nonempty → (∀ t ∈ A, 1/3 ≤ t ∧ t ≤ 1) →
      (∀ u t : ℝ, (1/2:ℝ)^(B*M) ≤ t → t ≤ 1 →
        scalarBallMass A u t ≤ K*t^κ*(A.card:ℝ)) →
      ∃ t ∈ A, Real.exp (η*(M:ℝ)*Real.log 2)*(L.card:ℝ) <
        ((scalarCells ((1/2:ℝ)^(B*M)) ((L.image scalarPathCenter)+
          (L.image scalarPathCenter).image (fun x => t*x))).card:ℝ) := by
  obtain ⟨P,B,C,hP,hC,hCB,hB,hmargin,hbudget,hloss⟩ := scalar_block_parameters hκ K
  refine ⟨B,scalarBinaryCopies B C,κ*(P:ℝ)/25,by omega,?_,by positivity,?_⟩
  · unfold scalarBinaryCopies scalarBinaryBranchCount
    positivity
  intro M hM K0 Kadd hK0 hKadd hweak hcost L hL hne hsize hadd hpoint A hA hAb hball
  have hscale := scalar_weak_prefix_budget hκ.le hB hweak
  have hsum := scalar_sumset_log_bound (by positivity) hKadd
    (L.image scalarPathCenter) (hne.image _) hadd (scalarBinaryCopies B C)
  rw [scalar_leaf_center_card L hL] at hsum
  have hsmall : Real.log ((scalarCells ((1/2:ℝ)^(B*M))
      (scalarBinaryCopies B C • L.image scalarPathCenter)).card:ℝ) ≤
      (1-3*κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2 := by nlinarith
  simpa only [div_mul_eq_mul_div,mul_assoc] using
    scalar_initial_projection_growth hC hCB hP hM L hL hne hκ hκ1 hK hK0
      hbudget hB hmargin hloss hscale hsmall hpoint A hA hAb hball
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDyadicPowers
section
namespace OAI
namespace Falconer
 theorem scalar_dyadic_power (N : ℕ) (κ : ℝ) :
    ((1/2:ℝ)^N)^κ = Real.exp (-κ*(N:ℝ)*Real.log 2) := by
  have hh : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv]
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,hh]
  congr 1
  ring
 theorem scalar_exp_dyadic_product (N : ℕ) (a κ : ℝ) :
    Real.exp (a*(N:ℝ)*Real.log 2)*((1/2:ℝ)^N)^κ =
      Real.exp ((a-κ)*(N:ℝ)*Real.log 2) := by
  rw [scalar_dyadic_power,← Real.exp_add]
  congr 1
  ring
namespace Regularization
 theorem scalar_leaf_cells_card {N : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) :
    (scalarCells ((1/2:ℝ)^N) (L.image scalarPathCenter)).card = L.card := by
  have hsep : ∀ x ∈ L.image scalarPathCenter, ∀ y ∈ L.image scalarPathCenter,
      x ≠ y → (1/2:ℝ)^N ≤ |x-y| := by
    intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact scalarPathCenter_separated ((mem_cubePaths 1 N p).mp (hL hp))
      ((mem_cubePaths 1 N q).mp (hL hq)) (fun h => hxy (congrArg scalarPathCenter h))
  exact (Finset.card_image_of_injOn (scalarCells_injective (by positivity) hsep)).trans
    (scalar_leaf_center_card L hL)
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPointPaths
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarUnitPoint (x : ℝ) : Space 1 := WithLp.toLp 2 (fun _ => x)
 theorem scalar_point_has_path (N : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    ∃ p ∈ cubePaths 1 N, scalarUnitPoint x ∈ ((⟨0,1⟩ : DyadicCube 1).descendant p).carrier := by
  apply (⟨0,1⟩ : DyadicCube 1).mem_descendant_at_depth N
  intro i
  simpa only [DyadicCube.carrier,scalarUnitPoint,PiLp.toLp_apply,PiLp.zero_apply,zero_add] using hx
public noncomputable def scalarPointPath (N : ℕ) (x : ℝ) : CellPath 1 :=
  if hx : 0 ≤ x ∧ x < 1 then Classical.choose (scalar_point_has_path N hx)
  else List.replicate N (fun _ => false)
 theorem scalarPointPath_mem (N : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    scalarPointPath N x ∈ cubePaths 1 N := by
  simp only [scalarPointPath,dif_pos hx]
  exact (Classical.choose_spec (scalar_point_has_path N hx)).1
 theorem scalarPointPath_contains (N : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    scalarUnitPoint x ∈ ((⟨0,1⟩ : DyadicCube 1).descendant (scalarPointPath N x)).carrier := by
  simp only [scalarPointPath,dif_pos hx]
  exact (Classical.choose_spec (scalar_point_has_path N hx)).2
 theorem scalar_point_path_error (N : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    |x-scalarPathCenter (scalarPointPath N x)| ≤ (1/2:ℝ)^N/2 := by
  have hp := (mem_cubePaths 1 N _).mp (scalarPointPath_mem N hx)
  have hm := scalarPointPath_contains N hx 0
  have hs : ((⟨0,1⟩ : DyadicCube 1).descendant (scalarPointPath N x)).side = (1/2:ℝ)^N := by
    rw [DyadicCube.descendant_side,hp]
    simp only [div_pow,one_pow]
  change _ ≤ x ∧ x < _ at hm
  change |x-(_+_/2)| ≤ _
  rw [hs]
  rw [hs] at hm
  rw [abs_le]
  constructor <;> linarith
 theorem scalar_point_path_same {N : ℕ} {x y : ℝ} (hx : 0 ≤ x ∧ x < 1)
    (hy : 0 ≤ y ∧ y < 1) (heq : scalarPointPath N x = scalarPointPath N y) :
    |x-y| < (1/2:ℝ)^N := by
  have hp := (mem_cubePaths 1 N _).mp (scalarPointPath_mem N hx)
  have hm := scalarPointPath_contains N hx 0
  have hn := scalarPointPath_contains N hy 0
  rw [← heq] at hn
  have hs : ((⟨0,1⟩ : DyadicCube 1).descendant (scalarPointPath N x)).side = (1/2:ℝ)^N := by
    rw [DyadicCube.descendant_side,hp]
    simp only [div_pow,one_pow]
  change _ ≤ x ∧ x < _ at hm
  change _ ≤ y ∧ y < _ at hn
  rw [hs] at hm hn
  rw [abs_lt]
  constructor <;> linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRounding
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarPointLeaves (N : ℕ) (X : Finset ℝ) : Finset (CellPath 1) :=
  X.image (scalarPointPath N)
public noncomputable def scalarRoundedPoints (N : ℕ) (X : Finset ℝ) : Finset ℝ :=
  (scalarPointLeaves N X).image scalarPathCenter
 theorem scalarPointLeaves_subset (N : ℕ) (X : Finset ℝ)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1) : scalarPointLeaves N X ⊆ cubePaths 1 N := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  exact scalarPointPath_mem N (hX x hx)
 theorem scalarPointLeaves_card (N : ℕ) (X : Finset ℝ)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (1/2:ℝ)^N ≤ |x-y|) :
    (scalarPointLeaves N X).card = X.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy heq
  by_contra hne
  exact (not_lt_of_ge (hsep x hx y hy hne)) (scalar_point_path_same (hX x hx) (hX y hy) heq)
 theorem scalarRoundedPoints_eq_image (N : ℕ) (X : Finset ℝ) :
    scalarRoundedPoints N X = X.image (fun x => scalarPathCenter (scalarPointPath N x)) := by
  simp only [scalarRoundedPoints,scalarPointLeaves,Finset.image_image,Function.comp_def]
 theorem scalarRoundedPoints_card (N : ℕ) (X : Finset ℝ)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (1/2:ℝ)^N ≤ |x-y|) :
    (scalarRoundedPoints N X).card = X.card := by
  exact (scalar_leaf_center_card _ (scalarPointLeaves_subset N X hX)).trans
    (scalarPointLeaves_card N X hX hsep)
 theorem scalarRoundedPoints_near (N : ℕ) (X : Finset ℝ)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1) :
    ∀ y ∈ scalarRoundedPoints N X, ∃ x ∈ X, |y-x| ≤ (1/2:ℝ)^N/2 := by
  rw [scalarRoundedPoints_eq_image]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨x,hx,by simpa only [abs_sub_comm] using scalar_point_path_error N (hX x hx)⟩
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarRoundingCovers
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_matched_projection_cover {δ a : ℝ} (hδ : 0 < δ) (ha : |a| ≤ 1)
    (X Y : Finset ℝ) (hnear : ∀ y ∈ Y, ∃ x ∈ X, |y-x| ≤ δ/2) :
    (scalarCells δ (Y+Y.image (fun x => a*x))).card ≤
      5*(scalarCells δ (X+X.image (fun x => a*x))).card := by
  apply scalarCells_near_card_nat hδ _ _ 1
  intro z hz
  obtain ⟨y,hy,v,hv,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x,hx,hyx⟩ := hnear y hy
  obtain ⟨u,hu,hwu⟩ := hnear w hw
  refine ⟨x+a*u,Finset.add_mem_add hx (Finset.mem_image.mpr ⟨u,hu,rfl⟩),?_⟩
  have hm := mul_le_mul ha hwu (abs_nonneg (w-u)) (by norm_num : (0:ℝ) ≤ 1)
  calc
    |y+a*w-(x+a*u)| = |(y-x)+a*(w-u)| := by congr 1; ring
    _ ≤ |y-x|+|a*(w-u)| := abs_add_le _ _
    _ ≤ δ/2+δ/2 := by rw [abs_mul]; linarith
    _ = (1:ℕ)*δ := by norm_num
 theorem scalar_image_ball_bound {ρ : ℝ} (X : Finset ℝ) (f : ℝ → ℝ)
    (hnear : ∀ x ∈ X, |f x-x| ≤ ρ) (u r : ℝ) :
    scalarBallMass (X.image f) u r ≤ scalarBallMass X u (r+ρ) := by
  have hsub : (X.image f).filter (fun y => |y-u| ≤ r) ⊆
      (X.filter (fun x => |x-u| ≤ r+ρ)).image f := by
    intro y hy
    obtain ⟨hyX,hyB⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyX
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have hh := abs_sub_le x (f x) u
    have he := hnear x hx
    rw [abs_sub_comm x (f x)] at hh
    linarith
  unfold scalarBallMass
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le (s :=
    X.filter (fun x => |x-u| ≤ r+ρ)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarRoundingBalls
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_rounding_ball_bound (N : ℕ) (X : Finset ℝ)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (1/2:ℝ)^N ≤ |x-y|)
    {K κ : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hball : ∀ u r : ℝ, (1/2:ℝ)^N ≤ r → r ≤ 1 →
      scalarBallMass X u r ≤ K*r^κ*(X.card:ℝ)) :
    ∀ u r : ℝ, (1/2:ℝ)^N ≤ r → r ≤ 1 →
      scalarBallMass (scalarRoundedPoints N X) u r ≤
        ((2:ℝ)^κ*K)*r^κ*((scalarRoundedPoints N X).card:ℝ) := by
  intro u r hr _
  have hδ : (0:ℝ) < (1/2:ℝ)^N := by positivity
  have hr0 : 0 < r := hδ.trans_le hr
  have hcard := scalarRoundedPoints_card N X hX hsep
  have hnear : ∀ x ∈ X, |scalarPathCenter (scalarPointPath N x)-x| ≤ (1/2:ℝ)^N/2 := by
    intro x hx
    simpa only [abs_sub_comm] using scalar_point_path_error N (hX x hx)
  have hm := scalar_image_ball_bound X (fun x => scalarPathCenter (scalarPointPath N x)) hnear u r
  rw [← scalarRoundedPoints_eq_image] at hm
  rw [hcard]
  by_cases hsmall : r ≤ 1/2
  · have hlow : (1/2:ℝ)^N ≤ r+(1/2:ℝ)^N/2 := by linarith
    have hhigh : r+(1/2:ℝ)^N/2 ≤ 1 := by linarith
    have hb := hball u (r+(1/2:ℝ)^N/2) hlow hhigh
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ r+(1/2:ℝ)^N/2)
      (show r+(1/2:ℝ)^N/2 ≤ 2*r by linarith) hκ
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le] at hp
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ K*(X.card:ℝ) by positivity)
    nlinarith
  · have hp : 1 ≤ (2*r)^κ := Real.one_le_rpow (by linarith) hκ
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le] at hp
    have hmass : scalarBallMass (scalarRoundedPoints N X) u r ≤ (X.card:ℝ) := by
      unfold scalarBallMass
      rw [← hcard]
      exact_mod_cast Finset.card_filter_le _ _
    have hfactor : 1 ≤ (2:ℝ)^κ*K*r^κ := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg X.card)
    nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarResolution
section
namespace OAI
namespace Falconer
 theorem scalar_cells_resolution {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (m : ℕ) (hscale : ρ ≤ (m:ℝ)*δ) (X : Finset ℝ) :
    (scalarCells δ X).card ≤ (2*m+3)*(scalarCells ρ X).card := by
  classical
  let q : ℝ → ℤ := fun x => ⌊x/ρ⌋
  let g := Function.invFunOn q (X : Set ℝ)
  let F := (scalarCells ρ X).image g
  have hnear : ∀ x ∈ X, ∃ y ∈ F, |x-y| ≤ (m:ℝ)*δ := by
    intro x hx
    have hrep := Function.invFunOn_pos (f := q) (s := (X : Set ℝ)) ⟨x,hx,rfl⟩
    have hd : |x-g (q x)| < ρ := same_scalar_cell_dist_lt hρ hrep.2.symm
    exact ⟨g (q x),Finset.mem_image.mpr ⟨q x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩,
      hd.le.trans hscale⟩
  have hh := scalarCells_near_card_nat hδ X F m hnear
  have hc : (scalarCells δ F).card ≤ (scalarCells ρ X).card :=
    Finset.card_image_le.trans Finset.card_image_le
  exact hh.trans (Nat.mul_le_mul_left _ hc)
 theorem scalar_refined_ball_bound {δ ρ C K s : ℝ} (hδ : 0 < δ) (hρ1 : ρ ≤ 1)
    (hC : 1 ≤ C) (hscale : ρ ≤ C*δ) (hK : 0 ≤ K) (hs : 0 ≤ s) (X : Finset ℝ)
    (hball : ∀ u r : ℝ, ρ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ K*r^s*(X.card:ℝ)) :
    ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤
      (C^s*K)*r^s*(X.card:ℝ) := by
  intro u r hr hr1
  have hr0 : 0 < r := hδ.trans_le hr
  have hb := hball u (max r ρ) (le_max_right _ _) (max_le hr1 hρ1)
  have hm := scalarBallMass_radius_mono X u (le_max_left r ρ)
  have hmax : max r ρ ≤ C*r := by
    apply max_le
    · nlinarith
    · exact hscale.trans (mul_le_mul_of_nonneg_left hr (by linarith))
  have hp := Real.rpow_le_rpow (le_trans hr0.le (le_max_left _ _)) hmax hs
  rw [Real.mul_rpow (by linarith : 0 ≤ C) hr0.le] at hp
  have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg hK (Nat.cast_nonneg X.card))
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.GridProjectionTransfer
section
namespace OAI
namespace Falconer
public noncomputable def cartesianProjection (c : ℝ) (p : Space 2) : ℝ := p 0+c*p 1
 theorem cartesianProjection_grid_error {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (p : Space 2) :
    |cartesianProjection c (planarGridFloor σ p)-cartesianProjection c p| ≤ (1+|c|)*σ := by
  have h0 : |scalarGridFloor σ (p 0)-p 0| ≤ σ := by
    simpa only [abs_sub_comm] using scalarGridFloor_error hσ (p 0)
  have h1 : |scalarGridFloor σ (p 1)-p 1| ≤ σ := by
    simpa only [abs_sub_comm] using scalarGridFloor_error hσ (p 1)
  have he : cartesianProjection c (planarGridFloor σ p)-cartesianProjection c p =
      (scalarGridFloor σ (p 0)-p 0)+c*(scalarGridFloor σ (p 1)-p 1) := by
    unfold cartesianProjection planarGridFloor
    simp only [rowPoint_zero,rowPoint_one]
    ring
  rw [he]
  have hh := abs_add_le (scalarGridFloor σ (p 0)-p 0) (c*(scalarGridFloor σ (p 1)-p 1))
  rw [abs_mul] at hh
  have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  nlinarith
 theorem cartesianProjection_grid_cells {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (c : ℝ) (G : Finset (Space 2)) (k : ℕ) (hk : (1+|c|)*σ ≤ (k:ℝ)*δ) :
    (scalarCells δ ((G.image (planarGridFloor σ)).image (cartesianProjection c))).card ≤
      (2*k+3)*(scalarCells δ (G.image (cartesianProjection c))).card := by
  apply scalarCells_near_card_nat hδ _ _ k
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨cartesianProjection c x,Finset.mem_image_of_mem _ hx,
    (cartesianProjection_grid_error hσ c x).trans hk⟩
 theorem cartesianProjection_coordinate_image {a b y : ℝ} (hab : b ≠ a) (hyb : y ≠ b)
    (G : Finset (Space 2)) :
    (G.image (planarProjectionCoordinates a b)).image (cartesianProjection ((y-a)/(b-y))) =
      (G.image (lineParameterProjection y)).image (fun v => ((b-a)/(b-y))*v) := by
  simp only [Finset.image_image,Function.comp_def]
  apply Finset.image_congr
  intro x _
  exact planar_projection_normalized hab hyb x
 theorem cartesianProjection_coordinate_cells {δ ρ a b y : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hab : b ≠ a) (hyb : y ≠ b) (G : Finset (Space 2)) (M m : ℕ)
    (hM : |(b-a)/(b-y)| ≤ M) (hm : ρ ≤ (m:ℝ)*δ) :
    (scalarCells δ ((G.image (planarProjectionCoordinates a b)).image
      (cartesianProjection ((y-a)/(b-y))))).card ≤
        (2*M+3)*(2*m+3)*(projectionCells ρ y G).card := by
  rw [cartesianProjection_coordinate_image hab hyb]
  have hd := scalar_dilation_cells hδ (G.image (lineParameterProjection y)) M hM
  have hr := scalar_cells_resolution hδ hρ m hm (G.image (lineParameterProjection y))
  have he : scalarCells ρ (G.image (lineParameterProjection y)) = projectionCells ρ y G := by
    simp only [scalarCells,projectionCells,Finset.image_image,Function.comp_def]
  rw [he] at hr
  exact hd.trans ((Nat.mul_le_mul_left (2*M+3) hr).trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.BoundedProjectionCoordinates
section
namespace OAI
namespace Falconer
public noncomputable def boundedProjectionCoordinates (a b : ℝ) (p : Space 2) : Space 2 :=
  planarQuarter (planarProjectionCoordinates a b p)
 theorem boundedProjectionCoordinates_zero (a b : ℝ) (p : Space 2) :
    boundedProjectionCoordinates a b p 0 = lineParameterProjection a p / 4 := by
  rw [boundedProjectionCoordinates,planarQuarter_apply]
  rfl
 theorem boundedProjectionCoordinates_one (a b : ℝ) (p : Space 2) :
    boundedProjectionCoordinates a b p 1 = lineParameterProjection b p / 4 := by
  rw [boundedProjectionCoordinates,planarQuarter_apply]
  rfl
 theorem boundedProjectionCoordinates_injective {a b : ℝ} (hab : b ≠ a) :
    Function.Injective (boundedProjectionCoordinates a b) :=
  planarQuarter_injective.comp (planarProjectionCoordinates_injective hab)
 theorem boundedProjectionCoordinates_image (a b : ℝ) (G : Finset (Space 2)) :
    G.image (boundedProjectionCoordinates a b) =
      (G.image (planarProjectionCoordinates a b)).image planarQuarter := by
  rw [Finset.image_image]
  rfl
 theorem boundedProjectionCoordinates_separated {δ a b : ℝ} (hδ : 0 < δ)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (G : Finset (Space 2)) (hsep : FiniteSeparatedAt δ G) :
    FiniteSeparatedAt ((δ/(4/|b-a|))/4) (G.image (boundedProjectionCoordinates a b)) := by
  rw [boundedProjectionCoordinates_image]
  exact planarQuarter_separated _ (planarProjectionCoordinates_separated hδ hab ha hb G hsep)
 theorem boundedProjectionCoordinates_regular {δ t K a b : ℝ} (hδ : 0 < δ)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (G : Finset (Space 2)) (hreg : NormalizedFiniteBallBound δ t K G) :
    NormalizedFiniteBallBound ((δ/(4/|b-a|))/4) t (K*(4/|b-a|)^t*4^t)
      (G.image (boundedProjectionCoordinates a b)) := by
  have hba : |b-a| ≤ 2 := (abs_sub b a).trans (by linarith)
  have hd : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hL : 1 ≤ 4/|b-a| := (le_div_iff₀ hd).2 (by linarith)
  have hpow : 1 ≤ (4/|b-a|)^t := Real.one_le_rpow hL ht
  have hKK : 1 ≤ K*(4/|b-a|)^t := by nlinarith
  rw [boundedProjectionCoordinates_image]
  exact planarQuarter_regular (by positivity) ht hKK _
    (planarProjectionCoordinates_regular hδ hab ha hb ht hK G hreg)
 theorem boundedProjectionCoordinates_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (p : Space 2) (hp : ∀ i, |p i| ≤ 1) (i : Fin 2) :
    |boundedProjectionCoordinates a b p i| ≤ 1/2 := by
  have hproj (y : ℝ) (hy : |y| ≤ 1) : |lineParameterProjection y p| ≤ 2 := by
    have hh := abs_add_le (y*p 0) (p 1)
    rw [abs_mul] at hh
    have hm := mul_le_mul hy (hp 0) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    change |y*p 0+p 1| ≤ 2
    linarith [hp 1]
  fin_cases i
  · change |boundedProjectionCoordinates a b p 0| ≤ 1/2
    rw [boundedProjectionCoordinates_zero,abs_div]
    norm_num
    linarith [hproj a ha]
  · change |boundedProjectionCoordinates a b p 1| ≤ 1/2
    rw [boundedProjectionCoordinates_one,abs_div]
    norm_num
    linarith [hproj b hb]
 theorem boundedProjectionCoordinates_coordinate_cells {σ δ a b : ℝ} (hσ : 0 < σ)
    (hδ : 0 < δ) (G : Finset (Space 2)) (m : ℕ) (hm : δ ≤ (m:ℝ)*σ)
    (i : Fin 2) :
    (scalarCells σ ((G.image (boundedProjectionCoordinates a b)).image (fun p => p i))).card ≤
      5*(2*m+3)*(projectionCells δ (if i = 0 then a else b) G).card := by
  have he : (G.image (boundedProjectionCoordinates a b)).image (fun p => p i) =
      (G.image (lineParameterProjection (if i = 0 then a else b))).image (fun v => (1/4:ℝ)*v) := by
    simp only [Finset.image_image,Function.comp_def]
    apply Finset.image_congr
    intro p _
    fin_cases i
    · change boundedProjectionCoordinates a b p 0 = (1/4:ℝ)*lineParameterProjection a p
      rw [boundedProjectionCoordinates_zero]
      ring
    · change boundedProjectionCoordinates a b p 1 = (1/4:ℝ)*lineParameterProjection b p
      rw [boundedProjectionCoordinates_one]
      ring
  rw [he]
  have hd := scalar_dilation_cells (c := (1/4:ℝ)) hσ
    (G.image (lineParameterProjection (if i = 0 then a else b))) 1 (by norm_num)
  have hr := scalar_cells_resolution hσ hδ m hm
    (G.image (lineParameterProjection (if i = 0 then a else b)))
  have hc : scalarCells δ (G.image (lineParameterProjection (if i = 0 then a else b))) =
      projectionCells δ (if i = 0 then a else b) G := by
    simp only [scalarCells,projectionCells,Finset.image_image,Function.comp_def]
  rw [hc] at hr
  exact hd.trans ((Nat.mul_le_mul_left 5 hr).trans_eq (by ring))
 theorem boundedProjectionCoordinates_projection_image {a b y : ℝ} (hab : b ≠ a)
    (hy : y ≠ b) (G : Finset (Space 2)) :
    (G.image (boundedProjectionCoordinates a b)).image (cartesianProjection ((y-a)/(b-y))) =
      (G.image (lineParameterProjection y)).image (fun v => (((b-a)/(b-y))/4)*v) := by
  simp only [Finset.image_image,Function.comp_def]
  apply Finset.image_congr
  intro p _
  have hh := planar_projection_normalized hab hy p
  change (boundedProjectionCoordinates a b p 0)+((y-a)/(b-y))*(boundedProjectionCoordinates a b p 1) = _
  rw [boundedProjectionCoordinates_zero,boundedProjectionCoordinates_one]
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarGridRegularity
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem planarGridFloor_regular {δ σ α C t K : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hC : 1 ≤ C) (hscale : δ ≤ C*α) (herror : 2*σ ≤ (C-1)*α)
    (ht : 0 ≤ t) (hK : 1 ≤ K) (G : Finset (Space 2))
    (hreg : NormalizedFiniteBallBound δ t K G)
    (hinj : Set.InjOn (planarGridFloor σ) (G:Set (Space 2))) :
    NormalizedFiniteBallBound α t (K*C^t) (G.image (planarGridFloor σ)) := by
  classical
  have hcard : (G.image (planarGridFloor σ)).card = G.card := Finset.card_image_of_injOn hinj
  intro z r hr _
  have hr0 : 0 < r := hα.trans_le hr
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCr : δ ≤ C*r := hscale.trans (mul_le_mul_of_nonneg_left hr hC0)
  have herr : r+2*σ ≤ C*r := by
    have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ C-1 by linarith)
    nlinarith
  have hsub : (G.image (planarGridFloor σ)).filter (fun p => dist p z ≤ r) ⊆
      (G.filter (fun p => dist p z ≤ C*r)).image (planarGridFloor σ) := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have hh := dist_triangle x (planarGridFloor σ x) z
    have he := planarGridFloor_error hσ x
    linarith
  have hc : (((G.image (planarGridFloor σ)).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
      ((G.filter (fun p => dist p z ≤ C*r)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hb := normalized_ball_bound_all_radii ht hK hreg z (C*r) hCr
  rw [Real.mul_rpow hC0 hr0.le] at hb
  rw [hcard]
  exact hc.trans (by nlinarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.CoordinateGraph
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem rowPoint_coordinates (x : Space 2) : rowPoint (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl
 theorem coordinate_graph_count (X Y : Finset ℝ) (H : Finset (Space 2))
    (hcoord : ∀ p ∈ H, p 0 ∈ X ∧ p 1 ∈ Y) :
    (∑ x ∈ X, ((Y.filter fun y => rowPoint x y ∈ H).card:ℝ)) = (H.card:ℝ) := by
  classical
  let E := (X ×ˢ Y).filter fun p => rowPoint p.1 p.2 ∈ H
  have himage : E.image (fun p => rowPoint p.1 p.2) = H := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hxy).2
    · intro hp
      refine Finset.mem_image.mpr ⟨(p 0,p 1),?_,rowPoint_coordinates p⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hcoord p hp),by rwa [rowPoint_coordinates]⟩
  have hc : H.card = ∑ x ∈ X, (Y.filter fun y => rowPoint x y ∈ H).card := by
    calc
      H.card = (E.image (fun p => rowPoint p.1 p.2)).card := congrArg Finset.card himage.symm
      _ = E.card := Finset.card_image_of_injective _ rowPoint_pair_injective
      _ = _ := by simp only [E,Finset.card_filter,Finset.sum_product]
  rw [hc,Nat.cast_sum]
 theorem coordinate_graph_card_le (X Y : Finset ℝ) (H : Finset (Space 2))
    (hcoord : ∀ p ∈ H, p 0 ∈ X ∧ p 1 ∈ Y) : H.card ≤ X.card*Y.card := by
  have hsub : H ⊆ scalarProductPoints X Y := by
    intro p hp
    exact Finset.mem_image.mpr ⟨(p 0,p 1),Finset.mem_product.mpr (hcoord p hp),rowPoint_coordinates p⟩
  exact (Finset.card_le_card hsub).trans_eq (scalarProductPoints_card X Y)
 theorem coordinate_graph_comparable {X Y G N K : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hK : 0 ≤ K)
    (hXN : X ≤ N) (hYN : Y ≤ N) (hG : G ≤ X*Y) (hlarge : N^2 ≤ K*G) :
    X ≤ K*Y ∧ Y ≤ K*X := by
  have hN : 0 ≤ N := hX.le.trans hXN
  have hX2 := pow_le_pow_left₀ hX.le hXN 2
  have hY2 := pow_le_pow_left₀ hY.le hYN 2
  have hKG := mul_le_mul_of_nonneg_left hG hK
  constructor
  · apply (mul_le_mul_iff_right₀ hX).1
    nlinarith
  · apply (mul_le_mul_iff_right₀ hY).1
    nlinarith
 theorem coordinate_graph_density {ρ K G H X Y : ℝ}
    (hρ : 0 ≤ ρ) (hK : 0 < K) (hlarge : X*Y ≤ K*G) (hH : ρ*G ≤ H) :
    (ρ/K)*X*Y ≤ H := by
  have hh := mul_le_mul_of_nonneg_left hlarge (div_nonneg hρ hK.le)
  have he : (ρ/K)*(K*G) = ρ*G := by field_simp
  rw [he] at hh
  exact (le_of_eq (by ring)).trans (hh.trans hH)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RoundedProjectionCoordinates
section
namespace OAI
namespace Falconer
public noncomputable def roundedProjectionCoordinates (σ a b : ℝ) (p : Space 2) : Space 2 :=
  planarGridFloor σ (boundedProjectionCoordinates a b p)
 theorem roundedProjectionCoordinates_image (σ a b : ℝ) (G : Finset (Space 2)) :
    G.image (roundedProjectionCoordinates σ a b) =
      (G.image (boundedProjectionCoordinates a b)).image (planarGridFloor σ) := by
  rw [Finset.image_image]
  rfl
 theorem roundedProjectionCoordinates_injOn {δ σ a b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsmall : 4*σ < (δ/(4/|b-a|))/4)
    (G : Finset (Space 2)) (hsep : FiniteSeparatedAt δ G) :
    Set.InjOn (roundedProjectionCoordinates σ a b) (G:Set (Space 2)) := by
  have hi := planarGridFloor_injOn hσ hsmall _
    (boundedProjectionCoordinates_separated hδ hab ha hb G hsep)
  intro x hx y hy he
  exact boundedProjectionCoordinates_injective hab (hi
    (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) he)
 theorem roundedProjectionCoordinates_card {δ σ a b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsmall : 4*σ < (δ/(4/|b-a|))/4)
    (G : Finset (Space 2)) (hsep : FiniteSeparatedAt δ G) :
    (G.image (roundedProjectionCoordinates σ a b)).card = G.card :=
  Finset.card_image_of_injOn (roundedProjectionCoordinates_injOn hδ hσ hab ha hb hsmall G hsep)
 theorem roundedProjectionCoordinates_coordinate_separated {σ a b : ℝ} (hσ : 0 < σ)
    (G : Finset (Space 2)) (i : Fin 2) :
    ∀ x ∈ (G.image (roundedProjectionCoordinates σ a b)).image (fun p => p i),
      ∀ y ∈ (G.image (roundedProjectionCoordinates σ a b)).image (fun p => p i),
        x ≠ y → σ ≤ |x-y| := by
  rw [roundedProjectionCoordinates_image]
  exact planarGridFloor_coordinate_separated hσ _ i
 theorem roundedProjectionCoordinates_bound {σ a b : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1/2)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (p : Space 2) (hp : ∀ i, |p i| ≤ 1) (i : Fin 2) :
    |roundedProjectionCoordinates σ a b p i| ≤ 1 := by
  have herr := scalarGridFloor_error hσ (boundedProjectionCoordinates a b p i)
  have hbound := boundedProjectionCoordinates_bound ha hb p hp i
  have ht := abs_add_le (boundedProjectionCoordinates a b p i)
    (scalarGridFloor σ (boundedProjectionCoordinates a b p i)-boundedProjectionCoordinates a b p i)
  rw [abs_sub_comm] at ht
  have he : boundedProjectionCoordinates a b p i+
      (scalarGridFloor σ (boundedProjectionCoordinates a b p i)-boundedProjectionCoordinates a b p i) =
      scalarGridFloor σ (boundedProjectionCoordinates a b p i) := by ring
  rw [he] at ht
  change |planarGridFloor σ (boundedProjectionCoordinates a b p) i| ≤ 1
  rw [planarGridFloor_apply]
  linarith
 theorem roundedProjectionCoordinates_coordinate_card {σ δ a b : ℝ} (hσ : 0 < σ)
    (hδ : 0 < δ) (G : Finset (Space 2)) (m : ℕ) (hm : δ ≤ (m:ℝ)*σ) (i : Fin 2) :
    ((G.image (roundedProjectionCoordinates σ a b)).image (fun p => p i)).card ≤
      5*(2*m+3)*(projectionCells δ (if i = 0 then a else b) G).card := by
  rw [roundedProjectionCoordinates_image,planarGridFloor_coordinate_card hσ]
  exact boundedProjectionCoordinates_coordinate_cells hσ hδ G m hm i
 theorem roundedProjectionCoordinates_regular {δ σ α C t K a b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hα : 0 < α) (hC : 1 ≤ C)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hscale : (δ/(4/|b-a|))/4 ≤ C*α) (herror : 2*σ ≤ (C-1)*α)
    (hsmall : 4*σ < (δ/(4/|b-a|))/4)
    (ht : 0 ≤ t) (hK : 1 ≤ K) (G : Finset (Space 2))
    (hsep : FiniteSeparatedAt δ G) (hreg : NormalizedFiniteBallBound δ t K G) :
    NormalizedFiniteBallBound α t ((K*(4/|b-a|)^t*4^t)*C^t)
      (G.image (roundedProjectionCoordinates σ a b)) := by
  have hd : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hba : |b-a| ≤ 2 := (abs_sub b a).trans (by linarith)
  have hL : 1 ≤ 4/|b-a| := (le_div_iff₀ hd).2 (by linarith)
  have hp : 1 ≤ (4/|b-a|)^t := Real.one_le_rpow hL ht
  have hp4 : 1 ≤ (4:ℝ)^t := Real.one_le_rpow (by norm_num) ht
  have hKK0 : 1 ≤ K*(4/|b-a|)^t := by nlinarith
  have hKK : 1 ≤ K*(4/|b-a|)^t*4^t := by nlinarith
  rw [roundedProjectionCoordinates_image]
  exact planarGridFloor_regular hσ hα hC hscale herror ht hKK _
    (boundedProjectionCoordinates_regular hδ hab ha hb ht hK G hreg)
    (planarGridFloor_injOn hσ hsmall _
      (boundedProjectionCoordinates_separated hδ hab ha hb G hsep))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarGridScales
section
namespace OAI
namespace Falconer
 theorem planar_grid_scale_bounds {δ M a b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 1 ≤ M) (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hgap : 4/M ≤ |b-a|) :
    let σ := δ/(64*M)
    let α := δ/(64*M^2)
    let C := 128*M^2
    0 < σ ∧ σ ≤ 1/2 ∧ 0 < α ∧ σ = M*α ∧ δ = (64*M)*σ ∧ δ = (64*M^2)*α ∧
      1 ≤ C ∧ 4*σ < (δ/(4/|b-a|))/4 ∧
      (δ/(4/|b-a|))/4 ≤ C*α ∧ 2*σ ≤ (C-1)*α := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hd : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hd2 : |b-a| ≤ 2 := (abs_sub b a).trans (by linarith)
  let σ := δ/(64*M)
  let α := δ/(64*M^2)
  let C := 128*M^2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hs : σ = M*α := by dsimp [σ,α]; field_simp
  have hdσ : δ = (64*M)*σ := by dsimp [σ]; field_simp
  have hdα : δ = (64*M^2)*α := by dsimp [α]; field_simp
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  have hcoord : (δ/(4/|b-a|))/4 = δ*|b-a|/16 := by field_simp; ring
  have hgap' : 4 ≤ M*|b-a| := by
    have hh := (div_le_iff₀ hM0).1 hgap
    nlinarith
  have hσ1 : σ ≤ 1/2 := by nlinarith [hdσ]
  have hsmall : 4*σ < (δ/(4/|b-a|))/4 := by
    rw [hcoord,hdσ]
    have hh := mul_le_mul_of_nonneg_right hgap' hσ.le
    nlinarith
  have hscale : (δ/(4/|b-a|))/4 ≤ C*α := by
    rw [hcoord]
    have hh := mul_le_mul_of_nonneg_left hd2 hδ.le
    change δ*|b-a|/16 ≤ (128*M^2)*α
    nlinarith [hdα]
  have herr : 2*σ ≤ (C-1)*α := by
    rw [hs]
    have hh : 2*M ≤ C-1 := by dsimp [C]; nlinarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh hα.le
  exact ⟨hσ,hσ1,hα,hs,hdσ,hdα,hC,hsmall,hscale,herr⟩
 theorem planar_analysis_dyadic (n l : ℕ) :
    (1/2:ℝ)^n/(64*((2:ℝ)^(l+2))^2) = (1/2:ℝ)^(n+2*l+10) := by
  have hp : ((2:ℝ)^l)^2 = (4:ℝ)^l := by
    rw [← pow_mul,Nat.mul_comm l 2,pow_mul]
    norm_num
  simp only [div_pow,one_pow,pow_add,pow_mul]
  norm_num
  field_simp
  rw [hp]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarGridCosts
section
namespace OAI
namespace Falconer
 theorem planar_grid_polynomial_costs {M L K t A : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hAM : A ≤ M)
    (_ht : 0 ≤ t) (ht2 : t ≤ 2) :
    let F := 5*(2*(64*M)+3)
    let B := (2*(2*M^2)+3)*(2*M+3)*(2*(64*M^2)+3)
    F ≤ 655*M ∧ L*F^2 ≤ 429025*L*M^2 ∧
      B*L*F ≤ 3003175*L*M^6 ∧
      (K*A^t*4^t)*(128*M^2)^t ≤ 262144*K*M^6 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM2 : 1 ≤ M^2 := by nlinarith
  let F := 5*(2*(64*M)+3)
  let B := (2*(2*M^2)+3)*(2*M+3)*(2*(64*M^2)+3)
  have hF : F ≤ 655*M := by dsimp [F]; linarith
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hB : B ≤ 4585*M^5 := by
    have h0 : 2*(2*M^2)+3 ≤ 7*M^2 := by nlinarith
    have h1 : 2*M+3 ≤ 5*M := by linarith
    have h2 : 2*(64*M^2)+3 ≤ 131*M^2 := by nlinarith
    calc
      B ≤ (7*M^2)*(5*M)*(131*M^2) :=
        mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
      _ = 4585*M^5 := by ring
  have hQ : L*F^2 ≤ 429025*L*M^2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF0 hF 2) hL
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hBP : B*L*F ≤ 3003175*L*M^6 := by
    calc
      _ ≤ (4585*M^5)*L*(655*M) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hB hL) hF hF0 (by positivity)
      _ = _ := by ring
  have hAp : A^t ≤ M^2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hA ht2
    rw [Real.rpow_two] at hh
    exact hh.trans (pow_le_pow_left₀ (zero_le_one.trans hA) hAM 2)
  have h4 : (4:ℝ)^t ≤ 16 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) ht2
    simpa only [Real.rpow_two,show (4:ℝ)^2 = 16 by norm_num] using hh
  have hC : (128*M^2)^t ≤ (128*M^2)^2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by nlinarith : 1 ≤ 128*M^2) ht2
    simpa only [Real.rpow_two] using hh
  have hR : (K*A^t*4^t)*(128*M^2)^t ≤ 262144*K*M^6 := by
    calc
      _ ≤ (K*M^2*16)*(128*M^2)^2 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAp hK) h4
          (Real.rpow_nonneg (by norm_num) t) (by positivity)) hC
          (Real.rpow_nonneg (by positivity) t) (by positivity)
      _ = _ := by ring
  exact ⟨hF,hQ,hBP,hR⟩
 theorem planar_direction_polynomial_cost {M A K u : ℝ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hK : 0 ≤ K) (hu : u ≤ 2) :
    (A*K)*(64*M^2)^u ≤ 4096*A*K*M^4 := by
  have hC : 1 ≤ 64*M^2 := by nlinarith
  have hp := Real.rpow_le_rpow_of_exponent_le hC hu
  rw [Real.rpow_two] at hp
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hA hK)
  exact (le_of_eq (by ring)).trans (hm.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarCommonBudget
section
namespace OAI
namespace Falconer
 theorem planar_common_budget {W M : ℝ} (hW : 1 ≤ W) (hM : 1 ≤ M) :
    let B := 4000000*W^5*M^6
    M ≤ B ∧ 429025*W*M^2 ≤ B ∧ 3003175*W*M^6 ≤ B ∧
      262144*W*M^6 ≤ B ∧ 4096*W^2*M^4 ≤ B ∧ 429025*W^2*M^2 ≤ B := by
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hW5 : 1 ≤ W^5 := one_le_pow₀ hW
  have hM6 : 1 ≤ M^6 := one_le_pow₀ hM
  have hWW : W ≤ W^5 := by simpa only [pow_one] using pow_le_pow_right₀ hW (show 1 ≤ (5:ℕ) by omega)
  have hW2 : W^2 ≤ W^5 := pow_le_pow_right₀ hW (by omega)
  have hMM : M ≤ M^6 := by simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ (6:ℕ) by omega)
  have hM2 : M^2 ≤ M^6 := pow_le_pow_right₀ hM (by omega)
  have hM4 : M^4 ≤ M^6 := pow_le_pow_right₀ hM (by omega)
  have hprod : 0 ≤ W^5*M^6 := by positivity
  have hcoeff (c : ℝ) (hc : 0 ≤ c) (hcB : c ≤ 4000000) (x y : ℝ)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hxW : x ≤ W^5) (hyM : y ≤ M^6) :
      c*x*y ≤ 4000000*W^5*M^6 := by
    calc
      _ = c*(x*y) := by ring
      _ ≤ c*(W^5*M^6) := mul_le_mul_of_nonneg_left (mul_le_mul hxW hyM hy (by positivity)) hc
      _ ≤ 4000000*(W^5*M^6) := mul_le_mul_of_nonneg_right hcB hprod
      _ = _ := by ring
  refine ⟨?_,hcoeff 429025 (by norm_num) (by norm_num) W (M^2) hW0 (by positivity) hWW hM2,
    hcoeff 3003175 (by norm_num) (by norm_num) W (M^6) hW0 (by positivity) hWW le_rfl,
    hcoeff 262144 (by norm_num) (by norm_num) W (M^6) hW0 (by positivity) hWW le_rfl,
    hcoeff 4096 (by norm_num) (by norm_num) (W^2) (M^4) (by positivity) (by positivity) hW2 hM4,
    hcoeff 429025 (by norm_num) (by norm_num) (W^2) (M^2) (by positivity) (by positivity) hW2 hM2⟩
  have hh := hcoeff 1 (by norm_num) (by norm_num) 1 M (by norm_num) hM0 hW5 hMM
  simpa only [one_mul] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PlanarWeakDepth
section
namespace OAI
namespace Falconer
 theorem planar_weak_coefficients {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ τ ε : ℝ, 0 < τ ∧ 0 < ε ∧ τ ≤ 1/2 ∧ τ ≤ κ ∧
      30*ε+6*τ ≤ γ/4 ∧ 7*ε ≤ κ*τ/4 := by
  let τ := min (γ/100) (min (κ/100) (1/100))
  let ε := κ*τ/100
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have htγ : τ ≤ γ/100 := min_le_left _ _
  have htκ : τ ≤ κ/100 := (min_le_right _ _).trans (min_le_left _ _)
  have ht1 : τ ≤ 1/100 := (min_le_right _ _).trans (min_le_right _ _)
  have he : 0 < ε := by dsimp [ε]; positivity
  have heτ : ε ≤ τ/100 := by
    have hh := mul_le_mul_of_nonneg_right hκ1 hτ.le
    dsimp [ε]
    nlinarith
  refine ⟨τ,ε,hτ,he,by linarith,by linarith,by linarith,?_⟩
  dsimp [ε]
  nlinarith [mul_pos hκ hτ]
 theorem planar_weak_depth {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (Nmin : ℕ) :
    ∃ ε : ℝ, ∃ n0 : ℕ, 0 < ε ∧ 0 < n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∃ l : ℕ, l ≤ n ∧ Nmin ≤ n+2*l+10 ∧
        Real.log 128+7*ε*(n:ℝ)*Real.log 2 ≤ 2*κ*(l:ℝ)*Real.log 2 ∧
        Real.log (4000000*(64:ℝ)^5)+30*ε*(n:ℝ)*Real.log 2+
          6*((l:ℝ)+2)*Real.log 2 ≤ γ*((n+2*l+10:ℕ):ℝ)*Real.log 2 ∧
        Real.log 655+((l:ℝ)+2)*Real.log 2+(1-4*κ)*(n:ℝ)*Real.log 2 ≤
          (1-κ)*((n+2*l+10:ℕ):ℝ)*Real.log 2 := by
  obtain ⟨τ,ε,hτ,hε,ht1,htκ,heγ,heκ⟩ := planar_weak_coefficients hγ hκ hκ1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 2/τ
  let B := 4*Real.log 128/(κ*τ*Real.log 2)
  let C := 2*(Real.log (4000000*(64:ℝ)^5)+12*Real.log 2)/(γ*Real.log 2)
  let D := (Real.log 655+2*Real.log 2)/(κ*Real.log 2)
  obtain ⟨n0,hn0⟩ := exists_nat_gt (max (max 1 (Nmin:ℝ)) (max (max A B) (max C D)))
  have hlarge : ∀ n : ℕ, n0 ≤ n →
      (1:ℝ) < n ∧ (Nmin:ℝ) ≤ n ∧ A ≤ n ∧ B ≤ n ∧ C ≤ n ∧ D ≤ n := by
    intro n hn
    have hnR : (n0:ℝ) ≤ n := Nat.cast_le.mpr hn
    have h0 := le_max_left (max 1 (Nmin:ℝ)) (max (max A B) (max C D))
    have h1 := le_max_right (max 1 (Nmin:ℝ)) (max (max A B) (max C D))
    have h2 := le_max_left (1:ℝ) (Nmin:ℝ)
    have h3 := le_max_right (1:ℝ) (Nmin:ℝ)
    have h4 := le_max_left (max A B) (max C D)
    have h5 := le_max_right (max A B) (max C D)
    have h6 := le_max_left A B
    have h7 := le_max_right A B
    have h8 := le_max_left C D
    have h9 := le_max_right C D
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hn0pos : 0 < n0 := by
    have hh := (hlarge n0 le_rfl).1
    exact_mod_cast (show (0:ℝ) < n0 by linarith)
  refine ⟨ε,n0,hε,hn0pos,?_⟩
  intro n hn
  obtain ⟨hn1,hN,hA,hB,hC,hD⟩ := hlarge n hn
  let l := ⌊τ*(n:ℝ)⌋₊
  have hfloor : (l:ℝ) ≤ τ*(n:ℝ) := Nat.floor_le (by positivity)
  have hceil : τ*(n:ℝ) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hτn : 2 ≤ τ*(n:ℝ) := by
    have hh := (div_le_iff₀ hτ).1 hA
    nlinarith
  have hlower : τ*(n:ℝ)/2 ≤ (l:ℝ) := by linarith
  have hln : l ≤ n := by
    have hh : (l:ℝ) ≤ n := by nlinarith
    exact_mod_cast hh
  have hsepconst : Real.log 128 ≤ κ*τ*(n:ℝ)*Real.log 2/4 := by
    have hh := (div_le_iff₀ (by positivity : 0 < κ*τ*Real.log 2)).1 hB
    nlinarith
  have hbudgetconst : Real.log (4000000*(64:ℝ)^5)+12*Real.log 2 ≤
      γ*(n:ℝ)*Real.log 2/2 := by
    have hh := (div_le_iff₀ (mul_pos hγ hlog)).1 hC
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hlogconst : Real.log 655+2*Real.log 2 ≤ κ*(n:ℝ)*Real.log 2 := by
    have hh := (div_le_iff₀ (mul_pos hκ hlog)).1 hD
    nlinarith
  have hxn : 0 ≤ (n:ℝ)*Real.log 2 := by positivity
  have hNnat : Nmin ≤ n := by exact_mod_cast hN
  refine ⟨l,hln,by omega,?_,?_,?_⟩
  · have he := mul_le_mul_of_nonneg_right heκ hxn
    have hl := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 2*κ*Real.log 2 by positivity)
    nlinarith
  · have he := mul_le_mul_of_nonneg_right heγ hxn
    have hl := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 6*Real.log 2 by positivity)
    have hnR : ((n+2*l+10:ℕ):ℝ) = (n:ℝ)+2*(l:ℝ)+10 := by norm_cast
    rw [hnR]
    have hmore : 0 ≤ γ*(2*(l:ℝ)+10)*Real.log 2 := by positivity
    have hgn : 0 ≤ γ*(n:ℝ)*Real.log 2 := by positivity
    have hsum : 30*ε*(n:ℝ)*Real.log 2+6*(l:ℝ)*Real.log 2 ≤
        (γ/4)*((n:ℝ)*Real.log 2) := by
      calc
        _ ≤ 30*ε*(n:ℝ)*Real.log 2+6*τ*(n:ℝ)*Real.log 2 := by nlinarith only [hl]
        _ = (30*ε+6*τ)*((n:ℝ)*Real.log 2) := by ring
        _ ≤ _ := he
    calc
      _ = (Real.log (4000000*(64:ℝ)^5)+12*Real.log 2)+
          (30*ε*(n:ℝ)*Real.log 2+6*(l:ℝ)*Real.log 2) := by ring
      _ ≤ γ*(n:ℝ)*Real.log 2/2+(γ/4)*((n:ℝ)*Real.log 2) := add_le_add hbudgetconst hsum
      _ ≤ γ*(n:ℝ)*Real.log 2 := by nlinarith only [hgn]
      _ ≤ γ*((n:ℝ)+2*(l:ℝ)+10)*Real.log 2 := by nlinarith only [hmore]
  · have hl := mul_le_mul_of_nonneg_left hfloor hlog.le
    have ht := mul_le_mul_of_nonneg_right htκ hxn
    have hnR : ((n+2*l+10:ℕ):ℝ) = (n:ℝ)+2*(l:ℝ)+10 := by norm_cast
    rw [hnR]
    have hκ0 : 0 ≤ 1-κ := by linarith
    have hmore : 0 ≤ (1-κ)*(2*(l:ℝ)+10)*Real.log 2 := by positivity
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarWeakParameters
section
namespace OAI
namespace Falconer
 theorem planar_weak_parameters {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (Nmin : ℕ) :
    ∃ ε : ℝ, ∃ n0 : ℕ, 0 < ε ∧ 0 < n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∃ l : ℕ, l ≤ n ∧ Nmin ≤ n+2*l+10 ∧
      let W := Real.exp (ε*(n:ℝ)*Real.log 2)
      let M := (2:ℝ)^(l+2)
      let r := (1/2:ℝ)^l
      let S := Real.exp (γ*((n+2*l+10:ℕ):ℝ)*Real.log 2)
      1 ≤ W ∧ 1 ≤ M ∧ 0 < r ∧ r ≤ 1 ∧ (1/2:ℝ)^n ≤ r ∧
        W*r^(2*κ) ≤ (W⁻¹)^6/128 ∧ 4000000*(64*W^6)^5*M^6 ≤ S ∧
        ∀ P : ℝ, 0 < P → Real.log P ≤ (1-4*κ)*(n:ℝ)*Real.log 2 →
          Real.log (655*M*P) ≤ (1-κ)*((n+2*l+10:ℕ):ℝ)*Real.log 2 := by
  obtain ⟨ε,n0,hε,hn0,hdepth⟩ := planar_weak_depth hγ hκ hκ1 Nmin
  refine ⟨ε,n0,hε,hn0,?_⟩
  intro n hn
  obtain ⟨l,hln,hN,hsep,hbudget,hlog⟩ := hdepth n hn
  let W := Real.exp (ε*(n:ℝ)*Real.log 2)
  let M := (2:ℝ)^(l+2)
  let r := (1/2:ℝ)^l
  let S := Real.exp (γ*((n+2*l+10:ℕ):ℝ)*Real.log 2)
  have hW : 0 < W := Real.exp_pos _
  have hM : 0 < M := by dsimp [M]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hWlog : Real.log W = ε*(n:ℝ)*Real.log 2 := Real.log_exp _
  have hMlog : Real.log M = ((l:ℝ)+2)*Real.log 2 := by
    dsimp [M]
    rw [Real.log_pow]
    push_cast
    rfl
  have hrlog : Real.log r = -(l:ℝ)*Real.log 2 := by
    dsimp [r]
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
    ring
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hscale : (1/2:ℝ)^n ≤ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) hln
  refine ⟨l,hln,hN,hW1,hM1,hr,hr1,hscale,?_,?_,?_⟩
  · apply (Real.log_le_log_iff (mul_pos hW (Real.rpow_pos_of_pos hr _)) (by positivity)).1
    change Real.log (W*r^(2*κ)) ≤ Real.log ((W⁻¹)^6/128)
    have hleft : Real.log (W*r^(2*κ)) = Real.log W+2*κ*Real.log r := by
      rw [Real.log_mul hW.ne' (Real.rpow_pos_of_pos hr _).ne',Real.log_rpow hr]
    have hright : Real.log ((W⁻¹)^6/128) = -6*Real.log W-Real.log 128 := by
      rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,Real.log_inv]
      norm_num
    rw [hleft,hright,hWlog,hrlog]
    nlinarith only [hsep]
  · apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    change Real.log (4000000*(64*W^6)^5*M^6) ≤ _
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
      hWlog,hMlog,Real.log_exp]
    have hc : Real.log (4000000*(64:ℝ)^5) = Real.log 4000000+5*Real.log 64 := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      norm_num
    rw [hc] at hbudget
    exact (le_of_eq (by ring)).trans (hbudget.trans_eq (by ring))
  · intro P hP hPlog
    rw [Real.log_mul (mul_ne_zero (by norm_num) hM.ne') hP.ne',
      Real.log_mul (by norm_num) hM.ne',hMlog]
    linarith only [hlog,hPlog]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteFamilyOverlap
section
namespace OAI
namespace Falconer
 theorem finite_membership_sum {β : Type*} [DecidableEq β]
    (U S : Finset β) (hS : S ⊆ U) :
    (∑ x ∈ U, if x ∈ S then (1 : ℝ) else 0) = S.card := by
  have he : U.filter (fun x => x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hx => hS hx)
  rw [Finset.sum_boole,he]
 theorem finite_family_overlap_moment {α β : Type*} [DecidableEq β]
    (I : Finset α) (U : Finset β) (A : α → Finset β)
    (hsub : ∀ i ∈ I, A i ⊆ U) :
    (∑ i ∈ I, ((A i).card : ℝ))^2 ≤
      (U.card : ℝ)*(∑ i ∈ I, ∑ j ∈ I, ((A i ∩ A j).card : ℝ)) := by
  classical
  let d := fun x => ∑ i ∈ I, if x ∈ A i then (1 : ℝ) else 0
  have htotal : ∑ x ∈ U, d x = ∑ i ∈ I, ((A i).card : ℝ) := by
    dsimp [d]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => finite_membership_sum U (A i) (hsub i hi)
  have hsquare : (∑ x ∈ U, (d x)^2) =
      ∑ i ∈ I, ∑ j ∈ I, ((A i ∩ A j).card : ℝ) := by
    calc
      _ = ∑ x ∈ U, ∑ i ∈ I, ∑ j ∈ I,
          (if x ∈ A i then (1 : ℝ) else 0)*(if x ∈ A j then 1 else 0) := by
        simp only [d,pow_two,Finset.sum_mul_sum]
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U,
          (if x ∈ A i then (1 : ℝ) else 0)*(if x ∈ A j then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j _
        have he (x : β) :
            (if x ∈ A i then (1 : ℝ) else 0)*(if x ∈ A j then 1 else 0) =
            if x ∈ A i ∩ A j then 1 else 0 := by
          by_cases hx : x ∈ A i <;> by_cases hy : x ∈ A j <;> simp [hx,hy]
        simp_rw [he]
        exact finite_membership_sum U _ fun x hx => hsub i hi (Finset.mem_inter.mp hx).1
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) d
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,htotal,hsquare] using hCS
 theorem finite_family_common_row {α β : Type*} [DecidableEq β]
    (I : Finset α) (U : Finset β) (A : α → Finset β)
    (hI : I.Nonempty) (hU : U.Nonempty) {m : ℝ} (hm : 0 < m)
    (hsub : ∀ i ∈ I, A i ⊆ U) (hsize : ∀ i ∈ I, m ≤ ((A i).card : ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      (m^2/(U.card : ℝ))*(I.card : ℝ) ≤ 2*(U.card : ℝ)*(J.card : ℝ) ∧
      ∀ j ∈ J, m^2/(2*(U.card : ℝ)) ≤ ((A i₀ ∩ A j).card : ℝ) := by
  classical
  have hIpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hUpos : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  let w := fun i => ∑ j ∈ I, ((A i ∩ A j).card : ℝ)
  obtain ⟨i₀,hi₀,hmax⟩ := I.exists_max_image w hI
  have hsum : m*(I.card : ℝ) ≤ ∑ i ∈ I, ((A i).card : ℝ) := by
    calc
      _ = ∑ _i ∈ I, m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hsize
  have hmoment := finite_family_overlap_moment I U A hsub
  have hmaxsum : (∑ i ∈ I, w i) ≤ (I.card : ℝ)*w i₀ := by
    calc
      _ ≤ ∑ _i ∈ I, w i₀ := Finset.sum_le_sum fun i hi => hmax i hi
      _ = _ := by simp
  have hlower : (m*(I.card : ℝ))^2 ≤ (U.card : ℝ)*((I.card : ℝ)*w i₀) := by
    exact (pow_le_pow_left₀ (mul_pos hm hIpos).le hsum 2).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left hmaxsum hUpos.le))
  have hw : (m^2/(U.card : ℝ))*(I.card : ℝ) ≤ w i₀ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hUpos).2
    apply (mul_le_mul_iff_left₀ hIpos).1
    calc
      _ = (m*(I.card : ℝ))^2 := by ring
      _ ≤ _ := hlower
      _ = _ := by ring
  let J := I.filter fun j => m^2/(2*(U.card : ℝ)) ≤ ((A i₀ ∩ A j).card : ℝ)
  have hp := finite_popular_mass I (fun j => ((A i₀ ∩ A j).card : ℝ))
    (I := (m^2/(U.card : ℝ))*(I.card : ℝ))
    (θ := m^2/(2*(U.card : ℝ))) (L := (U.card : ℝ))
    (by positivity) hw (le_of_eq (by ring))
    (fun j _ => Nat.cast_le.mpr (Finset.card_le_card
      (fun x hx => hsub i₀ hi₀ (Finset.mem_inter.mp hx).1)))
  refine ⟨i₀,hi₀,J,Finset.filter_subset _ _,?_,?_⟩
  · have hh := hp.2
    change (m^2/(U.card : ℝ))*(I.card : ℝ)/2 ≤ (U.card : ℝ)*(J.card : ℝ) at hh
    linarith
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.CommonSliceSelection
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem finite_relative_common_row {α β : Type*} [DecidableEq β]
    (I : Finset α) (U : Finset β) (A : α → Finset β)
    (hI : I.Nonempty) (hU : U.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ i ∈ I, A i ⊆ U) (hsize : ∀ i ∈ I, ρ*(U.card:ℝ) ≤ ((A i).card:ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I, (ρ^2/2)*(I.card:ℝ) ≤ (J.card:ℝ) ∧
      ∀ j ∈ J, (ρ^2/2)*(U.card:ℝ) ≤ ((A i₀ ∩ A j).card:ℝ) := by
  have hUp : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  obtain ⟨i,hi,J,hJI,hJ,hcount⟩ := finite_family_common_row I U A hI hU (mul_pos hρ hUp) hsub hsize
  refine ⟨i,hi,J,hJI,?_,?_⟩
  · have he : (ρ*(U.card:ℝ))^2/(U.card:ℝ) = ρ^2*(U.card:ℝ) := by field_simp
    rw [he] at hJ
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2*(U.card:ℝ))).1
    exact (le_of_eq (by ring)).trans (hJ.trans_eq (by ring))
  · intro j hj
    have he : (ρ*(U.card:ℝ))^2/(2*(U.card:ℝ)) = (ρ^2/2)*(U.card:ℝ) := by field_simp
    simpa only [he] using hcount j hj
 theorem finite_delete_interval {I J : Finset ℝ} (hJI : J ⊆ I) (z r : ℝ) :
    (J.card:ℝ)-scalarBallMass I z r ≤ ((J.filter fun y => r < |y-z|).card:ℝ) := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := J) (p := fun y => |y-z| ≤ r)
  have hsmall : ((J.filter fun y => |y-z| ≤ r).card:ℝ) ≤ scalarBallMass I z r :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hJI))
  have he : (J.filter fun y => ¬ |y-z| ≤ r) = J.filter fun y => r < |y-z| := by
    simp only [not_le]
  rw [he] at hc
  have hcR : ((J.filter fun y => |y-z| ≤ r).card:ℝ)+
      ((J.filter fun y => r < |y-z|).card:ℝ) = (J.card:ℝ) := by exact_mod_cast hc
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SeparatedProjectionBases
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem separated_projection_bases {β : Type*} [DecidableEq β]
    (I : Finset ℝ) (U : Finset β) (A : ℝ → Finset β)
    (hI : I.Nonempty) (hU : U.Nonempty) {ρ r : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r)
    (hsub : ∀ i ∈ I, A i ⊆ U)
    (hsize : ∀ i ∈ I, ρ*(U.card:ℝ) ≤ ((A i).card:ℝ))
    (hball : ∀ z : ℝ, scalarBallMass I z r ≤ (ρ^6/128)*(I.card:ℝ)) :
    ∃ a ∈ I, ∃ b ∈ I, r < |b-a| ∧ b ≠ a ∧ ∃ J ⊆ I,
      (ρ^6/64)*(I.card:ℝ) ≤ (J.card:ℝ) ∧
      ∀ j ∈ J, r < |j-a| ∧ r < |j-b| ∧
        (ρ^4/8)*(U.card:ℝ) ≤ (((A a ∩ A b) ∩ A j).card:ℝ) := by
  classical
  obtain ⟨a,ha,J1,hJ1I,hJ1,hpair1⟩ := finite_relative_common_row I U A hI hU hρ hsub hsize
  let F1 := J1.filter fun y => r < |y-a|
  have hF1I : F1 ⊆ I := (Finset.filter_subset _ _).trans hJ1I
  have hpow : ρ^6 ≤ ρ^2 := pow_le_pow_of_le_one hρ.le hρ1 (by omega)
  have hnear : scalarBallMass I a r ≤ (ρ^2/4)*(I.card:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (show ρ^6/128 ≤ ρ^2/4 by nlinarith [sq_nonneg ρ])
      (Nat.cast_nonneg (α := ℝ) I.card)
    exact (hball a).trans hh
  have hF1count : (ρ^2/4)*(I.card:ℝ) ≤ (F1.card:ℝ) := by
    have hh := finite_delete_interval hJ1I a r
    change (J1.card:ℝ)-scalarBallMass I a r ≤ (F1.card:ℝ) at hh
    nlinarith
  have hF1 : F1.Nonempty := by
    apply Finset.card_pos.mp
    have hp : 0 < (ρ^2/4)*(I.card:ℝ) := mul_pos (by positivity)
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hI))
    exact_mod_cast hp.trans_le hF1count
  let B := fun j => A a ∩ A j
  have hBsub : ∀ j ∈ F1, B j ⊆ U := fun _ _ =>
    Finset.inter_subset_left.trans (hsub a ha)
  have hBsize : ∀ j ∈ F1, (ρ^2/2)*(U.card:ℝ) ≤ ((B j).card:ℝ) :=
    fun j hj => hpair1 j (Finset.mem_filter.mp hj).1
  obtain ⟨b,hb,J2,hJ2F,hJ2,hpair2⟩ := finite_relative_common_row F1 U B hF1 hU
    (by positivity : 0 < ρ^2/2) hBsub hBsize
  have hbI : b ∈ I := hF1I hb
  have hba : r < |b-a| := (Finset.mem_filter.mp hb).2
  have hJ2I : J2 ⊆ I := hJ2F.trans hF1I
  have hJ2count : (ρ^6/32)*(I.card:ℝ) ≤ (J2.card:ℝ) := by
    calc
      _ = ((ρ^2/2)^2/2)*((ρ^2/4)*(I.card:ℝ)) := by ring
      _ ≤ ((ρ^2/2)^2/2)*(F1.card:ℝ) := mul_le_mul_of_nonneg_left hF1count (by positivity)
      _ ≤ _ := hJ2
  let J3 := J2.filter fun y => r < |y-a|
  let J := J3.filter fun y => r < |y-b|
  have hJ3I : J3 ⊆ I := (Finset.filter_subset _ _).trans hJ2I
  have hJI : J ⊆ I := (Finset.filter_subset _ _).trans hJ3I
  have hJcount : (ρ^6/64)*(I.card:ℝ) ≤ (J.card:ℝ) := by
    have h0 := finite_delete_interval hJ2I a r
    have h1 := finite_delete_interval hJ3I b r
    change (J2.card:ℝ)-scalarBallMass I a r ≤ (J3.card:ℝ) at h0
    change (J3.card:ℝ)-scalarBallMass I b r ≤ (J.card:ℝ) at h1
    nlinarith [hball a,hball b]
  have hbaNe : b ≠ a := sub_ne_zero.mp (abs_pos.mp (hr.trans hba))
  refine ⟨a,ha,b,hbI,hba,hbaNe,J,hJI,hJcount,?_⟩
  intro j hj
  obtain ⟨hj3,hjb⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj2,hja⟩ := Finset.mem_filter.mp hj3
  refine ⟨hja,hjb,?_⟩
  have hh := hpair2 j hj2
  have he : B b ∩ B j = (A a ∩ A b) ∩ A j := by
    ext x
    simp only [B,Finset.mem_inter]
    tauto
  rw [he] at hh
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonProjectionConfiguration
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem common_projection_configuration {δ t K ρ r : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r)
    (I : Finset ℝ) (U : Finset (Space 2)) (A : ℝ → Finset (Space 2))
    (hI : I.Nonempty) (hU : U.Nonempty)
    (hsub : ∀ i ∈ I, A i ⊆ U)
    (hsize : ∀ i ∈ I, ρ*(U.card:ℝ) ≤ ((A i).card:ℝ))
    (hball : ∀ z : ℝ, scalarBallMass I z r ≤ (ρ^6/128)*(I.card:ℝ))
    (hUreg : NormalizedFiniteBallBound δ t K U)
    (P : ℕ) (hproj : ∀ i ∈ I, (projectionCells δ i (A i)).card ≤ P) :
    ∃ a ∈ I, ∃ b ∈ I, r < |b-a| ∧ b ≠ a ∧ ∃ J ⊆ I,
      J.Nonempty ∧ (ρ^6/64)*(I.card:ℝ) ≤ (J.card:ℝ) ∧
      let V := A a ∩ A b
      V.Nonempty ∧ V ⊆ U ∧ (U.card:ℝ) ≤ (8/ρ^4)*(V.card:ℝ) ∧
      NormalizedFiniteBallBound δ t (K*(8/ρ^4)) V ∧
      (projectionCells δ a V).card ≤ P ∧ (projectionCells δ b V).card ≤ P ∧
      ∀ j ∈ J, r < |j-a| ∧ r < |j-b| ∧
        (ρ^4/8)*(V.card:ℝ) ≤ ((V ∩ A j).card:ℝ) ∧
        (projectionCells δ j (V ∩ A j)).card ≤ P := by
  classical
  obtain ⟨a,ha,b,hb,hab,hba,J,hJI,hJsize,htriple⟩ :=
    separated_projection_bases I U A hI hU hρ hρ1 hr hsub hsize hball
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    have hp : 0 < (ρ^6/64)*(I.card:ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr hI.card_pos)
    exact_mod_cast hp.trans_le hJsize
  let V := A a ∩ A b
  have hVU : V ⊆ U := Finset.inter_subset_left.trans (hsub a ha)
  obtain ⟨j,hj⟩ := hJ
  have hVlower : (ρ^4/8)*(U.card:ℝ) ≤ (V.card:ℝ) :=
    (htriple j hj).2.2.trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
  have hV : V.Nonempty := by
    apply Finset.card_pos.mp
    have hp : 0 < (ρ^4/8)*(U.card:ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr hU.card_pos)
    exact_mod_cast hp.trans_le hVlower
  have hVUsize : (U.card:ℝ) ≤ (8/ρ^4)*(V.card:ℝ) := by
    have hpos : 0 < ρ^4 := by positivity
    have hh := mul_le_mul_of_nonneg_left hVlower (show 0 ≤ 8/ρ^4 by positivity)
    have he : (8/ρ^4)*((ρ^4/8)*(U.card:ℝ)) = (U.card:ℝ) := by field_simp
    rwa [he] at hh
  refine ⟨a,ha,b,hb,hab,hba,J,hJI,⟨j,hj⟩,hJsize,hV,hVU,hVUsize,
    normalized_finite_ball_bound_subset hδ hK hVU hVUsize hUreg,?_,?_,?_⟩
  · exact (Finset.card_le_card (projectionCells_mono δ a Finset.inter_subset_left)).trans (hproj a ha)
  · exact (Finset.card_le_card (projectionCells_mono δ b Finset.inter_subset_right)).trans (hproj b hb)
  · intro j hj
    obtain ⟨hja,hjb,hcard⟩ := htriple j hj
    refine ⟨hja,hjb,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hVU))
        (show 0 ≤ ρ^4/8 by positivity)).trans hcard
    · exact (Finset.card_le_card (projectionCells_mono δ j Finset.inter_subset_right)).trans (hproj j (hJI hj))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonProjectionLosses
section
namespace OAI
namespace Falconer
 theorem common_projection_losses {W : ℝ} (hW : 1 ≤ W) :
    let ρ := W⁻¹
    let Z := 64*W^6
    0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ Z ∧ W ≤ Z ∧ W*(8/ρ^4) ≤ Z ∧
      64/ρ^6 = Z ∧ 0 < ρ^4/8 ∧ (ρ^4/8)⁻¹ ≤ Z := by
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hρ : 0 < W⁻¹ := inv_pos.mpr hWpos
  have hρ1 : W⁻¹ ≤ 1 := (inv_le_one₀ hWpos).2 hW
  have h6 : 1 ≤ W^6 := one_le_pow₀ hW
  have hW6 : W ≤ W^6 := by simpa only [pow_one] using pow_le_pow_right₀ hW (show 1 ≤ (6:ℕ) by omega)
  have hW5 : W^5 ≤ W^6 := pow_le_pow_right₀ hW (by omega)
  have hW4 : W^4 ≤ W^6 := pow_le_pow_right₀ hW (by omega)
  have he4 : 8/(W⁻¹)^4 = 8*W^4 := by field_simp
  have he6 : 64/(W⁻¹)^6 = 64*W^6 := by field_simp
  have hei : ((W⁻¹)^4/8)⁻¹ = 8*W^4 := by field_simp
  refine ⟨hρ,hρ1,by nlinarith,by nlinarith,?_,he6,by positivity,?_⟩
  · rw [he4]
    have he : W*(8*W^4) = 8*W^5 := by ring
    rw [he]
    nlinarith
  · rw [hei]
    nlinarith
 theorem common_projection_direction_count {ρ : ℝ} (hρ : 0 < ρ)
    (I J : Finset ℝ) (hcount : (ρ^6/64)*(I.card:ℝ) ≤ (J.card:ℝ)) :
    (I.card:ℝ) ≤ (64/ρ^6)*(J.card:ℝ) := by
  have hh := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 64/ρ^6 by positivity)
  have he : (64/ρ^6)*((ρ^6/64)*(I.card:ℝ)) = (I.card:ℝ) := by field_simp
  rwa [he] at hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionRatioGeometry
section
namespace OAI
namespace Falconer
public noncomputable def projectionRatio (a b y : ℝ) : ℝ := (y-a)/(b-y)
 theorem projectionRatio_difference {a b y z : ℝ} (hy : y ≠ b) (hz : z ≠ b) :
    (projectionRatio a b y-projectionRatio a b z)*(b-y)*(b-z) = (b-a)*(y-z) := by
  have hy' : b-y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hz' : b-z ≠ 0 := sub_ne_zero.mpr hz.symm
  unfold projectionRatio
  field_simp
  ring
 theorem projectionRatio_injOn {a b : ℝ} (hab : b ≠ a) :
    Set.InjOn (projectionRatio a b) {y : ℝ | y ≠ b} := by
  intro y hy z hz he
  have hh := projectionRatio_difference (a := a) hy hz
  rw [he,sub_self,zero_mul,zero_mul] at hh
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hba)
 theorem projectionRatio_inverse_bound {a b y z : ℝ} (hab : b ≠ a)
    (hy : y ≠ b) (hz : z ≠ b) (hb : |b| ≤ 1) (hy1 : |y| ≤ 1) (hz1 : |z| ≤ 1) :
    |y-z| ≤ (4/|b-a|)*|projectionRatio a b y-projectionRatio a b z| := by
  have hsep : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hby : |b-y| ≤ 2 := (abs_sub b y).trans (by linarith)
  have hbz : |b-z| ≤ 2 := (abs_sub b z).trans (by linarith)
  have hh := congrArg abs (projectionRatio_difference (a := a) hy hz)
  simp only [abs_mul] at hh
  have hp : |b-y| * |b-z| ≤ 4 := by nlinarith [abs_nonneg (b-y),abs_nonneg (b-z)]
  have hm := mul_le_mul_of_nonneg_left hp (abs_nonneg (projectionRatio a b y-projectionRatio a b z))
  have hnum : |y-z| * |b-a| ≤ 4*|projectionRatio a b y-projectionRatio a b z| := by nlinarith
  have he : (4/|b-a|)*|projectionRatio a b y-projectionRatio a b z| =
      (4*|projectionRatio a b y-projectionRatio a b z|)/|b-a| := by ring
  rw [he]
  exact (le_div_iff₀ hsep).2 hnum
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionRatioBounds
section
namespace OAI
namespace Falconer
 theorem projectionRatio_normalizing_bound {a b y M : ℝ} (hy : y ≠ b)
    (hM : 1 ≤ M) (hc : |projectionRatio a b y| ≤ M) :
    |((b-a)/(b-y))/4| ≤ M := by
  have hby : b-y ≠ 0 := sub_ne_zero.mpr hy.symm
  have he : (b-a)/(b-y) = 1+projectionRatio a b y := by
    unfold projectionRatio
    field_simp
    ring
  rw [he,abs_div]
  norm_num
  have hh := abs_add_le (1:ℝ) (projectionRatio a b y)
  norm_num at hh
  linarith
 theorem projectionRatio_ne_pole {a b y : ℝ} (hc : projectionRatio a b y ≠ 0) : y ≠ b := by
  intro h
  subst y
  simp only [projectionRatio,sub_self,div_zero] at hc
  exact hc rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerFivePaths
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
public abbrev IntegerFivePath := Σ _b : ℤ, IntegerPath
public noncomputable def integerFivePaths (A B G : Finset ℤ) (e : ℤ → ℤ → Prop)
    (a c : ℤ) : Finset IntegerFivePath :=
  (G.filter fun b => e a b).sigma fun b => integerFourPaths A B e b c
public def integerFiveSums (a c : ℤ) (p : IntegerFivePath) : ℤ × ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (a+p.1,integerPathSums p.1 c p.2)
theorem integerFiveSums_alternating (a c : ℤ) (p : IntegerFivePath) :
    (integerFiveSums a c p).1-(integerFiveSums a c p).2.1.1+
      (integerFiveSums a c p).2.1.2-(integerFiveSums a c p).2.2.1+
      (integerFiveSums a c p).2.2.2 = a+c := by
  dsimp [integerFiveSums,integerPathSums]
  ring
theorem integerFiveSums_injective (a c : ℤ) : Function.Injective (integerFiveSums a c) := by
  rintro ⟨b,p⟩ ⟨d,q⟩ he
  have hb := congrArg Prod.fst he
  change a+b = a+d at hb
  have hbd : b = d := add_left_cancel hb
  subst d
  have hp := congrArg Prod.snd he
  have hpq : p = q := integerPathSums_injective b c hp
  subst q
  rfl
theorem integerFiveSums_mem (A B C G : Finset ℤ) (e : ℤ → ℤ → Prop)
    (hGB : G ⊆ B) (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → a+b ∈ C)
    {a c : ℤ} (ha : a ∈ A) (hc : c ∈ B) {p : IntegerFivePath}
    (hp : p ∈ integerFivePaths A B G e a c) :
    integerFiveSums a c p ∈ C ×ˢ ((C ×ˢ C) ×ˢ (C ×ˢ C)) := by
  obtain ⟨hb,hpath⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hbG,he⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_product.mpr ⟨hlabels a ha _ (hGB hbG) he,
    integerPathSums_mem A B C e hlabels (hGB hbG) hc hpath⟩
theorem integerFivePaths_lower (A B G : Finset ℤ) (e : ℤ → ℤ → Prop)
    {a c : ℤ} {m k : ℝ} (hk : 0 ≤ k)
    (hdegree : m ≤ ((G.filter fun b => e a b).card : ℝ))
    (hfour : ∀ b ∈ G, k ≤ ((integerFourPaths A B e b c).card : ℝ)) :
    m*k ≤ ((integerFivePaths A B G e a c).card : ℝ) := by
  calc
    _ ≤ ((G.filter fun b => e a b).card : ℝ)*k := mul_le_mul_of_nonneg_right hdegree hk
    _ = ∑ _b ∈ G.filter (fun b => e a b), k := by simp
    _ ≤ ∑ b ∈ G.filter (fun b => e a b), ((integerFourPaths A B e b c).card : ℝ) :=
      Finset.sum_le_sum fun b hb => hfour b (Finset.mem_filter.mp hb).1
    _ = _ := by simp only [integerFivePaths,Finset.card_sigma,Nat.cast_sum]
theorem five_path_sum_bound (A B C X G : Finset ℤ) (e : ℤ → ℤ → Prop)
    (hXA : X ⊆ A) (hGB : G ⊆ B)
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → a+b ∈ C)
    {k : ℝ} (hpaths : ∀ a ∈ X, ∀ c ∈ G, k ≤ (integerFivePaths A B G e a c).card) :
    ((X+G).card : ℝ)*k ≤ (C.card : ℝ)^5 := by
  have hex (z : ℤ) : ∃ a c : ℤ, z ∈ X+G → a ∈ X ∧ c ∈ G ∧ a+c = z := by
    by_cases hz : z ∈ X+G
    · obtain ⟨a,ha,c,hc,he⟩ := Finset.mem_add.mp hz
      exact ⟨a,c,fun _ => ⟨ha,hc,he⟩⟩
    · exact ⟨0,0,fun h => False.elim (hz h)⟩
  choose a c hac using hex
  let W := (X+G).sigma fun z => integerFivePaths A B G e (a z) (c z)
  let code : (Σ _z : ℤ, IntegerFivePath) → ℤ × ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun p => integerFiveSums (a p.1) (c p.1) p.2
  let V : Finset (ℤ × ((ℤ × ℤ) × (ℤ × ℤ))) := C ×ˢ ((C ×ˢ C) ×ˢ (C ×ˢ C))
  have hlower : ((X+G).card : ℝ)*k ≤ (W.card : ℝ) := by
    calc
      _ = ∑ _z ∈ X+G, k := by simp
      _ ≤ ∑ z ∈ X+G, ((integerFivePaths A B G e (a z) (c z)).card : ℝ) :=
        Finset.sum_le_sum fun z hz => hpaths _ (hac z hz).1 _ (hac z hz).2.1
      _ = _ := by simp only [W,Finset.card_sigma,Nat.cast_sum]
  have hmap : Set.MapsTo code (W : Set (Σ _z : ℤ, IntegerFivePath))
      (V : Set (ℤ × ((ℤ × ℤ) × (ℤ × ℤ)))) := by
    intro p hp
    obtain ⟨hz,hp⟩ := Finset.mem_sigma.mp hp
    exact integerFiveSums_mem A B C G e hGB hlabels (hXA (hac p.1 hz).1)
      (hGB (hac p.1 hz).2.1) hp
  have hinj : Set.InjOn code (W : Set (Σ _z : ℤ, IntegerFivePath)) := by
    rintro ⟨z,p⟩ hp ⟨w,q⟩ hq he
    have hz := (Finset.mem_sigma.mp hp).1
    have hw := (Finset.mem_sigma.mp hq).1
    have hd := congrArg (fun t : ℤ × ((ℤ × ℤ) × (ℤ × ℤ)) =>
      t.1-t.2.1.1+t.2.1.2-t.2.2.1+t.2.2.2) he
    change (integerFiveSums (a z) (c z) p).1-(integerFiveSums (a z) (c z) p).2.1.1+
        (integerFiveSums (a z) (c z) p).2.1.2-(integerFiveSums (a z) (c z) p).2.2.1+
        (integerFiveSums (a z) (c z) p).2.2.2 =
      (integerFiveSums (a w) (c w) q).1-(integerFiveSums (a w) (c w) q).2.1.1+
        (integerFiveSums (a w) (c w) q).2.1.2-(integerFiveSums (a w) (c w) q).2.2.1+
        (integerFiveSums (a w) (c w) q).2.2.2 at hd
    rw [integerFiveSums_alternating,integerFiveSums_alternating,
      (hac z hz).2.2,(hac w hw).2.2] at hd
    subst w
    have hpq : p = q := integerFiveSums_injective (a z) (c z) he
    subst q
    rfl
  have hc := Finset.card_le_card_of_injOn code hmap hinj
  dsimp [V] at hc
  simp only [Finset.card_product] at hc
  have hu : (W.card : ℝ) ≤ (C.card : ℝ)^5 := by
    have hc' : (W.card : ℝ) ≤ (C.card : ℝ)*
        (((C.card : ℝ)*(C.card : ℝ))*((C.card : ℝ)*(C.card : ℝ))) := by exact_mod_cast hc
    exact hc'.trans_eq (by ring)
  exact hlower.trans hu
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerMixedRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
theorem integer_mixed_refinement_with_degrees (A B C : Finset ℤ) (e : ℤ → ℤ → Prop)
    (hA : A.Nonempty) (hB : B.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hdense : ρ*(A.card : ℝ)*(B.card : ℝ) ≤
      ∑ a ∈ A, ((integerNeighbors B e a).card : ℝ))
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → a+b ∈ C) :
    ∃ X ⊆ A, ∃ G ⊆ B,
      ρ^2*(A.card : ℝ)/64 ≤ (X.card : ℝ) ∧
      ρ*(B.card : ℝ)/4 ≤ (G.card : ℝ) ∧
      ((X+G).card : ℝ)*(ρ^8*(A.card : ℝ)^2*(B.card : ℝ)^2) ≤
        1048576*(C.card : ℝ)^5 ∧
      ∀ x ∈ X, ρ^2*(G.card:ℝ)/64 ≤ ((G.filter fun b => e x b).card:ℝ) := by
  have hAc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hBc : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  let L : ℝ := ρ^2*(A.card : ℝ)/32
  let u : ℝ := ρ*(B.card : ℝ)/4
  have hL : 0 < L := div_pos (mul_pos (sq_pos_of_pos hρ) hAc) (by norm_num)
  have hu : 0 < u := div_pos (mul_pos hρ hBc) (by norm_num)
  obtain ⟨a,_,G,hGN,hGsize,hpartners⟩ := integer_dense_good_partners A B e hA hB hρ
    hL.le (le_refl L) hdense
  have hGB : G ⊆ B := hGN.trans (Finset.filter_subset _ _)
  have hGc : 0 < (G.card : ℝ) := hu.trans_le hGsize
  have hfour (b : ℤ) (hb : b ∈ G) (c : ℤ) (hc : c ∈ G) :
      u*L^2 ≤ (integerFourPaths A B e b c).card := by
    let V := (integerNeighbors B e a).filter fun v =>
      L ≤ (integerCommonNeighbors A e b v).card ∧ L ≤ (integerCommonNeighbors A e c v).card
    have hVB : V ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hV : u ≤ (V.card : ℝ) := hpartners b hb c hc
    have hlower := integerFourPaths_lower A B V e b c hVB hL.le
      (fun v hv => (Finset.mem_filter.mp hv).2)
    exact (mul_le_mul_of_nonneg_right hV (sq_nonneg L)).trans hlower
  have hcolumn (b : ℤ) (hb : b ∈ G) : L ≤ ((A.filter fun x => e x b).card : ℝ) := by
    let V := (integerNeighbors B e a).filter fun v =>
      L ≤ (integerCommonNeighbors A e b v).card ∧ L ≤ (integerCommonNeighbors A e b v).card
    have hV : 0 < (V.card : ℝ) := hu.trans_le (hpartners b hb b hb)
    have hVnat : 0 < V.card := by exact_mod_cast hV
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hVnat
    have hl := (Finset.mem_filter.mp hv).2.1
    have hsub : integerCommonNeighbors A e b v ⊆ A.filter (fun x => e x b) := by
      intro x hx
      obtain ⟨hx,hxb,_⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,hxb⟩
    exact hl.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  let w : ℤ → ℝ := fun x => ((G.filter fun b => e x b).card : ℝ)
  have htotal : L*(G.card : ℝ) ≤ ∑ x ∈ A, w x := by
    have hsum : (∑ x ∈ A, w x) = ∑ b ∈ G, ((A.filter fun x => e x b).card : ℝ) := by
      have hn := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := A) (t := G) e
      dsimp only [Finset.bipartiteAbove,Finset.bipartiteBelow] at hn
      dsimp only [w]
      exact_mod_cast hn
    rw [hsum]
    calc
      _ = ∑ _b ∈ G, L := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hcolumn
  let θ : ℝ := L*(G.card : ℝ)/(2*(A.card : ℝ))
  have hθ : 0 ≤ θ := div_nonneg (mul_nonneg hL.le hGc.le) (by positivity)
  have hsmall : θ*(A.card : ℝ) ≤ L*(G.card : ℝ)/2 := by
    dsimp [θ]
    field_simp
    rfl
  have hupper (x : ℤ) (_hx : x ∈ A) : w x ≤ (G.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hp := finite_popular_mass A w hθ htotal hsmall hupper
  let X := A.filter fun x => θ ≤ w x
  have hXsize : L/2 ≤ (X.card : ℝ) := by
    have hb : L*(G.card : ℝ)/2 ≤ (G.card : ℝ)*(X.card : ℝ) := hp.2
    nlinarith
  have hpaths (x : ℤ) (hx : x ∈ X) (c : ℤ) (hc : c ∈ G) :
      θ*(u*L^2) ≤ (integerFivePaths A B G e x c).card :=
    integerFivePaths_lower A B G e (mul_nonneg hu.le (sq_nonneg L))
      (Finset.mem_filter.mp hx).2 (fun b hb => hfour b hb c hc)
  have hbound := five_path_sum_bound A B C X G e (Finset.filter_subset _ _) hGB hlabels hpaths
  have hθlower : L*u/(2*(A.card : ℝ)) ≤ θ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGsize hL.le) (by positivity)
  have hcoeff : (ρ^8*(A.card : ℝ)^2*(B.card : ℝ)^2)/1048576 ≤ θ*(u*L^2) := by
    have he : (L*u/(2*(A.card : ℝ)))*(u*L^2) =
        (ρ^8*(A.card : ℝ)^2*(B.card : ℝ)^2)/1048576 := by
      dsimp [L,u]
      field_simp
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_right hθlower (mul_nonneg hu.le (sq_nonneg L))
  have hfinal := (mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg (X+G).card)).trans hbound
  refine ⟨X,Finset.filter_subset _ _,G,hGB,?_,hGsize,?_,?_⟩
  · have he : ρ^2*(A.card : ℝ)/64 = L/2 := by dsimp [L]; ring
    rwa [he]
  · nlinarith
  · intro x hx
    have hh : θ ≤ w x := (Finset.mem_filter.mp hx).2
    have he : θ = ρ^2*(G.card:ℝ)/64 := by
      dsimp [θ,L]
      field_simp
      ring
    rw [he] at hh
    exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ScalarGraphCoding
section
namespace OAI
namespace Falconer
open scoped Classical
theorem scalar_graph_coding_pointwise {δ : ℝ} (hδ : 0 < δ) (A B : Finset ℝ)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ |x-y|)
    (e : ℝ → ℝ → Prop) (C : Finset ℤ)
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → ⌊a/δ⌋+⌊b/δ⌋ ∈ C) :
    ∃ d : ℤ → ℤ → Prop,
      (∑ u ∈ scalarCells δ A, ((integerNeighbors (scalarCells δ B) d u).card : ℝ)) =
        ∑ a ∈ A, ((B.filter fun b => e a b).card : ℝ) ∧
      (∀ u ∈ scalarCells δ A, ∀ v ∈ scalarCells δ B, d u v → u+v ∈ C) ∧
      ∀ a ∈ A, ∀ b ∈ B, d ⌊a/δ⌋ ⌊b/δ⌋ ↔ e a b := by
  classical
  let q : ℝ → ℤ := fun x => ⌊x/δ⌋
  let aInv := Function.invFunOn q (A : Set ℝ)
  let bInv := Function.invFunOn q (B : Set ℝ)
  let d : ℤ → ℤ → Prop := fun u v => e (aInv u) (bInv v)
  have hAi : Set.InjOn q (A : Set ℝ) := scalarCells_injective hδ hAsep
  have hBi : Set.InjOn q (B : Set ℝ) := scalarCells_injective hδ hBsep
  have haInv (a : ℝ) (ha : a ∈ A) : aInv (q a) = a := hAi.leftInvOn_invFunOn ha
  have hbInv (b : ℝ) (hb : b ∈ B) : bInv (q b) = b := hBi.leftInvOn_invFunOn hb
  have hneighbor (a : ℝ) (ha : a ∈ A) :
      integerNeighbors (scalarCells δ B) d (q a) = (B.filter fun b => e a b).image q := by
    ext v
    simp only [integerNeighbors,Finset.mem_filter]
    change (v ∈ B.image q ∧ d (q a) v) ↔ _
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,he⟩
      have he' : e a b := by
        simpa only [d,haInv a ha,hbInv b hb] using he
      exact ⟨b,⟨hb,he'⟩,rfl⟩
    · rintro ⟨b,⟨hb,he⟩,rfl⟩
      refine ⟨⟨b,hb,rfl⟩,?_⟩
      simpa only [d,haInv a ha,hbInv b hb] using he
  have hneighborCard (a : ℝ) (ha : a ∈ A) :
      (integerNeighbors (scalarCells δ B) d (q a)).card = (B.filter fun b => e a b).card := by
    rw [hneighbor a ha]
    exact Finset.card_image_of_injOn (hBi.mono (Finset.filter_subset _ _))
  have hsum : (∑ u ∈ scalarCells δ A, ((integerNeighbors (scalarCells δ B) d u).card : ℝ)) =
      ∑ a ∈ A, ((B.filter fun b => e a b).card : ℝ) := by
    change (∑ u ∈ A.image q, _) = _
    rw [Finset.sum_image hAi]
    exact Finset.sum_congr rfl (fun a ha => by rw [hneighborCard a ha])
  have hlabels' : ∀ u ∈ scalarCells δ A, ∀ v ∈ scalarCells δ B, d u v → u+v ∈ C := by
    intro u hu v hv he
    change u ∈ A.image q at hu
    change v ∈ B.image q at hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    apply hlabels a ha b hb
    simpa only [d,haInv a ha,hbInv b hb] using he
  refine ⟨d,hsum,hlabels',?_⟩
  intro a ha b hb
  change d (q a) (q b) ↔ e a b
  simp only [d,haInv a ha,hbInv b hb]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarMixedRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
theorem scalar_mixed_refinement_with_degrees {δ ρ : ℝ} (hδ : 0 < δ)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ |x-y|)
    (e : ℝ → ℝ → Prop) (D : Finset ℤ) (hρ : 0 < ρ)
    (hdense : ρ*(A.card : ℝ)*(B.card : ℝ) ≤
      ∑ a ∈ A, ((B.filter fun b => e a b).card : ℝ))
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → ⌊(a+b)/δ⌋ ∈ D) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      ρ^2*(A.card : ℝ)/64 ≤ (X.card : ℝ) ∧
      ρ*(B.card : ℝ)/4 ≤ (Y.card : ℝ) ∧
      ((scalarCells δ (X+Y)).card : ℝ)*(ρ^8*(A.card : ℝ)^2*(B.card : ℝ)^2) ≤
        67108864*(D.card : ℝ)^5 ∧
      ∀ x ∈ X, ρ^2*(Y.card:ℝ)/64 ≤ ((Y.filter fun y => e x y).card:ℝ) := by
  classical
  let C := D ∪ D.image (fun z => z-1)
  have hC : (C.card : ℝ) ≤ 2*(D.card : ℝ) := by
    have h := (Finset.card_union_le D (D.image fun z => z-1)).trans
      (Nat.add_le_add_left (Finset.card_image_le (s := D)) D.card)
    have h' : C.card ≤ 2*D.card := by dsimp [C]; omega
    exact_mod_cast h'
  have hlabelC : ∀ a ∈ A, ∀ b ∈ B, e a b → ⌊a/δ⌋+⌊b/δ⌋ ∈ C := by
    intro a ha b hb he
    have hmem := hlabels a ha b hb he
    rw [add_div] at hmem
    rcases floor_add_carry (a/δ) (b/δ) with h | h
    · exact Finset.mem_union_left _ (h ▸ hmem)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⌊a/δ+b/δ⌋,hmem,by omega⟩)
  obtain ⟨d,hsum,hlabels',hpoint⟩ := scalar_graph_coding_pointwise hδ A B hAsep hBsep e C hlabelC
  have hAi := scalarCells_injective hδ hAsep
  have hBi := scalarCells_injective hδ hBsep
  have hAc : (scalarCells δ A).card = A.card := Finset.card_image_of_injOn hAi
  have hBc : (scalarCells δ B).card = B.card := Finset.card_image_of_injOn hBi
  have hdense' : ρ*((scalarCells δ A).card : ℝ)*((scalarCells δ B).card : ℝ) ≤
      ∑ a ∈ scalarCells δ A, ((integerNeighbors (scalarCells δ B) d a).card : ℝ) := by
    rw [hAc,hBc,hsum]
    exact hdense
  obtain ⟨S,hSA,T,hTB,hS,hT,hbound,hdegrees⟩ := integer_mixed_refinement_with_degrees
    (scalarCells δ A) (scalarCells δ B) C d
    (Finset.image_nonempty.mpr hA) (Finset.image_nonempty.mpr hB) hρ hdense' hlabels'
  obtain ⟨X,hXA,hXimage⟩ := Finset.subset_image_iff.mp hSA
  obtain ⟨Y,hYB,hYimage⟩ := Finset.subset_image_iff.mp hTB
  have hXc : X.card = S.card := by
    rw [← hXimage]
    exact (Finset.card_image_of_injOn (hAi.mono hXA)).symm
  have hYc : Y.card = T.card := by
    rw [← hYimage]
    exact (Finset.card_image_of_injOn (hBi.mono hYB)).symm
  have hsumcard := scalarCells_add_card δ X Y
  change (scalarCells δ (X+Y)).card ≤
    2*(X.image (fun x => ⌊x/δ⌋)+Y.image (fun x => ⌊x/δ⌋)).card at hsumcard
  rw [hXimage,hYimage] at hsumcard
  rw [hAc] at hS
  rw [hBc] at hT
  rw [hAc,hBc] at hbound
  refine ⟨X,hXA,Y,hYB,by simpa only [hXc] using hS,by simpa only [hYc] using hT,?_,?_⟩
  · have hsumR : ((scalarCells δ (X+Y)).card : ℝ) ≤ 2*((S+T).card : ℝ) := by
      exact_mod_cast hsumcard
    have hk : 0 ≤ ρ^8*(A.card : ℝ)^2*(B.card : ℝ)^2 := by positivity
    have hb := mul_le_mul_of_nonneg_right hsumR hk
    have hc5 : (C.card : ℝ)^5 ≤ (2*(D.card : ℝ))^5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hC 5
    nlinarith
  · intro x hx
    have hxS : ⌊x/δ⌋ ∈ S := by
      rw [← hXimage]
      exact Finset.mem_image_of_mem _ hx
    have hd := hdegrees ⌊x/δ⌋ hxS
    have he : integerNeighbors T d ⌊x/δ⌋ =
        (Y.filter fun y => e x y).image (fun y => ⌊y/δ⌋) := by
      rw [← hYimage]
      ext v
      constructor
      · intro hv
        obtain ⟨hvT,hvd⟩ := Finset.mem_filter.mp hv
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hvT
        exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,
          (hpoint x (hXA hx) y (hYB hy)).1 hvd⟩,rfl⟩
      · intro hv
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hy,hye⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,
          (hpoint x (hXA hx) y (hYB hy)).2 hye⟩
    change ρ^2*(T.card:ℝ)/64 ≤ ((integerNeighbors T d ⌊x/δ⌋).card:ℝ) at hd
    rw [he,Finset.card_image_of_injOn (hBi.mono ((Finset.filter_subset _ _).trans hYB)),← hYc] at hd
    exact hd
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDilatedRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_dilation_filter {c : ℝ} (hc : c ≠ 0) (B : Finset ℝ) (p : ℝ → Prop) :
    (B.image (fun y => c*y)).filter (fun v => p (v/c)) =
      (B.filter p).image (fun y => c*y) := by
  classical
  have he (y : ℝ) : c*y/c = y := by field_simp
  ext v
  constructor
  · intro hv
    obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    rw [he] at hp
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hp⟩,rfl⟩
  · intro hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hy,hp⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,by rwa [he]⟩
 theorem scalar_dilation_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun y : ℝ => c*y) := by
  intro x y h
  have hh := congrArg (fun v => v/c) h
  have he (z : ℝ) : c*z/c = z := by field_simp
  simpa only [he] using hh
 theorem scalar_dilated_refinement {δ ρ c : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hc : c ≠ 0)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|)
    (hBsep : ∀ x ∈ B.image (fun y => c*y), ∀ y ∈ B.image (fun y => c*y), x ≠ y → δ ≤ |x-y|)
    (e : ℝ → ℝ → Prop) (D : Finset ℤ)
    (hdense : ρ*(A.card:ℝ)*(B.card:ℝ) ≤ ∑ a ∈ A, ((B.filter fun b => e a b).card:ℝ))
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → ⌊(a+c*b)/δ⌋ ∈ D) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      ρ^2*(A.card:ℝ)/64 ≤ (X.card:ℝ) ∧ ρ*(B.card:ℝ)/4 ≤ (Y.card:ℝ) ∧
      ((scalarCells δ (X+Y.image (fun y => c*y))).card:ℝ)*(ρ^8*(A.card:ℝ)^2*(B.card:ℝ)^2) ≤
        67108864*(D.card:ℝ)^5 ∧
      ∀ x ∈ X, ρ^2*(Y.card:ℝ)/64 ≤ ((Y.filter fun y => e x y).card:ℝ) := by
  classical
  have hinj := scalar_dilation_injective hc
  have he (y : ℝ) : c*y/c = y := by field_simp
  have hcard (V : Finset ℝ) : (V.image (fun y => c*y)).card = V.card :=
    Finset.card_image_of_injective V hinj
  have hcount (V : Finset ℝ) (x : ℝ) :
      ((V.image (fun y => c*y)).filter (fun v => e x (v/c))).card =
        (V.filter fun y => e x y).card := by
    rw [scalar_dilation_filter hc,hcard]
  have hd : ρ*(A.card:ℝ)*((B.image (fun y => c*y)).card:ℝ) ≤
      ∑ a ∈ A, (((B.image (fun y => c*y)).filter fun v => e a (v/c)).card:ℝ) := by
    simp only [hcard,hcount]
    exact hdense
  have hl : ∀ a ∈ A, ∀ v ∈ B.image (fun y => c*y), e a (v/c) → ⌊(a+v)/δ⌋ ∈ D := by
    intro a ha v hv hev
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    rw [he] at hev
    exact hlabels a ha b hb hev
  obtain ⟨X,hXA,V,hVB,hX,hV,hsum,hdegrees⟩ := scalar_mixed_refinement_with_degrees hδ
    A (B.image (fun y => c*y)) hA (hB.image _) hAsep hBsep
    (fun x v => e x (v/c)) D hρ hd hl
  obtain ⟨Y,hYB,hYimage⟩ := Finset.subset_image_iff.mp hVB
  have hYc : V.card = Y.card := by rw [← hYimage,hcard]
  rw [hcard] at hV hsum
  refine ⟨X,hXA,Y,hYB,hX,by simpa only [hYc] using hV,?_,?_⟩
  · simpa only [hYimage] using hsum
  · intro x hx
    have hh := hdegrees x hx
    rw [← hYimage,hcount,hcard] at hh
    exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarWeakRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_refinement_projection_bound {S N D P : ℝ}
    (hS : 0 < S) (hN : 0 < N) (hD : 0 ≤ D) (hcard : D ≤ S*N)
    (hbound : P*((S⁻¹)^8*N^4) ≤ 67108864*D^5) :
    P ≤ 67108864*S^13*N := by
  have hp := pow_le_pow_left₀ hD hcard 5
  have hb : P*((S⁻¹)^8*N^4) ≤ 67108864*(S*N)^5 :=
    hbound.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  calc
    _ ≤ (67108864*(S*N)^5)/((S⁻¹)^8*N^4) :=
      (le_div_iff₀ (by positivity : 0 < (S⁻¹)^8*N^4)).2 hb
    _ = _ := by field_simp
 theorem scalar_dilated_weak_refinement {δ S c : ℝ}
    (hδ : 0 < δ) (hS : 1 ≤ S) (hc : c ≠ 0)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A.card = B.card)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|)
    (hBsep : ∀ x ∈ B.image (fun y => c*y), ∀ y ∈ B.image (fun y => c*y), x ≠ y → δ ≤ |x-y|)
    (e : ℝ → ℝ → Prop) (D : Finset ℤ)
    (hdense : S⁻¹*(A.card:ℝ)*(B.card:ℝ) ≤ ∑ a ∈ A, ((B.filter fun b => e a b).card:ℝ))
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → ⌊(a+c*b)/δ⌋ ∈ D)
    (hcard : (D.card:ℝ) ≤ S*(A.card:ℝ)) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      ((S⁻¹)^2/64)*(A.card:ℝ) ≤ (X.card:ℝ) ∧
      ((S⁻¹)^2/64)*(B.card:ℝ) ≤ (Y.card:ℝ) ∧
      ((scalarCells δ (X+Y.image (fun y => c*y))).card:ℝ) ≤ 67108864*S^13*(A.card:ℝ) ∧
      ∀ x ∈ X, ((S⁻¹)^2/64)*(Y.card:ℝ) ≤ ((Y.filter fun y => e x y).card:ℝ) := by
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  obtain ⟨X,hXA,Y,hYB,hX,hY,hproj,hdegree⟩ := scalar_dilated_refinement
    hδ (inv_pos.mpr hSpos) hc A B hA hB hAsep hBsep e D hdense hlabels
  have hN : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hproj' : ((scalarCells δ (X+Y.image (fun y => c*y))).card:ℝ) ≤
      67108864*S^13*(A.card:ℝ) := by
    rw [← hAB] at hproj
    apply scalar_refinement_projection_bound hSpos hN (Nat.cast_nonneg _) hcard
    exact (le_of_eq (by ring)).trans (hproj.trans_eq (by ring))
  have hρ1 : S⁻¹ ≤ 1 := (inv_le_one₀ hSpos).2 hS
  have hρ0 : 0 ≤ S⁻¹ := (inv_pos.mpr hSpos).le
  have hρ2 : (S⁻¹)^2 ≤ S⁻¹ := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hρ2 (Nat.cast_nonneg (α := ℝ) B.card)
  refine ⟨X,hXA,Y,hYB,?_,?_,hproj',?_⟩
  · nlinarith
  · nlinarith
  · intro x hx
    have hd := hdegree x hx
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarUnbalancedRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_unbalanced_projection_bound {S N P Q D V : ℝ}
    (hS : 0 < S) (hN : 0 < N) (hP : 0 < P) (hD : 0 ≤ D)
    (hcard : D ≤ S*N) (hNP : N ≤ Q*P)
    (hbound : V*((S⁻¹)^8*N^2*P^2) ≤ 67108864*D^5) :
    V ≤ 67108864*S^13*Q^2*N := by
  have hNP2 : N^2 ≤ Q^2*P^2 := by
    have hh := pow_le_pow_left₀ hN.le hNP 2
    nlinarith
  have hcore : V*(S⁻¹)^8 ≤ 67108864*S^5*N*Q^2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos hN) (sq_pos_of_pos hP))).1
    calc
      _ = V*((S⁻¹)^8*N^2*P^2) := by ring
      _ ≤ 67108864*D^5 := hbound
      _ ≤ 67108864*(S*N)^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hcard 5) (by norm_num)
      _ = (67108864*S^5*N^3)*N^2 := by ring
      _ ≤ (67108864*S^5*N^3)*(Q^2*P^2) := mul_le_mul_of_nonneg_left hNP2 (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (67108864*S^5*N*Q^2)/(S⁻¹)^8 :=
      (le_div_iff₀ (by positivity : 0 < (S⁻¹)^8)).2 hcore
    _ = _ := by field_simp
 theorem scalar_dilated_unbalanced_refinement {δ S c Q : ℝ}
    (hδ : 0 < δ) (hS : 1 ≤ S) (hc : c ≠ 0)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : (A.card:ℝ) ≤ Q*(B.card:ℝ))
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|)
    (hBsep : ∀ x ∈ B.image (fun y => c*y), ∀ y ∈ B.image (fun y => c*y), x ≠ y → δ ≤ |x-y|)
    (e : ℝ → ℝ → Prop) (D : Finset ℤ)
    (hdense : S⁻¹*(A.card:ℝ)*(B.card:ℝ) ≤ ∑ a ∈ A, ((B.filter fun b => e a b).card:ℝ))
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → ⌊(a+c*b)/δ⌋ ∈ D)
    (hcard : (D.card:ℝ) ≤ S*(A.card:ℝ)) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      ((S⁻¹)^2/64)*(A.card:ℝ) ≤ (X.card:ℝ) ∧
      ((S⁻¹)^2/64)*(B.card:ℝ) ≤ (Y.card:ℝ) ∧
      ((scalarCells δ (X+Y.image (fun y => c*y))).card:ℝ) ≤ 67108864*S^13*Q^2*(A.card:ℝ) ∧
      ∀ x ∈ X, ((S⁻¹)^2/64)*(Y.card:ℝ) ≤ ((Y.filter fun y => e x y).card:ℝ) := by
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  obtain ⟨X,hXA,Y,hYB,hX,hY,hproj,hdegree⟩ := scalar_dilated_refinement
    hδ (inv_pos.mpr hSpos) hc A B hA hB hAsep hBsep e D hdense hlabels
  have hN : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hP : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hproj' := scalar_unbalanced_projection_bound hSpos hN hP (Nat.cast_nonneg _)
    hcard hAB hproj
  have hρ1 : S⁻¹ ≤ 1 := (inv_le_one₀ hSpos).2 hS
  have hρ0 : 0 ≤ S⁻¹ := (inv_pos.mpr hSpos).le
  have hρ2 : (S⁻¹)^2 ≤ S⁻¹ := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hρ2 (Nat.cast_nonneg (α := ℝ) B.card)
  refine ⟨X,hXA,Y,hYB,?_,?_,hproj',?_⟩
  · nlinarith
  · nlinarith
  · intro x hx
    have hd := hdegree x hx
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRatioTransfer
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_dilation_sum_image (A Y : Finset ℝ) {a b r : ℝ} (h : r*a = b) :
    A.image (fun x => r*x)+Y.image (fun y => b*y) =
      (A+Y.image (fun y => a*y)).image (fun x => r*x) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨x+a*y,Finset.add_mem_add hx
      (Finset.mem_image.mpr ⟨y,hy,rfl⟩),?_⟩
    rw [mul_add,← mul_assoc,h]
  · intro hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    rw [mul_add,← mul_assoc,h]
    exact Finset.add_mem_add (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
 theorem scalar_ratio_transfer {δ a b r L : ℝ} (hδ : 0 < δ)
    (hL : 0 ≤ L) (A B Y : Finset ℝ) (hBA : B ⊆ A)
    (hr : r*a = b) (M : ℕ) (hM : |r| ≤ M)
    (h0 : ((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ) ≤ L)
    (h1 : ((scalarCells δ (B+Y.image (fun y => b*y))).card : ℝ) ≤ L) :
    ((scalarCells δ (A-A.image (fun x => r*x))).card : ℝ)*
      (scalarCells δ B).card*(scalarCells δ (Y.image (fun y => a*y))).card*
      (scalarCells δ (Y.image (fun y => b*y))).card ≤ 512*(2*M+3)*L^4 := by
  have hs : ((scalarCells δ (A.image (fun x => r*x)+Y.image (fun y => b*y))).card : ℝ) ≤
      (2*M+3)*L := by
    rw [scalar_dilation_sum_image A Y hr]
    have hh : ((scalarCells δ ((A+Y.image (fun y => a*y)).image (fun x => r*x))).card : ℝ) ≤
        (2*M+3)*((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ) := by
      exact_mod_cast scalar_dilation_cells hδ (A+Y.image (fun y => a*y)) M hM
    exact hh.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  exact scalar_subset_difference_transfer δ A B (Y.image fun y => b*y)
    (Y.image fun y => a*y) (A.image fun x => r*x) hL (by positivity) hBA h0 h1 hs
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarScaledCard
section
namespace OAI
namespace Falconer
 theorem scalarCells_dilate_inverse {a : ℝ} (ha : a ≠ 0) (Y : Finset ℝ) :
    (Y.image fun y => a*y).image (fun y => a⁻¹*y) = Y := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    simpa only [← mul_assoc,inv_mul_cancel₀ ha,one_mul] using hy
  · intro hz
    refine Finset.mem_image.mpr ⟨a*z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
 theorem scalar_scaled_cells_lower {δ a : ℝ} (hδ : 0 < δ) (ha : a ≠ 0)
    (Y : Finset ℝ) (M : ℕ) (hM : |a⁻¹| ≤ M)
    (hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) :
    (Y.card : ℝ) ≤ (2*M+3)*((scalarCells δ (Y.image (fun y => a*y))).card : ℝ) := by
  have hh := scalar_dilation_cells hδ (Y.image fun y => a*y) M hM
  rw [scalarCells_dilate_inverse ha Y] at hh
  have hcard : (scalarCells δ Y).card = Y.card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ hsep)
  rw [hcard] at hh
  exact_mod_cast hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRatioCard
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_ratio_card_bound {δ a b r L : ℝ} (hδ : 0 < δ)
    (hL : 0 ≤ L) (ha : a ≠ 0) (hb : b ≠ 0)
    (A B Y : Finset ℝ) (hBA : B ⊆ A)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hr : r*a = b) (M R : ℕ) (haM : |a⁻¹| ≤ M) (hbM : |b⁻¹| ≤ M) (hrR : |r| ≤ R)
    (h0 : ((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ) ≤ L)
    (h1 : ((scalarCells δ (B+Y.image (fun y => b*y))).card : ℝ) ≤ L) :
    ((scalarCells δ (A-A.image (fun x => r*x))).card : ℝ)*
      (B.card : ℝ)*(Y.card : ℝ)^2 ≤ 512*(2*R+3)*(2*M+3)^2*L^4 := by
  have hpre := scalar_ratio_transfer hδ hL A B Y hBA hr R hrR h0 h1
  have hBc : (scalarCells δ B).card = B.card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ hBsep)
  rw [hBc] at hpre
  have hYa := scalar_scaled_cells_lower hδ ha Y M haM hYsep
  have hYb := scalar_scaled_cells_lower hδ hb Y M hbM hYsep
  have hYs : (Y.card : ℝ)^2 ≤ ((2*M+3 : ℝ)^2)*
      (scalarCells δ (Y.image (fun y => a*y))).card*
      (scalarCells δ (Y.image (fun y => b*y))).card := by
    have hh := mul_le_mul hYa hYb (Nat.cast_nonneg _) (by positivity)
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  calc
    _ ≤ (((scalarCells δ (A-A.image (fun x => r*x))).card : ℝ)*(B.card : ℝ))*
        (((2*M+3 : ℝ)^2)*(scalarCells δ (Y.image (fun y => a*y))).card*
          (scalarCells δ (Y.image (fun y => b*y))).card) :=
      mul_le_mul_of_nonneg_left hYs (by positivity)
    _ = (2*M+3 : ℝ)^2*(((scalarCells δ (A-A.image (fun x => r*x))).card : ℝ)*
        (B.card : ℝ)*(scalarCells δ (Y.image (fun y => a*y))).card*
          (scalarCells δ (Y.image (fun y => b*y))).card) := by ring
    _ ≤ (2*M+3 : ℝ)^2*(512*(2*R+3)*L^4) :=
      mul_le_mul_of_nonneg_left hpre (by positivity)
    _ = _ := by ring
 theorem scalar_ratio_card_lower {D ρ N V B Y L : ℝ}
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hB : ρ^4*N/2 ≤ B) (hY : ρ^4*V/2 ≤ Y)
    (hpre : D*B*Y^2 ≤ L) : D*ρ^12*N*V^2 ≤ 8*L := by
  have hYsq : (ρ^4*V/2)^2 ≤ Y^2 := pow_le_pow_left₀ (by positivity) hY 2
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ ρ^4*N/2).trans hB
  have hprod := mul_le_mul hB hYsq (by positivity) hB0
  have hd := mul_le_mul_of_nonneg_left hprod hD
  calc
    _ = 8*(D*((ρ^4*N/2)*(ρ^4*V/2)^2)) := by ring
    _ ≤ 8*(D*(B*Y^2)) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = 8*(D*B*Y^2) := by ring
    _ ≤ 8*L := mul_le_mul_of_nonneg_left hpre (by norm_num)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonRectangles
section
namespace OAI
namespace Falconer
 theorem common_rectangular_subsets {α : Type*}
    (I : Finset α) (X Y : Finset ℝ) (A B : α → Finset ℝ)
    (hI : I.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ i ∈ I, A i ⊆ X) (hB : ∀ i ∈ I, B i ⊆ Y)
    (hsizeA : ∀ i ∈ I, ρ*(X.card : ℝ) ≤ ((A i).card : ℝ))
    (hsizeB : ∀ i ∈ I, ρ*(Y.card : ℝ) ≤ ((B i).card : ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      ρ^4*(I.card : ℝ) ≤ 2*(J.card : ℝ) ∧
      ∀ j ∈ J,
        ρ^4*(X.card : ℝ)/2 ≤ ((A i₀ ∩ A j).card : ℝ) ∧
        ρ^4*(Y.card : ℝ)/2 ≤ ((B i₀ ∩ B j).card : ℝ) := by
  classical
  have hXpos : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hYpos : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  let R := fun i => (A i) ×ˢ (B i)
  have hRsub (i) (hi : i ∈ I) : R i ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨hA i hi ha,hB i hi hb⟩
  have hRsize (i) (hi : i ∈ I) : ρ^2*(X.card : ℝ)*(Y.card : ℝ) ≤ ((R i).card : ℝ) := by
    have hh := mul_le_mul (hsizeA i hi) (hsizeB i hi)
      (mul_pos hρ hYpos).le (Nat.cast_nonneg _)
    simpa only [R,Finset.card_product,Nat.cast_mul,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh
  obtain ⟨i₀,hi₀,J,hJI,hJ,hrect⟩ := finite_family_common_row I (X ×ˢ Y) R
    hI (hX.product hY) (by positivity : 0 < ρ^2*(X.card : ℝ)*(Y.card : ℝ)) hRsub hRsize
  have hn : (ρ^2*(X.card : ℝ)*(Y.card : ℝ))^2/((X.card : ℝ)*(Y.card : ℝ)) =
      ρ^4*(X.card : ℝ)*(Y.card : ℝ) := by
    field_simp
  have hnorm : (ρ^2*(X.card : ℝ)*(Y.card : ℝ))^2/(2*((X.card : ℝ)*(Y.card : ℝ))) =
      ρ^4*(X.card : ℝ)*(Y.card : ℝ)/2 := by
    field_simp
  simp only [Finset.card_product,Nat.cast_mul,hn] at hJ
  refine ⟨i₀,hi₀,J,hJI,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (mul_pos hXpos hYpos)).1
    exact (le_of_eq (by ring)).trans (hJ.trans_eq (by ring))
  · intro j hj
    have hh := hrect j hj
    simp only [R,Finset.product_inter_product,Finset.card_product,Nat.cast_mul,hnorm] at hh
    have ha : ((A i₀ ∩ A j).card : ℝ) ≤ (X.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left.trans (hA i₀ hi₀)))
    have hb : ((B i₀ ∩ B j).card : ℝ) ≤ (Y.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left.trans (hB i₀ hi₀)))
    constructor
    · have hx := hh.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
      apply (mul_le_mul_iff_left₀ hYpos).1
      convert hx using 1
      ring
    · have hy := hh.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
      apply (mul_le_mul_iff_left₀ hXpos).1
      convert hy using 1 <;> ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonRatioProjections
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem common_small_ratio_projections {α : Type*} {δ ρ L : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (I : Finset α) (X Y : Finset ℝ) (A B : α → Finset ℝ) (c : α → ℝ)
    (hI : I.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hA : ∀ i ∈ I, A i ⊆ X) (hB : ∀ i ∈ I, B i ⊆ Y)
    (hsizeA : ∀ i ∈ I, ρ*(X.card : ℝ) ≤ ((A i).card : ℝ))
    (hsizeB : ∀ i ∈ I, ρ*(Y.card : ℝ) ≤ ((B i).card : ℝ))
    (M : ℕ) (hc : ∀ i ∈ I, c i ≠ 0 ∧ |c i| ≤ M ∧ |(c i)⁻¹| ≤ M)
    (hproj : ∀ i ∈ I,
      ((scalarCells δ (A i+(B i).image (fun y => c i*y))).card : ℝ) ≤ L) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      ρ^4*(I.card : ℝ) ≤ 2*(J.card : ℝ) ∧
      ∀ j ∈ J,
        ((scalarCells δ (A i₀-(A i₀).image (fun x => (c j/c i₀)*x))).card : ℝ)*
          ρ^12*(X.card : ℝ)*(Y.card : ℝ)^2 ≤
            4096*(2*(M*M)+3)*(2*M+3)^2*L^4 := by
  classical
  obtain ⟨i₀,hi₀,J,hJI,hJ,hoverlap⟩ := common_rectangular_subsets I X Y A B
    hI hX hY hρ hA hB hsizeA hsizeB
  refine ⟨i₀,hi₀,J,hJI,hJ,?_⟩
  intro j hj
  have hjI := hJI hj
  let Xj := A i₀ ∩ A j
  let Yj := B i₀ ∩ B j
  have hXj : Xj ⊆ X := Finset.inter_subset_left.trans (hA i₀ hi₀)
  have hYj : Yj ⊆ Y := Finset.inter_subset_left.trans (hB i₀ hi₀)
  have h0 : ((scalarCells δ (A i₀+Yj.image (fun y => c i₀*y))).card : ℝ) ≤ L :=
    (Nat.cast_le.mpr (Finset.card_le_card (scalarCells_mono δ
      (Finset.add_subset_add (Finset.Subset.refl _) (Finset.image_subset_image
        (show Yj ⊆ B i₀ from Finset.inter_subset_left)))))).trans (hproj i₀ hi₀)
  have h1 : ((scalarCells δ (Xj+Yj.image (fun y => c j*y))).card : ℝ) ≤ L :=
    (Nat.cast_le.mpr (Finset.card_le_card (scalarCells_mono δ
      (Finset.add_subset_add (show Xj ⊆ A j from Finset.inter_subset_right)
        (Finset.image_subset_image (show Yj ⊆ B j from Finset.inter_subset_right)))))).trans (hproj j hjI)
  have hr : |c j/c i₀| ≤ (M*M : ℕ) := by
    rw [div_eq_mul_inv,abs_mul,Nat.cast_mul]
    exact mul_le_mul (hc j hjI).2.1 (hc i₀ hi₀).2.2 (abs_nonneg _) (Nat.cast_nonneg _)
  have ht := scalar_ratio_card_bound hδ hL (hc i₀ hi₀).1 (hc j hjI).1
    (A i₀) Xj Yj (show Xj ⊆ A i₀ from Finset.inter_subset_left)
    (fun x hx y hy hxy => hXsep x (hXj hx) y (hXj hy) hxy)
    (fun x hx y hy hxy => hYsep x (hYj hx) y (hYj hy) hxy)
    (div_mul_cancel₀ (c j) (hc i₀ hi₀).1) M (M*M) (hc i₀ hi₀).2.2 (hc j hjI).2.2 hr h0 h1
  have hh := scalar_ratio_card_lower (by positivity : 0 ≤
      ((scalarCells δ (A i₀-(A i₀).image (fun x => (c j/c i₀)*x))).card : ℝ))
    (Nat.cast_nonneg X.card) (Nat.cast_nonneg Y.card)
    (hoverlap j hj).1 (hoverlap j hj).2 ht
  convert hh using 1
  push_cast
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDifferenceDoubling
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_doubling_of_difference (δ : ℝ) (A : Finset ℝ)
    (hA : A.Nonempty) {K : ℝ}
    (hsmall : ((scalarCells δ (A-A)).card : ℝ) ≤ K*(scalarCells δ A).card) :
    ((scalarCells δ (A+A)).card : ℝ) ≤ 16*K^2*(scalarCells δ A).card := by
  have hAB : ((scalarCells δ (A+(-A))).card : ℝ) ≤ K*(scalarCells δ A).card := by
    simpa only [← sub_eq_add_neg] using hsmall
  have hh := scalar_pluennecke δ A (-A) hA hAB 0 2
  have he : (0 : ℕ) • (-A)-(2 : ℕ) • (-A) = A+A := by
    simp only [zero_nsmul,two_nsmul,zero_sub,neg_add,neg_neg]
  rw [he] at hh
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_add] at hh
  convert hh using 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarProjectionDoubling
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_difference_from_sum {δ a : ℝ} (hδ : 0 < δ) (ha : a ≠ 0)
    (A Y : Finset ℝ) (M : ℕ) (haM : |a⁻¹| ≤ M)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) :
    ((scalarCells δ (A-A)).card : ℝ)*(Y.card : ℝ) ≤
      8*(2*M+3)*((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ)^2 := by
  have hlower := scalar_scaled_cells_lower hδ ha Y M haM hYsep
  have ht : ((scalarCells δ (A-A)).card : ℝ)*
      (scalarCells δ (Y.image (fun y => a*y))).card ≤
      8*((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ)^2 := by
    have hh := scalar_ruzsa_triangle δ A (Y.image fun y => a*y) A
    exact_mod_cast (by simpa only [pow_two,mul_assoc] using hh)
  calc
    _ ≤ ((scalarCells δ (A-A)).card : ℝ)*
        ((2*M+3)*((scalarCells δ (Y.image (fun y => a*y))).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg _)
    _ = (2*M+3 : ℝ)*(((scalarCells δ (A-A)).card : ℝ)*
        (scalarCells δ (Y.image (fun y => a*y))).card) := by ring
    _ ≤ (2*M+3 : ℝ)*(8*((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ)^2) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring
 theorem scalar_doubling_from_projection {δ a K ρ : ℝ} (hδ : 0 < δ)
    (ha : a ≠ 0) (hρ : 0 < ρ)
    (A Y : Finset ℝ) (hA : A.Nonempty) (M : ℕ) (haM : |a⁻¹| ≤ M)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hYsize : ρ*((scalarCells δ A).card : ℝ) ≤ (Y.card : ℝ))
    (hsmall : ((scalarCells δ (A+Y.image (fun y => a*y))).card : ℝ) ≤
      K*(scalarCells δ A).card) :
    ((scalarCells δ (A+A)).card : ℝ) ≤
      (1024*(2*M+3)^2*K^4/ρ^2)*(scalarCells δ A).card := by
  have hAc : 0 < ((scalarCells δ A).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.image_nonempty.mpr hA))
  have hd := scalar_difference_from_sum hδ ha A Y M haM hYsep
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall 2
  have hbound : ((scalarCells δ (A-A)).card : ℝ)*(ρ*(scalarCells δ A).card) ≤
      8*(2*M+3)*(K*((scalarCells δ A).card : ℝ))^2 := by
    calc
      _ ≤ ((scalarCells δ (A-A)).card : ℝ)*(Y.card : ℝ) :=
        mul_le_mul_of_nonneg_left hYsize (Nat.cast_nonneg _)
      _ ≤ _ := hd.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hdiff : ((scalarCells δ (A-A)).card : ℝ) ≤
      (8*(2*M+3)*K^2/ρ)*(scalarCells δ A).card := by
    calc
      _ ≤ (8*(2*M+3)*(K*((scalarCells δ A).card : ℝ))^2)/
          (ρ*(scalarCells δ A).card) := (le_div_iff₀ (mul_pos hρ hAc)).2 hbound
      _ = _ := by field_simp
  have hh := scalar_doubling_of_difference δ A hA hdiff
  convert hh using 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonNormalizedProjections
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem normalize_ratio_product_bound {D C K ρ N A : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hN : 0 < N)
    (hA : ρ*N ≤ A)
    (hbound : D*ρ^12*N*N^2 ≤ C*(K*N)^4) :
    D ≤ (C*K^4/ρ^13)*A := by
  have hd : D ≤ C*K^4/ρ^12*N := by
    calc
      _ ≤ C*(K*N)^4/(ρ^12*N*N^2) :=
        (le_div_iff₀ (by positivity : 0 < ρ^12*N*N^2)).2
          (by simpa only [mul_assoc] using hbound)
      _ = _ := by field_simp
  have hstep := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ C*K^4/ρ^13)
  calc
    _ ≤ C*K^4/ρ^12*N := hd
    _ = (C*K^4/ρ^13)*(ρ*N) := by field_simp
    _ ≤ _ := hstep
 theorem common_normalized_ratio_projections {α : Type*} {δ ρ K : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (I : Finset α) (X Y : Finset ℝ) (A B : α → Finset ℝ) (c : α → ℝ)
    (hI : I.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : X.card = Y.card)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hA : ∀ i ∈ I, A i ⊆ X) (hB : ∀ i ∈ I, B i ⊆ Y)
    (hsizeA : ∀ i ∈ I, ρ*(X.card : ℝ) ≤ ((A i).card : ℝ))
    (hsizeB : ∀ i ∈ I, ρ*(Y.card : ℝ) ≤ ((B i).card : ℝ))
    (M : ℕ) (hc : ∀ i ∈ I, c i ≠ 0 ∧ |c i| ≤ M ∧ |(c i)⁻¹| ≤ M)
    (hproj : ∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => c i*y))).card : ℝ) ≤
      K*(X.card : ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      ρ^4*(I.card : ℝ) ≤ 2*(J.card : ℝ) ∧ (A i₀).Nonempty ∧
      ((scalarCells δ (A i₀+A i₀)).card : ℝ) ≤
        (1024*(2*M+3)^2*K^4/ρ^6)*(scalarCells δ (A i₀)).card ∧
      ∀ j ∈ J,
        ((scalarCells δ (A i₀-(A i₀).image (fun x => (c j/c i₀)*x))).card : ℝ) ≤
          (4096*(2*(M*M)+3)*(2*M+3)^2*K^4/ρ^13)*(scalarCells δ (A i₀)).card := by
  classical
  obtain ⟨i₀,hi₀,J,hJI,hJ,hraw⟩ := common_small_ratio_projections hδ hρ
    (by positivity : 0 ≤ K*(X.card : ℝ)) I X Y A B c hI hX hY hXsep hYsep
    hA hB hsizeA hsizeB M hc hproj
  have hN : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hAi0 : 0 < ((A i₀).card : ℝ) := (mul_pos hρ hN).trans_le (hsizeA i₀ hi₀)
  have hAi : (A i₀).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hAi0)
  have hAc : (scalarCells δ (A i₀)).card = (A i₀).card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ
      (fun x hx y hy hxy => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hxy))
  have hNY : (Y.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hXY.symm
  have hbase : ((scalarCells δ (A i₀+(B i₀).image (fun y => c i₀*y))).card : ℝ) ≤
      (K/ρ)*(scalarCells δ (A i₀)).card := by
    apply (hproj i₀ hi₀).trans
    rw [hAc]
    have hh := mul_le_mul_of_nonneg_left (hsizeA i₀ hi₀) (div_nonneg hK hρ.le)
    calc
      _ = (K/ρ)*(ρ*(X.card : ℝ)) := by field_simp
      _ ≤ _ := hh
  have hBsize : ρ*((scalarCells δ (A i₀)).card : ℝ) ≤ ((B i₀).card : ℝ) := by
    rw [hAc]
    calc
      _ ≤ ρ*(X.card : ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (hA i₀ hi₀))) hρ.le
      _ = ρ*(Y.card : ℝ) := by rw [hNY]
      _ ≤ _ := hsizeB i₀ hi₀
  have hd := scalar_doubling_from_projection hδ (hc i₀ hi₀).1 hρ (A i₀) (B i₀)
    hAi M (hc i₀ hi₀).2.2
    (fun x hx y hy hxy => hYsep x (hB i₀ hi₀ hx) y (hB i₀ hi₀ hy) hxy) hBsize hbase
  refine ⟨i₀,hi₀,J,hJI,hJ,hAi,?_,?_⟩
  · convert hd using 1
    field_simp
  · intro j hj
    have hb := hraw j hj
    rw [hNY] at hb
    have hh := normalize_ratio_product_bound
      (by positivity : 0 ≤ (4096 : ℝ)*(2*(M*M)+3)*(2*M+3)^2)
      hρ hN (hsizeA i₀ hi₀) hb
    rw [hAc]
    exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarSmallSumCover
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_small_sum_cover {δ R z c M K : ℝ} (hδ : 0 < δ)
    (hR : δ ≤ R) (hc : c ≠ 0) (hM : |c⁻¹| ≤ M)
    (F Y : Finset ℝ) (hF : F.Nonempty)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ |x-y|)
    (hlocal : ∀ x ∈ F, |x-z| ≤ R)
    (hsum : ((scalarCells δ (F+Y.image (fun y => c*y))).card:ℝ) ≤ K*(F.card:ℝ)) :
    ∃ Q : Finset ℝ, (Q.card:ℝ) ≤ 2*K ∧
      ∀ y ∈ Y, ∃ q ∈ Q, |y-q| ≤ 4*M*R := by
  classical
  have hcard : (scalarCells δ F).card = F.card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ hsep)
  have hs : ((scalarCells δ (Y.image (fun y => c*y)+F)).card:ℝ) ≤
      K*(scalarCells δ F).card := by
    rwa [add_comm,hcard]
  obtain ⟨D,hD,hDcard,hcover⟩ := scalar_ruzsa_covering hδ _ F hF hs
  refine ⟨D.image (fun d => d/c),?_,?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_image_le (s := D))).trans hDcard
  · intro y hy
    obtain ⟨d,hd,u,hu,v,hv,he⟩ := hcover (c*y) (Finset.mem_image_of_mem _ hy)
    refine ⟨d/c,Finset.mem_image_of_mem _ hd,?_⟩
    have huv : |u-v| ≤ 2*R := by
      have hh := abs_sub_le u z v
      rw [abs_sub_comm z v] at hh
      linarith [hlocal u hu,hlocal v hv]
    have hcy : |c*y-d| ≤ 4*R := by
      have hh := abs_sub_le (c*y) (d+(u-v)) d
      have heq : d+(u-v)-d = u-v := by ring
      rw [heq] at hh
      linarith
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
    have heq : y-d/c = c⁻¹*(c*y-d) := by field_simp
    rw [heq,abs_mul]
    exact (mul_le_mul hM hcy (abs_nonneg _) hM0).trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphDensity
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_graph_density_bound {δ R z c M K Kreg t ρ : ℝ}
    (hδ : 0 < δ) (hR : δ ≤ R) (hc : c ≠ 0) (hM : |c⁻¹| ≤ M)
    (ht : 0 ≤ t) (hKreg : 1 ≤ Kreg)
    (F Y : Finset ℝ) (hF : F.Nonempty) (e : ℝ → ℝ → Prop)
    (G : Finset (Space 2)) (hreg : NormalizedFiniteBallBound δ t Kreg G)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ |x-y|)
    (hlocal : ∀ x ∈ F, |x-z| ≤ R)
    (hdegree : ∀ x ∈ F, ρ*(Y.card:ℝ) ≤ ((Y.filter fun y => e x y).card:ℝ))
    (hgraph : ∀ x ∈ F, ∀ y ∈ Y, e x y → rowPoint x y ∈ G)
    (hsum : ((scalarCells δ (F+Y.image (fun y => c*y))).card:ℝ) ≤ K*(F.card:ℝ)) :
    ρ*(F.card:ℝ)*(Y.card:ℝ) ≤
      2*K*Kreg*((1+4*M)*R)^t*(G.card:ℝ) := by
  obtain ⟨Q,hQ,hcover⟩ := scalar_small_sum_cover hδ hR hc hM F Y hF hsep hlocal hsum
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hR0 : 0 ≤ R := hδ.le.trans hR
  have hδ' : δ ≤ R+4*M*R := by nlinarith
  have hb := scalar_graph_ball_cover F Y Q e G hR0 (by positivity : 0 ≤ 4*M*R)
    hδ' ht hKreg hreg hlocal hcover hgraph
  calc
    _ = ∑ _x ∈ F, ρ*(Y.card:ℝ) := by simp; ring
    _ ≤ ∑ x ∈ F, ((Y.filter fun y => e x y).card:ℝ) := Finset.sum_le_sum hdegree
    _ ≤ (Q.card:ℝ)*Kreg*(R+4*M*R)^t*(G.card:ℝ) := hb
    _ = (Q.card:ℝ)*(Kreg*(R+4*M*R)^t*(G.card:ℝ)) := by ring
    _ ≤ (2*K)*(Kreg*(R+4*M*R)^t*(G.card:ℝ)) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by rw [show R+4*M*R = (1+4*M)*R by ring]; ring
 theorem scalar_graph_density_relative {δ R z c M K Kreg t ρ N L : ℝ}
    (hδ : 0 < δ) (hR : δ ≤ R) (hc : c ≠ 0) (hM : |c⁻¹| ≤ M)
    (ht : 0 ≤ t) (hKreg : 1 ≤ Kreg) (hK : 0 ≤ K) (hN : 0 < N) (hρ : 0 < ρ)
    (F Y : Finset ℝ) (hF : F.Nonempty) (hY : Y.Nonempty) (e : ℝ → ℝ → Prop)
    (G : Finset (Space 2)) (hreg : NormalizedFiniteBallBound δ t Kreg G)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ |x-y|)
    (hlocal : ∀ x ∈ F, |x-z| ≤ R)
    (hdegree : ∀ x ∈ F, ρ*(Y.card:ℝ) ≤ ((Y.filter fun y => e x y).card:ℝ))
    (hgraph : ∀ x ∈ F, ∀ y ∈ Y, e x y → rowPoint x y ∈ G)
    (hsize : (G.card:ℝ) ≤ L*N*(Y.card:ℝ))
    (hsum : ((scalarCells δ (F+Y.image (fun y => c*y))).card:ℝ) ≤ K*N) :
    ((F.card:ℝ)/N)^2 ≤ (2*K*Kreg*L/ρ)*((1+4*M)*R)^t := by
  have hFpos : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hYpos : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  have hs : ((scalarCells δ (F+Y.image (fun y => c*y))).card:ℝ) ≤
      (K*N/(F.card:ℝ))*(F.card:ℝ) := by rwa [div_mul_cancel₀ _ hFpos.ne']
  have hb := scalar_graph_density_bound hδ hR hc hM ht hKreg F Y hF e G hreg
    hsep hlocal hdegree hgraph hs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hKreg0 : 0 ≤ Kreg := zero_le_one.trans hKreg
  have hR0 : 0 ≤ R := hδ.le.trans hR
  have hrad : 0 ≤ ((1+4*M)*R)^t := Real.rpow_nonneg (by positivity) _
  have hm := mul_le_mul_of_nonneg_left hsize
    (show 0 ≤ 2*(K*N/(F.card:ℝ))*Kreg*((1+4*M)*R)^t by positivity)
  have hb' := mul_le_mul_of_nonneg_right (hb.trans hm) hFpos.le
  have heq : (2*(K*N/(F.card:ℝ))*Kreg*((1+4*M)*R)^t*(L*N*(Y.card:ℝ)))*(F.card:ℝ) =
      (2*K*Kreg*L*((1+4*M)*R)^t*N^2)*(Y.card:ℝ) := by field_simp
  rw [heq] at hb'
  have hcore : ρ*(F.card:ℝ)^2 ≤ 2*K*Kreg*L*((1+4*M)*R)^t*N^2 := by
    apply (mul_le_mul_iff_right₀ hYpos).1
    convert hb' using 1 <;> ring
  apply (mul_le_mul_iff_left₀ hρ).1
  have hh : (ρ*(F.card:ℝ)^2)/N^2 ≤ 2*K*Kreg*L*((1+4*M)*R)^t :=
    (div_le_iff₀ (sq_pos_of_pos hN)).2 hcore
  have heL : ρ*((F.card:ℝ)/N)^2 = (ρ*(F.card:ℝ)^2)/N^2 := by ring
  have heR : ρ*((2*K*Kreg*L/ρ)*((1+4*M)*R)^t) =
      2*K*Kreg*L*((1+4*M)*R)^t := by field_simp
  calc
    _ = (ρ*(F.card:ℝ)^2)/N^2 := by rw [mul_comm _ ρ,heL]
    _ ≤ 2*K*Kreg*L*((1+4*M)*R)^t := hh
    _ = _ := by rw [mul_comm _ ρ,heR]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphScalarRegularity
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_graph_ball_bound {δ t c M K Kreg ρ L : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (hc : c ≠ 0) (hM : |c⁻¹| ≤ M)
    (hK : 0 ≤ K) (hKreg : 1 ≤ Kreg) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (X Y : Finset ℝ) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|)
    (e : ℝ → ℝ → Prop) (G : Finset (Space 2))
    (hreg : NormalizedFiniteBallBound δ t Kreg G)
    (hdegree : ∀ x ∈ X, ρ*(Y.card:ℝ) ≤ ((Y.filter fun y => e x y).card:ℝ))
    (hgraph : ∀ x ∈ X, ∀ y ∈ Y, e x y → rowPoint x y ∈ G)
    (hsize : (G.card:ℝ) ≤ L*(X.card:ℝ)*(Y.card:ℝ))
    (hsum : ((scalarCells δ (X+Y.image (fun y => c*y))).card:ℝ) ≤ K*(X.card:ℝ)) :
    ∀ z r : ℝ, δ ≤ r →
      scalarBallMass X z r ≤
        Real.sqrt ((2*K*Kreg*L/ρ)*(1+4*M)^t)*r^(t/2)*(X.card:ℝ) := by
  classical
  intro z r hdr
  let F := X.filter fun x => |x-z| ≤ r
  have hr : 0 < r := hδ.trans_le hdr
  have hXpos : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hKreg0 : 0 ≤ Kreg := zero_le_one.trans hKreg
  let C := (2*K*Kreg*L/ρ)*(1+4*M)^t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnonneg : 0 ≤ Real.sqrt C*r^(t/2) := by positivity
  by_cases hF : F.Nonempty
  · have hFsub : F ⊆ X := Finset.filter_subset _ _
    have hFsum : ((scalarCells δ (F+Y.image (fun y => c*y))).card:ℝ) ≤ K*(X.card:ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image
        (Finset.add_subset_add hFsub (Finset.Subset.refl _))))).trans hsum
    have hrelative := scalar_graph_density_relative hδ hdr hc hM ht hKreg hK hXpos hρ
      F Y hF hY e G hreg
      (fun x hx y hy hne => hsep x (hFsub hx) y (hFsub hy) hne)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hdegree x (hFsub hx)) (fun x hx => hgraph x (hFsub hx)) hsize hFsum
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+4*M) hr.le] at hrelative
    have hrel : ((F.card:ℝ)/(X.card:ℝ))^2 ≤ C*r^t := by
      exact (le_of_eq (by ring)).trans (hrelative.trans_eq (by ring))
    have he : (Real.sqrt C*r^(t/2))^2 = C*r^t := by
      rw [mul_pow,Real.sq_sqrt hC,← Real.rpow_mul_natCast hr.le]
      norm_num
    have hquot : (F.card:ℝ)/(X.card:ℝ) ≤ Real.sqrt C*r^(t/2) := by
      nlinarith
    exact (div_le_iff₀ hXpos).1 hquot
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card:ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CommonRegularReference
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem common_regular_reference {α : Type*} {δ ρ K η t Kreg L : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hK : 0 ≤ K) (hη : 0 < η)
    (ht : 0 ≤ t) (hKreg : 1 ≤ Kreg) (hL : 0 ≤ L)
    (I : Finset α) (X Y : Finset ℝ) (A B : α → Finset ℝ) (c : α → ℝ)
    (hI : I.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : X.card = Y.card)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hA : ∀ i ∈ I, A i ⊆ X) (hB : ∀ i ∈ I, B i ⊆ Y)
    (hsizeA : ∀ i ∈ I, ρ*(X.card:ℝ) ≤ ((A i).card:ℝ))
    (hsizeB : ∀ i ∈ I, ρ*(Y.card:ℝ) ≤ ((B i).card:ℝ))
    (M : ℕ) (hc : ∀ i ∈ I, c i ≠ 0 ∧ |c i| ≤ M ∧ |(c i)⁻¹| ≤ M)
    (hproj : ∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => c i*y))).card:ℝ) ≤
      K*(X.card:ℝ))
    (e : α → ℝ → ℝ → Prop) (G : Finset (Space 2))
    (hreg : NormalizedFiniteBallBound δ t Kreg G)
    (hdegree : ∀ i ∈ I, ∀ x ∈ A i,
      η*((B i).card:ℝ) ≤ (((B i).filter fun y => e i x y).card:ℝ))
    (hgraph : ∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ B i, e i x y → rowPoint x y ∈ G)
    (hGsize : (G.card:ℝ) ≤ L*(X.card:ℝ)*(Y.card:ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      ρ^4*(I.card:ℝ) ≤ 2*(J.card:ℝ) ∧ (A i₀).Nonempty ∧
      ((scalarCells δ (A i₀+A i₀)).card:ℝ) ≤
        (1024*(2*M+3)^2*K^4/ρ^6)*(scalarCells δ (A i₀)).card ∧
      (∀ j ∈ J,
        ((scalarCells δ (A i₀-(A i₀).image (fun x => (c j/c i₀)*x))).card:ℝ) ≤
          (4096*(2*(M*M)+3)*(2*M+3)^2*K^4/ρ^13)*(scalarCells δ (A i₀)).card) ∧
      ∀ u r : ℝ, δ ≤ r → scalarBallMass (A i₀) u r ≤
        Real.sqrt ((2*(K/ρ)*Kreg*(L/ρ^2)/η)*(1+4*(M:ℝ))^t)*
          r^(t/2)*((A i₀).card:ℝ) := by
  classical
  obtain ⟨i₀,hi₀,J,hJI,hJ,hAi,hd,hr⟩ := common_normalized_ratio_projections
    hδ hρ hK I X Y A B c hI hX hY hXY hXsep hYsep hA hB hsizeA hsizeB M hc hproj
  refine ⟨i₀,hi₀,J,hJI,hJ,hAi,hd,hr,?_⟩
  have hYpos : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  have hBi : (B i₀).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos hρ hYpos).trans_le (hsizeB i₀ hi₀)))
  have hXA : (X.card:ℝ) ≤ ((A i₀).card:ℝ)/ρ :=
    (le_div_iff₀ hρ).2 (by simpa only [mul_comm] using hsizeA i₀ hi₀)
  have hYB : (Y.card:ℝ) ≤ ((B i₀).card:ℝ)/ρ :=
    (le_div_iff₀ hρ).2 (by simpa only [mul_comm] using hsizeB i₀ hi₀)
  have hGp : (G.card:ℝ) ≤ (L/ρ^2)*((A i₀).card:ℝ)*((B i₀).card:ℝ) := by
    calc
      _ ≤ L*(X.card:ℝ)*(Y.card:ℝ) := hGsize
      _ = L*((X.card:ℝ)*(Y.card:ℝ)) := by ring
      _ ≤ L*((((A i₀).card:ℝ)/ρ)*(((B i₀).card:ℝ)/ρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hXA hYB (Nat.cast_nonneg _)
          (by positivity)) hL
      _ = _ := by ring
  have hsmall : ((scalarCells δ (A i₀+(B i₀).image (fun y => c i₀*y))).card:ℝ) ≤
      (K/ρ)*((A i₀).card:ℝ) := by
    calc
      _ ≤ K*(X.card:ℝ) := hproj i₀ hi₀
      _ ≤ K*(((A i₀).card:ℝ)/ρ) := mul_le_mul_of_nonneg_left hXA hK
      _ = _ := by ring
  exact scalar_graph_ball_bound hδ ht (hc i₀ hi₀).1 (hc i₀ hi₀).2.2
    (div_nonneg hK hρ.le) hKreg hη (div_nonneg hL (sq_nonneg _))
    (A i₀) (B i₀) hAi hBi
    (fun x hx y hy hne => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hne)
    (e i₀) G hreg (hdegree i₀ hi₀) (hgraph i₀ hi₀) hGp hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDivideCoefficient
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def scalarDivideBudget (M m : ℕ) (K : ℝ) : ℝ :=
  (3584*(4*(M:ℝ)+11))*(K+5*(m+3:ℝ)*(2*K)^(m+1))^8
 theorem scalar_divide_coefficient {δ K a : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (X : Finset ℝ) (hX : X.Nonempty) (M m : ℕ) (hm : 0 < m) (haM : |a| ≤ M)
    (hd : ((scalarCells δ (X+X)).card:ℝ) ≤ K*(scalarCells δ X).card)
    (ha : ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) ≤ K*(scalarCells δ X).card) :
    ((scalarCells δ (X+X.image (fun x => (a/(m:ℝ))*x))).card:ℝ) ≤
      scalarDivideBudget M m K*(scalarCells δ X).card := by
  let B := 5*(m+3:ℝ)*(2*K)^(m+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK' : K ≤ K+B := by linarith
  have hrec := scalar_reciprocal_integer_projection hδ X hX hd m hm
  have hrec' : ((scalarCells δ (X+X.image (fun x => (m:ℝ)⁻¹*x))).card:ℝ) ≤
      (K+B)*(scalarCells δ X).card :=
    hrec.trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ K+B) (Nat.cast_nonneg _))
  have hmul := scalar_coefficient_mul hδ (by positivity : 0 ≤ K+B) X hX M haM
    (hd.trans (mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _)))
    (ha.trans (mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _))) hrec'
  simpa only [div_eq_mul_inv,scalarDivideBudget,B] using hmul
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarScaleAlignment
section
namespace OAI
namespace Falconer
 theorem scalar_block_ceiling_bounds (N B : ℕ) (hB : 0 < B) :
    N < B*(N/B+1) ∧ B*(N/B+1) ≤ N+B := by
  have hm := Nat.mod_lt N hB
  have he := Nat.mod_add_div N B
  rw [Nat.mul_add,Nat.mul_one]
  constructor <;> omega
 theorem scalar_block_scale_comparison (N B : ℕ) (hB : 0 < B) :
    (1/2:ℝ)^(B*(N/B+1)) ≤ (1/2:ℝ)^N ∧
    (1/2:ℝ)^N ≤ ((2:ℝ)^B)*(1/2:ℝ)^(B*(N/B+1)) := by
  obtain ⟨hlo,hhi⟩ := scalar_block_ceiling_bounds N B hB
  refine ⟨pow_le_pow_of_le_one (by norm_num) (by norm_num) hlo.le,?_⟩
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) hhi
  rw [pow_add] at hh
  have hc : (2:ℝ)^B*(1/2:ℝ)^B = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((2:ℝ)^B*(1/2:ℝ)^B)*(1/2:ℝ)^N := by rw [hc,one_mul]
    _ = (2:ℝ)^B*((1/2:ℝ)^N*(1/2:ℝ)^B) := by ring
    _ ≤ (2:ℝ)^B*(1/2:ℝ)^(B*(N/B+1)) := mul_le_mul_of_nonneg_left hh (by positivity)
 theorem scalar_fixed_losses {η C D : ℝ} (hη : 0 < η) (hC : 0 < C) (hD : 0 < D) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      C*Real.exp ((η/4)*(N:ℝ)*Real.log 2) ≤ Real.exp (η*(N:ℝ)*Real.log 2) ∧
      D*Real.exp ((η/4)*(N:ℝ)*Real.log 2) ≤ Real.exp (η*(N:ℝ)*Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N0,hN0⟩ := exists_nat_gt (max 1
    (max (Real.log C) (Real.log D)/((3*η/4)*Real.log 2)))
  have hNpos : 0 < N0 := by
    have hh := (le_max_left _ _).trans_lt hN0
    exact_mod_cast (show (0:ℝ) < N0 by linarith)
  have hbase : max (Real.log C) (Real.log D) ≤ (3*η/4)*(N0:ℝ)*Real.log 2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < (3*η/4)*Real.log 2)).1
      ((le_max_right _ _).trans_lt hN0)
    nlinarith
  refine ⟨N0,hNpos,?_⟩
  intro N hN
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN)
    (show 0 ≤ (3*η/4)*Real.log 2 by positivity)
  have hmax : max (Real.log C) (Real.log D) ≤ (3*η/4)*(N:ℝ)*Real.log 2 := by nlinarith
  constructor
  · calc
      _ = Real.exp (Real.log C+(η/4)*(N:ℝ)*Real.log 2) := by rw [Real.exp_add,Real.exp_log hC]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [le_max_left (Real.log C) (Real.log D)])
  · calc
      _ = Real.exp (Real.log D+(η/4)*(N:ℝ)*Real.log 2) := by rw [Real.exp_add,Real.exp_log hD]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [le_max_right (Real.log C) (Real.log D)])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDivideBudget
section
namespace OAI
namespace Falconer
public noncomputable def scalarDivideConstant (M m : ℕ) : ℝ :=
  (3584*(4*(M:ℝ)+11))*(1+5*(m+3:ℝ)*2^(m+1))^8
 theorem scalarDivideConstant_pos (M m : ℕ) : 0 < scalarDivideConstant M m := by
  unfold scalarDivideConstant
  positivity
 theorem scalar_divide_budget_bound (M m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    scalarDivideBudget M m K ≤ scalarDivideConstant M m*K^(8*(m+1)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hp : K ≤ K^(m+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ m+1 by omega)
  have hi : K+5*(m+3:ℝ)*(2*K)^(m+1) ≤
      (1+5*(m+3:ℝ)*2^(m+1))*K^(m+1) := by
    rw [mul_pow]
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ K+5*(m+3:ℝ)*(2*K)^(m+1)) hi 8
  have hh := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3584*(4*(M:ℝ)+11))
  calc
    _ ≤ (3584*(4*(M:ℝ)+11))*((1+5*(m+3:ℝ)*2^(m+1))*K^(m+1))^8 := hh
    _ = _ := by
      rw [mul_pow,← pow_mul]
      dsimp [scalarDivideConstant]
      rw [show (m+1)*8 = 8*(m+1) by omega]
      ring
 theorem scalar_divide_budget_absorption {η : ℝ} (hη : 0 < η) (M m : ℕ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ η ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      scalarDivideBudget M m (Real.exp (ε*(N:ℝ)*Real.log 2)) ≤
        Real.exp (η*(N:ℝ)*Real.log 2) := by
  let p : ℕ := 8*(m+1)
  have hp : 0 < (p:ℝ) := by dsimp [p]; positivity
  let ε := η/(4*p)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ η := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < 4*(p:ℝ))).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by dsimp [p]; omega)
    nlinarith
  obtain ⟨N0,hN0,hbound⟩ := scalar_fixed_losses hη (scalarDivideConstant_pos M m) zero_lt_one
  refine ⟨ε,N0,hε,hεη,hN0,?_⟩
  intro N hN
  have hW : 1 ≤ Real.exp (ε*(N:ℝ)*Real.log 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hh := scalar_divide_budget_bound M m hW
  have he : Real.exp (ε*(N:ℝ)*Real.log 2)^p =
      Real.exp ((η/4)*(N:ℝ)*Real.log 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [ε]
    field_simp
  change scalarDivideBudget M m (Real.exp (ε*(N:ℝ)*Real.log 2)) ≤
    scalarDivideConstant M m*Real.exp (ε*(N:ℝ)*Real.log 2)^p at hh
  exact hh.trans (by rw [he]; exact (hbound N hN).1)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ScalarAffineCovers
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_translation_cells (δ b : ℝ) (X : Finset ℝ) :
    (scalarCells δ (X.image (fun x => x+b))).card ≤ 2*(scalarCells δ X).card := by
  have he : X.image (fun x => x+b) = X+{b} := by
    ext z
    simp only [Finset.mem_image,Finset.mem_add,Finset.mem_singleton]
    aesop
  rw [he]
  have hh := scalarCells_add_card δ X {b}
  have hc : (scalarCells δ X+scalarCells δ {b}).card ≤ (scalarCells δ X).card := by
    simpa only [scalarCells,Finset.image_singleton,Finset.card_singleton,mul_one] using
      (Finset.card_add_le (s := scalarCells δ X) (t := scalarCells δ {b}))
  exact hh.trans (Nat.mul_le_mul_left 2 hc)
 theorem scalar_zoom_cells {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (z : ℝ) (X : Finset ℝ) :
    (scalarCells (δ/R) (scalarZoom z R X)).card ≤ 2*(scalarCells δ X).card := by
  have he : scalarCells (δ/R) (scalarZoom z R X) =
      scalarCells δ (X.image (fun x => x+(-z))) := by
    unfold scalarCells scalarZoom
    rw [Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro x _
    change ⌊((x-z)/R)/(δ/R)⌋ = ⌊(x+(-z))/δ⌋
    congr 1
    field_simp
    ring
  rw [he]
  exact scalar_translation_cells δ (-z) X
 theorem scalar_zoom_linear_sum (z R a : ℝ) (X : Finset ℝ) :
    scalarZoom z R X+(scalarZoom z R X).image (fun x => a*x) =
      scalarZoom ((1+a)*z) R (X+X.image (fun x => a*x)) := by
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨x+a*y,Finset.add_mem_add hx (Finset.mem_image.mpr ⟨y,hy,rfl⟩),?_⟩
    ring
  · intro ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_add.mpr ⟨(x-z)/R,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      a*((y-z)/R),Finset.mem_image.mpr ⟨(y-z)/R,Finset.mem_image.mpr ⟨y,hy,rfl⟩,rfl⟩,?_⟩
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarZoomBounds
section
namespace OAI
namespace Falconer
 theorem scalar_zoom_ball_bound {δ R K s : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R)
    (hK : 1 ≤ K) (hs : 0 ≤ s) (z : ℝ) (X : Finset ℝ)
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ K*r^s*(X.card:ℝ)) :
    ∀ u r : ℝ, δ/R ≤ r → r ≤ 1 → scalarBallMass (scalarZoom z R X) u r ≤
      (R^s*K)*r^s*((scalarZoom z R X).card:ℝ) := by
  have hR0 : 0 < R := by linarith
  intro u r hr _
  have hr0 : 0 < r := (div_pos hδ hR0).trans_le hr
  rw [scalarZoom_ball_mass hR0,scalarZoom_card hR0.ne']
  by_cases hsmall : R*r ≤ 1
  · have hδr : δ ≤ R*r := by
      have hh := (div_le_iff₀ hR0).1 hr
      nlinarith
    have hh := hball (z+R*u) (R*r) hδr hsmall
    rw [Real.mul_rpow hR0.le hr0.le] at hh
    nlinarith
  · have hcount : scalarBallMass X (z+R*u) (R*r) ≤ (X.card:ℝ) := by
      unfold scalarBallMass
      exact_mod_cast Finset.card_filter_le _ _
    have hp : 1 ≤ (R*r)^s := Real.one_le_rpow (le_of_not_ge hsmall) hs
    rw [Real.mul_rpow hR0.le hr0.le] at hp
    have hfactor : 1 ≤ R^s*K*r^s := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg X.card)
    nlinarith
 theorem scalar_quarter_zoom_unit (X : Finset ℝ) (hX : ∀ x ∈ X, |x| ≤ 1) :
    ∀ y ∈ scalarZoom (-2) 4 X, 0 ≤ y ∧ y < 1 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have hh := abs_le.mp (hX x hx)
  constructor <;> linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarWeakProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_weak_projection {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ B M0 : ℕ, ∃ ε : ℝ, 0 < B ∧ 0 < M0 ∧ 0 < ε ∧
      ∀ M : ℕ, M0 ≤ M →
      let δ := (1/2:ℝ)^(B*M)
      let W := Real.exp (ε*(B:ℝ)*(M:ℝ)*Real.log 2)
      ∀ L : Finset (CellPath 1), L ⊆ cubePaths 1 (B*M) → L.Nonempty →
      Real.log (L.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2 →
      ((scalarCells δ (L.image scalarPathCenter+L.image scalarPathCenter)).card:ℝ) ≤
        W*(L.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass (L.image scalarPathCenter) u r ≤
        W*r^κ*(L.card:ℝ)) →
      ∀ E : Finset ℝ, E.Nonempty → (∀ a ∈ E, |a| ≤ 1) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ)) →
      ∃ a ∈ E, W*(L.card:ℝ) <
        ((scalarCells δ (L.image scalarPathCenter+
          (L.image scalarPathCenter).image (fun x => a*x))).card:ℝ) := by
  obtain ⟨B,copies,η,hB,hcopies,hη,hgrowth⟩ :=
    scalar_weak_block_projection hκ hκ1 (by positivity : 0 < (12:ℝ)^κ)
  obtain ⟨c,p,q,hc,hp,hq,hcost⟩ := scalar_normalization_cost hκ
  obtain ⟨ε,M0,hε,hM0,hparameters⟩ := scalar_weak_scale_parameters hκ hη hc hp hq B copies hB
  refine ⟨B,M0,ε,hB,hM0,hε,?_⟩
  intro M hM
  dsimp only
  intro L hL hne hsize hadd hpoint E hE hEbound hEball
  let δ := (1/2:ℝ)^(B*M)
  let W := Real.exp (ε*(B:ℝ)*(M:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hW : 0 < W := Real.exp_pos _
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨hprefix,hfold,hsmall,hstrict,hfinal⟩ := hparameters M hM
  have hballbudget : W^2*δ^κ ≤ 1 := by
    have he : W^2*δ^κ = Real.exp ((2*ε-κ)*(B:ℝ)*(M:ℝ)*Real.log 2) := by
      dsimp [W,δ]
      rw [pow_two,← Real.exp_add,scalar_dyadic_power,← Real.exp_add]
      push_cast
      congr 1
      ring
    rw [he]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hradiusbudget : (2:ℝ)^κ*W*δ^κ < 1 := by
    have he : (2:ℝ)^κ*W*δ^κ =
        Real.exp (κ*Real.log 2+(ε-κ)*(B:ℝ)*(M:ℝ)*Real.log 2) := by
      dsimp [W,δ]
      rw [Real.rpow_def_of_pos (by norm_num),scalar_dyadic_power,
        ← Real.exp_add,← Real.exp_add]
      push_cast
      congr 1
      ring
    rw [he]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  obtain ⟨z,hz,R,hRδ,hR2,hcandidate,hradius,hA,hAb,hAsize,hAball⟩ :=
    scalar_normalized_coefficients_candidate hδ hδ1 hκ.le hW1 hballbudget E hE hEbound hEball
  let A := scalarZoom (z-3*R) (6*R) (E.filter fun x => |x-z| ≤ R)
  have hR : 0 < R := hδ.trans_le hRδ
  have hRstrict : δ < R := scalar_density_radius_strict hRδ hradius hradiusbudget
  have hcell : (scalarCells δ (L.image scalarPathCenter)).card = L.card := scalar_leaf_cells_card L hL
  have hLcard : (L.image scalarPathCenter).card = L.card := scalar_leaf_center_card L hL
  have hweak : Real.log W ≤ κ^2*(B:ℝ)*(M:ℝ)*Real.log 2/160 := by
    rw [show Real.log W = ε*(B:ℝ)*(M:ℝ)*Real.log 2 from Real.log_exp _]
    nlinarith
  have hsum : Real.log (copies+2:ℝ)+(copies:ℝ)*Real.log (2*W) ≤
      (κ/4)*(B:ℝ)*(M:ℝ)*Real.log 2 := by
    rw [Real.log_mul (by norm_num) hW.ne',show Real.log W =
      ε*(B:ℝ)*(M:ℝ)*Real.log 2 from Real.log_exp _]
    nlinarith
  have hadd' : ((scalarCells δ (L.image scalarPathCenter+L.image scalarPathCenter)).card:ℝ) ≤
      W*(scalarCells δ (L.image scalarPathCenter)).card := by rwa [hcell]
  have hpoint' : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u r ≤ W*r^κ*((L.image scalarPathCenter).card:ℝ) := by
    simpa only [hLcard] using hpoint
  obtain ⟨t,ht,hgain⟩ := hgrowth M (hM0.trans_le hM) W W hW hW hweak hsum L hL hne
    hsize hadd' hpoint' A hA hAb hAball
  by_contra hn
  push Not at hn
  have hproj : ∀ a ∈ E, ((scalarCells δ (L.image scalarPathCenter+
      (L.image scalarPathCenter).image (fun x => a*x))).card:ℝ) ≤
        W*(scalarCells δ (L.image scalarPathCenter)).card := by
    simpa only [hcell] using hn
  have hupper := scalar_normalized_projection_bound hδ hW1 (L.image scalarPathCenter) E
    (hne.image _) hz hEbound hcandidate hRstrict (scalarNormalizationRadius κ W)
    (scalar_density_inverse_radius hκ hW hR hradius) hadd' hproj t ht
  have hlog := hcost W W hW1 hW1
  rw [show Real.log W = ε*(B:ℝ)*(M:ℝ)*Real.log 2 from Real.log_exp _] at hlog
  have hlog' : Real.log (scalarNormalizedProjectionBudget (scalarNormalizationRadius κ W) W) ≤
      η*(M:ℝ)*Real.log 2 := by linarith only [hlog, hfinal]
  have hpos : 0 < scalarNormalizedProjectionBudget (scalarNormalizationRadius κ W) W :=
    lt_of_lt_of_le (by norm_num) (scalarCoefficientBudget_one_le _
      (scalar_normalized_base_one_le _ hW1) _)
  have hb := Real.exp_le_exp.mpr hlog'
  rw [Real.exp_log hpos] at hb
  rw [hcell] at hupper
  have hh := hupper.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L.card))
  exact (not_lt_of_ge hh) hgain
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRoundingScale
section
namespace OAI
namespace Falconer
 theorem scalar_rounding_scale {η κ : ℝ} (hη : 0 < η) (hκ : 0 ≤ κ)
    (B : ℕ) (hB : 0 < B) : ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      5*Real.exp ((η/4)*(B:ℝ)*(M:ℝ)*Real.log 2) ≤ Real.exp (η*(B:ℝ)*(M:ℝ)*Real.log 2) ∧
      (2:ℝ)^κ*Real.exp ((η/4)*(B:ℝ)*(M:ℝ)*Real.log 2) ≤
        Real.exp (η*(B:ℝ)*(M:ℝ)*Real.log 2) := by
  have hb : (0:ℝ) < (B:ℝ) := by exact_mod_cast hB
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M0,hM0⟩ := exists_nat_gt (max 1
    ((Real.log 5+κ*Real.log 2)/((3*η/4)*(B:ℝ)*Real.log 2)))
  have hM0pos : 0 < M0 := by
    have hh := (le_max_left _ _).trans_lt hM0
    exact_mod_cast (show (0:ℝ) < M0 by linarith)
  have hbase : Real.log 5+κ*Real.log 2 ≤ (3*η/4)*(B:ℝ)*(M0:ℝ)*Real.log 2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < (3*η/4)*(B:ℝ)*Real.log 2)).1
      ((le_max_right _ _).trans_lt hM0)
    nlinarith
  refine ⟨M0,hM0pos,?_⟩
  intro M hM
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM)
    (show 0 ≤ (3*η/4)*(B:ℝ)*Real.log 2 by positivity)
  have htotal : Real.log 5+κ*Real.log 2 ≤ (3*η/4)*(B:ℝ)*(M:ℝ)*Real.log 2 := by nlinarith
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hklog : 0 ≤ κ*Real.log 2 := mul_nonneg hκ hl.le
  constructor
  · calc
      _ = Real.exp (Real.log 5+(η/4)*(B:ℝ)*(M:ℝ)*Real.log 2) := by
        rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 5)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarUnitProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_unit_projection {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ B M0 : ℕ, ∃ ε : ℝ, 0 < B ∧ 0 < M0 ∧ 0 < ε ∧
      ∀ M : ℕ, M0 ≤ M →
      let δ := (1/2:ℝ)^(B*M)
      let W := Real.exp (ε*(B:ℝ)*(M:ℝ)*Real.log 2)
      ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, 0 ≤ x ∧ x < 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      ∀ E : Finset ℝ, E.Nonempty → (∀ a ∈ E, |a| ≤ 1) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ)) →
      ∃ a ∈ E, W*(X.card:ℝ) < ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by
  obtain ⟨B,N0,η,hB,hN0,hη,hgrowth⟩ := scalar_weak_projection hκ hκ1
  obtain ⟨N1,hN1,hscale⟩ := scalar_rounding_scale hη hκ.le B hB
  refine ⟨B,max N0 N1,η/4,hB,lt_of_lt_of_le hN0 (le_max_left _ _),by positivity,?_⟩
  intro M hM
  dsimp only
  intro X hX hXunit hsep hsize hadd hpoint E hE hEbound hEball
  let δ := (1/2:ℝ)^(B*M)
  let W := Real.exp ((η/4)*(B:ℝ)*(M:ℝ)*Real.log 2)
  let W0 := Real.exp (η*(B:ℝ)*(M:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  have hW : 0 < W := Real.exp_pos _
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨hfive,htwo⟩ := hscale M ((le_max_right _ _).trans hM)
  change 5*W ≤ W0 at hfive
  change (2:ℝ)^κ*W ≤ W0 at htwo
  have hWle : W ≤ W0 := by linarith
  let L := scalarPointLeaves (B*M) X
  have hL : L ⊆ cubePaths 1 (B*M) := scalarPointLeaves_subset _ X hXunit
  have hLne : L.Nonempty := hX.image _
  have hLcard : L.card = X.card := scalarPointLeaves_card _ X hXunit hsep
  have hYcard : (scalarRoundedPoints (B*M) X).card = X.card := scalarRoundedPoints_card _ X hXunit hsep
  have hnear := scalarRoundedPoints_near (B*M) X hXunit
  have hdoubling : ((scalarCells δ (L.image scalarPathCenter+L.image scalarPathCenter)).card:ℝ) ≤
      W0*(L.card:ℝ) := by
    have hh := scalar_matched_projection_cover (a := (1:ℝ)) hδ (by norm_num) X
      (scalarRoundedPoints (B*M) X) hnear
    have hh' : ((scalarCells δ (scalarRoundedPoints (B*M) X+scalarRoundedPoints (B*M) X)).card:ℝ) ≤
        5*((scalarCells δ (X+X)).card:ℝ) := by exact_mod_cast (by simpa using hh)
    change ((scalarCells δ (scalarRoundedPoints (B*M) X+scalarRoundedPoints (B*M) X)).card:ℝ) ≤ _
    rw [hLcard]
    have hm := mul_le_mul_of_nonneg_right hfive (Nat.cast_nonneg X.card)
    nlinarith
  have hballs : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass (L.image scalarPathCenter) u r ≤ W0*r^κ*(L.card:ℝ) := by
    intro u r hr hr1
    have hh := scalar_rounding_ball_bound (B*M) X hXunit hsep hW1 hκ.le hpoint u r hr hr1
    rw [hYcard] at hh
    have hm := mul_le_mul_of_nonneg_right htwo
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) κ) (Nat.cast_nonneg X.card))
    change scalarBallMass (scalarRoundedPoints (B*M) X) u r ≤ _
    rw [hLcard]
    nlinarith
  have hEballs : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass E u r ≤ W0*r^(2*κ)*(E.card:ℝ) := by
    intro u r hr hr1
    have hh := hEball u r hr hr1
    have hm := mul_le_mul_of_nonneg_right hWle
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg E.card))
    nlinarith
  have hsizeL : Real.log (L.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2 := by rwa [hLcard]
  obtain ⟨a,ha,hgain⟩ := hgrowth M ((le_max_left _ _).trans hM) L hL hLne hsizeL
    hdoubling hballs E hE hEbound hEballs
  by_contra hn
  push Not at hn
  have hh := scalar_matched_projection_cover hδ (hEbound a ha) X
    (scalarRoundedPoints (B*M) X) hnear
  have hhR : ((scalarCells δ (scalarRoundedPoints (B*M) X+
      (scalarRoundedPoints (B*M) X).image (fun x => a*x))).card:ℝ) ≤
      5*((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by exact_mod_cast hh
  have hp := hn a ha
  have hm := mul_le_mul_of_nonneg_right hfive (Nat.cast_nonneg X.card)
  rw [hLcard] at hgain
  change W0*(X.card:ℝ) < ((scalarCells δ (scalarRoundedPoints (B*M) X+
    (scalarRoundedPoints (B*M) X).image (fun x => a*x))).card:ℝ) at hgain
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarDyadicProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_dyadic_projection {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, 0 ≤ x ∧ x < 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      ∀ E : Finset ℝ, E.Nonempty → (∀ a ∈ E, |a| ≤ 1) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ)) →
      ∃ a ∈ E, W*(X.card:ℝ) < ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by
  obtain ⟨B,M0,η,hB,hM0,hη,hprojection⟩ := scalar_unit_projection hκ hκ1
  let C : ℝ := (2:ℝ)^B
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  let F : ℝ := (2*(2^B:ℕ)+3:ℕ)
  have hF : 0 < F := by positivity
  have hD : 0 < C^(2*κ) := by positivity
  obtain ⟨N1,hN1,hloss⟩ := scalar_fixed_losses hη hF hD
  refine ⟨η/4,max (B*M0) N1,by positivity,lt_of_lt_of_le hN1 (le_max_right _ _),?_⟩
  intro N hN
  dsimp only
  intro X hX hXunit hsep hsize hadd hpoint E hE hEbound hEball
  let M := N/B+1
  have hdepth : N < B*M := (scalar_block_ceiling_bounds N B hB).1
  have hNM : N ≤ B*M := hdepth.le
  have hNMreal : (N:ℝ) ≤ (B:ℝ)*(M:ℝ) := by exact_mod_cast hNM
  have hM : M0 ≤ M := by
    by_contra hn
    have hh := Nat.mul_le_mul_left B (show M ≤ M0 by omega)
    have hn0 : B*M0 ≤ N := (le_max_left _ _).trans hN
    omega
  let δ := (1/2:ℝ)^N
  let δf := (1/2:ℝ)^(B*M)
  let W := Real.exp ((η/4)*(N:ℝ)*Real.log 2)
  let Wf := Real.exp (η*(B:ℝ)*(M:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  have hδf : 0 < δf := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hff,hcf⟩ := scalar_block_scale_comparison N B hB
  change δf ≤ δ at hff
  change δ ≤ C*δf at hcf
  have hW : 0 < W := Real.exp_pos _
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  have hExp : Real.exp (η*(N:ℝ)*Real.log 2) ≤ Wf := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hNMreal (show 0 ≤ η*Real.log 2 by positivity)
    nlinarith
  obtain ⟨hcover,hball⟩ := hloss N ((le_max_right _ _).trans hN)
  have hcover' : F*W ≤ Wf := hcover.trans hExp
  have hball' : C^(2*κ)*W ≤ Wf := hball.trans hExp
  have hCpow : C^κ ≤ C^(2*κ) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
  have hpointFactor : C^κ*W ≤ Wf :=
    (mul_le_mul_of_nonneg_right hCpow hW.le).trans hball'
  have hfineCover (Y : Finset ℝ) : ((scalarCells δf Y).card:ℝ) ≤ F*(scalarCells δ Y).card := by
    dsimp only [F]
    exact_mod_cast scalar_cells_resolution hδf hδ (2^B) (by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hcf) Y
  have hsizef : Real.log (X.card:ℝ) ≤ (1-κ)*(B:ℝ)*(M:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_left hNMreal
      (mul_nonneg (sub_nonneg.mpr hκ1) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    nlinarith
  have haddf : ((scalarCells δf (X+X)).card:ℝ) ≤ Wf*(X.card:ℝ) := by
    have hh := hfineCover (X+X)
    have hm := mul_le_mul_of_nonneg_left hadd hF.le
    have hf := mul_le_mul_of_nonneg_right hcover' (Nat.cast_nonneg X.card)
    nlinarith
  have hpointf : ∀ u r : ℝ, δf ≤ r → r ≤ 1 → scalarBallMass X u r ≤ Wf*r^κ*(X.card:ℝ) := by
    intro u r hr hr1
    have hh := scalar_refined_ball_bound hδf hδ1 hC hcf hW.le hκ.le X hpoint u r hr hr1
    have hm := mul_le_mul_of_nonneg_right hpointFactor
      (mul_nonneg (Real.rpow_nonneg (hδf.le.trans hr) κ) (Nat.cast_nonneg X.card))
    nlinarith
  have hcoefff : ∀ u r : ℝ, δf ≤ r → r ≤ 1 → scalarBallMass E u r ≤ Wf*r^(2*κ)*(E.card:ℝ) := by
    intro u r hr hr1
    have hh := scalar_refined_ball_bound hδf hδ1 hC hcf hW.le (by linarith : 0 ≤ 2*κ) E hEball u r hr hr1
    have hm := mul_le_mul_of_nonneg_right hball'
      (mul_nonneg (Real.rpow_nonneg (hδf.le.trans hr) (2*κ)) (Nat.cast_nonneg E.card))
    nlinarith
  obtain ⟨a,ha,hgain⟩ := hprojection M hM X hX hXunit
    (fun x hx y hy hxy => hff.trans (hsep x hx y hy hxy)) hsizef haddf hpointf E hE hEbound hcoefff
  by_contra hn
  push Not at hn
  have hh := hfineCover (X+X.image (fun x => a*x))
  have hp := mul_le_mul_of_nonneg_left (hn a ha) hF.le
  have hm := mul_le_mul_of_nonneg_right hcover' (Nat.cast_nonneg X.card)
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarBoundedProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_bounded_projection {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      ∀ E : Finset ℝ, E.Nonempty → (∀ a ∈ E, |a| ≤ 1) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ)) →
      ∃ a ∈ E, W*(X.card:ℝ) < ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by
  obtain ⟨η,N0,hη,hN0,hprojection⟩ := scalar_dyadic_projection hκ hκ1
  obtain ⟨N1,hN1,hloss⟩ := scalar_fixed_losses hη (by norm_num : (0:ℝ) < 2)
    (by positivity : (0:ℝ) < (4:ℝ)^(2*κ))
  refine ⟨η/4,max N0 N1,by positivity,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro X hX hXbound hsep hsize hadd hpoint E hE hEbound hEball
  let δ := (1/2:ℝ)^N
  let W := Real.exp ((η/4)*(N:ℝ)*Real.log 2)
  let Wf := Real.exp (η*(N+2:ℕ)*Real.log 2)
  let Y := scalarZoom (-2) 4 X
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδf : (1/2:ℝ)^(N+2) = δ/4 := by
    rw [pow_add]
    dsimp [δ]
    norm_num
    ring
  have hW : 0 < W := Real.exp_pos _
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  have hExp : Real.exp (η*(N:ℝ)*Real.log 2) ≤ Wf := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  obtain ⟨hcover,hball⟩ := hloss N ((le_max_right _ _).trans hN)
  have hcover' : 2*W ≤ Wf := hcover.trans hExp
  have hball' : (4:ℝ)^(2*κ)*W ≤ Wf := hball.trans hExp
  have hpointFactor : (4:ℝ)^κ*W ≤ Wf :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hW.le).trans hball'
  have hYcard : Y.card = X.card := scalarZoom_card (by norm_num) X
  have hYne : Y.Nonempty := hX.image _
  have hYunit : ∀ y ∈ Y, 0 ≤ y ∧ y < 1 := scalar_quarter_zoom_unit X hXbound
  have hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (1/2:ℝ)^(N+2) ≤ |x-y| := by
    rw [hδf]
    exact scalarZoom_separated (by norm_num) X hsep
  have htransfer (a : ℝ) : ((scalarCells ((1/2:ℝ)^(N+2)) (Y+Y.image (fun x => a*x))).card:ℝ) ≤
      2*((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by
    dsimp only [Y]
    rw [hδf,scalar_zoom_linear_sum]
    exact_mod_cast scalar_zoom_cells hδ (by norm_num : (0:ℝ) < 4) ((1+a)*(-2))
      (X+X.image (fun x => a*x))
  have hYdouble : ((scalarCells ((1/2:ℝ)^(N+2)) (Y+Y)).card:ℝ) ≤ Wf*(Y.card:ℝ) := by
    have hh := htransfer 1
    simp only [one_mul,Finset.image_id'] at hh
    rw [hYcard]
    have hm := mul_le_mul_of_nonneg_right hcover' (Nat.cast_nonneg X.card)
    nlinarith
  have hYballs : ∀ u r : ℝ, (1/2:ℝ)^(N+2) ≤ r → r ≤ 1 →
      scalarBallMass Y u r ≤ Wf*r^κ*(Y.card:ℝ) := by
    intro u r hr hr1
    rw [hδf] at hr
    have hh := scalar_zoom_ball_bound hδ (by norm_num : (1:ℝ) ≤ 4) hW1 hκ.le (-2) X hpoint u r hr hr1
    have hm := mul_le_mul_of_nonneg_right hpointFactor
      (mul_nonneg (Real.rpow_nonneg ((div_pos hδ (by norm_num)).le.trans hr) κ) (Nat.cast_nonneg Y.card))
    nlinarith
  have hEballs : ∀ u r : ℝ, (1/2:ℝ)^(N+2) ≤ r → r ≤ 1 →
      scalarBallMass E u r ≤ Wf*r^(2*κ)*(E.card:ℝ) := by
    intro u r hr hr1
    rw [hδf] at hr
    have hh := scalar_refined_ball_bound (div_pos hδ (by norm_num)) hδ1
      (by norm_num : (1:ℝ) ≤ 4) (by linarith : δ ≤ 4*(δ/4)) hW.le
      (by linarith : 0 ≤ 2*κ) E hEball u r hr hr1
    have hm := mul_le_mul_of_nonneg_right hball'
      (mul_nonneg (Real.rpow_nonneg ((div_pos hδ (by norm_num)).le.trans hr) (2*κ)) (Nat.cast_nonneg E.card))
    nlinarith
  have hYsize : Real.log (Y.card:ℝ) ≤ (1-κ)*(N+2:ℕ)*Real.log 2 := by
    rw [hYcard]
    push_cast
    have hh : 0 ≤ (1-κ)*Real.log 2 := mul_nonneg (sub_nonneg.mpr hκ1)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    nlinarith
  obtain ⟨a,ha,hgain⟩ := hprojection (N+2) (by omega) Y hYne hYunit hYsep hYsize
    hYdouble hYballs E hE hEbound hEballs
  by_contra hn
  push Not at hn
  have hh := htransfer a
  have hp := hn a ha
  have hm := mul_le_mul_of_nonneg_right hcover' (Nat.cast_nonneg X.card)
  rw [hYcard] at hgain
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBoundedCoefficients
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_bounded_coefficients {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (M : ℕ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      ∀ E : Finset ℝ, E.Nonempty → (∀ a ∈ E, |a| ≤ M) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ)) →
      ∃ a ∈ E, W*(X.card:ℝ) < ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by
  classical
  obtain ⟨η,N0,hη,hN0,hprojection⟩ := scalar_bounded_projection hκ hκ1
  let m := M+1
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by positivity
  obtain ⟨εD,ND,hεD,hεDη,hND,hbudget⟩ := scalar_divide_budget_absorption hη M m
  obtain ⟨NF,hNF,hfactor⟩ := scalar_fixed_losses hη
    (by positivity : (0:ℝ) < (m:ℝ)^(2*κ)) zero_lt_one
  let ε := min εD (η/4)
  have hε : 0 < ε := lt_min hεD (by positivity)
  have hεη : ε ≤ η := (min_le_left _ _).trans hεDη
  refine ⟨ε,max N0 (max ND NF),hε,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro X hX hXbound hsep hsize hd hball E hE hEbound hEball
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  let WD := Real.exp (εD*(N:ℝ)*Real.log 2)
  let WF := Real.exp (η*(N:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  have hlog : 0 ≤ (N:ℝ)*Real.log 2 := by positivity
  have hexp (a b : ℝ) (hab : a ≤ b) :
      Real.exp (a*(N:ℝ)*Real.log 2) ≤ Real.exp (b*(N:ℝ)*Real.log 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hab hlog]
  have hWWD : W ≤ WD := hexp _ _ (min_le_left _ _)
  have hWWF : W ≤ WF := hexp _ _ hεη
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  have hWD1 : 1 ≤ WD := Real.one_le_exp_iff.mpr (by positivity)
  have hscaled : (m:ℝ)^(2*κ)*W ≤ WF := by
    calc
      _ ≤ (m:ℝ)^(2*κ)*Real.exp ((η/4)*(N:ℝ)*Real.log 2) :=
        mul_le_mul_of_nonneg_left (hexp _ _ (min_le_right _ _)) (by positivity)
      _ ≤ _ := (hfactor N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))).1
  let F := scalarZoom 0 (m:ℝ) E
  have hF : F.Nonempty := hE.image _
  have hFc : F.card = E.card := scalarZoom_card hmpos.ne' E
  have hFbound : ∀ a ∈ F, |a| ≤ 1 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [sub_zero,abs_div,abs_of_pos hmpos]
    apply (div_le_one hmpos).2
    exact (hEbound b hb).trans (by dsimp [m]; push_cast; linarith)
  have hFball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass F u r ≤ WF*r^(2*κ)*(F.card:ℝ) := by
    intro u r hr hr1
    have hδm : δ/(m:ℝ) ≤ δ := div_le_self hδ.le hmR
    have hh := scalar_zoom_ball_bound hδ hmR hW1 (by positivity : 0 ≤ 2*κ)
      0 E hEball u r (hδm.trans hr) hr1
    have hh' := mul_le_mul_of_nonneg_right hscaled
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg F.card))
    change scalarBallMass F u r ≤ (m:ℝ)^(2*κ)*W*r^(2*κ)*(F.card:ℝ) at hh
    nlinarith
  have hpoint : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass X u r ≤ WF*r^κ*(X.card:ℝ) := by
    intro u r hr hr1
    apply (hball u r hr hr1).trans
    have hm := mul_le_mul_of_nonneg_right hWWF
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) κ) (Nat.cast_nonneg X.card))
    nlinarith
  have hdF : ((scalarCells δ (X+X)).card:ℝ) ≤ WF*(X.card:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_right hWWF (Nat.cast_nonneg _))
  obtain ⟨a,ha,hgain⟩ := hprojection N ((le_max_left _ _).trans hN)
    X hX hXbound hsep hsize hdF hpoint F hF hFbound hFball
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  by_contra hn
  push Not at hn
  have hXc : (scalarCells δ X).card = X.card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ hsep)
  have hdD : ((scalarCells δ (X+X)).card:ℝ) ≤ WD*(scalarCells δ X).card := by
    rw [hXc]
    exact hd.trans (mul_le_mul_of_nonneg_right hWWD (Nat.cast_nonneg _))
  have hbD : ((scalarCells δ (X+X.image (fun x => b*x))).card:ℝ) ≤ WD*(scalarCells δ X).card := by
    rw [hXc]
    exact (hn b hb).trans (mul_le_mul_of_nonneg_right hWWD (Nat.cast_nonneg _))
  have hdiv := scalar_divide_coefficient hδ (zero_le_one.trans hWD1) X hX M m hm
    (hEbound b hb) hdD hbD
  have hbudget' := hbudget N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hh := hdiv.trans (mul_le_mul_of_nonneg_right hbudget' (Nat.cast_nonneg _))
  rw [hXc] at hh
  simp only [sub_zero] at hgain
  exact (not_lt_of_ge hh) hgain
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarReferenceObstruction
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_negative_sum (X : Finset ℝ) (a : ℝ) :
    X+X.image (fun x => (-a)*x) = X-X.image (fun x => a*x) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sub.mpr ⟨x,hx,a*y,Finset.mem_image_of_mem _ hy,by ring⟩
  · intro hz
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_sub.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_add.mpr ⟨x,hx,(-a)*y,Finset.mem_image_of_mem _ hy,by ring⟩
 theorem scalar_reference_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (X I J : Finset ℝ) (c A K : ℝ),
      X.Nonempty → J.Nonempty → J ⊆ I → c ≠ 0 → |c| ≤ M → |c⁻¹| ≤ M →
      1 ≤ K → (I.card:ℝ) ≤ A*(J.card:ℝ) →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ a ∈ I, |a| ≤ M) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ K*r^(2*κ)*(I.card:ℝ)) →
      A*K*(M:ℝ)^(2*κ) ≤ W →
      (∀ a ∈ J, ((scalarCells δ (X-X.image (fun x => (a/c)*x))).card:ℝ) ≤ W*(X.card:ℝ)) →
      False := by
  obtain ⟨ε,N0,hε,hN0,hprojection⟩ := Regularization.scalar_bounded_coefficients hκ hκ1 (M*M)
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro N hN
  dsimp only
  intro X I J c A K hX hJ hJI hc hcM hciM hK hIJ hXbound hsep hIbound hsize hd hball hIball hcost hproj
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  let E := J.image (fun a => -a/c)
  have hδ : 0 < δ := by positivity
  have hE : E.Nonempty := hJ.image _
  have hEbound : ∀ a ∈ E, |a| ≤ (M*M:ℕ) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [div_eq_mul_inv,abs_mul,abs_neg,Nat.cast_mul]
    exact mul_le_mul (hIbound b (hJI hb)) hciM (abs_nonneg _) (Nat.cast_nonneg _)
  have hEball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ) := by
    intro u r hr _
    have hh := scalar_ratio_family_ball hδ (by positivity : 0 ≤ 2*κ) hK
      (by exact_mod_cast hM : (1:ℝ) ≤ M) hc hcM I J hJI hIJ hIball u r hr
    have hm := mul_le_mul_of_nonneg_right hcost
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg E.card))
    change scalarBallMass E u r ≤ (A*K*(M:ℝ)^(2*κ))*r^(2*κ)*(E.card:ℝ) at hh
    nlinarith
  obtain ⟨a,ha,hgain⟩ := hprojection N hN X hX hXbound hsep hsize hd hball E hE hEbound hEball
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have he : X+X.image (fun x => (-b/c)*x) = X-X.image (fun x => (b/c)*x) := by
    rw [neg_div]
    exact scalar_negative_sum X (b/c)
  rw [he] at hgain
  exact (not_lt_of_ge (hproj b hb)) hgain
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RegularGraphObstruction
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem regular_graph_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (ρ K η t Kreg L KI : ℝ) (I X Y : Finset ℝ) (A B : ℝ → Finset ℝ),
      0 < ρ → 0 ≤ K → 0 < η → 2*κ ≤ t → 1 ≤ Kreg → 0 ≤ L → 1 ≤ KI →
      I.Nonempty → X.Nonempty → Y.Nonempty → X.card = Y.card →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) →
      (∀ i ∈ I, A i ⊆ X) → (∀ i ∈ I, B i ⊆ Y) →
      (∀ i ∈ I, ρ*(X.card:ℝ) ≤ ((A i).card:ℝ)) →
      (∀ i ∈ I, ρ*(Y.card:ℝ) ≤ ((B i).card:ℝ)) →
      (∀ i ∈ I, i ≠ 0 ∧ |i| ≤ M ∧ |i⁻¹| ≤ M) →
      (∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => i*y))).card:ℝ) ≤ K*(X.card:ℝ)) →
      ∀ (e : ℝ → ℝ → ℝ → Prop) (G : Finset (Space 2)),
      NormalizedFiniteBallBound δ t Kreg G →
      (∀ i ∈ I, ∀ x ∈ A i, η*((B i).card:ℝ) ≤ (((B i).filter fun y => e i x y).card:ℝ)) →
      (∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ B i, e i x y → rowPoint x y ∈ G) →
      (G.card:ℝ) ≤ L*(X.card:ℝ)*(Y.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ KI*r^(2*κ)*(I.card:ℝ)) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      1024*(2*M+3)^2*K^4/ρ^6 ≤ W →
      4096*(2*(M*M)+3)*(2*M+3)^2*K^4/ρ^13 ≤ W →
      Real.sqrt ((2*(K/ρ)*Kreg*(L/ρ^2)/η)*(1+4*(M:ℝ))^t) ≤ W →
      (2/ρ^4)*KI*(M:ℝ)^(2*κ) ≤ W → False := by
  obtain ⟨ε,N0,hε,hN0,hobstruction⟩ := scalar_reference_obstruction hκ hκ1 M hM
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro N hN
  dsimp only
  intro ρ K η t Kreg L KI I X Y A B hρ hK hη ht hKreg hL hKI hI hX hY hXY
    hXbound hXsep hYsep hA hB hsizeA hsizeB hc hproj e G hreg hdegree hgraph hGsize
    hIball hXsize hDcost hQcost hPcost hIcost
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨i₀,hi₀,J,hJI,hJ,hAi,hd,hq,hpoint⟩ := common_regular_reference hδ hρ hK hη
    (by linarith : 0 ≤ t) hKreg hL I X Y A B id hI hX hY hXY hXsep hYsep
    hA hB hsizeA hsizeB M hc hproj e G hreg hdegree hgraph hGsize
  have hJne : J.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < ρ^4*(I.card:ℝ) := mul_pos (pow_pos hρ _)
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hI))
    have : 0 < (J.card:ℝ) := by linarith
    exact_mod_cast this
  have hIJ : (I.card:ℝ) ≤ (2/ρ^4)*(J.card:ℝ) := by
    have hh : (I.card:ℝ) ≤ (2*(J.card:ℝ))/ρ^4 :=
      (le_div_iff₀ (pow_pos hρ 4)).2 (by simpa only [mul_comm] using hJ)
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hAc : (scalarCells δ (A i₀)).card = (A i₀).card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ
      (fun x hx y hy hne => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hne))
  rw [hAc] at hd hq
  have hd' : ((scalarCells δ (A i₀+A i₀)).card:ℝ) ≤ W*((A i₀).card:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_right hDcost (Nat.cast_nonneg _))
  have hq' : ∀ a ∈ J, ((scalarCells δ (A i₀-(A i₀).image (fun x => (a/i₀)*x))).card:ℝ) ≤
      W*((A i₀).card:ℝ) := fun a ha =>
    (hq a ha).trans (mul_le_mul_of_nonneg_right hQcost (Nat.cast_nonneg _))
  have hAiSize : Real.log ((A i₀).card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 :=
    (Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hAi))
      (Nat.cast_le.mpr (Finset.card_le_card (hA i₀ hi₀)))).trans hXsize
  have hpoint' : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass (A i₀) u r ≤ W*r^κ*((A i₀).card:ℝ) := by
    intro u r hr hr1
    have hp : r^(t/2) ≤ r^κ := Real.rpow_le_rpow_of_exponent_ge
      (hδ.trans_le hr) hr1 (by linarith)
    have hh := mul_le_mul hPcost hp (Real.rpow_nonneg (hδ.le.trans hr) _) (Real.exp_pos _).le
    exact (hpoint u r hr).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  exact hobstruction N hN (A i₀) I J i₀ (2/ρ^4) KI hAi hJne hJI
    (hc i₀ hi₀).1 (hc i₀ hi₀).2.1 (hc i₀ hi₀).2.2 hKI hIJ
    (fun x hx => hXbound x (hA i₀ hi₀ hx))
    (fun x hx y hy hne => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hne)
    (fun i hi => (hc i hi).2.1) hAiSize hd' hpoint' hIball hIcost hq'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RegularGraphCosts
section
namespace OAI
namespace Falconer
public noncomputable def regularGraphCost (M : ℕ) : ℝ :=
  1+1024*(2*(M:ℝ)+3)^2+4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2+
    2*(1+4*(M:ℝ))^2+2*(M:ℝ)^2
 theorem regularGraphCost_one_le (M : ℕ) : 1 ≤ regularGraphCost M := by
  have hh : 0 ≤ 1024*(2*(M:ℝ)+3)^2+4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2+
      2*(1+4*(M:ℝ))^2+2*(M:ℝ)^2 := by positivity
  unfold regularGraphCost
  linarith
 theorem regular_graph_weak_costs {κ t R : ℝ} (hκ : κ ≤ 1) (ht : t ≤ 2)
    (M : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) :
    1024*(2*(M:ℝ)+3)^2*R^4/(R⁻¹)^6 ≤ regularGraphCost M*R^20 ∧
    4096*(2*((M*M:ℕ):ℝ)+3)*(2*(M:ℝ)+3)^2*R^4/(R⁻¹)^13 ≤ regularGraphCost M*R^20 ∧
    Real.sqrt ((2*(R/R⁻¹)*R*(R/(R⁻¹)^2)/R⁻¹)*(1+4*(M:ℝ))^t) ≤ regularGraphCost M*R^20 ∧
    (2/(R⁻¹)^4)*R*(M:ℝ)^(2*κ) ≤ regularGraphCost M*R^20 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have hC := regularGraphCost_one_le M
  have hD : 1024*(2*(M:ℝ)+3)^2 ≤ regularGraphCost M := by
    unfold regularGraphCost
    nlinarith [sq_nonneg (M:ℝ),sq_nonneg (1+4*(M:ℝ))]
  have hQ : 4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2 ≤ regularGraphCost M := by
    unfold regularGraphCost
    nlinarith [sq_nonneg (M:ℝ),sq_nonneg (1+4*(M:ℝ)),sq_nonneg (2*(M:ℝ)+3)]
  have hP : 2*(1+4*(M:ℝ))^2 ≤ regularGraphCost M := by
    have hh : 0 ≤ 1+1024*(2*(M:ℝ)+3)^2+
        4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2+2*(M:ℝ)^2 := by positivity
    unfold regularGraphCost
    linarith
  have hI : 2*(M:ℝ)^2 ≤ regularGraphCost M := by
    have hh : 0 ≤ 1+1024*(2*(M:ℝ)+3)^2+
        4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2+2*(1+4*(M:ℝ))^2 := by positivity
    unfold regularGraphCost
    linarith
  have hpow (n : ℕ) (hn : n ≤ 20) : R^n ≤ R^20 := pow_le_pow_right₀ hR hn
  have hCR : 1 ≤ regularGraphCost M*R^20 := by
    have hh := one_le_pow₀ hR (n := 20)
    nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = (1024*(2*(M:ℝ)+3)^2)*R^10 := by rw [inv_pow,div_inv_eq_mul]; ring
      _ ≤ regularGraphCost M*R^20 := mul_le_mul hD (hpow 10 (by omega)) (by positivity) (by linarith)
  · calc
      _ = (4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2)*R^17 := by
        rw [inv_pow,div_inv_eq_mul,Nat.cast_mul]; ring
      _ ≤ regularGraphCost M*R^20 := mul_le_mul hQ (hpow 17 (by omega)) (by positivity) (by linarith)
  · have he : 2*(R/R⁻¹)*R*(R/(R⁻¹)^2)/R⁻¹ = 2*R^7 := by
      field_simp
    have hp : (1+4*(M:ℝ))^t ≤ (1+4*(M:ℝ))^2 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 1+4*(M:ℝ)) ht
      simpa only [Real.rpow_two] using hh
    have hb : (2*R^7)*(1+4*(M:ℝ))^t ≤ regularGraphCost M*R^20 := by
      calc
        _ ≤ (2*R^7)*(1+4*(M:ℝ))^2 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (2*(1+4*(M:ℝ))^2)*R^7 := by ring
        _ ≤ _ := mul_le_mul hP (hpow 7 (by omega)) (by positivity) (by linarith)
    rw [he]
    exact (Real.sqrt_le_sqrt hb).trans (Real.sqrt_le_self_iff.mpr (Or.inr hCR))
  · have hp : (M:ℝ)^(2*κ) ≤ (M:ℝ)^2 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : 2*κ ≤ 2)
      simpa only [Real.rpow_two] using hh
    calc
      _ = (2*R^5)*(M:ℝ)^(2*κ) := by rw [inv_pow,div_inv_eq_mul]; ring
      _ ≤ (2*R^5)*(M:ℝ)^2 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2*(M:ℝ)^2)*R^5 := by ring
      _ ≤ _ := mul_le_mul hI (hpow 5 (by omega)) (by positivity) (by linarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.WeakGraphObstruction
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem weak_graph_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let R := Real.exp (γ*(N:ℝ)*Real.log 2)
      ∀ (t : ℝ) (I X Y : Finset ℝ) (A B : ℝ → Finset ℝ),
      2*κ ≤ t → t ≤ 2 → I.Nonempty → X.Nonempty → Y.Nonempty → X.card = Y.card →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) →
      (∀ i ∈ I, A i ⊆ X) → (∀ i ∈ I, B i ⊆ Y) →
      (∀ i ∈ I, R⁻¹*(X.card:ℝ) ≤ ((A i).card:ℝ)) →
      (∀ i ∈ I, R⁻¹*(Y.card:ℝ) ≤ ((B i).card:ℝ)) →
      (∀ i ∈ I, i ≠ 0 ∧ |i| ≤ M ∧ |i⁻¹| ≤ M) →
      (∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => i*y))).card:ℝ) ≤ R*(X.card:ℝ)) →
      ∀ (e : ℝ → ℝ → ℝ → Prop) (G : Finset (Space 2)),
      NormalizedFiniteBallBound δ t R G →
      (∀ i ∈ I, ∀ x ∈ A i, R⁻¹*((B i).card:ℝ) ≤ (((B i).filter fun y => e i x y).card:ℝ)) →
      (∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ B i, e i x y → rowPoint x y ∈ G) →
      (G.card:ℝ) ≤ R*(X.card:ℝ)*(Y.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ R*r^(2*κ)*(I.card:ℝ)) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 → False := by
  obtain ⟨ε,N0,hε,hN0,hobs⟩ := regular_graph_obstruction hκ hκ1 M hM
  obtain ⟨N1,hN1,hloss⟩ := scalar_fixed_losses hε
    (zero_lt_one.trans_le (regularGraphCost_one_le M)) zero_lt_one
  let γ := ε/80
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ,max N0 N1,hγ,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro t I X Y A B ht ht2 hI hX hY hXY hXbound hXsep hYsep hA hB hsizeA hsizeB
    hc hproj e G hreg hdegree hgraph hGsize hIball hXsize
  let R := Real.exp (γ*(N:ℝ)*Real.log 2)
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have hRpos : 0 < R := Real.exp_pos _
  have hcost : regularGraphCost M*R^20 ≤ W := by
    have he : R^20 = Real.exp ((ε/4)*(N:ℝ)*Real.log 2) := by
      rw [show R = Real.exp (γ*(N:ℝ)*Real.log 2) from rfl,← Real.exp_nat_mul]
      congr 1
      dsimp [γ]
      ring
    rw [he]
    exact (hloss N ((le_max_right _ _).trans hN)).1
  obtain ⟨hD,hQ,hP,hC⟩ := regular_graph_weak_costs hκ1 ht2 M hM hR
  exact hobs N ((le_max_left _ _).trans hN) R⁻¹ R R⁻¹ t R R R I X Y A B
    (inv_pos.mpr hRpos) hRpos.le (inv_pos.mpr hRpos) ht hR hRpos.le hR
    hI hX hY hXY hXbound hXsep hYsep hA hB hsizeA hsizeB hc hproj e G hreg
    hdegree hgraph hGsize hIball hXsize (hD.trans hcost) (by simpa only [Nat.cast_mul] using hQ.trans hcost)
    (hP.trans hcost) (hC.trans hcost)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DenseGraphParameters
section
namespace OAI
namespace Falconer
 theorem dense_graph_parameters {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let S := Real.exp (γ*(N:ℝ)*Real.log 2)
      let R := Real.exp (θ*(N:ℝ)*Real.log 2)
      1 ≤ S ∧ S ≤ R ∧ 67108864*S^13 ≤ R ∧ R⁻¹ ≤ (S⁻¹)^2/64 := by
  obtain ⟨N0,hN0,hbounds⟩ := scalar_fixed_losses hθ
    (by norm_num : (0:ℝ) < 67108864) (by norm_num : (0:ℝ) < 64)
  let γ := θ/100
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ,N0,hγ,hN0,?_⟩
  intro N hN
  dsimp only
  let S := Real.exp (γ*(N:ℝ)*Real.log 2)
  let R := Real.exp (θ*(N:ℝ)*Real.log 2)
  have hSpos : 0 < S := Real.exp_pos _
  have hRpos : 0 < R := Real.exp_pos _
  have hlog : 0 ≤ (N:ℝ)*Real.log 2 := by positivity
  have hS : 1 ≤ S := Real.one_le_exp_iff.mpr (by positivity)
  have hSR : S ≤ R := by
    apply Real.exp_le_exp.mpr
    dsimp [γ]
    nlinarith
  have hp (n : ℕ) (hn : (n:ℝ) ≤ 25) : S^n ≤ Real.exp ((θ/4)*(N:ℝ)*Real.log 2) := by
    rw [show S = Real.exp (γ*(N:ℝ)*Real.log 2) from rfl,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [γ]
    have hh := mul_le_mul_of_nonneg_right hn (mul_nonneg hθ.le hlog)
    nlinarith
  have h13 : 67108864*S^13 ≤ R :=
    (mul_le_mul_of_nonneg_left (hp 13 (by norm_num)) (by norm_num)).trans (hbounds N hN).1
  have h2 : 64*S^2 ≤ R :=
    (mul_le_mul_of_nonneg_left (hp 2 (by norm_num)) (by norm_num)).trans (hbounds N hN).2
  refine ⟨hS,hSR,h13,?_⟩
  have hi := one_div_le_one_div_of_le (by positivity : 0 < 64*S^2) h2
  have he : (S⁻¹)^2/64 = 1/(64*S^2) := by field_simp
  change R⁻¹ ≤ (S⁻¹)^2/64
  rw [he]
  simpa only [one_div] using hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DenseGraphComparableParameters
section
namespace OAI
namespace Falconer
 theorem dense_graph_comparable_parameters {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let S := Real.exp (γ*(N:ℝ)*Real.log 2)
      let R := Real.exp (θ*(N:ℝ)*Real.log 2)
      1 ≤ S ∧ S ≤ R ∧ 67108864*S^15 ≤ R ∧ R⁻¹ ≤ (S⁻¹)^2/64 := by
  obtain ⟨N0,hN0,hbounds⟩ := scalar_fixed_losses hθ
    (by norm_num : (0:ℝ) < 67108864) (by norm_num : (0:ℝ) < 64)
  let γ := θ/100
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ,N0,hγ,hN0,?_⟩
  intro N hN
  dsimp only
  let S := Real.exp (γ*(N:ℝ)*Real.log 2)
  let R := Real.exp (θ*(N:ℝ)*Real.log 2)
  have hSpos : 0 < S := Real.exp_pos _
  have hRpos : 0 < R := Real.exp_pos _
  have hlog : 0 ≤ (N:ℝ)*Real.log 2 := by positivity
  have hS : 1 ≤ S := Real.one_le_exp_iff.mpr (by positivity)
  have hSR : S ≤ R := by
    apply Real.exp_le_exp.mpr
    dsimp [γ]
    nlinarith
  have hp (n : ℕ) (hn : (n:ℝ) ≤ 25) : S^n ≤ Real.exp ((θ/4)*(N:ℝ)*Real.log 2) := by
    rw [show S = Real.exp (γ*(N:ℝ)*Real.log 2) from rfl,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [γ]
    have hh := mul_le_mul_of_nonneg_right hn (mul_nonneg hθ.le hlog)
    nlinarith
  have h15 : 67108864*S^15 ≤ R :=
    (mul_le_mul_of_nonneg_left (hp 15 (by norm_num)) (by norm_num)).trans (hbounds N hN).1
  have h2 : 64*S^2 ≤ R :=
    (mul_le_mul_of_nonneg_left (hp 2 (by norm_num)) (by norm_num)).trans (hbounds N hN).2
  refine ⟨hS,hSR,h15,?_⟩
  have hi := one_div_le_one_div_of_le (by positivity : 0 < 64*S^2) h2
  have he : (S⁻¹)^2/64 = 1/(64*S^2) := by field_simp
  change R⁻¹ ≤ (S⁻¹)^2/64
  rw [he]
  simpa only [one_div] using hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RegularGraphRadiusCosts
section
namespace OAI
namespace Falconer
 theorem regular_graph_radius_cost {R : ℝ} (hR : 1 ≤ R) (M : ℕ) (hM : (M:ℝ) ≤ R) :
    regularGraphCost M ≤ 1048576*R^4 := by
  have hM0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hm2 : (M:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ hM0 hM 2
  have hr2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hr4 : 1 ≤ R^4 := one_le_pow₀ hR
  have hr24 : R^2 ≤ R^4 := pow_le_pow_right₀ hR (by omega)
  have hl : 2*(M:ℝ)+3 ≤ 5*R := by linarith
  have hlsq : (2*(M:ℝ)+3)^2 ≤ 25*R^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(M:ℝ)+3) hl 2
    nlinarith
  have hb : (1+4*(M:ℝ))^2 ≤ 25*R^2 := by
    have hl' : 1+4*(M:ℝ) ≤ 5*R := by linarith
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+4*(M:ℝ)) hl' 2
    nlinarith
  have ht : 2*(M:ℝ)^2+3 ≤ 5*R^2 := by nlinarith
  have hp : (2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2 ≤ 125*R^4 := by
    have hh := mul_le_mul ht hlsq (sq_nonneg _) (by positivity : 0 ≤ 5*R^2)
    nlinarith
  unfold regularGraphCost
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.UnbalancedRatioNormalization
section
namespace OAI
namespace Falconer
 theorem normalize_unbalanced_ratio {D C K ρ N P Q A : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hN : 0 < N) (hP : 0 < P)
    (hNP : N ≤ Q*P) (hA : ρ*N ≤ A)
    (hbound : D*ρ^12*N*P^2 ≤ C*(K*N)^4) :
    D ≤ (C*K^4*Q^2/ρ^13)*A := by
  have hNP2 : N^2 ≤ Q^2*P^2 := by
    have hh := pow_le_pow_left₀ hN.le hNP 2
    nlinarith
  have hcore : D*ρ^12 ≤ C*K^4*N*Q^2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hN (sq_pos_of_pos hP))).1
    calc
      _ = D*ρ^12*N*P^2 := by ring
      _ ≤ C*(K*N)^4 := hbound
      _ = (C*K^4*N^2)*N^2 := by ring
      _ ≤ (C*K^4*N^2)*(Q^2*P^2) :=
        mul_le_mul_of_nonneg_left hNP2 (by positivity)
      _ = _ := by ring
  have hd : D ≤ (C*K^4*Q^2/ρ^12)*N := by
    have hh := (le_div_iff₀ (pow_pos hρ 12)).2 hcore
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hs := mul_le_mul_of_nonneg_left hA (show 0 ≤ C*K^4*Q^2/ρ^13 by positivity)
  calc
    _ ≤ (C*K^4*Q^2/ρ^12)*N := hd
    _ = (C*K^4*Q^2/ρ^13)*(ρ*N) := by field_simp
    _ ≤ _ := hs
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonUnbalancedProjections
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem common_unbalanced_ratio_projections {α : Type*} {δ ρ K Q : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hK : 0 ≤ K) (hQ : 1 ≤ Q)
    (I : Finset α) (X Y : Finset ℝ) (A B : α → Finset ℝ) (c : α → ℝ)
    (hI : I.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : (X.card:ℝ) ≤ Q*(Y.card:ℝ))
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hA : ∀ i ∈ I, A i ⊆ X) (hB : ∀ i ∈ I, B i ⊆ Y)
    (hsizeA : ∀ i ∈ I, ρ*(X.card : ℝ) ≤ ((A i).card : ℝ))
    (hsizeB : ∀ i ∈ I, ρ*(Y.card : ℝ) ≤ ((B i).card : ℝ))
    (M : ℕ) (hc : ∀ i ∈ I, c i ≠ 0 ∧ |c i| ≤ M ∧ |(c i)⁻¹| ≤ M)
    (hproj : ∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => c i*y))).card : ℝ) ≤
      K*(X.card : ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      ρ^4*(I.card : ℝ) ≤ 2*(J.card : ℝ) ∧ (A i₀).Nonempty ∧
      ((scalarCells δ (A i₀+A i₀)).card : ℝ) ≤
        (1024*(2*M+3)^2*K^4*Q^2/ρ^6)*(scalarCells δ (A i₀)).card ∧
      ∀ j ∈ J,
        ((scalarCells δ (A i₀-(A i₀).image (fun x => (c j/c i₀)*x))).card : ℝ) ≤
          (4096*(2*(M*M)+3)*(2*M+3)^2*K^4*Q^2/ρ^13)*(scalarCells δ (A i₀)).card := by
  classical
  obtain ⟨i₀,hi₀,J,hJI,hJ,hraw⟩ := common_small_ratio_projections hδ hρ
    (by positivity : 0 ≤ K*(X.card : ℝ)) I X Y A B c hI hX hY hXsep hYsep
    hA hB hsizeA hsizeB M hc hproj
  have hN : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hAi0 : 0 < ((A i₀).card : ℝ) := (mul_pos hρ hN).trans_le (hsizeA i₀ hi₀)
  have hAi : (A i₀).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hAi0)
  have hAc : (scalarCells δ (A i₀)).card = (A i₀).card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ
      (fun x hx y hy hxy => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hxy))
  have hP : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hbase : ((scalarCells δ (A i₀+(B i₀).image (fun y => c i₀*y))).card : ℝ) ≤
      (K/ρ)*(scalarCells δ (A i₀)).card := by
    apply (hproj i₀ hi₀).trans
    rw [hAc]
    have hh := mul_le_mul_of_nonneg_left (hsizeA i₀ hi₀) (div_nonneg hK hρ.le)
    calc
      _ = (K/ρ)*(ρ*(X.card : ℝ)) := by field_simp
      _ ≤ _ := hh
  have hBsize : (ρ/Q)*((scalarCells δ (A i₀)).card : ℝ) ≤ ((B i₀).card : ℝ) := by
    rw [hAc]
    have hAX : ((A i₀).card:ℝ) ≤ (X.card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hA i₀ hi₀))
    have hh := mul_le_mul_of_nonneg_left (hAX.trans hXY) (show 0 ≤ ρ/Q by positivity)
    calc
      _ ≤ (ρ/Q)*(Q*(Y.card:ℝ)) := hh
      _ = ρ*(Y.card:ℝ) := by field_simp
      _ ≤ _ := hsizeB i₀ hi₀
  have hd := scalar_doubling_from_projection hδ (hc i₀ hi₀).1 (div_pos hρ hQpos) (A i₀) (B i₀)
    hAi M (hc i₀ hi₀).2.2
    (fun x hx y hy hxy => hYsep x (hB i₀ hi₀ hx) y (hB i₀ hi₀ hy) hxy) hBsize hbase
  refine ⟨i₀,hi₀,J,hJI,hJ,hAi,?_,?_⟩
  · convert hd using 1
    field_simp
  · intro j hj
    have hb := hraw j hj
    have hh := normalize_unbalanced_ratio
      (by positivity : 0 ≤ (4096 : ℝ)*(2*(M*M)+3)*(2*M+3)^2)
      hρ hN hP hXY (hsizeA i₀ hi₀) hb
    rw [hAc]
    exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CommonUnbalancedReference
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem common_unbalanced_regular_reference {α : Type*} {δ ρ K η t Kreg L Q : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hη : 0 < η)
    (ht : 0 ≤ t) (hKreg : 1 ≤ Kreg) (hL : 0 ≤ L)
    (I : Finset α) (X Y : Finset ℝ) (A B : α → Finset ℝ) (c : α → ℝ)
    (hI : I.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : (X.card:ℝ) ≤ Q*(Y.card:ℝ))
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|)
    (hA : ∀ i ∈ I, A i ⊆ X) (hB : ∀ i ∈ I, B i ⊆ Y)
    (hsizeA : ∀ i ∈ I, ρ*(X.card:ℝ) ≤ ((A i).card:ℝ))
    (hsizeB : ∀ i ∈ I, ρ*(Y.card:ℝ) ≤ ((B i).card:ℝ))
    (M : ℕ) (hc : ∀ i ∈ I, c i ≠ 0 ∧ |c i| ≤ M ∧ |(c i)⁻¹| ≤ M)
    (hproj : ∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => c i*y))).card:ℝ) ≤
      K*(X.card:ℝ))
    (e : α → ℝ → ℝ → Prop) (G : Finset (Space 2))
    (hreg : NormalizedFiniteBallBound δ t Kreg G)
    (hdegree : ∀ i ∈ I, ∀ x ∈ A i,
      η*((B i).card:ℝ) ≤ (((B i).filter fun y => e i x y).card:ℝ))
    (hgraph : ∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ B i, e i x y → rowPoint x y ∈ G)
    (hGsize : (G.card:ℝ) ≤ L*(X.card:ℝ)*(Y.card:ℝ)) :
    ∃ i₀ ∈ I, ∃ J ⊆ I,
      ρ^4*(I.card:ℝ) ≤ 2*(J.card:ℝ) ∧ (A i₀).Nonempty ∧
      ((scalarCells δ (A i₀+A i₀)).card:ℝ) ≤
        (1024*(2*M+3)^2*K^4*Q^2/ρ^6)*(scalarCells δ (A i₀)).card ∧
      (∀ j ∈ J,
        ((scalarCells δ (A i₀-(A i₀).image (fun x => (c j/c i₀)*x))).card:ℝ) ≤
          (4096*(2*(M*M)+3)*(2*M+3)^2*K^4*Q^2/ρ^13)*(scalarCells δ (A i₀)).card) ∧
      ∀ u r : ℝ, δ ≤ r → scalarBallMass (A i₀) u r ≤
        Real.sqrt ((2*(K/ρ)*Kreg*(L/ρ^2)/η)*(1+4*(M:ℝ))^t)*
          r^(t/2)*((A i₀).card:ℝ) := by
  classical
  obtain ⟨i₀,hi₀,J,hJI,hJ,hAi,hd,hr⟩ := common_unbalanced_ratio_projections
    hδ hρ hK hQ I X Y A B c hI hX hY hXY hXsep hYsep hA hB hsizeA hsizeB M hc hproj
  refine ⟨i₀,hi₀,J,hJI,hJ,hAi,hd,hr,?_⟩
  have hYpos : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  have hBi : (B i₀).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos hρ hYpos).trans_le (hsizeB i₀ hi₀)))
  have hXA : (X.card:ℝ) ≤ ((A i₀).card:ℝ)/ρ :=
    (le_div_iff₀ hρ).2 (by simpa only [mul_comm] using hsizeA i₀ hi₀)
  have hYB : (Y.card:ℝ) ≤ ((B i₀).card:ℝ)/ρ :=
    (le_div_iff₀ hρ).2 (by simpa only [mul_comm] using hsizeB i₀ hi₀)
  have hGp : (G.card:ℝ) ≤ (L/ρ^2)*((A i₀).card:ℝ)*((B i₀).card:ℝ) := by
    calc
      _ ≤ L*(X.card:ℝ)*(Y.card:ℝ) := hGsize
      _ = L*((X.card:ℝ)*(Y.card:ℝ)) := by ring
      _ ≤ L*((((A i₀).card:ℝ)/ρ)*(((B i₀).card:ℝ)/ρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hXA hYB (Nat.cast_nonneg _)
          (by positivity)) hL
      _ = _ := by ring
  have hsmall : ((scalarCells δ (A i₀+(B i₀).image (fun y => c i₀*y))).card:ℝ) ≤
      (K/ρ)*((A i₀).card:ℝ) := by
    calc
      _ ≤ K*(X.card:ℝ) := hproj i₀ hi₀
      _ ≤ K*(((A i₀).card:ℝ)/ρ) := mul_le_mul_of_nonneg_left hXA hK
      _ = _ := by ring
  exact scalar_graph_ball_bound hδ ht (hc i₀ hi₀).1 (hc i₀ hi₀).2.2
    (div_nonneg hK hρ.le) hKreg hη (div_nonneg hL (sq_nonneg _))
    (A i₀) (B i₀) hAi hBi
    (fun x hx y hy hne => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hne)
    (e i₀) G hreg (hdegree i₀ hi₀) (hgraph i₀ hi₀) hGp hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarMaxRatioProjection
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_max_ratio_projection {δ K a b : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (X : Finset ℝ) (hX : X.Nonempty) (ha : |a| ≤ K) (hb : 1 ≤ |b|)
    (hd : ((scalarCells δ (X+X)).card:ℝ) ≤ K*(scalarCells δ X).card)
    (hpa : ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) ≤ K*(scalarCells δ X).card)
    (hpb : ((scalarCells δ (X+X.image (fun x => b*x))).card:ℝ) ≤ K*(scalarCells δ X).card) :
    ((scalarCells δ (X+X.image (fun x => (a/b)*x))).card:ℝ) ≤
      (68096*(5:ℝ)^8)*K^9*(scalarCells δ X).card := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hbpos : 0 < |b| := zero_lt_one.trans_le hb
  have hbne : b ≠ 0 := abs_pos.mp hbpos
  have hbinv : |b⁻¹| ≤ (1:ℝ) := by
    rw [abs_inv]
    exact (inv_le_one₀ hbpos).2 hb
  have hi := scalar_inverse_coefficient_cells hδ hbne X 1 (by simpa only [Nat.cast_one] using hbinv)
  have hiR : ((scalarCells δ (X+X.image (fun x => b⁻¹*x))).card:ℝ) ≤
      5*((scalarCells δ (X+X.image (fun x => b*x))).card:ℝ) := by exact_mod_cast hi
  have hib : ((scalarCells δ (X+X.image (fun x => b⁻¹*x))).card:ℝ) ≤
      (5*K)*(scalarCells δ X).card :=
    hiR.trans ((mul_le_mul_of_nonneg_left hpb (by norm_num)).trans_eq (by ring))
  let m := ⌈K⌉₊
  have hmlo : K ≤ (m:ℝ) := Nat.le_ceil K
  have hmhi : (m:ℝ) ≤ 2*K := by
    have hh := Nat.ceil_lt_add_one hK0
    change (m:ℝ) < K+1 at hh
    linarith
  have hK5 : K ≤ 5*K := by linarith
  have hm := scalar_coefficient_mul hδ (by positivity : 0 ≤ 5*K) X hX m (ha.trans hmlo)
    (hd.trans (mul_le_mul_of_nonneg_right hK5 (Nat.cast_nonneg _)))
    (hpa.trans (mul_le_mul_of_nonneg_right hK5 (Nat.cast_nonneg _))) hib
  have hf : 3584*(4*(m:ℝ)+11) ≤ 68096*K := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hf (show 0 ≤ (5*K)^8*(scalarCells δ X).card by positivity)
  calc
    _ ≤ (3584*(4*(m:ℝ)+11))*(5*K)^8*(scalarCells δ X).card := by
      simpa only [div_eq_mul_inv] using hm
    _ ≤ (68096*K)*((5*K)^8*(scalarCells δ X).card) := by nlinarith
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarWeakRadiusProjection
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
 theorem scalar_weak_radius_projection {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ X : Finset ℝ, X.Nonempty → (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      ∀ E : Finset ℝ, E.Nonempty → (∀ a ∈ E, |a| ≤ W) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ)) →
      ∃ a ∈ E, W*(X.card:ℝ) < ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) := by
  classical
  obtain ⟨η,N0,hη,hN0,hprojection⟩ := scalar_bounded_projection hκ hκ1
  obtain ⟨N1,hN1,hloss⟩ := scalar_fixed_losses hη
    (by norm_num : (0:ℝ) < 68096*(5:ℝ)^8) zero_lt_one
  let ε := η/36
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,max N0 N1,hε,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro X hX hXbound hsep hsize hd hpoint E hE hEbound hEball
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  let WF := Real.exp (η*(N:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  have hW1 : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  have hW0 : 0 ≤ W := (Real.exp_pos _).le
  have hlog : 0 ≤ (N:ℝ)*Real.log 2 := by positivity
  have hpower (n : ℕ) (hn : (n:ℝ) ≤ 36) : W^n ≤ WF := by
    rw [show W = Real.exp (ε*(N:ℝ)*Real.log 2) from rfl,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [ε]
    have hh := mul_le_mul_of_nonneg_right hn (mul_nonneg hη.le hlog)
    nlinarith
  have hWWF : W ≤ WF := by simpa only [pow_one] using hpower 1 (by norm_num)
  have hbudget : (68096*(5:ℝ)^8)*W^9 ≤ WF := by
    have he : W^9 = Real.exp ((η/4)*(N:ℝ)*Real.log 2) := by
      rw [show W = Real.exp (ε*(N:ℝ)*Real.log 2) from rfl,← Real.exp_nat_mul]
      congr 1
      dsimp [ε]
      ring
    rw [he]
    exact (hloss N ((le_max_right _ _).trans hN)).1
  have hpointF : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ WF*r^κ*(X.card:ℝ) := by
    intro u r hr hr1
    have hh := mul_le_mul_of_nonneg_right hWWF
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) κ) (Nat.cast_nonneg X.card))
    exact (hpoint u r hr hr1).trans (by nlinarith)
  have hdF : ((scalarCells δ (X+X)).card:ℝ) ≤ WF*(X.card:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_right hWWF (Nat.cast_nonneg _))
  by_contra hn
  push Not at hn
  obtain ⟨b,hb,hmax⟩ := E.exists_max_image (fun a => |a|) hE
  by_cases hb1 : |b| ≤ 1
  · have heball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ WF*r^(2*κ)*(E.card:ℝ) := by
      intro u r hr hr1
      have hh := mul_le_mul_of_nonneg_right hWWF
        (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg E.card))
      exact (hEball u r hr hr1).trans (by nlinarith)
    obtain ⟨a,ha,hgain⟩ := hprojection N ((le_max_left _ _).trans hN) X hX hXbound hsep hsize
      hdF hpointF E hE (fun a ha => (hmax a ha).trans hb1) heball
    have hh := (hn a ha).trans (mul_le_mul_of_nonneg_right hWWF (Nat.cast_nonneg _))
    exact (not_lt_of_ge hh) hgain
  · have hbpos : 0 < |b| := zero_lt_one.trans (lt_of_not_ge hb1)
    have hbne : b ≠ 0 := abs_pos.mp hbpos
    let F := E.image (fun a => -a/(-b))
    have hF : F.Nonempty := hE.image _
    have hFbound : ∀ a ∈ F, |a| ≤ 1 := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      rw [neg_div_neg_eq,abs_div]
      exact (div_le_one hbpos).2 (hmax x hx)
    have hFball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass F u r ≤ WF*r^(2*κ)*(F.card:ℝ) := by
      intro u r hr _
      have hh := scalar_ratio_family_ball hδ (by positivity : 0 ≤ 2*κ) hW1 hW1
        (neg_ne_zero.mpr hbne) (by simpa only [abs_neg] using hEbound b hb)
        E E (Finset.Subset.refl _) (by simp : (E.card:ℝ) ≤ 1*(E.card:ℝ)) hEball u r hr
      have hp : W^(2*κ) ≤ W^2 := by
        have hh := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith : 2*κ ≤ 2)
        simpa only [Real.rpow_two] using hh
      have hc : 1*W*W^(2*κ) ≤ WF := by
        calc
          _ ≤ W*W^2 := by nlinarith
          _ = W^3 := by ring
          _ ≤ WF := hpower 3 (by norm_num)
      have hm := mul_le_mul_of_nonneg_right hc
        (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg F.card))
      change scalarBallMass F u r ≤ (1*W*W^(2*κ))*r^(2*κ)*(F.card:ℝ) at hh
      exact hh.trans (by nlinarith)
    obtain ⟨a,ha,hgain⟩ := hprojection N ((le_max_left _ _).trans hN)
      X hX hXbound hsep hsize hdF hpointF F hF hFbound hFball
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have hXc : (scalarCells δ X).card = X.card :=
      Finset.card_image_of_injOn (scalarCells_injective hδ hsep)
    have hp (a : ℝ) (ha : a ∈ E) :
        ((scalarCells δ (X+X.image (fun x => a*x))).card:ℝ) ≤ W*(scalarCells δ X).card := by
      rw [hXc]
      exact hn a ha
    have hh := scalar_max_ratio_projection hδ hW1 X hX (hEbound x hx)
      (lt_of_not_ge hb1).le (by simpa only [hXc] using hd) (hp x hx) (hp b hb)
    have hupper := hh.trans (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))
    rw [hXc] at hupper
    simp only [neg_div_neg_eq] at hgain
    exact (not_lt_of_ge hupper) hgain
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarWeakReference
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_weak_reference_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (M : ℕ), 1 ≤ M → (M:ℝ)^2 ≤ W →
      ∀ (X I J : Finset ℝ) (c A K : ℝ),
      X.Nonempty → J.Nonempty → J ⊆ I → c ≠ 0 → |c| ≤ M → |c⁻¹| ≤ M →
      1 ≤ K → (I.card:ℝ) ≤ A*(J.card:ℝ) →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ a ∈ I, |a| ≤ M) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      ((scalarCells δ (X+X)).card:ℝ) ≤ W*(X.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass X u r ≤ W*r^κ*(X.card:ℝ)) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ K*r^(2*κ)*(I.card:ℝ)) →
      A*K*(M:ℝ)^(2*κ) ≤ W →
      (∀ a ∈ J, ((scalarCells δ (X-X.image (fun x => (a/c)*x))).card:ℝ) ≤ W*(X.card:ℝ)) →
      False := by
  obtain ⟨ε,N0,hε,hN0,hprojection⟩ := Regularization.scalar_weak_radius_projection hκ hκ1
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro N hN
  dsimp only
  intro M hM hMcost X I J c A K hX hJ hJI hc hcM hciM hK hIJ hXbound hsep hIbound hsize hd hball hIball hcost hproj
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  let E := J.image (fun a => -a/c)
  have hδ : 0 < δ := by positivity
  have hE : E.Nonempty := hJ.image _
  have hEbound : ∀ a ∈ E, |a| ≤ W := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [div_eq_mul_inv,abs_mul,abs_neg]
    have hh := mul_le_mul (hIbound b (hJI hb)) hciM (abs_nonneg _) (Nat.cast_nonneg M)
    exact hh.trans (by simpa only [pow_two] using hMcost)
  have hEball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ W*r^(2*κ)*(E.card:ℝ) := by
    intro u r hr _
    have hh := scalar_ratio_family_ball hδ (by positivity : 0 ≤ 2*κ) hK
      (by exact_mod_cast hM : (1:ℝ) ≤ M) hc hcM I J hJI hIJ hIball u r hr
    have hm := mul_le_mul_of_nonneg_right hcost
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg E.card))
    change scalarBallMass E u r ≤ (A*K*(M:ℝ)^(2*κ))*r^(2*κ)*(E.card:ℝ) at hh
    nlinarith
  obtain ⟨a,ha,hgain⟩ := hprojection N hN X hX hXbound hsep hsize hd hball E hE hEbound hEball
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have he : X+X.image (fun x => (-b/c)*x) = X-X.image (fun x => (b/c)*x) := by
    rw [neg_div]
    exact scalar_negative_sum X (b/c)
  rw [he] at hgain
  exact (not_lt_of_ge (hproj b hb)) hgain
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RegularUnbalancedGraph
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem regular_unbalanced_graph_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (M : ℕ), 1 ≤ M → (M:ℝ)^2 ≤ W →
      ∀ (Q ρ K η t Kreg L KI : ℝ) (I X Y : Finset ℝ) (A B : ℝ → Finset ℝ),
      1 ≤ Q → 0 < ρ → 0 ≤ K → 0 < η → 2*κ ≤ t → 1 ≤ Kreg → 0 ≤ L → 1 ≤ KI →
      I.Nonempty → X.Nonempty → Y.Nonempty → (X.card:ℝ) ≤ Q*(Y.card:ℝ) →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) →
      (∀ i ∈ I, A i ⊆ X) → (∀ i ∈ I, B i ⊆ Y) →
      (∀ i ∈ I, ρ*(X.card:ℝ) ≤ ((A i).card:ℝ)) →
      (∀ i ∈ I, ρ*(Y.card:ℝ) ≤ ((B i).card:ℝ)) →
      (∀ i ∈ I, i ≠ 0 ∧ |i| ≤ M ∧ |i⁻¹| ≤ M) →
      (∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => i*y))).card:ℝ) ≤ K*(X.card:ℝ)) →
      ∀ (e : ℝ → ℝ → ℝ → Prop) (G : Finset (Space 2)),
      NormalizedFiniteBallBound δ t Kreg G →
      (∀ i ∈ I, ∀ x ∈ A i, η*((B i).card:ℝ) ≤ (((B i).filter fun y => e i x y).card:ℝ)) →
      (∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ B i, e i x y → rowPoint x y ∈ G) →
      (G.card:ℝ) ≤ L*(X.card:ℝ)*(Y.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ KI*r^(2*κ)*(I.card:ℝ)) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 →
      1024*(2*M+3)^2*K^4*Q^2/ρ^6 ≤ W →
      4096*(2*(M*M)+3)*(2*M+3)^2*K^4*Q^2/ρ^13 ≤ W →
      Real.sqrt ((2*(K/ρ)*Kreg*(L/ρ^2)/η)*(1+4*(M:ℝ))^t) ≤ W →
      (2/ρ^4)*KI*(M:ℝ)^(2*κ) ≤ W → False := by
  obtain ⟨ε,N0,hε,hN0,hobstruction⟩ := scalar_weak_reference_obstruction hκ hκ1
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro N hN
  dsimp only
  intro M hM hMcost Q ρ K η t Kreg L KI I X Y A B hQ hρ hK hη ht hKreg hL hKI hI hX hY hXY
    hXbound hXsep hYsep hA hB hsizeA hsizeB hc hproj e G hreg hdegree hgraph hGsize
    hIball hXsize hDcost hQcost hPcost hIcost
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨i₀,hi₀,J,hJI,hJ,hAi,hd,hq,hpoint⟩ := common_unbalanced_regular_reference hδ hρ hK hQ hη
    (by linarith : 0 ≤ t) hKreg hL I X Y A B id hI hX hY hXY hXsep hYsep
    hA hB hsizeA hsizeB M hc hproj e G hreg hdegree hgraph hGsize
  have hJne : J.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < ρ^4*(I.card:ℝ) := mul_pos (pow_pos hρ _)
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hI))
    have : 0 < (J.card:ℝ) := by linarith
    exact_mod_cast this
  have hIJ : (I.card:ℝ) ≤ (2/ρ^4)*(J.card:ℝ) := by
    have hh : (I.card:ℝ) ≤ (2*(J.card:ℝ))/ρ^4 :=
      (le_div_iff₀ (pow_pos hρ 4)).2 (by simpa only [mul_comm] using hJ)
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hAc : (scalarCells δ (A i₀)).card = (A i₀).card :=
    Finset.card_image_of_injOn (scalarCells_injective hδ
      (fun x hx y hy hne => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hne))
  rw [hAc] at hd hq
  have hd' : ((scalarCells δ (A i₀+A i₀)).card:ℝ) ≤ W*((A i₀).card:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_right hDcost (Nat.cast_nonneg _))
  have hq' : ∀ a ∈ J, ((scalarCells δ (A i₀-(A i₀).image (fun x => (a/i₀)*x))).card:ℝ) ≤
      W*((A i₀).card:ℝ) := fun a ha =>
    (hq a ha).trans (mul_le_mul_of_nonneg_right hQcost (Nat.cast_nonneg _))
  have hAiSize : Real.log ((A i₀).card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 :=
    (Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hAi))
      (Nat.cast_le.mpr (Finset.card_le_card (hA i₀ hi₀)))).trans hXsize
  have hpoint' : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass (A i₀) u r ≤ W*r^κ*((A i₀).card:ℝ) := by
    intro u r hr hr1
    have hp : r^(t/2) ≤ r^κ := Real.rpow_le_rpow_of_exponent_ge
      (hδ.trans_le hr) hr1 (by linarith)
    have hh := mul_le_mul hPcost hp (Real.rpow_nonneg (hδ.le.trans hr) _) (Real.exp_pos _).le
    exact (hpoint u r hr).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  exact hobstruction N hN M hM hMcost (A i₀) I J i₀ (2/ρ^4) KI hAi hJne hJI
    (hc i₀ hi₀).1 (hc i₀ hi₀).2.1 (hc i₀ hi₀).2.2 hKI hIJ
    (fun x hx => hXbound x (hA i₀ hi₀ hx))
    (fun x hx y hy hne => hXsep x (hA i₀ hi₀ hx) y (hA i₀ hi₀ hy) hne)
    (fun i hi => (hc i hi).2.1) hAiSize hd' hpoint' hIball hIcost hq'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.WeakUnbalancedGraph
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem weak_unbalanced_graph_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let R := Real.exp (γ*(N:ℝ)*Real.log 2)
      ∀ (M : ℕ), 1 ≤ M → (M:ℝ) ≤ R →
      ∀ (Q : ℝ), 1 ≤ Q → Q ≤ R →
      ∀ (t : ℝ) (I X Y : Finset ℝ) (A B : ℝ → Finset ℝ),
      2*κ ≤ t → t ≤ 2 → I.Nonempty → X.Nonempty → Y.Nonempty → (X.card:ℝ) ≤ Q*(Y.card:ℝ) →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) →
      (∀ i ∈ I, A i ⊆ X) → (∀ i ∈ I, B i ⊆ Y) →
      (∀ i ∈ I, R⁻¹*(X.card:ℝ) ≤ ((A i).card:ℝ)) →
      (∀ i ∈ I, R⁻¹*(Y.card:ℝ) ≤ ((B i).card:ℝ)) →
      (∀ i ∈ I, i ≠ 0 ∧ |i| ≤ M ∧ |i⁻¹| ≤ M) →
      (∀ i ∈ I, ((scalarCells δ (A i+(B i).image (fun y => i*y))).card:ℝ) ≤ R*(X.card:ℝ)) →
      ∀ (e : ℝ → ℝ → ℝ → Prop) (G : Finset (Space 2)),
      NormalizedFiniteBallBound δ t R G →
      (∀ i ∈ I, ∀ x ∈ A i, R⁻¹*((B i).card:ℝ) ≤ (((B i).filter fun y => e i x y).card:ℝ)) →
      (∀ i ∈ I, ∀ x ∈ A i, ∀ y ∈ B i, e i x y → rowPoint x y ∈ G) →
      (G.card:ℝ) ≤ R*(X.card:ℝ)*(Y.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ R*r^(2*κ)*(I.card:ℝ)) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 → False := by
  obtain ⟨ε,N0,hε,hN0,hobs⟩ := regular_unbalanced_graph_obstruction hκ hκ1
  obtain ⟨N1,hN1,hloss⟩ := scalar_fixed_losses hε
    (by norm_num : (0:ℝ) < 1048576) zero_lt_one
  let γ := ε/104
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ,max N0 N1,hγ,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro M hM hMR Q hQ1 hQR t I X Y A B ht ht2 hI hX hY hXY hXbound hXsep hYsep hA hB hsizeA hsizeB
    hc hproj e G hreg hdegree hgraph hGsize hIball hXsize
  let R := Real.exp (γ*(N:ℝ)*Real.log 2)
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have hRpos : 0 < R := Real.exp_pos _
  have hcost : regularGraphCost M*R^22 ≤ W := by
    have hb := mul_le_mul_of_nonneg_right (regular_graph_radius_cost hR M hMR)
      (show 0 ≤ R^22 by positivity)
    have he : R^26 = Real.exp ((ε/4)*(N:ℝ)*Real.log 2) := by
      rw [show R = Real.exp (γ*(N:ℝ)*Real.log 2) from rfl,← Real.exp_nat_mul]
      congr 1
      dsimp [γ]
      ring
    calc
      _ ≤ 1048576*R^4*R^22 := hb
      _ = 1048576*R^26 := by ring
      _ ≤ W := by rw [he]; exact (hloss N ((le_max_right _ _).trans hN)).1
  have hMcost : (M:ℝ)^2 ≤ W := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg M) hMR 2).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ (N:ℝ)*Real.log 2 := by positivity
    dsimp [γ]
    nlinarith
  obtain ⟨hD,hRatio,hP,hC⟩ := regular_graph_weak_costs hκ1 ht2 M hM hR
  have hbase : regularGraphCost M*R^20 ≤ W :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (show 20 ≤ (22:ℕ) by omega))
      (zero_le_one.trans (regularGraphCost_one_le M))).trans hcost
  have hQ2 : Q^2 ≤ R^2 := pow_le_pow_left₀ (zero_le_one.trans hQ1) hQR 2
  have hD' : (1024*(2*(M:ℝ)+3)^2*R^4/(R⁻¹)^6)*Q^2 ≤ W := by
    have hh := mul_le_mul hD hQ2 (sq_nonneg Q) (mul_nonneg (zero_le_one.trans (regularGraphCost_one_le M)) (by positivity))
    apply le_trans _ hcost
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  have hRatio' : (4096*(2*((M*M:ℕ):ℝ)+3)*(2*(M:ℝ)+3)^2*R^4/(R⁻¹)^13)*Q^2 ≤ W := by
    have hh := mul_le_mul hRatio hQ2 (sq_nonneg Q) (mul_nonneg (zero_le_one.trans (regularGraphCost_one_le M)) (by positivity))
    apply le_trans _ hcost
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  exact hobs N ((le_max_left _ _).trans hN) M hM hMcost Q R⁻¹ R R⁻¹ t R R R I X Y A B
    hQ1 (inv_pos.mpr hRpos) hRpos.le (inv_pos.mpr hRpos) ht hR hRpos.le hR
    hI hX hY hXY hXbound hXsep hYsep hA hB hsizeA hsizeB hc hproj e G hreg
    hdegree hgraph hGsize hIball hXsize
    (by exact (le_of_eq (by ring)).trans (hD'.trans_eq (by ring)))
    (by
      have hh := hRatio'
      push_cast at hh
      exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring)))
    (hP.trans hbase) (hC.trans hbase)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DenseUnbalancedGraph
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem dense_unbalanced_graph_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let S := Real.exp (γ*(N:ℝ)*Real.log 2)
      ∀ (M : ℕ), 1 ≤ M → (M:ℝ) ≤ S →
      ∀ (Q : ℝ), 1 ≤ Q → Q ≤ S →
      ∀ (t : ℝ) (I X Y : Finset ℝ) (e : ℝ → ℝ → ℝ → Prop) (D : ℝ → Finset ℤ)
        (G : Finset (Space 2)),
      2*κ ≤ t → t ≤ 2 → I.Nonempty → X.Nonempty → Y.Nonempty → (X.card:ℝ) ≤ Q*(Y.card:ℝ) →
      (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) →
      (∀ i ∈ I, ∀ x ∈ Y.image (fun y => i*y), ∀ y ∈ Y.image (fun y => i*y), x ≠ y → δ ≤ |x-y|) →
      (∀ i ∈ I, i ≠ 0 ∧ |i| ≤ M ∧ |i⁻¹| ≤ M) →
      (∀ i ∈ I, S⁻¹*(X.card:ℝ)*(Y.card:ℝ) ≤ ∑ x ∈ X, ((Y.filter fun y => e i x y).card:ℝ)) →
      (∀ i ∈ I, ∀ x ∈ X, ∀ y ∈ Y, e i x y → ⌊(x+i*y)/δ⌋ ∈ D i) →
      (∀ i ∈ I, ((D i).card:ℝ) ≤ S*(X.card:ℝ)) →
      NormalizedFiniteBallBound δ t S G →
      (∀ i ∈ I, ∀ x ∈ X, ∀ y ∈ Y, e i x y → rowPoint x y ∈ G) →
      (G.card:ℝ) ≤ S*(X.card:ℝ)*(Y.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ S*r^(2*κ)*(I.card:ℝ)) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 → False := by
  classical
  obtain ⟨θ,N0,hθ,hN0,hweak⟩ := weak_unbalanced_graph_obstruction hκ hκ1
  obtain ⟨γ,N1,hγ,hN1,hparameters⟩ := dense_graph_comparable_parameters hθ
  refine ⟨γ,max N0 N1,hγ,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro M hM hMS Q hQ1 hQS t I X Y e D G ht ht2 hI hX hY hXY hXbound hXsep hYsep hcYsep hc hdense hlabels
    hDcard hreg hgraph hGsize hIball hXsize
  let δ := (1/2:ℝ)^N
  let S := Real.exp (γ*(N:ℝ)*Real.log 2)
  let R := Real.exp (θ*(N:ℝ)*Real.log 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨hS,hSR,hprojcost,hdegreecost⟩ := hparameters N ((le_max_right _ _).trans hN)
  have hprojcost' : 67108864*S^13*Q^2 ≤ R := by
    have hQ2 : Q^2 ≤ S^2 := pow_le_pow_left₀ (zero_le_one.trans hQ1) hQS 2
    calc
      _ ≤ 67108864*S^13*S^2 := mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = 67108864*S^15 := by ring
      _ ≤ R := hprojcost
  have hex : ∀ i : ℝ, ∃ A B : Finset ℝ, i ∈ I →
      A ⊆ X ∧ B ⊆ Y ∧ R⁻¹*(X.card:ℝ) ≤ (A.card:ℝ) ∧
      R⁻¹*(Y.card:ℝ) ≤ (B.card:ℝ) ∧
      ((scalarCells δ (A+B.image (fun y => i*y))).card:ℝ) ≤ R*(X.card:ℝ) ∧
      ∀ x ∈ A, R⁻¹*(B.card:ℝ) ≤ ((B.filter fun y => e i x y).card:ℝ) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨A,hAX,B,hBY,hA,hB,hproj,hdegree⟩ := scalar_dilated_unbalanced_refinement
        hδ hS (hc i hi).1 X Y hX hY hXY hXsep (hcYsep i hi) (e i) (D i)
        (hdense i hi) (hlabels i hi) (hDcard i hi)
      refine ⟨A,B,fun _ => ⟨hAX,hBY,?_,?_,?_,?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right hdegreecost (Nat.cast_nonneg _)).trans hA
      · exact (mul_le_mul_of_nonneg_right hdegreecost (Nat.cast_nonneg _)).trans hB
      · exact hproj.trans (mul_le_mul_of_nonneg_right hprojcost' (Nat.cast_nonneg _))
      · intro x hx
        exact (mul_le_mul_of_nonneg_right hdegreecost (Nat.cast_nonneg _)).trans (hdegree x hx)
    · exact ⟨∅,∅,fun h => (hi h).elim⟩
  choose A B hAB using hex
  have hRreg : NormalizedFiniteBallBound δ t R G := by
    intro z r hr hr1
    have hh := mul_le_mul_of_nonneg_right hSR
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) t) (Nat.cast_nonneg G.card))
    exact (hreg z r hr hr1).trans (by nlinarith)
  have hRball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ R*r^(2*κ)*(I.card:ℝ) := by
    intro u r hr hr1
    have hh := mul_le_mul_of_nonneg_right hSR
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*κ)) (Nat.cast_nonneg I.card))
    exact (hIball u r hr hr1).trans (by nlinarith)
  apply hweak N ((le_max_left _ _).trans hN) M hM (hMS.trans hSR) Q hQ1 (hQS.trans hSR) t I X Y A B ht ht2 hI hX hY hXY
    hXbound hXsep hYsep
    (fun i hi => (hAB i hi).1) (fun i hi => (hAB i hi).2.1)
    (fun i hi => (hAB i hi).2.2.1) (fun i hi => (hAB i hi).2.2.2.1) hc
    (fun i hi => (hAB i hi).2.2.2.2.1) e G hRreg
    (fun i hi => (hAB i hi).2.2.2.2.2)
    (fun i hi x hx y hy he => hgraph i hi x ((hAB i hi).1 hx) y ((hAB i hi).2.1 hy) he)
    (hGsize.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSR
      (Nat.cast_nonneg X.card)) (Nat.cast_nonneg Y.card))) hRball hXsize
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.CoordinateGraphObstruction
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem coordinate_graph_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let S := Real.exp (γ*(N:ℝ)*Real.log 2)
      ∀ (M : ℕ), 1 ≤ M → (M:ℝ) ≤ S → ∀ Q : ℝ, 1 ≤ Q → Q ≤ S →
      ∀ (t : ℝ) (J : Finset ℝ) (c : ℝ → ℝ) (G : Finset (Space 2))
        (H : ℝ → Finset (Space 2)),
      let X := G.image (fun p => p 0)
      let Y := G.image (fun p => p 1)
      2*κ ≤ t → t ≤ 2 → J.Nonempty → G.Nonempty →
      (X.card:ℝ) ≤ Q*(Y.card:ℝ) → (∀ x ∈ X, |x| ≤ 1) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x-y|) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ |x-y|) →
      (∀ j ∈ J, ∀ x ∈ Y.image (fun y => c j*y),
        ∀ y ∈ Y.image (fun y => c j*y), x ≠ y → δ ≤ |x-y|) →
      (∀ j ∈ J, c j ≠ 0 ∧ |c j| ≤ M ∧ |(c j)⁻¹| ≤ M) →
      (∀ j ∈ J, H j ⊆ G) →
      (∀ j ∈ J, S⁻¹*(X.card:ℝ)*(Y.card:ℝ) ≤ ((H j).card:ℝ)) →
      (∀ j ∈ J, ((scalarCells δ ((H j).image (cartesianProjection (c j)))).card:ℝ) ≤ S*(X.card:ℝ)) →
      NormalizedFiniteBallBound δ t S G →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass (J.image c) u r ≤ S*r^(2*κ)*((J.image c).card:ℝ)) →
      Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 → False := by
  classical
  obtain ⟨γ,N0,hγ,hN0,hmain⟩ := dense_unbalanced_graph_obstruction hκ hκ1
  refine ⟨γ,N0,hγ,hN0,?_⟩
  intro N hN
  dsimp only
  intro M hM hMS Q hQ hQS t J c G H ht ht2 hJ hG hXY hXbound hXsep hYsep hcYsep
    hc hHG hdense hD hreg hball hlog
  let δ := (1/2:ℝ)^N
  let S := Real.exp (γ*(N:ℝ)*Real.log 2)
  let X := G.image (fun p => p 0)
  let Y := G.image (fun p => p 1)
  let g := Function.invFunOn c (J:Set ℝ)
  have hg : ∀ i ∈ J.image c, g i ∈ J ∧ c (g i) = i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Function.invFunOn_pos (f := c) (s := (J:Set ℝ)) ⟨j,hj,rfl⟩
  let e := fun i x y => rowPoint x y ∈ H (g i)
  let D := fun i => scalarCells δ ((H (g i)).image (cartesianProjection i))
  have hS : 1 ≤ S := Real.one_le_exp_iff.mpr (by positivity)
  have hcount : ∀ j ∈ J,
      (∑ x ∈ X, ((Y.filter fun y => rowPoint x y ∈ H j).card:ℝ)) = ((H j).card:ℝ) := by
    intro j hj
    apply coordinate_graph_count
    intro p hp
    have hpG := hHG j hj hp
    exact ⟨Finset.mem_image_of_mem _ hpG,Finset.mem_image_of_mem _ hpG⟩
  apply hmain N hN M hM hMS Q hQ hQS t (J.image c) X Y e D G ht ht2
    (hJ.image c) (hG.image _) (hG.image _) hXY hXbound hXsep hYsep
  · intro i hi
    have he := (hg i hi).2
    rw [← he]
    exact hcYsep _ (hg i hi).1
  · intro i hi
    have he := (hg i hi).2
    rw [← he]
    exact hc _ (hg i hi).1
  · intro i hi
    have hh := (hdense _ (hg i hi).1).trans_eq (hcount _ (hg i hi).1).symm
    simpa only [e] using hh
  · intro i hi x hx y hy he
    change ⌊(x+i*y)/δ⌋ ∈ scalarCells δ ((H (g i)).image (cartesianProjection i))
    apply Finset.mem_image.mpr
    refine ⟨x+i*y,?_,rfl⟩
    exact Finset.mem_image.mpr ⟨rowPoint x y,he,by
      simp only [cartesianProjection,rowPoint_zero,rowPoint_one]⟩
  · intro i hi
    simpa only [D,(hg i hi).2] using hD _ (hg i hi).1
  · exact hreg
  · intro i hi x hx y hy he
    exact hHG _ (hg i hi).1 he
  · have hcountG : (G.card:ℝ) ≤ (X.card:ℝ)*(Y.card:ℝ) := by
      exact_mod_cast coordinate_graph_card_le X Y G (fun p hp =>
        ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩)
    have hm := mul_le_mul_of_nonneg_right hS (mul_nonneg
      (Nat.cast_nonneg X.card) (Nat.cast_nonneg Y.card))
    nlinarith
  · exact hball
  · exact hlog
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RoundedProjectionGraph
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem roundedProjectionCoordinates_graph_count {δ σ a b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsmall : 4*σ < (δ/(4/|b-a|))/4)
    (U A : Finset (Space 2)) (hAU : A ⊆ U) (hsep : FiniteSeparatedAt δ U) :
    let f := roundedProjectionCoordinates σ a b
    let X := (U.image f).image (fun p => p 0)
    let Y := (U.image f).image (fun p => p 1)
    (∑ x ∈ X, ((Y.filter fun y => rowPoint x y ∈ A.image f).card:ℝ)) = (A.card:ℝ) := by
  classical
  dsimp only
  rw [coordinate_graph_count]
  · rw [Finset.card_image_of_injOn
      ((roundedProjectionCoordinates_injOn hδ hσ hab ha hb hsmall U hsep).mono hAU)]
  · intro p hp
    have hpU := Finset.image_subset_image hAU hp
    exact ⟨Finset.mem_image_of_mem _ hpU,Finset.mem_image_of_mem _ hpU⟩
 theorem roundedProjectionCoordinates_projection_cells {δ σ ρ a b y : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hρ : 0 < ρ) (hab : b ≠ a) (hy : y ≠ b)
    (G : Finset (Space 2)) (k M m : ℕ)
    (hk : (1+|(y-a)/(b-y)|)*σ ≤ (k:ℝ)*δ)
    (hM : |((b-a)/(b-y))/4| ≤ M) (hm : ρ ≤ (m:ℝ)*δ) :
    (scalarCells δ ((G.image (roundedProjectionCoordinates σ a b)).image
      (cartesianProjection ((y-a)/(b-y))))).card ≤
      (2*k+3)*(2*M+3)*(2*m+3)*(projectionCells ρ y G).card := by
  rw [roundedProjectionCoordinates_image]
  have hg := cartesianProjection_grid_cells hδ hσ ((y-a)/(b-y))
    (G.image (boundedProjectionCoordinates a b)) k hk
  rw [boundedProjectionCoordinates_projection_image hab hy] at hg
  have hd := scalar_dilation_cells hδ (G.image (lineParameterProjection y)) M hM
  have hr := scalar_cells_resolution hδ hρ m hm (G.image (lineParameterProjection y))
  have he : scalarCells ρ (G.image (lineParameterProjection y)) = projectionCells ρ y G := by
    simp only [scalarCells,projectionCells,Finset.image_image,Function.comp_def]
  rw [he] at hr
  calc
    _ ≤ (2*k+3)*(scalarCells δ ((G.image (lineParameterProjection y)).image
        (fun v => (((b-a)/(b-y))/4)*v))).card := hg
    _ ≤ (2*k+3)*((2*M+3)*(scalarCells δ (G.image (lineParameterProjection y))).card) :=
      Nat.mul_le_mul_left _ hd
    _ ≤ (2*k+3)*((2*M+3)*((2*m+3)*(projectionCells ρ y G).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring
 theorem coordinate_graph_factor_lower {X Y G N K : ℝ}
    (hN : 0 < N) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (hXN : X ≤ N) (hYN : Y ≤ N) (hG : G ≤ X*Y) (hlarge : N^2 ≤ K*G) :
    N ≤ K*X ∧ N ≤ K*Y := by
  have hKG := mul_le_mul_of_nonneg_left hG hK
  have h0 := mul_le_mul_of_nonneg_left hYN (mul_nonneg hK hX)
  have h1 := mul_le_mul_of_nonneg_left hXN (mul_nonneg hK hY)
  constructor
  · apply (mul_le_mul_iff_right₀ hN).1
    nlinarith
  · apply (mul_le_mul_iff_right₀ hN).1
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RoundedGraphCounts
section
namespace OAI
namespace Falconer
 theorem coordinate_graph_scaled_bounds {X Y G n F K : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hn : 0 < n) (hF : 0 < F) (hK : 0 ≤ K)
    (hXN : X ≤ F*n) (hYN : Y ≤ F*n) (hG : G ≤ X*Y) (hlarge : n^2 ≤ K*G) :
    X ≤ (K*F^2)*Y ∧ Y ≤ (K*F^2)*X ∧
      n ≤ K*F*X ∧ n ≤ K*F*Y ∧ X*Y ≤ (K*F^2)*G := by
  have hN : 0 < F*n := mul_pos hF hn
  have hK' : 0 ≤ K*F^2 := mul_nonneg hK (sq_nonneg F)
  have hlarge' : (F*n)^2 ≤ (K*F^2)*G := by
    have hh := mul_le_mul_of_nonneg_left hlarge (sq_nonneg F)
    nlinarith
  obtain ⟨hcX,hcY⟩ := coordinate_graph_comparable hX hY hK' hXN hYN hG hlarge'
  obtain ⟨hlX,hlY⟩ := coordinate_graph_factor_lower hN hX.le hY.le hK' hXN hYN hG hlarge'
  have hlX' : n ≤ K*F*X := by
    apply (mul_le_mul_iff_right₀ hF).1
    nlinarith [hlX]
  have hlY' : n ≤ K*F*Y := by
    apply (mul_le_mul_iff_right₀ hF).1
    nlinarith [hlY]
  have hp : X*Y ≤ (F*n)^2 := by
    have hh := mul_le_mul hXN hYN hY.le hN.le
    nlinarith
  exact ⟨hcX,hcY,hlX',hlY',hp.trans hlarge'⟩
 theorem roundedProjectionCoordinates_coordinate_upper {δ σ a b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (U : Finset (Space 2)) (m P : ℕ)
    (hm : δ ≤ (m:ℝ)*σ)
    (ha : (projectionCells δ a U).card ≤ P) (hb : (projectionCells δ b U).card ≤ P)
    (i : Fin 2) :
    (((U.image (roundedProjectionCoordinates σ a b)).image (fun p => p i)).card:ℝ) ≤
      (5*(2*(m:ℝ)+3))*(P:ℝ) := by
  have hh := roundedProjectionCoordinates_coordinate_card (a := a) (b := b) hσ hδ U m hm i
  have hp : (projectionCells δ (if i = 0 then a else b) U).card ≤ P := by
    split_ifs <;> assumption
  have hc := hh.trans (Nat.mul_le_mul_left (5*(2*m+3)) hp)
  exact_mod_cast hc
 theorem scalar_dilation_separated {δ σ M c : ℝ} (hM : 0 < M)
    (hscale : δ*M ≤ σ) (hc : c ≠ 0) (hcM : |c⁻¹| ≤ M)
    (Y : Finset ℝ) (hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → σ ≤ |x-y|) :
    ∀ x ∈ Y.image (fun y => c*y), ∀ y ∈ Y.image (fun y => c*y), x ≠ y → δ ≤ |x-y| := by
  intro x hx y hy hxy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have huv : u ≠ v := fun h => hxy (by rw [h])
  have hs := hsep u hu v hv huv
  have he : |u-v| = |c⁻¹| * |c*u-c*v| := by
    rw [← mul_sub,abs_mul,← mul_assoc,← abs_mul,inv_mul_cancel₀ hc,abs_one,one_mul]
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_right hcM (abs_nonneg (c*u-c*v))
  apply (mul_le_mul_iff_right₀ hM).1
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RoundedGraphData
section
namespace OAI
namespace Falconer
 theorem rounded_graph_size_bounds {δ σ a b L : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsmall : 4*σ < (δ/(4/|b-a|))/4)
    (U : Finset (Space 2)) (hU : U.Nonempty) (hsep : FiniteSeparatedAt δ U)
    (m P : ℕ) (hP : 0 < P) (hL : 0 ≤ L) (hm : δ ≤ (m:ℝ)*σ)
    (hpa : (projectionCells δ a U).card ≤ P) (hpb : (projectionCells δ b U).card ≤ P)
    (hlarge : (P:ℝ)^2 ≤ L*(U.card:ℝ)) :
    let G := U.image (roundedProjectionCoordinates σ a b)
    let X := G.image (fun p => p 0)
    let Y := G.image (fun p => p 1)
    let F : ℝ := 5*(2*(m:ℝ)+3)
    X.Nonempty ∧ Y.Nonempty ∧
      (X.card:ℝ) ≤ F*(P:ℝ) ∧ (Y.card:ℝ) ≤ F*(P:ℝ) ∧
      (X.card:ℝ) ≤ (L*F^2)*(Y.card:ℝ) ∧
      (P:ℝ) ≤ L*F*(X.card:ℝ) ∧
      (X.card:ℝ)*(Y.card:ℝ) ≤ (L*F^2)*(U.card:ℝ) := by
  classical
  dsimp only
  let G := U.image (roundedProjectionCoordinates σ a b)
  let X := G.image (fun p => p 0)
  let Y := G.image (fun p => p 1)
  let F : ℝ := 5*(2*(m:ℝ)+3)
  have hX : X.Nonempty := (hU.image _).image _
  have hY : Y.Nonempty := (hU.image _).image _
  have hx : (X.card:ℝ) ≤ F*(P:ℝ) :=
    roundedProjectionCoordinates_coordinate_upper hδ hσ U m P hm hpa hpb 0
  have hy : (Y.card:ℝ) ≤ F*(P:ℝ) :=
    roundedProjectionCoordinates_coordinate_upper hδ hσ U m P hm hpa hpb 1
  have hc : G.card = U.card := roundedProjectionCoordinates_card hδ hσ hab ha hb hsmall U hsep
  have hg : (U.card:ℝ) ≤ (X.card:ℝ)*(Y.card:ℝ) := by
    rw [← hc]
    exact_mod_cast coordinate_graph_card_le X Y G (fun p hp =>
      ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩)
  obtain ⟨hxy,_,hpx,_,hprod⟩ := coordinate_graph_scaled_bounds
    (Nat.cast_pos.mpr hX.card_pos) (Nat.cast_pos.mpr hY.card_pos)
    (Nat.cast_pos.mpr hP) (by dsimp [F]; positivity) hL hx hy hg hlarge
  exact ⟨hX,hY,hx,hy,hxy,hpx,hprod⟩
 theorem rounded_graph_density_bound {δ σ a b ρ Q : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsmall : 4*σ < (δ/(4/|b-a|))/4)
    (U A : Finset (Space 2)) (hAU : A ⊆ U) (hsep : FiniteSeparatedAt δ U)
    (hρ : 0 ≤ ρ) (hQ : 0 < Q) (hdense : ρ*(U.card:ℝ) ≤ (A.card:ℝ))
    (hprod :
      (((U.image (roundedProjectionCoordinates σ a b)).image (fun p => p 0)).card:ℝ)*
        (((U.image (roundedProjectionCoordinates σ a b)).image (fun p => p 1)).card:ℝ) ≤ Q*(U.card:ℝ)) :
    (ρ/Q)*(((U.image (roundedProjectionCoordinates σ a b)).image (fun p => p 0)).card:ℝ)*
      (((U.image (roundedProjectionCoordinates σ a b)).image (fun p => p 1)).card:ℝ) ≤
      ((A.image (roundedProjectionCoordinates σ a b)).card:ℝ) := by
  have hi := (roundedProjectionCoordinates_injOn hδ hσ hab ha hb hsmall U hsep).mono hAU
  rw [Finset.card_image_of_injOn hi]
  exact coordinate_graph_density hρ hQ hprod hdense
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RoundedPlanarObstruction
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem rounded_planar_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let α := (1/2:ℝ)^N
      let S := Real.exp (γ*(N:ℝ)*Real.log 2)
      ∀ (δ σ a b t K C L ρ : ℝ) (m q k M P : ℕ)
        (J : Finset ℝ) (U : Finset (Space 2)) (H : ℝ → Finset (Space 2)),
      let F : ℝ := 5*(2*(m:ℝ)+3)
      let Q := L*F^2
      let B : ℝ := (2*(k:ℝ)+3)*(2*(M:ℝ)+3)*(2*(q:ℝ)+3)
      0 < δ → 0 < σ → σ ≤ 1/2 → b ≠ a → |a| ≤ 1 → |b| ≤ 1 →
      4*σ < (δ/(4/|b-a|))/4 → 1 ≤ M → (M:ℝ) ≤ S → α*(M:ℝ) ≤ σ →
      δ ≤ (m:ℝ)*σ → δ ≤ (q:ℝ)*α → (1+(M:ℝ))*σ ≤ (k:ℝ)*α →
      1 ≤ C → (δ/(4/|b-a|))/4 ≤ C*α → 2*σ ≤ (C-1)*α →
      2*κ ≤ t → t ≤ 2 → 1 ≤ K → 0 ≤ L → 0 ≤ ρ →
      1 ≤ Q → Q ≤ S → S⁻¹ ≤ ρ/Q → B*L*F ≤ S →
      (K*(4/|b-a|)^t*4^t)*C^t ≤ S →
      0 < P → J.Nonempty → U.Nonempty →
      (∀ p ∈ U, ∀ i, |p i| ≤ 1) → FiniteSeparatedAt δ U →
      NormalizedFiniteBallBound δ t K U →
      (projectionCells δ a U).card ≤ P → (projectionCells δ b U).card ≤ P →
      (P:ℝ)^2 ≤ L*(U.card:ℝ) →
      (∀ j ∈ J, projectionRatio a b j ≠ 0 ∧ |projectionRatio a b j| ≤ M ∧ |(projectionRatio a b j)⁻¹| ≤ M) →
      (∀ j ∈ J, H j ⊆ U) → (∀ j ∈ J, ρ*(U.card:ℝ) ≤ ((H j).card:ℝ)) →
      (∀ j ∈ J, (projectionCells δ j (H j)).card ≤ P) →
      (∀ u r : ℝ, α ≤ r → r ≤ 1 → scalarBallMass (J.image (projectionRatio a b)) u r ≤
        S*r^(2*κ)*((J.image (projectionRatio a b)).card:ℝ)) →
      Real.log (F*(P:ℝ)) ≤ (1-κ)*(N:ℝ)*Real.log 2 → False := by
  classical
  obtain ⟨γ,N0,hγ,hN0,hmain⟩ := coordinate_graph_obstruction hκ hκ1
  refine ⟨γ,N0,hγ,hN0,?_⟩
  intro N hN
  dsimp only
  intro δ σ a b t K C L ρ m q k M P J U H hδ hσ hσ1 hab ha hb hsmall
    hM hMS hασ hm hq hk hC hscale herror ht ht2 hK hL hρ hQ hQS hdensity
    hprojectioncost hregularcost hP hJ hU hUbound hUsep hUreg hpa hpb hlarge hc hHU hHlarge hHp hball hlog
  let α := (1/2:ℝ)^N
  let S := Real.exp (γ*(N:ℝ)*Real.log 2)
  let f := roundedProjectionCoordinates σ a b
  let G := U.image f
  let X := G.image (fun p => p 0)
  let Y := G.image (fun p => p 1)
  let F : ℝ := 5*(2*(m:ℝ)+3)
  let Q := L*F^2
  let B : ℝ := (2*(k:ℝ)+3)*(2*(M:ℝ)+3)*(2*(q:ℝ)+3)
  have hα : 0 < α := by positivity
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hασ' : α ≤ σ := by nlinarith
  have hF : 0 < F := by dsimp [F]; positivity
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hX,hY,hXupper,_,hXY,hPX,hprod⟩ := rounded_graph_size_bounds
    hδ hσ hab ha hb hsmall U hU hUsep m P hP hL hm hpa hpb hlarge
  have hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → α ≤ |x-y| := by
    intro x hx y hy hne
    exact hασ'.trans (roundedProjectionCoordinates_coordinate_separated hσ U 0 x hx y hy hne)
  have hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → α ≤ |x-y| := by
    intro x hx y hy hne
    exact hασ'.trans (roundedProjectionCoordinates_coordinate_separated hσ U 1 x hx y hy hne)
  have hXd : ∀ x ∈ X, |x| ≤ 1 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact roundedProjectionCoordinates_bound hσ hσ1 ha hb z (hUbound z hz) 0
  have hGregular : NormalizedFiniteBallBound α t S G := by
    have hr := roundedProjectionCoordinates_regular hδ hσ hα hC hab ha hb hscale herror
      hsmall ht0 hK U hUsep hUreg
    intro z r hr0 hr1
    have hh := mul_le_mul_of_nonneg_right hregularcost
      (mul_nonneg (Real.rpow_nonneg (hα.le.trans hr0) t) (Nat.cast_nonneg G.card))
    exact (hr z r hr0 hr1).trans (by simpa only [mul_assoc,G,f,S] using hh)
  have hdense : ∀ j ∈ J, S⁻¹*(X.card:ℝ)*(Y.card:ℝ) ≤ ((H j).image f).card := by
    intro j hj
    have hh := rounded_graph_density_bound hδ hσ hab ha hb hsmall U (H j)
      (hHU j hj) hUsep hρ hQpos (hHlarge j hj) hprod
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdensity
      (Nat.cast_nonneg X.card)) (Nat.cast_nonneg Y.card)).trans hh
  have hproj : ∀ j ∈ J,
      ((scalarCells α (((H j).image f).image (cartesianProjection (projectionRatio a b j)))).card:ℝ) ≤ S*(X.card:ℝ) := by
    intro j hj
    have hnorm := projectionRatio_normalizing_bound (projectionRatio_ne_pole (hc j hj).1)
      hMR (hc j hj).2.1
    have hgrid : (1+|(j-a)/(b-j)|)*σ ≤ (k:ℝ)*α := by
      have hcb : 1+|(j-a)/(b-j)| ≤ 1+(M:ℝ) := by
        have hcc := (hc j hj).2.1
        change |(j-a)/(b-j)| ≤ (M:ℝ) at hcc
        linarith
      have hh := mul_le_mul_of_nonneg_right hcb hσ.le
      exact hh.trans hk
    have hn := (roundedProjectionCoordinates_projection_cells hα hσ hδ hab
      (projectionRatio_ne_pole (hc j hj).1) (H j) k M q hgrid hnorm hq).trans
      (Nat.mul_le_mul_left _ (hHp j hj))
    have hcP : ((scalarCells α (((H j).image f).image
        (cartesianProjection (projectionRatio a b j)))).card:ℝ) ≤ B*(P:ℝ) := by
      have hnR : ((scalarCells α (((H j).image (roundedProjectionCoordinates σ a b)).image
          (cartesianProjection ((j-a)/(b-j))))).card:ℝ) ≤
          (((2*k+3)*(2*M+3)*(2*q+3)*P:ℕ):ℝ) := by exact_mod_cast hn
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,B,f,projectionRatio] using hnR
    have hmP := mul_le_mul_of_nonneg_left hPX (show 0 ≤ B by dsimp [B]; positivity)
    have hcost := mul_le_mul_of_nonneg_right hprojectioncost (Nat.cast_nonneg X.card)
    apply hcP.trans
    calc
      _ ≤ B*(L*F*(X.card:ℝ)) := hmP
      _ = (B*L*F)*(X.card:ℝ) := by ring
      _ ≤ S*(X.card:ℝ) := hcost
  have hlogX : Real.log (X.card:ℝ) ≤ (1-κ)*(N:ℝ)*Real.log 2 :=
    (Real.log_le_log (Nat.cast_pos.mpr hX.card_pos) hXupper).trans hlog
  apply hmain N hN M hM hMS Q hQ hQS t J (projectionRatio a b) G (fun j => (H j).image f)
    ht ht2 hJ (hU.image f) hXY hXd hXsep hYsep
  · intro j hj
    exact scalar_dilation_separated (by positivity : (0:ℝ) < M) hασ
      (hc j hj).1 (hc j hj).2.2 Y
      (roundedProjectionCoordinates_coordinate_separated hσ U 1)
  · exact hc
  · intro j hj
    exact Finset.image_subset_image (hHU j hj)
  · exact hdense
  · exact hproj
  · exact hGregular
  · exact hball
  · exact hlogX
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionRatioRegularity
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem projectionRatio_ball_bound {δ α s K C A a b : ℝ}
    (hα : 0 < α) (hs : 0 ≤ s) (hK : 1 ≤ K) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hab : b ≠ a) (hb : |b| ≤ 1) (hscale : δ ≤ C*α) (hsep : 8/|b-a| ≤ C)
    (I J : Finset ℝ) (hJI : J ⊆ I) (hJavoid : ∀ y ∈ J, y ≠ b)
    (hIbound : ∀ y ∈ I, |y| ≤ 1) (hsize : (I.card:ℝ) ≤ A*(J.card:ℝ))
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ K*r^s*(I.card:ℝ)) :
    ∀ u r : ℝ, α ≤ r → scalarBallMass (J.image (projectionRatio a b)) u r ≤
      (A*K*C^s)*r^s*((J.image (projectionRatio a b)).card:ℝ) := by
  classical
  let f := projectionRatio a b
  have hinj : Set.InjOn f (J:Set ℝ) := (projectionRatio_injOn hab).mono hJavoid
  have hcard : (J.image f).card = J.card := Finset.card_image_of_injOn hinj
  intro u r hr
  have hr0 : 0 < r := hα.trans_le hr
  let F := (J.image f).filter fun v => |v-u| ≤ r
  by_cases hF : F.Nonempty
  · obtain ⟨v,hv⟩ := hF
    obtain ⟨hv,hvu⟩ := Finset.mem_filter.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have hsub : F ⊆ (I.filter fun z => |z-y| ≤ C*r).image f := by
      intro w hw
      obtain ⟨hw,hwu⟩ := Finset.mem_filter.mp hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hJI hz,?_⟩,rfl⟩
      have hd : |f z-f y| ≤ 2*r := by
        have hh := abs_sub_le (f z) u (f y)
        rw [abs_sub_comm u (f y)] at hh
        linarith
      have hi := projectionRatio_inverse_bound hab (hJavoid z hz) (hJavoid y hy)
        hb (hIbound z (hJI hz)) (hIbound y (hJI hy))
      have hL : 0 ≤ 4/|b-a| := by positivity
      have hm := mul_le_mul_of_nonneg_left hd hL
      have hCr := mul_le_mul_of_nonneg_right hsep hr0.le
      change |z-y| ≤ C*r
      change |z-y| ≤ (4/|b-a|)*|f z-f y| at hi
      calc
        _ ≤ (4/|b-a|)*(2*r) := hi.trans hm
        _ = (8/|b-a|)*r := by ring
        _ ≤ C*r := hCr
    have hc : (F.card:ℝ) ≤ scalarBallMass I y (C*r) := by
      change (F.card:ℝ) ≤ ((I.filter fun z => |z-y| ≤ C*r).card:ℝ)
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hdr : δ ≤ C*r := hscale.trans (mul_le_mul_of_nonneg_left hr hC)
    have hbound := scalar_ball_bound_all_radii hK hs I hball y (C*r) hdr
    have hm := mul_le_mul_of_nonneg_left hsize (show 0 ≤ K*(C*r)^s by positivity)
    rw [Real.mul_rpow hC hr0.le] at hbound hm
    change (F.card:ℝ) ≤ _
    rw [hcard]
    calc
      _ ≤ scalarBallMass I y (C*r) := hc
      _ ≤ K*(C^s*r^s)*(I.card:ℝ) := hbound
      _ ≤ K*(C^s*r^s)*(A*(J.card:ℝ)) := hm
      _ = _ := by ring
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card:ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PlanarGraphBudgetApplication
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem planar_graph_budget_application {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ γ : ℝ, ∃ N0 : ℕ, 0 < γ ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let α := (1/2:ℝ)^N
      let S := Real.exp (γ*(N:ℝ)*Real.log 2)
      ∀ (δ W ρ a b t : ℝ) (M P : ℕ)
        (I J : Finset ℝ) (U : Finset (Space 2)) (H : ℝ → Finset (Space 2)),
      0 < δ → δ ≤ 1 → 1 ≤ W → 0 < ρ → ρ⁻¹ ≤ W → 1 ≤ M →
      α = δ/(64*(M:ℝ)^2) → 4000000*W^5*(M:ℝ)^6 ≤ S →
      b ≠ a → |a| ≤ 1 → |b| ≤ 1 → 4/(M:ℝ) ≤ |b-a| →
      2*κ ≤ t → t ≤ 2 → 0 < P → J.Nonempty → U.Nonempty →
      (∀ p ∈ U, ∀ i, |p i| ≤ 1) → FiniteSeparatedAt δ U →
      NormalizedFiniteBallBound δ t W U →
      (projectionCells δ a U).card ≤ P → (projectionCells δ b U).card ≤ P →
      (P:ℝ)^2 ≤ W*(U.card:ℝ) →
      J ⊆ I → (I.card:ℝ) ≤ W*(J.card:ℝ) → (∀ i ∈ I, |i| ≤ 1) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ W*r^(2*κ)*(I.card:ℝ)) →
      (∀ j ∈ J, 4/(M:ℝ) ≤ |j-a| ∧ 4/(M:ℝ) ≤ |j-b|) →
      (∀ j ∈ J, H j ⊆ U) → (∀ j ∈ J, ρ*(U.card:ℝ) ≤ ((H j).card:ℝ)) →
      (∀ j ∈ J, (projectionCells δ j (H j)).card ≤ P) →
      Real.log (655*(M:ℝ)*(P:ℝ)) ≤ (1-κ)*(N:ℝ)*Real.log 2 → False := by
  classical
  obtain ⟨γ,N0,hγ,hN0,hmain⟩ := rounded_planar_obstruction hκ hκ1
  refine ⟨γ,N0,hγ,hN0,?_⟩
  intro N hN
  dsimp only
  intro δ W ρ a b t M P I J U H hδ hδ1 hW hρ hρW hM hcompat hbudget
    hab ha hb hgap ht ht2 hP hJ hU hUbound hUsep hUreg hpa hpb hlarge
    hJI hIJ hIbound hIball hJsep hHU hHsize hHproj hlog
  let α := (1/2:ℝ)^N
  let S := Real.exp (γ*(N:ℝ)*Real.log 2)
  let MR : ℝ := M
  let σ := δ/(64*MR)
  let C := 128*MR^2
  let m : ℕ := 64*M
  let q : ℕ := 64*M^2
  let k : ℕ := 2*M^2
  let F : ℝ := 5*(2*(m:ℝ)+3)
  let Q := W*F^2
  let B : ℝ := (2*(k:ℝ)+3)*(2*MR+3)*(2*(q:ℝ)+3)
  have hMR : 1 ≤ MR := by
    change (1:ℝ) ≤ (M:ℝ)
    exact_mod_cast hM
  have hMRpos : 0 < MR := lt_of_lt_of_le zero_lt_one hMR
  have hα : 0 < α := by positivity
  have hS : 0 < S := Real.exp_pos _
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hmR : (m:ℝ) = 64*MR := by dsimp [m,MR]; push_cast; rfl
  have hqR : (q:ℝ) = 64*MR^2 := by dsimp [q,MR]; push_cast; rfl
  have hkR : (k:ℝ) = 2*MR^2 := by dsimp [k,MR]; push_cast; rfl
  have hFform : F = 5*(2*(64*MR)+3) := by dsimp [F]; rw [hmR]
  have hBform : B = (2*(2*MR^2)+3)*(2*MR+3)*(2*(64*MR^2)+3) := by
    dsimp [B]; rw [hkR,hqR]
  obtain ⟨hσ,hσ1,_,hs,hδσ,hδα,hC,hsmall,hscale,herror⟩ :=
    planar_grid_scale_bounds hδ hδ1 hMR hab ha hb hgap
  rw [← hcompat] at hs hδα hscale herror
  change σ = MR*α at hs
  have hFpos : 0 < F := by dsimp [F]; positivity
  have hF1 : 1 ≤ F := by
    dsimp [F]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have hQ1 : 1 ≤ Q := by
    have hF2 : 1 ≤ F^2 := by nlinarith only [hF1]
    dsimp [Q]
    nlinarith only [hW,hF2]
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hbasepos : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hbase2 : |b-a| ≤ 2 := (abs_sub b a).trans (by linarith only [ha,hb])
  have hbase1 : 1 ≤ 4/|b-a| := (le_div_iff₀ hbasepos).2 (by linarith only [hbase2])
  have hbaseM : 4/|b-a| ≤ MR := by
    apply (div_le_iff₀ hbasepos).2
    have hh := (div_le_iff₀ hMRpos).1 hgap
    simpa only [mul_comm] using hh
  obtain ⟨hFbound,hQbound,hBbound,hRbound⟩ := planar_grid_polynomial_costs
    hMR hW0 hW0 hbase1 hbaseM (by linarith only [ht,hκ] : 0 ≤ t) ht2
  rw [← hFform] at hFbound hQbound hBbound
  rw [← hBform] at hBbound
  obtain ⟨hMb,hQb,hBb,hRb,hDb,hρb⟩ := planar_common_budget hW hMR
  have hMS : MR ≤ S := hMb.trans hbudget
  have hQS : Q ≤ S := hQbound.trans (hQb.trans hbudget)
  have hBC : B*W*F ≤ S := hBbound.trans (hBb.trans hbudget)
  have hRC : (W*(4/|b-a|)^t*4^t)*C^t ≤ S := hRbound.trans (hRb.trans hbudget)
  have hQρ : Q/ρ ≤ S := by
    have hh := mul_le_mul hQbound hρW (inv_nonneg.mpr hρ.le) (by positivity)
    have he : (429025*W*MR^2)*W = 429025*W^2*MR^2 := by ring
    rw [he] at hh
    have hstep : Q/ρ ≤ 429025*W^2*MR^2 := by simpa only [div_eq_mul_inv] using hh
    exact hstep.trans (hρb.trans hbudget)
  have hden : S⁻¹ ≤ ρ/Q := by
    apply (le_div_iff₀ hQpos).2
    have hh : Q ≤ S*ρ := (div_le_iff₀ hρ).1 hQρ
    have hi := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hS.le)
    have he : S⁻¹*(S*ρ) = ρ := by field_simp
    rw [he] at hi
    simpa only [mul_comm] using hi
  have hc : ∀ j ∈ J, projectionRatio a b j ≠ 0 ∧ |projectionRatio a b j| ≤ MR ∧
      |(projectionRatio a b j)⁻¹| ≤ MR := by
    intro j hj
    have hr : 0 < 4/MR := by positivity
    have hby : 4/MR ≤ |b-j| := by simpa only [abs_sub_comm] using (hJsep j hj).2
    obtain ⟨h0,h1,h2⟩ := planar_projection_ratio_bound hr ha hb (hIbound j (hJI hj))
      (hJsep j hj).1 hby
    have hh : 2/(4/MR) ≤ MR := by
      have he : 2/(4/MR) = MR/2 := by field_simp; norm_num
      rw [he]
      linarith only [hMR]
    exact ⟨h0,h1.trans hh,h2.trans hh⟩
  have hdirscale : δ ≤ (64*MR^2)*α := hδα.le
  have hdirsep : 8/|b-a| ≤ 64*MR^2 := by
    have he : 8/|b-a| = 2*(4/|b-a|) := by ring
    rw [he]
    nlinarith only [hbaseM,hMR]
  have hdircost : (W*W)*(64*MR^2)^(2*κ) ≤ S := by
    have hd := planar_direction_polynomial_cost hMR hW0 hW0 (by linarith only [hκ1] : 2*κ ≤ 2)
    calc
      _ ≤ 4096*W*W*MR^4 := hd
      _ = 4096*W^2*MR^4 := by ring
      _ ≤ _ := hDb.trans hbudget
  have hball : ∀ u r : ℝ, α ≤ r → r ≤ 1 →
      scalarBallMass (J.image (projectionRatio a b)) u r ≤ S*r^(2*κ)*((J.image (projectionRatio a b)).card:ℝ) := by
    intro u r hr _
    have hh := projectionRatio_ball_bound hα (by linarith only [hκ] : 0 ≤ 2*κ) hW
      (by positivity : 0 ≤ 64*MR^2) hW0 hab hb hdirscale hdirsep I J hJI
      (fun j hj => projectionRatio_ne_pole (hc j hj).1) hIbound hIJ hIball u r hr
    have hm := mul_le_mul_of_nonneg_right hdircost
      (mul_nonneg (Real.rpow_nonneg (hα.le.trans hr) (2*κ))
        (Nat.cast_nonneg (α := ℝ) (J.image (projectionRatio a b)).card))
    exact hh.trans (by simpa only [mul_assoc] using hm)
  have hlogF : Real.log (F*(P:ℝ)) ≤ (1-κ)*(N:ℝ)*Real.log 2 := by
    have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
    have hh := Real.log_le_log (mul_pos hFpos hp) (mul_le_mul_of_nonneg_right hFbound hp.le)
    exact hh.trans hlog
  apply hmain N hN δ σ a b t W C W ρ m q k M P J U H hδ hσ hσ1 hab ha hb hsmall hM hMS
  · change α*MR ≤ σ
    rw [hs,mul_comm]
  · rw [hmR]
    exact hδσ.le
  · rw [hqR]
    exact hδα.le
  · change (1+MR)*σ ≤ (k:ℝ)*α
    rw [hs,hkR]
    have hh : (1+MR)*MR ≤ 2*MR^2 := by nlinarith only [hMR]
    have hm := mul_le_mul_of_nonneg_right hh hα.le
    nlinarith only [hm]
  · exact hC
  · exact hscale
  · exact herror
  · exact ht
  · exact ht2
  · exact hW
  · exact hW0
  · exact hρ.le
  · exact hQ1
  · exact hQS
  · exact hden
  · exact hBC
  · exact hRC
  · exact hP
  · exact hJ
  · exact hU
  · exact hUbound
  · exact hUsep
  · exact hUreg
  · exact hpa
  · exact hpb
  · exact hlarge
  · exact hc
  · exact hHU
  · exact hHsize
  · exact hHproj
  · exact hball
  · exact hlogF
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RegularSmallProjections
section
namespace OAI
namespace Falconer
private theorem base_radius_identity (l : ℕ) :
    4/(2:ℝ)^(l+2) = (1/2:ℝ)^l := by
  rw [pow_add]
  norm_num
  rw [div_pow,one_pow]
  field_simp
 theorem regular_small_projection_obstruction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ n0 : ℕ, 0 < ε ∧ 0 < n0 ∧ ∀ n : ℕ, n0 ≤ n →
      let δ := (1/2:ℝ)^n
      let W := Real.exp (ε*(n:ℝ)*Real.log 2)
      ∀ (t : ℝ) (I : Finset ℝ) (U : Finset (Space 2))
        (A : ℝ → Finset (Space 2)) (P : ℕ),
      2*κ ≤ t → t ≤ 2 → I.Nonempty → U.Nonempty → 0 < P →
      (∀ i ∈ I, |i| ≤ 1) → (∀ p ∈ U, ∀ i, |p i| ≤ 1) →
      FiniteSeparatedAt δ U → NormalizedFiniteBallBound δ t W U →
      (P:ℝ)^2 ≤ W*(U.card:ℝ) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ W*r^(2*κ)*(I.card:ℝ)) →
      (∀ i ∈ I, A i ⊆ U ∧ W⁻¹*(U.card:ℝ) ≤ ((A i).card:ℝ) ∧
        (projectionCells δ i (A i)).card ≤ P) →
      Real.log (P:ℝ) ≤ (1-4*κ)*(n:ℝ)*Real.log 2 → False := by
  obtain ⟨γ,Nmin,hγ,_,hmain⟩ := planar_graph_budget_application hκ hκ1
  obtain ⟨ε,n0,hε,hn0,hparameters⟩ := planar_weak_parameters hγ hκ hκ1 Nmin
  refine ⟨ε,n0,hε,hn0,?_⟩
  intro n hn
  dsimp only
  intro t I U A P ht ht2 hI hU hP hIbound hUbound hUsep hUreg hlarge hIball hA hPlog
  let δ := (1/2:ℝ)^n
  let W := Real.exp (ε*(n:ℝ)*Real.log 2)
  let ρ := W⁻¹
  let Z := 64*W^6
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨l,_,hN,hW,_,hr,hr1,hδr,hselect,hbudget,hlog⟩ := hparameters n hn
  let r := (1/2:ℝ)^l
  let M : ℕ := 2^(l+2)
  let N := n+2*l+10
  obtain ⟨hρ,hρ1,hZ,hWZ,hKZ,hAZ,hρnew,hρnewZ⟩ := common_projection_losses hW
  have hballSelect : ∀ z : ℝ, scalarBallMass I z r ≤ (ρ^6/128)*(I.card:ℝ) := by
    intro z
    have hh := mul_le_mul_of_nonneg_right hselect (Nat.cast_nonneg I.card)
    exact (hIball z r hδr hr1).trans (by simpa only [mul_assoc,r,ρ,W] using hh)
  obtain ⟨a,ha,b,hb,hab,hba,J,hJI,hJ,hJsize,hV,hVU,hUV,hVreg,hpa,hpb,htriple⟩ :=
    common_projection_configuration hδ.le (zero_le_one.trans hW) hρ hρ1 hr I U A hI hU
      (fun i hi => (hA i hi).1) (fun i hi => (hA i hi).2.1) hballSelect hUreg P
      (fun i hi => (hA i hi).2.2)
  let V := A a ∩ A b
  have hVregular : NormalizedFiniteBallBound δ t Z V := by
    intro z s hs hs1
    have hh := mul_le_mul_of_nonneg_right hKZ
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hs) t) (Nat.cast_nonneg V.card))
    exact (hVreg z s hs hs1).trans (by simpa only [mul_assoc,V,Z,ρ,W] using hh)
  have hVlarge : (P:ℝ)^2 ≤ Z*(V.card:ℝ) := by
    calc
      _ ≤ W*(U.card:ℝ) := hlarge
      _ ≤ W*((8/ρ^4)*(V.card:ℝ)) := mul_le_mul_of_nonneg_left hUV (zero_le_one.trans hW)
      _ = (W*(8/ρ^4))*(V.card:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKZ (Nat.cast_nonneg V.card)
  have hIJ : (I.card:ℝ) ≤ Z*(J.card:ℝ) := by
    have hh := common_projection_direction_count hρ I J hJsize
    rwa [hAZ] at hh
  have hIballZ : ∀ u s : ℝ, δ ≤ s → s ≤ 1 → scalarBallMass I u s ≤ Z*s^(2*κ)*(I.card:ℝ) := by
    intro u s hs hs1
    have hh := mul_le_mul_of_nonneg_right hWZ
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hs) (2*κ)) (Nat.cast_nonneg I.card))
    exact (hIball u s hs hs1).trans (by simpa only [mul_assoc,Z,W] using hh)
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hMr : 4/(M:ℝ) = r := by
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat,r] using base_radius_identity l
  have hcompat : (1/2:ℝ)^N = δ/(64*(M:ℝ)^2) := by
    simpa only [N,δ,M,Nat.cast_pow,Nat.cast_ofNat] using (planar_analysis_dyadic n l).symm
  have hbudget' : 4000000*Z^5*(M:ℝ)^6 ≤ Real.exp (γ*(N:ℝ)*Real.log 2) := by
    simpa only [Z,M,N,Nat.cast_pow,Nat.cast_ofNat] using hbudget
  have hlog' : Real.log (655*(M:ℝ)*(P:ℝ)) ≤ (1-κ)*(N:ℝ)*Real.log 2 := by
    simpa only [M,N,Nat.cast_pow,Nat.cast_ofNat] using hlog (P:ℝ) (Nat.cast_pos.mpr hP) hPlog
  apply hmain N hN δ Z (ρ^4/8) a b t M P I J V (fun j => V ∩ A j)
    hδ hδ1 hZ hρnew hρnewZ hM hcompat hbudget' hba (hIbound a ha) (hIbound b hb)
  · rw [hMr]
    exact hab.le
  · exact ht
  · exact ht2
  · exact hP
  · exact hJ
  · exact hV
  · intro p hp i
    exact hUbound p (hVU hp) i
  · exact finiteSeparatedAt_subset hVU hUsep
  · exact hVregular
  · exact hpa
  · exact hpb
  · exact hVlarge
  · exact hJI
  · exact hIJ
  · exact hIbound
  · exact hIballZ
  · intro j hj
    rw [hMr]
    exact ⟨(htriple j hj).1.le,(htriple j hj).2.1.le⟩
  · intro j hj
    exact Finset.inter_subset_left
  · intro j hj
    exact (htriple j hj).2.2.1
  · intro j hj
    exact (htriple j hj).2.2.2
  · exact hlog'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RowTubeBalls
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem row_tube_parameter_near {δ r y : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (hy : |y| ≤ 1) {x l z : Space 2} (hx : x 0 = y)
    (hl : |l 0| ≤ 1) (hi : TubeIncident δ x l) (hlz : dist l z ≤ r) :
    dist x (rowPoint y (lineParameterProjection y z)) ≤ 4*r := by
  rw [row_dist_projection hx]
  have hp := tube_projection_near hδ hl hi
  rw [hx] at hp
  calc
    _ ≤ |x 1-lineParameterProjection y l|+
        |lineParameterProjection y l-lineParameterProjection y z| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [lineParameterProjection_dist hy l z]
theorem row_tube_ball_count {δ y s KP KT M r : ℝ} (hδ : 0 < δ)
    (hδr : δ ≤ r) (hr : 4*r ≤ 1) (hy : |y| ≤ 1) (hKT : 0 ≤ KT) (hM0 : 0 ≤ M)
    {P : Finset (Space 2)} (hrow : ∀ x ∈ P, x 0 = y)
    (hP : NormalizedFiniteBallBound δ s KP P) (T : Space 2 → Finset (Space 2))
    (hchart : ∀ x ∈ P, InBoundedLineChart (T x))
    (hT : ∀ x ∈ P, NormalizedFiniteBallBound δ s KT (T x))
    (hM : ∀ x ∈ P, ((T x).card : ℝ) ≤ M)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, TubeIncident δ x l) (z : Space 2) :
    (((P.biUnion T).filter fun l => dist l z ≤ r).card : ℝ) ≤
      (KP*(4*r)^s*(P.card : ℝ))*(KT*r^s*M) := by
  classical
  let S := P.filter fun x => dist x (rowPoint y (lineParameterProjection y z)) ≤ 4*r
  let U := fun x => (T x).filter fun l => dist l z ≤ r
  have hsub : (P.biUnion T).filter (fun l => dist l z ≤ r) ⊆ S.biUnion U := by
    intro l hl
    obtain ⟨hlP,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨x,hx,hxl⟩ := Finset.mem_biUnion.mp hlP
    refine Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,
      Finset.mem_filter.mpr ⟨hxl,hlr⟩⟩
    exact row_tube_parameter_near hδ.le hδr hy (hrow x hx)
      (hchart x hx l hxl).1 (hinc x hx l hxl) hlr
  have hr0 : 0 < r := hδ.trans_le hδr
  have hc : (S.card : ℝ) ≤ KP*(4*r)^s*(P.card : ℝ) :=
    hP _ (4*r) (by linarith) hr
  calc
    _ ≤ ((S.biUnion U).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ x ∈ S, ((U x).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, KT*r^s*M := by
      apply Finset.sum_le_sum
      intro x hx
      have hxP := (Finset.mem_filter.mp hx).1
      exact (hT x hxP z r hδr (by linarith)).trans
        (mul_le_mul_of_nonneg_left (hM x hxP)
          (mul_nonneg hKT (Real.rpow_nonneg hr0.le _)))
    _ = (S.card : ℝ)*(KT*r^s*M) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg
      (mul_nonneg hKT (Real.rpow_nonneg hr0.le _)) hM0)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RowRegularity
section
namespace OAI
namespace Falconer
open scoped Classical
theorem row_tube_union_regular {δ y s KP KT m M : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hy : |y| ≤ 1) (hKP : 0 ≤ KP) (hKT : 0 ≤ KT)
    (hm : 0 < m) (hM : 0 ≤ M)
    {P : Finset (Space 2)} (hsep : FiniteSeparatedAt δ P)
    (hrow : ∀ x ∈ P, x 0 = y) (hP : NormalizedFiniteBallBound δ s KP P)
    (T : Space 2 → Finset (Space 2))
    (hchart : ∀ x ∈ P, InBoundedLineChart (T x))
    (hT : ∀ x ∈ P, NormalizedFiniteBallBound δ s KT (T x))
    (hsize : ∀ x ∈ P, m ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ M)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, TubeIncident δ x l) :
    NormalizedFiniteBallBound δ (2*s)
      ((4 : ℝ)^(2*s)+25*KP*KT*(M/m)*(4 : ℝ)^s) (P.biUnion T) := by
  classical
  let U := P.biUnion T
  have hmass : (P.card : ℝ)*m ≤ 25*(U.card : ℝ) := by
    calc
      _ = ∑ _x ∈ P, m := by simp
      _ ≤ ∑ x ∈ P, ((T x).card : ℝ) := Finset.sum_le_sum fun x hx => (hsize x hx).1
      _ ≤ _ := row_tube_union_count hδ hsep hrow T hchart hinc
  have hratio : (P.card : ℝ)*M ≤ (25*(M/m))*(U.card : ℝ) := by
    have hb := mul_le_mul_of_nonneg_right hmass (div_nonneg hM hm.le)
    have he : ((P.card : ℝ)*m)*(M/m) = (P.card : ℝ)*M := by field_simp
    rw [he] at hb
    exact hb.trans_eq (by ring)
  let D := 25*KP*KT*(M/m)*(4 : ℝ)^s
  have hD : 0 ≤ D := by dsimp [D]; positivity
  intro z r hδr hr1
  have hr0 : 0 < r := hδ.trans_le hδr
  have hrpow : 0 ≤ r^(2*s) := Real.rpow_nonneg hr0.le _
  by_cases hsmall : 4*r ≤ 1
  · have hb := row_tube_ball_count hδ hδr hsmall hy hKT hM hrow hP T hchart hT
      (fun x hx => (hsize x hx).2) hinc z
    have he : (KP*(4*r)^s*(P.card : ℝ))*(KT*r^s*M) =
        (KP*KT*(4 : ℝ)^s*r^(2*s))*((P.card : ℝ)*M) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr0.le]
      have hp : r^(2*s) = r^s*r^s := by rw [two_mul,Real.rpow_add hr0]
      rw [hp]
      ring
    rw [he] at hb
    have hb' := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ KP*KT*(4 : ℝ)^s*r^(2*s) by positivity)
    have he' : (KP*KT*(4 : ℝ)^s*r^(2*s))*((25*(M/m))*(U.card : ℝ)) =
        D*r^(2*s)*(U.card : ℝ) := by dsimp [D]; ring
    rw [he'] at hb'
    exact (hb.trans hb').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hrpow)
      (Nat.cast_nonneg _))
  · have hlarge : 1 ≤ 4*r := le_of_lt (lt_of_not_ge hsmall)
    have hp : 1 ≤ (4*r)^(2*s) := Real.one_le_rpow hlarge (by positivity)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr0.le] at hp
    have hp' : 1 ≤ ((4 : ℝ)^(2*s)+D)*r^(2*s) :=
      hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hrpow)
    calc
      _ ≤ (U.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ _ := by simpa only [D,U,one_mul,mul_assoc] using
        mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg U.card)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PopularRegularity
section
namespace OAI
namespace Falconer
theorem familyDegree_restrict_sum {α β : Type*} [DecidableEq β]
    (J : Finset α) (A : α → Finset β) (S : Finset β) :
    (∑ x ∈ S, familyDegree J A x) = ∑ j ∈ J, ((S ∩ A j).card : ℝ) := by
  have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := J) (t := S) (fun j x => x ∈ A j)
  have he : (∑ j ∈ J, (S ∩ A j).card) =
      ∑ x ∈ S, (J.filter fun j => x ∈ A j).card := by
    simpa only [Finset.bipartiteAbove,Finset.bipartiteBelow,Finset.filter_mem_eq_inter] using hd
  unfold familyDegree
  exact_mod_cast he.symm
theorem popular_family_regular {α : Type*} (J : Finset α) (hJ : J.Nonempty)
    (A : α → Finset (Space 2)) {δ s K θ C : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hA : ∀ j ∈ J, NormalizedFiniteBallBound δ s K (A j))
    (G : Finset (Space 2)) (hsize : ((J.biUnion A).card : ℝ) ≤ C*(G.card : ℝ))
    (hdegree : ∀ x ∈ G, θ*(J.card : ℝ) ≤ familyDegree J A x) :
    NormalizedFiniteBallBound δ s (K*C/θ) G := by
  have hJpos : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  intro z r hdr hr1
  let H := G.filter fun x => dist x z ≤ r
  have hr0 : 0 ≤ r := hδ.trans hdr
  have hb : θ*(J.card : ℝ)*(H.card : ℝ) ≤
      (J.card : ℝ)*(K*r^s*((J.biUnion A).card : ℝ)) := by
    calc
      _ = ∑ _x ∈ H, θ*(J.card : ℝ) := by simp; ring
      _ ≤ ∑ x ∈ H, familyDegree J A x :=
        Finset.sum_le_sum fun x hx => hdegree x (Finset.mem_filter.mp hx).1
      _ = ∑ j ∈ J, ((H ∩ A j).card : ℝ) := familyDegree_restrict_sum J A H
      _ ≤ ∑ j ∈ J, K*r^s*((J.biUnion A).card : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hsub : H ∩ A j ⊆ (A j).filter (fun x => dist x z ≤ r) := by
          intro x hx
          obtain ⟨hxH,hxA⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_filter.mpr ⟨hxA,(Finset.mem_filter.mp hxH).2⟩
        calc
          _ ≤ (((A j).filter fun x => dist x z ≤ r).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ ≤ K*r^s*((A j).card : ℝ) := hA j hj z r hdr hr1
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_biUnion_of_mem A hj)))
            (mul_nonneg hK (Real.rpow_nonneg hr0 _))
      _ = _ := by simp
  have hb' : θ*(H.card : ℝ) ≤ K*r^s*((J.biUnion A).card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hJpos).1
    exact (le_of_eq (by ring)).trans (hb.trans_eq (by ring))
  have hc : θ*(H.card : ℝ) ≤ K*C*r^s*(G.card : ℝ) := by
    calc
      _ ≤ K*r^s*((J.biUnion A).card : ℝ) := hb'
      _ ≤ K*r^s*(C*(G.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsize (mul_nonneg hK (Real.rpow_nonneg hr0 _))
      _ = _ := by ring
  have hd : (H.card : ℝ) ≤ (K*C*r^s*(G.card : ℝ))/θ :=
    (le_div_iff₀ hθ).2 (by simpa only [mul_comm] using hc)
  exact hd.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CommonRegularFamily
section
namespace OAI
namespace Falconer
theorem common_regular_family {α : Type*} (J : Finset α) (hJ : J.Nonempty)
    (A : α → Finset (Space 2)) {δ s K m R : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hm : 0 < m) (hR : 0 < R)
    (hsize : ∀ j ∈ J, m ≤ ((A j).card : ℝ))
    (hunion : ((J.biUnion A).card : ℝ) ≤ R*m)
    (hA : ∀ j ∈ J, NormalizedFiniteBallBound δ s K (A j)) :
    ∃ G ⊆ J.biUnion A, m/2 ≤ (G.card : ℝ) ∧
      NormalizedFiniteBallBound δ s (4*R^2*K) G ∧
      m*(J.card : ℝ)/2 ≤ ∑ x ∈ G, familyDegree J A x := by
  obtain ⟨G,hGU,hGcard,hGmass,hdegree⟩ := family_popular_selection J A hJ hm hsize
  have hGpos : 0 < (G.card : ℝ) := (half_pos hm).trans_le hGcard
  have hUpos : 0 < ((J.biUnion A).card : ℝ) :=
    hGpos.trans_le (Nat.cast_le.mpr (Finset.card_le_card hGU))
  have hc : ((J.biUnion A).card : ℝ) ≤ (2*R)*(G.card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hGcard hR.le]
  have hd (x : Space 2) (hx : x ∈ G) :
      (1/(2*R))*(J.card : ℝ) ≤ familyDegree J A x := by
    have hr : 1/(2*R) ≤ m/(2*((J.biUnion A).card : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2*R) (by positivity : 0 < 2*((J.biUnion A).card : ℝ))).2
      nlinarith
    have hh := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg J.card)
    have he : m/(2*((J.biUnion A).card : ℝ))*(J.card : ℝ) =
        m*(J.card : ℝ)/(2*((J.biUnion A).card : ℝ)) := by ring
    rw [he] at hh
    exact hh.trans (hdegree x hx)
  have hreg := popular_family_regular J hJ A hδ hK (by positivity : 0 < 1/(2*R)) hA G hc hd
  have he : K*(2*R)/(1/(2*R)) = 4*R^2*K := by field_simp; ring
  rw [he] at hreg
  exact ⟨G,hGU,hGcard,hreg,hGmass⟩
theorem popular_family_rows {α : Type*} (J : Finset α) (A : α → Finset (Space 2))
    (G : Finset (Space 2)) (hG : G ⊆ J.biUnion A) {m R : ℝ} (hm : 0 < m) (_hR : 0 ≤ R)
    (hunion : ((J.biUnion A).card : ℝ) ≤ R*m)
    (hmass : m*(J.card : ℝ)/2 ≤ ∑ x ∈ G, familyDegree J A x) :
    ∃ Y ⊆ J, (J.card : ℝ) ≤ 4*R*(Y.card : ℝ) ∧
      ∀ j ∈ Y, m/4 ≤ ((G ∩ A j).card : ℝ) := by
  let w := fun j => ((G ∩ A j).card : ℝ)
  have ht : m*(J.card : ℝ)/2 ≤ ∑ j ∈ J, w j := by
    simpa only [familyDegree_restrict_sum,w] using hmass
  have hb := finite_popular_mass J w (show 0 ≤ m/4 by positivity) ht
    (show (m/4)*(J.card : ℝ) ≤ (m*(J.card : ℝ)/2)/2 by nlinarith)
    (fun j _ => (Nat.cast_le.mpr (Finset.card_le_card
      (show G ∩ A j ⊆ J.biUnion A from fun x hx => hG (Finset.mem_inter.mp hx).1))).trans hunion)
  refine ⟨J.filter (fun j => m/4 ≤ w j),Finset.filter_subset _ _,?_,?_⟩
  · have hb' := hb.2
    have hm' := mul_pos hm (show (0 : ℝ) < 1/4 by norm_num)
    nlinarith
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CommonSmallProjections
section
namespace OAI
namespace Falconer
theorem common_regular_small_projections {α : Type*} (J : Finset α) (hJ : J.Nonempty)
    (A : α → Finset (Space 2)) (direction : α → ℝ) {δ s K m R : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hm : 0 < m) (hR : 0 < R)
    (hsize : ∀ j ∈ J, m ≤ ((A j).card : ℝ))
    (hunion : ((J.biUnion A).card : ℝ) ≤ R*m)
    (hA : ∀ j ∈ J, NormalizedFiniteBallBound δ s K (A j))
    (M : ℕ) (hproj : ∀ j ∈ J, (projectionCells δ (direction j) (A j)).card ≤ M) :
    ∃ G ⊆ J.biUnion A, G.Nonempty ∧ m/2 ≤ (G.card : ℝ) ∧
      NormalizedFiniteBallBound δ s (4*R^2*K) G ∧
      ∃ Y ⊆ J, Y.Nonempty ∧ (J.card : ℝ) ≤ 4*R*(Y.card : ℝ) ∧
        ∀ j ∈ Y, m/4 ≤ ((G ∩ A j).card : ℝ) ∧
          (projectionCells δ (direction j) (G ∩ A j)).card ≤ M := by
  obtain ⟨G,hGU,hGcard,hGregular,hGmass⟩ := common_regular_family J hJ A hδ hK hm hR
    hsize hunion hA
  obtain ⟨Y,hYJ,hYcard,hYsize⟩ := popular_family_rows J A G hGU hm hR.le hunion hGmass
  have hG : G.Nonempty := Finset.card_pos.mp (by
    have hh := (half_pos hm).trans_le hGcard
    exact_mod_cast hh)
  have hY : Y.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h
    have hz : Y.card = 0 := Nat.eq_zero_of_not_pos h
    rw [hz,Nat.cast_zero,mul_zero] at hYcard
    have hJpos : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
    linarith
  refine ⟨G,hGU,hG,hGcard,hGregular,Y,hYJ,hY,hYcard,?_⟩
  intro j hj
  exact ⟨hYsize j hj,
    (Finset.card_le_card (projectionCells_mono δ (direction j) Finset.inter_subset_right)).trans
      (hproj j (hYJ hj))⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProductProjectionReduction
section
namespace OAI
namespace Falconer
theorem product_projection_reduction (Y : Finset ℝ) (hY : Y.Nonempty)
    (P : ℝ → Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    {δ s KP KT n m M R : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hKP : 0 ≤ KP) (hKT : 0 ≤ KT) (hn : 0 < n) (hm : 0 < m)
    (hM : 0 ≤ M) (hR : 0 < R) (NP : ℕ)
    (hrows : ∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt δ (P y) ∧
      NormalizedFiniteBallBound δ s KP (P y) ∧
      n ≤ ((P y).card : ℝ) ∧ (P y).card ≤ NP ∧ ∀ x ∈ P y, x 0 = y)
    (hpencils : ∀ y ∈ Y, ∀ x ∈ P y, InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound δ s KT (T x) ∧
      m ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ M ∧
      ∀ l ∈ T x, TubeIncident δ x l)
    (hunion : ((Y.biUnion fun y => (P y).biUnion T).card : ℝ) ≤ R*(n*m/25)) :
    let A := fun y => (P y).biUnion T
    let Krow := (4 : ℝ)^(2*s)+25*KP*KT*(M/m)*(4 : ℝ)^s
    ∃ G ⊆ Y.biUnion A, G.Nonempty ∧ (n*m/25)/2 ≤ (G.card : ℝ) ∧
      NormalizedFiniteBallBound δ (2*s) (4*R^2*Krow) G ∧
      ∃ Z ⊆ Y, Z.Nonempty ∧ (Y.card : ℝ) ≤ 4*R*(Z.card : ℝ) ∧
        ∀ y ∈ Z, (n*m/25)/4 ≤ ((G ∩ A y).card : ℝ) ∧
          (projectionCells δ y (G ∩ A y)).card ≤ 7*NP := by
  let A := fun y => (P y).biUnion T
  let Krow := (4 : ℝ)^(2*s)+25*KP*KT*(M/m)*(4 : ℝ)^s
  have hKrow : 0 ≤ Krow := by dsimp [Krow]; positivity
  have hsize (y : ℝ) (hy : y ∈ Y) : n*m/25 ≤ ((A y).card : ℝ) := by
    have hr := hrows y hy
    have hb := row_tube_union_count hδ hr.2.1 hr.2.2.2.2.2 T
      (fun x hx => (hpencils y hy x hx).1)
      (fun x hx => (hpencils y hy x hx).2.2.2.2)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 25)).2
    calc
      n*m ≤ ((P y).card : ℝ)*m := mul_le_mul_of_nonneg_right hr.2.2.2.1 hm.le
      _ = ∑ _x ∈ P y, m := by simp
      _ ≤ ∑ x ∈ P y, ((T x).card : ℝ) :=
        Finset.sum_le_sum fun x hx => (hpencils y hy x hx).2.2.1
      _ ≤ _ := by simpa only [mul_comm] using hb
  have hregular (y : ℝ) (hy : y ∈ Y) : NormalizedFiniteBallBound δ (2*s) Krow (A y) := by
    have hr := hrows y hy
    exact row_tube_union_regular hδ hs hr.1 hKP hKT hm hM hr.2.1 hr.2.2.2.2.2 hr.2.2.1 T
      (fun x hx => (hpencils y hy x hx).1)
      (fun x hx => (hpencils y hy x hx).2.1)
      (fun x hx => ⟨(hpencils y hy x hx).2.2.1,(hpencils y hy x hx).2.2.2.1⟩)
      (fun x hx => (hpencils y hy x hx).2.2.2.2)
  have hproj (y : ℝ) (hy : y ∈ Y) : (projectionCells δ y (A y)).card ≤ 7*NP := by
    have hr := hrows y hy
    exact (projectionCells_row_count hδ hr.2.2.2.2.2 T
      (fun x hx => (hpencils y hy x hx).1)
      (fun x hx => (hpencils y hy x hx).2.2.2.2)).trans
        (Nat.mul_le_mul_left 7 hr.2.2.2.2.1)
  exact common_regular_small_projections Y hY A id hδ.le hKrow
    (by positivity : 0 < n*m/25) hR hsize hunion hregular (7*NP) hproj
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RegularProductIncidence
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem regular_product_incidence {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let δ := (1/2:ℝ)^N
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (Y : Finset ℝ) (P : ℝ → Finset (Space 2)) (T : Space 2 → Finset (Space 2))
        (s KP KT KY n m M R : ℝ) (NP : ℕ),
      Y.Nonempty → κ ≤ s → s ≤ 1 → 0 ≤ KP → 0 ≤ KT → 0 ≤ KY →
      0 < n → 0 < m → 0 ≤ M → 0 < R → 0 < NP →
      (∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt δ (P y) ∧
        NormalizedFiniteBallBound δ s KP (P y) ∧ n ≤ ((P y).card:ℝ) ∧
        (P y).card ≤ NP ∧ ∀ x ∈ P y, x 0 = y) →
      (∀ y ∈ Y, ∀ x ∈ P y, InBoundedLineChart (T x) ∧
        NormalizedFiniteBallBound δ s KT (T x) ∧ m ≤ ((T x).card:ℝ) ∧
        ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident δ x l) →
      FiniteSeparatedAt δ (Y.biUnion fun y => (P y).biUnion T) →
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ KY*r^(2*κ)*(Y.card:ℝ)) →
      4*R ≤ W → 4*R*KY ≤ W →
      4*R^2*((4:ℝ)^(2*s)+25*KP*KT*(M/m)*(4:ℝ)^s) ≤ W →
      ((7*NP:ℕ):ℝ)^2 ≤ W*(n*m/50) →
      Real.log ((7*NP:ℕ):ℝ) ≤ (1-4*κ)*(N:ℝ)*Real.log 2 →
      R*(n*m/25) < ((Y.biUnion fun y => (P y).biUnion T).card:ℝ) := by
  obtain ⟨ε,N0,hε,hN0,hmain⟩ := regular_small_projection_obstruction hκ hκ1
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro N hN
  dsimp only
  intro Y P T s KP KT KY n m M R NP hY hs hs1 hKP hKT hKY hn hm hM hR hNP
    hrows hpencils hsep hYball hRcost hYcost hGcost hPcost hlog
  let δ := (1/2:ℝ)^N
  let W := Real.exp (ε*(N:ℝ)*Real.log 2)
  let A := fun y => (P y).biUnion T
  let U := Y.biUnion A
  have hδ : 0 < δ := by positivity
  have hW : 0 < W := Real.exp_pos _
  have hs0 : 0 ≤ s := hκ.le.trans hs
  by_contra hnot
  have hunion : (U.card:ℝ) ≤ R*(n*m/25) := le_of_not_gt hnot
  obtain ⟨G,hGU,hG,hGcard,hGreg,Z,hZY,hZ,hYZ,hcommon⟩ :=
    product_projection_reduction Y hY P T hδ hs0 hKP hKT hn hm hM hR NP hrows hpencils hunion
  have hGupper : (G.card:ℝ) ≤ W*(n*m/100) := by
    calc
      _ ≤ (U.card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hGU)
      _ ≤ R*(n*m/25) := hunion
      _ = (4*R)*(n*m/100) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcost (by positivity)
  have hmass : W⁻¹*(G.card:ℝ) ≤ n*m/100 := by
    have hh := mul_le_mul_of_nonneg_left hGupper (inv_nonneg.mpr hW.le)
    have he : W⁻¹*(W*(n*m/100)) = n*m/100 := by field_simp
    rwa [he] at hh
  have hGregular : NormalizedFiniteBallBound δ (2*s) W G := by
    intro z r hr hr1
    have hh := mul_le_mul_of_nonneg_right hGcost
      (mul_nonneg (Real.rpow_nonneg (hδ.le.trans hr) (2*s)) (Nat.cast_nonneg G.card))
    exact (hGreg z r hr hr1).trans (by simpa only [mul_assoc,W] using hh)
  have hZball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass Z u r ≤ W*r^(2*κ)*(Z.card:ℝ) := by
    intro u r hr hr1
    have hrpow : 0 ≤ r^(2*κ) := Real.rpow_nonneg (hδ.le.trans hr) _
    calc
      _ ≤ scalarBallMass Y u r := scalarBallMass_mono hZY u r
      _ ≤ KY*r^(2*κ)*(Y.card:ℝ) := hYball u r hr hr1
      _ ≤ KY*r^(2*κ)*(4*R*(Z.card:ℝ)) := mul_le_mul_of_nonneg_left hYZ (mul_nonneg hKY hrpow)
      _ = (4*R*KY)*(r^(2*κ)*(Z.card:ℝ)) := by ring
      _ ≤ W*(r^(2*κ)*(Z.card:ℝ)) :=
        mul_le_mul_of_nonneg_right hYcost (mul_nonneg hrpow (Nat.cast_nonneg Z.card))
      _ = _ := by ring
  have hGbounded : ∀ p ∈ G, ∀ i, |p i| ≤ 1 := by
    intro p hp i
    obtain ⟨y,hy,hp⟩ := Finset.mem_biUnion.mp (hGU hp)
    obtain ⟨x,hx,hp⟩ := Finset.mem_biUnion.mp hp
    have hbound := (hpencils y hy x hx).1 p hp
    fin_cases i
    · exact hbound.1
    · exact hbound.2
  apply hmain N hN (2*s) Z G (fun y => G ∩ A y) (7*NP)
    (by linarith only [hs]) (by linarith only [hs1]) hZ hG (by omega)
    (fun z hz => (hrows z (hZY hz)).1) hGbounded (finiteSeparatedAt_subset hGU hsep)
    hGregular
  · have hGc : n*m/50 ≤ (G.card:ℝ) := by exact (le_of_eq (by ring)).trans (hGcard.trans_eq (by ring))
    exact hPcost.trans (mul_le_mul_of_nonneg_left hGc hW.le)
  · exact hZball
  · intro y hy
    refine ⟨Finset.inter_subset_left,?_,(hcommon y hy).2⟩
    exact hmass.trans (by exact (le_of_eq (by ring)).trans ((hcommon y hy).1.trans_eq (by ring)))
  · exact hlog
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_16 : Prop := ∀ (k : ℕ), 16 ≤ k + 16
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_16

def H2 : Prop := OAI.Falconer._falcMilestone_16 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
