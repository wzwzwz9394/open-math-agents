import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2 (degree_congr edge_count_congr)
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1 (packing_edges)

/- Peel off at most n / (10000 * d) near-spanning trees. The used edges have
maximum degree at most n / 10000, so the remainder retains its middle band
and the degree and codegree estimates needed for the exact packing. -/

private abbrev cutoff (n d : ℕ) : ℕ := n - n / (10000 * d)

private lemma codegree_drop {n : ℕ} (G L : SimpleGraph (Fin n)) (u v : Fin n)
    [DecidableRel G.Adj] [DecidableRel (G \ L).Adj] :
    let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
    let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
    D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v := by
  dsimp only
  let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
  let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
  change D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v
  have hsub : D ⊆ C := by
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, h.1.1, h.2.1⟩
  refine ⟨card_le_card hsub, ?_⟩
  have hcover : C \ D ⊆ L.neighborFinset u ∪ L.neighborFinset v := by
    intro w hw
    obtain ⟨hwC, hwD⟩ := mem_sdiff.mp hw
    obtain ⟨hu, hv⟩ := (mem_filter.mp hwC).2
    simp only [mem_union, mem_neighborFinset]
    by_contra! hab
    exact hwD (mem_filter.mpr ⟨mem_univ _, ⟨hu, hab.1⟩, ⟨hv, hab.2⟩⟩)
  have hh := (card_le_card hcover).trans (card_union_le (s := L.neighborFinset u)
    (t := L.neighborFinset v))
  simp only [card_neighborFinset_eq_degree] at hh
  have he := card_sdiff_add_card_eq_card hsub
  omega

private lemma degree_image_le {k n d : ℕ} (T : SimpleGraph (Fin k))
    (hdeg : T.maxDegree ≤ d) {f : Fin k → Fin n} (hf : Function.Injective f)
    (v : Fin n) :
    ((T.map f).degree v) ≤ d := by
  by_cases hv : ∃ x : Fin k, f x = v
  · obtain ⟨x, rfl⟩ := hv
    have hsub : (T.map f).neighborFinset (f x) ⊆
        (T.neighborFinset x).image f := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, a, b, hab, ha, hb⟩ := hw
      have hax : a = x := hf ha
      subst hax
      rw [Finset.mem_image]
      exact ⟨b, (T.mem_neighborFinset a b).mpr hab, hb⟩
    calc ((T.map f).degree (f x))
        = ((T.map f).neighborFinset (f x)).card := rfl
      _ ≤ ((T.neighborFinset x).image f).card := Finset.card_le_card hsub
      _ ≤ (T.neighborFinset x).card := Finset.card_image_le
      _ = T.degree x := rfl
      _ ≤ T.maxDegree := T.degree_le_maxDegree x
      _ ≤ d := hdeg
  · have hemp : (T.map f).neighborFinset v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, a, _, _, ha, _⟩ := hw
      exact hv ⟨a, ha⟩
    rw [SimpleGraph.degree, hemp, Finset.card_empty]
    exact Nat.zero_le d
private lemma degree_sup_le {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  have hunion : (G ⊔ H).neighborFinset v = G.neighborFinset v ∪ H.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.sup_adj]
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hunion]
  exact Finset.card_union_le _ _

private lemma degree_diff {n : ℕ} {G C : SimpleGraph (Fin n)} (hc : C ≤ G) (v : Fin n) :
    (G \ C).degree v + C.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card (fun w hw =>
    (mem_neighborFinset G v w).mpr (hc ((mem_neighborFinset C v w).mp hw)))

private lemma induced_degree_bound {n k : ℕ} (G : SimpleGraph (Fin n))
    (i : Fin k ↪ Fin n) (v : Fin k) :
    G.degree (i v) ≤ (G.comap i).degree v + (n - k) := by
  let A : Finset (Fin n) := univ.map i
  let N := G.neighborFinset (i v)
  have hA : A.card = k := by simp [A]
  have hmap : ((G.comap i).neighborFinset v).map i = N ∩ A := by
    ext w
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_map.mp h
      refine mem_inter.mpr ⟨?_, mem_map.mpr ⟨x, mem_univ _, rfl⟩⟩
      exact (mem_neighborFinset G (i v) (i x)).mpr ((mem_neighborFinset (G.comap i) v x).mp hx)
    · intro h
      obtain ⟨hw, hwA⟩ := mem_inter.mp h
      obtain ⟨x, _, rfl⟩ := mem_map.mp hwA
      exact mem_map.mpr ⟨x, (mem_neighborFinset (G.comap i) v x).mpr
        ((mem_neighborFinset G (i v) (i x)).mp hw), rfl⟩
  have hcommon : (N ∩ A).card = (G.comap i).degree v := by
    rw [← hmap, card_map, card_neighborFinset_eq_degree]
  have hsub : N \ (N ∩ A) ⊆ univ \ A := by
    intro w hw
    obtain ⟨hwN, hwNA⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _, fun hwA => hwNA (mem_inter.mpr ⟨hwN, hwA⟩)⟩
  have hsum := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := N) (s₂ := A))
  have hle := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA] at hle
  have hN : N.card = G.degree (i v) := card_neighborFinset_eq_degree _ _
  omega

private lemma embed_close_to_spanning {d N n k : ℕ}
    (embed : ∀ m : ℕ, N ≤ m →
      ∀ G T : SimpleGraph (Fin m), (∀ v, 889 * m ≤ 1000 * G.degree v) →
        T.IsTree → T.maxDegree ≤ d →
        ∃ f : Fin m → Fin m, Function.Injective f ∧ T.map f ≤ G)
    (hN : N ≤ k) (hk : k ≤ n) (hgap : n - k ≤ n / 10000)
    (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin k))
    (hG : ∀ v, 8898 * n ≤ 10000 * G.degree v) (hT : T.IsTree) (hd : T.maxDegree ≤ d) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ T.map f ≤ G := by
  let i := Fin.castLEEmb hk
  have hmin (v : Fin k) : 889 * k ≤ 1000 * (G.comap i).degree v := by
    have hdeg := hG (i v)
    have hlost := induced_degree_bound G i v
    omega
  obtain ⟨f, hfi, hf⟩ := embed k hN (G.comap i) T hmin hT hd
  refine ⟨i ∘ f, i.injective.comp hfi, ?_⟩
  intro _ _ hadj
  rcases hadj with ⟨_, u, v, huv, rfl, rfl⟩
  exact hf ⟨(hfi.ne huv.ne), u, v, huv, rfl, rfl⟩

private lemma peel {n d : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hG : ∀ v, 89 * n ≤ 100 * G.degree v)
    (embed : ∀ (R : SimpleGraph (Fin n)) (k : ℕ) (U : SimpleGraph (Fin k)),
      (∀ v, 8898 * n ≤ 10000 * R.degree v) → cutoff n d < k → k ≤ n →
        U.IsTree → U.maxDegree ≤ d →
      ∃ f : Fin k → Fin n, Function.Injective f ∧ U.map f ≤ R) :
    S ⊆ Icc (cutoff n d + 1) n → S.card ≤ n / (10000 * d) →
    (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∃ f : (k : ℕ) → Fin k → Fin n,
      (∀ k ∈ S, Function.Injective (f k)) ∧
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      (⨆ k : S, (T k).map (f k)) ≤ G ∧
      ∀ v, (⨆ k : S, (T k).map (f k)).degree v ≤ S.card * d := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    let f : (k : ℕ) → Fin k → Fin n := fun _ _ => ⟨0, hn⟩
    have he : (⨆ k : (∅ : Finset ℕ), (T k).map (f k)) = ⊥ := by
      ext u v
      simp
    refine ⟨f, by simp, by simp, by rw [he]; exact bot_le, ?_⟩
    intro v
    have hh : (⨆ k : (∅ : Finset ℕ), (T k).map (f k)).degree v =
        (⊥ : SimpleGraph (Fin n)).degree v :=
      degree_congr v he
    have hz : (⊥ : SimpleGraph (Fin n)).degree v = 0 := by
      rw [degree, card_eq_zero]
      ext w
      simp
    rw [hh, hz]
    exact Nat.zero_le _
  | @insert k S hk ih =>
    intro hS hSc hT
    have hs : S ⊆ Icc (cutoff n d + 1) n := fun l hl => hS (mem_insert_of_mem hl)
    have hts : ∀ l ∈ S, (T l).IsTree ∧ (T l).maxDegree ≤ d :=
      fun l hl => hT l (mem_insert_of_mem hl)
    have hSc' : S.card ≤ n / (10000 * d) := by
      rw [card_insert_of_notMem hk] at hSc
      omega
    obtain ⟨f, hfi, hfd, hfG, hload⟩ := ih hs hSc' hts
    let C : SimpleGraph (Fin n) := ⨆ l : S, (T l).map (f l)
    have hsmall : 10000 * (S.card * d) ≤ n := by
      have h := Nat.mul_le_of_le_div (10000 * d) S.card n hSc'
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    have hminG (v : Fin n) : 8898 * n ≤ 10000 * (G \ C).degree v := by
      have htotal : (G \ C).degree v + C.degree v = G.degree v := by
        convert degree_diff hfG v using 2 <;> exact degree_congr v rfl
      have hused := hload v
      have hGv := hG v
      change C.degree v ≤ S.card * d at hused
      omega
    obtain ⟨g, hgi, hD⟩ := embed (G \ C) k (T k) (fun v => by
        convert hminG v using 2 <;> exact degree_congr v rfl)
      (mem_Icc.mp (hS (mem_insert_self k S))).1
      (mem_Icc.mp (hS (mem_insert_self k S))).2
      (hT k (mem_insert_self k S)).1 (hT k (mem_insert_self k S)).2
    let D := (T k).map g
    have hdGC : Disjoint D.edgeSet C.edgeSet := by
      rw [Set.disjoint_left]
      intro e
      induction e using Sym2.ind with
      | _ u v => exact fun hu hv => (hD hu).2 hv
    let p := Function.update f k g
    have hpk : p k = g := Function.update_self _ _ _
    have hpl (l : ℕ) (hl : l ≠ k) : p l = f l := Function.update_of_ne hl _ _
    have hU : (⨆ l : (insert k S : Finset ℕ), (T l).map (p l)) = C ⊔ D := by
      ext u v
      simp only [iSup_adj, sup_adj, D, C]
      constructor
      · rintro ⟨⟨l, hl⟩, hadj⟩
        by_cases heq : l = k
        · subst l
          exact Or.inr (by simpa only [hpk] using hadj)
        · have hls := (mem_insert.mp hl).resolve_left heq
          exact Or.inl ⟨⟨l, hls⟩, by simpa only [hpl l heq] using hadj⟩
      · rintro (⟨⟨l, hl⟩, hadj⟩ | hadj)
        · have hne : l ≠ k := fun h => hk (h ▸ hl)
          exact ⟨⟨l, mem_insert_of_mem hl⟩, by simpa only [hpl l hne] using hadj⟩
        · exact ⟨⟨k, mem_insert_self _ _⟩, by simpa only [hpk] using hadj⟩
    refine ⟨p, ?_, ?_, by rw [hU]; exact sup_le hfG (hD.trans sdiff_le), ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · rwa [hpk]
      · rw [hpl l (fun h => hk (h ▸ hl))]
        exact hfi l hl
    · intro l hl j hj hlj
      by_cases hlk : l = k
      · subst l
        have hjS := (mem_insert.mp hj).resolve_left hlj.symm
        rw [hpk, hpl j hlj.symm]
        exact hdGC.mono_right (edgeSet_mono (le_iSup (fun l : S => (T l).map (f l)) ⟨j, hjS⟩))
      · have hlS := (mem_insert.mp hl).resolve_left hlk
        by_cases hjk : j = k
        · subst j
          rw [hpl l hlk, hpk]
          exact (hdGC.mono_right (edgeSet_mono (le_iSup (fun l : S => (T l).map (f l)) ⟨l, hlS⟩))).symm
        · have hjS := (mem_insert.mp hj).resolve_left hjk
          rw [hpl l hlk, hpl j hjk]
          exact hfd l hlS j hjS hlj
    · intro v
      have hEq : (⨆ l : (insert k S : Finset ℕ), (T l).map (p l)).degree v =
          (C ⊔ D).degree v :=
        degree_congr v hU
      rw [hEq]
      have hsup : (C ⊔ D).degree v ≤ C.degree v + D.degree v := by
        convert degree_sup_le C D v using 2 <;>
          exact degree_congr v rfl
      have hDdeg := degree_image_le (T k) (hT k (mem_insert_self k S)).2 hgi v
      have hloadv := hload v
      change C.degree v ≤ S.card * d at hloadv
      rw [card_insert_of_notMem hk, Nat.add_mul, Nat.one_mul]
      exact hsup.trans (Nat.add_le_add hloadv hDdeg)

/-- A single bounded-degree spanning tree in a dense host. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G T : SimpleGraph (Fin n)),
      (∀ v, 889 * n ≤ 1000 * G.degree v) → T.IsTree → T.maxDegree ≤ d →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ T.map f ≤ G

/-- Exact packing when every tree leaves a linear number of host vertices unused. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    S ⊆ Icc (n / 100 + 1) (cutoff n d) →
    3 * n / 5 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
    (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∑ k ∈ S, (k - 1) = G.edgeFinset.card →
    ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
      (∀ v, |(G.degree v : ℝ) - a * n| ≤ (101 / 10000 : ℝ) * n) →
      (∀ u v : Fin n, u ≠ v →
        |((univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)).card : ℝ) -
          a ^ 2 * n| ≤ (121 / 5000 : ℝ) * n) →
      ∃ f : (k : ℕ) → Fin k → Fin n,
        (∀ k ∈ S, Function.Injective (f k)) ∧
        (∀ k ∈ S, ∀ l ∈ S, k ≠ l → Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
        (⨆ k : S, (T k).map (f k)) ≤ G

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨N₁, hN₁⟩ := h1 d hd
  obtain ⟨N₂, hN₂⟩ := h2 d hd
  refine ⟨max 1000 (max (2 * N₁) N₂), ?_⟩
  intro n hn G S T hS hSc hT hsum a ha ha' hdeg hcod
  have hn₀ : 1000 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : 2 * N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let J := S.filter fun k => cutoff n d < k
  let K := S \ J
  have hJS : J ⊆ S := filter_subset _ _
  have hKS : K ⊆ S := sdiff_subset
  have hcut : n / (10000 * d) ≤ n / 8 :=
    Nat.div_le_div_left (by omega) (by omega)
  have hc10000 : n / (10000 * d) ≤ n / 10000 :=
    Nat.div_le_div_left (by omega) (by omega)
  have hJrange : J ⊆ Icc (cutoff n d + 1) n := fun k hk =>
    mem_Icc.mpr ⟨(mem_filter.mp hk).2, (mem_Icc.mp (hS (hJS hk))).2⟩
  have hJ : J.card ≤ n / (10000 * d) := by
    apply (card_le_card hJrange).trans
    rw [Nat.card_Icc]
    unfold cutoff
    rw [Nat.succ_sub_succ_eq_sub, Nat.sub_sub_self (Nat.div_le_self _ _)]
  have hK : K ⊆ Icc (n / 100 + 1) (cutoff n d) := by
    intro k hk
    have hs := hKS hk
    refine mem_Icc.mpr ⟨(mem_Icc.mp (hS hs)).1, ?_⟩
    exact le_of_not_gt (fun h => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨hs, h⟩))
  let M := Icc ((n + 7) / 8) (7 * n / 8)
  have hband : K ∩ M = S ∩ M := by
    ext k
    constructor
    · exact fun h => mem_inter.mpr ⟨hKS (mem_inter.mp h).1, (mem_inter.mp h).2⟩
    · intro h
      obtain ⟨hs, hm⟩ := mem_inter.mp h
      have hkm := (mem_Icc.mp hm).2
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs, ?_⟩, hm⟩
      intro hj
      have hj' := (mem_filter.mp hj).2
      unfold cutoff at hj'
      omega
  have hG (v : Fin n) : 89 * n ≤ 100 * G.degree v := by
    have h := (abs_le.mp (hdeg v)).1
    have h₀ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
    exact_mod_cast (show (89 : ℝ) * n ≤ 100 * G.degree v by linarith)
  have hembed (R : SimpleGraph (Fin n)) (k : ℕ) (U : SimpleGraph (Fin k))
      (hR : ∀ v, 8898 * n ≤ 10000 * R.degree v) (hbig : cutoff n d < k)
      (hk : k ≤ n) (hU : U.IsTree) (hUd : U.maxDegree ≤ d) :
      ∃ f : Fin k → Fin n, Function.Injective f ∧ U.map f ≤ R := by
    unfold cutoff at hbig
    exact embed_close_to_spanning hN₁ (by omega) hk (by omega) R U hR hU hUd
  obtain ⟨f, hfi, hfd, hfG, hfdeg⟩ :=
    peel (by omega) G J T hG hembed hJrange hJ (fun k hk => hT k (hJS hk))
  let C : SimpleGraph (Fin n) := ⨆ k : J, (T k).map (f k)
  let R := G \ C
  have hload (v : Fin n) : (C.degree v : ℝ) ≤ (1 / 10000 : ℝ) * n := by
    have hsmall : 10000 * (J.card * d) ≤ n := by
      have h := Nat.mul_le_of_le_div (10000 * d) J.card n hJ
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    have hv : 10000 * C.degree v ≤ n :=
      (Nat.mul_le_mul_left 10000 (hfdeg v)).trans hsmall
    have hv' : (10000 : ℝ) * C.degree v ≤ n := by exact_mod_cast hv
    linarith
  have hsplit : (∑ k ∈ K, (k - 1)) + ∑ k ∈ J, (k - 1) = ∑ k ∈ S, (k - 1) := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hJS]
  have hbudget : ∑ k ∈ K, (k - 1) = R.edgeFinset.card := by
    have hc := packing_edges hfi hfd (fun k hk => (hT k (hJS hk)).1)
    change C.edgeFinset.card = _ at hc
    have hh : R.edgeFinset.card + C.edgeFinset.card = G.edgeFinset.card := by
      convert (show
        (G \ C).edgeFinset.card + C.edgeFinset.card = G.edgeFinset.card by
          rw [edgeFinset_sdiff]
          exact card_sdiff_add_card_eq_card (edgeFinset_mono hfG)) using 2 <;>
        exact edge_count_congr rfl
    omega
  have hRd (v : Fin n) : |(R.degree v : ℝ) - a * n| ≤ (101 / 10000 : ℝ) * n := by
    have hv : R.degree v + C.degree v = G.degree v := by
      convert degree_diff hfG v using 2 <;> exact degree_congr v rfl
    have hv' : (R.degree v : ℝ) + C.degree v = G.degree v := by exact_mod_cast hv
    have h := abs_le.mp (hdeg v)
    have hz : (0 : ℝ) ≤ C.degree v := Nat.cast_nonneg _
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith [h.1, hload v], by linarith [h.2]⟩
  have hRc (u v : Fin n) (huv : u ≠ v) :
      |((univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ) - a ^ 2 * n| ≤
        (121 / 5000 : ℝ) * n := by
    let B := (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
    let D := (univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card
    have hh : D ≤ B ∧ B ≤ D + C.degree u + C.degree v :=
      @codegree_drop n G C u v inferInstance (inferInstanceAs (DecidableRel R.Adj))
    have hb₁ : (D : ℝ) ≤ B := by exact_mod_cast hh.1
    have hb₂ : (B : ℝ) ≤ D + C.degree u + C.degree v := by exact_mod_cast hh.2
    have hb₃ : |(B : ℝ) - a ^ 2 * n| ≤ (3 / 125 : ℝ) * n := hcod u v huv
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    change |(D : ℝ) - a ^ 2 * n| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hb₃).1, hload u, hload v], by linarith [(abs_le.mp hb₃).2]⟩
  obtain ⟨g, hgi, hgd, hgR⟩ := hN₂ n hn₂ R K T hK
    (by rw [hband]; exact hSc) (fun k hk => hT k (hKS hk))
    (by convert hbudget using 1 <;> exact edge_count_congr rfl) a ha ha'
    (fun v => by convert hRd v using 4 <;> exact degree_congr v rfl)
    (fun u v huv => by convert hRc u v huv using 5 <;> ext w <;> simp only [mem_filter])
  let e : (k : ℕ) → Fin k → Fin n := fun k => if k ∈ J then f k else g k
  have heJ (k : ℕ) (hk : k ∈ J) : e k = f k := if_pos hk
  have heK (k : ℕ) (hk : k ∉ J) : e k = g k := if_neg hk
  have hcross (k l : ℕ) (hk : k ∈ J) (hl : l ∈ K) :
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (g l)).edgeSet := by
    rw [Set.disjoint_left]
    intro edge
    induction edge using Sym2.ind with
    | _ u v =>
      intro h₁ h₂
      have hc : C.Adj u v := iSup_adj.mpr ⟨⟨k, hk⟩, h₁⟩
      have hr : R.Adj u v := hgR (iSup_adj.mpr ⟨⟨l, hl⟩, h₂⟩)
      exact hr.2 hc
  refine ⟨e, ?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k ∈ J
    · rw [heJ k h]
      exact hfi k h
    · rw [heK k h]
      exact hgi k (mem_sdiff.mpr ⟨hk, h⟩)
  · intro k hk l hl hkl
    by_cases hk' : k ∈ J <;> by_cases hl' : l ∈ J
    · rw [heJ k hk', heJ l hl']
      exact hfd k hk' l hl' hkl
    · rw [heJ k hk', heK l hl']
      exact hcross k l hk' (mem_sdiff.mpr ⟨hl, hl'⟩)
    · rw [heK k hk', heJ l hl']
      exact (hcross l k hl' (mem_sdiff.mpr ⟨hk, hk'⟩)).symm
    · rw [heK k hk', heK l hl']
      exact hgd k (mem_sdiff.mpr ⟨hk, hk'⟩) l (mem_sdiff.mpr ⟨hl, hl'⟩) hkl
  · apply iSup_le
    intro k u v h
    by_cases hk : (k : ℕ) ∈ J
    · rw [heJ k hk] at h
      exact hfG (iSup_adj.mpr ⟨⟨k, hk⟩, h⟩)
    · rw [heK k hk] at h
      exact (hgR (iSup_adj.mpr ⟨⟨k, mem_sdiff.mpr ⟨k.2, hk⟩⟩, h⟩)).1

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1
