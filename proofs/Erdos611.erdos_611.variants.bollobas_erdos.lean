import FormalConjectures.ErdosProblems.«611»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8b15f76065fceb74efe4ae090426b41913c20e0/proofs/Erdos611.erdos_611.variants.bollobas_erdos.lean (via LTS Wiki)
-- Source: https://erdosproblems.ai/wiki/library/extremal_graph_theory/erdos_1992_covering_cliques_graph_vertices/note_added_in_proof

/-!
Keep the private-neighbor lemma of the preceding proof. Take just one maximal
clique J through x, where x maximizes the external neighborhood B in Gᶜ.
Every other member v of the dominating set D reserves one place outside
J ∪ B, either v itself or (if v ∈ J) its private neighbor.
-/

open Finset SimpleGraph

private lemma private_dominating {V : Type} [Fintype V] (H : SimpleGraph V)
    (hiso : ∀ x, ∃ y, H.Adj x y) :
    ∃ D : Finset V, (∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj u v) ∧
      ∀ x ∈ D, ∃ z, z ∉ D ∧ H.Adj x z ∧ ∀ y ∈ D, H.Adj y z → y = x := by
  classical
  let Dom (D : Finset V) := ∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj u v
  let F := (univ : Finset (Finset V)).filter Dom
  obtain ⟨D₀, hD₀, hmin⟩ := exists_min_image F card ⟨univ, by simp [F, Dom]⟩
  let sup (D : Finset V) := D.filter fun x => ∃ y ∈ D, H.Adj x y
  obtain ⟨D, hD, hmax⟩ := exists_max_image (F.filter fun D => D.card = D₀.card) (fun S => (sup S).card)
    ⟨D₀, by simp [hD₀]⟩
  simp only [F, mem_filter, mem_univ, true_and] at hD
  refine ⟨D, hD.1, fun x hx => by_contra fun hno => ?_⟩
  have rep (z) (hz : z ∉ D) (hxz : H.Adj x z) : ∃ y ∈ D.erase x, H.Adj y z :=
    by_contra fun h => hno ⟨z, hz, hxz, fun y hy hyz => by_contra fun hne => h ⟨y, mem_erase.2 ⟨hne, hy⟩, hyz⟩⟩
  have cov (z) (hzx : z ≠ x) : z ∈ D.erase x ∨ ∃ y ∈ D.erase x, H.Adj y z := by
    by_cases hz : z ∈ D
    · exact Or.inl (mem_erase.2 ⟨hzx, hz⟩)
    · obtain ⟨y, hy, hyz⟩ := (hD.1 z).resolve_left hz
      exact Or.inr (if hyx : y = x then hyx ▸ rep z hz (hyx ▸ hyz) else ⟨y, mem_erase.2 ⟨hyx, hy⟩, hyz⟩)
  by_cases hadj : ∃ y ∈ D, H.Adj y x
  · have hsmall : Dom (D.erase x) := fun z =>
      if hz : z = x then let ⟨y, hy, hyx⟩ := hadj; Or.inr ⟨y, mem_erase.2 ⟨hyx.ne, hy⟩, hz ▸ hyx⟩
      else cov z hz
    have := hmin (D.erase x) (by simp [F, hsmall])
    rw [← hD.2, card_erase_of_mem hx] at this; have := card_pos.2 ⟨x, hx⟩; omega
  · obtain ⟨u, hxu⟩ := hiso x
    have hu : u ∉ D := fun hu => hadj ⟨u, hu, hxu.symm⟩
    let A := insert u (D.erase x)
    have hA : Dom A := fun z =>
      if hz : z = x then Or.inr ⟨u, mem_insert_self _ _, hz ▸ hxu.symm⟩
      else (cov z hz).imp mem_insert_of_mem fun ⟨y, hy, hyz⟩ => ⟨y, mem_insert_of_mem hy, hyz⟩
    have hAcard : A.card = D.card := by
      rw [card_insert_of_notMem (fun h => hu (mem_of_mem_erase h)), card_erase_of_mem hx]
      have := card_pos.2 ⟨x, hx⟩; omega
    have hsub : sup D ⊆ sup A := fun y hy => by
      obtain ⟨hyD, z, hzD, hyz⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_insert_of_mem (mem_erase.2 ⟨fun e => hadj ⟨z, hzD, e ▸ hyz.symm⟩, hyD⟩),
        z, mem_insert_of_mem (mem_erase.2 ⟨fun e => hadj ⟨y, hyD, e ▸ hyz⟩, hzD⟩), hyz⟩
    have hus : u ∈ sup A := let ⟨y, hy, hyu⟩ := rep u hu hxu
      mem_filter.2 ⟨mem_insert_self _ _, y, mem_insert_of_mem hy, hyu.symm⟩
    have hle := hmax A (by simp [F, hA, hAcard, hD.2])
    exact (not_lt_of_ge hle) (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hu (mem_filter.1 (e.symm ▸ hus)).1⟩))

theorem OMA.solution : type_of% @Erdos611.erdos_611.variants.bollobas_erdos := by
  classical
  intro n G hmax
  let Q := fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))
  obtain ⟨K, _, hK⟩ := Finite.exists_le_maximal (p := Q) (a := ∅) (by simp [Q])
  have hbig : G.IsBigMaximalClique K := ⟨hK, by
    have hlg := hmax K.card ⟨K, hK, rfl⟩
    exact_mod_cast (show (2 : ℝ) ≤ K.card by nlinarith only [hlg, Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg (Real.sqrt n - 1)])⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin n, ∀ y : Fin n, x ≠ y → G.Adj x y := by
    by_contra hno
    have hiso (x : Fin n) : ∃ y, Gᶜ.Adj x y := by_contra fun hb => hno ⟨x, fun y hne =>
      by_contra fun hnot => hb ⟨y, (compl_adj G x y).2 ⟨hne, hnot⟩⟩⟩
    obtain ⟨D, hdom, hpriv⟩ := private_dominating Gᶜ hiso
    obtain ⟨w, _⟩ := card_pos.1 (show 0 < K.card by have := hbig.2; omega)
    have hD : D.Nonempty := (hdom w).elim (fun h => ⟨_, h⟩) fun ⟨u, hu, _⟩ => ⟨u, hu⟩
    let ext (x : Fin n) := univ.filter fun y => y ∉ D ∧ Gᶜ.Adj x y
    obtain ⟨x, hx, hmx⟩ := exists_max_image D (fun x => (ext x).card) hD
    let B := ext x
    have hcov : univ \ D ⊆ D.biUnion ext := fun y hy => by
      have hnot := (mem_sdiff.1 hy).2
      obtain ⟨u, hu, ha⟩ := (hdom y).resolve_left hnot
      exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, hnot, ha⟩⟩
    have hbd := (card_le_card hcov).trans (card_biUnion_le_card_mul D ext B.card hmx)
    rw [card_univ_sdiff, Fintype.card_fin] at hbd
    have hDle : D.card ≤ n := by simpa using card_le_univ D
    have hprodR : (n : ℝ) ≤ (D.card : ℝ) * ((B.card : ℝ) + 1) := by
      exact_mod_cast (show n ≤ D.card * (B.card + 1) by rw [Nat.mul_add, Nat.mul_one]; omega)
    obtain ⟨J, hxJ, hJ⟩ := Finite.exists_le_maximal (p := Q) (a := {x}) (by simp [Q])
    have hxi : x ∈ J := hxJ (mem_singleton_self x)
    have noE {v w : Fin n} (hv : v ∈ J) (hw : w ∈ J) (he : Gᶜ.Adj v w) : False :=
      let ⟨hne, hnot⟩ := (compl_adj G v w).1 he; hnot (hJ.1 hv hw hne)
    choose! pn hp using hpriv
    let f (v) := if v ∈ J then pn v else v
    have hc : #(D.erase x) ≤ #((J ∪ B)ᶜ) := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro v hv
        obtain ⟨hne, hv⟩ := mem_erase.1 hv
        obtain ⟨_, ha, hu⟩ := hp v hv
        change f v ∈ ((J ∪ B)ᶜ : Finset (Fin n))
        simp only [mem_compl, mem_union, B, ext, mem_filter_univ, f]
        split
        · exact fun h => h.elim (fun h => noE ‹v ∈ J› h ha) fun h => hne (hu x hx h.2).symm
        · exact fun h => h.elim ‹v ∉ J› fun h => h.1 hv
      · intro v hv w hw he
        have hvD := mem_of_mem_erase hv
        have hwD := mem_of_mem_erase hw
        obtain ⟨hvo, hva, hvu⟩ := hp v hvD
        obtain ⟨hwo, hwa, hwu⟩ := hp w hwD
        dsimp only [f] at he
        split_ifs at he <;> grind
    have hd : Disjoint J B := disjoint_left.2 fun z hj hb => noE hxi hj (mem_filter.1 hb).2.2
    have htot := card_le_univ (J ∪ B)
    rw [card_compl, card_erase_of_mem hx] at hc
    rw [card_union_of_disjoint hd, Fintype.card_fin] at htot hc
    have hcntR : (J.card : ℝ) + D.card + B.card ≤ n + 1 := by exact_mod_cast (show J.card + D.card + B.card ≤ n + 1 by omega)
    have hrt : 2 * Real.sqrt n ≤ (D.card : ℝ) + B.card + 1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (by positivity) (by nlinarith only [hprodR, Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg ((D.card : ℝ) - (B.card + 1))])
    have hlg := hmax _ ⟨J, hJ, rfl⟩
    linarith
  have hit : G.IsCliqueTransversal {x} := fun S hs =>
    ⟨x, hs.1.2 (by dsimp only; rw [coe_insert]; exact hs.1.1.insert fun y _ hne => hx y hne) (subset_insert x S)
      (mem_insert_self x S), mem_singleton_self x⟩
  exact le_antisymm (Nat.sInf_le ⟨{x}, hit, card_singleton x⟩)
    (le_csInf ⟨1, {x}, hit, card_singleton x⟩ fun _ ⟨T, hT, hcard⟩ =>
      hcard ▸ let ⟨v, _, hv⟩ := hT K hbig; card_pos.2 ⟨v, hv⟩)
