import OMAReductions.R_arxiv_2610_17884_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace OMA.P_arxiv_2610_17884_R1_H2_R1_H1

private theorem sparse_clique_free {n r L : ℕ} (H : SimpleGraph (Fin n)) [Fintype H.edgeSet] (hn : 0 < n)
    (hf : Hᶜ.CliqueFree (r+1)) (hL : H.edgeFinset.card ≤ n * L) :
    n ≤ r * (2 * L + 1) := by
  classical
  have he : Hᶜ.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
    simpa [card_edgeFinset_turanGraph] using hf.card_edgeFinset_le
  have ht := mul_card_edgeFinset_turanGraph_le (n := n) (r := r)
  have hle := le_trans (Nat.mul_le_mul_left (2*r) he) ht
  have hfull : H.edgeFinset.card + Hᶜ.edgeFinset.card = n.choose 2 := by
    have heq : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      apply Finset.coe_injective
      rw [Finset.coe_union, coe_edgeFinset, coe_edgeFinset, coe_edgeFinset,
        ← edgeSet_sup, sup_compl_eq_top]
    rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right : Disjoint H.edgeFinset Hᶜ.edgeFinset),
      heq, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hchoose : 2 * n.choose 2 + n = n * n := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel
      (Nat.even_mul_pred_self n).two_dvd]
    cases n with
    | zero => simp
    | succ n => simp [Nat.mul_succ, Nat.succ_mul]
  cases r with
  | zero => exact False.elim ((by simpa [cliqueFree_one, Fintype.card_eq_zero_iff] using hf : IsEmpty (Fin n)).false ⟨0, hn⟩)
  | succ r =>
    have hsum : 2 * H.edgeFinset.card + 2 * Hᶜ.edgeFinset.card + n = n*n := by omega
    have ha := congrArg (fun x : ℕ => (r+1)*x) hsum
    have hb := Nat.mul_le_mul_left (2*(r+1)) hL
    apply Nat.le_of_mul_le_mul_left _ hn
    simp only [Nat.succ_sub_one, pow_two] at hle
    change (r+1)*(2*H.edgeFinset.card + 2*Hᶜ.edgeFinset.card + n) = (r+1)*(n*n) at ha
    nlinarith only [ha, hb, hle]

private theorem bound {n k c : ℕ} (G : SimpleGraph (Fin n)) (hk : 2 ≤ k) (hn : 0 < n)
    (hg : G.edgeFinset.card ≤ n) (hc : c ≤ n)
    (F : Fin c → Finset (Finset (Fin n)))
    (size : ∀ i A, A ∈ F i → A.card = k)
    (inter : ∀ i A B, A ∈ F i → B ∈ F i → ¬ Disjoint A B)
    (nonstar : ∀ i x, ∃ A ∈ F i, x ∉ A)
    (cover : ∀ A : Finset (Fin n), A.card = k → G.IsIndepSet (A : Set (Fin n)) →
      ∃ i, A ∈ F i) :
    n ≤ (k - 1) * (2*k*k+3) := by
  classical
  have pick : ∀ i, ∃ A : Finset (Fin n), A ∈ F i :=
    fun i => let ⟨A, hA, _⟩ := nonstar i ⟨0, hn⟩; ⟨A, hA⟩
  choose A hA using pick
  choose B hB hx using nonstar
  let E (i : Fin c) : Finset (Sym2 (Fin n)) :=
    (A i).biUnion fun x => (B i x).image fun y => s(x,y)
  have ecard : ∀ i, (E i).card ≤ k*k := by
    intro i
    calc
      (E i).card ≤ ∑ x ∈ A i, ((B i x).image fun y => s(x,y)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ A i, k := Finset.sum_le_sum fun x _ => by
        exact (Finset.card_image_le).trans (le_of_eq (size i _ (hB i x)))
      _ = k*k := by simp [size i _ (hA i)]
  have ecovers (i : Fin c) (S : Finset (Fin n)) (hS : S ∈ F i) :
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ s(x,y) ∈ E i := by
    obtain ⟨x, hxs, hxa⟩ := Finset.not_disjoint_iff.mp (inter i S (A i) hS (hA i))
    obtain ⟨y, hys, hyb⟩ := Finset.not_disjoint_iff.mp (inter i S (B i x) hS (hB i x))
    exact ⟨x, hxs, y, hys, fun h => hx i x (h ▸ hyb),
      Finset.mem_biUnion.mpr ⟨x, hxa, Finset.mem_image_of_mem _ hyb⟩⟩
  let Extra := Finset.univ.biUnion E
  let All := G.edgeFinset ∪ Extra
  let H := SimpleGraph.fromEdgeSet (All : Set (Sym2 (Fin n)))
  have hAll : H.edgeFinset.card ≤ n + c*(k*k) := by
    have hsub : H.edgeFinset ⊆ All := by
      intro e he
      induction e using Sym2.ind
      exact ((fromEdgeSet_adj (s := (All : Set (Sym2 (Fin n))))).mp (mem_edgeFinset.mp he)).1
    calc
      H.edgeFinset.card ≤ All.card := Finset.card_le_card hsub
      _ ≤ G.edgeFinset.card + Extra.card := Finset.card_union_le _ _
      _ ≤ n + c*(k*k) := by
        gcongr
        calc
          Extra.card ≤ ∑ i : Fin c, (E i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin c, k*k := Finset.sum_le_sum fun i _ => ecard i
          _ = c*(k*k) := by simp
  have hf : Hᶜ.CliqueFree k := by
    intro S hS
    have hInd : H.IsIndepSet (S : Set (Fin n)) := (isClique_compl (G := H)).mp hS.1
    have hG : G ≤ H := by
      intro x y hxy
      exact (fromEdgeSet_adj (s := (All : Set (Sym2 (Fin n))))).mpr ⟨Finset.mem_union_left _ (mem_edgeFinset.mpr hxy), hxy.ne⟩
    obtain ⟨i, hi⟩ := cover S hS.2 (fun a ha b hb hne hab => hInd ha hb hne (hG hab))
    obtain ⟨x, hxS, y, hyS, hxy, he⟩ := ecovers i S hi
    exact hInd hxS hyS hxy ((fromEdgeSet_adj (s := (All : Set (Sym2 (Fin n))))).mpr ⟨
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩), hxy⟩)
  have hx : n + c*(k*k) ≤ n * (k*k+1) := by
    rw [Nat.mul_succ, add_comm]
    gcongr
  have hf' : Hᶜ.CliqueFree (k-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  convert sparse_clique_free H hn hf' (hAll.trans hx) using 1
  ring

end OMA.P_arxiv_2610_17884_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_17884_R1_H2_R1.H1 := by
  intro n k c G F hn hk hc hg hsize hinter hs hcover
  exact OMA.P_arxiv_2610_17884_R1_H2_R1_H1.bound G hk hn hg hc F hsize hinter hs hcover
