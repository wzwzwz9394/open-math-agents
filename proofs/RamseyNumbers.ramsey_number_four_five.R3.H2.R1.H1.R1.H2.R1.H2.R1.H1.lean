import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1



/-! Eliminate the perfect-matching A case by counting common neighbors. -/
namespace RamseyMatching
open Finset SimpleGraph

private abbrev X := Fin 8
private abbrev Y := Fin 16

private def matching : SimpleGraph X where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def first (k : Fin 4) : X := ⟨2*k.val, by omega⟩
private def second (k : Fin 4) : X := ⟨2*k.val+1, by omega⟩

private theorem first_class (k : Fin 4) : (first k).val / 2 = k.val := by
  change 2*k.val/2=k.val
  omega

private theorem second_class (k : Fin 4) : (second k).val / 2 = k.val := by
  change (2*k.val+1)/2=k.val
  omega

private theorem matching_glue (B : SimpleGraph Y) (D : X → Finset Y)
    (hB : Bᶜ.CliqueFree 4)
    (hcover : ∀ (S : Finset X) (T : Finset Y),
      matchingᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) :
    ∃ (S : Finset X) (T : Finset Y),
      matching.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧
      ∀ i ∈ S, T ⊆ D i := by
  classical
  by_contra h
  let common (k : Fin 4) := D (first k) ∩ D (second k)
  have few (k : Fin 4) : (common k).card ≤ 3 := by
    by_contra! hlarge
    apply hB.mono (show 4 ≤ (common k).card by omega) (common k)
    refine ⟨?_,rfl⟩
    intro y hy z hz hyz
    refine ⟨hyz,fun hyz' => ?_⟩
    apply h
    have hpair : first k ≠ second k := by
      intro e
      have e' := congrArg Fin.val e
      change 2*k.val = 2*k.val+1 at e'
      omega
    have hA : matching.Adj (first k) (second k) :=
      ⟨hpair, by rw [first_class,second_class]⟩
    refine ⟨{first k,second k},{y,z},?_,?_,by simp [hpair,hyz],?_⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using (matching.isClique_pair).mpr (fun _ => hA)
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using (B.isClique_pair).mpr (fun _ => hyz')
    · have h1 := Finset.mem_inter.mp hy
      have h2 := Finset.mem_inter.mp hz
      simp [Finset.insert_subset_iff,h1.1,h1.2,h2.1,h2.2]
  have covered : ∀ y : Y, ∃ k : Fin 4, y ∈ common k := by
    intro y
    by_contra! hy
    let f (k : Fin 4) : X := if y ∈ D (first k) then second k else first k
    have fc (k : Fin 4) : (f k).val/2 = k.val := by
      by_cases h : y ∈ D (first k)
      · simp [f,h,second_class]
      · simp [f,h,first_class]
    have hn (k : Fin 4) : y ∉ D (f k) := by
      by_cases hd : y ∈ D (first k)
      · simp only [f,if_pos hd]
        exact fun hs => hy k (Finset.mem_inter.mpr ⟨hd,hs⟩)
      · simpa [f,hd] using hd
    have inj : Function.Injective f := by
      intro i j h
      apply Fin.ext
      rw [← fc i,← fc j,h]
    let S := (univ : Finset (Fin 4)).map ⟨f,inj⟩
    have hi : matchingᶜ.IsClique (S : Set X) := by
      intro u hu v hv hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
      refine ⟨hne,fun ha => ?_⟩
      have same := ha.2
      change (f i).val / 2 = (f j).val / 2 at same
      rw [fc,fc] at same
      exact hne (congrArg f (Fin.ext same))
    obtain ⟨i,hi',j,hj,hij⟩ := hcover S {y} hi (by simp) (by simp [S])
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi'
    rw [Finset.mem_singleton.mp hj] at hij
    exact hn k hij
  have eq : (univ : Finset (Fin 4)).biUnion common = (univ : Finset Y) := by
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨k,hk⟩ := covered y
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hk⟩
  have hc := Finset.card_biUnion_le (s := (univ : Finset (Fin 4))) (t := common)
  rw [eq,Finset.card_univ,Fintype.card_fin] at hc
  have H := Finset.sum_le_sum (s := (univ : Finset (Fin 4)))
    (fun k _ => few k)
  simp at H
  omega

end RamseyMatching




/-! Relabel a gluing instance by graph automorphisms. -/

namespace RamseyGlue
open Finset SimpleGraph

private abbrev X := Fin 8
private abbrev Y := Fin 16

private def pull {A A' : SimpleGraph X} {B B' : SimpleGraph Y}
    (p : A ≃g A') (q : B ≃g B') (D : X → Finset Y) (i : X) : Finset Y :=
  (D (p i)).map q.symm.toEmbedding.toEmbedding

private theorem mem_pull {A A' : SimpleGraph X} {B B' : SimpleGraph Y}
    (p : A ≃g A') (q : B ≃g B') (D : X → Finset Y) (i : X) (j : Y) :
    j ∈ pull p q D i ↔ q j ∈ D (p i) := by
  change j ∈ (D (p i)).map q.symm.toEmbedding.toEmbedding ↔ _
  constructor
  · rintro hj
    obtain ⟨k, hk, e⟩ := Finset.mem_map.mp hj
    change q.symm k = j at e
    simpa [← e] using hk
  · intro hj
    exact Finset.mem_map.mpr ⟨q j, hj, q.symm_apply_apply j⟩

private theorem pull_comp {A : SimpleGraph X} {B : SimpleGraph Y}
    (p p' : A ≃g A) (q q' : B ≃g B) (D : X → Finset Y) :
    pull p' q' (pull p q D) = pull (p.comp p') (q.comp q') D := by
  funext i
  ext j
  simp only [mem_pull]
  rfl

private theorem orbit_min {A : SimpleGraph X} {B : SimpleGraph Y}
    (measure : (X → Finset Y) → Nat) (D : X → Finset Y) :
    ∃ p : A ≃g A, ∃ q : B ≃g B, ∀ (p' : A ≃g A) (q' : B ≃g B),
      measure (pull p q D) ≤ measure (pull p' q' (pull p q D)) := by
  classical
  let P (n : Nat) := ∃ p : A ≃g A, ∃ q : B ≃g B, measure (pull p q D) = n
  have hex : ∃ n, P n := ⟨_, SimpleGraph.Iso.refl, SimpleGraph.Iso.refl, rfl⟩
  obtain ⟨p, q, hpq⟩ := Nat.find_spec hex
  refine ⟨p, q, fun p' q' => ?_⟩
  rw [hpq, pull_comp]
  exact Nat.find_min' hex ⟨p.comp p', q.comp q', rfl⟩

private theorem map_clique {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) {S : Finset V} (hS : G.IsClique ↑S) :
    H.IsClique ↑(S.map e.toEmbedding) := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  exact e.map_adj_iff.mpr (hS hi hj (fun eq => hab (congrArg e eq)))

private theorem pulled_row {A A' : SimpleGraph X} {B B' : SimpleGraph Y}
    (p : A ≃g A') (q : B ≃g B') (D : X → Finset Y)
    (h : ∀ i, ∃ T, B'ᶜ.IsNClique 3 T ∧ Disjoint T (D i)) :
    ∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (pull p q D i) := by
  intro i
  obtain ⟨T, hT, hd⟩ := h (p i)
  refine ⟨T.map q.symm.toEmbedding.toEmbedding, ⟨?_, by simpa using hT.card_eq⟩, ?_⟩
  · exact map_clique (Embedding.complEquiv q.symm.toEmbedding) hT.isClique
  · rw [Finset.disjoint_left]
    intro j hj hDj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    have h := (mem_pull p q D i (q.symm k)).mp hDj
    exact Finset.disjoint_left.mp hd hk (by simpa using h)

private theorem pulled_cover {A A' : SimpleGraph X} {B B' : SimpleGraph Y}
    (p : A ≃g A') (q : B ≃g B') (D : X → Finset Y)
    (h : ∀ (S : Finset X) (T : Finset Y), A'ᶜ.IsClique ↑S →
      B'ᶜ.IsClique ↑T → 5 ≤ S.card + T.card → ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) :
    ∀ (S : Finset X) (T : Finset Y), Aᶜ.IsClique ↑S →
      Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card → ∃ i ∈ S, ∃ j ∈ T, j ∈ pull p q D i := by
  intro S T hS hT hcard
  obtain ⟨i, hi, j, hj, hD⟩ := h (S.map p.toEmbedding.toEmbedding)
    (T.map q.toEmbedding.toEmbedding) (map_clique (Embedding.complEquiv p.toEmbedding) hS)
    (map_clique (Embedding.complEquiv q.toEmbedding) hT) (by simpa using hcard)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
  exact ⟨u, hu, v, hv, (mem_pull p q D u v).mpr hD⟩

private theorem pull_red {A A' : SimpleGraph X} {B B' : SimpleGraph Y}
    (p : A ≃g A') (q : B ≃g B') (D : X → Finset Y)
    (h : ∃ (S : Finset X) (T : Finset Y), A.IsClique ↑S ∧ B.IsClique ↑T ∧
      4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ pull p q D i) :
    ∃ (S : Finset X) (T : Finset Y), A'.IsClique ↑S ∧ B'.IsClique ↑T ∧
      4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i := by
  obtain ⟨S, T, hS, hT, hcard, hD⟩ := h
  refine ⟨S.map p.toEmbedding.toEmbedding, T.map q.toEmbedding.toEmbedding,
    map_clique p.toEmbedding hS, map_clique q.toEmbedding hT, by simpa using hcard, ?_⟩
  intro i hi j hj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
  exact (mem_pull p q D u v).mp (hD u hu hv)

end RamseyGlue


open Finset SimpleGraph

private def A0 : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ (2167296 : Nat).testBit ((max i.val j.val)*(max i.val j.val-1)/2+min i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm,by simpa only [max_comm j.val i.val,min_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def bRows : Array Nat := #[63584, 53976, 46424, 44198, 52006, 52249, 45575, 7946, 26260, 10706, 20908, 12985, 19655, 19277, 13619, 127]

private def B0 : SimpleGraph (Fin 16) where
  Adj i j := i ≠ j ∧ bRows[min i.val j.val]!.testBit (max i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm,by simpa only [max_comm j.val i.val,min_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

local instance : DecidableRel RamseyMatching.matching.Adj := by
  intro (i : Fin 8) (j : Fin 8)
  change Decidable (i ≠ j ∧ i.val / 2 = j.val / 2)
  infer_instance

local instance : DecidableRel A0.Adj := by
  intro i j
  unfold A0
  infer_instance

local instance : DecidableRel B0.Adj := by
  intro i j
  unfold B0
  infer_instance

private def order (i : Fin 8) : Fin 8 := (#[0,7,1,6,2,5,3,4] : Array (Fin 8))[i.val]!

private noncomputable def relabel : RamseyMatching.matching ≃g A0 where
  toEquiv := Equiv.ofBijective order (by decide)
  map_rel_iff' := by
    intro i j
    exact (show ∀ i j, A0.Adj (order i) (order j) ↔ RamseyMatching.matching.Adj i j by decide) i j

private def noFour (i j k l : Fin 16) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l →
    ¬ (B0ᶜ.Adj i j ∧ B0ᶜ.Adj i k ∧ B0ᶜ.Adj i l ∧
       B0ᶜ.Adj j k ∧ B0ᶜ.Adj j l ∧ B0ᶜ.Adj k l)

local instance (i j k l : Fin 16) : Decidable (noFour i j k l) := by
  unfold noFour
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall0 : ∀ j k l, noFour 0 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall1 : ∀ j k l, noFour 1 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall2 : ∀ j k l, noFour 2 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall3 : ∀ j k l, noFour 3 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall4 : ∀ j k l, noFour 4 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall5 : ∀ j k l, noFour 5 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall6 : ∀ j k l, noFour 6 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall7 : ∀ j k l, noFour 7 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall8 : ∀ j k l, noFour 8 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall9 : ∀ j k l, noFour 9 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall10 : ∀ j k l, noFour 10 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall11 : ∀ j k l, noFour 11 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall12 : ∀ j k l, noFour 12 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall13 : ∀ j k l, noFour 13 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall14 : ∀ j k l, noFour 14 j k l := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bSmall15 : ∀ j k l, noFour 15 j k l := by decide +kernel


private theorem bSmall (i : Fin 16) : ∀ j k l, noFour i j k l := by
  fin_cases i
  · exact bSmall0
  · exact bSmall1
  · exact bSmall2
  · exact bSmall3
  · exact bSmall4
  · exact bSmall5
  · exact bSmall6
  · exact bSmall7
  · exact bSmall8
  · exact bSmall9
  · exact bSmall10
  · exact bSmall11
  · exact bSmall12
  · exact bSmall13
  · exact bSmall14
  · exact bSmall15


private theorem lengthFour {α : Type} (L : List α) (h : L.length = 4) :
    ∃ a b c d, L = [a,b,c,d] := by
  cases L with
  | nil => simp at h
  | cons a L =>
    cases L with
    | nil => simp at h
    | cons b L =>
      cases L with
      | nil => simp at h
      | cons c L =>
        cases L with
        | nil => simp at h
        | cons d L =>
          cases L with
          | nil => exact ⟨a,b,c,d,rfl⟩
          | cons e L => simp at h

private theorem bNoFour : B0ᶜ.CliqueFree 4 := by
  intro s hs
  let L := (List.finRange 16).filter (· ∈ s)
  have hs' : L.toFinset = s := by ext i; simp [L]
  have hn : L.Nodup := (List.nodup_finRange 16).filter _
  have hlen : L.length = 4 := by rw [← List.toFinset_card_of_nodup hn,hs',hs.card_eq]
  obtain ⟨i,j,k,l,he⟩ := lengthFour L hlen
  have distinct : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    simpa [he,List.nodup_cons,and_assoc] using hn
  have mem {x} (hx : x ∈ [i,j,k,l]) : x ∈ s := by
    rw [← hs',List.mem_toFinset,he]
    exact hx
  have hi : i ∈ s := mem (by simp)
  have hj : j ∈ s := mem (by simp)
  have hk : k ∈ s := mem (by simp)
  have hl : l ∈ s := mem (by simp)
  exact bSmall i j k l distinct
    ⟨hs.isClique hi hj distinct.1, hs.isClique hi hk distinct.2.1,
      hs.isClique hi hl distinct.2.2.1, hs.isClique hj hk distinct.2.2.2.1,
      hs.isClique hj hl distinct.2.2.2.2.1, hs.isClique hk hl distinct.2.2.2.2.2⟩

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a ha D _ hcover
  have eq : a = 2167296 := by simpa using ha
  subst a
  change ∀ (S : Finset (Fin 8)) (T : Finset (Fin 16)), A0ᶜ.IsClique ↑S → B0ᶜ.IsClique ↑T →
    5 ≤ S.card + T.card → ∃ i ∈ S, ∃ j ∈ T, j ∈ D i at hcover
  change ∃ (S : Finset (Fin 8)) (T : Finset (Fin 16)), A0.IsClique ↑S ∧ B0.IsClique ↑T ∧
    4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i
  exact RamseyGlue.pull_red relabel SimpleGraph.Iso.refl D (RamseyMatching.matching_glue B0 _
    bNoFour (RamseyGlue.pulled_cover relabel SimpleGraph.Iso.refl D hcover))
