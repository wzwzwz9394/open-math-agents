import OMAStatements.S_bes_quadratic_12_edge_density
import Mathlib

namespace OMA.BESQUADRATIC12EDGEDENSITY

open OMA.S_bes_quadratic_12_edge_density

open OMA.S_bes_quadratic_12_edge_density

open Finset

abbrev Vx {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Fin n) := S.biUnion id

def Pr {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  S.biUnion (fun e => e.powersetCard 2)

def Adj {n : ℕ} (F : Finset (Finset (Fin n))) (a b : Finset (Fin n)) : Prop :=
  a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ 2 ≤ (a ∩ b).card

inductive Conn {n : ℕ} (F : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) → Prop
  | base : e ∈ F → Conn F e {e}
  | step (S : Finset (Finset (Fin n))) (a b : Finset (Fin n)) :
      Conn F e S → a ∈ S → b ∉ S → Adj F a b → Conn F e (insert b S)

theorem conn_mem {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (h : Conn F e S) : e ∈ S ∧ S ⊆ F := by
  induction h with
  | base he => exact ⟨mem_singleton_self e, by simpa using he⟩
  | step S a b _ _ _ hab ih =>
    refine ⟨mem_insert_of_mem ih.1, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hab.2.1
    · exact ih.2 hx

theorem vx_insert_le {n : ℕ} (S : Finset (Finset (Fin n))) (a b : Finset (Fin n)) (ha : a ∈ S)
    (hb : b.card = 3) (hab : 2 ≤ (a ∩ b).card) : (Vx (insert b S)).card ≤ (Vx S).card + 1 := by
  have haV : a ⊆ Vx S := subset_biUnion_of_mem id ha
  have e1 : Vx (insert b S) = Vx S ∪ (b \ Vx S) := by
    rw [Vx, biUnion_insert, id, union_comm, union_sdiff_self_eq_union]
  have h1 : (b \ Vx S).card ≤ (b \ a).card := card_le_card (sdiff_subset_sdiff (subset_refl b) haV)
  have h2 := card_sdiff_add_card_inter b a
  rw [inter_comm] at h2
  rw [e1]
  have h3 := card_union_le (Vx S) (b \ Vx S)
  omega

theorem conn_vx {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (hF : ∀ e ∈ F, e.card = 3) (h : Conn F e S) :
    (Vx S).card ≤ S.card + 2 := by
  induction h with
  | base he => simp [Vx, hF e he]
  | step S a b _ ha hb hab ih =>
    have h1 := vx_insert_le S a b ha (hF b hab.2.1) hab.2.2.2
    rw [card_insert_of_notMem hb]
    omega

theorem conn_card {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (hF : Allowed F) (h : Conn F e S) : S.card ≤ 11 := by
  induction h with
  | base he => simp
  | step S a b hS ha hb hab ih =>
    have hc : Conn F e (insert b S) := Conn.step S a b hS ha hb hab
    have h1 := conn_vx hF.1 hc
    have h2 : (insert b S).card = S.card + 1 := card_insert_of_notMem hb
    by_contra hlt
    have h3 : (insert b S).card = 12 := by omega
    have h4 := hF.2 (insert b S) (conn_mem hc).2 h3
    have h5 : (Vx (insert b S)).card = ((insert b S).biUnion id).card := rfl
    omega

theorem conn_sub {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (h : Conn F e S) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ S.card) :
    ∃ T, T ⊆ S ∧ Conn F e T ∧ T.card = t := by
  induction h with
  | base he =>
    refine ⟨{e}, subset_refl _, Conn.base he, ?_⟩
    simp at h2
    simp
    omega
  | step S a b hS ha hb hab ih =>
    have h3 : (insert b S).card = S.card + 1 := card_insert_of_notMem hb
    by_cases h4 : t = S.card + 1
    · exact ⟨insert b S, subset_refl _, Conn.step S a b hS ha hb hab, by omega⟩
    · obtain ⟨T, hT, hc, hcard⟩ := ih (by omega)
      exact ⟨T, hT.trans (subset_insert b S), hc, hcard⟩

theorem conn_small {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (hF : ∀ e ∈ F, e.card = 3) (h : Conn F e S) (h2 : S.card ≤ 2) :
    S.card + 2 ≤ (Vx S).card := by
  induction h with
  | base he => simp [Vx, hF e he]
  | step S a b hS ha hb hab ih =>
    have h3 : (insert b S).card = S.card + 1 := card_insert_of_notMem hb
    have h4 : 0 < S.card := card_pos.mpr ⟨a, ha⟩
    have haF : a ∈ F := (conn_mem hS).2 ha
    have h5 : a ∪ b ⊆ Vx (insert b S) := by
      apply union_subset
      · exact subset_biUnion_of_mem id (mem_insert_of_mem ha)
      · exact subset_biUnion_of_mem id (mem_insert_self b S)
    have h6 : 4 ≤ (a ∪ b).card := by
      by_contra hlt
      have h7 : (a ∪ b).card ≤ 3 := by omega
      have h8 : a ∪ b = a := (eq_of_subset_of_card_le subset_union_left (by rw [hF a haF]; exact h7)).symm
      have h9 : b ⊆ a := by rw [← h8]; exact subset_union_right
      have h10 : b = a := eq_of_subset_of_card_le h9 (by rw [hF a haF, hF b hab.2.1])
      exact hab.2.2.1 h10.symm
    have h11 := card_le_card h5
    omega

theorem conn_pr {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (hF : ∀ e ∈ F, e.card = 3) (h : Conn F e S) :
    2 * (Vx S).card ≤ (Pr S).card + 3 := by
  induction h with
  | base he =>
    have h1 : (Pr ({e} : Finset (Finset (Fin n)))).card = 3 := by
      simp [Pr, card_powersetCard, hF e he]
    have h2 : (Vx ({e} : Finset (Finset (Fin n)))).card = 3 := by simp [Vx, hF e he]
    omega
  | step S a b hS ha hb hab ih =>
    have haV : a ⊆ Vx S := subset_biUnion_of_mem id ha
    have hsub : Pr S ⊆ Pr (insert b S) := biUnion_subset_biUnion_of_subset_left _ (subset_insert b S)
    by_cases hbV : b ⊆ Vx S
    · have e1 : Vx (insert b S) = Vx S := by
        rw [Vx, biUnion_insert, id]
        exact union_eq_right.mpr hbV
      rw [e1]
      have := card_le_card hsub
      omega
    · obtain ⟨x, hxb, hxV⟩ := not_subset.mp hbV
      have h1 := vx_insert_le S a b ha (hF b hab.2.1) hab.2.2.2
      let Q : Finset (Finset (Fin n)) := (a ∩ b).image (fun y => ({x, y} : Finset (Fin n)))
      have hQcard : Q.card = (a ∩ b).card := by
        apply card_image_of_injOn
        intro y hy y' hy' hyy
        have hyx : y ≠ x := fun h => hxV (h ▸ haV (mem_inter.mp hy).1)
        have hy'x : y' ≠ x := fun h => hxV (h ▸ haV (mem_inter.mp hy').1)
        have hyy' : ({x, y} : Finset (Fin n)) = {x, y'} := hyy
        have h3 : y ∈ ({x, y'} : Finset (Fin n)) := by
          have h4 : y ∈ ({x, y} : Finset (Fin n)) := by simp
          rw [hyy'] at h4
          exact h4
        simp at h3
        rcases h3 with h3 | h3
        · exact absurd h3 hyx
        · exact h3
      have hQ1 : Q ⊆ Pr (insert b S) := by
        intro q hq
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
        have hyx : x ≠ y := fun h => hxV (h ▸ haV (mem_inter.mp hy).1)
        refine mem_biUnion.mpr ⟨b, mem_insert_self b S, mem_powersetCard.mpr ⟨?_, card_pair hyx⟩⟩
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hxb
        · rw [mem_singleton.mp hz]; exact (mem_inter.mp hy).2
      have hQ2 : Disjoint Q (Pr S) := by
        rw [disjoint_left]
        intro q hq hq2
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
        obtain ⟨c, hc, hqc⟩ := mem_biUnion.mp hq2
        have hxc : x ∈ c := (mem_powersetCard.mp hqc).1 (by simp)
        exact hxV (mem_biUnion.mpr ⟨c, hc, hxc⟩)
      have h5 : (Q ∪ Pr S).card ≤ (Pr (insert b S)).card := card_le_card (union_subset hQ1 hsub)
      rw [card_union_of_disjoint hQ2, hQcard] at h5
      have := hab.2.2.2
      omega

theorem adj_symm {n : ℕ} {F : Finset (Finset (Fin n))} {a b : Finset (Fin n)} (h : Adj F a b) :
    Adj F b a := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [inter_comm]; exact h.2.2.2⟩

def Reach {n : ℕ} (F : Finset (Finset (Fin n))) (a b : Finset (Fin n)) : Prop :=
  Relation.ReflTransGen (Adj F) a b

theorem reach_symm {n : ℕ} {F : Finset (Finset (Fin n))} {a b : Finset (Fin n)} (h : Reach F a b) :
    Reach F b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem conn_reach {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {S : Finset (Finset (Fin n))} (h : Conn F e S) : ∀ b ∈ S, Reach F e b := by
  induction h with
  | base he =>
    intro b hb
    rw [mem_singleton.mp hb]
    exact Relation.ReflTransGen.refl
  | step S a b _ ha _ hab ih =>
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact (ih a ha).tail hab
    · exact ih c hc

theorem exists_closed {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)} (hF : Allowed F)
    (he : e ∈ F) : ∃ S, Conn F e S ∧ ∀ a ∈ S, ∀ b, Adj F a b → b ∈ S := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ S, Conn F e S ∧ k ≤ S.card := by
    intro k
    induction k with
    | zero => exact ⟨{e}, Conn.base he, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨S, hS, hk⟩ := ih
      obtain ⟨a, ha, b, hab, hb⟩ := hcon S hS
      exact ⟨insert b S, Conn.step S a b hS ha hb hab, by rw [card_insert_of_notMem hb]; omega⟩
  obtain ⟨S, hS, hk⟩ := key 12
  have := conn_card hF hS
  omega

open Classical in
noncomputable def comp {n : ℕ} (F : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) := F.filter (fun b => Reach F e b)

theorem mem_comp {n : ℕ} {F : Finset (Finset (Fin n))} {e b : Finset (Fin n)} :
    b ∈ comp F e ↔ b ∈ F ∧ Reach F e b := by
  classical
  simp [comp]

theorem comp_eq {n : ℕ} {F : Finset (Finset (Fin n))} {e b : Finset (Fin n)} (h : Reach F e b) :
    comp F b = comp F e := by
  ext c
  rw [mem_comp, mem_comp]
  exact ⟨fun ⟨hc, hr⟩ => ⟨hc, h.trans hr⟩, fun ⟨hc, hr⟩ => ⟨hc, (reach_symm h).trans hr⟩⟩

theorem conn_comp {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)} (hF : Allowed F)
    (he : e ∈ F) : Conn F e (comp F e) := by
  obtain ⟨S, hS, hcl⟩ := exists_closed hF he
  have e1 : comp F e = S := by
    ext b
    rw [mem_comp]
    constructor
    · rintro ⟨hbF, hr⟩
      clear hbF
      induction hr with
      | refl => exact (conn_mem hS).1
      | tail _ hbc ih => exact hcl _ ih _ hbc
    · intro hb
      exact ⟨(conn_mem hS).2 hb, conn_reach hS b hb⟩
  rw [e1]
  exact hS

theorem comp_disjoint {n : ℕ} {F : Finset (Finset (Fin n))} {e e' : Finset (Fin n)}
    (hne : comp F e ≠ comp F e') : Disjoint (comp F e) (comp F e') := by
  rw [disjoint_left]
  intro a ha ha'
  exact hne ((comp_eq (mem_comp.mp ha).2).symm.trans (comp_eq (mem_comp.mp ha').2))

theorem union_card_common {α : Type} [DecidableEq α] (A B : Finset α) (w : α) (hA : w ∈ A)
    (hB : w ∈ B) : (A ∪ B).card + 1 ≤ A.card + B.card := by
  have h1 := card_union_add_card_inter A B
  have h2 : 0 < (A ∩ B).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hA, hB⟩⟩
  omega

theorem kill {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Allowed F) (G : Finset (Finset (Fin n)))
    (hGF : G ⊆ F) (w : Fin n) (hw : w ∈ Vx G) (hG : (Vx G).card ≤ G.card + 1) (hG11 : G.card ≤ 11)
    (e : Finset (Fin n)) (hwc : w ∈ Vx (comp F e)) (hdis : Disjoint G (comp F e))
    (h12 : 12 ≤ G.card + (comp F e).card) : False := by
  obtain ⟨ew, hewc, hwew⟩ := mem_biUnion.mp hwc
  have hr := mem_comp.mp hewc
  have hce : comp F ew = comp F e := comp_eq hr.2
  have hconn : Conn F ew (comp F e) := hce ▸ conn_comp hF hr.1
  obtain ⟨T, hTc, hT, hTcard⟩ := conn_sub hconn (12 - G.card) (by omega) (by omega)
  have hwT : w ∈ Vx T := mem_biUnion.mpr ⟨ew, (conn_mem hT).1, hwew⟩
  have hTv := conn_vx hF.1 hT
  have hdis' : Disjoint G T := disjoint_of_subset_right hTc hdis
  have hcard : (G ∪ T).card = 12 := by rw [card_union_of_disjoint hdis']; omega
  have hsub : G ∪ T ⊆ F := union_subset hGF (conn_mem hT).2
  have h15 := hF.2 (G ∪ T) hsub hcard
  have hV : ((G ∪ T).biUnion id) = Vx G ∪ Vx T := union_biUnion
  rw [hV] at h15
  have := union_card_common (Vx G) (Vx T) w hw hwT
  omega

theorem merge {n : ℕ} (G c : Finset (Finset (Fin n))) (w : Fin n) (hw : w ∈ Vx G)
    (hG : (Vx G).card ≤ G.card + 1) (hwc : w ∈ Vx c) (hc : (Vx c).card ≤ c.card + 1)
    (hdis : Disjoint G c) : w ∈ Vx (G ∪ c) ∧ (Vx (G ∪ c)).card ≤ (G ∪ c).card + 1 := by
  have hV : Vx (G ∪ c) = Vx G ∪ Vx c := union_biUnion
  rw [hV, card_union_of_disjoint hdis]
  have := union_card_common (Vx G) (Vx c) w hw hwc
  exact ⟨mem_union_left _ hw, by omega⟩

theorem comp_sub {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)} : comp F e ⊆ F :=
  fun _ hb => (mem_comp.mp hb).1

theorem four_false {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Allowed F) (w : Fin n)
    (e1 e2 e3 e4 : Finset (Fin n)) (h1 : e1 ∈ F) (h2 : e2 ∈ F) (h3 : e3 ∈ F) (h4 : e4 ∈ F)
    (n12 : comp F e1 ≠ comp F e2) (n13 : comp F e1 ≠ comp F e3) (n14 : comp F e1 ≠ comp F e4)
    (n23 : comp F e2 ≠ comp F e3) (n24 : comp F e2 ≠ comp F e4) (n34 : comp F e3 ≠ comp F e4)
    (w1 : w ∈ Vx (comp F e1)) (w2 : w ∈ Vx (comp F e2)) (w3 : w ∈ Vx (comp F e3))
    (w4 : w ∈ Vx (comp F e4))
    (d1 : (Vx (comp F e1)).card ≤ (comp F e1).card + 1)
    (d2 : (Vx (comp F e2)).card ≤ (comp F e2).card + 1)
    (d3 : (Vx (comp F e3)).card ≤ (comp F e3).card + 1)
    (d4 : (Vx (comp F e4)).card ≤ (comp F e4).card + 1) : False := by
  have big : ∀ e ∈ F, (Vx (comp F e)).card ≤ (comp F e).card + 1 → 3 ≤ (comp F e).card := by
    intro e he hd
    by_contra hlt
    have := conn_small hF.1 (conn_comp hF he) (by omega)
    omega
  have b1 := big e1 h1 d1
  have b2 := big e2 h2 d2
  have b3 := big e3 h3 d3
  have b4 := big e4 h4 d4
  have c1 := conn_card hF (conn_comp hF h1)
  by_cases k2 : 12 ≤ (comp F e1).card + (comp F e2).card
  · exact kill hF (comp F e1) comp_sub w w1 d1 c1 e2 w2 (comp_disjoint n12) k2
  have m2 := merge (comp F e1) (comp F e2) w w1 d1 w2 d2 (comp_disjoint n12)
  have s2 : (comp F e1 ∪ comp F e2).card = (comp F e1).card + (comp F e2).card :=
    card_union_of_disjoint (comp_disjoint n12)
  have dj3 : Disjoint (comp F e1 ∪ comp F e2) (comp F e3) :=
    disjoint_union_left.mpr ⟨comp_disjoint n13, comp_disjoint n23⟩
  by_cases k3 : 12 ≤ (comp F e1 ∪ comp F e2).card + (comp F e3).card
  · exact kill hF _ (union_subset comp_sub comp_sub) w m2.1 m2.2 (by omega) e3 w3 dj3 k3
  have m3 := merge (comp F e1 ∪ comp F e2) (comp F e3) w m2.1 m2.2 w3 d3 dj3
  have s3 : (comp F e1 ∪ comp F e2 ∪ comp F e3).card =
      (comp F e1 ∪ comp F e2).card + (comp F e3).card := card_union_of_disjoint dj3
  have dj4 : Disjoint (comp F e1 ∪ comp F e2 ∪ comp F e3) (comp F e4) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨comp_disjoint n14, comp_disjoint n24⟩,
      comp_disjoint n34⟩
  exact kill hF _ (union_subset (union_subset comp_sub comp_sub) comp_sub) w m3.1 m3.2 (by omega)
    e4 w4 dj4 (by omega)

theorem upper_nat {n : ℕ} (F : Finset (Finset (Fin n))) (hF : Allowed F) :
    46 * F.card ≤ 11 * n ^ 2 + 506 * n := by
  classical
  have hpart : F.card = ∑ c ∈ F.image (comp F), c.card := by
    rw [card_eq_sum_card_image (comp F) F]
    apply sum_congr rfl
    intro c hc
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    congr 1
    ext a
    rw [mem_filter, mem_comp]
    constructor
    · rintro ⟨haF, hac⟩
      have h1 : a ∈ comp F a := mem_comp.mpr ⟨haF, Relation.ReflTransGen.refl⟩
      rw [hac] at h1
      exact mem_comp.mp h1
    · rintro ⟨haF, hr⟩
      exact ⟨haF, comp_eq hr⟩
  have hpairs : ∑ c ∈ F.image (comp F), (Pr c).card ≤ n.choose 2 := by
    have hdisj : ∀ c ∈ F.image (comp F), ∀ c' ∈ F.image (comp F), c ≠ c' →
        Disjoint (Pr c) (Pr c') := by
      intro c hc c' hc' hne
      obtain ⟨e, he, rfl⟩ := mem_image.mp hc
      obtain ⟨e', he', rfl⟩ := mem_image.mp hc'
      rw [disjoint_left]
      intro π h1 h2
      obtain ⟨a, ha, hπa⟩ := mem_biUnion.mp h1
      obtain ⟨b, hb, hπb⟩ := mem_biUnion.mp h2
      have hπa' := mem_powersetCard.mp hπa
      have hπb' := mem_powersetCard.mp hπb
      have hab2 : 2 ≤ (a ∩ b).card := by
        rw [← hπa'.2]
        exact card_le_card (subset_inter hπa'.1 hπb'.1)
      have hra := mem_comp.mp ha
      have hrb := mem_comp.mp hb
      have hreach : Reach F a b := by
        by_cases hab : a = b
        · rw [hab]; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨hra.1, hrb.1, hab, hab2⟩
      exact hne ((comp_eq hra.2).symm.trans ((comp_eq hreach).symm.trans (comp_eq hrb.2)))
    rw [← card_biUnion hdisj]
    have hsub : (F.image (comp F)).biUnion Pr ⊆ powersetCard 2 (univ : Finset (Fin n)) := by
      intro π hπ
      obtain ⟨c, hc, h1⟩ := mem_biUnion.mp hπ
      obtain ⟨a, ha, hπa⟩ := mem_biUnion.mp h1
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hπa).2⟩
    have h3 := card_le_card hsub
    rwa [card_powersetCard, card_univ, Fintype.card_fin] at h3
  have hper : ∀ c ∈ F.image (comp F), 23 * c.card ≤
      11 * (Pr c).card + 253 * (if (Vx c).card ≤ c.card + 1 then 1 else 0) := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    have hconn := conn_comp hF he
    have h1 := conn_card hF hconn
    have h2 := conn_vx hF.1 hconn
    have h3 := conn_pr hF.1 hconn
    split_ifs with h <;> omega
  have hw3 : ∀ w : Fin n, (((F.image (comp F)).filter
      (fun c => (Vx c).card ≤ c.card + 1)).filter (fun c => w ∈ Vx c)).card ≤ 3 := by
    intro w
    by_contra hlt
    have h4 : 4 ≤ (((F.image (comp F)).filter
        (fun c => (Vx c).card ≤ c.card + 1)).filter (fun c => w ∈ Vx c)).card := by omega
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq h4
    obtain ⟨x1, hx1⟩ : t.Nonempty := card_pos.mp (by omega)
    have h3 : (t.erase x1).card = 3 := by rw [card_erase_of_mem hx1]; omega
    obtain ⟨x2, x3, x4, n23, n24, n34, het⟩ := card_eq_three.mp h3
    have m2 : x2 ∈ t.erase x1 := by rw [het]; simp
    have m3 : x3 ∈ t.erase x1 := by rw [het]; simp
    have m4 : x4 ∈ t.erase x1 := by rw [het]; simp
    have pp : ∀ x ∈ t, ∃ e ∈ F, x = comp F e ∧ w ∈ Vx (comp F e) ∧
        (Vx (comp F e)).card ≤ (comp F e).card + 1 := by
      intro x hx
      have hx' := mem_filter.mp (ht hx)
      have hx'' := mem_filter.mp hx'.1
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx''.1
      exact ⟨e, he, rfl, hx'.2, hx''.2⟩
    obtain ⟨e1, h1, rfl, w1, d1⟩ := pp x1 hx1
    obtain ⟨e2, h2, rfl, w2, d2⟩ := pp _ (mem_of_mem_erase m2)
    obtain ⟨e3, h3', rfl, w3, d3⟩ := pp _ (mem_of_mem_erase m3)
    obtain ⟨e4, h4', rfl, w4, d4⟩ := pp _ (mem_of_mem_erase m4)
    exact four_false hF w e1 e2 e3 e4 h1 h2 h3' h4' (ne_of_mem_erase m2).symm
      (ne_of_mem_erase m3).symm (ne_of_mem_erase m4).symm n23 n24 n34 w1 w2 w3 w4 d1 d2 d3 d4
  have hDn : ((F.image (comp F)).filter (fun c => (Vx c).card ≤ c.card + 1)).card ≤ n := by
    have hge : ∀ c ∈ (F.image (comp F)).filter (fun c => (Vx c).card ≤ c.card + 1),
        3 ≤ (Vx c).card := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := mem_image.mp (mem_filter.mp hc).1
      have h1 : e ⊆ Vx (comp F e) :=
        subset_biUnion_of_mem id (mem_comp.mpr ⟨he, Relation.ReflTransGen.refl⟩)
      have h2 := card_le_card h1
      rw [hF.1 e he] at h2
      exact h2
    have h1 := sum_le_sum hge
    rw [sum_const, smul_eq_mul] at h1
    have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (F.image (comp F)).filter (fun c => (Vx c).card ≤ c.card + 1))
      (t := (univ : Finset (Fin n))) (fun c w => w ∈ Vx c)
    simp only [bipartiteAbove, bipartiteBelow] at h2
    have h4 : ∀ c : Finset (Finset (Fin n)),
        ((univ : Finset (Fin n)).filter (fun w => w ∈ Vx c)) = Vx c := by
      intro c; ext w; simp
    simp only [h4] at h2
    have h3 := sum_le_sum (fun w (_ : w ∈ (univ : Finset (Fin n))) => hw3 w)
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h3
    omega
  have hsum : 23 * F.card ≤ 11 * n.choose 2 +
      253 * ((F.image (comp F)).filter (fun c => (Vx c).card ≤ c.card + 1)).card := by
    rw [hpart]
    have h1 := sum_le_sum hper
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_boole] at h1
    simp only [Nat.cast_id] at h1
    have h2 := Nat.mul_le_mul_left 11 hpairs
    omega
  have hch : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    calc 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ _
      _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = n ^ 2 := (sq n).symm
  linarith

theorem allowed_empty {n : ℕ} : Allowed (∅ : Finset (Finset (Fin n))) := by
  refine ⟨by simp, ?_⟩
  intro S hS hc
  rw [subset_empty.mp hS] at hc
  simp at hc

theorem f_bdd {n : ℕ} : BddAbove {k | ∃ F : Finset (Finset (Fin n)), Allowed F ∧ F.card = k} := by
  refine ⟨11 * n ^ 2 + 506 * n, ?_⟩
  rintro k ⟨F, hF, rfl⟩
  have := upper_nat F hF
  omega

theorem f_le {n : ℕ} : 46 * f n ≤ 11 * n ^ 2 + 506 * n := by
  have h : f n ≤ (11 * n ^ 2 + 506 * n) / 46 := by
    unfold f
    apply csSup_le
    · exact ⟨0, ∅, allowed_empty, card_empty⟩
    · rintro k ⟨F, hF, rfl⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have := upper_nat F hF
      omega
  have h2 := Nat.div_mul_le_self (11 * n ^ 2 + 506 * n) 46
  have h3 := Nat.mul_le_mul_right 46 h
  omega

theorem le_f {n : ℕ} (F : Finset (Finset (Fin n))) (hF : Allowed F) : F.card ≤ f n :=
  le_csSup f_bdd ⟨F, hF, rfl⟩

theorem exists_family {n : ℕ} (hn : 14 ≤ n) (M : ℕ) (hM12 : 12 ≤ M) (hMN : M ≤ n.choose 3) :
    ∃ (F : Finset (Finset (Fin n))) (b : ℕ), Allowed F ∧ M ≤ F.card + b ∧
      b * (n.choose 3).choose 12 ≤ n.choose 14 * Nat.choose 364 12 * M.choose 12 := by
  classical
  set T : Finset (Finset (Fin n)) := powersetCard 3 univ with hT
  have hTcard : T.card = n.choose 3 := by rw [hT, card_powersetCard, card_univ, Fintype.card_fin]
  set B : Finset (Finset (Finset (Fin n))) :=
    (powersetCard 12 T).filter (fun S => (S.biUnion id).card ≤ 14) with hB
  set P : Finset (Finset (Finset (Fin n))) := powersetCard M T with hP
  have hPcard : P.card = (n.choose 3).choose M := by rw [hP, card_powersetCard, hTcard]
  have hPne : P.Nonempty := by
    rw [← card_pos, hPcard]
    exact Nat.choose_pos hMN
  have hBcard : B.card ≤ n.choose 14 * Nat.choose 364 12 := by
    have hsub : B ⊆ (powersetCard 14 (univ : Finset (Fin n))).biUnion
        (fun W => powersetCard 12 (powersetCard 3 W)) := by
      intro S hS
      rw [hB, mem_filter, mem_powersetCard] at hS
      obtain ⟨⟨hST, hS12⟩, hS14⟩ := hS
      obtain ⟨W, hSW, -, hW⟩ := exists_subsuperset_card_eq (subset_univ (S.biUnion id)) hS14
        (by rw [card_univ, Fintype.card_fin]; exact hn)
      refine mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨subset_univ _, hW⟩,
        mem_powersetCard.mpr ⟨?_, hS12⟩⟩
      intro e he
      have he3 := (mem_powersetCard.mp (hST he)).2
      exact mem_powersetCard.mpr ⟨(subset_biUnion_of_mem id he).trans hSW, he3⟩
    have h143 : Nat.choose 14 3 = 364 := by decide
    calc B.card ≤ _ := card_le_card hsub
      _ ≤ ∑ W ∈ powersetCard 14 (univ : Finset (Fin n)),
            (powersetCard 12 (powersetCard 3 W)).card := card_biUnion_le
      _ = ∑ W ∈ powersetCard 14 (univ : Finset (Fin n)), Nat.choose 364 12 := by
          apply sum_congr rfl
          intro W hW
          rw [card_powersetCard, card_powersetCard, (mem_powersetCard.mp hW).2, h143]
      _ = n.choose 14 * Nat.choose 364 12 := by
          rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have hdc : ∑ F ∈ P, (B.filter (fun S => S ⊆ F)).card =
      ∑ S ∈ B, (P.filter (fun F => S ⊆ F)).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := B)
      (fun F S => S ⊆ F)
    simpa only [bipartiteAbove, bipartiteBelow] using h
  have hfib : ∀ S ∈ B, (P.filter (fun F => S ⊆ F)).card ≤ (n.choose 3 - 12).choose (M - 12) := by
    intro S hS
    rw [hB, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hST, hS12⟩, -⟩ := hS
    have h1 : (P.filter (fun F => S ⊆ F)).card ≤ (powersetCard (M - 12) (T \ S)).card := by
      apply card_le_card_of_injOn (fun F => F \ S)
      · intro F hF
        rw [mem_coe, mem_filter, hP, mem_powersetCard] at hF
        obtain ⟨⟨hFT, hFM⟩, hSF⟩ := hF
        rw [mem_coe, mem_powersetCard]
        refine ⟨sdiff_subset_sdiff hFT (subset_refl S), ?_⟩
        rw [card_sdiff_of_subset hSF, hFM, hS12]
      · intro F hF F' hF' heq
        rw [mem_coe, mem_filter] at hF hF'
        have h2 : (F \ S) ∪ S = (F' \ S) ∪ S := by
          have heq' : F \ S = F' \ S := heq
          rw [heq']
        rwa [sdiff_union_of_subset hF.2, sdiff_union_of_subset hF'.2] at h2
    rw [card_powersetCard, card_sdiff_of_subset hST, hTcard, hS12] at h1
    exact h1
  have hsum : ∑ F ∈ P, (B.filter (fun S => S ⊆ F)).card ≤
      B.card * (n.choose 3 - 12).choose (M - 12) := by
    rw [hdc]
    calc ∑ S ∈ B, (P.filter (fun F => S ⊆ F)).card
        ≤ ∑ S ∈ B, (n.choose 3 - 12).choose (M - 12) := sum_le_sum hfib
      _ = B.card * (n.choose 3 - 12).choose (M - 12) := by rw [sum_const, smul_eq_mul]
  obtain ⟨F, hFP, hF⟩ : ∃ F ∈ P, (B.filter (fun S => S ⊆ F)).card * P.card ≤
      ∑ F ∈ P, (B.filter (fun S => S ⊆ F)).card := by
    apply exists_le_of_sum_le hPne
    rw [← sum_mul, sum_const, smul_eq_mul]
    exact le_of_eq (mul_comm _ _)
  have hFP' := mem_powersetCard.mp hFP
  have hb : (B.filter (fun S => S ⊆ F)).card * (n.choose 3).choose 12 ≤ B.card * M.choose 12 := by
    have h1 : (B.filter (fun S => S ⊆ F)).card * (n.choose 3).choose M ≤
        B.card * (n.choose 3 - 12).choose (M - 12) := by
      rw [← hPcard]
      exact hF.trans hsum
    have h2 := Nat.choose_mul (n := n.choose 3) (k := M) (s := 12) hM12
    have h3 : 0 < (n.choose 3 - 12).choose (M - 12) := Nat.choose_pos (by omega)
    have h4 : (B.filter (fun S => S ⊆ F)).card * (n.choose 3).choose 12 *
        (n.choose 3 - 12).choose (M - 12) ≤
        B.card * M.choose 12 * (n.choose 3 - 12).choose (M - 12) := by
      calc (B.filter (fun S => S ⊆ F)).card * (n.choose 3).choose 12 *
            (n.choose 3 - 12).choose (M - 12)
          = (B.filter (fun S => S ⊆ F)).card * ((n.choose 3).choose M * M.choose 12) := by
            rw [h2]; ring
        _ = (B.filter (fun S => S ⊆ F)).card * (n.choose 3).choose M * M.choose 12 := by ring
        _ ≤ B.card * (n.choose 3 - 12).choose (M - 12) * M.choose 12 :=
            Nat.mul_le_mul_right _ h1
        _ = B.card * M.choose 12 * (n.choose 3 - 12).choose (M - 12) := by ring
    exact Nat.le_of_mul_le_mul_right h4 h3
  have hne : ∀ S ∈ B.filter (fun S => S ⊆ F), S.Nonempty := by
    intro S hS
    rw [mem_filter, hB, mem_filter, mem_powersetCard] at hS
    exact card_pos.mp (by omega)
  have hg : ∃ g : Finset (Finset (Fin n)) → Finset (Fin n), ∀ S, S.Nonempty → g S ∈ S := by
    refine ⟨fun S => if h : S.Nonempty then h.choose else ∅, ?_⟩
    intro S h
    simp only [dif_pos h]
    exact h.choose_spec
  obtain ⟨g, hg⟩ := hg
  refine ⟨F \ (B.filter (fun S => S ⊆ F)).image g, (B.filter (fun S => S ⊆ F)).card, ?_, ?_, ?_⟩
  · refine ⟨fun e he => (mem_powersetCard.mp (hFP'.1 (mem_sdiff.mp he).1)).2, ?_⟩
    intro S hS hS12
    by_contra hlt
    have hSF : S ⊆ F := hS.trans sdiff_subset
    have hSB : S ∈ B.filter (fun S => S ⊆ F) := by
      rw [mem_filter, hB, mem_filter, mem_powersetCard]
      exact ⟨⟨⟨hSF.trans hFP'.1, hS12⟩, by omega⟩, hSF⟩
    have h1 : g S ∈ (B.filter (fun S => S ⊆ F)).image g := mem_image_of_mem g hSB
    have h2 : g S ∈ S := hg S (hne S hSB)
    exact (mem_sdiff.mp (hS h2)).2 h1
  · have h1 : ((B.filter (fun S => S ⊆ F)).image g).card ≤ (B.filter (fun S => S ⊆ F)).card :=
      card_image_le
    have h2 := le_card_sdiff ((B.filter (fun S => S ⊆ F)).image g) F
    omega
  · exact hb.trans (Nat.mul_le_mul_right _ hBcard)

theorem real_chain (a b Nr Mr CN C14 C364 CM : ℝ) (ha : 38 ≤ a) (hb : 0 ≤ b)
    (h1 : Nr ^ 12 / 479001600 ≤ CN) (h2 : C14 ≤ a ^ 14 / 87178291200)
    (h3 : C364 ≤ 364 ^ 12 / 479001600) (h4 : CM ≤ Mr ^ 12 / 479001600)
    (h5 : b * CN ≤ C14 * C364 * CM) (hN : 153 / 1000 * a ^ 3 ≤ Nr)
    (hM : Mr ≤ 386 / 36100 * a ^ 2) (hM0 : 0 ≤ Mr) (hC364 : 0 ≤ C364) (hCM : 0 ≤ CM) :
    b ≤ a ^ 2 / 500 := by
  have ha0 : 0 < a := by linarith
  have e1 : b * (Nr ^ 12 / 479001600) ≤
      (a ^ 14 / 87178291200) * (364 ^ 12 / 479001600) * (Mr ^ 12 / 479001600) := by
    calc b * (Nr ^ 12 / 479001600) ≤ b * CN := mul_le_mul_of_nonneg_left h1 hb
      _ ≤ C14 * C364 * CM := h5
      _ ≤ (a ^ 14 / 87178291200) * (364 ^ 12 / 479001600) * (Mr ^ 12 / 479001600) :=
          mul_le_mul (mul_le_mul h2 h3 hC364 (by positivity)) h4 hCM (by positivity)
  have e2 : (153 / 1000 * a ^ 3) ^ 12 ≤ Nr ^ 12 := pow_le_pow_left₀ (by positivity) hN 12
  have e3 : Mr ^ 12 ≤ (386 / 36100 * a ^ 2) ^ 12 := pow_le_pow_left₀ hM0 hM 12
  have e4 : b * ((153 / 1000 * a ^ 3) ^ 12 / 479001600) ≤
      (a ^ 14 / 87178291200) * (364 ^ 12 / 479001600) *
        ((386 / 36100 * a ^ 2) ^ 12 / 479001600) := by
    calc b * ((153 / 1000 * a ^ 3) ^ 12 / 479001600) ≤ b * (Nr ^ 12 / 479001600) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e2 (by norm_num)) hb
      _ ≤ (a ^ 14 / 87178291200) * (364 ^ 12 / 479001600) * (Mr ^ 12 / 479001600) := e1
      _ ≤ (a ^ 14 / 87178291200) * (364 ^ 12 / 479001600) *
            ((386 / 36100 * a ^ 2) ^ 12 / 479001600) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e3 (by norm_num)) (by positivity)
  have e5 : b * (153 / 1000) ^ 12 * a ^ 36 ≤
      a ^ 2 * ((364 : ℝ) ^ 12 * (386 / 36100) ^ 12 / (87178291200 * 479001600)) * a ^ 36 := by
    have h := mul_le_mul_of_nonneg_right e4 (show (0 : ℝ) ≤ 479001600 by norm_num)
    calc b * (153 / 1000) ^ 12 * a ^ 36
        = b * ((153 / 1000 * a ^ 3) ^ 12 / 479001600) * 479001600 := by ring
      _ ≤ (a ^ 14 / 87178291200) * (364 ^ 12 / 479001600) *
            ((386 / 36100 * a ^ 2) ^ 12 / 479001600) * 479001600 := h
      _ = a ^ 2 * ((364 : ℝ) ^ 12 * (386 / 36100) ^ 12 / (87178291200 * 479001600)) * a ^ 36 := by
          ring
  have e6 : b * (153 / 1000) ^ 12 ≤
      a ^ 2 * ((364 : ℝ) ^ 12 * (386 / 36100) ^ 12 / (87178291200 * 479001600)) :=
    le_of_mul_le_mul_right e5 (by positivity)
  have hK : (364 : ℝ) ^ 12 * (386 / 36100) ^ 12 / (87178291200 * 479001600) ≤
      (153 / 1000) ^ 12 / 500 := by norm_num
  have e7 : b * (153 / 1000) ^ 12 ≤ a ^ 2 / 500 * (153 / 1000) ^ 12 := by
    calc b * (153 / 1000) ^ 12
        ≤ a ^ 2 * ((364 : ℝ) ^ 12 * (386 / 36100) ^ 12 / (87178291200 * 479001600)) := e6
      _ ≤ a ^ 2 * ((153 / 1000) ^ 12 / 500) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = a ^ 2 / 500 * (153 / 1000) ^ 12 := by ring
  exact le_of_mul_le_mul_right e7 (by positivity)

theorem c364 : ((Nat.choose 364 12 : ℕ) : ℝ) ≤ 364 ^ 12 / 479001600 := by
  have p3 := Nat.choose_le_pow_div (α := ℝ) 12 364
  have f12 : ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [f12, Nat.cast_ofNat] at p3
  exact p3

theorem lower_large {n : ℕ} (hn : 38 ≤ n) : (n : ℝ) ^ 2 / 125 ≤ f n := by
  have ha : (38 : ℝ) ≤ n := by exact_mod_cast hn
  have c3 := Nat.choose_succ_right_eq n 2
  have c2 := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at c2
  have c2r : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) c2
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
    linarith
  have c3r : (n.choose 3 : ℝ) * 3 = (n.choose 2 : ℝ) * ((n : ℝ) - 2) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) c3
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h
    linarith
  have hN6 : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    linear_combination 2 * c3r + ((n : ℝ) - 2) * c2r
  have hsq : 1444 ≤ n ^ 2 := by nlinarith
  have hM1 : (((n ^ 2 / 100 + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 / 100 + 1 := by
    have h : 100 * (n ^ 2 / 100) ≤ n ^ 2 := Nat.mul_div_le _ _
    have h' : ((100 * (n ^ 2 / 100) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  have hM2 : (n : ℝ) ^ 2 / 100 ≤ ((n ^ 2 / 100 + 1 : ℕ) : ℝ) := by
    have h : n ^ 2 ≤ 100 * (n ^ 2 / 100 + 1) := by omega
    have h' : ((n ^ 2 : ℕ) : ℝ) ≤ ((100 * (n ^ 2 / 100 + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  have hNbig : (n : ℝ) ^ 2 / 100 + 1 + 11 ≤ (n.choose 3 : ℝ) := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr ha), sq_nonneg ((n : ℝ) - 38)]
  have hMN : n ^ 2 / 100 + 1 ≤ n.choose 3 := by
    have h : (((n ^ 2 / 100 + 1 : ℕ) : ℝ)) ≤ (n.choose 3 : ℝ) := by linarith
    exact_mod_cast h
  have hN11 : 11 ≤ n.choose 3 := by
    have h : ((11 : ℕ) : ℝ) ≤ (n.choose 3 : ℝ) := by
      push_cast
      nlinarith [sq_nonneg (n : ℝ)]
    exact_mod_cast h
  obtain ⟨F, b, hF, hcard, hbb⟩ := exists_family (show 14 ≤ n by omega) (n ^ 2 / 100 + 1)
    (by omega) hMN
  have p3 := c364
  generalize Nat.choose 364 12 = C at hbb p3
  have hbbr : (b : ℝ) * ((n.choose 3).choose 12 : ℝ) ≤
      (n.choose 14 : ℝ) * (C : ℝ) * ((n ^ 2 / 100 + 1).choose 12 : ℝ) := by
    exact_mod_cast hbb
  have p1 := Nat.pow_le_choose (α := ℝ) 12 (n.choose 3)
  have p2 := Nat.choose_le_pow_div (α := ℝ) 14 n
  have p4 := Nat.choose_le_pow_div (α := ℝ) 12 (n ^ 2 / 100 + 1)
  have f12 : ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have f14 : ((Nat.factorial 14 : ℕ) : ℝ) = 87178291200 := by norm_num [Nat.factorial]
  rw [f12] at p1 p4
  rw [f14] at p2
  have hNr : ((n.choose 3 + 1 - 12 : ℕ) : ℝ) = (n.choose 3 : ℝ) - 11 := by
    have h : n.choose 3 + 1 - 12 = n.choose 3 - 11 := by omega
    rw [h, Nat.cast_sub hN11]
    norm_num
  have hNlow : 153 / 1000 * (n : ℝ) ^ 3 ≤ ((n.choose 3 + 1 - 12 : ℕ) : ℝ) := by
    rw [hNr]
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr ha), sq_nonneg ((n : ℝ) - 38)]
  have hMup : (((n ^ 2 / 100 + 1 : ℕ) : ℝ)) ≤ 386 / 36100 * (n : ℝ) ^ 2 := by
    nlinarith
  have hbr : (b : ℝ) ≤ (n : ℝ) ^ 2 / 500 :=
    real_chain (n : ℝ) (b : ℝ) ((n.choose 3 + 1 - 12 : ℕ) : ℝ) ((n ^ 2 / 100 + 1 : ℕ) : ℝ)
      ((n.choose 3).choose 12 : ℝ) (n.choose 14 : ℝ) (C : ℝ)
      ((n ^ 2 / 100 + 1).choose 12 : ℝ) ha (Nat.cast_nonneg b) p1 p2 p3 p4 hbbr
      hNlow hMup (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 := le_f F hF
  have h2 : (((n ^ 2 / 100 + 1 : ℕ) : ℝ)) ≤ (f n : ℝ) + (b : ℝ) := by
    have h : n ^ 2 / 100 + 1 ≤ f n + b := by omega
    exact_mod_cast h
  linarith

theorem lower_small {n : ℕ} (h14 : 14 ≤ n) (h37 : n ≤ 37) : (n : ℝ) ^ 2 / 125 ≤ f n := by
  classical
  have hT : 11 ≤ (powersetCard 3 (univ : Finset (Fin n))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    calc 11 ≤ Nat.choose 14 3 := by decide
      _ ≤ n.choose 3 := Nat.choose_le_choose 3 h14
  obtain ⟨F, hFT, hF11⟩ := exists_subset_card_eq hT
  have hA : Allowed F := by
    refine ⟨fun e he => (mem_powersetCard.mp (hFT he)).2, ?_⟩
    intro S hS hS12
    have := card_le_card hS
    omega
  have h1 := le_f F hA
  have h2 : (11 : ℝ) ≤ f n := by
    rw [hF11] at h1
    exact_mod_cast h1
  have h3 : (n : ℝ) ≤ 37 := by exact_mod_cast h37
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem lower_all (n : ℕ) (hn : 14 ≤ n) : (n : ℝ) ^ 2 / 125 ≤ f n := by
  by_cases h : n ≤ 37
  · exact lower_small hn h
  · exact lower_large (by omega)

theorem upper_real (n : ℕ) : (f n : ℝ) ≤ 11 / 46 * (n : ℝ) ^ 2 + 11 * n := by
  have h := f_le (n := n)
  have h' : ((46 * f n : ℕ) : ℝ) ≤ ((11 * n ^ 2 + 506 * n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem main' : 
    (∀ n : ℕ, 14 ≤ n → (n : ℝ) ^ 2 / 125 ≤ f n) ∧
    (∀ n : ℕ, (f n : ℝ) ≤ 11 / 46 * (n : ℝ) ^ 2 + 11 * n) ∧
    (∀ L : ℝ, Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds L) →
      1 / 125 ≤ L ∧ L ≤ 11 / 46)
    := by
  refine ⟨lower_all, upper_real, ?_⟩
  intro L hL
  constructor
  · apply ge_of_tendsto hL
    filter_upwards [Filter.eventually_ge_atTop 14] with n hn
    have h1 := lower_all n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ (pow_pos hn0 2)]
    linarith
  · have h2 : Filter.Tendsto (fun n : ℕ => (11 / 46 : ℝ) + 11 / (n : ℝ)) Filter.atTop
        (nhds (11 / 46)) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ)).const_add (11 / 46 : ℝ)
      simpa using h
    apply le_of_tendsto_of_tendsto hL h2
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 := upper_real n
    rw [div_le_iff₀ (pow_pos hn0 2)]
    have e : (11 / 46 + 11 / (n : ℝ)) * (n : ℝ) ^ 2 = 11 / 46 * (n : ℝ) ^ 2 + 11 * n := by
      field_simp
    linarith

end OMA.BESQUADRATIC12EDGEDENSITY

theorem OMA.solution : type_of% @OMA.S_bes_quadratic_12_edge_density.main := by
  exact OMA.BESQUADRATIC12EDGEDENSITY.main'
