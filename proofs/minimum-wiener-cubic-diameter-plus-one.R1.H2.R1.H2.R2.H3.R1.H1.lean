import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1

-- Step minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.H2.R2.H3.R1
-- Credit: @ebastos

namespace MinWienerH1Proof

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical



/-! ### Section 1: Walk splitting and distance helpers -/

private lemma dist_add_dist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V}
    {x y z : V} (w : G.Walk x y) (hz : z ∈ w.support) :
    G.dist x z + G.dist z y ≤ w.length := by
  have h1 : G.dist x z ≤ (w.takeUntil z hz).length := G.dist_le _
  have h2 : G.dist z y ≤ (w.dropUntil z hz).length := G.dist_le _
  have hlen : (w.takeUntil z hz).length + (w.dropUntil z hz).length = w.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

private lemma walk_split_at_edge {V : Type*} {G : SimpleGraph V} {x y u v : V}
    (w : G.Walk x y) (hpath : w.IsPath) (he : s(u, v) ∈ w.edges) :
    (∃ (w₁ : G.Walk x u) (w₂ : G.Walk v y),
      w₁.IsPath ∧ w₂.IsPath ∧
      (∀ t ∈ w₁.support, t ∈ w.support) ∧
      w₁.length + 1 + w₂.length = w.length ∧
      w.edges = w₁.edges ++ s(u, v) :: w₂.edges) ∨
    (∃ (w₁ : G.Walk x v) (w₂ : G.Walk u y),
      w₁.IsPath ∧ w₂.IsPath ∧
      (∀ t ∈ w₁.support, t ∈ w.support) ∧
      w₁.length + 1 + w₂.length = w.length ∧
      w.edges = w₁.edges ++ s(u, v) :: w₂.edges) := by
  induction w with
  | nil => simp at he
  | @cons x z y h w' ih =>
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hpath
    have hx_not : x ∉ w'.support := hpath.1
    have hpath' : w'.IsPath := (Walk.isPath_def w').mpr hpath.2
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        refine ⟨Walk.nil, w', Walk.IsPath.nil, hpath', ?_, ?_, ?_⟩
        · intro t ht; simp at ht; subst ht; simp
        · simp; omega
        · simp
      · right
        refine ⟨Walk.nil, w', Walk.IsPath.nil, hpath', ?_, ?_, ?_⟩
        · intro t ht; simp at ht; subst ht; simp
        · simp; omega
        · simp [Sym2.eq_swap]
    · rcases ih hpath' he' with
        ⟨w₁, w₂, hp₁, hp₂, hsub₁, hlen, hedges⟩ |
        ⟨w₁, w₂, hp₁, hp₂, hsub₁, hlen, hedges⟩
      · left
        have hx_not₁ : x ∉ w₁.support := fun hx => hx_not (hsub₁ x hx)
        have hcons_p : (Walk.cons h w₁).IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          exact ⟨hx_not₁, (Walk.isPath_def w₁).mp hp₁⟩
        refine ⟨Walk.cons h w₁, w₂, hcons_p, hp₂, ?_, ?_, ?_⟩
        · intro t ht
          simp only [Walk.support_cons, List.mem_cons] at ht ⊢
          rcases ht with rfl | ht'
          · exact Or.inl rfl
          · exact Or.inr (hsub₁ t ht')
        · simp only [Walk.length_cons]; omega
        · simp only [Walk.edges_cons, hedges, List.cons_append]
      · right
        have hx_not₁ : x ∉ w₁.support := fun hx => hx_not (hsub₁ x hx)
        have hcons_p : (Walk.cons h w₁).IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          exact ⟨hx_not₁, (Walk.isPath_def w₁).mp hp₁⟩
        refine ⟨Walk.cons h w₁, w₂, hcons_p, hp₂, ?_, ?_, ?_⟩
        · intro t ht
          simp only [Walk.support_cons, List.mem_cons] at ht ⊢
          rcases ht with rfl | ht'
          · exact Or.inl rfl
          · exact Or.inr (hsub₁ t ht')
        · simp only [Walk.length_cons]; omega
        · simp only [Walk.edges_cons, hedges, List.cons_append]

private lemma sum_dist_even {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 ∣ ∑ u : Fin n, ∑ v : Fin n, G.dist u v := by
  have h1 : ∑ u : Fin n, ∑ v : Fin n, G.dist u v =
      ∑ p : Fin n × Fin n, G.dist p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n => G.dist p.1 p.2)).symm
  rw [h1]
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hsum_eq : ∑ p : Fin n × Fin n, G.dist p.1 p.2 =
      ∑ p ∈ Slt ∪ Sgt, G.dist p.1 p.2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hp
    have heq : p.1 = p.2 := le_antisymm hp.2 hp.1
    rw [heq, G.dist_self]
  have hswap : ∑ p ∈ Sgt, G.dist p.1 p.2 = ∑ p ∈ Slt, G.dist p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      exact G.dist_comm
  rw [hsum_eq, Finset.sum_union hdisj, hswap, ← two_mul]
  exact dvd_mul_right 2 _

/-! ### Section 2: The 2-switch graph `G'` -/

private def switchGraph {n : ℕ} (G : SimpleGraph (Fin n)) {a b c d : Fin n}
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d) : SimpleGraph (Fin n) where
  Adj u v :=
    (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(c, d)) ∨
    s(u, v) = s(a, c) ∨ s(u, v) = s(b, d)
  symm := ⟨fun u v h => by
    rw [Sym2.eq_swap]
    rcases h with ⟨hadj, h1, h2⟩ | h3 | h4
    · exact Or.inl ⟨hadj.symm, h1, h2⟩
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hadj, _, _⟩ | h3 | h4
    · exact G.loopless.irrefl u hadj
    · rcases Sym2.eq_iff.mp h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hac_ne (h1.symm.trans h2)
      · exact hac_ne (h2.symm.trans h1)
    · rcases Sym2.eq_iff.mp h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbd_ne (h1.symm.trans h2)
      · exact hbd_ne (h2.symm.trans h1)⟩

private lemma transfer_walk {n : ℕ} {G : SimpleGraph (Fin n)} {a b c d : Fin n}
    {hac_ne : a ≠ c} {hbd_ne : b ≠ d} {u v : Fin n}
    (w : G.Walk u v) (hab_not : s(a, b) ∉ w.edges) (hcd_not : s(c, d) ∉ w.edges) :
    ∃ w' : (switchGraph G hac_ne hbd_ne).Walk u v, w'.length = w.length := by
  induction w with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons x z y h w₁ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hab_not hcd_not
    obtain ⟨w₁', hw₁'⟩ := ih hab_not.2 hcd_not.2
    have h' : (switchGraph G hac_ne hbd_ne).Adj x z :=
      Or.inl ⟨h, Ne.symm hab_not.1, Ne.symm hcd_not.1⟩
    exact ⟨Walk.cons h' w₁', by simp [hw₁']⟩

private lemma switch_dist_le_of_avoid {n : ℕ} {G : SimpleGraph (Fin n)} {a b c d : Fin n}
    {hac_ne : a ≠ c} {hbd_ne : b ≠ d} {u v : Fin n}
    (w : G.Walk u v) (hab_not : s(a, b) ∉ w.edges) (hcd_not : s(c, d) ∉ w.edges) :
    (switchGraph G hac_ne hbd_ne).dist u v ≤ w.length := by
  obtain ⟨w', hw'⟩ := transfer_walk (hac_ne := hac_ne) (hbd_ne := hbd_ne) w hab_not hcd_not
  rw [← hw']
  exact (switchGraph G hac_ne hbd_ne).dist_le w'

private lemma card_insert_erase_eq {α : Type*} [DecidableEq α] (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∉ s) :
    (insert y (s.erase x)).card = s.card := by
  have hy' : y ∉ s.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma switch_conn_cubic {n : ℕ} {G : SimpleGraph (Fin n)} {a b c d : Fin n}
    (hG : ConnCubic G) (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : 4 ≤ G.dist a c)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d)
    (r_cb : G.Walk c b) (hr_ab : s(a, b) ∉ r_cb.edges) (hr_cd : s(c, d) ∉ r_cb.edges) :
    ConnCubic (switchGraph G hac_ne hbd_ne) := by
  set G' := switchGraph G hac_ne hbd_ne
  have hconn : G.Connected := hG.1
  have hdeg : ∀ v, G.degree v = 3 := hG.2
  -- Distance consequences
  have hd_ab : G.dist a b = 1 := G.dist_eq_one_iff_adj.mpr hab
  have hd_ba : G.dist b a = 1 := G.dist_eq_one_iff_adj.mpr hab.symm
  have hd_cd : G.dist c d = 1 := G.dist_eq_one_iff_adj.mpr hcd
  have hd_dc : G.dist d c = 1 := G.dist_eq_one_iff_adj.mpr hcd.symm
  have hd_bc : 3 ≤ G.dist b c := by
    have := hconn.dist_triangle (u := a) (v := b) (w := c); omega
  have hd_ad : 3 ≤ G.dist a d := by
    have := hconn.dist_triangle (u := a) (v := d) (w := c); omega
  have hd_bd : 2 ≤ G.dist b d := by
    have h1 := hconn.dist_triangle (u := a) (v := b) (w := d)
    omega
  have hab_ne : a ≠ b := hab.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hbc_ne : b ≠ c := fun h => by subst h; simp at hd_bc
  have had_ne : a ≠ d := fun h => by subst h; simp at hd_ad
  have hnac : ¬ G.Adj a c := fun h => by have := G.dist_eq_one_iff_adj.mpr h; omega
  have hnbd : ¬ G.Adj b d := fun h => by have := G.dist_eq_one_iff_adj.mpr h; omega
  constructor
  · -- Connectedness
    have hadj_ac : G'.Adj a c := Or.inr (Or.inl rfl)
    have hadj_bd : G'.Adj b d := Or.inr (Or.inr rfl)
    obtain ⟨r'_cb, _⟩ := transfer_walk (hac_ne := hac_ne) (hbd_ne := hbd_ne) r_cb hr_ab hr_cd
    have hrc : G'.Reachable c c := Reachable.refl c
    have hra : G'.Reachable a c := hadj_ac.reachable
    have hrb : G'.Reachable b c := r'_cb.reverse.reachable
    have hrd : G'.Reachable d c := hadj_bd.symm.reachable.trans hrb
    have hreach_c : ∀ u : Fin n, G'.Reachable u c := by
      intro u
      obtain ⟨w⟩ := hconn u c
      have haux : ∀ {x y : Fin n} (w : G.Walk x y), G'.Reachable y c → G'.Reachable x c := by
        intro x y w hy
        induction w with
        | nil => exact hy
        | @cons x z y h w₁ ih =>
          by_cases h1 : s(x, z) = s(a, b)
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hra
            · exact hrb
          · by_cases h2 : s(x, z) = s(c, d)
            · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hrc
              · exact hrd
            · have h' : G'.Adj x z := Or.inl ⟨h, h1, h2⟩
              exact h'.reachable.trans (ih hy)
      exact haux w hrc
    have : Nonempty (Fin n) := hconn.nonempty
    exact ⟨fun u v => (hreach_c u).trans (hreach_c v).symm⟩
  · -- Degree 3
    intro v
    change (G'.neighborFinset v).card = 3
    have hdv : (G.neighborFinset v).card = 3 := hdeg v
    by_cases hva : v = a
    · subst v
      have hset : G'.neighborFinset a = insert c ((G.neighborFinset a).erase b) := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        simp only [G', switchGraph, ne_eq, Sym2.eq_iff]
        grind
      rw [hset, card_insert_erase_eq _ ((mem_neighborFinset G a b).mpr hab)
        (by simpa [mem_neighborFinset] using hnac), hdv]
    · by_cases hvb : v = b
      · subst v
        have hset : G'.neighborFinset b = insert d ((G.neighborFinset b).erase a) := by
          ext u
          simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
          simp only [G', switchGraph, ne_eq, Sym2.eq_iff]
          grind
        rw [hset, card_insert_erase_eq _ ((mem_neighborFinset G b a).mpr hab.symm)
          (by simpa [mem_neighborFinset] using hnbd), hdv]
      · by_cases hvc : v = c
        · subst v
          have hset : G'.neighborFinset c = insert a ((G.neighborFinset c).erase d) := by
            ext u
            simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
            simp only [G', switchGraph, ne_eq, Sym2.eq_iff]
            grind
          rw [hset, card_insert_erase_eq _ ((mem_neighborFinset G c d).mpr hcd)
            (by simpa [mem_neighborFinset] using fun h => hnac h.symm), hdv]
        · by_cases hvd : v = d
          · subst v
            have hset : G'.neighborFinset d = insert b ((G.neighborFinset d).erase c) := by
              ext u
              simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
              simp only [G', switchGraph, ne_eq, Sym2.eq_iff]
              grind
            rw [hset, card_insert_erase_eq _ ((mem_neighborFinset G d c).mpr hcd.symm)
              (by simpa [mem_neighborFinset] using fun h => hnbd h.symm), hdv]
          · have hset : G'.neighborFinset v = G.neighborFinset v := by
              ext u
              simp only [mem_neighborFinset]
              simp only [G', switchGraph, ne_eq, Sym2.eq_iff]
              grind
            rw [hset, hdv]

/-! ### Section 3: Main theorem -/

theorem main_theorem :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ConnCubic G →
      (∀ C : SimpleGraph (Fin n), ConnCubic C → wiener G ≤ wiener C) →
      ∀ a c, 4 ≤ G.dist a c →
        ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
          ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
          let gain := fun x y =>
            if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
            then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
          2 * (∑ x, ∑ y, gain x y) ≤
            ∑ x, ∑ y, if gain x y + gain y x = 0 then
              (if ∀ q : G.Walk x y, q.length = G.dist x y →
                (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
            else 0 := by
  intro n G hG hmin a c hac
  have hconn : G.Connected := hG.1
  obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist a c
  cases r with
  | nil => simp at hac
  | @cons _ b _ hab r₁ =>
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hr_path
    have ha_not_r₁ : a ∉ r₁.support := hr_path.1
    have hr₁_path : r₁.IsPath := (Walk.isPath_def r₁).mpr hr_path.2
    have hr₁_len : r₁.length = G.dist a c - 1 := by simp at hr_len; omega
    have hrev_path : r₁.reverse.IsPath := (Walk.isPath_reverse_iff r₁).mpr hr₁_path
    have hrev_len : r₁.reverse.length = G.dist a c - 1 := by simp [hr₁_len]
    have ha_not_rev : a ∉ r₁.reverse.support := by simpa [Walk.support_reverse] using ha_not_r₁
    cases hrev : r₁.reverse with
    | nil => rw [hrev] at hrev_len; simp at hrev_len; omega
    | @cons _ z _ hcz r₂ =>
      refine ⟨b, z, hab, hcz, ?_⟩
      intro d hcd hdz p hp
      let r_cb : G.Walk c b := Walk.cons hcz r₂
      have hr_cb_len : r_cb.length = G.dist a c - 1 := by
        change (Walk.cons hcz r₂).length = G.dist a c - 1
        rw [← hrev]; exact hrev_len
      have hr_cb_path : r_cb.IsPath := by
        change (Walk.cons hcz r₂).IsPath
        rw [← hrev]; exact hrev_path
      have ha_not_rcb : a ∉ r_cb.support := by
        change a ∉ (Walk.cons hcz r₂).support
        rw [← hrev]; exact ha_not_rev
      have hr_ab : s(a, b) ∉ r_cb.edges := fun h =>
        ha_not_rcb (Walk.fst_mem_support_of_mem_edges r_cb h)
      have hr_cd : s(c, d) ∉ r_cb.edges := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hr_cb_path
        have hc_not_r₂ : c ∉ r₂.support := hr_cb_path.1
        simp only [r_cb, Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, fun h => hc_not_r₂ (Walk.fst_mem_support_of_mem_edges r₂ h)⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hdz h2
        · exact hcz.ne h1
      have hac_ne : a ≠ c := fun h => by subst h; simp at hac
      have hbd_ne : b ≠ d := by
        intro h; subst h
        have h1 := hconn.dist_triangle (u := a) (v := b) (w := c)
        have h2 : G.dist a b = 1 := G.dist_eq_one_iff_adj.mpr hab
        have h3 : G.dist b c = 1 := G.dist_eq_one_iff_adj.mpr hcd.symm
        omega
      have hab_ne_cd : s(a, b) ≠ s(c, d) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨h1, _⟩
        · exact hac_ne rfl
        · have h3 : G.dist d c = 1 := G.dist_eq_one_iff_adj.mpr hcd.symm
          rw [h1] at hac; omega
      let G' := switchGraph G hac_ne hbd_ne
      have hG' : ConnCubic G' :=
        switch_conn_cubic hG hab hcd hac hac_ne hbd_ne r_cb hr_ab hr_cd
      have hconn' : G'.Connected := hG'.1
      have hG'_ac : G'.dist a c = 1 := G'.dist_eq_one_iff_adj.mpr (Or.inr (Or.inl rfl))
      have hG'_ca : G'.dist c a = 1 := by rw [G'.dist_comm]; exact hG'_ac
      have hG'_bd : G'.dist b d = 1 := G'.dist_eq_one_iff_adj.mpr (Or.inr (Or.inr rfl))
      have hG'_db : G'.dist d b = 1 := by rw [G'.dist_comm]; exact hG'_bd
      have hG'_cb : G'.dist c b ≤ G.dist a c - 1 := by
        rw [← hr_cb_len]
        exact switch_dist_le_of_avoid r_cb hr_ab hr_cd
      have hG'_bc : G'.dist b c ≤ G.dist a c - 1 := by rw [G'.dist_comm]; exact hG'_cb
      have hG'_ab : G'.dist a b ≤ G.dist a c := by
        have := hconn'.dist_triangle (u := a) (v := c) (w := b); omega
      have hG'_ba : G'.dist b a ≤ G.dist a c := by rw [G'.dist_comm]; exact hG'_ab
      have hG'_cd : G'.dist c d ≤ G.dist a c := by
        have := hconn'.dist_triangle (u := c) (v := b) (w := d); omega
      have hG'_dc : G'.dist d c ≤ G.dist a c := by rw [G'.dist_comm]; exact hG'_cd
      -- Define gain and loss matching H1
      dsimp only
      let gain := fun x y =>
        if s(a, b) ∉ (p x a).edges ∧ s(c, d) ∉ (p c y).edges
        then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
      let loss := fun x y =>
        if gain x y + gain y x = 0 then
          (if ∀ q : G.Walk x y, q.length = G.dist x y →
            (s(a, b) ∈ q.edges ↔ s(c, d) ∉ q.edges) then G.dist a c - 1 else 0)
        else 0
      -- Helper: if gain x y > 0 then G'.dist x y + gain x y <= G.dist x y
      have hgain_bound : ∀ x y : Fin n, 0 < gain x y →
          G'.dist x y + gain x y ≤ G.dist x y := by
        intro x y hpos
        dsimp only [gain] at hpos ⊢
        split_ifs at hpos ⊢ with hcond
        · have hlt : G.dist x a + 1 + G.dist c y < G.dist x y := by omega
          have hcd_not_xa : s(c, d) ∉ (p x a).edges := by
            intro hmem
            have hc_mem : c ∈ (p x a).support := Walk.fst_mem_support_of_mem_edges (p x a) hmem
            have hsplit := dist_add_dist_le_length_of_mem_support (p x a) hc_mem
            rw [hp x a, G.dist_comm (u := c) (v := a)] at hsplit
            have htri := hconn.dist_triangle (u := x) (v := c) (w := y)
            omega
          have hab_not_cy : s(a, b) ∉ (p c y).edges := by
            intro hmem
            have ha_mem : a ∈ (p c y).support := Walk.fst_mem_support_of_mem_edges (p c y) hmem
            have hsplit := dist_add_dist_le_length_of_mem_support (p c y) ha_mem
            rw [hp c y, G.dist_comm (u := c) (v := a)] at hsplit
            have htri := hconn.dist_triangle (u := x) (v := a) (w := y)
            omega
          have h1 : G'.dist x a ≤ G.dist x a := by
            rw [← hp x a]
            exact switch_dist_le_of_avoid (p x a) hcond.1 hcd_not_xa
          have h2 : G'.dist c y ≤ G.dist c y := by
            rw [← hp c y]
            exact switch_dist_le_of_avoid (p c y) hab_not_cy hcond.2
          have htri1 := hconn'.dist_triangle (u := x) (v := a) (w := y)
          have htri2 := hconn'.dist_triangle (u := a) (v := c) (w := y)
          omega
        · omega
      -- Helper: gain x y and gain y x cannot both be positive
      have hgain_mutex : ∀ x y : Fin n, 0 < gain x y → gain y x = 0 := by
        intro x y hpos
        by_contra hne
        have hpos2 : 0 < gain y x := Nat.pos_of_ne_zero hne
        dsimp only [gain] at hpos hpos2
        split_ifs at hpos with h1
        · split_ifs at hpos2 with h2
          · have hlt1 : G.dist x a + 1 + G.dist c y < G.dist x y := by omega
            have hlt2 : G.dist y a + 1 + G.dist c x < G.dist y x := by omega
            have htri1 := hconn.dist_triangle (u := x) (v := a) (w := y)
            have htri2 := hconn.dist_triangle (u := x) (v := c) (w := y)
            rw [G.dist_comm (u := y) (v := x)] at hlt2
            rw [G.dist_comm (u := y) (v := a)] at hlt2
            rw [G.dist_comm (u := c) (v := x)] at hlt2
            omega
          · omega
        · omega
      -- Helper: shortest walk using both s(a,b) and s(c,d) gives G'.dist x y <= G.dist x y
      have hboth_bound : ∀ {x y : Fin n} (q : G.Walk x y), q.length = G.dist x y →
          s(a, b) ∈ q.edges → s(c, d) ∈ q.edges → G'.dist x y ≤ G.dist x y := by
        have haux : ∀ {x y : Fin n} (q : G.Walk x y), q.IsPath →
            s(a, b) ∈ q.edges → s(c, d) ∈ q.edges →
            (∀ (u v : Fin n) (w₁ : G.Walk x u) (w₂ : G.Walk v y),
              w₁.IsPath → w₂.IsPath →
              w₁.length + 1 + w₂.length = q.length →
              q.edges = w₁.edges ++ s(a, b) :: w₂.edges →
              s(c, d) ∈ w₂.edges →
              ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → G'.dist x y ≤ q.length) := by
          intro x y q hqp _ _ u v w₁ w₂ _ hp₂ hlen hedges hcd_w₂ huv
          have hnodup : q.edges.Nodup :=
            Walk.edges_nodup_of_support_nodup ((Walk.isPath_def q).mp hqp)
          rw [hedges, List.nodup_append] at hnodup
          have hab_not_w₁ : s(a, b) ∉ w₁.edges := fun h => hnodup.2.2 _ h _ (List.mem_cons_self) rfl
          have hcd_not_w₁ : s(c, d) ∉ w₁.edges := fun h =>
            hnodup.2.2 _ h _ (List.mem_cons_of_mem _ hcd_w₂) rfl
          have hab_not_w₂ : s(a, b) ∉ w₂.edges := (List.nodup_cons.mp hnodup.2.1).1
          have hnodup₂ : w₂.edges.Nodup := (List.nodup_cons.mp hnodup.2.1).2
          have hd₁ : G'.dist x u ≤ w₁.length :=
            switch_dist_le_of_avoid w₁ hab_not_w₁ hcd_not_w₁
          rcases walk_split_at_edge w₂ hp₂ hcd_w₂ with
            ⟨w₂₁, w₂₂, _, _, _, hlen₂, hedges₂⟩ |
            ⟨w₂₁, w₂₂, _, _, _, hlen₂, hedges₂⟩
          · rw [hedges₂, List.nodup_append] at hnodup₂
            have hcd_not_21 : s(c, d) ∉ w₂₁.edges := fun h =>
              hnodup₂.2.2 _ h _ List.mem_cons_self rfl
            have hcd_not_22 : s(c, d) ∉ w₂₂.edges := (List.nodup_cons.mp hnodup₂.2.1).1
            have hab_not_21 : s(a, b) ∉ w₂₁.edges := fun h =>
              hab_not_w₂ (by rw [hedges₂]; exact List.mem_append_left _ h)
            have hab_not_22 : s(a, b) ∉ w₂₂.edges := fun h =>
              hab_not_w₂ (by rw [hedges₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have hd21 : G'.dist v c ≤ w₂₁.length :=
              switch_dist_le_of_avoid w₂₁ hab_not_21 hcd_not_21
            have hd22 : G'.dist d y ≤ w₂₂.length :=
              switch_dist_le_of_avoid w₂₂ hab_not_22 hcd_not_22
            rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · -- x -> a, b -> c, d -> y: reroute x -> a - c -> b - d -> y
              have hd₁' : G'.dist x a = G'.dist x u := by rw [hu]
              have hd21' : G'.dist c b = G'.dist v c := by rw [hv, G'.dist_comm]
              have t1 := hconn'.dist_triangle (u := x) (v := a) (w := y)
              have t2 := hconn'.dist_triangle (u := a) (v := c) (w := y)
              have t3 := hconn'.dist_triangle (u := c) (v := b) (w := y)
              have t4 := hconn'.dist_triangle (u := b) (v := d) (w := y)
              omega
            · -- x -> b, a -> c, d -> y: shortcut x -> b - d -> y
              have hd₁' : G'.dist x b = G'.dist x u := by rw [hu]
              have t1 := hconn'.dist_triangle (u := x) (v := b) (w := y)
              have t2 := hconn'.dist_triangle (u := b) (v := d) (w := y)
              omega
          · rw [hedges₂, List.nodup_append] at hnodup₂
            have hcd_not_21 : s(c, d) ∉ w₂₁.edges := fun h =>
              hnodup₂.2.2 _ h _ List.mem_cons_self rfl
            have hcd_not_22 : s(c, d) ∉ w₂₂.edges := (List.nodup_cons.mp hnodup₂.2.1).1
            have hab_not_21 : s(a, b) ∉ w₂₁.edges := fun h =>
              hab_not_w₂ (by rw [hedges₂]; exact List.mem_append_left _ h)
            have hab_not_22 : s(a, b) ∉ w₂₂.edges := fun h =>
              hab_not_w₂ (by rw [hedges₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have hd21 : G'.dist v d ≤ w₂₁.length :=
              switch_dist_le_of_avoid w₂₁ hab_not_21 hcd_not_21
            have hd22 : G'.dist c y ≤ w₂₂.length :=
              switch_dist_le_of_avoid w₂₂ hab_not_22 hcd_not_22
            rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · -- x -> a, b -> d, c -> y: shortcut x -> a - c -> y
              have hd₁' : G'.dist x a = G'.dist x u := by rw [hu]
              have t1 := hconn'.dist_triangle (u := x) (v := a) (w := y)
              have t2 := hconn'.dist_triangle (u := a) (v := c) (w := y)
              omega
            · -- x -> b, a -> d, c -> y: reroute x -> b - d -> a - c -> y
              have hd₁' : G'.dist x b = G'.dist x u := by rw [hu]
              have hd21' : G'.dist d a = G'.dist v d := by rw [hv, G'.dist_comm]
              have t1 := hconn'.dist_triangle (u := x) (v := b) (w := y)
              have t2 := hconn'.dist_triangle (u := b) (v := d) (w := y)
              have t3 := hconn'.dist_triangle (u := d) (v := a) (w := y)
              have t4 := hconn'.dist_triangle (u := a) (v := c) (w := y)
              omega
        intro x y q hqlen hab_q hcd_q
        have hqp : q.IsPath := q.isPath_of_length_eq_dist hqlen
        rw [← hqlen]
        rcases walk_split_at_edge q hqp hab_q with
          ⟨w₁, w₂, hp₁, hp₂, _, hlen, hedges⟩ |
          ⟨w₁, w₂, hp₁, hp₂, _, hlen, hedges⟩
        · have hmem : s(c, d) ∈ w₁.edges ∨ s(c, d) ∈ w₂.edges := by
            rw [hedges, List.mem_append, List.mem_cons] at hcd_q
            rcases hcd_q with h1 | h2 | h3
            · exact Or.inl h1
            · exact absurd h2.symm hab_ne_cd
            · exact Or.inr h3
          rcases hmem with hcd_w₁ | hcd_w₂
          · -- Swap direction using q.reverse
            rw [G'.dist_comm, ← Walk.length_reverse]
            have hqrev_p : q.reverse.IsPath := (Walk.isPath_reverse_iff q).mpr hqp
            have hrev_edges : q.reverse.edges = w₂.reverse.edges ++ s(a, b) :: w₁.reverse.edges := by
              rw [Walk.edges_reverse, hedges, List.reverse_append, List.reverse_cons,
                List.append_assoc, ← Walk.edges_reverse, ← Walk.edges_reverse]
              rfl
            have hab_rev : s(a, b) ∈ q.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact hab_q
            have hcd_rev : s(c, d) ∈ q.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact hcd_q
            have hcd_w₁rev : s(c, d) ∈ w₁.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact hcd_w₁
            exact haux q.reverse hqrev_p hab_rev hcd_rev b a w₂.reverse w₁.reverse
              ((Walk.isPath_reverse_iff w₂).mpr hp₂) ((Walk.isPath_reverse_iff w₁).mpr hp₁)
              (by simp [Walk.length_reverse]; omega) hrev_edges hcd_w₁rev (Or.inr ⟨rfl, rfl⟩)
          · exact haux q hqp hab_q hcd_q a b w₁ w₂ hp₁ hp₂ hlen hedges hcd_w₂ (Or.inl ⟨rfl, rfl⟩)
        · have hmem : s(c, d) ∈ w₁.edges ∨ s(c, d) ∈ w₂.edges := by
            rw [hedges, List.mem_append, List.mem_cons] at hcd_q
            rcases hcd_q with h1 | h2 | h3
            · exact Or.inl h1
            · exact absurd h2.symm hab_ne_cd
            · exact Or.inr h3
          rcases hmem with hcd_w₁ | hcd_w₂
          · rw [G'.dist_comm, ← Walk.length_reverse]
            have hqrev_p : q.reverse.IsPath := (Walk.isPath_reverse_iff q).mpr hqp
            have hrev_edges : q.reverse.edges = w₂.reverse.edges ++ s(a, b) :: w₁.reverse.edges := by
              rw [Walk.edges_reverse, hedges, List.reverse_append, List.reverse_cons,
                List.append_assoc, ← Walk.edges_reverse, ← Walk.edges_reverse]
              rfl
            have hab_rev : s(a, b) ∈ q.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact hab_q
            have hcd_rev : s(c, d) ∈ q.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact hcd_q
            have hcd_w₁rev : s(c, d) ∈ w₁.reverse.edges := by
              rw [Walk.edges_reverse, List.mem_reverse]; exact hcd_w₁
            exact haux q.reverse hqrev_p hab_rev hcd_rev a b w₂.reverse w₁.reverse
              ((Walk.isPath_reverse_iff w₂).mpr hp₂) ((Walk.isPath_reverse_iff w₁).mpr hp₁)
              (by simp [Walk.length_reverse]; omega) hrev_edges hcd_w₁rev (Or.inl ⟨rfl, rfl⟩)
          · exact haux q hqp hab_q hcd_q b a w₁ w₂ hp₁ hp₂ hlen hedges hcd_w₂ (Or.inr ⟨rfl, rfl⟩)
      -- Helper: shortest walk using exactly one of {s(a,b), s(c,d)} gives G'.dist x y <= G.dist x y + (G.dist a c - 1)
      have hone_bound : ∀ {x y : Fin n} (q : G.Walk x y), q.length = G.dist x y →
          (s(a, b) ∈ q.edges ↔ s(c, d) ∉ q.edges) →
          G'.dist x y ≤ G.dist x y + (G.dist a c - 1) := by
        intro x y q hqlen hxor
        have hqp : q.IsPath := q.isPath_of_length_eq_dist hqlen
        have hnodup : q.edges.Nodup :=
          Walk.edges_nodup_of_support_nodup ((Walk.isPath_def q).mp hqp)
        by_cases hab_q : s(a, b) ∈ q.edges
        · have hcd_not_q : s(c, d) ∉ q.edges := hxor.mp hab_q
          rcases walk_split_at_edge q hqp hab_q with
            ⟨w₁, w₂, _, _, _, hlen, hedges⟩ |
            ⟨w₁, w₂, _, _, _, hlen, hedges⟩
          · rw [hedges, List.nodup_append] at hnodup
            have hab_not_1 : s(a, b) ∉ w₁.edges := fun h => hnodup.2.2 _ h _ List.mem_cons_self rfl
            have hab_not_2 : s(a, b) ∉ w₂.edges := (List.nodup_cons.mp hnodup.2.1).1
            have hcd_not_1 : s(c, d) ∉ w₁.edges := fun h =>
              hcd_not_q (by rw [hedges]; exact List.mem_append_left _ h)
            have hcd_not_2 : s(c, d) ∉ w₂.edges := fun h =>
              hcd_not_q (by rw [hedges]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have d1 : G'.dist x a ≤ w₁.length := switch_dist_le_of_avoid w₁ hab_not_1 hcd_not_1
            have d2 : G'.dist b y ≤ w₂.length := switch_dist_le_of_avoid w₂ hab_not_2 hcd_not_2
            have t1 := hconn'.dist_triangle (u := x) (v := a) (w := y)
            have t2 := hconn'.dist_triangle (u := a) (v := b) (w := y)
            omega
          · rw [hedges, List.nodup_append] at hnodup
            have hab_not_1 : s(a, b) ∉ w₁.edges := fun h => hnodup.2.2 _ h _ List.mem_cons_self rfl
            have hab_not_2 : s(a, b) ∉ w₂.edges := (List.nodup_cons.mp hnodup.2.1).1
            have hcd_not_1 : s(c, d) ∉ w₁.edges := fun h =>
              hcd_not_q (by rw [hedges]; exact List.mem_append_left _ h)
            have hcd_not_2 : s(c, d) ∉ w₂.edges := fun h =>
              hcd_not_q (by rw [hedges]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have d1 : G'.dist x b ≤ w₁.length := switch_dist_le_of_avoid w₁ hab_not_1 hcd_not_1
            have d2 : G'.dist a y ≤ w₂.length := switch_dist_le_of_avoid w₂ hab_not_2 hcd_not_2
            have t1 := hconn'.dist_triangle (u := x) (v := b) (w := y)
            have t2 := hconn'.dist_triangle (u := b) (v := a) (w := y)
            omega
        · have hcd_q : s(c, d) ∈ q.edges := by_contra fun h => hab_q (hxor.mpr h)
          rcases walk_split_at_edge q hqp hcd_q with
            ⟨w₁, w₂, _, _, _, hlen, hedges⟩ |
            ⟨w₁, w₂, _, _, _, hlen, hedges⟩
          · rw [hedges, List.nodup_append] at hnodup
            have hcd_not_1 : s(c, d) ∉ w₁.edges := fun h => hnodup.2.2 _ h _ List.mem_cons_self rfl
            have hcd_not_2 : s(c, d) ∉ w₂.edges := (List.nodup_cons.mp hnodup.2.1).1
            have hab_not_1 : s(a, b) ∉ w₁.edges := fun h =>
              hab_q (by rw [hedges]; exact List.mem_append_left _ h)
            have hab_not_2 : s(a, b) ∉ w₂.edges := fun h =>
              hab_q (by rw [hedges]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have d1 : G'.dist x c ≤ w₁.length := switch_dist_le_of_avoid w₁ hab_not_1 hcd_not_1
            have d2 : G'.dist d y ≤ w₂.length := switch_dist_le_of_avoid w₂ hab_not_2 hcd_not_2
            have t1 := hconn'.dist_triangle (u := x) (v := c) (w := y)
            have t2 := hconn'.dist_triangle (u := c) (v := d) (w := y)
            omega
          · rw [hedges, List.nodup_append] at hnodup
            have hcd_not_1 : s(c, d) ∉ w₁.edges := fun h => hnodup.2.2 _ h _ List.mem_cons_self rfl
            have hcd_not_2 : s(c, d) ∉ w₂.edges := (List.nodup_cons.mp hnodup.2.1).1
            have hab_not_1 : s(a, b) ∉ w₁.edges := fun h =>
              hab_q (by rw [hedges]; exact List.mem_append_left _ h)
            have hab_not_2 : s(a, b) ∉ w₂.edges := fun h =>
              hab_q (by rw [hedges]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have d1 : G'.dist x d ≤ w₁.length := switch_dist_le_of_avoid w₁ hab_not_1 hcd_not_1
            have d2 : G'.dist c y ≤ w₂.length := switch_dist_le_of_avoid w₂ hab_not_2 hcd_not_2
            have t1 := hconn'.dist_triangle (u := x) (v := d) (w := y)
            have t2 := hconn'.dist_triangle (u := d) (v := c) (w := y)
            omega
      -- Pointwise inequality for every pair (x, y)
      have hpw : ∀ x y : Fin n,
          G'.dist x y + (gain x y + gain y x) ≤ G.dist x y + loss x y := by
        intro x y
        by_cases hgz : gain x y + gain y x = 0
        · rw [hgz, add_zero]
          dsimp only [loss]
          rw [if_pos hgz]
          split_ifs with hall
          · exact hone_bound (p x y) (hp x y) (hall (p x y) (hp x y))
          · push Not at hall
            obtain ⟨q, hqlen, hnotxor⟩ := hall
            rcases hnotxor with ⟨hab_q, hcd_q⟩ | ⟨hab_not_q, hcd_not_q⟩
            · simpa using hboth_bound q hqlen hab_q hcd_q
            · have hle : G'.dist x y ≤ q.length :=
                switch_dist_le_of_avoid (hac_ne := hac_ne) (hbd_ne := hbd_ne) q hab_not_q hcd_not_q
              omega
        · dsimp only [loss]
          rw [if_neg hgz, add_zero]
          by_cases h1 : 0 < gain x y
          · have h2 : gain y x = 0 := hgain_mutex x y h1
            rw [h2, add_zero]
            exact hgain_bound x y h1
          · have h2 : 0 < gain y x := by omega
            have h1' : gain x y = 0 := by omega
            rw [h1', zero_add, G'.dist_comm, G.dist_comm]
            exact hgain_bound y x h2
      -- Sum pointwise inequality over all (x, y)
      have hsum_pw :
          ∑ x : Fin n, ∑ y : Fin n, (G'.dist x y + (gain x y + gain y x)) ≤
          ∑ x : Fin n, ∑ y : Fin n, (G.dist x y + loss x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpw x y
      simp only [Finset.sum_add_distrib] at hsum_pw
      have hsum_gain : (∑ x : Fin n, ∑ y : Fin n, gain x y) +
          (∑ x : Fin n, ∑ y : Fin n, gain y x) =
          2 * (∑ x : Fin n, ∑ y : Fin n, gain x y) := by
        rw [Finset.sum_comm (f := fun x y => gain y x), two_mul]
      have hwiener : wiener G ≤ wiener G' := hmin G' hG'
      obtain ⟨kG, hkG⟩ := sum_dist_even G
      obtain ⟨kG', hkG'⟩ := sum_dist_even G'
      have hdist_sum : ∑ x : Fin n, ∑ y : Fin n, G.dist x y ≤
          ∑ x : Fin n, ∑ y : Fin n, G'.dist x y := by
        dsimp only [wiener] at hwiener
        omega
      change 2 * (∑ x : Fin n, ∑ y : Fin n, gain x y) ≤ ∑ x : Fin n, ∑ y : Fin n, loss x y
      omega


end MinWienerH1Proof

theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1.H1 :=
  MinWienerH1Proof.main_theorem
